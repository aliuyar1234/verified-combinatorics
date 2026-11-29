namespace MMSConjecture.Packed

def digits (d : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (digits d bs <<< d) ||| b.toNat

private def bitAt (xs : List Bool) (i : Nat) := xs[i]?.getD false

private theorem lowBit (b : Bool) (i : Nat) :
    b.toNat.testBit i = if i=0 then b else false := by
  cases i with
  | zero => cases b <;> decide
  | succ i =>
    have ht : b.toNat < 2^(i+1) := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i+1 by omega)
      have := Bool.toNat_lt b; simp at h; omega
    rw [Nat.testBit_lt_two_pow ht]; simp

private theorem digit_bit {d : Nat} (hd : 0<d) (xs : List Bool) (i : Nat) :
    (digits d xs).testBit i=if i%d=0 then bitAt xs (i/d) else false := by
  induction xs generalizing i with
  | nil => simp [digits,bitAt]
  | cons b xs ih =>
    rw [digits,Nat.testBit_or,Nat.testBit_shiftLeft,lowBit]
    by_cases h : i<d
    · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]; simp [bitAt,show ¬i≥d by omega]
    · let j := i-d
      have e : i=j+d := by dsimp [j]; omega
      rw [e,Nat.add_mod_right,Nat.add_div_right _ hd]
      simp [bitAt,ih,show d≠0 by omega]

private theorem encode_cons {d : Nat} (hd : 0<d) (b : Bool) (bs : List Bool) :
    digits d (b::bs)=2^d*digits d bs+b.toNat := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega)
  have hp : b.toNat<2^d := by have := Bool.toNat_lt b; simp at h; omega
  rw [digits,←Nat.shiftLeft_add_eq_or_of_lt hp,Nat.shiftLeft_eq,Nat.mul_comm]

private theorem digit_count {d : Nat} (hd : 0<d) (l : List α) (f : α → Bool) :
    digits d (l.map f)%(2^d-1)=(l.countP f)%(2^d-1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,encode_cons hd]
    have hbase : 2^d-1+1=2^d := by have : 0<2^d := Nat.pow_pos (by decide); omega
    have h (v b : Nat) : (2^d*v+b)%(2^d-1)=(v+b)%(2^d-1) := by
      conv => lhs; arg 1; rw [←hbase,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      rw [Nat.mul_add_mod]
    rw [h,←Nat.mod_add_mod,ih,Nat.mod_add_mod]; cases hv : f x <;> simp [hv]

private def stripe (d len : Nat) := ((1 <<< (d*len))-1)/(2^d-1)

private theorem stripe_eq {d : Nat} (hd : 0<d) (len : Nat) :
    stripe d len=digits d (List.replicate len true) := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega)
  have hbase : 2^d-1+1=2^d := by simp at hp; omega
  have mul (n : Nat) : (2^d-1)*digits d (List.replicate n true)+1=2^(d*n) := by
    induction n with
    | zero => simp [digits]
    | succ n ih =>
      rw [List.replicate_succ,encode_cons hd,Nat.mul_succ,Nat.pow_add,←ih]
      simp only [Bool.toNat_true]; grind only
  have h := mul len
  unfold stripe; rw [Nat.shiftLeft_eq,Nat.one_mul]
  apply Nat.div_eq_of_eq_mul_left (by simp at hp; omega)
  rw [Nat.mul_comm (digits d _) (2^d-1)]; omega

private theorem extract {d : Nat} (hd : 0<d) (len r : Nat) (xs : List Bool) :
    (digits 1 xs >>> r) &&& stripe d len =
      digits d ((List.range len).map (fun j => bitAt xs (r+d*j))) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,Nat.testBit_shiftRight,stripe_eq hd,digit_bit (by decide : 0<1),digit_bit hd,digit_bit hd]
  simp only [Nat.mod_one,Nat.div_one,ite_true]
  by_cases h : i%d=0
  · simp only [h,ite_true,bitAt,List.getElem?_replicate,List.getElem?_map]
    have he := Nat.mod_add_div i d
    rw [h,Nat.zero_add] at he
    by_cases hl : i/d<len
    · simp [hl,he]
    · simp [hl]
  · simp [h]

/-- Count each residue class of bit positions modulo the digit width. The
remainder of a column is always a lower bound, even for truncated masks. -/
def population (d len mask : Nat) :=
  ((List.range d).map (fun r => ((mask >>> r) &&& stripe d len)%(2^d-1))).sum

private theorem sum_mono (xs : List α) (f g : α → Nat) (h : ∀ a, f a≤g a) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (h a) ih

theorem population_le {d : Nat} (hd : 0<d) (len : Nat) (xs : List Bool) :
    population d len (digits 1 xs)≤xs.countP id := by
  let col := fun r : Nat => (List.range len).map (fun j => r+d*j)
  let indices := (List.range d).flatMap col
  have per (r : Nat) : ((digits 1 xs >>> r) &&& stripe d len)%(2^d-1) ≤ (col r).countP (bitAt xs) := by
    rw [extract hd,digit_count hd]
    simp [col,List.countP_map,Function.comp_def,Nat.mod_le]
  have h := sum_mono (List.range d) _ _ per
  have total : indices.countP (bitAt xs)=((List.range d).map (fun r => (col r).countP (bitAt xs))).sum := by
    simp [indices,List.countP_flatMap,Function.comp_def]
  rw [←total] at h
  apply Nat.le_trans h
  have nd : indices.Nodup := by
    dsimp only [indices]; rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro r _; dsimp only [col]; rw [List.pairwise_map]
      apply (List.nodup_range (n:=len)).imp; intro i j hij eq
      exact hij (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq))
    · apply (List.nodup_range (n:=d)).imp_of_mem
      intro r s hr hs hrs a ha b hb eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      have hh := congrArg (·%d) eq
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (List.mem_range.mp hr),
        Nat.mod_eq_of_lt (List.mem_range.mp hs)] at hh
      exact hrs hh
  let valid := (List.range xs.length).filter (bitAt xs)
  have sub : indices.filter (bitAt xs) ⊆ valid := by
    intro i hi; have hv := (List.mem_filter.mp hi).2
    apply List.mem_filter.mpr ⟨List.mem_range.mpr ?_,hv⟩
    apply Classical.byContradiction; intro hn
    simp [bitAt,List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hv
  have filt : (indices.filter (bitAt xs)).Nodup := nd.filter _
  have le := filt.length_le_of_subset sub
  rw [←List.countP_eq_length_filter] at le
  have vals : (List.finRange xs.length).map Fin.val=List.range xs.length := by apply List.ext_getElem <;> simp
  have get : (List.finRange xs.length).map xs.get=xs := by apply List.ext_getElem <;> simp
  have he : valid.length=xs.countP id := by
    dsimp only [valid]; rw [←List.countP_eq_length_filter,←vals,List.countP_map]
    conv => rhs; rw [←get,List.countP_map]
    apply List.countP_congr; intro i _; simp [bitAt,Function.comp_def]
  omega

end MMSConjecture.Packed
