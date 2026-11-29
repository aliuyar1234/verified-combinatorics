import MMSConjecture.BinaryPopulation

namespace MMSConjecture.PoolDigits

def pack : List Nat → Nat
  | [] => 0
  | x::xs => (pack xs <<< 16)+x

private def atN (xs : List Nat) (i : Nat) := xs[i]?.getD 0

private theorem digit_at (xs : List Nat) (h : ∀ x∈xs,x<65536) (i : Nat) :
    (pack xs).testBit i=(atN xs (i/16)).testBit (i%16) := by
  induction xs generalizing i with
  | nil => simp [pack,atN]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hb : x<2^16 := hx
    rw [pack,Nat.shiftLeft_add_eq_or_of_lt hb,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases hi : i<16
    · simp [show ¬i≥16 by omega,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,atN]
    · let j := i-16
      have he : i=j+16 := by dsimp [j]; omega
      have big : x<2^(j+16) := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
      rw [he,Nat.add_mod_right,Nat.add_div_right _ (by decide),Nat.testBit_lt_two_pow big]
      simp only [Nat.le_add_left,decide_true,Bool.true_and,Bool.or_false,Nat.add_sub_cancel,atN,List.getElem?_cons_succ]
      simpa only [atN] using ih (fun a ha => h a (by simp [ha])) j

theorem packed_bools (bs : List Bool) : pack (bs.map Bool.toNat)=Packed.digits 16 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,pack,Packed.digits,ih]
    exact Nat.shiftLeft_add_eq_or_of_lt (Nat.lt_trans (Bool.toNat_lt b) (by decide)) _

def ones (n : Nat) := pack (List.replicate n 1)

private theorem add_uniform (xs : List Nat) (k : Nat) :
    pack xs + k*ones xs.length=pack (xs.map (·+k)) := by
  induction xs with
  | nil => simp [pack,ones]
  | cons x xs ih =>
    simp only [pack,List.map_cons,List.length_cons,ones,List.replicate_succ,Nat.shiftLeft_eq,Nat.mul_add,Nat.mul_one] at *
    rw [←ih,Nat.add_mul]; ac_rfl

private theorem low (b : Bool) (r : Nat) (h : r≠0) : b.toNat.testBit r=false := by
  have h2 : 2≤2^r := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤r by omega)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Bool.toNat_lt b) h2)

private theorem high_test (x h : Nat) (hx : x<32768) (hh : h≤32768) :
    (x+(32768-h)).testBit 15=decide (h≤x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide ((x+(32768-h))/32768%2=1)=decide (h≤x)
  by_cases he : h≤x
  · have d : (x+(32768-h))/32768=1 := by omega
    simp [d,he]
  · have d : (x+(32768-h))/32768=0 := by omega
    simp [d,he]

private theorem compare_unsigned (xs : List Nat) (h : Nat) (hx : ∀ x∈xs,x<32768) (hh : h≤32768) :
    ((pack xs + (32768-h)*ones xs.length) >>> 15) &&& ones xs.length =
      Packed.digits 16 (xs.map (fun x => decide (h≤x))) := by
  rw [add_uniform,←packed_bools,List.map_map]
  apply Nat.eq_of_testBit_eq; intro i
  let l := xs.map (fun x => x+(32768-h))
  let bs := xs.map (fun x => (decide (h≤x)).toNat)
  have h1 : ∀ v∈l,v<65536 := by
    intro v hv; obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hv; have := hx x hx'; omega
  have h2 : ∀ v∈List.replicate xs.length 1,v<65536 := by
    intro v hv; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv; decide
  have h3 : ∀ v∈bs,v<65536 := by intro v hv; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv; have := Bool.toNat_lt (decide (h≤x)); omega
  change (((pack l >>> 15) &&& pack (List.replicate xs.length 1)).testBit i)=(pack bs).testBit i
  rw [Nat.testBit_and,Nat.testBit_shiftRight,digit_at _ h1,digit_at _ h2,digit_at _ h3]
  by_cases valid : i/16<xs.length
  · have idx : xs[i/16]?=some xs[i/16] := List.getElem?_eq_getElem valid
    simp only [atN,List.getElem?_replicate,valid,ite_true,Option.getD_some,bs,List.getElem?_map,idx,Option.map_some]
    by_cases r : i%16=0
    · have quo : (15+i)/16=i/16 := by omega
      have rem : (15+i)%16=15 := by omega
      by_cases hc : h≤xs[i/16] <;> simp [r,quo,rem,l,idx,high_test _ _ (hx _ (List.getElem_mem valid)) hh,Nat.testBit_zero,hc]
    · have one : (1:Nat).testBit (i%16)=false := low true _ r
      rw [one,low _ _ r]; simp
  · have idx : xs[i/16]?=none := List.getElem?_eq_none (by omega)
    simp [atN,valid,bs]

def encoded (xs : List Int) := pack (xs.map (fun x => (x+16384).toNat))

def valid (xs : List Int) := xs.all (fun x => decide (-16384≤x ∧ x<16384))

def stripe (n : Nat) := ones n

def mask (column stripe : Nat) (h : Int) :=
  if h≤ -16384 then stripe else if 16384≤h then 0 else
    ((column+(32768-(h+16384).toNat)*stripe) >>> 15) &&& stripe

private theorem false_digits (n : Nat) : Packed.digits 16 (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,Packed.digits,ih]; rfl

theorem mask_eq (xs : List Int) (ok : valid xs) (h : Int) :
    mask (encoded xs) (stripe xs.length) h=Packed.digits 16 (xs.map fun x => decide (h≤x)) := by
  have all (x : Int) (hx : x∈xs) := of_decide_eq_true (List.all_eq_true.mp ok x hx)
  by_cases lowBound : h≤ -16384
  · rw [mask,ite_eq_left lowBound]
    have e : xs.map (fun x => decide (h≤x))=List.replicate xs.length true := by
      rw [←List.map_const']; apply List.map_congr_left; intro a ha
      have := all a ha; simp [show h≤a by omega]
    rw [e,←packed_bools]; simp [stripe,ones]
  · by_cases highBound : 16384≤h
    · rw [mask,ite_eq_right lowBound,ite_eq_left highBound]
      have e : xs.map (fun x => decide (h≤x))=List.replicate xs.length false := by
        rw [←List.map_const']; apply List.map_congr_left; intro a ha
        have := all a ha; simp [show ¬h≤a by omega]
      rw [e,false_digits]
    · rw [mask,ite_eq_right lowBound,ite_eq_right highBound]
      let ys := xs.map (fun x => (x+16384).toNat)
      have hy (y) (mem : y∈ys) : y<32768 := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem; have := all x hx; omega
      have rep := compare_unsigned ys (h+16384).toNat hy (by omega)
      have hl : ys.length=xs.length := by simp [ys]
      rw [hl] at rep
      change ((pack ys+(32768-(h+16384).toNat)*ones xs.length) >>> 15) &&& ones xs.length=_
      rw [rep]; apply congrArg (Packed.digits 16); unfold ys; rw [List.map_map]
      apply List.map_congr_left; intro x hx
      have := all x hx
      change decide ((h+16384).toNat≤(x+16384).toNat)=decide (h≤x)
      by_cases hh : h≤x <;> simp [hh,show ((h+16384).toNat≤(x+16384).toNat)↔h≤x by omega]

theorem bits_and (xs : List α) (f g : α→Bool) :
    Packed.digits 16 (xs.map f) &&& Packed.digits 16 (xs.map g)=Packed.digits 16 (xs.map fun a => f a && g a) := by
  have slot (h : α→Bool) (i : Nat) : (Packed.digits 16 (xs.map h)).testBit i =
      (((xs[i/16]?.map h).getD false).toNat).testBit (i%16) := by
    rw [←packed_bools,digit_at]
    · unfold atN
      simp only [List.getElem?_map]
      cases xs[i/16]? <;> rfl
    · intro y hy; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      have := Bool.toNat_lt b; omega
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and,slot,slot,slot]
  cases eq : xs[i/16]? with
  | none => simp
  | some a =>
    simp only [Option.map_some,Option.getD_some]
    by_cases hi : i%16=0
    · rw [hi]; cases f a <;> cases g a <;> decide
    · rw [low _ _ hi,low _ _ hi,low _ _ hi]; rfl

theorem count_le (l : List α) (f : α→Bool) : Packed.digits 16 (l.map f)%65535≤l.countP f := by
  have eq : Packed.digits 16 (l.map f)%65535=l.countP f%65535 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [←packed_bools,List.map_cons,List.map_cons,pack,Nat.shiftLeft_eq,packed_bools]
      change (Packed.digits 16 (xs.map f)*65536+(f x).toNat)%65535=_
      have reduce (v b : Nat) : (v*65536+b)%65535=(v+b)%65535 := by
        rw [show v*65536+b=65535*v+(v+b) by omega,Nat.mul_add_mod]
      rw [reduce,←Nat.mod_add_mod,ih,Nat.mod_add_mod]
      cases hb : f x <;> simp [hb]
  rw [eq]; exact Nat.mod_le _ _

end MMSConjecture.PoolDigits
