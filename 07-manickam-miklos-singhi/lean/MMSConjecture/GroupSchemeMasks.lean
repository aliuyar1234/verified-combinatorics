import MMSConjecture.GroupScheme

namespace MMSConjecture.GroupScheme

private def dominated {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [], [] => true
  | a::s, b::t => decide (a ≤ b) && dominated s t
  | _, _ => false

private theorem sum_dominates {n : Nat} (w : Fin n → Int)
    (hs : ∀ i j, i ≤ j → w j ≤ w i) (s t : List (Fin n)) (h : dominated s t) :
    subsetSum w t ≤ subsetSum w s := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [dominated,subsetSum]
  | cons a s ih =>
    cases t with
    | nil => simp [dominated] at h
    | cons b t =>
      simp only [dominated,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Int.add_le_add (hs _ _ h.1) (ih _ h.2)

private def encode (d : Nat) : List Bool → Nat
  | [] => 0
  | b::bs => (encode d bs <<< d) ||| b.toNat

private theorem encode_cons {d : Nat} (hd : 0<d) (b : Bool) (bs : List Bool) :
    encode d (b::bs)=2^d*encode d bs+b.toNat := by
  have hp : 2≤2^d := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤d by omega)
    simpa using h
  rw [encode,←Nat.shiftLeft_add_eq_or_of_lt (Nat.lt_of_lt_of_le (Bool.toNat_lt b) hp),Nat.shiftLeft_eq,Nat.mul_comm]

private theorem encode_append (d : Nat) (xs ys : List Bool) :
    encode d (xs++ys)=(encode d ys <<< (d*xs.length)) ||| encode d xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.cons_append,encode,ih,Nat.shiftLeft_or_distrib,List.length_cons,Nat.mul_succ,
      Nat.shiftLeft_add,Nat.or_assoc]

private theorem encode_or (d : Nat) (xs : List α) (f g : α → Bool) :
    encode d (xs.map (fun x => f x || g x))=encode d (xs.map f) ||| encode d (xs.map g) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    simp only [List.map_cons,encode,ih,Nat.shiftLeft_or_distrib]
    have h : (f x || g x).toNat=(f x).toNat ||| (g x).toNat := by cases f x <;> cases g x <;> rfl
    rw [h]; ac_rfl

private theorem encode_false (d : Nat) (l : List α) : encode d (l.map (fun _ => false))=0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [encode,ih]

private theorem encode_count {d : Nat} (hd : 0<d) (l : List α) (f : α → Bool) :
    encode d (l.map f)%(2^d-1)=(l.countP f)%(2^d-1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,encode_cons hd]
    have hbase : 2^d-1+1=2^d := by have : 0<2^d := Nat.pow_pos (by decide : 0<2); omega
    have h (v b : Nat) : (2^d*v+b)%(2^d-1)=(v+b)%(2^d-1) := by
      conv => lhs; arg 1; rw [←hbase,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
      rw [Nat.mul_add_mod]
    rw [h,←Nat.mod_add_mod,ih,Nat.mod_add_mod]
    cases hv : f x <;> simp [hv]

private def packedScan {n} (d : Nat) (b : Fin n) : List (Fin n) → List (Nat × Nat) → List (Nat × Nat)
  | a::xs, v::vs =>
    let more := packedScan d b xs vs
    let old := more.headD (0,0)
    (old.1+v.1,(old.2 <<< (d*v.1)) ||| (if a≤b then v.2 else 0))::more
  | _, _ => [(0,0)]

private def packedTable {n} (d : Nat) (xs : List (Fin n)) : List (Fin n) → List (Nat × Nat)
  | [] => List.replicate (xs.length+1) (1,1)
  | b::t => packedScan d b xs (packedTable d xs t).tail

private def suffixPairs (f : List α → Nat × Nat) : List α → List (Nat × Nat)
  | [] => [f []]
  | a::xs => f (a::xs)::suffixPairs f xs

private def boxDigits {n} (d : Nat) (t xs : List (Fin n)) :=
  let sets := sublistsOfLen t.length xs
  (sets.length, encode d (sets.map (fun s => dominated s t)))

private theorem packed_eq {n} (d : Nat) (xs t : List (Fin n)) :
    packedTable d xs t = suffixPairs (boxDigits d t) xs := by
  induction t with
  | nil =>
    induction xs with
    | nil => simp [packedTable,suffixPairs,boxDigits,sublistsOfLen,dominated,encode]
    | cons a xs ih => simpa [packedTable,suffixPairs,boxDigits,sublistsOfLen,dominated,encode,List.replicate_succ] using ih
  | cons b t ih =>
    simp only [packedTable,ih]; clear ih
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ht : (suffixPairs (boxDigits d t) (a::xs)).tail =
          boxDigits d t xs :: (suffixPairs (boxDigits d t) xs).tail := by cases xs <;> rfl
      have head : (suffixPairs (boxDigits d (b::t)) xs).headD (0,0)=boxDigits d (b::t) xs := by cases xs <;> rfl
      rw [ht,packedScan,ih,head,suffixPairs]
      congr 1
      by_cases h : a≤b <;>
        simp [boxDigits,sublistsOfLen,List.map_append,List.map_map,Function.comp_def,encode_append,
          dominated,h,Nat.add_comm,encode_false]

private def boxMask {n : Nat} (d : Nat) (q : List (Fin n)) :=
  ((packedTable d (List.finRange n) q).headD (0,0)).2

private theorem box_mask_eq {n} (d k : Nat) (q : List (Fin n)) (len : q.length=k) :
    boxMask d q=encode d ((sublistsOfLen k (List.finRange n)).map (fun r => dominated r q)) := by
  unfold boxMask; rw [packed_eq]
  have e (xs : List (Fin n)) : (suffixPairs (boxDigits d q) xs).headD (0,0)=boxDigits d q xs := by cases xs <;> rfl
  rw [e]; simp [boxDigits,len]

private theorem encode_join {d : Nat} (hd : 0<d) (xs ys : List Bool) :
    encode d (xs++ys)=2^(d*xs.length)*encode d ys+encode d xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [List.cons_append,encode_cons hd,encode_cons hd,List.length_cons,Nat.mul_succ,Nat.pow_add,ih]
    grind only

private theorem rectangle {d : Nat} (hd : 0<d) (xs : List α) (ys : List β) (hy : 0<ys.length)
    (f : α → Bool) (g : β → Bool) :
    encode d (xs.flatMap (fun x => ys.map (fun y => f x && g y))) =
      encode (d*ys.length) (xs.map f)*encode d (ys.map g) := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,encode_join hd,encode_cons (Nat.mul_pos hd hy),List.length_map,ih]
    cases f x <;> simp [encode_false,Nat.add_mul,Nat.mul_assoc]

private def covers {m u} (c : Kind) (e t : Box m u) :=
  decide (t.1.length=c.pairs ∧ t.2.length=c.singles) && (dominated e.1 t.1 && dominated e.2 t.2)

private def rectangleMask (d : Design) (c : Kind) (t : Box d.pairs d.singles) :=
  if t.1.length=c.pairs ∧ t.2.length=c.singles then
    boxMask (d.digits*binom d.singles c.singles) t.1 * boxMask d.digits t.2 else 0

private theorem rectangle_eq (d : Design) (ok : Admissible d) (c : Kind) (hc : c∈d.kinds) (t : Box d.pairs d.singles) :
    rectangleMask d c t=encode d.digits ((choices d.pairs d.singles c.pairs c.singles).map (fun e => covers c e t)) := by
  let xs := sublistsOfLen c.pairs (List.finRange d.pairs)
  let ys := sublistsOfLen c.singles (List.finRange d.singles)
  have hy : ys.length=binom d.singles c.singles := kSubsets_length _ _
  have hpos : 0<ys.length := hy ▸ binom_pos _ _ (ok.arity _ hc).2
  by_cases valid : t.1.length=c.pairs ∧ t.2.length=c.singles
  · simp only [rectangleMask,ite_eq_left valid,box_mask_eq _ _ _ valid.1,box_mask_eq _ _ _ valid.2]
    rw [←hy,←rectangle ok.digits_pos xs ys hpos (fun x => dominated x t.1) (fun y => dominated y t.2)]
    simp [xs,ys,choices,covers,valid,List.map_flatMap,List.map_map,Function.comp_def]
  · simp [rectangleMask,valid,covers,encode_false]

private def maskKind (d : Design) (c : Kind) : List (Box d.pairs d.singles) → Nat
  | [] => 0
  | t::ts => rectangleMask d c t ||| maskKind d c ts

def unionMasks (d : Design) (xs : List (Box d.pairs d.singles)) :=
  d.kinds.map (fun c => maskKind d c xs)

def addMask (d : Design) (m : List Nat) (t : Box d.pairs d.singles) :=
  List.zipWith (fun c r => rectangleMask d c t ||| r) d.kinds m

theorem add_union (d : Design) (pos : List (Box d.pairs d.singles)) (t : Box d.pairs d.singles) :
    addMask d (unionMasks d pos) t=unionMasks d (t::pos) := by
  have e (cs : List Kind) :
      List.zipWith (fun c r => rectangleMask d c t ||| r) cs (cs.map (fun c => maskKind d c pos)) =
      cs.map (fun c => maskKind d c (t::pos)) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons,List.zipWith_cons_cons,maskKind,ih]
  exact e d.kinds

def estimate (d : Design) (m : List Nat) :=
  (List.zipWith (fun c r => c.copies*(r%(2^d.digits-1))) d.kinds m).sum

private theorem union_eq (d : Design) (ok : Admissible d) (c : Kind) (hc : c∈d.kinds)
    (pos : List (Box d.pairs d.singles)) :
    maskKind d c pos=encode d.digits ((choices d.pairs d.singles c.pairs c.singles).map (fun e => pos.any (covers c e))) := by
  induction pos with
  | nil => simp [maskKind,encode_false]
  | cons t pos ih => simp only [maskKind,ih,List.any_cons,encode_or,rectangle_eq d ok c hc]

private theorem cover_bound (d : Design) (ok : Admissible d) (c : Kind) (hc : c∈d.kinds)
    {a : Fin d.pairs → Int} {b : Fin d.singles → Int} (ha : Descending a) (hb : Descending b)
    (pos : List (Box d.pairs d.singles)) (hp : ∀ t∈pos,0≤weight a b t) :
    maskKind d c pos%(2^d.digits-1) ≤ (choices d.pairs d.singles c.pairs c.singles).countP (fun e => decide (0≤weight a b e)) := by
  rw [union_eq d ok c hc,encode_count ok.digits_pos]
  apply Nat.le_trans (Nat.mod_le _ _)
  apply List.countP_mono_left
  intro e _ hit
  obtain ⟨t,ht,h⟩ := List.any_eq_true.mp hit
  simp only [covers,Bool.and_eq_true] at h
  apply decide_eq_true
  exact Int.le_trans (hp t ht) (Int.add_le_add (sum_dominates a ha _ _ h.2.1) (sum_dominates b hb _ _ h.2.2))

theorem forced (d : Design) (ok : Admissible d) {a : Fin d.pairs → Int} {b : Fin d.singles → Int}
    (ha : Descending a) (hb : Descending b) (hno : ¬d.target≤score d a b)
    (pos : List (Box d.pairs d.singles)) (hp : ∀ t∈pos,0≤weight a b t) (t : Box d.pairs d.singles)
    (enough : d.target≤estimate d (addMask d (unionMasks d pos) t)) : weight a b t<0 := by
  apply Classical.byContradiction; intro hn
  have allpos : ∀ v∈t::pos,0≤weight a b v := by
    intro v hv; rcases List.mem_cons.mp hv with rfl|hv
    · omega
    · exact hp v hv
  apply hno; apply Nat.le_trans enough
  rw [add_union]
  have h (cs : List Kind) (hc : ∀ c∈cs,c∈d.kinds) :
      (List.zipWith (fun (c : Kind) (r : Nat) => c.copies*(r%(2^d.digits-1))) cs
        (cs.map (fun c => maskKind d c (t::pos)))).sum ≤
      (cs.map (fun c => c.copies*(choices d.pairs d.singles c.pairs c.singles).countP (fun e => decide (0≤weight a b e)))).sum := by
    induction cs with
    | nil => exact Nat.le_refl 0
    | cons c cs ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (cover_bound d ok c (hc c (by simp)) ha hb _ allpos))
        (ih (fun q hq => hc q (by simp [hq])))
  exact h d.kinds (fun _ h => h)

end MMSConjecture.GroupScheme
