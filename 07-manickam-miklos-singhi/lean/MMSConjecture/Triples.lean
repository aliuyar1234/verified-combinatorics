import MMSConjecture.Extension

namespace MMSConjecture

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

private def closureSize {n : Nat} (k : Nat) (tops : List (List (Fin n))) :=
  (sublistsOfLen k (List.finRange n)).countP (fun s => tops.any (dominated s))

private theorem shift_bound {n k : Nat} {w : Fin n → Int}
    (hs : ∀ i j, i ≤ j → w j ≤ w i) (tops : List (List (Fin n)))
    (h : ∀ t ∈ tops, 0 ≤ subsetSum w t) : closureSize k tops ≤ nonnegKSubsetCount k w := by
  unfold nonnegKSubsetCount
  rw [←List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro s _ hhit
  obtain ⟨t,ht,hd⟩ := List.any_eq_true.mp hhit
  exact decide_eq_true (Int.le_trans (h _ ht) (sum_dominates w hs s t hd))

theorem sorted_indices {n k : Nat}
    (h : ∀ w : Fin n → Int, (∀ i j, i ≤ j → w j ≤ w i) → 0 ≤ totalSum w →
      binom (n-1) (k-1) ≤ nonnegKSubsetCount k w) : MMSHolds n k := by
  apply mms_of_sorted
  intro ws hl hs hsum
  subst n
  have eq := list_weights ws
  have hh := h ws.get (by
    intro i j hij
    by_cases he : i=j
    · simp [he]
    · exact List.pairwise_iff_getElem.mp hs i.val j.val i.isLt j.isLt (by omega))
    (by simpa only [totalSum,eq] using hsum)
  rwa [←count_weights,eq] at hh

theorem forced_negative {n k : Nat} {w : Fin n → Int}
    (hs : ∀ i j, i ≤ j → w j ≤ w i) (hno : ¬ binom (n-1) (k-1) ≤ nonnegKSubsetCount k w)
    (known : List (List (Fin n))) (candidate : List (Fin n))
    (positive : ∀ t ∈ known, 0 ≤ subsetSum w t)
    (enough : binom (n-1) (k-1) ≤ closureSize k (candidate::known)) :
    subsetSum w candidate < 0 := by
  apply Classical.byContradiction; intro hn
  apply hno
  apply Nat.le_trans enough (shift_bound hs _ ?_)
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · omega
  · exact positive _ ht

-- Count a dominance box for every suffix of the ordered ground set.
private def suffixTable (f : List α → Nat) : List α → List Nat
  | [] => [f []]
  | a::xs => f (a::xs) :: suffixTable f xs

private def scanBox {n} (b : Fin n) : List (Fin n) → List Nat → List Nat
  | a::xs, v::vs =>
    let next := scanBox b xs vs
    (next.headD 0 + (if a≤b then v else 0))::next
  | _, _ => [0]

private def boxTable {n} (xs : List (Fin n)) : List (Fin n) → List Nat
  | [] => List.replicate (xs.length+1) 1
  | b::t => scanBox b xs (boxTable xs t).tail

private def singleBox {n} (t xs : List (Fin n)) :=
  (sublistsOfLen t.length xs).countP (fun s => dominated s t)

private theorem boxTable_eq {n} (xs t : List (Fin n)) :
    boxTable xs t = suffixTable (singleBox t) xs := by
  induction t with
  | nil =>
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa [boxTable,suffixTable,singleBox,sublistsOfLen,dominated,List.replicate_succ] using ih
  | cons b t ih =>
    simp only [boxTable,ih]
    clear ih
    induction xs with
    | nil => rfl
    | cons a xs ihx =>
      have ht : (suffixTable (singleBox t) (a::xs)).tail =
          singleBox t xs :: (suffixTable (singleBox t) xs).tail := by cases xs <;> rfl
      have head : (suffixTable (singleBox (b::t)) xs).headD 0=singleBox (b::t) xs := by cases xs <;> rfl
      rw [ht,scanBox,ihx,head,suffixTable]
      congr 1
      by_cases h : a≤b <;>
        simp [h,singleBox,sublistsOfLen,List.countP_append,List.countP_map,Function.comp_def,dominated,Nat.add_comm]

private def meetBox {n} (t u : List (Fin n)) := List.zipWith (fun a b => if a≤b then a else b) t u

private theorem meetBox_test {n} {t u : List (Fin n)} (h : t.length=u.length) (s : List (Fin n)) :
    dominated s (meetBox t u) = (dominated s t && dominated s u) := by
  induction t generalizing u s with
  | nil => cases u <;> cases s <;> simp_all [meetBox,dominated]
  | cons a t ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      cases s with
      | nil => rfl
      | cons x s =>
        have ht := ih (u:=u) (by simpa using h) s
        have hh : decide (x≤(if a≤b then a else b)) = (decide (x≤a) && decide (x≤b)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          split <;> omega
        simp only [meetBox,List.zipWith_cons_cons,dominated] at ht ⊢
        rw [hh,ht]
        simp only [Bool.and_assoc,Bool.and_left_comm]

private theorem count_union (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) + xs.countP (fun x => f x && g x) =
      xs.countP f+xs.countP g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> cases j : g x <;> simp [h,j] <;> omega

private def unionFuel {n} (xs : List (Fin n)) : Nat → List (List (Fin n)) → Nat
  | fuel+1, t::ts => (boxTable xs t).headD 0 + unionFuel xs fuel ts -
      unionFuel xs fuel (ts.map (meetBox t))
  | _, _ => 0

private def fastUnion {n} (xs : List (Fin n)) (ts : List (List (Fin n))) := unionFuel xs ts.length ts

private theorem fastUnion_eq {n} (xs : List (Fin n)) (k : Nat) (ts : List (List (Fin n)))
    (h : ∀ t ∈ ts, t.length=k) :
    fastUnion xs ts=(sublistsOfLen k xs).countP (fun s => ts.any (dominated s)) := by
  cases ts with
  | nil => simp [fastUnion,unionFuel]
  | cons t ts =>
    have ht := h t (by simp)
    have len (u) (hu : u ∈ ts) := h u (by simp [hu])
    have hmeet : ∀ u ∈ ts.map (meetBox t), u.length=k := by
      intro u hu; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      simp [meetBox,ht,len _ hv]
    have hrec : fastUnion xs (t::ts) = (boxTable xs t).headD 0 + fastUnion xs ts - fastUnion xs (ts.map (meetBox t)) := by simp [fastUnion,unionFuel]
    rw [hrec,fastUnion_eq xs k ts len,fastUnion_eq xs k _ hmeet,boxTable_eq]
    have head : (suffixTable (singleBox t) xs).headD 0=singleBox t xs := by cases xs <;> rfl
    rw [head,singleBox,ht]
    have eq (s) : (ts.map (meetBox t)).any (dominated s) =
        (dominated s t && ts.any (dominated s)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_map,Bool.and_eq_true]
      constructor
      · rintro ⟨_,⟨v,hv,rfl⟩,hd⟩
        rw [meetBox_test (ht.trans (len v hv).symm),Bool.and_eq_true] at hd
        exact ⟨hd.1,v,hv,hd.2⟩
      · rintro ⟨hd,v,hv,hv'⟩
        exact ⟨meetBox t v,⟨v,hv,rfl⟩,by rw [meetBox_test (ht.trans (len v hv).symm),hd,hv']; rfl⟩
    simp only [eq,List.any_cons]
    have := count_union (sublistsOfLen k xs) (fun s => dominated s t) (fun s => ts.any (dominated s))
    omega
termination_by ts.length

/-- A suffix table and inclusion-exclusion give a kernel-computable dominance certificate. -/
theorem forced_negative_fast {n k : Nat} {w : Fin n → Int}
    (hs : ∀ i j, i ≤ j → w j ≤ w i) (hno : ¬ binom (n-1) (k-1) ≤ nonnegKSubsetCount k w)
    (known : List (List (Fin n))) (candidate : List (Fin n))
    (positive : ∀ t ∈ known, 0 ≤ subsetSum w t)
    (lengths : ∀ t ∈ candidate::known, t.length=k)
    (enough : binom (n-1) (k-1) ≤ fastUnion (List.finRange n) (candidate::known)) :
    subsetSum w candidate < 0 := by
  apply forced_negative hs hno known candidate positive
  rwa [fastUnion_eq _ _ _ lengths] at enough

/-- The exact size of a union of dominance boxes. -/
def dominanceCount {n : Nat} (tops : List (List (Fin n))) := fastUnion (List.finRange n) tops

theorem dominance_negative {n k : Nat} {w : Fin n → Int}
    (hs : ∀ i j, i≤j → w j≤w i) (hno : ¬ binom (n-1) (k-1)≤nonnegKSubsetCount k w)
    (s : List (Fin n)) (known : List (List (Fin n)))
    (positives : ∀ t ∈ known, 0≤subsetSum w t)
    (lengths : ∀ t ∈ s::known, t.length=k)
    (enough : binom (n-1) (k-1)≤dominanceCount (s::known)) : subsetSum w s<0 :=
  forced_negative_fast hs hno known s positives lengths enough

-- Pack one membership bit per base-2^d digit. Modulo 2^d-1 the digit
-- positions all have weight one, so the remainder is a lower bound on
-- the population count. Bitwise OR computes exact unions.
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

/-- Digit mask for the part of a box whose first index is zero. -/
def starMask {n : Nat} (d : Nat) (box : List (Fin n)) :=
  ((packedTable d (List.finRange n).tail box.tail).headD (0,0)).2

def nonstarCount {n : Nat} (box : List (Fin n)) := (boxTable (List.finRange n).tail box).headD 0

def starUnion {n : Nat} (k d : Nat) (known : List (List (Fin n))) :=
  encode d ((sublistsOfLen k (List.finRange n).tail).map (fun s => known.any (fun p => dominated s p.tail)))

theorem starUnion_nil {n} (k d : Nat) : starUnion (n:=n) k d []=0 := by
  simp only [starUnion,List.any_nil]; apply encode_false

theorem starUnion_cons {n k} (d : Nat) (p : List (Fin n)) (pos : List (List (Fin n)))
    (hp : p.length=k+1) : starUnion k d (p::pos)=starMask d p ||| starUnion k d pos := by
  have he : ((packedTable d (List.finRange n).tail p.tail).headD (0,0)).2 =
      (boxDigits d p.tail (List.finRange n).tail).2 := by
    rw [packed_eq]; cases (List.finRange n).tail <;> rfl
  simp only [starUnion,List.any_cons,starMask,he,boxDigits]
  rw [show p.tail.length=k by simp; omega]
  exact encode_or _ _ _ _

theorem star_negative {n k d : Nat} {w : Fin (n+1) → Int} (hd : 0<d)
    (hs : ∀ i j, i≤j → w j≤w i) (hno : ¬ binom n k≤nonnegKSubsetCount (k+1) w)
    (s : List (Fin (n+1))) (known : List (List (Fin (n+1)))) (hsize : s.length=k+1)
    (hp : ∀ p ∈ known, p.length=k+1 ∧ 0≤subsetSum w p)
    (enough : binom n k ≤ nonstarCount s+(starMask d s ||| starUnion k d known)%(2^d-1)) :
    subsetSum w s<0 := by
  apply Classical.byContradiction; intro hn; apply hno
  let xs := (List.finRange (n+1)).tail
  have hx : List.finRange (n+1)=0::xs := by simp [xs,List.finRange_succ]
  let pred := fun t => (s::known).any (fun p => dominated t p.tail)
  let stars := sublistsOfLen k xs
  rw [←starUnion_cons d s known hsize] at enough
  have rem := encode_count hd stars pred
  change starUnion k d (s::known)%(2^d-1)=stars.countP pred%(2^d-1) at rem
  have excess : nonstarCount s=(sublistsOfLen (k+1) xs).countP (fun t => dominated t s) := by
    unfold nonstarCount; rw [boxTable_eq]
    have h : (suffixTable (singleBox s) xs).headD 0=singleBox s xs := by cases xs <;> rfl
    rw [show (List.finRange (n+1)).tail=xs from rfl,h]; simp [singleBox,hsize]
  rw [rem,excess] at enough
  have h := Nat.mod_le (stars.countP pred) (2^d-1)
  have result := shift_bound (k:=k+1) hs (s::known) (by
    intro p hm; rcases List.mem_cons.mp hm with rfl|hm <;> first | omega | exact (hp _ hm).2)
  change (sublistsOfLen (k+1) (List.finRange (n+1))).countP _ ≤ _ at result
  rw [hx,sublistsOfLen,List.countP_append,List.countP_map] at result
  have a : stars.countP pred≤stars.countP (fun t => (s::known).any (dominated (0::t))) := by
    apply List.countP_mono_left; intro t _ ht
    obtain ⟨p,hm,hd'⟩ := List.any_eq_true.mp ht
    apply List.any_eq_true.mpr ⟨p,hm,?_⟩
    have len : p.length=k+1 := by rcases List.mem_cons.mp hm with rfl|hm; exact hsize; exact (hp _ hm).1
    cases p with
    | nil => simp at len
    | cons v p => simpa [dominated,Fin.zero_le] using hd'
  have b : (sublistsOfLen (k+1) xs).countP (fun t => dominated t s)≤
      (sublistsOfLen (k+1) xs).countP (fun t => (s::known).any (dominated t)) := by
    apply List.countP_mono_left; intro t _ ht; simp [ht]
  dsimp only [Function.comp_def] at result
  change stars.countP _+_ ≤ _ at result
  omega

/-- A packed membership mask on the full ground set. -/
def fullMask {n : Nat} (d : Nat) (box : List (Fin n)) :=
  ((packedTable d (List.finRange n) box).headD (0,0)).2

def fullUnion {n : Nat} (d : Nat) : List (List (Fin n)) → Nat
  | [] => 0
  | p::pos => fullMask d p ||| fullUnion d pos

private theorem fullUnion_eq {n k} (d : Nat) (pos : List (List (Fin n)))
    (len : ∀ p ∈ pos, p.length=k) :
    fullUnion d pos=encode d ((sublistsOfLen k (List.finRange n)).map (fun s => pos.any (dominated s))) := by
  induction pos with
  | nil => simp only [fullUnion,List.any_nil]; exact (encode_false _ _).symm
  | cons p pos ih =>
    have h : ((packedTable d (List.finRange n) p).headD (0,0)).2 =
        (boxDigits d p (List.finRange n)).2 := by rw [packed_eq]; cases List.finRange n <;> rfl
    simp only [fullUnion,fullMask,h,boxDigits,len p (by simp),List.any_cons,encode_or]
    rw [ih (fun _ hm => len _ (by simp [hm]))]

theorem full_negative {n k d : Nat} {w : Fin n → Int} (hd : 0<d)
    (hs : ∀ i j, i≤j → w j≤w i) (hno : ¬ binom (n-1) (k-1)≤nonnegKSubsetCount k w)
    (s : List (Fin n)) (known : List (List (Fin n))) (hsize : s.length=k)
    (hp : ∀ p ∈ known, p.length=k ∧ 0≤subsetSum w p)
    (enough : binom (n-1) (k-1) ≤ (fullMask d s ||| fullUnion d known)%(2^d-1)) : subsetSum w s<0 := by
  apply forced_negative hs hno known s (fun _ h => (hp _ h).2)
  change _ ≤ (fullUnion d (s::known))%(2^d-1) at enough
  rw [fullUnion_eq (k:=k) d _ (by intro p h; rcases List.mem_cons.mp h with rfl|h; exact hsize; exact (hp _ h).1),
      encode_count hd] at enough
  exact Nat.le_trans enough (Nat.mod_le _ _)

/-- Binary encoding of an ordered list of truth values, least significant first. -/
def binaryEncoding (bs : List Bool) := encode 1 bs

theorem full_negative_via_count {n k : Nat} {w : Fin n → Int} (counter : Nat → Nat)
    (valid : ∀ bs, counter (binaryEncoding bs)≤bs.countP id)
    (hs : ∀ i j, i≤j → w j≤w i) (hno : ¬ binom (n-1) (k-1)≤nonnegKSubsetCount k w)
    (s : List (Fin n)) (known : List (List (Fin n))) (hsize : s.length=k)
    (hp : ∀ p ∈ known, p.length=k ∧ 0≤subsetSum w p)
    (enough : binom (n-1) (k-1) ≤ counter (fullMask 1 s ||| fullUnion 1 known)) : subsetSum w s<0 := by
  apply forced_negative hs hno known s (fun _ h => (hp _ h).2)
  change _ ≤ counter (fullUnion 1 (s::known)) at enough
  rw [fullUnion_eq (k:=k) 1 _ (by intro p h; rcases List.mem_cons.mp h with rfl|h; exact hsize; exact (hp _ h).1)] at enough
  have h := valid ((sublistsOfLen k (List.finRange n)).map (fun t => (s::known).any (dominated t)))
  apply Nat.le_trans enough
  simpa [binaryEncoding,closureSize,List.countP_map,Function.comp_def] using h

set_option maxRecDepth 16384

private theorem triples_13 : MMSHolds 13 3 := by
  apply sorted_indices
  intro w hs hsum
  change 0 ≤ w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + 0)))))))))))) at hsum
  have h0 := hs 0 1 (by decide)
  have h1 := hs 1 2 (by decide)
  have h2 := hs 2 3 (by decide)
  have h3 := hs 3 4 (by decide)
  have h4 := hs 4 5 (by decide)
  have h5 := hs 5 6 (by decide)
  have h6 := hs 6 7 (by decide)
  have h7 := hs 7 8 (by decide)
  have h8 := hs 8 9 (by decide)
  have h9 := hs 9 10 (by decide)
  have h10 := hs 10 11 (by decide)
  have h11 := hs 11 12 (by decide)
  by_cases hb : 0 ≤ w 0+w 7+w 12
  · apply Classical.byContradiction; intro hno
    have hu0 := forced_negative hs hno [[0,7,12]] [0,11,12] (by intro t ht; simp at ht; subst t; simp [subsetSum]; omega) (by decide)
    have hu1 := forced_negative hs hno [[0,7,12]] [1,4,7] (by intro t ht; simp at ht; subst t; simp [subsetSum]; omega) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at *
    omega
  · apply Classical.byContradiction; intro hno
    have hu1 := forced_negative hs hno [] [1,5,11] (by simp) (by decide)
    have hu2 := forced_negative hs hno [] [1,6,10] (by simp) (by decide)
    have hu3 := forced_negative hs hno [] [2,4,11] (by simp) (by decide)
    have hu4 := forced_negative hs hno [] [2,5,9] (by simp) (by decide)
    have hu5 := forced_negative hs hno [] [3,6,8] (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at *
    omega
private theorem triples_14 : MMSHolds 14 3 := by
  apply sorted_indices
  intro w hs hsum
  change 0 ≤ w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + (w 13 + 0))))))))))))) at hsum
  have h0 := hs 0 1 (by decide)
  have h1 := hs 1 2 (by decide)
  have h2 := hs 2 3 (by decide)
  have h3 := hs 3 4 (by decide)
  have h4 := hs 4 5 (by decide)
  have h5 := hs 5 6 (by decide)
  have h6 := hs 6 7 (by decide)
  have h7 := hs 7 8 (by decide)
  have h8 := hs 8 9 (by decide)
  have h9 := hs 9 10 (by decide)
  have h10 := hs 10 11 (by decide)
  have h11 := hs 11 12 (by decide)
  have h12 := hs 12 13 (by decide)
  by_cases hb : 0 ≤ w 0+w 11+w 13
  · apply Classical.byContradiction; intro hno
    have hu0 := forced_negative hs hno [[0,11,13]] [0,12,13] (by intro t ht; simp at ht; subst t; simp [subsetSum]; omega) (by decide)
    have hu1 := forced_negative hs hno [[0,11,13]] [1,2,3] (by intro t ht; simp at ht; subst t; simp [subsetSum]; omega) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at *
    omega
  · apply Classical.byContradiction; intro hno
    have hu1 := forced_negative hs hno [] [1,5,12] (by simp) (by decide)
    have hu2 := forced_negative hs hno [] [1,8,10] (by simp) (by decide)
    have hu3 := forced_negative hs hno [] [2,4,12] (by simp) (by decide)
    have hu4 := forced_negative hs hno [] [2,5,10] (by simp) (by decide)
    have hu5 := forced_negative hs hno [] [2,7,9] (by simp) (by decide)
    have hu6 := forced_negative hs hno [] [3,6,9] (by simp) (by decide)
    have hu7 := forced_negative hs hno [] [4,7,8] (by simp) (by decide)
    simp only [subsetSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at *
    omega

/-- Every list of length at least twelve satisfies MMS for triples. -/
theorem mms_triples {n : Nat} (hn : 12 ≤ n) : MMSHolds n 3 := by
  apply (mms_window_iff 3 (by decide)).mpr _ n hn
  intro m hl hu
  rcases (show m=13 ∨ m=14 by omega) with rfl|rfl
  · exact triples_13
  · exact triples_14

end MMSConjecture
