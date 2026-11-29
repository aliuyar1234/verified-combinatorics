import MMSConjecture.GroupFamily

namespace MMSConjecture.GroupScheme

structure Kind where
  pairs : Nat
  singles : Nat
  copies : Nat
  deriving DecidableEq

structure Design where
  pairs : Nat
  singles : Nat
  target : Nat
  digits : Nat
  kinds : List Kind

abbrev Box (m u : Nat) := List (Fin m) × List (Fin u)

def choices (m u p s : Nat) : List (Box m u) :=
  (sublistsOfLen p (List.finRange m)).flatMap fun x =>
    (sublistsOfLen s (List.finRange u)).map fun y => (x,y)

def weight {m u} (a : Fin m → Int) (b : Fin u → Int) (e : Box m u) : Int :=
  subsetSum a e.1 + subsetSum b e.2

def score (d : Design) (a : Fin d.pairs → Int) (b : Fin d.singles → Int) :=
  (d.kinds.map fun c => c.copies*(choices d.pairs d.singles c.pairs c.singles).countP
    (fun e => decide (0≤weight a b e))).sum

def Descending {n : Nat} (w : Fin n → Int) : Prop := ∀ i j, i≤j → w j≤w i

private theorem sorted_weights {n : Nat} (w : Fin n → Int) :
    ∃ v : Fin n → Int, Descending v ∧ ((List.finRange n).map v).Perm ((List.finRange n).map w) := by
  let xs := (List.finRange n).map w
  let ys := xs.mergeSort (fun a b => decide (a≥b))
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have hl : ys.length=n := by simpa [xs] using hp.length_eq
  have sorted : ys.Pairwise (· ≥ ·) := by
    have h := List.pairwise_mergeSort (le:=fun a b : Int => decide (a≥b))
      (fun a b c hab hbc => by simp_all; omega) (fun a b => by simp; omega) xs
    simpa [ys] using h
  let v : Fin n → Int := fun i => ys[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq hl.symm))
  refine ⟨v,?_,?_⟩
  · intro i j hij
    by_cases he : i=j
    · simp [he]
    · exact List.pairwise_iff_getElem.mp sorted i.val j.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq hl.symm)) (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_eq hl.symm)) (by omega)
  · have e : (List.finRange n).map v=ys := by
      apply List.ext_getElem
      · simp [hl]
      · intro i hi hj; simp [v]
    rwa [e]

private theorem select_perm (f : Int → Nat) {x y : List Int} (hp : x.Perm y) (k : Nat) (t : Int) :
    selectValue f k x t=selectValue f k y t := by
  induction hp generalizing k t with
  | nil => rfl
  | cons a hp ih => cases k with
    | zero => rfl
    | succ k => simp only [selectValue,ih]
  | swap a b xs => cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => simp only [selectValue]; omega
      | succ k => simp only [selectValue]; rw [show t+b+a=t+a+b by omega]; omega
  | trans _ _ h g => exact (h _ _).trans (g _ _)

private theorem sum_select (xs : List α) (w : α → Int) (f : Int → Nat) (k : Nat) (t : Int) :
    ((sublistsOfLen k xs).map (fun e => f (t+(e.map w).sum))).sum =
      selectValue f k (xs.map w) t := by
  induction xs generalizing k t with
  | nil => cases k <;> simp [sublistsOfLen,selectValue]
  | cons a xs ih => cases k with
    | zero => simp [sublistsOfLen,selectValue]
    | succ k =>
      simp only [sublistsOfLen,List.map_cons,List.map_append,List.sum_append,List.map_map,
        Function.comp_def,List.sum_cons,←Int.add_assoc,selectValue,ih]

private theorem count_sum (xs : List α) (f : α → Bool) :
    xs.countP f=(xs.map (fun a => (f a).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]; omega

private def hit (x : Int) := (decide (0≤x)).toNat

private theorem choice_count {m u : Nat} (a : Fin m → Int) (b : Fin u → Int) (p s : Nat) :
    (choices m u p s).countP (fun e => decide (0≤weight a b e)) =
    selectValue (fun z => selectValue hit s ((List.finRange u).map b) z)
      p ((List.finRange m).map a) 0 := by
  unfold choices
  rw [List.countP_flatMap,←sum_select]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply]
  rw [List.countP_map,count_sum,←sum_select]
  simp [hit,weight,subsetSum] <;> rfl

private theorem score_perm (d : Design) {a c : Fin d.pairs → Int} {b e : Fin d.singles → Int}
    (ha : ((List.finRange d.pairs).map a).Perm ((List.finRange d.pairs).map c))
    (hb : ((List.finRange d.singles).map b).Perm ((List.finRange d.singles).map e)) : score d a b=score d c e := by
  unfold score; apply congrArg List.sum; apply List.map_congr_left
  intro kind hk
  rw [choice_count,choice_count,select_perm _ ha]
  have inner : (fun z => selectValue hit kind.singles ((List.finRange d.singles).map b) z) =
      (fun z => selectValue hit kind.singles ((List.finRange d.singles).map e) z) := by
    funext z; exact select_perm _ hb _ _
  rw [inner]

def labels (m u : Nat) : List (Fin (m+u)) :=
  ((List.finRange m).map (Fin.castAdd u)).flatMap (List.replicate 2) ++ (List.finRange u).map (Fin.natAdd m)

private def group {m u} (e : Box m u) : List (Fin (m+u)) :=
  e.1.map (Fin.castAdd u) ++ e.2.map (Fin.natAdd m)

private def family (d : Design) : List (List (Fin (d.pairs+d.singles))) :=
  d.kinds.flatMap (fun c => (List.replicate c.copies ((choices d.pairs d.singles c.pairs c.singles).map group)).flatten)

private theorem repeat_count (d : Nat) (xs : List α) (f : α → Bool) :
    (List.replicate d xs).flatten.countP f = d*xs.countP f := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ,ih,List.countP_append,Nat.succ_mul,Nat.add_comm]

private theorem repeat_length (d : Nat) (xs : List α) :
    (List.replicate d xs).flatten.length=d*xs.length := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

private theorem sublist_spec {xs s : List α} {k : Nat} (h : s ∈ sublistsOfLen k xs) :
    s.Sublist xs ∧ s.length=k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons a xs ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      rcases List.mem_append.mp h with hl|hr
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
        have hh := ih ht; exact ⟨hh.1.cons_cons _,by simp [hh.2]⟩
      · have hh := ih hr; exact ⟨hh.1.cons _,hh.2⟩

private theorem member_count [DecidableEq α] (slots : List α) (vs : List α) (nd : vs.Nodup) :
    slots.countP vs.contains=(vs.map (fun v => slots.countP (· == v))).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := List.nodup_cons.mp nd
    have sep (xs : List α) : xs.countP (v::vs).contains=xs.countP (· == v)+xs.countP vs.contains := by
      induction xs with
      | nil => simp
      | cons x xs hx =>
        by_cases eq : x=v
        · subst x; simp [h.1,hx]; omega
        · by_cases hm : x∈vs <;> simp [eq,hm,hx] <;> omega
    rw [sep,ih h.2]; rfl

private theorem constant_sum (xs : List α) (f : α → Nat) (c : Nat) (h : ∀a,f a=c) :
    (xs.map f).sum=c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.mul_succ,Nat.add_comm]

structure Admissible (d : Design) : Prop where
  pairs_pos : 0<d.pairs
  singles_pos : 0<d.singles
  digits_pos : 0<d.digits
  target_pos : 0<d.target
  large : 8≤2*d.pairs+d.singles
  arity : ∀ c∈d.kinds, 2*c.pairs+c.singles=8 ∧ c.singles≤d.singles
  number : ((d.kinds.map (fun c => c.copies * (binom d.pairs c.pairs * binom d.singles c.singles))).sum)*8 =
    (2*d.pairs+d.singles)*d.target
  length : (labels d.pairs d.singles).length=2*d.pairs+d.singles
  indices : (List.finRange (d.pairs+d.singles)) =
    (List.finRange d.pairs).map (Fin.castAdd d.singles) ++ (List.finRange d.singles).map (Fin.natAdd d.pairs)
  pair_count : ∀ i : Fin d.pairs, (labels d.pairs d.singles).countP (· == Fin.castAdd d.singles i)=2
  single_count : ∀ i : Fin d.singles, (labels d.pairs d.singles).countP (· == Fin.natAdd d.pairs i)=1

private theorem choice_length (m u p s : Nat) :
    (choices m u p s).length=binom m p*binom u s := by
  simp only [choices,List.length_flatMap,List.length_map]
  rw [←kSubsets_length m p, Nat.mul_comm]
  apply constant_sum; intro t; simp [kSubsets_length]

private theorem family_count (d : Design) (w : Fin (d.pairs+d.singles) → Int) :
    (family d).countP (fun g => decide (0≤subsetSum w g))=
    score d (w ∘ Fin.castAdd d.singles) (w ∘ Fin.natAdd d.pairs) := by
  simp only [family,score,List.countP_flatMap,Function.comp_def,repeat_count,List.countP_map,
    weight,group,subsetSum,List.map_append,List.sum_append,List.map_map] <;> rfl

private theorem group_total (d : Design) (ok : Admissible d) (w : Fin (d.pairs+d.singles) → Int) :
    totalSum (w ∘ Fin.castAdd d.singles)+totalSum (w ∘ Fin.natAdd d.pairs)=totalSum w := by
  simp only [totalSum,ok.indices,List.map_append,List.sum_append,List.map_map]

private theorem legal (d : Design) (ok : Admissible d) (g : List (Fin (d.pairs+d.singles)))
    (hg : g∈family d) : g.Nodup ∧ (labels d.pairs d.singles).countP g.contains=8 := by
  obtain ⟨c,hc,hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨v,hv,hm⟩ := List.mem_flatten.mp hg
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x,hx,q⟩ := List.mem_flatMap.mp he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp q
  have a := sublist_spec hx
  have b := sublist_spec hy
  have sub : (group (x,y)).Sublist ((List.finRange d.pairs).map (Fin.castAdd d.singles) ++
      (List.finRange d.singles).map (Fin.natAdd d.pairs)) :=
    (a.1.map _).append (b.1.map _)
  rw [←ok.indices] at sub
  have nd := sub.nodup (List.nodup_finRange _)
  refine ⟨nd,?_⟩
  rw [member_count _ _ nd]
  simp only [group,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rw [constant_sum x _ 2 ok.pair_count,constant_sum y _ 1 ok.single_count,a.2,b.2,Nat.one_mul]
  exact (ok.arity _ hc).1

theorem of_sorted_score (d : Design) (ok : Admissible d)
    (h : ∀ a b, Descending a → Descending b → 0≤totalSum a+totalSum b → d.target≤score d a b) :
    MMSHolds (2*d.pairs+d.singles) 8 := by
  apply GroupFamily.of_family (labels d.pairs d.singles) (family d) (d:=d.target) ok.length (by decide) ok.large ok.target_pos
  · intro g hg; exact (legal d ok g hg).1
  · intro g hg; exact (legal d ok g hg).2
  · simpa only [family,List.length_flatMap,Function.comp_def,repeat_length,List.length_map,choice_length] using ok.number
  · intro w hw
    obtain ⟨a,ha,pa⟩ := sorted_weights (w ∘ Fin.castAdd d.singles)
    obtain ⟨b,hb,pb⟩ := sorted_weights (w ∘ Fin.natAdd d.pairs)
    have ht := group_total d ok w
    rw [family_count,←score_perm d pa pb]
    apply h _ _ ha hb
    unfold totalSum at *
    rw [int_sum_perm pa,int_sum_perm pb]; omega

end MMSConjecture.GroupScheme
