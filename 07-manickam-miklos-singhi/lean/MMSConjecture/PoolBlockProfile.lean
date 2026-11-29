import MMSConjecture.PoolBlocks

namespace MMSConjecture.PoolBlocks
open PoolMixed PoolCredit

abbrev Profile := Nat × Nat

def profile (m : Mark) : Profile := (m.pos,m.neg)

def addProfile (a b : Profile) : Profile := (a.1+b.1,a.2+b.2)

def totalProfile (f : α→Profile) (s : List α) : Profile := ((s.map fun a => (f a).1).sum,(s.map fun a => (f a).2).sum)

def selections : Nat → List Profile → List Profile
  | 0, _ => [(0,0)]
  | _+1, [] => []
  | k+1, a::l => (selections k l).map (addProfile a) ++ selections (k+1) l

private theorem choices_profiles (l : List α) (f : α→Profile) (k : Nat) :
    (sublistsOfLen k l).map (totalProfile f)=selections k (l.map f) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [sublistsOfLen,List.map_append,List.map_cons,List.map_map,selections,←ih]
      congr 1

private theorem contains_count (l keys : List Nat) (nd : keys.Nodup) :
    l.countP keys.contains=(keys.map (fun i => l.count i)).sum := by
  induction keys with
  | nil => simp
  | cons i keys ih =>
    have sep := List.nodup_cons.mp nd
    have parts (xs : List Nat) : xs.countP (i::keys).contains=xs.count i+xs.countP keys.contains := by
      induction xs with
      | nil => rfl
      | cons a xs ih' =>
        by_cases he : a=i
        · subst a; simp [sep.1,ih']; omega
        · by_cases hm : a∈keys <;> simp [he,hm,ih'] <;> omega
    rw [parts,ih sep.2,List.map_cons,List.sum_cons]

private theorem choices_sub {s l : List α} {k : Nat} (h : s∈sublistsOfLen k l) : s.Sublist l := by
  induction l generalizing s k with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons x l ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      rcases List.mem_append.mp h with a|a
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp a; exact (ih ht).cons_cons _
      · exact (ih a).cons _

def Plan.profiles (b : Plan) := selections b.take ((List.finRange b.groups).map
  fun i => (b.positiveLabels.count i.val,b.negativeLabels.count i.val))

theorem profiles_eq (b : Plan) : b.marks.map profile=b.profiles := by
  unfold Plan.marks Plan.profiles
  rw [←choices_profiles,List.map_map]
  apply List.map_congr_left
  intro s hs
  have nodup : (s.map Fin.val).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact ((choices_sub hs).nodup (List.nodup_finRange _)).imp (fun hn h => hn (Fin.ext h))
  have pos := contains_count b.positiveLabels (s.map Fin.val) nodup
  have neg := contains_count b.negativeLabels (s.map Fin.val) nodup
  apply Prod.ext
  · simpa only [Function.comp_def,profile,Plan.mark,mask,totalProfile,List.map_map] using pos
  · simpa only [Function.comp_def,profile,Plan.mark,mask,totalProfile,List.map_map] using neg

private theorem strata_charge (ls : List Mark) (i j c : Nat) (charges : ∀ z∈ls,z.edge.charge=c) :
    ((stratify ls i j).map PoolEvent.charge).sum=(ls.map profile).count (i,j)*c := by
  induction ls with
  | nil => simp [stratify]
  | cons z ls ih =>
    have ht := ih (fun a ha => charges a (by simp [ha]))
    have he := charges z (by simp)
    by_cases yes : z.pos=i ∧ z.neg=j
    · have eq : profile z=(i,j) := Prod.ext yes.1 yes.2
      simp [stratify,yes,eq,he,Nat.add_mul] at ht ⊢
      omega
    · have ne : profile z≠(i,j) := by
        intro eq; apply yes; exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
      simp [stratify,yes,ne] at ht ⊢
      exact ht

def Plan.fastOK (b : Plan) (p q : Nat) : Bool :=
  decide (b.positiveLabels.length=p ∧ b.negativeLabels.length=q ∧ b.claim.covered≤b.copies*binom (b.groups-1) (b.take-1)) &&
    b.positiveLabels.all (fun z => decide (z<b.groups)) &&
    b.profiles.all (fun z => decide (z.1+z.2=8)) &&
    allLayers (fun i j => decide (b.profiles.count (i,j)*b.copies≤b.claim.weight i*(binom p i*binom q j)))

theorem fast_sound (b : Plan) (p q : Nat) (ok : b.fastOK p q) : b.ok p q := by
  simp only [Plan.fastOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨start,keys⟩,sizes⟩,caps⟩ := ok
  simp only [Plan.ok,Bool.and_eq_true]
  refine ⟨⟨⟨start,keys⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr; intro z hz
    have mem : profile z∈b.profiles := profiles_eq b ▸ List.mem_map.mpr ⟨z,hz,rfl⟩
    exact List.all_eq_true.mp sizes _ mem
  · apply List.all_eq_true.mpr
    intro i hi
    have cl := List.all_eq_true.mp caps i hi
    simp only [decide_eq_true_eq] at cl ⊢
    have charges (z : Mark) (hz : z∈b.marks) : z.edge.charge=b.copies := by
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz; rfl
    rwa [strata_charge b.marks i (8-i) b.copies charges,profiles_eq]

end MMSConjecture.PoolBlocks
