import InducibilityP4.CanonPermutation

namespace InducibilityP4.Canon
open Flags

private theorem mem_arrangements [DecidableEq α] (k : Nat) (l y : List α) (hk : l.length = k) :
    y ∈ arrangements k l ↔ y.Perm l := by
  induction k generalizing l y with
  | zero =>
    have hz : l = [] := List.length_eq_zero_iff.mp hk
    subst l
    simp [arrangements]
  | succ k ih =>
    cases y with
    | nil => have hne : l ≠ [] := fun hz => by simp [hz] at hk
             simp [arrangements, hne]
    | cons b bs =>
      rw [arrangements, List.mem_flatMap, List.cons_perm_iff_perm_erase]
      constructor
      · rintro ⟨a,ha,hy⟩
        obtain ⟨t,ht,e⟩ := List.mem_map.mp hy
        cases e
        exact ⟨ha, (ih _ _ (by rw [List.length_erase_of_mem ha, hk]; rfl)).mp ht⟩
      · rintro ⟨hb,hy⟩
        refine ⟨b,hb, List.mem_map.mpr ⟨bs, ?_, rfl⟩⟩
        exact (ih _ _ (by rw [List.length_erase_of_mem hb, hk]; rfl)).mpr hy

private theorem nodup_arrangements [DecidableEq α] (k : Nat) (l : List α) (h : l.Nodup) :
    (arrangements k l).Nodup := by
  induction k generalizing l with
  | zero => simp [arrangements]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply (ih _ (h.erase a)).map
      intro x y hxy e
      exact hxy (List.cons.inj e).2
    · apply h.imp
      intro a b hab x hx y hy exy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj exy).1

private theorem swap_perm (j : Nat) (xs : List α) : (swapAt j xs).Perm xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .rfl
    | cons a as =>
      cases as with
      | nil => exact .rfl
      | cons b bs => exact .swap a b bs
  | succ j ih =>
    cases xs with
    | nil => exact .rfl
    | cons a as => exact (ih as).cons a

private theorem swap_twice (j : Nat) (xs : List α) : swapAt j (swapAt j xs) = xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a as => cases as <;> rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons a as => exact congrArg (a::·) (ih as)

private theorem swap_all [DecidableEq α] (j : Nat) (l : List α) (h : l.Nodup) :
    ((arrangements l.length l).map (swapAt j)).Perm (arrangements l.length l) := by
  have nd := nodup_arrangements l.length l h
  apply (List.perm_ext_iff_of_nodup (nd.map _ (fun a b hne eq => hne (by
    simpa only [swap_twice] using congrArg (swapAt j) eq))) nd).mpr
  intro y
  rw [List.mem_map, mem_arrangements _ _ _ rfl]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (swap_perm _ _).trans ((mem_arrangements _ _ _ rfl).mp hx)
  · intro hy
    exact ⟨swapAt j y, (mem_arrangements _ _ _ rfl).mpr ((swap_perm _ _).trans hy),
      swap_twice j y⟩

/-- Once all label orders are summed, any fixed sequence of swaps of positions preserves the sum. -/
theorem symmetrize_reorder [DecidableEq α] (l : List α) (h : l.Nodup) (w : List Nat)
    (f : List α → Int) :
    symmetrize (orders l.length) (fun xs => f (reorder w xs)) l =
      symmetrize (orders l.length) f l := by
  simp only [symmetrize_eq_arrangements _ l rfl h]
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    have e := total_perm (swap_all j l h) (fun ys => f (reorder w ys))
    rw [←ih f]
    simpa only [total, List.map_map, Function.comp_def, reorder, List.foldl_cons] using e

/-- Complementation takes a directed path a,b,c,d to c,a,d,b. -/
theorem isPath4_complement {k : Nat} (G : FinGraph k) (a b c d : Fin k) :
    G.complement.isPath4 a b c d = G.isPath4 c a d b := by
  by_cases hab : a = b
  · subst b; simp [FinGraph.isPath4]
  by_cases hac : a = c
  · subst c; simp [FinGraph.isPath4]
  by_cases had : a = d
  · subst d; simp [FinGraph.isPath4]
  by_cases hbc : b = c
  · subst c; simp [FinGraph.isPath4]
  by_cases hbd : b = d
  · subst d; simp [FinGraph.isPath4]
  by_cases hcd : c = d
  · subst d; simp [FinGraph.isPath4]
  simp only [FinGraph.isPath4, FinGraph.complement, hab, hac, had, hbc, hbd, hcd,
    ite_false, Bool.not_not]
  simp [bne_comm, G.symm, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem directed_complement {k : Nat} (G : FinGraph k) (ys : List (Fin k)) :
    directedPath G.complement ys = directedPath G (reorder [1,0,2] ys) := by
  cases ys with
  | nil => rfl
  | cons a ys =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      cases ys with
      | nil => rfl
      | cons c ys =>
        cases ys with
        | nil => rfl
        | cons d tail => simp [reorder, swapAt, directedPath, isPath4_complement]

theorem symmetrize_complement_path {k : Nat} (G : FinGraph k) :
    symmetrize (orders k) (directedPath G.complement) (List.finRange k) =
    symmetrize (orders k) (directedPath G) (List.finRange k) := by
  have h : directedPath G.complement = fun xs => directedPath G (reorder [1,0,2] xs) :=
    funext (directed_complement G)
  rw [h]
  simpa only [List.length_finRange] using symmetrize_reorder (List.finRange k)
    (List.nodup_finRange k) [1,0,2] (directedPath G)

end InducibilityP4.Canon
