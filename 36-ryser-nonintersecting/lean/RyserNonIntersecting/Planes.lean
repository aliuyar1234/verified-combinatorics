import RyserNonIntersecting.Residual

namespace RyserNonIntersecting

/-- An embedding of several copies of the same finite board with disjoint vertex sets.
Labels may be renamed independently in every part. -/
structure Copies (H : PartiteHypergraph r m) (k : Nat) (board : Fin n → Fin r → Fin q) where
  label : Fin k → Fin r → Fin q → Nat
  injective : ∀ p i j a b, label i p a = label j p b → i = j ∧ a = b
  row : Fin k → Fin n → Fin m
  entry : ∀ i a p, H.edge (row i a) p = label i p (board a p)

/-- If every row avoiding the distinguished part of one copy misses some edge
of that copy, a row avoiding the distinguished parts of all copies extends the matching. -/
theorem cover_from_copies {H : PartiteHypergraph r m} {board : Fin n → Fin r → Fin q}
    (copies : Copies H k board) (hm : H.MatchingAtMost k) (p : Fin r)
    (escape : ∀ x : Fin r → Fin (q+1), ∃ a, ∀ j, j ≠ p → x j ≠ (board a j).castSucc) :
    H.HasTransversalAtMost (k*q) := by
  classical
  let S := (List.finRange k).flatMap (fun i => (List.finRange q).map (fun v => (p,copies.label i p v)))
  have sum (xs : List (Fin k)) : (xs.map (fun _ => q)).sum = xs.length*q := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  refine ⟨S,by simp [S,sum],fun e => ?_⟩
  apply Classical.byContradiction
  intro no
  have exists_row (i : Fin k) : ∃ a, ¬ H.EdgesIntersect (copies.row i a) e := by
    let hit (j : Fin r) := ∃ v, H.edge e j = copies.label i j v
    let x (j : Fin r) : Fin (q+1) := if h : hit j then h.choose.castSucc else Fin.last q
    obtain ⟨a,ha⟩ := escape x
    refine ⟨a,?_⟩
    rintro ⟨j,eq⟩
    rw [copies.entry] at eq
    by_cases jp : j = p
    · subst j
      exact no ⟨(p,copies.label i p (board a p)),List.mem_flatMap.mpr
        ⟨i,List.mem_finRange _,List.mem_map_of_mem (List.mem_finRange _)⟩,eq.symm⟩
    · have h : hit j := ⟨_,eq.symm⟩
      have same := (copies.injective j i i _ _ (h.choose_spec.symm.trans eq.symm)).2
      exact ha j jp (by simp [x,h,same])
  let row (i : Fin k) := copies.row i (exists_row i).choose
  have miss (i) : ¬H.EdgesIntersect (row i) e := (exists_row i).choose_spec
  apply hm
  refine ⟨Fin.cases e row,?_⟩
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp
  · intro _ ⟨s,hs⟩
    exact miss b ⟨s,hs.symm⟩
  · intro _ h
    exact miss a h
  · intro ne ⟨s,hs⟩
    change H.edge (copies.row a _) s = H.edge (copies.row b _) s at hs
    rw [copies.entry,copies.entry] at hs
    exact ne (congrArg Fin.succ (copies.injective _ _ _ _ _ hs).1)

private def field4mul (a b : Nat) : Nat :=
  let z := (if a%2 = 1 then b else 0) ^^^ (if a ≥ 2 then 2*b else 0)
  if z ≥ 4 then z ^^^ 7 else z

/-- Fourteen of the sixteen affine rows of the truncated plane of order four. -/
def boardFive (a : Fin 14) (p : Fin 5) : Fin 4 :=
  ⟨(if p.val = 0 then a.val/4 else a.val%4 ^^^ field4mul (p.val-1) (a.val/4)) % 4,
    Nat.mod_lt _ (by decide)⟩

/-- Eight of the nine affine rows of the truncated plane of order three. -/
def boardFour (a : Fin 8) (p : Fin 4) : Fin 3 :=
  ⟨(if p.val = 0 then a.val/3 else a.val%3+(p.val-1)*(a.val/3)) % 3,
    Nat.mod_lt _ (by decide)⟩

private theorem escape_five (x : Fin 5 → Fin 5) :
    ∃ a, ∀ j : Fin 5, j ≠ 0 → x j ≠ (boardFive a j).castSucc := by
  have finite : ∀ u v w z : Fin 5, ∃ a : Fin 14,
      u ≠ (boardFive a 1).castSucc ∧ v ≠ (boardFive a 2).castSucc ∧
      w ≠ (boardFive a 3).castSucc ∧ z ≠ (boardFive a 4).castSucc := by decide +kernel
  obtain ⟨a,h⟩ := finite (x 1) (x 2) (x 3) (x 4)
  refine ⟨a,fun j ne => ?_⟩
  have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  grind

private theorem escape_four (x : Fin 4 → Fin 4) :
    ∃ a, ∀ j : Fin 4, j ≠ 0 → x j ≠ (boardFour a j).castSucc := by
  have finite : ∀ u v w : Fin 4, ∃ a : Fin 8,
      u ≠ (boardFour a 1).castSucc ∧ v ≠ (boardFour a 2).castSucc ∧
      w ≠ (boardFour a 3).castSucc := by decide +kernel
  obtain ⟨a,h⟩ := finite (x 1) (x 2) (x 3)
  refine ⟨a,fun j ne => ?_⟩
  have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  grind

theorem planes_five {H : PartiteHypergraph 5 m} (cores : Copies H k boardFive)
    (hm : H.MatchingAtMost k) : H.HasTransversalAtMost (k*4) :=
  cover_from_copies cores hm 0 escape_five

theorem planes_four {H : PartiteHypergraph 4 m} (cores : Copies H k boardFour)
    (hm : H.MatchingAtMost k) : H.HasTransversalAtMost (k*3) :=
  cover_from_copies cores hm 0 escape_four

end RyserNonIntersecting
