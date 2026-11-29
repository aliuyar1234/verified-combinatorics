import GracefulTrees.Amalgamation

namespace GracefulTrees

private theorem labelSurjective {A : RootedPattern} (F : RootedLabeling A)
    (z : Fin (A.size+1)) : ∃ u, F.label u = z := by
  let all := List.finRange (A.size+1)
  have nd : (all.map F.label).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq => h (F.inj _ _ eq))
  by_cases h : z ∈ all.map F.label
  · obtain ⟨u, _, eq⟩ := List.mem_map.mp h
    exact ⟨u, eq⟩
  · have long := List.nodup_cons.mpr ⟨h, nd⟩
    have bound := long.length_le_of_subset (l₂ := all) (fun _ _ => List.mem_finRange _)
    simp [all] at bound
    omega

private def reverseValue (q c x : Nat) := if x ≤ c then c - x else q+1+c-x

private theorem reverseInj {q c x y : Nat} (hx : x ≤ q) (hy : y ≤ q)
    (eq : reverseValue q c x = reverseValue q c y) : x = y := by
  unfold reverseValue at eq
  split at eq <;> split at eq <;> omega

private def reversed {A : RootedPattern} (F : RootedLabeling A) (c : Fin (A.size+1))
    (p : Fin (A.size+1)) (hp : F.label p = c) (cross : CrossesCut F c.val) :
    RootedLabeling { A with root := p } := by
  let f (v : Fin (A.size+1)) : Fin (A.size+1) :=
    ⟨reverseValue A.size c.val (F.label v).val, by
      have := c.isLt
      have := (F.label v).isLt
      unfold reverseValue
      split <;> omega⟩
  have diff (i : Fin A.size) :
      edgeWeight (fun v => (f v).val) (A.edge i) =
      A.size+1-edgeWeight (fun v => (F.label v).val) (A.edge i) := by
    have h := cross i
    have := (F.label (A.edge i).1).isLt
    have := (F.label (A.edge i).2).isLt
    simp only [edgeWeight, absDiff, f, reverseValue]
    rcases h with h | h <;> (repeat' split) <;> omega
  have bound (i : Fin A.size) : edgeWeight (fun x => (F.label x).val) (A.edge i) ≤ A.size := by
    have := (F.label (A.edge i).1).isLt
    have := (F.label (A.edge i).2).isLt
    simp only [edgeWeight, absDiff]
    split <;> omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro a b eq
    exact F.inj _ _ (Fin.ext (reverseInj
      (Nat.le_of_lt_succ (F.label a).isLt) (Nat.le_of_lt_succ (F.label b).isLt) (congrArg Fin.val eq)))
  · apply Fin.ext
    change reverseValue A.size c.val (F.label p).val = 0
    simp [reverseValue, hp]
  · intro i
    change 0 < edgeWeight _ (A.edge i)
    rw [diff]
    have := bound i
    omega
  · intro i j eq
    change edgeWeight _ (A.edge i) = edgeWeight _ (A.edge j) at eq
    rw [diff, diff] at eq
    have := bound i
    have := bound j
    exact F.distinct i j (by omega)

/-- Join at the zero vertex of an alpha-labeled component. The other component
can be any gracefully labeled rooted pattern whose zero vertex is numbered zero. -/
theorem zero_alpha_join_labeling {A B : RootedPattern}
    (F : RootedLabeling A) (G : RootedLabeling B) (c : Fin (A.size+1))
    (cross : CrossesCut F c.val) (hzero : B.root = 0)
    : ∃ z, Nonempty (RootedLabeling { A.joinAt B A.root with root := z }) := by
  obtain ⟨p, hp⟩ := labelSurjective F c
  let R := reversed F c p hp cross
  have cut : (R.label A.root).val = c.val := by
    change reverseValue A.size c.val (F.label A.root).val = c.val
    simp [reverseValue, F.zero]
  refine ⟨_,⟨R.joinAt G A.root ?_ hzero⟩⟩
  rw [cut]
  intro i
  have h := cross i
  have := (F.label (A.edge i).1).isLt
  have := (F.label (A.edge i).2).isLt
  change (reverseValue A.size c.val (F.label (A.edge i).1).val ≤ c.val ∧
    c.val < reverseValue A.size c.val (F.label (A.edge i).2).val) ∨
    (reverseValue A.size c.val (F.label (A.edge i).2).val ≤ c.val ∧
    c.val < reverseValue A.size c.val (F.label (A.edge i).1).val)
  unfold reverseValue
  rcases h with h | h <;> (repeat' split) <;> omega

/-- Join at the zero vertex of an alpha-labeled component. The other component
can be any gracefully labeled rooted pattern whose zero vertex is numbered zero. -/
theorem graceful_zero_alpha_join {n : Nat} {T : FinTree n} {A B : RootedPattern}
    (F : RootedLabeling A) (G : RootedLabeling B) (c : Fin (A.size+1))
    (cross : CrossesCut F c.val) (hzero : B.root = 0)
    (hT : RealizesPattern T (A.joinAt B A.root)) : IsGraceful T := by
  obtain ⟨z,⟨L⟩⟩ := zero_alpha_join_labeling F G c cross hzero
  exact graceful_of_realizesPattern L hT

end GracefulTrees
