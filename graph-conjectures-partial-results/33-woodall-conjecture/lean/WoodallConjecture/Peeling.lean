import WoodallConjecture.Two

namespace WoodallConjecture

/-- Delete the marked arcs while keeping their indices as harmless loops. -/
def FinMultiDigraph.deleteMarked {n m} (D : FinMultiDigraph n m)
    (J : Fin m → Bool) : FinMultiDigraph n m :=
  ⟨D.src, fun a => if J a then D.src a else D.dst a⟩

/-- Sufficient condition for three dijoins. The remaining arcs must hit each old
dicut, and the remaining graph must have no singleton dicut of its own. -/
theorem three_of_deletable_dijoin {n m} (D : FinMultiDigraph n m) (J : Fin m → Bool)
    (hit : D.IsDijoin J) (keep : D.IsDijoin (fun a => !J a))
    (minRest : (D.deleteMarked J).MinDicutAtLeast 2) : D.HasDisjointDijoins 3 := by
  obtain ⟨C, cover, disj⟩ := woodall_two _ _ _ minRest
  let other (i : Fin 2) (a : Fin m) := !J a && C i a
  refine ⟨Fin.cases J other, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact hit
    | succ i =>
      intro S cut
      have rest : (D.deleteMarked J).IsDicutSet S := by
        obtain ⟨a, ha, hs, ht⟩ := keep S cut
        constructor
        · exact ⟨a, hs, by simpa [FinMultiDigraph.deleteMarked, Bool.not_eq_true' _ |>.mp ha] using ht⟩
        · intro b
          cases hb : J b <;> simp [FinMultiDigraph.deleteMarked, hb, cut.2 b]
      obtain ⟨a, ca, hs, ht⟩ := cover i S rest
      cases ha : J a
      · exact ⟨a, by simp [other, ha, ca], hs, by simpa [FinMultiDigraph.deleteMarked, ha] using ht⟩
      · change S (D.src a) = true at hs
        simp [FinMultiDigraph.deleteMarked, ha, hs] at ht
  · intro i j a
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [other] <;> grind

end WoodallConjecture
