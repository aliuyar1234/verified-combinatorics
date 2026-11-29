import GracefulTrees.Pendant

namespace GracefulTrees

/-- The three-legged spider with arms of lengths 1, 1, and 3. Vertex 3 is
one edge from the hub and two edges from the end of the long arm. -/
def spider113Internal : RootedPattern where
  size := 5
  root := 3
  edge := fun i => (if i.val < 3 then 0 else i.castSucc, i.succ)

private def impossibleValues (h a b x y : Fin 6) : Prop :=
  ([h, a, b, 0, x, y] : List (Fin 6)).Nodup →
  ¬ [absDiff h.val a.val, absDiff h.val b.val, h.val, x.val, absDiff x.val y.val].Nodup

private instance (h a b x y : Fin 6) : Decidable (impossibleValues h a b x y) :=
  inferInstanceAs (Decidable (_ → ¬ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhausted : ∀ h a b x y, impossibleValues h a b x y := by
  decide +kernel

/-- No graceful labeling puts zero at the specified internal vertex. -/
theorem no_zero_spider113_internal : ¬ Nonempty (RootedLabeling spider113Internal) := by
  rintro ⟨F⟩
  let f : Fin 6 → Fin 6 := F.label
  let w : Fin 5 → Nat := fun i => edgeWeight (fun v => (f v).val) (spider113Internal.edge i)
  have hz : f 3 = 0 := F.zero
  have labels : ((List.finRange 6).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq => h (F.inj _ _ eq))
  have weights : ((List.finRange 5).map w).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq => h (F.distinct _ _ eq))
  change [f 0, f 1, f 2, f 3, f 4, f 5].Nodup at labels
  rw [hz] at labels
  apply exhausted (f 0) (f 1) (f 2) (f 4) (f 5) labels
  change [absDiff (f 0).val (f 1).val, absDiff (f 0).val (f 2).val,
    absDiff (f 0).val (f 3).val, absDiff (f 3).val (f 4).val,
    absDiff (f 4).val (f 5).val].Nodup at weights
  have rightZero (x : Nat) : absDiff x 0 = x := by unfold absDiff; split <;> omega
  have leftZero (x : Nat) : absDiff 0 x = x := by simp [absDiff]
  simpa only [hz, Fin.val_zero, rightZero, leftZero] using weights

end GracefulTrees
