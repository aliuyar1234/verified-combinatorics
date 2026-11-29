import TuranK4Minus.JointShapeProof
import TuranK4Minus.SixProof

namespace TuranK4Minus.StrongGate
open FlagBound Layout7 Components Check7 JointRules CurvatureRecord

/-- Evaluate the four flag parts by root and extension splits and curvature by its last vertex. -/
def fastScore (G : Hypergraph3 7) :=
  s [.one,.three,.five,.degree] (fun k : Part =>
    s (Group7.bases k.kind) (fun l => Group7.walk ((rule k).term G) (Group7.parts k.kind l))) +
  s Orders.labels (fun v => s (SixLayout.ending v) (root6.term G))

theorem fastScore_eq (G : Hypergraph3 7) :
    fastScore G = score JointBlocks.model.rows G := by
  unfold fastScore
  rw [split_score, SixLayout.sum_endings (root6.term G)]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  exact (Group7.partition_sum k.kind ((rule k).term G)).symm

theorem class_score_eq
    (oldHosts : ∀ i : Fin 8157, hostOK i=true)
    (oldShapes : ∀ k j, j<(table k).count → fastShapeOK k j=true)
    (active : ∀ m, m<1024 → Active5.activityOK m=true)
    (hosts : ∀ i : Fin 8157, StrongHost.check i=true)
    (shapes : ∀ k j, j<(table k).count → JointEval.check k j=true)
    (six : ∀ j, j<106 → SixEval.check j=true) :
    ∀ i : Fin 8157, score JointBlocks.model.rows (Canon7.graph (Orbit.host i)) =
      StrongHost.four i + s (List.range 7) (StrongHost.six i) := by
  intro i
  rw [split_score,SixProof.host i (hosts i) six]
  have one (k : Part) : s layouts ((rule k).term (Canon7.graph (Orbit.host i))) =
      OrbitRule.lookup k (StrongHost.score k) i :=
    (rule k).host i (oldHosts i) _ (fun j hj => JointShapeProof.entry_eq _ _ (oldShapes k j hj) (shapes k j hj) active)
  simp only [one] <;> rfl

theorem checked
    (oldHosts : ∀ i : Fin 8157, hostOK i=true)
    (oldShapes : ∀ k j, j<(table k).count → fastShapeOK k j=true)
    (active : ∀ m, m<1024 → Active5.activityOK m=true)
    (hosts : ∀ i : Fin 8157, StrongHost.check i=true)
    (shapes : ∀ k j, j<(table k).count → JointEval.check k j=true)
    (six : ∀ j, j<106 → SixEval.check j=true) :
    Target_Turan_K4Minus JointData.Roots.p JointData.Roots.q := by
  apply transfer JointBlocks.model.rows
  intro i
  rw [class_score_eq oldHosts oldShapes active hosts shapes six i]
  have hh := hosts i
  simp only [StrongHost.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.2

end TuranK4Minus.StrongGate
