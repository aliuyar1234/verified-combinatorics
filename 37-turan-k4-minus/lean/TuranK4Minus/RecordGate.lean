import TuranK4Minus.Orders
import TuranK4Minus.Coverage
import TuranK4Minus.GramRecord

namespace TuranK4Minus.GramRecord
open FlagBound Orders Canon7

def semanticScore (G : Hypergraph3 7) :=
  s (arrangements 7 labels) (raw scaledP scaledQ rows G)

theorem vertex_permutation (p : Fin 5040) : (labels.map (vertex p)).Perm labels := by
  have h := Orbit.checkVertices_ok p p.isLt
  simp only [Orbit.checkVertices,Bool.and_eq_true,decide_eq_true_eq] at h
  have labelEq : (List.range 7).map slot = labels := by decide +kernel
  have he : ((List.range 7).map (Orbit.atVertex p)).map slot = labels.map (vertex p) := by
    rw [← labelEq,List.map_map,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [vertex,slot,Function.comp_apply,Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  rw [← he,← labelEq]
  exact h.1.map slot

theorem vertex_injective (p : Fin 5040) (x y : Fin 7)
    (h : vertex p x = vertex p y) : x=y := by
  have hn : labels.Nodup := by decide +kernel
  have hm : ∀ i : Fin 7, i ∈ labels := by decide +kernel
  apply inject_on labels (vertex p) ((vertex_permutation p).nodup_iff.mpr hn) x y (hm x) (hm y) h

theorem sum_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Int) : s xs f = s ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap a b l => simp [s]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem score_invariant (p : Fin 5040) (G : Hypergraph3 7) :
    semanticScore (G.pullback (vertex p)) = semanticScore G := by
  have hp := perm_arrangements 7 (vertex_permutation p)
  have hh := sum_perm hp (raw scaledP scaledQ rows G)
  rw [arrangements_map _ (vertex_injective p)] at hh
  have smap {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
      s xs (fun a => g (f a)) = s (xs.map f) g := by simp only [s,List.map_map,Function.comp_def]
  have term : raw scaledP scaledQ rows (G.pullback (vertex p)) =
      fun l => raw scaledP scaledQ rows G (l.map (vertex p)) := funext (raw_map rows G (vertex p))
  unfold semanticScore
  rw [term]
  exact (smap _ (List.map (vertex p)) _).trans hh

/-- The outstanding test is an explicit inequality on each catalog mask.
The sampling and catalog reductions have no remaining external hypotheses. -/
theorem bound_of_host_scores
    (checked : ∀ i : Fin 8157, semanticScore (graph (Orbit.host i)) ≤ 0) :
    Target_Turan_K4Minus 28688849 100000000 := by
  have localBound := of_representatives (fun G => semanticScore G ≤ 0) checked
    (fun p G h => (score_invariant p G) ▸ h)
  have scaled := Orders.all_orders (p := scaledP) (q := scaledQ) rows localBound
  intro n H hf
  have h := scaled n H hf
  unfold scaledP scaledQ at h
  have h' : 10^16 * (100000000 * H.orderedEdgeCount) ≤
      10^16 * (28688849 * (n*n*n)) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_left h' (by decide)

/-- The exact identity needed to consume the independently reconstructed table. -/
def TableAgreement : Prop := ∀ i : Fin 8157, semanticScore (graph (Orbit.host i)) =
    ScoreTable.numerator i - 5040*(scaledP : Int)

theorem bound_of_table_agreement (agrees : TableAgreement) : Target_Turan_K4Minus 28688849 100000000 := by
  apply bound_of_host_scores
  intro i
  rw [agrees]
  have h := ScoreTable.checked i i.isLt
  change 100000000 * ScoreTable.numerator i < 144591798960000000000000000000000000 at h
  change ScoreTable.numerator i - 1445917989600000000000000000 ≤ 0
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem labeled_score_example :
    raw scaledP scaledQ rows (graph (Orbit.host 709)) [0,1,2,3,4,5,6] =
      -556260827549199384050708 := by decide +kernel


private theorem empty_raw (xs : List (Fin 7)) (len : xs.length = 7) :
    raw scaledP scaledQ rows (graph 0) xs = raw scaledP scaledQ rows (graph 0) labels := by
  let pick (i : Fin 7) := xs[i.val]'(by have := i.isLt; omega)
  have hm : labels.map pick = xs := by
    have hl : labels = List.finRange 7 := by decide +kernel
    rw [hl]
    apply List.ext_getElem
    · simp [len]
    · intro k hk hx; simp [pick]
  have pull : (graph 0).pullback pick = graph 0 := by
    have ext (X Y : Hypergraph3 7) (h : X.edge = Y.edge) : X=Y := by cases X; cases Y; congr
    apply ext; funext a b c
    simp [graph,Hypergraph3.pullback]
  have id := raw_map (p := scaledP) (q := scaledQ) rows (graph 0) pick labels
  rw [pull,hm] at id
  exact id.symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- End-to-end agreement on the empty representative, including every ordering. -/
theorem empty_table_agreement : semanticScore (graph (Orbit.host 0)) =
    ScoreTable.numerator 0 - 5040*(scaledP : Int) := by
  have mask : Orbit.host 0 = 0 := by decide +kernel
  rw [mask]
  have congrSum {α : Type} (xs : List α) (f g : α → Int) (eq : ∀ x ∈ xs, f x = g x) :
      s xs f = s xs g := congrArg List.sum (List.map_congr_left eq)
  unfold semanticScore
  rw [congrSum _ _ (fun _ => raw scaledP scaledQ rows (graph 0) labels)
    (fun x hx => empty_raw x ((arranged_perm 7 labels x rfl hx).length_eq.symm)),s_const]
  have size : (arrangements 7 labels).length = 5040 := by decide +kernel
  rw [size]
  decide +kernel

end TuranK4Minus.GramRecord
