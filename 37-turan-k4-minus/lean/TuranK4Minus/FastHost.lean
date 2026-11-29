import TuranK4Minus.ClassKernel7
import TuranK4Minus.Routes.FastRouteData
namespace TuranK4Minus.FastHost
open FlagBound Layout7 Components RouteFacts Check7

def cls : Kind → Nat → Nat
  | .one => FastRouteData.class1 | .three => FastRouteData.class3 | .five => FastRouteData.class5

def mask : Part → Nat → Nat
  | .one => FastRouteData.maskOne | .three => FastRouteData.maskThree
  | .degree => FastRouteData.maskDegree | .five => Shapes.Five.mask

def score : Part → Nat → Nat
  | .one => FastRouteData.scoreOne | .three => FastRouteData.scoreThree
  | .degree => FastRouteData.scoreDegree | .five => Shapes.Five.score

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem class_check (k : Kind) :
    GramCache.checkN 5040 (fun i => cls k i == classOf k i) = true := by
  cases k <;> decide +kernel

private theorem class_eq (k : Kind) (i : Fin 5040) : cls k i = classOf k i :=
  beq_iff_eq.mp (GramCache.checkN_spec (class_check k) i i.isLt)

private theorem entry_check (k : Part) :
    GramCache.checkN (table k).count (fun i => (mask k i == (table k).mask i) &&
      (score k i == (table k).score i)) = true := by
  cases k with
  | five =>
    apply List.all_eq_true.mpr; intro i _
    change ((Shapes.Five.mask i == Shapes.Five.mask i) && (Shapes.Five.score i == Shapes.Five.score i)) = true
    simp
  | one | degree | three => decide +kernel

private theorem entry_eq (k : Part) (i : Fin (table k).count) :
    mask k i = (table k).mask i ∧ score k i = (table k).score i := by
  have hh := GramCache.checkN_spec (entry_check k) i i.isLt
  simpa only [Bool.and_eq_true,beq_iff_eq] using hh

def gate (ex bits : Nat) (k : Part) (j : Nat) :=
  let u := token bits k j
  let p := u &&& 8191
  let idx := u >>> 13
  decide (p<5040) && decide (idx<(table k).count) && (cls k.kind p == j) &&
    ((((ex*Orbit.kernels p) >>> 1394) &&& keep k) == mask k idx)

def value (bits : Nat) (k : Part) (j : Nat) :=
  ScoreTable.signed (score k ((token bits k j) >>> 13))

private theorem sound_gate (ex bits k j) (h : gate ex bits k j = true) :
    routeOK ex bits k j = true ∧ value bits k j = routeValue bits k j := by
  let u := token bits k j
  let p := u &&& 8191
  let idx := u >>> 13
  change (decide (p<5040) && decide (idx<_) && _ && _) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hi⟩,c⟩,eq⟩ := h
  have hc := class_eq k.kind ⟨p,hp⟩
  obtain ⟨hm,hs⟩ := entry_eq k ⟨idx,hi⟩
  constructor
  · change (decide (p<5040) && (classOf k.kind p == j) && decide (idx<_) && _) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨hp,hc.symm.trans c⟩,hi⟩,eq.trans hm⟩
  · exact congrArg ScoreTable.signed hs

def check (i : Nat) :=
  let ex := Orbit.expanded i
  let bits := HostRoutes.routes i
  let ks : List Part := [.one,.three,.five,.degree]
  ks.all (fun k => (List.range (width k)).all (gate ex bits k)) &&
    decide (s ks (fun k => s (List.range (width k)) (value bits k)) ≤ 0)

theorem correct (i : Nat) (hi : check i = true) : hostOK i = true := by
  unfold check at hi; unfold hostOK
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hi ⊢
  constructor
  · intro k hk j hj
    exact (sound_gate _ _ _ _ (hi.1 k hk j hj)).1
  · refine Int.le_trans (Int.le_of_eq ?_) hi.2
    apply congrArg List.sum; apply List.map_congr_left; intro k hk
    apply congrArg List.sum; apply List.map_congr_left; intro j hj
    exact (sound_gate _ _ _ _ (hi.1 k hk j hj)).2.symm

end TuranK4Minus.FastHost
