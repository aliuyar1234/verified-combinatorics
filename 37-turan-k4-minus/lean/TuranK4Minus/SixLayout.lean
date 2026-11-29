import TuranK4Minus.StrongHost
import TuranK4Minus.CurvatureRecord
import TuranK4Minus.JointData.Orders

namespace TuranK4Minus.SixLayout
open FlagBound Orders Layout7 Canon7 StrongHost WeightedTransfer

def ending (u : Fin 7) := layouts.filter fun l => l.getLast? == some u

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem partition : (labels.flatMap ending).Perm layouts := by
  apply Layout7.same; decide +kernel

theorem sum_endings (F : Layout → Int) :
    s layouts F = s labels (fun v => s (ending v) F) := by
  rw [← GramRecord.sum_perm partition,Layout7.sum_flat]

theorem standard : (JointData.Orders.refs.map Prod.fst).Perm (ending 6) := by
  apply Layout7.same; decide +kernel

private theorem map_ending (p : Fin 5040) (a : Fin 7) :
    ((ending a).map (List.map (vertex p))).Perm (ending (vertex p a)) := by
  let v := vertex p
  have inj := GramRecord.vertex_injective p
  have lay := perm_arrangements 7 (GramRecord.vertex_permutation p)
  rw [arrangements_map _ inj] at lay
  change (layouts.map (List.map v)).Perm layouts at lay
  have cond (l : Layout) : ((l.map v).getLast? == some (v a)) = (l.getLast? == some a) := by
    rw [List.getLast?_map]
    cases t : l.getLast? with
    | none => rfl
    | some b =>
      by_cases h : b=a
      · simp [h]
      · have ne : v b ≠ v a := fun hh => h (inj _ _ hh)
        apply Bool.eq_iff_iff.mpr
        simp [h,ne]
  have commute (ls : List Layout) :
      (ls.filter (fun l => l.getLast? == some a)).map (List.map v) =
      (ls.map (List.map v)).filter (fun l => l.getLast? == some (v a)) := by
    induction ls with
    | nil => rfl
    | cons l ll ih =>
      simp only [List.filter_cons,List.map_cons,cond]
      split <;> simp_all
  exact (commute layouts) ▸ lay.filter _

theorem host (c : Correction) (i : Fin 8157) (ok : StrongHost.check i = true)
    (evaluated : ∀ g, g<7 →
      let p := (sixToken i g) &&& 8191;
      let m := imageBits i p;
      s (ending 6) (c.term (graph m)) = StrongHost.six i g) :
    s layouts (c.term (graph (Orbit.host i))) = s (List.range 7) (StrongHost.six i) := by
  simp only [StrongHost.check,Bool.and_eq_true] at ok
  have gates := ok.1
  rw [← GramRecord.sum_perm partition,Layout7.sum_flat]
  have labs : labels=(List.range 7).map (Fin.ofNat 7) := by decide
  rw [labs]
  simp only [s,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro g hg
  let u := sixToken i g
  let p := u &&& 8191
  have hit := List.all_eq_true.mp gates g hg
  change (decide (p<5040) && _ && _ && _) = true at hit
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  let k : Fin 5040 := ⟨p,hit.1.1.1⟩
  have perm := map_ending k (Fin.ofNat 7 g)
  have last := hit.1.2
  change vertex (RouteFacts.asPerm p) (Fin.ofNat 7 g) = 6 at last
  have same : RouteFacts.asPerm p = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [same] at last
  rw [last] at perm
  have im := image_eq i k
  have hpull : (graph (imageBits i p)).pullback (vertex k) = graph (Orbit.host i) :=
    im ▸ ImageGraph.pull_image k _
  have eq := GramRecord.sum_perm perm (c.term (graph (imageBits i p)))
  simp only [s,List.map_map,Function.comp_def,← c.natural,hpull] at eq
  exact eq.trans (evaluated g (List.mem_range.mp hg))

end TuranK4Minus.SixLayout
