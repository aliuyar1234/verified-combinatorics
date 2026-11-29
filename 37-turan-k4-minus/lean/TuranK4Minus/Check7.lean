import TuranK4Minus.ClassKernel7
import TuranK4Minus.RouteEval

namespace TuranK4Minus.Check7
open FlagBound Layout7 Components Group7 RouteFacts RouteEval DotScore Canon7 Orders

def shapeOK (k : Part) (j : Nat) :=
  let t := table k
  (t.expanded j == ImageGraph.expandedMask (t.mask j)) &&
  (evaluate k (t.expanded j) == ScoreTable.signed (t.score j))

private theorem indices (k : Part) :
    (List.range (width k)).map (fun j => (bases' k.kind)[j]?.getD []) = bases k.kind := by
  rw [← bases_eq]
  have gen (a : Array Layout) : (List.range a.size).map (fun j => a[j]?.getD []) = a.toList := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have hj : j<a.size := by simpa using h2
      simp [hj]
  cases k <;> exact gen _

private theorem one_route (k : Part) (i : Fin 8157) (g : Nat)
    (h : routeOK (Orbit.expanded i) (HostRoutes.routes i) k g = true)
    (shapes : ∀ j, j<(table k).count → shapeOK k j = true) :
    walk (feature packedLookup k (graph (Orbit.host i)))
      (parts k.kind ((bases' k.kind)[g]?.getD [])) = routeValue (HostRoutes.routes i) k g := by
  let u := token (HostRoutes.routes i) k g
  let p := u &&& 8191
  let idx := u >>> 13
  change (decide (p<5040) && _ && decide (idx<_) && _) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,cls⟩,hi⟩,bits⟩ := h
  let perm : Fin 5040 := ⟨p,hp⟩
  let m := Orbit.image p (Orbit.host i)
  let b := (bases' k.kind)[g]?.getD []
  have orient := orientation k.kind p hp
  change classOf k.kind p = g at cls
  rw [cls] at orient
  change Equivalent (parts k.kind (b.map (vertex (asPerm p)))) _ at orient
  have same : asPerm p = perm := Fin.ext (Nat.mod_eq_of_lt hp)
  rw [same] at orient
  have rel := walk_map k.kind (feature packedLookup k (graph m)) (vertex perm)
    (GramRecord.vertex_injective perm) b
  have natural (l : Layout) : feature packedLookup k (graph m) (l.map (vertex perm)) =
      feature packedLookup k (graph (Orbit.host i)) l := by
    rw [← mapped]
    exact congrArg (fun G => feature packedLookup k G l) (ImageGraph.pull_image perm _)
  rw [funext natural] at rel
  change walk (feature packedLookup k (graph (Orbit.host i))) (parts k.kind b) = _
  rw [← rel,walk_invariant _ _ _ orient,evaluate_correct]
  have im := Orbit.kernel_image hp i.isLt
  change PackedPermutation.middle (Orbit.expanded i * Orbit.kernels p) = m at im
  have masked : m &&& keep k = (table k).mask idx := by
    rw [← im]
    unfold PackedPermutation.middle PackedPermutation.place PackedPermutation.radix
    rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc]
    change (((Orbit.expanded i*Orbit.kernels p) / 2^1394) &&& ((2^41-1) &&& keep k)) = _
    have lim : (2^41-1) &&& keep k = keep k := by cases k <;> decide
    rw [lim,← Nat.shiftRight_eq_div_pow]
    exact bits
  have hh := shapes idx hi
  simp only [shapeOK,Bool.and_eq_true,beq_iff_eq] at hh
  rw [masked,← hh.1,hh.2]
  rfl

theorem host_sound (i : Fin 8157) (ok : hostOK i = true)
    (shapes : ∀ k j, j<(table k).count → shapeOK k j = true) :
    DegreeRecord.score (graph (Orbit.host i)) ≤ 0 := by
  simp only [hostOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [all_parts packedLookup]
  apply Int.le_trans _ ok.2
  apply Int.le_of_eq
  apply congrArg List.sum; apply List.map_congr_left; intro k hk
  rw [partition_sum k.kind,← indices k]
  simp only [s,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro g hg
  exact one_route k i g (List.all_eq_true.mp (List.all_eq_true.mp ok.1 k hk) g hg) (shapes k)

end TuranK4Minus.Check7
