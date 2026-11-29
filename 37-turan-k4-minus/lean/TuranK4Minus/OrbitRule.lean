import TuranK4Minus.Check7

set_option exponentiation.threshold 4096
namespace TuranK4Minus.OrbitRule
open FlagBound Orders Layout7 DotScore Components RouteFacts Canon7 Group7 Check7

/-- A local contribution specified by its two projected bit masks. -/
structure Rule (k : Part) where
  term : Hypergraph3 7 → Layout → Int
  value : Nat → Nat → Int
  map : ∀ G (u : Fin 7 → Fin 7) l, term (G.pullback u) l = term G (l.map u)
  reference : ∀ m e, refTest k e = true → term (graph m) e.1 =
    value (Orbit.image e.2.1 m &&& needA k) (Orbit.image e.2.2 m &&& needB k)

def Rule.sum (r : Rule k) (ex : Nat) := s (refs k.kind) fun e =>
  r.value (((ex*Orbit.kernels e.2.1) >>> 1394) &&& needA k)
          (((ex*Orbit.kernels e.2.2) >>> 1394) &&& needB k)

private theorem projection (p : Fin 5040) (m mask : Nat) (small : (2^41-1) &&& mask = mask) :
    ((ImageGraph.expandedMask m*Orbit.kernels p) >>> 1394) &&& mask = Orbit.image p m &&& mask := by
  have h := ImageGraph.packed_image p m
  change _ = Orbit.image p m at h
  rw [← h]
  unfold PackedPermutation.middle PackedPermutation.place PackedPermutation.radix
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,small,Nat.shiftRight_eq_div_pow]

theorem Rule.canonical (r : Rule k) (m : Nat) :
    walk (r.term (graph m)) (parts k.kind labels) = r.sum (ImageGraph.expandedMask (m &&& keep k)) := by
  rw [← walk_eq,← GramRecord.sum_perm (RouteFacts.reference k.kind)]
  unfold Rule.sum
  simp only [s,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro e he
  have ok := List.all_eq_true.mp (refs_ok k) e he
  rw [r.reference m e ok]
  simp only [refTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  let p : Fin 5040 := ⟨e.2.1,ok.1.1.1.2⟩
  let t : Fin 5040 := ⟨e.2.2,ok.1.1.2⟩
  rw [projection p _ (needA k) (by cases k <;> decide),projection t _ (needB k) (by cases k <;> decide),
    ImageGraph.image_and p,ImageGraph.image_and t,Nat.and_assoc,Nat.and_assoc,ok.1.2,ok.2]

/-- A checked orientation may be reused for every contribution on the same projected bits. -/
private theorem witness (r : Rule k) (i : Fin 8157) (g : Nat)
    (h : routeOK (Orbit.expanded i) (HostRoutes.routes i) k g = true) :
    walk (r.term (graph (Orbit.host i))) (parts k.kind ((bases' k.kind)[g]?.getD [])) =
    r.sum (ImageGraph.expandedMask ((table k).mask ((token (HostRoutes.routes i) k g) >>> 13))) := by
  let u := token (HostRoutes.routes i) k g
  let p := u &&& 8191
  let idx := u >>> 13
  change (decide (p<5040) && _ && decide (idx<_) && _) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,cls⟩,_⟩,bits⟩ := h
  let perm : Fin 5040 := ⟨p,hp⟩
  let m := Orbit.image p (Orbit.host i)
  let b := (bases' k.kind)[g]?.getD []
  have orient := orientation k.kind p hp
  change classOf k.kind p=g at cls
  rw [cls] at orient
  change Equivalent (parts k.kind (b.map (vertex (asPerm p)))) _ at orient
  have same : asPerm p=perm := Fin.ext (Nat.mod_eq_of_lt hp)
  rw [same] at orient
  have rel := walk_map k.kind (r.term (graph m)) (vertex perm) (GramRecord.vertex_injective perm) b
  have natural (l : Layout) : r.term (graph m) (l.map (vertex perm)) = r.term (graph (Orbit.host i)) l := by
    rw [← r.map]
    exact congrArg (fun G => r.term G l) (ImageGraph.pull_image perm _)
  rw [funext natural] at rel
  change walk (r.term (graph (Orbit.host i))) (parts k.kind b) = _
  rw [← rel,walk_invariant _ _ _ orient,r.canonical]
  have im := Orbit.kernel_image hp i.isLt
  change PackedPermutation.middle (Orbit.expanded i * Orbit.kernels p) = m at im
  suffices m &&& keep k = (table k).mask idx by rw [this]
  rw [← im]
  unfold PackedPermutation.middle PackedPermutation.place PackedPermutation.radix
  rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc]
  change (((Orbit.expanded i*Orbit.kernels p) / 2^1394) &&& ((2^41-1) &&& keep k)) = _
  have lim : (2^41-1) &&& keep k = keep k := by cases k <;> decide
  rw [lim,← Nat.shiftRight_eq_div_pow]; exact bits

def lookup (k : Part) (score : Nat → Int) (i : Nat) := s (List.range (width k)) fun g =>
  score ((token (HostRoutes.routes i) k g) >>> 13)

theorem Rule.host (r : Rule k) (i : Fin 8157) (ok : hostOK i = true)
    (score : Nat → Int)
    (entries : ∀ j, j<(table k).count → r.sum (ImageGraph.expandedMask ((table k).mask j)) = score j) :
    s layouts (r.term (graph (Orbit.host i))) = lookup k score i := by
  simp only [hostOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have hk : k ∈ ([.one,.three,.five,.degree] : List Part) := by cases k <;> decide
  have range (a : Array Layout) : (List.range a.size).map (fun j => a[j]?.getD []) = a.toList := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2; have hj : j<a.size := by simpa using h2
      simp [hj]
  have ids : (List.range (width k)).map (fun j => (bases' k.kind)[j]?.getD []) = bases k.kind := by
    rw [← bases_eq]; cases k <;> exact range _
  rw [partition_sum k.kind,← ids]
  simp only [lookup,s,List.map_map,Function.comp_def]
  apply congrArg List.sum; apply List.map_congr_left; intro j hj
  have h := ok.1 k hk j hj
  rw [witness r i j h]
  apply entries
  simp only [routeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact h.1.2

end TuranK4Minus.OrbitRule
