import ReedTriangleFree.Restriction

namespace ReedTriangleFree
namespace FinGraph

variable {n : Nat} (G : FinGraph n)

private def base : Fin (n+n) → Fin n := Fin.addCases id id
private def side : Fin (n+n) → Bool := Fin.addCases (fun _ => false) (fun _ => true)

/-- Join corresponding vertices of two copies precisely where the degree is deficient. -/
def doubleDeficient (d : Nat) : FinGraph (n+n) where
  adj u v := if side u = side v then G.adj (base u) (base v)
    else decide (base u = base v ∧ G.deg (base u) < d)
  loopless u := by simp [G.loopless]
  symm u v := by by_cases h : side u = side v <;> simp [h, Ne.symm, eq_comm, G.symm] <;> grind

theorem double_triangleFree {d : Nat} (h : G.TriangleFree) : (G.doubleDeficient d).TriangleFree := by
  intro u v w
  simp only [doubleDeficient]
  cases a : side u <;> cases b : side v <;> cases c : side w <;>
    simp <;> grind [FinGraph.TriangleFree, G.loopless, G.symm]

private theorem finRange_double :
    List.finRange (n+n) = (List.finRange n).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd n) := by
  simpa only [List.finRange, List.map_ofFn, Function.comp_def, id_eq, Fin.castAdd, Fin.castLE] using (List.ofFn_add (f := fun i : Fin (n+n) => i))

private theorem one_match (v : Fin n) (d : Nat) :
    (List.finRange n).countP (fun w => decide (v = w ∧ G.deg v < d)) =
      if G.deg v < d then 1 else 0 := by
  have perm := List.perm_cons_erase (List.mem_finRange v)
  have z : ((List.finRange n).erase v).countP (fun w => decide (v = w ∧ G.deg v < d)) = 0 :=
    List.countP_eq_zero.mpr fun w hw => by
      have ne := ((List.nodup_finRange n).mem_erase_iff.mp hw).1
      simp [Ne.symm ne]
  rw [perm.countP_eq, List.countP_cons, z]
  simp

theorem deg_double (d : Nat) (u : Fin (n+n)) : (G.doubleDeficient d).deg u =
    G.deg (base u) + (if G.deg (base u) < d then 1 else 0) := by
  have same (i : Fin n) : (List.finRange n).countP (G.adj i) = G.deg i :=
    List.countP_eq_length_filter
  change ((List.finRange (n+n)).filter _).length = _
  rw [← List.countP_eq_length_filter, finRange_double, List.countP_append, List.countP_map, List.countP_map]
  induction u using Fin.addCases <;> rename_i i
  all_goals
    simp only [Function.comp_def, doubleDeficient, side, base, Fin.addCases_left, Fin.addCases_right,
      id_eq, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, G.one_match, same] <;> omega

/-- Pulling colors back along an edge-preserving map colors the domain. -/
theorem color_via_map {m k : Nat} {H : FinGraph m} (p : Fin n → Fin m)
    (hp : ∀ u v, G.adj u v = true → H.adj (p u) (p v) = true) (h : H.Colorable k) :
    G.Colorable k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ p, fun u v e => hc _ _ (hp u v e)⟩

/-- Complete a triangle-free graph to a regular triangle-free graph while preserving
an embedding of its edges (and therefore any original obstruction to coloring). -/
theorem regular_completion {d : Nat} (ht : G.TriangleFree) (hd : G.MaxDegAtMost d) :
    ∃ (m : Nat) (H : FinGraph m) (p : Fin n → Fin m),
      H.TriangleFree ∧ (∀ u, H.deg u = d) ∧
      (∀ u v, H.adj (p u) (p v) = G.adj u v) ∧ (∀ u v, p u = p v → u = v) := by
  suffices aux : ∀ gap : Nat, (∀ u, d ≤ G.deg u + gap) →
      ∃ (m : Nat) (H : FinGraph m) (p : Fin n → Fin m),
        H.TriangleFree ∧ (∀ u, H.deg u = d) ∧
        (∀ u v, H.adj (p u) (p v) = G.adj u v) ∧ (∀ u v, p u = p v → u = v) from
    aux d fun _ => by omega
  intro gap
  induction gap generalizing n with
  | zero =>
    intro lo
    exact ⟨_, G, id, ht, fun u => Nat.le_antisymm (hd u) (by simpa using lo u), fun _ _ => rfl, fun _ _ h => h⟩
  | succ gap ih =>
    intro lo
    let H := G.doubleDeficient d
    have upper : H.MaxDegAtMost d := by
      intro u
      rw [deg_double]
      have := hd (base u)
      split <;> omega
    have lower (u : Fin (n+n)) : d ≤ H.deg u + gap := by
      rw [deg_double]
      have := lo (base u)
      split <;> omega
    obtain ⟨m, R, p, rt, rd, edges, inj⟩ := ih H (G.double_triangleFree ht) upper lower
    refine ⟨m, R, p ∘ Fin.castAdd n, rt, rd, ?_, ?_⟩
    · intro u v
      simpa [Function.comp_def, H, doubleDeficient, side, base] using edges (u.castAdd n) (v.castAdd n)
    · exact fun u v eq => Fin.ext (congrArg (Fin.val (n := n+n)) (inj _ _ eq))

end FinGraph

theorem regular_target_iff {d k : Nat} : Target_Reed_TriangleFree d k ↔
    ∀ (n : Nat) (G : FinGraph n), G.TriangleFree → (∀ u, G.deg u = d) → G.Colorable k := by
  constructor
  · exact fun h n G ht degrees => h n G ht fun u => Nat.le_of_eq (degrees u)
  · intro h n G ht hd
    obtain ⟨m, H, p, tf, reg, edges, _⟩ := G.regular_completion ht hd
    exact G.color_via_map p (fun u v e => (edges u v).trans e) (h m H tf reg)

end ReedTriangleFree
