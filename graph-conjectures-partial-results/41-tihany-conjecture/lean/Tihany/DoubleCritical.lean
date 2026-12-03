import Tihany.Critical
import Tihany.CliqueExchange

namespace Tihany.Solution

variable {n : Nat} {G : FinGraph n}

private def pairMap (x y : Fin n) (i : Fin 2) := if i=0 then x else y

private theorem pair_clique {x y} (e : G.adj x y = true) : CliqueMap G (pairMap x y) := by
  intro i j ne
  have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
  by_cases a : i=0 <;> by_cases b : j=0 <;> simp_all [pairMap,G.symm y x]
  have ai : i.val ≠ 0 := fun h => a (Fin.ext h)
  have bj : j.val ≠ 0 := fun h => b (Fin.ext h)
  omega

private theorem pair_image {x y z : Fin n} : InImage (pairMap x y) z ↔ z=x ∨ z=y := by
  constructor
  · rintro ⟨i,h⟩
    by_cases a : i=0 <;> simp_all [pairMap]
  · rintro (rfl|rfl)
    · exact ⟨0,by simp [pairMap]⟩
    · exact ⟨1,by simp [pairMap]⟩

private theorem edge_on {S : Fin n → Bool} (h : G.ChromaticOnAtLeast S 2) :
    ∃ x y : {v // S v = true}, G.adj x.val y.val = true := by
  apply Classical.byContradiction
  intro none
  exact h 1 (by decide) ⟨fun _ => 0,fun x y e => False.elim (none ⟨x,y,e⟩)⟩

private theorem has_edge (G : FinGraph n) (h : G.ChromaticAtLeast 6) :
    ∃ x y, G.adj x y = true := by
  apply Classical.byContradiction
  intro none
  exact h 1 (by decide) ⟨fun _ => 0,fun x y e => False.elim (none ⟨x,y,e⟩)⟩

/-- Isolated vertices are allowed in this edge-deletion condition. -/
def DoubleCriticalSix (G : FinGraph n) : Prop :=
  ∀ x y, G.adj x y = true → G.HasColoringOn (fun z => decide (z≠x ∧ z≠y)) 4

theorem double_critical_six_iff (G : FinGraph n) (h : G.ChromaticAtLeast 6) :
    DoubleCriticalSix G ↔ ¬G.IsTihanySplittable 2 5 := by
  constructor
  · intro dc ⟨S,hs,ht⟩
    obtain ⟨x,y,e⟩ := edge_on hs
    obtain ⟨c,ok⟩ := dc x.val y.val e
    have mem (z : {z // (!S z) = true}) : decide (z.val ≠ x.val ∧ z.val ≠ y.val) = true := by
      have hz := z.property
      exact decide_eq_true ⟨fun eq => by simp [eq,x.property] at hz,fun eq => by simp [eq,y.property] at hz⟩
    exact ht 4 (by decide) ⟨fun z => c ⟨z.val,mem z⟩,fun a b => ok ⟨_,mem a⟩ ⟨_,mem b⟩⟩
  · intro no x y e
    obtain ⟨c,ok,_⟩ := clique_complement_colors (pairMap x y) (pair_clique e) h no
    have out (z : {z // decide (z ≠ x ∧ z ≠ y) = true}) : ¬InImage (pairMap x y) z.val := by
      have hz := of_decide_eq_true z.property
      simpa [pair_image,not_or] using hz
    exact ⟨fun z => c z.val, fun a b => ok _ _ (out a) (out b)⟩

/-- Three colors after deleting two vertices would extend to five on the host. -/
theorem edge_deletion_lower_six (G : FinGraph n) (h : G.ChromaticAtLeast 6) (x y : Fin n) :
    G.ChromaticOnAtLeast (fun z => decide (z≠x ∧ z≠y)) 4 := by
  intro k hk ⟨f,ok⟩
  let c (z : Fin n) : Fin 4 := if a : z≠x ∧ z≠y then (f ⟨z,decide_eq_true a⟩).castLE (by omega) else 0
  have valid (u v) (ou : ¬InImage (pairMap x y) u) (ov : ¬InImage (pairMap x y) v)
      (e : G.adj u v = true) : c u ≠ c v := by
    have hu : u≠x ∧ u≠y := by simpa [pair_image,not_or] using ou
    have hv : v≠x ∧ v≠y := by simpa [pair_image,not_or] using ov
    intro eq
    have val := congrArg Fin.val eq
    exact ok ⟨u,decide_eq_true hu⟩ ⟨v,decide_eq_true hv⟩ e (Fin.ext (by simpa [c,hu,hv] using val))
  obtain ⟨z,cz,_⟩ := common_neighbor_each_color (pairMap x y) h c valid 3
  have val := congrArg Fin.val cz
  by_cases a : z≠x ∧ z≠y
  · have := (f ⟨z,decide_eq_true a⟩).isLt
    simp [c,a] at val
    omega
  · simp [c,a] at val
    contradiction

/-- A counterexample exists exactly when the residual double-critical case
    has a graph. Both the five-clique and the triangle-free cases split. -/
theorem tihany_25_reduction : Target_Tihany 2 5 ↔
    ∀ n (G : FinGraph n), G.ChromaticAtLeast 6 → G.HasColoring 6 →
      G.HasClique 3 → (¬G.HasClique 5) → ¬DoubleCriticalSix G := by
  constructor
  · intro target n G h _ _ free dc
    exact (double_critical_six_iff G h).mp dc (target n G h
      (fun big => free (smaller_clique (by decide : 5≤6) big)))
  · intro residual n G h cap
    apply Classical.byContradiction
    intro no
    obtain ⟨x,y,e⟩ := has_edge G h
    let f := pairMap x y
    have hf : CliqueMap G f := pair_clique e
    have two : G.HasClique 2 := ⟨f,fun i j ne eq => by
      have ed := hf i j ne
      simp [eq,G.loopless] at ed,hf⟩
    have free := fun five => no (split_of_two_cliques 2 3 G h cap two five)
    have three : G.HasClique 3 := by
      obtain ⟨_,_,rep⟩ := clique_complement_colors f hf h no
      obtain ⟨z,_,near⟩ := rep 0
      exact joined_clique hf (g := fun _ : Fin 1 => z)
        (fun i j ne => False.elim (ne (Subsingleton.elim i j))) (fun i _ => near i)
    apply residual n G h _ three free ((double_critical_six_iff G h).mpr no)
    apply Classical.byContradiction
    intro nc
    apply no (split_with_extra_color G 1 5 ?_)
    intro k hk
    by_cases lt : k<6
    · exact h k lt
    · simpa [show k=6 by omega] using nc

end Tihany.Solution
