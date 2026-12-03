import ErdosNesetril.Defs
import Std

namespace ErdosNesetril.Solution
open FinGraph

/-- Pull a strong coloring back along an adjacency-preserving vertex map
    that is injective on each neighborhood. The map may identify distant vertices. -/
theorem color_pullback {G : FinGraph n} {H : FinGraph m} (f : Fin n → Fin m)
    (hom : ∀ a b, G.adj a b = true → H.adj (f a) (f b) = true)
    (localInj : ∀ u a b, G.adj u a = true → G.adj u b = true → f a = f b → a = b)
    (hc : H.HasStrongEdgeColoring k) : G.HasStrongEdgeColoring k := by
  obtain ⟨c,hs,hp⟩ := hc
  refine ⟨fun a b => c (f a) (f b), fun a b h => hs _ _ (hom a b h), ?_⟩
  intro a b x y hab hxy hd hr
  have rev (u v : Fin n) (h : G.adj u v = true) : G.adj v u = true := by rwa [G.symm]
  have distinct (u v : Fin n) (h : G.adj u v = true) : f u ≠ f v := by
    intro eq
    have hh := hom u v h
    rw [eq,H.loopless] at hh
    contradiction
  apply hp _ _ _ _ (hom a b hab) (hom x y hxy)
  · unfold SameUnorderedEdge at *
    unfold EdgesConflict at hr
    grind
  · unfold EdgesConflict at *
    grind

end ErdosNesetril.Solution
