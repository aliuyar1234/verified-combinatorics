import ReedTriangleFree.Brooks

namespace ReedTriangleFree
namespace FinGraph
variable {n : Nat} {G : FinGraph n}

/-- Color the two sides using disjoint palettes. -/
theorem color_parts (s : Fin n → Bool) {a b : Nat}
    (ha : (G.restrict s).Colorable a) (hb : (G.restrict (fun u => !s u)).Colorable b) :
    G.Colorable (a+b) := by
  obtain ⟨ca, pa⟩ := ha
  obtain ⟨cb, pb⟩ := hb
  refine ⟨fun u => if s u then Fin.castAdd b (ca u) else Fin.natAdd a (cb u), ?_⟩
  intro u v e eq
  cases su : s u <;> cases sv : s v <;> simp only [su,sv,↓reduceIte,Bool.false_eq_true] at eq
  all_goals have vals := congrArg (Fin.val (n := a+b)) eq
  · exact pb u v (by simp [restrict,su,sv,e]) (Fin.ext (by simpa using vals))
  · change a + (cb u).val = (ca v).val at vals
    omega
  · change (ca u).val = a + (cb v).val at vals
    omega
  · exact pa u v (by simp [restrict,su,sv,e]) (Fin.ext vals)

end FinGraph

theorem delta6_of_bipartite_removal {n : Nat} {G : FinGraph n} (ht : G.TriangleFree)
    (s : Fin n → Bool) (bipartite : (G.restrict s).Colorable 2)
    (remainder : (G.restrict (fun u => !s u)).MaxDegAtMost 3) : G.Colorable 5 :=
  FinGraph.color_parts s bipartite (brooks_delta3 n _ (G.triangleFree_restrict ht _) remainder)

end ReedTriangleFree
