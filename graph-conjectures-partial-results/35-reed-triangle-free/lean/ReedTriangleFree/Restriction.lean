import ReedTriangleFree.Partition

namespace ReedTriangleFree
namespace FinGraph

variable {n : Nat} (G : FinGraph n)

/-- Keep the induced edges on the selected vertices, isolating the other labels. -/
def restrict (s : Fin n → Bool) : FinGraph n where
  adj u v := G.adj u v && s u && s v
  loopless u := by simp [G.loopless]
  symm u v := by rw [G.symm u v]; simp [Bool.and_left_comm, Bool.and_comm]

theorem triangleFree_restrict (h : G.TriangleFree) (s : Fin n → Bool) :
    (G.restrict s).TriangleFree := by
  intro u v w huv hvw
  simp only [restrict, Bool.and_eq_true] at huv hvw
  simp [restrict, h u v w huv.1.1 hvw.1.1]

theorem deg_restrict (s : Fin n → Bool) (v : Fin n) :
    (G.restrict s).deg v = if s v then G.neighborsIn s v true else 0 := by
  cases h : s v <;> simp [deg, restrict, h, neighborsIn, List.countP_eq_length_filter]

theorem zero_neighbors_independent {s : Fin n → Bool} (v w : Fin n)
    (deg : G.neighborsIn s v (s w) = 0) : G.adj v w = false := by
  have h := List.countP_eq_zero.mp deg w (List.mem_finRange w)
  simpa using h

/-- Deleting any dominating set drops the degree bound by one. In particular this
applies to every maximal independent set. -/
theorem degree_after_dominating_set {d : Nat} (hd : G.MaxDegAtMost (d+1))
    (keep : Fin n → Bool)
    (dom : ∀ u, keep u = true → ∃ v, keep v = false ∧ G.adj u v = true) :
    (G.restrict keep).MaxDegAtMost d := by
  intro u
  rw [G.deg_restrict]
  cases hu : keep u with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    obtain ⟨v,hv,edge⟩ := dom u hu
    have pos : 0 < G.neighborsIn keep u false := List.countP_pos_iff.mpr
      ⟨v,List.mem_finRange v,by simp [edge,hv]⟩
    have sum := G.neighborsIn_split keep u
    have bound := hd u
    omega

/-- An independent part and a colorable complementary part use one extra color. -/
theorem extend_independent {s : Fin n → Bool} {k : Nat}
    (hc : (G.restrict s).Colorable k)
    (hi : ∀ v w, s v = false → s w = false → G.adj v w = false) :
    G.Colorable (k+1) := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun v => if s v then (c v).castSucc else Fin.last k, ?_⟩
  intro u v huv
  cases a : s u <;> cases b : s v <;> simp [a, b]
  · rw [hi u v a b] at huv
    contradiction
  · exact Fin.ne_of_gt (Fin.castSucc_lt_last _)
  · exact Fin.ne_of_lt (Fin.castSucc_lt_last _)
  · exact fun he => hc u v (by simp [restrict, huv, a, b]) (Fin.ext (congrArg (Fin.val (n := k+1)) he))

end FinGraph

theorem reed_step {d k : Nat} (h : Target_Reed_TriangleFree d k) :
    Target_Reed_TriangleFree (d+1) (k+1) := by
  intro n G ht hd
  obtain ⟨s, hs⟩ := G.lovasz_partition (fun _ => 0) (fun _ => d) (by intro v; simpa using hd v)
  apply G.extend_independent (s := s)
  · apply h n _ (G.triangleFree_restrict ht s)
    intro v
    have hv := hs v
    cases e : s v <;> simp_all [G.deg_restrict]
  · intro v w hv hw
    have z := hs v
    apply G.zero_neighbors_independent (s := s) v w
    simpa [hv, hw] using z

theorem delta5_implies_delta6 (h : Target_Reed_Delta5_TriangleFree) :
    Target_Reed_Delta6_TriangleFree := reed_step h

end ReedTriangleFree
