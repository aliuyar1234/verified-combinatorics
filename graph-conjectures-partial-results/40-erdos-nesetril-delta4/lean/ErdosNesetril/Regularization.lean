import ErdosNesetril.Targets
import Std

namespace ErdosNesetril.Solution
open FinGraph


private def joinCopies (G : FinGraph n) (d : Nat) (u v : Fin n) : Bool :=
  (v == u) && decide (G.degree u < d)

private theorem join_comm (G : FinGraph n) (d : Nat) (u v : Fin n) :
    joinCopies G d u v = joinCopies G d v u := by
  by_cases h : u = v
  · subst v; rfl
  · simp [joinCopies, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

/-- Two copies, matched at precisely those vertices whose degree is below the cap. -/
private def double (G : FinGraph n) (d : Nat) : FinGraph (n+n) where
  adj := Fin.addCases (fun u => Fin.addCases (G.adj u) (joinCopies G d u))
                      (fun u => Fin.addCases (joinCopies G d u) (G.adj u))
  loopless := by
    intro v
    induction v using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,G.loopless]
  symm := by
    intro u v
    induction u using Fin.addCases <;> induction v using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,G.symm,join_comm]

private theorem count_double (p : Fin (n+n) → Bool) :
    ((List.finRange (n+n)).filter p).length =
      ((List.finRange n).filter (fun x => p (x.castAdd n))).length +
      ((List.finRange n).filter (fun x => p (x.natAdd n))).length := by
  have e : List.finRange (n+n) = (List.finRange n).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd n) := by
    simp only [List.finRange,List.map_ofFn,Function.comp_def]
    exact List.ofFn_add
  simp [e, ← List.countP_eq_length_filter,Function.comp_def]

private theorem join_degree (G : FinGraph n) (d : Nat) (u : Fin n) :
    ((List.finRange n).filter (joinCopies G d u)).length = if G.degree u < d then 1 else 0 := by
  by_cases h : G.degree u < d
  · have eqp : joinCopies G d u = (fun v => v == u) := by funext v; simp [joinCopies,h]
    rw [eqp, ← List.countP_eq_length_filter, ite_eq_left h]
    exact (List.nodup_finRange n).count_of_mem (List.mem_finRange u)
  · have eqp : joinCopies G d u = (fun _ => false) := by funext v; simp [joinCopies,h]
    simp [eqp,h]

private theorem degrees_double (G : FinGraph n) (d : Nat) (x : Fin (n+n)) :
    ∃ u : Fin n, (double G d).degree x = G.degree u + (if G.degree u < d then 1 else 0) := by
  induction x using Fin.addCases with
  | left x =>
    refine ⟨x,?_⟩
    unfold degree
    rw [count_double]
    simp [-Fin.natAdd_eq_addNat,double,join_degree,degree] <;> rfl
  | right x =>
    refine ⟨x,?_⟩
    unfold degree
    rw [count_double]
    simp [-Fin.natAdd_eq_addNat,double,join_degree,degree,Nat.add_comm] <;> rfl

private theorem restrict_double {G : FinGraph n} {k d : Nat}
    (hc : (double G d).HasStrongEdgeColoring k) : G.HasStrongEdgeColoring k := by
  obtain ⟨c,hs,hp⟩ := hc
  let f := fun (u : Fin n) => Fin.castAdd n u
  have adj (u v : Fin n) : (double G d).adj (f u) (f v) = G.adj u v := by simp [-Fin.natAdd_eq_addNat,double,f]
  refine ⟨fun u v => c (f u) (f v), fun u v h => hs _ _ (by rwa [adj]), ?_⟩
  intro u v x y huv hxy hd hr
  apply hp _ _ _ _ (by rwa [adj]) (by rwa [adj])
  · simpa [SameUnorderedEdge,f,Fin.ext_iff] using hd
  · simpa [EdgesConflict,f,double,Fin.ext_iff] using hr

private theorem bip_double {G : FinGraph n} {d : Nat} (h : G.IsBipartite) :
    (double G d).IsBipartite := by
  obtain ⟨s,hs⟩ := h
  refine ⟨Fin.addCases s (fun x => !(s x)), ?_⟩
  intro u v
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat,double,joinCopies] <;> grind

/-- Completing the degrees preserves noncolorability and, when present, bipartiteness. -/
theorem regular_counterexample {n d k : Nat} (G : FinGraph n) (cap : G.MaxDegAtMost d)
    (bad : ¬G.HasStrongEdgeColoring k) :
    ∃ (m : Nat) (H : FinGraph m), (∀ v, H.degree v = d) ∧ ¬H.HasStrongEdgeColoring k ∧
      (G.IsBipartite → H.IsBipartite) := by
  suffices step : ∀ t : Nat, ∃ (m : Nat) (H : FinGraph m),
      (∀ v, min t d ≤ H.degree v ∧ H.degree v ≤ d) ∧ ¬H.HasStrongEdgeColoring k ∧
      (G.IsBipartite → H.IsBipartite) by
    obtain ⟨m,H,range,hbad,hb⟩ := step d
    exact ⟨m,H,fun v => by have := range v; omega,hbad,hb⟩
  intro t
  induction t with
  | zero => exact ⟨n,G,fun v => ⟨by simp,cap v⟩,bad,id⟩
  | succ t ih =>
    obtain ⟨m,H,range,hbad,hb⟩ := ih
    refine ⟨m+m,double H d,?_,fun hc => hbad (restrict_double hc),fun h => bip_double (hb h)⟩
    intro x
    obtain ⟨u,eq⟩ := degrees_double H d x
    have := range u
    rw [eq]
    split <;> omega

theorem delta4_iff_regular : Target_ErdosNesetril_Delta4 ↔
    ∀ n (G : FinGraph n), (∀ v, G.degree v = 4) → G.HasStrongEdgeColoring 20 := by
  constructor
  · exact fun h n G reg => h n G (fun v => Nat.le_of_eq (reg v))
  · intro h n G cap
    apply Classical.byContradiction
    intro bad
    obtain ⟨m,H,reg,fail,_⟩ := regular_counterexample G cap bad
    exact fail (h m H reg)

theorem bipartite_delta4_iff_regular : Target_BrualdiQuinn_Delta4 ↔
    ∀ n (G : FinGraph n), (∀ v, G.degree v = 4) → G.IsBipartite → G.HasStrongEdgeColoring 16 := by
  constructor
  · exact fun h n G reg => h n G (fun v => Nat.le_of_eq (reg v))
  · intro h n G cap bip
    apply Classical.byContradiction
    intro bad
    obtain ⟨m,H,reg,fail,keep⟩ := regular_counterexample G cap bad
    exact fail (h m H reg (keep bip))

end ErdosNesetril.Solution
