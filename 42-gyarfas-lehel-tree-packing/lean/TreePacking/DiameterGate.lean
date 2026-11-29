import TreePacking.Certificate

namespace TreePacking.DiameterGate
open Catalog

/-- The first two digits pick a pair of vertices. The remaining digits
    assign levels. Across an edge the level increases by at most one. -/
def farTest (k m w : Nat) :=
  let level := digit (w >>> 8)
  decide (digit w 0 < k) && decide (digit w 1 < k) &&
  decide (level (digit w 1)+4 < level (digit w 0)) &&
  allBelow (fun x => allBelow (fun y => !bitEdge m x y || decide (level x ≤ level y+1)) k) k

theorem excludes {k m w} {g : FinGraph k} (c : Copy g (bitEdge m))
    (ok : farTest k m w=true) : ¬g.DiamAtMost 4 := by
  obtain ⟨bounds,edges⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,far⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
  let level := digit (w >>> 8)
  have apart : level (digit w 1)+4 < level (digit w 0) := of_decide_eq_true far
  have neigh u v (e : g.adj u v=true) : level (c.label u) ≤ level (c.label v)+1 := by
    have h := allBelow_spec (allBelow_spec edges (c.label u).isLt) (c.label v).isLt
    simpa [c.edge u v e,level] using h
  have walk (d : Nat) (u v) (h : g.DistAtMost d u v) : level (c.label u) ≤ level (c.label v)+d := by
    induction d generalizing u v with
    | zero => change u=v at h; simp [h]
    | succ d ih =>
      rcases h with h|⟨x,e,h⟩
      · have := ih u v h; omega
      · have := ih x v h; have := neigh u x e; omega
  let vs := (List.finRange k).map c.label
  have dup : vs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange k).imp
    (fun ne eq => ne (c.inj _ _ eq)))
  have onto (v : Fin k) : ∃ u,c.label u=v := by
    have h : v∈vs := cover dup (t:=List.finRange k) (by intro x _; exact List.mem_finRange _)
      (by simp [vs]) (List.mem_finRange v)
    obtain ⟨u,_,eq⟩ := List.mem_map.mp h
    exact ⟨u,eq⟩
  obtain ⟨u,hu⟩ := onto ⟨digit w 0,of_decide_eq_true a⟩
  obtain ⟨v,hv⟩ := onto ⟨digit w 1,of_decide_eq_true b⟩
  intro diameter
  have contra := walk 4 u v (diameter u v)
  rw [hu,hv] at contra
  exact Nat.not_lt_of_ge contra apart

end TreePacking.DiameterGate
