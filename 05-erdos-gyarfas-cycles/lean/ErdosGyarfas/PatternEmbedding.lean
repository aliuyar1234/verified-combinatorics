import ErdosGyarfas.ForcingTree

namespace ErdosGyarfas.ForcingTree

/-- The source may forget edges. Every fact it does retain must hold on the
indicated distinct names in the larger state. -/
def embedCheck (small big : State) (p : List Nat) :=
  decide (p.length = small.size ∧ Names big p) &&
    p.zipIdx.all fun (a,i) => p.zipIdx.all fun (b,j) =>
      match small.lookup i j with
      | none => true
      | some value => (i == j && !value) || big.lookup a b == some value

theorem embed {k small big} (known : Closed k small) (p : List Nat)
    (ok : embedCheck small big p = true) : Closed k big := by
  intro n G md free f model
  obtain ⟨initial,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨length,bounds,distinct⟩ := of_decide_eq_true initial
  apply known G md free (fun i => f p[i]!)
  have inBounds (i : Nat) (hi : i < p.length) : p[i] < big.size :=
    of_decide_eq_true (List.all_eq_true.mp bounds _ (List.getElem_mem hi))
  have member (i : Nat) (hi : i < p.length) : (p[i],i) ∈ p.zipIdx := by
    have h := List.getElem_mem (l := p.zipIdx) (n := i) (by simpa only [List.length_zipIdx] using hi)
    simpa using h
  constructor
  · intro i j hi hj eq
    have bi : i < p.length := length ▸ hi
    have bj : j < p.length := length ▸ hj
    apply distinct.getElem_inj.mp (model.inj p[i] p[j] (inBounds i bi) (inBounds j bj) _)
    simpa [bi,bj] using eq
  · intro i j b hi hj value
    have bi : i < p.length := length ▸ hi
    have bj : j < p.length := length ▸ hj
    have entry := List.all_eq_true.mp (List.all_eq_true.mp rows _ (member i bi)) _ (member j bj)
    by_cases same : i = j ∧ b = false
    · obtain ⟨rfl,rfl⟩ := same
      exact G.loopless _
    have miss : ¬(i = j ∧ b = false) := same
    have fact : big.lookup p[i] p[j] = some b := by simpa [value,miss] using entry
    simpa [bi,bj] using model.adj _ _ b (inBounds i bi) (inBounds j bj) fact

end ErdosGyarfas.ForcingTree
