import Folkman.Record.GraphEvidence

namespace Folkman.Solution.RoundTwo.Record
open Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem keep_rotate : ∀ i : Residue, ∀ r : Rotation, kept (rotate r i) = kept i := by decide +kernel
private theorem label_of_kept : ∀ i : Residue, kept i → label (vertexFor i) = i.val := by decide +kernel

def seedValid (i : Nat) :=
  let ⟨a,b⟩ := seed i
  kept a && kept b && decide (a.val%5 < b.val%5) && Punctured.near a.val b.val &&
    decide (b.val%5*(b.val%5-1)/2 + a.val%5 = cls i)

theorem edge_of_seed (i : Nat) (ok : seedValid i = true) (r : Rotation) :
    candidate.adj (edgeAt i r).1 (edgeAt i r).2 ∧ pairIndex (edgeAt i r)=cls i := by
  let a := (seed i).1
  let b := (seed i).2
  change (kept a && kept b && decide (a.val%5 < b.val%5) && Punctured.near a.val b.val && decide (b.val%5*(b.val%5-1)/2+a.val%5=cls i)) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨ka,kb⟩,ab⟩,near⟩,key⟩ := ok
  have ar := (keep_rotate a r).trans ka
  have br := (keep_rotate b r).trans kb
  have h : OrderedEdge (rotate r a) (rotate r b) := by
    refine ⟨ar,br,?_,?_⟩
    · rw [rotation_class,rotation_class]; exact ab
    · change Punctured.steps.testBit (delta (rotate r a) (rotate r b)).val = true
      rw [rotate_delta]; exact (phase_law (delta a b) near r).2
  refine ⟨edge_adj h,?_⟩
  change max (label (vertexFor (rotate r a))%5) (label (vertexFor (rotate r b))%5) *
    (max (label (vertexFor (rotate r a))%5) (label (vertexFor (rotate r b))%5)-1)/2 +
    min (label (vertexFor (rotate r a))%5) (label (vertexFor (rotate r b))%5) = _
  rw [label_of_kept _ ar,label_of_kept _ br,rotation_class,rotation_class,Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab)]
  exact key

end Folkman.Solution.RoundTwo.Record
