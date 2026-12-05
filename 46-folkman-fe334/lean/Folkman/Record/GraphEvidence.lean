import Folkman.Record.MapData
import Folkman.RoundTwoQuadratic

namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def residues (i : Nat) (r : Rotation) := (rotate r (seed i).1,rotate r (seed i).2)
def edgeAt (i : Nat) (r : Rotation) : Pair :=
  let e := residues i r
  (vertexFor e.1,vertexFor e.2)
def seedTest (s : Cell) : Bool :=
  let p := findSeed s
  decide (p.1<n ∧ residues p.1 p.2 = (s.a,s.b))
def edgeTest (i : Nat) (r : Rotation) : Bool :=
  let e := edgeAt i r
  decide (candidate.adj e.1 e.2 ∧ pairIndex e = cls i)
def connected (t : Tri) : Prop :=
  let f := fun k => residues (t.corner k).edge (t.corner k).rot
  (f 0).2 = (f 1).1 ∧ (f 0).1 = (f 2).1 ∧ (f 1).2 = (f 2).2
instance (t : Tri) : Decidable (connected t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def triTest (i : Nat) := decide (connected (tri i)) && (corners.all fun p => decide (((tri i).corner p).edge < n))
def rowTest (i : Nat) := (slots i).all fun s => decide (s<3*nt ∧ ((tri (slotTri s)).corner (slotPos s)).edge=i)
def coeffTest (i : Nat) := decide ((rows i).length ≤ 100) && (rows i).all fun t =>
  decide (t.target<n ∧ -(2^41) ≤ t.weight ∧ t.weight ≤ 2^41)
def found (s : Nat) := decide (s ∈ slots (((tri (slotTri s)).corner (slotPos s)).edge))

end Folkman.Solution.RoundTwo.Record
