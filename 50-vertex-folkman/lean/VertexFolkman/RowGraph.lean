import VertexFolkman.ColorModel

namespace VertexFolkman.Refutation

def rowAdj {n : Nat} (row : Nat → Nat) (v w : Fin n) := (row v.val).testBit w.val

def ofRows {n : Nat} (row : Nat → Nat)
    (l : ∀ v : Fin n, rowAdj row v v = false)
    (s : ∀ v w : Fin n, rowAdj row v w = rowAdj row w v) : FinGraph n :=
  ⟨rowAdj row,l,s⟩

theorem noFour {n row l s}
    (h : ∀ a b c : Fin n, rowAdj row a b = true → rowAdj row a c = true →
      rowAdj row b c = true → row a.val &&& row b.val &&& row c.val = 0) :
    (ofRows row l s : FinGraph n).IsK4Free := by
  intro a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩
  have no := congrArg (fun m : Nat => m.testBit d.val) (h a b c hab hac hbc)
  change (row a.val).testBit d.val = true at had
  change (row b.val).testBit d.val = true at hbd
  change (row c.val).testBit d.val = true at hcd
  simp [Nat.testBit_and,had,hbd,hcd] at no

end VertexFolkman.Refutation
