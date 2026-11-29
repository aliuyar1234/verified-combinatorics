import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K5V2

theorem n0 : Closed 5 2 ⟨6,[(3,5),(4,5)]⟩ :=
  closePacking (ts := [(3,4,5),(0,1,3),(0,2,4)]) rfl

theorem n1 : Closed 5 2 ⟨5,[]⟩ :=
  closeReplies (C := [(0,1),(2,3),(2,4),(3,4)]) (rs := [⟨0,2,5,_,[4,3,1,2,0,5],n0⟩,
⟨0,3,5,_,[4,2,1,3,0,5],n0⟩,
⟨0,4,5,_,[3,2,1,4,0,5],n0⟩,
⟨1,2,5,_,[4,3,0,2,1,5],n0⟩,
⟨1,3,5,_,[4,2,0,3,1,5],n0⟩,
⟨1,4,5,_,[3,2,0,4,1,5],n0⟩]) rfl

theorem checked : Closed 5 2 (root 5) := n1

end TuzaSplit.Pattern.K5V2
