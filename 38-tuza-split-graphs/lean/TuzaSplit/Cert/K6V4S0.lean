import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K6V4

theorem n0 : Closed 6 4 ⟨7,[(4,6),(5,6)]⟩ :=
  closePacking (ts := [(4,5,6),(0,1,4),(2,3,4),(0,2,5),(1,3,5)]) rfl

theorem n1 : Closed 6 4 ⟨6,[]⟩ :=
  closeReplies (C := [(0,1),(0,2),(1,2),(2,4),(2,5),(3,4),(3,5),(4,5)]) (rs := [⟨0,3,6,_,[5,4,2,1,3,0,6],n0⟩,
⟨0,4,6,_,[5,3,2,1,4,0,6],n0⟩,
⟨0,5,6,_,[4,3,2,1,5,0,6],n0⟩,
⟨1,3,6,_,[5,4,2,0,3,1,6],n0⟩,
⟨1,4,6,_,[5,3,2,0,4,1,6],n0⟩,
⟨1,5,6,_,[4,3,2,0,5,1,6],n0⟩,
⟨2,3,6,_,[5,4,1,0,3,2,6],n0⟩]) rfl

theorem checked : Closed 6 4 (root 6) := n1

end TuzaSplit.Pattern.K6V4
