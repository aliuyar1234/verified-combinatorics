import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K4V1

theorem n0 : Closed 4 1 ⟨5,[(2,4),(3,4)]⟩ :=
  closePacking (ts := [(2,3,4),(0,1,2)]) rfl

theorem n1 : Closed 4 1 ⟨4,[]⟩ :=
  closeReplies (C := [(0,1),(2,3)]) (rs := [⟨0,2,4,_,[3,1,2,0,4],n0⟩,
⟨0,3,4,_,[2,1,3,0,4],n0⟩,
⟨1,2,4,_,[3,0,2,1,4],n0⟩,
⟨1,3,4,_,[2,0,3,1,4],n0⟩]) rfl

theorem checked : Closed 4 1 (root 4) := n1

end TuzaSplit.Pattern.K4V1
