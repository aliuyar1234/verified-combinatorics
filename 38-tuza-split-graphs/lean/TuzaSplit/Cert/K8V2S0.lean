import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V2

theorem n0 : Closed 8 2 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5)]) rfl

theorem checked : Closed 8 2 (root 8) := n0

end TuzaSplit.Pattern.K8V2
