import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V1

theorem n0 : Closed 8 1 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4)]) rfl

theorem checked : Closed 8 1 (root 8) := n0

end TuzaSplit.Pattern.K8V1
