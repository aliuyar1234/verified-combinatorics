import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V3

theorem n0 : Closed 8 3 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5),(2,4,5)]) rfl

theorem checked : Closed 8 3 (root 8) := n0

end TuzaSplit.Pattern.K8V3
