import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V0

theorem n0 : Closed 8 0 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2)]) rfl

theorem checked : Closed 8 0 (root 8) := n0

end TuzaSplit.Pattern.K8V0
