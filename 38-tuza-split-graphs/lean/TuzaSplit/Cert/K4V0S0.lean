import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K4V0

theorem n0 : Closed 4 0 ⟨4,[]⟩ :=
  closePacking (ts := [(0,1,2)]) rfl

theorem checked : Closed 4 0 (root 4) := n0

end TuzaSplit.Pattern.K4V0
