import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K5V0

theorem n0 : Closed 5 0 ⟨5,[]⟩ :=
  closePacking (ts := [(0,1,2)]) rfl

theorem checked : Closed 5 0 (root 5) := n0

end TuzaSplit.Pattern.K5V0
