import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K6V0

theorem n0 : Closed 6 0 ⟨6,[]⟩ :=
  closePacking (ts := [(0,1,2)]) rfl

theorem checked : Closed 6 0 (root 6) := n0

end TuzaSplit.Pattern.K6V0
