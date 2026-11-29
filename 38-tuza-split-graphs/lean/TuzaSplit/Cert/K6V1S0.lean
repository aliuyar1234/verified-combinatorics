import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K6V1

theorem n0 : Closed 6 1 ⟨6,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4)]) rfl

theorem checked : Closed 6 1 (root 6) := n0

end TuzaSplit.Pattern.K6V1
