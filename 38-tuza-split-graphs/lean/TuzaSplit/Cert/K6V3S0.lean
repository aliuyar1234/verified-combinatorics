import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K6V3

theorem n0 : Closed 6 3 ⟨6,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5),(2,4,5)]) rfl

theorem checked : Closed 6 3 (root 6) := n0

end TuzaSplit.Pattern.K6V3
