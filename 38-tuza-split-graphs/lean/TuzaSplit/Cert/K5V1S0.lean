import TuzaSplit.Pattern

namespace TuzaSplit.Pattern.K5V1

theorem n0 : Closed 5 1 ⟨5,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4)]) rfl

theorem checked : Closed 5 1 (root 5) := n0

end TuzaSplit.Pattern.K5V1
