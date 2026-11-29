import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K7V1

theorem n0 : Closed 7 1 ⟨7,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4)]) rfl

theorem checked : Closed 7 1 (root 7) := n0

end TuzaSplit.Pattern.K7V1
