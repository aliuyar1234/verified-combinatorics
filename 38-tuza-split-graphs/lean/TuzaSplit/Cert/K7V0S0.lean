import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K7V0

theorem n0 : Closed 7 0 ⟨7,[]⟩ :=
  closePacking (ts := [(0,1,2)]) rfl

theorem checked : Closed 7 0 (root 7) := n0

end TuzaSplit.Pattern.K7V0
