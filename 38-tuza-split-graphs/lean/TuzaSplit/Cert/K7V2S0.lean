import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K7V2

theorem n0 : Closed 7 2 ⟨7,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5)]) rfl

theorem checked : Closed 7 2 (root 7) := n0

end TuzaSplit.Pattern.K7V2
