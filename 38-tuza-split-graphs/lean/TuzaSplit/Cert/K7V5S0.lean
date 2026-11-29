import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K7V5

theorem n0 : Closed 7 5 ⟨7,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5),(2,4,5),(2,3,6),(1,4,6)]) rfl

theorem checked : Closed 7 5 (root 7) := n0

end TuzaSplit.Pattern.K7V5
