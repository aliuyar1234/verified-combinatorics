import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V6

theorem n0 : Closed 8 6 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5),(2,4,5),(2,3,6),(1,4,6),(0,5,6)]) rfl

theorem checked : Closed 8 6 (root 8) := n0

end TuzaSplit.Pattern.K8V6
