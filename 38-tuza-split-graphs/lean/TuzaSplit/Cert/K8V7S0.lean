import TuzaSplit.CutPattern

namespace TuzaSplit.Pattern.K8V7

theorem n0 : Closed 8 7 ⟨8,[]⟩ :=
  closePacking (ts := [(0,1,2),(0,3,4),(1,3,5),(2,3,6),(4,5,6),(1,4,7),(2,5,7),(0,6,7)]) rfl

theorem checked : Closed 8 7 (root 8) := n0

end TuzaSplit.Pattern.K8V7
