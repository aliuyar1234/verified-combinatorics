import TuzaSplit.Cert.K4V0S0
import TuzaSplit.Cert.K4V1S0
import TuzaSplit.Cert.K4V2S0

namespace TuzaSplit.Pattern

theorem exactOrder4 (G : FinGraph n) (cl : Fin n → Bool)
    (card : ((List.finRange n).filter cl).length = 4)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  by_cases high : 3 ≤ v
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G (k := 4) ⟨cl,Nat.le_of_eq card,complete,hind⟩
    change C.length ≤ 6 at len
    exact ⟨C,by omega,ok⟩
  apply rootSound G cl v complete hind hv
  dsimp only
  rw [card]
  have cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact K4V0.checked
  · exact K4V1.checked
  · exact K4V2.checked

end TuzaSplit.Pattern
