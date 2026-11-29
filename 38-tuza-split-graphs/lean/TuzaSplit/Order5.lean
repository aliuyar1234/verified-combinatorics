import TuzaSplit.Cert.K5V0S0
import TuzaSplit.Cert.K5V1S0
import TuzaSplit.Cert.K5V2S0
import TuzaSplit.Cert.K5V3S0
import TuzaSplit.Cert.K5V4S0

namespace TuzaSplit.Pattern

theorem exactOrder5 (G : FinGraph n) (cl : Fin n → Bool)
    (card : ((List.finRange n).filter cl).length = 5)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  by_cases high : 5 ≤ v
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G (k := 5) ⟨cl,Nat.le_of_eq card,complete,hind⟩
    change C.length ≤ 10 at len
    exact ⟨C,by omega,ok⟩
  apply rootSound G cl v complete hind hv
  dsimp only
  rw [card]
  have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact K5V0.checked
  · exact K5V1.checked
  · exact K5V2.checked
  · exact K5V3.checked
  · exact K5V4.checked

end TuzaSplit.Pattern
