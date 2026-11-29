import TuzaSplit.Cert.K6V0S0
import TuzaSplit.Cert.K6V1S0
import TuzaSplit.Cert.K6V2S0
import TuzaSplit.Cert.K6V3S0
import TuzaSplit.Cert.K6V4S0
import TuzaSplit.Cert.K6V5S0
import TuzaSplit.Cert.K6V6S0
import TuzaSplit.Cert.K6V7S2

namespace TuzaSplit.Pattern

theorem exactOrder6 (G : FinGraph n) (cl : Fin n → Bool)
    (card : ((List.finRange n).filter cl).length = 6)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  by_cases high : 8 ≤ v
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G (k := 6) ⟨cl,Nat.le_of_eq card,complete,hind⟩
    change C.length ≤ 15 at len
    exact ⟨C,by omega,ok⟩
  apply rootSound G cl v complete hind hv
  dsimp only
  rw [card]
  have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact K6V0.checked
  · exact K6V1.checked
  · exact K6V2.checked
  · exact K6V3.checked
  · exact K6V4.checked
  · exact K6V5.checked
  · exact K6V6.checked
  · exact K6V7.checked

end TuzaSplit.Pattern
