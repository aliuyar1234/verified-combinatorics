import TuzaSplit.Cert.K7V0S0
import TuzaSplit.Cert.K7V1S0
import TuzaSplit.Cert.K7V2S0
import TuzaSplit.Cert.K7V3S0
import TuzaSplit.Cert.K7V4S0
import TuzaSplit.Cert.K7V5S0
import TuzaSplit.Cert.K7V6S0
import TuzaSplit.Cert.K7V7S0
import TuzaSplit.Cert.K7V8S0
import TuzaSplit.Cert.K7V9S0
import TuzaSplit.Cert.K7V10S4

namespace TuzaSplit.Pattern

theorem exactOrder7 (G : FinGraph n) (cl : Fin n → Bool)
    (card : ((List.finRange n).filter cl).length = 7)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  by_cases high : 11 ≤ v
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G (k := 7) ⟨cl,Nat.le_of_eq card,complete,hind⟩
    change C.length ≤ 21 at len
    exact ⟨C,by omega,ok⟩
  apply rootSound G cl v complete hind hv
  dsimp only
  rw [card]
  have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact K7V0.checked
  · exact K7V1.checked
  · exact K7V2.checked
  · exact K7V3.checked
  · exact K7V4.checked
  · exact K7V5.checked
  · exact K7V6.checked
  · exact K7V7.checked
  · exact K7V8.checked
  · exact K7V9.checked
  · exact K7V10.checked

end TuzaSplit.Pattern
