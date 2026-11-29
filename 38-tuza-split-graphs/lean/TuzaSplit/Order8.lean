import TuzaSplit.Cert.K8V0S0
import TuzaSplit.Cert.K8V1S0
import TuzaSplit.Cert.K8V2S0
import TuzaSplit.Cert.K8V3S0
import TuzaSplit.Cert.K8V4S0
import TuzaSplit.Cert.K8V5S0
import TuzaSplit.Cert.K8V6S0
import TuzaSplit.Cert.K8V7S0
import TuzaSplit.Cert.K8V8S0
import TuzaSplit.Cert.K8V9S0
import TuzaSplit.Cert.K8V10S0
import TuzaSplit.Cert.K8V11S0
import TuzaSplit.Cert.K8V12S32
import TuzaSplit.Cert.K8V13S187

namespace TuzaSplit.Pattern

theorem exactOrder8 (G : FinGraph n) (cl : Fin n → Bool)
    (card : ((List.finRange n).filter cl).length = 8)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (hind : ∀ a b, cl a = false → cl b = false → G.adj a b = false)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  by_cases high : 14 ≤ v
  · obtain ⟨C,len,ok⟩ := split_clique_edge_cover G (k := 8) ⟨cl,Nat.le_of_eq card,complete,hind⟩
    change C.length ≤ 28 at len
    exact ⟨C,by omega,ok⟩
  apply rootSound G cl v complete hind hv
  dsimp only
  rw [card]
  have cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact K8V0.checked
  · exact K8V1.checked
  · exact K8V2.checked
  · exact K8V3.checked
  · exact K8V4.checked
  · exact K8V5.checked
  · exact K8V6.checked
  · exact K8V7.checked
  · exact K8V8.checked
  · exact K8V9.checked
  · exact K8V10.checked
  · exact K8V11.checked
  · exact K8V12.checked
  · exact K8V13.checked

end TuzaSplit.Pattern
