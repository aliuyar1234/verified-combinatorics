import InducibilityP4.SevenTransfer
import InducibilityP4.SevenWeights
import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven
open Flags

private def listTriple (p : Partition) := (p.roots,p.left,p.right)

private theorem sum_aligned (t : Nat) (l : List (Labels × Labels × Labels))
    (align : (partitions t).map listTriple = l) (f : Labels → Labels → Labels → Int) :
    partitionSum t f = total l (fun p => f p.1 p.2.1 p.2.2) := by
  rw [← align]
  simp only [partitionSum, total, List.map_map, Function.comp_def, listTriple]

set_option maxRecDepth 100000 in
private theorem align1 : (partitions 1).map listTriple = Hosts.parts1 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem align3 : (partitions 3).map listTriple = Hosts.parts3 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem align5 : (partitions 5).map listTriple = Hosts.parts5 := by decide +kernel

private theorem grouped {book : Book} {t width} {a : Actions.Tables}
    (law : Actions.Laws book t ((7-t)/2) width a) (ht : t=1 ∨ t=3 ∨ t=5) (G : FinGraph 7) :
    symmetrize (Canon.orders 7) (component book t G) (List.finRange 7) =
      (multiplicity t : Int) * partitionSum t (book.local t G.adj) := by
  apply symmetrize_eq_partitionSum_of_sizes t ht (book.local t G.adj)
  exact ⟨fun _ _ _ _ _ _ hr hl ha pr pl pa => law.local_perm G pr pl pa hr hl ha,
    fun R L A hr hl ha => law.local_transpose G R L A hr hl ha⟩

/-- The catalogue score is the path count and the full correction on the same scale. -/
theorem tally {w1 w3 w5 : Nat} {a1 a3 a5 : Actions.Tables}
    (h1 : Actions.Laws Data.book 1 3 w1 a1) (h3 : Actions.Laws Data.book 3 2 w3 a3)
    (h5 : Actions.Laws Data.book 5 1 w5 a5) (G : FinGraph 7) :
    144 * (10^20 : Int) * Hosts.paths G +
      symmetrize (Canon.orders 7) (correction Data.book G) (List.finRange 7) =
      144 * Hosts.value G := by
  rw [symmetrize_correction, grouped h1 (Or.inl rfl), grouped h3 (Or.inr (Or.inl rfl)),
    grouped h5 (Or.inr (Or.inr rfl)), sum_aligned _ _ align1, sum_aligned _ _ align3,
    sum_aligned _ _ align5]
  change 144 * (10^20 : Int) * Hosts.paths G +
    (5040 * (72 * Hosts.sum1 G) + 840 * (48 * Hosts.sum3 G) + 42 * (240 * Hosts.sum5 G)) =
    144 * (10^20 * Hosts.paths G + 35 * (72 * Hosts.sum1 G + 8 * Hosts.sum3 G + 2 * Hosts.sum5 G))
  omega

end InducibilityP4.Seven
