import AntimagicTrees.BonusTargets
import AntimagicTrees.FourEven
import AntimagicTrees.FourChainCase
import AntimagicTrees.FourRootMove
import AntimagicTrees.FourRootShape
import AntimagicTrees.FourIndependent
import AntimagicTrees.FourArmEleven

import AntimagicTrees.FourEvenSmall
import AntimagicTrees.FourSwapRows
import AntimagicTrees.FourPackingObstruction
import AntimagicTrees.FourIntervalPacking
import AntimagicTrees.FourRootObstruction
import AntimagicTrees.FourTreeProfiles
import AntimagicTrees.FourProfilePlacement
import AntimagicTrees.FourEvenSupport

namespace AntimagicTrees.Solution

theorem meng_odd : Target_Meng2026_OddAtMostTwoDeg2 := meng_odd_at_most_two

theorem odd_three : Target_OddTrees_AtMostThreeDeg2 := odd_at_most_three

theorem odd_four_large (n : Nat) (large : 57≤n) (odd : n%2=1) (T : FinTree n)
    (count : T.deg2Count≤4) : IsEdgeGraceful T := by
  by_cases few : T.deg2Count≤3
  · exact odd_three n (by omega) odd T few
  obtain ⟨_,_,h⟩ := odd_four_branch_zero_large T large odd (by omega)
  exact h.edgeGraceful

theorem even_two : Target_EvenTrees_AtMostTwoDeg2 := even_at_most_two

theorem all_two : Target_AllTrees_AtMostTwoDeg2 := all_at_most_two

theorem all_three : Target_AllTrees_AtMostThreeDeg2 := all_at_most_three

theorem odd_four_common_neighbor {n} (T : FinTree n) (p : Fin n) (odd : n%2=1)
    (count : T.deg2Count=4) (near : ∀ v, T.deg v=2 → T.adj p v=true) : IsEdgeGraceful T :=
  AntimagicTrees.odd_four_common_neighbor T p odd count near

theorem even_four_between_branches {q} (T : FinTree (q+1)) (odd : q%2=1)
    (count : T.deg2Count=4) (c : Fin (q+1)) (dc : T.deg c=2)
    (branches : ∀ w, T.adj c w=true → 3≤T.deg w) : IsAntimagic T :=
  AntimagicTrees.even_four_between_branches T odd count c dc branches

theorem even_four_center_leaf {q} (T : FinTree (q+1)) (r l : Fin (q+1)) (odd : q%2=1)
    (count : T.deg2Count=4) (near : ∀ v, T.deg v=2 → T.adj r v=true)
    (leaf : T.deg l=1) (edge : T.adj r l=true) (high : 5≤T.deg r) (room : T.deg r≠6) :
    IsAntimagic T := AntimagicTrees.even_four_at_center_leaf T r l odd count near leaf edge high room

export AntimagicTrees (four_cycle_at three_siblings_four_slots four_at_center even_cut_and_swap odd_four_chain_even_blocks)

export AntimagicTrees (choose_four_root four_root_move four_paired_arms four_paired_arms_eleven
  four_chain_even_branch odd_four_induced_chain four_independent_pair_slots)

export AntimagicTrees (four_nonadjacent_pairs gracefulAt_of_signed_core
  four_chains_at_even_root odd_four_spider_at even_four_spider even_four_small all_four_one_branch)

theorem odd_four_through_nine {n} (T : FinTree n) (odd : n%2=1) (small : n≤9)
    (count : T.deg2Count≤4) : IsEdgeGraceful T :=
  AntimagicTrees.odd_four_through_nine T odd small count

theorem odd_four : Target_OddTrees_AtMostFourDeg2 := by
  intro n pos odd T count
  by_cases small : n≤9
  · exact odd_four_through_nine T odd small count
  by_cases few : T.deg2Count≤3
  · exact odd_three n pos odd T few
  obtain ⟨_,_,h⟩ := odd_four_branch_zero T odd (by omega) (by omega)
  exact h.edgeGraceful

theorem all_four_through_nine {n} (T : FinTree n) (size : 3≤n) (small : n≤9)
    (count : T.deg2Count≤4) : IsAntimagic T := by
  by_cases odd : n%2=1
  · exact isEdgeGraceful_implies_isAntimagic (odd_four_through_nine T odd small count)
  by_cases few : T.deg2Count≤3
  · exact all_three n size T few
  by_cases four : n=4
  · subst n; exact antimagic_four T
  exact even_four_small T (by omega) (by omega)

theorem all_four : Target_AllTrees_AtMostFourDeg2 := by
  intro n size T count
  by_cases odd : n%2=1
  · exact isEdgeGraceful_implies_isAntimagic (odd_four n (by omega) odd T count)
  by_cases small : n≤9
  · exact all_four_through_nine T size small count
  by_cases few : T.deg2Count≤3
  · exact all_three n size T few
  cases n with
  | zero => omega
  | succ q => exact even_four_complete T (by omega) (by omega) (by omega)

end AntimagicTrees.Solution
