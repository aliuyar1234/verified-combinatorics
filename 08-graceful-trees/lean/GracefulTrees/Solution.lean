import GracefulTrees.CenterSplit
import GracefulTrees.CenterObstruction
import GracefulTrees.BananaTransport
import GracefulTrees.FullSubdivision
import GracefulTrees.DoubleStar
import GracefulTrees.AlphaBranch
import GracefulTrees.HeightTwo
import GracefulTrees.TransferSchedule
import GracefulTrees.Pendant
import GracefulTrees.FourLeaf
import GracefulTrees.EqualArms
import GracefulTrees.Amalgamation
import GracefulTrees.AlphaReverse
import GracefulTrees.Subdivision
import GracefulTrees.RootObstruction
import GracefulTrees.SkeletonDegrees
import GracefulTrees.EndPaths
import GracefulTrees.ThreeEqualArms
import GracefulTrees.BridgeJoin
import GracefulTrees.TwoEdgeArms
import GracefulTrees.SpiderExtraction
import GracefulTrees.DoubleHub
import GracefulTrees.SpinePattern
import GracefulTrees.TwoEnds
import GracefulTrees.UnitMiddle
import GracefulTrees.EndpointCut
import GracefulTrees.FiveLeafReduction
import GracefulTrees.LongExterior
import GracefulTrees.LongMiddle
import GracefulTrees.ShiftedInnerBlock
import GracefulTrees.ShortMiddle
import GracefulTrees.InternalZero
import GracefulTrees.TripleSolution
import GracefulTrees.LobsterFour

namespace GracefulTrees

theorem three_hub_five_leaf_trees :
    ∀ n (T : FinTree n), T.branchDegrees = [3, 3, 3] → IsGraceful T :=
  three_hubs_of_internal_zero three_spider_internal_zero

end GracefulTrees

namespace GracefulTrees.Solution

export GracefulTrees.Transfer (graceful_center_split)
export GracefulTrees.Banana (graceful_height_two_branch_join)
export GracefulTrees.FullSubdivision (graceful_subdivided_double_stars)
export GracefulTrees.LevelTransfer (graceful_ordered_parent_tree graceful_odd_child_blocks
  graceful_odd_three_edge_arms graceful_even_three_edge_arms graceful_branch_and_ordered_parents)

export GracefulTrees (diameter_three_trees three_hub_five_leaf_trees)
export GracefulTrees.Lobster (graceful_four_blocks graceful_paired_lobsters graceful_spaced_pairs
  graceful_compatible_pairs graceful_free_alphabet)

theorem five_leaf_trees : Target_FiveLeafTrees :=
  five_leaf_iff_three_hubs.mpr GracefulTrees.three_hub_five_leaf_trees

export GracefulTrees (alpha_path_prescribed_zero three_spider_hub_zero three_arm_hub_zero_with_empty
  graceful_five_arm_join graceful_double_hub_join graceful_max_degree_two)

theorem five_leg_spiders : Target_FiveLegSpiders := GracefulTrees.five_leg_spiders

theorem four_leaf_trees (n : Nat) (hn : 1≤n) (T : FinTree n) (leaves : T.leafCount≤4) :
    IsGraceful T := GracefulTrees.four_leaf_trees n hn T leaves

theorem double_hub_five_leaf_trees {n} (T : FinTree n)
    (degrees : T.branchDegrees=[4,3] ∨ T.branchDegrees=[3,4]) : IsGraceful T :=
  GracefulTrees.double_hub_five_leaf_trees T degrees

export GracefulTrees (three_spider_internal_zero two_short_spider_internal_zero graceful_degree_four_three_hubs
  graceful_two_degree_three_hubs)
export FinTree (realizes_five_leaf_skeleton)
export GracefulTrees (two_ends_middle_zero graceful_two_ends_middle_arm graceful_one_two_end_triple
  unit_middle_core_zero graceful_unit_middle_triple graceful_long_exterior_triple
  five_leaf_iff_three_hubs)
export PathArithmetic (endpoint_cut_feasible_iff)

end GracefulTrees.Solution
