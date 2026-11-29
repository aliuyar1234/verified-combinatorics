import AntimagicTrees.FourSmallOdd
import AntimagicTrees.FourSmallRows.Q11
import AntimagicTrees.FourSmallRows.Q13
import AntimagicTrees.FourSmallRows.Q15
import AntimagicTrees.FourSmallRows.Q17
import AntimagicTrees.FourSmallRows.Q19
import AntimagicTrees.FourSmallRows.Q21
import AntimagicTrees.FourSmallRows.Q23
import AntimagicTrees.FourSmallRows.Q25
import AntimagicTrees.FourSmallRows.Q27
import AntimagicTrees.FourSmallRows.Q29
import AntimagicTrees.FourSmallRows.Q31
import AntimagicTrees.FourSmallRows.Q33
import AntimagicTrees.FourSmallRows.Q35
import AntimagicTrees.FourSmallRows.Q37
import AntimagicTrees.FourSmallRows.Q39
import AntimagicTrees.FourSmallRows.Q41
import AntimagicTrees.FourSmallRows.Q43
import AntimagicTrees.FourSmallRows.Q45
import AntimagicTrees.FourSmallRows.Q47
import AntimagicTrees.FourSmallRows.Q49
import AntimagicTrees.FourSmallRows.Q51
import AntimagicTrees.FourSmallRows.Q53
import AntimagicTrees.FourSmallRows.Q55

namespace AntimagicTrees

theorem odd_four_branch_zero {q} (T : FinTree q) (odd : q%2=1) (size : 11≤q)
    (four : T.deg2Count=4) : ∃ r, 3≤T.deg r ∧ GracefulAt T r := by
  by_cases large : 57≤q
  · exact odd_four_branch_zero_large T large odd four
  apply odd_four_branch_zero_of_full_rows T odd four
  by_cases atOrder : q=11
  · subst q; exact FourOrder11.cover
  by_cases atOrder : q=13
  · subst q; exact FourOrder13.cover
  by_cases atOrder : q=15
  · subst q; exact FourOrder15.cover
  by_cases atOrder : q=17
  · subst q; exact FourOrder17.cover
  by_cases atOrder : q=19
  · subst q; exact FourOrder19.cover
  by_cases atOrder : q=21
  · subst q; exact FourOrder21.cover
  by_cases atOrder : q=23
  · subst q; exact FourOrder23.cover
  by_cases atOrder : q=25
  · subst q; exact FourOrder25.cover
  by_cases atOrder : q=27
  · subst q; exact FourOrder27.cover
  by_cases atOrder : q=29
  · subst q; exact FourOrder29.cover
  by_cases atOrder : q=31
  · subst q; exact FourOrder31.cover
  by_cases atOrder : q=33
  · subst q; exact FourOrder33.cover
  by_cases atOrder : q=35
  · subst q; exact FourOrder35.cover
  by_cases atOrder : q=37
  · subst q; exact FourOrder37.cover
  by_cases atOrder : q=39
  · subst q; exact FourOrder39.cover
  by_cases atOrder : q=41
  · subst q; exact FourOrder41.cover
  by_cases atOrder : q=43
  · subst q; exact FourOrder43.cover
  by_cases atOrder : q=45
  · subst q; exact FourOrder45.cover
  by_cases atOrder : q=47
  · subst q; exact FourOrder47.cover
  by_cases atOrder : q=49
  · subst q; exact FourOrder49.cover
  by_cases atOrder : q=51
  · subst q; exact FourOrder51.cover
  by_cases atOrder : q=53
  · subst q; exact FourOrder53.cover
  by_cases atOrder : q=55
  · subst q; exact FourOrder55.cover
  omega

end AntimagicTrees
