import AharoniBerger.FiveRightSAT

namespace AharoniBerger.FiveTerminal
open FiveObstBoards

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem board5 : Good [7,9,11,13,14,14] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [7,9,11,13,14,14] R a b c d ha hb hc hd bad

theorem board6 : Good [7,9,10,13,14,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [7,9,10,13,14,15] R a b c d ha hb hc hd bad

theorem board7 : Good [3,9,13,14,14,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [3,9,13,14,14,15] R a b c d ha hb hc hd bad

theorem board8 : Good [3,11,13,13,14,14] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [3,11,13,13,14,14] R a b c d ha hb hc hd bad

theorem board9 : Good [9,14,15,15,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [9,14,15,15,15] R a b c d ha hb hc hd bad

end AharoniBerger.FiveTerminal
