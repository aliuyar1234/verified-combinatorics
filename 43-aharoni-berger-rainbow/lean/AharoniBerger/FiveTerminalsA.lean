import AharoniBerger.FiveRightSAT

namespace AharoniBerger.FiveTerminal
open FiveObstBoards

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem board0 : Good [11,13,14,15,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [11,13,14,15,15] R a b c d ha hb hc hd bad

theorem board1 : Good [7,9,10,12,15,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [7,9,10,12,15,15] R a b c d ha hb hc hd bad

theorem board2 : Good [7,9,9,14,14,15] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [7,9,9,14,14,15] R a b c d ha hb hc hd bad

theorem board3 : Good [3,5,9,9,14,14,14] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [3,5,9,9,14,14,14] R a b c d ha hb hc hd bad

theorem board4 : Good [7,7,9,9,10,12,14] := by
  intro R a b c d ha hb hc hd
  apply Classical.byContradiction
  intro bad
  terminal_sat [7,7,9,9,10,12,14] R a b c d ha hb hc hd bad

end AharoniBerger.FiveTerminal
