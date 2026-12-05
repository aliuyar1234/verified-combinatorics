import Folkman.Record.Data.Group3008
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group3136.bin" 51490 10
noncomputable def subtotal3136 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51490 else number51491) else (if g < 3 then number51492 else (if g < 4 then number51493 else number51494))) else (if g < 7 then (if g < 6 then number51495 else number51496) else (if g < 8 then number51497 else (if g < 9 then number51498 else number51499))))
theorem piece3136 (g : Fin 10) : piece g.val 3136 64=subtotal3136 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
