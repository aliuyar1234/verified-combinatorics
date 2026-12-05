import Folkman.Record.Data.Group2880
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group3008.bin" 51470 10
noncomputable def subtotal3008 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51470 else number51471) else (if g < 3 then number51472 else (if g < 4 then number51473 else number51474))) else (if g < 7 then (if g < 6 then number51475 else number51476) else (if g < 8 then number51477 else (if g < 9 then number51478 else number51479))))
theorem piece3008 (g : Fin 10) : piece g.val 3008 64=subtotal3008 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
