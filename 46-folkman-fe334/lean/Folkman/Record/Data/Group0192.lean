import Folkman.Record.Data.Group0064
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0192.bin" 51030 10
noncomputable def subtotal192 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51030 else number51031) else (if g < 3 then number51032 else (if g < 4 then number51033 else number51034))) else (if g < 7 then (if g < 6 then number51035 else number51036) else (if g < 8 then number51037 else (if g < 9 then number51038 else number51039))))
theorem piece192 (g : Fin 10) : piece g.val 192 64=subtotal192 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
