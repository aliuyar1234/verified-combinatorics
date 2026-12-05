import Folkman.Record.Data.Group1728
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1856.bin" 51290 10
noncomputable def subtotal1856 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51290 else number51291) else (if g < 3 then number51292 else (if g < 4 then number51293 else number51294))) else (if g < 7 then (if g < 6 then number51295 else number51296) else (if g < 8 then number51297 else (if g < 9 then number51298 else number51299))))
theorem piece1856 (g : Fin 10) : piece g.val 1856 64=subtotal1856 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
