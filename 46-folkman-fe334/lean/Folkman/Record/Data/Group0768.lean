import Folkman.Record.Data.Group0640
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0768.bin" 51120 10
noncomputable def subtotal768 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51120 else number51121) else (if g < 3 then number51122 else (if g < 4 then number51123 else number51124))) else (if g < 7 then (if g < 6 then number51125 else number51126) else (if g < 8 then number51127 else (if g < 9 then number51128 else number51129))))
theorem piece768 (g : Fin 10) : piece g.val 768 64=subtotal768 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
