import Folkman.Record.Data.Group1536
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1664.bin" 51260 10
noncomputable def subtotal1664 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51260 else number51261) else (if g < 3 then number51262 else (if g < 4 then number51263 else number51264))) else (if g < 7 then (if g < 6 then number51265 else number51266) else (if g < 8 then number51267 else (if g < 9 then number51268 else number51269))))
theorem piece1664 (g : Fin 10) : piece g.val 1664 64=subtotal1664 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
