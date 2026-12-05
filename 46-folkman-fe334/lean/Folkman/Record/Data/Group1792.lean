import Folkman.Record.Data.Group1664
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1792.bin" 51280 10
noncomputable def subtotal1792 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51280 else number51281) else (if g < 3 then number51282 else (if g < 4 then number51283 else number51284))) else (if g < 7 then (if g < 6 then number51285 else number51286) else (if g < 8 then number51287 else (if g < 9 then number51288 else number51289))))
theorem piece1792 (g : Fin 10) : piece g.val 1792 64=subtotal1792 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
