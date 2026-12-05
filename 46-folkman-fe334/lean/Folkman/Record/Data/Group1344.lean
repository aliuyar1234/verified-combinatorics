import Folkman.Record.Data.Group1216
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1344.bin" 51210 10
noncomputable def subtotal1344 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51210 else number51211) else (if g < 3 then number51212 else (if g < 4 then number51213 else number51214))) else (if g < 7 then (if g < 6 then number51215 else number51216) else (if g < 8 then number51217 else (if g < 9 then number51218 else number51219))))
theorem piece1344 (g : Fin 10) : piece g.val 1344 64=subtotal1344 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
