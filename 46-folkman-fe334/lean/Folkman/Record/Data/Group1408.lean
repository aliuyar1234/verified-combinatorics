import Folkman.Record.Data.Group1280
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1408.bin" 51220 10
noncomputable def subtotal1408 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51220 else number51221) else (if g < 3 then number51222 else (if g < 4 then number51223 else number51224))) else (if g < 7 then (if g < 6 then number51225 else number51226) else (if g < 8 then number51227 else (if g < 9 then number51228 else number51229))))
theorem piece1408 (g : Fin 10) : piece g.val 1408 64=subtotal1408 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
