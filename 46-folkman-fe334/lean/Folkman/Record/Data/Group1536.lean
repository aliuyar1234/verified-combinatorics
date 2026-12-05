import Folkman.Record.Data.Group1408
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1536.bin" 51240 10
noncomputable def subtotal1536 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51240 else number51241) else (if g < 3 then number51242 else (if g < 4 then number51243 else number51244))) else (if g < 7 then (if g < 6 then number51245 else number51246) else (if g < 8 then number51247 else (if g < 9 then number51248 else number51249))))
theorem piece1536 (g : Fin 10) : piece g.val 1536 64=subtotal1536 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
