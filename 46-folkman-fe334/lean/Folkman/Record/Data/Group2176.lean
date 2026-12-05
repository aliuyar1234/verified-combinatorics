import Folkman.Record.Data.Group2048
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2176.bin" 51340 10
noncomputable def subtotal2176 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51340 else number51341) else (if g < 3 then number51342 else (if g < 4 then number51343 else number51344))) else (if g < 7 then (if g < 6 then number51345 else number51346) else (if g < 8 then number51347 else (if g < 9 then number51348 else number51349))))
theorem piece2176 (g : Fin 10) : piece g.val 2176 64=subtotal2176 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
