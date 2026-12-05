import Folkman.Record.Data.Group0256
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0384.bin" 51060 10
noncomputable def subtotal384 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51060 else number51061) else (if g < 3 then number51062 else (if g < 4 then number51063 else number51064))) else (if g < 7 then (if g < 6 then number51065 else number51066) else (if g < 8 then number51067 else (if g < 9 then number51068 else number51069))))
theorem piece384 (g : Fin 10) : piece g.val 384 64=subtotal384 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
