import Folkman.Record.Data.Group0000
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0128.bin" 51020 10
noncomputable def subtotal128 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51020 else number51021) else (if g < 3 then number51022 else (if g < 4 then number51023 else number51024))) else (if g < 7 then (if g < 6 then number51025 else number51026) else (if g < 8 then number51027 else (if g < 9 then number51028 else number51029))))
theorem piece128 (g : Fin 10) : piece g.val 128 64=subtotal128 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
