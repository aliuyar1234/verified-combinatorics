import Folkman.Record.Data.Group2944
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group3072.bin" 51480 10
noncomputable def subtotal3072 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51480 else number51481) else (if g < 3 then number51482 else (if g < 4 then number51483 else number51484))) else (if g < 7 then (if g < 6 then number51485 else number51486) else (if g < 8 then number51487 else (if g < 9 then number51488 else number51489))))
theorem piece3072 (g : Fin 10) : piece g.val 3072 64=subtotal3072 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
