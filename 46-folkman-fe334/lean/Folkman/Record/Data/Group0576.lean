import Folkman.Record.Data.Group0448
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0576.bin" 51090 10
noncomputable def subtotal576 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51090 else number51091) else (if g < 3 then number51092 else (if g < 4 then number51093 else number51094))) else (if g < 7 then (if g < 6 then number51095 else number51096) else (if g < 8 then number51097 else (if g < 9 then number51098 else number51099))))
theorem piece576 (g : Fin 10) : piece g.val 576 64=subtotal576 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
