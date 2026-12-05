import Folkman.Record.Data.Group0576
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0704.bin" 51110 10
noncomputable def subtotal704 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51110 else number51111) else (if g < 3 then number51112 else (if g < 4 then number51113 else number51114))) else (if g < 7 then (if g < 6 then number51115 else number51116) else (if g < 8 then number51117 else (if g < 9 then number51118 else number51119))))
theorem piece704 (g : Fin 10) : piece g.val 704 64=subtotal704 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
