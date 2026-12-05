import Folkman.Record.Data.Group1792
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1920.bin" 51300 10
noncomputable def subtotal1920 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51300 else number51301) else (if g < 3 then number51302 else (if g < 4 then number51303 else number51304))) else (if g < 7 then (if g < 6 then number51305 else number51306) else (if g < 8 then number51307 else (if g < 9 then number51308 else number51309))))
theorem piece1920 (g : Fin 10) : piece g.val 1920 64=subtotal1920 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
