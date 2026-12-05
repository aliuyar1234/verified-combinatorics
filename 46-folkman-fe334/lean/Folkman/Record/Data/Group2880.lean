import Folkman.Record.Data.Group2752
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2880.bin" 51450 10
noncomputable def subtotal2880 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51450 else number51451) else (if g < 3 then number51452 else (if g < 4 then number51453 else number51454))) else (if g < 7 then (if g < 6 then number51455 else number51456) else (if g < 8 then number51457 else (if g < 9 then number51458 else number51459))))
theorem piece2880 (g : Fin 10) : piece g.val 2880 64=subtotal2880 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
