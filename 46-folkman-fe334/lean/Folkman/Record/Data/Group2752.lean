import Folkman.Record.Data.Group2624
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2752.bin" 51430 10
noncomputable def subtotal2752 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51430 else number51431) else (if g < 3 then number51432 else (if g < 4 then number51433 else number51434))) else (if g < 7 then (if g < 6 then number51435 else number51436) else (if g < 8 then number51437 else (if g < 9 then number51438 else number51439))))
theorem piece2752 (g : Fin 10) : piece g.val 2752 64=subtotal2752 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
