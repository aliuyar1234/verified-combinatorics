import Folkman.Record.Data.Group2816
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2944.bin" 51460 10
noncomputable def subtotal2944 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51460 else number51461) else (if g < 3 then number51462 else (if g < 4 then number51463 else number51464))) else (if g < 7 then (if g < 6 then number51465 else number51466) else (if g < 8 then number51467 else (if g < 9 then number51468 else number51469))))
theorem piece2944 (g : Fin 10) : piece g.val 2944 64=subtotal2944 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
