import Folkman.Record.Data.Group2560
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2688.bin" 51420 10
noncomputable def subtotal2688 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51420 else number51421) else (if g < 3 then number51422 else (if g < 4 then number51423 else number51424))) else (if g < 7 then (if g < 6 then number51425 else number51426) else (if g < 8 then number51427 else (if g < 9 then number51428 else number51429))))
theorem piece2688 (g : Fin 10) : piece g.val 2688 64=subtotal2688 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
