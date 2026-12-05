import Folkman.Record.Data.Group2688
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2816.bin" 51440 10
noncomputable def subtotal2816 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51440 else number51441) else (if g < 3 then number51442 else (if g < 4 then number51443 else number51444))) else (if g < 7 then (if g < 6 then number51445 else number51446) else (if g < 8 then number51447 else (if g < 9 then number51448 else number51449))))
theorem piece2816 (g : Fin 10) : piece g.val 2816 64=subtotal2816 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
