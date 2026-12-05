import Folkman.Record.Data.Group2112
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2240.bin" 51350 10
noncomputable def subtotal2240 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51350 else number51351) else (if g < 3 then number51352 else (if g < 4 then number51353 else number51354))) else (if g < 7 then (if g < 6 then number51355 else number51356) else (if g < 8 then number51357 else (if g < 9 then number51358 else number51359))))
theorem piece2240 (g : Fin 10) : piece g.val 2240 64=subtotal2240 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
