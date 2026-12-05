import Folkman.Record.Data.Group1984
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2112.bin" 51330 10
noncomputable def subtotal2112 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51330 else number51331) else (if g < 3 then number51332 else (if g < 4 then number51333 else number51334))) else (if g < 7 then (if g < 6 then number51335 else number51336) else (if g < 8 then number51337 else (if g < 9 then number51338 else number51339))))
theorem piece2112 (g : Fin 10) : piece g.val 2112 64=subtotal2112 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
