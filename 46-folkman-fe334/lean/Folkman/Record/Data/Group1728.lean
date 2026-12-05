import Folkman.Record.Data.Group1600
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1728.bin" 51270 10
noncomputable def subtotal1728 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51270 else number51271) else (if g < 3 then number51272 else (if g < 4 then number51273 else number51274))) else (if g < 7 then (if g < 6 then number51275 else number51276) else (if g < 8 then number51277 else (if g < 9 then number51278 else number51279))))
theorem piece1728 (g : Fin 10) : piece g.val 1728 64=subtotal1728 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
