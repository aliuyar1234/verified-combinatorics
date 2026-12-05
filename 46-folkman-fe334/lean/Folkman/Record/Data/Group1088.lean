import Folkman.Record.Data.Group0960
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1088.bin" 51170 10
noncomputable def subtotal1088 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51170 else number51171) else (if g < 3 then number51172 else (if g < 4 then number51173 else number51174))) else (if g < 7 then (if g < 6 then number51175 else number51176) else (if g < 8 then number51177 else (if g < 9 then number51178 else number51179))))
theorem piece1088 (g : Fin 10) : piece g.val 1088 64=subtotal1088 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
