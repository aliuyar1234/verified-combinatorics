import Folkman.Record.Data.Group0512
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0640.bin" 51100 10
noncomputable def subtotal640 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51100 else number51101) else (if g < 3 then number51102 else (if g < 4 then number51103 else number51104))) else (if g < 7 then (if g < 6 then number51105 else number51106) else (if g < 8 then number51107 else (if g < 9 then number51108 else number51109))))
theorem piece640 (g : Fin 10) : piece g.val 640 64=subtotal640 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
