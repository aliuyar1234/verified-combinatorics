import Folkman.Record.GroupSegment
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0064.bin" 51010 10
noncomputable def subtotal64 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51010 else number51011) else (if g < 3 then number51012 else (if g < 4 then number51013 else number51014))) else (if g < 7 then (if g < 6 then number51015 else number51016) else (if g < 8 then number51017 else (if g < 9 then number51018 else number51019))))
theorem piece64 (g : Fin 10) : piece g.val 64 64=subtotal64 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
