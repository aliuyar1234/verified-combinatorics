import Folkman.Record.Data.Group0384
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0512.bin" 51080 10
noncomputable def subtotal512 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51080 else number51081) else (if g < 3 then number51082 else (if g < 4 then number51083 else number51084))) else (if g < 7 then (if g < 6 then number51085 else number51086) else (if g < 8 then number51087 else (if g < 9 then number51088 else number51089))))
theorem piece512 (g : Fin 10) : piece g.val 512 64=subtotal512 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
