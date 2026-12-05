import Folkman.Record.Data.Group0320
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0448.bin" 51070 10
noncomputable def subtotal448 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51070 else number51071) else (if g < 3 then number51072 else (if g < 4 then number51073 else number51074))) else (if g < 7 then (if g < 6 then number51075 else number51076) else (if g < 8 then number51077 else (if g < 9 then number51078 else number51079))))
theorem piece448 (g : Fin 10) : piece g.val 448 64=subtotal448 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
