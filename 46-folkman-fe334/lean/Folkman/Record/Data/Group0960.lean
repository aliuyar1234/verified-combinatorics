import Folkman.Record.Data.Group0832
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0960.bin" 51150 10
noncomputable def subtotal960 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51150 else number51151) else (if g < 3 then number51152 else (if g < 4 then number51153 else number51154))) else (if g < 7 then (if g < 6 then number51155 else number51156) else (if g < 8 then number51157 else (if g < 9 then number51158 else number51159))))
theorem piece960 (g : Fin 10) : piece g.val 960 64=subtotal960 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
