import Folkman.Record.Data.Group0128
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0256.bin" 51040 10
noncomputable def subtotal256 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51040 else number51041) else (if g < 3 then number51042 else (if g < 4 then number51043 else number51044))) else (if g < 7 then (if g < 6 then number51045 else number51046) else (if g < 8 then number51047 else (if g < 9 then number51048 else number51049))))
theorem piece256 (g : Fin 10) : piece g.val 256 64=subtotal256 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
