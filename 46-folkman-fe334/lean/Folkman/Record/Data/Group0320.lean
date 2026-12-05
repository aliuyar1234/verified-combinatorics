import Folkman.Record.Data.Group0192
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group0320.bin" 51050 10
noncomputable def subtotal320 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51050 else number51051) else (if g < 3 then number51052 else (if g < 4 then number51053 else number51054))) else (if g < 7 then (if g < 6 then number51055 else number51056) else (if g < 8 then number51057 else (if g < 9 then number51058 else number51059))))
theorem piece320 (g : Fin 10) : piece g.val 320 64=subtotal320 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
