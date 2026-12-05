import Folkman.Record.Data.Group0896
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1024.bin" 51160 10
noncomputable def subtotal1024 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51160 else number51161) else (if g < 3 then number51162 else (if g < 4 then number51163 else number51164))) else (if g < 7 then (if g < 6 then number51165 else number51166) else (if g < 8 then number51167 else (if g < 9 then number51168 else number51169))))
theorem piece1024 (g : Fin 10) : piece g.val 1024 64=subtotal1024 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
