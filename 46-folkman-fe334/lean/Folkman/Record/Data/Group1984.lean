import Folkman.Record.Data.Group1856
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group1984.bin" 51310 10
noncomputable def subtotal1984 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51310 else number51311) else (if g < 3 then number51312 else (if g < 4 then number51313 else number51314))) else (if g < 7 then (if g < 6 then number51315 else number51316) else (if g < 8 then number51317 else (if g < 9 then number51318 else number51319))))
theorem piece1984 (g : Fin 10) : piece g.val 1984 64=subtotal1984 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
