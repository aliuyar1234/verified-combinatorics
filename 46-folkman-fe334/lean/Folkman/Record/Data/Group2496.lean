import Folkman.Record.Data.Group2368
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group2496.bin" 51390 10
noncomputable def subtotal2496 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51390 else number51391) else (if g < 3 then number51392 else (if g < 4 then number51393 else number51394))) else (if g < 7 then (if g < 6 then number51395 else number51396) else (if g < 8 then number51397 else (if g < 9 then number51398 else number51399))))
theorem piece2496 (g : Fin 10) : piece g.val 2496 64=subtotal2496 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
