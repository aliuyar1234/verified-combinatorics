import Folkman.Record.Data.Group3072
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
recordNumerals "../certificates/triangular652/Group3200.bin" 51500 10
noncomputable def subtotal3200 (g : Nat) : Int := (if g < 5 then (if g < 2 then (if g < 1 then number51500 else number51501) else (if g < 3 then number51502 else (if g < 4 then number51503 else number51504))) else (if g < 7 then (if g < 6 then number51505 else number51506) else (if g < 8 then number51507 else (if g < 9 then number51508 else number51509))))
theorem piece3200 (g : Fin 10) : piece g.val 3200 35=subtotal3200 g.val := by decide +kernel +revert
end Folkman.Solution.RoundTwo.Record
