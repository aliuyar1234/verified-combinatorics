import Folkman.Record.Checks.Check0912
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1008ok : ∀ s : OrbitMatrix.Shift, Good 1008 s := by decide +kernel
private theorem row1009ok : ∀ s : OrbitMatrix.Shift, Good 1009 s := by decide +kernel
private theorem row1010ok : ∀ s : OrbitMatrix.Shift, Good 1010 s := by decide +kernel
private theorem row1011ok : ∀ s : OrbitMatrix.Shift, Good 1011 s := by decide +kernel
private theorem row1012ok : ∀ s : OrbitMatrix.Shift, Good 1012 s := by decide +kernel
private theorem row1013ok : ∀ s : OrbitMatrix.Shift, Good 1013 s := by decide +kernel
private theorem row1014ok : ∀ s : OrbitMatrix.Shift, Good 1014 s := by decide +kernel
private theorem row1015ok : ∀ s : OrbitMatrix.Shift, Good 1015 s := by decide +kernel
private theorem row1016ok : ∀ s : OrbitMatrix.Shift, Good 1016 s := by decide +kernel
private theorem row1017ok : ∀ s : OrbitMatrix.Shift, Good 1017 s := by decide +kernel
private theorem row1018ok : ∀ s : OrbitMatrix.Shift, Good 1018 s := by decide +kernel
private theorem row1019ok : ∀ s : OrbitMatrix.Shift, Good 1019 s := by decide +kernel
private theorem row1020ok : ∀ s : OrbitMatrix.Shift, Good 1020 s := by decide +kernel
private theorem row1021ok : ∀ s : OrbitMatrix.Shift, Good 1021 s := by decide +kernel
private theorem row1022ok : ∀ s : OrbitMatrix.Shift, Good 1022 s := by decide +kernel
private theorem row1023ok : ∀ s : OrbitMatrix.Shift, Good 1023 s := by decide +kernel
theorem check1008 : ∀ i, 1008 ≤ i → i < 1024 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1008ok) (singleton row1009ok)) (joinRanges (singleton row1010ok) (singleton row1011ok))) (joinRanges (joinRanges (singleton row1012ok) (singleton row1013ok)) (joinRanges (singleton row1014ok) (singleton row1015ok)))) (joinRanges (joinRanges (joinRanges (singleton row1016ok) (singleton row1017ok)) (joinRanges (singleton row1018ok) (singleton row1019ok))) (joinRanges (joinRanges (singleton row1020ok) (singleton row1021ok)) (joinRanges (singleton row1022ok) (singleton row1023ok)))))
end Folkman.Solution.RoundTwo.Record
