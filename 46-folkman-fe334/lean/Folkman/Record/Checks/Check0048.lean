import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row48ok : ∀ s : OrbitMatrix.Shift, Good 48 s := by decide +kernel
private theorem row49ok : ∀ s : OrbitMatrix.Shift, Good 49 s := by decide +kernel
private theorem row50ok : ∀ s : OrbitMatrix.Shift, Good 50 s := by decide +kernel
private theorem row51ok : ∀ s : OrbitMatrix.Shift, Good 51 s := by decide +kernel
private theorem row52ok : ∀ s : OrbitMatrix.Shift, Good 52 s := by decide +kernel
private theorem row53ok : ∀ s : OrbitMatrix.Shift, Good 53 s := by decide +kernel
private theorem row54ok : ∀ s : OrbitMatrix.Shift, Good 54 s := by decide +kernel
private theorem row55ok : ∀ s : OrbitMatrix.Shift, Good 55 s := by decide +kernel
private theorem row56ok : ∀ s : OrbitMatrix.Shift, Good 56 s := by decide +kernel
private theorem row57ok : ∀ s : OrbitMatrix.Shift, Good 57 s := by decide +kernel
private theorem row58ok : ∀ s : OrbitMatrix.Shift, Good 58 s := by decide +kernel
private theorem row59ok : ∀ s : OrbitMatrix.Shift, Good 59 s := by decide +kernel
private theorem row60ok : ∀ s : OrbitMatrix.Shift, Good 60 s := by decide +kernel
private theorem row61ok : ∀ s : OrbitMatrix.Shift, Good 61 s := by decide +kernel
private theorem row62ok : ∀ s : OrbitMatrix.Shift, Good 62 s := by decide +kernel
private theorem row63ok : ∀ s : OrbitMatrix.Shift, Good 63 s := by decide +kernel
theorem check48 : ∀ i, 48 ≤ i → i < 64 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row48ok) (singleton row49ok)) (joinRanges (singleton row50ok) (singleton row51ok))) (joinRanges (joinRanges (singleton row52ok) (singleton row53ok)) (joinRanges (singleton row54ok) (singleton row55ok)))) (joinRanges (joinRanges (joinRanges (singleton row56ok) (singleton row57ok)) (joinRanges (singleton row58ok) (singleton row59ok))) (joinRanges (joinRanges (singleton row60ok) (singleton row61ok)) (joinRanges (singleton row62ok) (singleton row63ok)))))
end Folkman.Solution.RoundTwo.Record
