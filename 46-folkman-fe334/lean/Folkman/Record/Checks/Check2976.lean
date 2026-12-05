import Folkman.Record.Checks.Check2880
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2976ok : ∀ s : OrbitMatrix.Shift, Good 2976 s := by decide +kernel
private theorem row2977ok : ∀ s : OrbitMatrix.Shift, Good 2977 s := by decide +kernel
private theorem row2978ok : ∀ s : OrbitMatrix.Shift, Good 2978 s := by decide +kernel
private theorem row2979ok : ∀ s : OrbitMatrix.Shift, Good 2979 s := by decide +kernel
private theorem row2980ok : ∀ s : OrbitMatrix.Shift, Good 2980 s := by decide +kernel
private theorem row2981ok : ∀ s : OrbitMatrix.Shift, Good 2981 s := by decide +kernel
private theorem row2982ok : ∀ s : OrbitMatrix.Shift, Good 2982 s := by decide +kernel
private theorem row2983ok : ∀ s : OrbitMatrix.Shift, Good 2983 s := by decide +kernel
private theorem row2984ok : ∀ s : OrbitMatrix.Shift, Good 2984 s := by decide +kernel
private theorem row2985ok : ∀ s : OrbitMatrix.Shift, Good 2985 s := by decide +kernel
private theorem row2986ok : ∀ s : OrbitMatrix.Shift, Good 2986 s := by decide +kernel
private theorem row2987ok : ∀ s : OrbitMatrix.Shift, Good 2987 s := by decide +kernel
private theorem row2988ok : ∀ s : OrbitMatrix.Shift, Good 2988 s := by decide +kernel
private theorem row2989ok : ∀ s : OrbitMatrix.Shift, Good 2989 s := by decide +kernel
private theorem row2990ok : ∀ s : OrbitMatrix.Shift, Good 2990 s := by decide +kernel
private theorem row2991ok : ∀ s : OrbitMatrix.Shift, Good 2991 s := by decide +kernel
theorem check2976 : ∀ i, 2976 ≤ i → i < 2992 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2976ok) (singleton row2977ok)) (joinRanges (singleton row2978ok) (singleton row2979ok))) (joinRanges (joinRanges (singleton row2980ok) (singleton row2981ok)) (joinRanges (singleton row2982ok) (singleton row2983ok)))) (joinRanges (joinRanges (joinRanges (singleton row2984ok) (singleton row2985ok)) (joinRanges (singleton row2986ok) (singleton row2987ok))) (joinRanges (joinRanges (singleton row2988ok) (singleton row2989ok)) (joinRanges (singleton row2990ok) (singleton row2991ok)))))
end Folkman.Solution.RoundTwo.Record
