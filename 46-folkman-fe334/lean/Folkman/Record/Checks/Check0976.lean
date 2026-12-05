import Folkman.Record.Checks.Check0880
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row976ok : ∀ s : OrbitMatrix.Shift, Good 976 s := by decide +kernel
private theorem row977ok : ∀ s : OrbitMatrix.Shift, Good 977 s := by decide +kernel
private theorem row978ok : ∀ s : OrbitMatrix.Shift, Good 978 s := by decide +kernel
private theorem row979ok : ∀ s : OrbitMatrix.Shift, Good 979 s := by decide +kernel
private theorem row980ok : ∀ s : OrbitMatrix.Shift, Good 980 s := by decide +kernel
private theorem row981ok : ∀ s : OrbitMatrix.Shift, Good 981 s := by decide +kernel
private theorem row982ok : ∀ s : OrbitMatrix.Shift, Good 982 s := by decide +kernel
private theorem row983ok : ∀ s : OrbitMatrix.Shift, Good 983 s := by decide +kernel
private theorem row984ok : ∀ s : OrbitMatrix.Shift, Good 984 s := by decide +kernel
private theorem row985ok : ∀ s : OrbitMatrix.Shift, Good 985 s := by decide +kernel
private theorem row986ok : ∀ s : OrbitMatrix.Shift, Good 986 s := by decide +kernel
private theorem row987ok : ∀ s : OrbitMatrix.Shift, Good 987 s := by decide +kernel
private theorem row988ok : ∀ s : OrbitMatrix.Shift, Good 988 s := by decide +kernel
private theorem row989ok : ∀ s : OrbitMatrix.Shift, Good 989 s := by decide +kernel
private theorem row990ok : ∀ s : OrbitMatrix.Shift, Good 990 s := by decide +kernel
private theorem row991ok : ∀ s : OrbitMatrix.Shift, Good 991 s := by decide +kernel
theorem check976 : ∀ i, 976 ≤ i → i < 992 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row976ok) (singleton row977ok)) (joinRanges (singleton row978ok) (singleton row979ok))) (joinRanges (joinRanges (singleton row980ok) (singleton row981ok)) (joinRanges (singleton row982ok) (singleton row983ok)))) (joinRanges (joinRanges (joinRanges (singleton row984ok) (singleton row985ok)) (joinRanges (singleton row986ok) (singleton row987ok))) (joinRanges (joinRanges (singleton row988ok) (singleton row989ok)) (joinRanges (singleton row990ok) (singleton row991ok)))))
end Folkman.Solution.RoundTwo.Record
