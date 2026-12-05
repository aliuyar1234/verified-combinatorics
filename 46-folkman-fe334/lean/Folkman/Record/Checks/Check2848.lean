import Folkman.Record.Checks.Check2752
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2848ok : ∀ s : OrbitMatrix.Shift, Good 2848 s := by decide +kernel
private theorem row2849ok : ∀ s : OrbitMatrix.Shift, Good 2849 s := by decide +kernel
private theorem row2850ok : ∀ s : OrbitMatrix.Shift, Good 2850 s := by decide +kernel
private theorem row2851ok : ∀ s : OrbitMatrix.Shift, Good 2851 s := by decide +kernel
private theorem row2852ok : ∀ s : OrbitMatrix.Shift, Good 2852 s := by decide +kernel
private theorem row2853ok : ∀ s : OrbitMatrix.Shift, Good 2853 s := by decide +kernel
private theorem row2854ok : ∀ s : OrbitMatrix.Shift, Good 2854 s := by decide +kernel
private theorem row2855ok : ∀ s : OrbitMatrix.Shift, Good 2855 s := by decide +kernel
private theorem row2856ok : ∀ s : OrbitMatrix.Shift, Good 2856 s := by decide +kernel
private theorem row2857ok : ∀ s : OrbitMatrix.Shift, Good 2857 s := by decide +kernel
private theorem row2858ok : ∀ s : OrbitMatrix.Shift, Good 2858 s := by decide +kernel
private theorem row2859ok : ∀ s : OrbitMatrix.Shift, Good 2859 s := by decide +kernel
private theorem row2860ok : ∀ s : OrbitMatrix.Shift, Good 2860 s := by decide +kernel
private theorem row2861ok : ∀ s : OrbitMatrix.Shift, Good 2861 s := by decide +kernel
private theorem row2862ok : ∀ s : OrbitMatrix.Shift, Good 2862 s := by decide +kernel
private theorem row2863ok : ∀ s : OrbitMatrix.Shift, Good 2863 s := by decide +kernel
theorem check2848 : ∀ i, 2848 ≤ i → i < 2864 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2848ok) (singleton row2849ok)) (joinRanges (singleton row2850ok) (singleton row2851ok))) (joinRanges (joinRanges (singleton row2852ok) (singleton row2853ok)) (joinRanges (singleton row2854ok) (singleton row2855ok)))) (joinRanges (joinRanges (joinRanges (singleton row2856ok) (singleton row2857ok)) (joinRanges (singleton row2858ok) (singleton row2859ok))) (joinRanges (joinRanges (singleton row2860ok) (singleton row2861ok)) (joinRanges (singleton row2862ok) (singleton row2863ok)))))
end Folkman.Solution.RoundTwo.Record
