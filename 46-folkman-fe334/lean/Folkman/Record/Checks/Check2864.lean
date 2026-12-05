import Folkman.Record.Checks.Check2768
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2864ok : ∀ s : OrbitMatrix.Shift, Good 2864 s := by decide +kernel
private theorem row2865ok : ∀ s : OrbitMatrix.Shift, Good 2865 s := by decide +kernel
private theorem row2866ok : ∀ s : OrbitMatrix.Shift, Good 2866 s := by decide +kernel
private theorem row2867ok : ∀ s : OrbitMatrix.Shift, Good 2867 s := by decide +kernel
private theorem row2868ok : ∀ s : OrbitMatrix.Shift, Good 2868 s := by decide +kernel
private theorem row2869ok : ∀ s : OrbitMatrix.Shift, Good 2869 s := by decide +kernel
private theorem row2870ok : ∀ s : OrbitMatrix.Shift, Good 2870 s := by decide +kernel
private theorem row2871ok : ∀ s : OrbitMatrix.Shift, Good 2871 s := by decide +kernel
private theorem row2872ok : ∀ s : OrbitMatrix.Shift, Good 2872 s := by decide +kernel
private theorem row2873ok : ∀ s : OrbitMatrix.Shift, Good 2873 s := by decide +kernel
private theorem row2874ok : ∀ s : OrbitMatrix.Shift, Good 2874 s := by decide +kernel
private theorem row2875ok : ∀ s : OrbitMatrix.Shift, Good 2875 s := by decide +kernel
private theorem row2876ok : ∀ s : OrbitMatrix.Shift, Good 2876 s := by decide +kernel
private theorem row2877ok : ∀ s : OrbitMatrix.Shift, Good 2877 s := by decide +kernel
private theorem row2878ok : ∀ s : OrbitMatrix.Shift, Good 2878 s := by decide +kernel
private theorem row2879ok : ∀ s : OrbitMatrix.Shift, Good 2879 s := by decide +kernel
theorem check2864 : ∀ i, 2864 ≤ i → i < 2880 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2864ok) (singleton row2865ok)) (joinRanges (singleton row2866ok) (singleton row2867ok))) (joinRanges (joinRanges (singleton row2868ok) (singleton row2869ok)) (joinRanges (singleton row2870ok) (singleton row2871ok)))) (joinRanges (joinRanges (joinRanges (singleton row2872ok) (singleton row2873ok)) (joinRanges (singleton row2874ok) (singleton row2875ok))) (joinRanges (joinRanges (singleton row2876ok) (singleton row2877ok)) (joinRanges (singleton row2878ok) (singleton row2879ok)))))
end Folkman.Solution.RoundTwo.Record
