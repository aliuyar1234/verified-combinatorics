import Folkman.Record.Checks.Check0768
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row864ok : ∀ s : OrbitMatrix.Shift, Good 864 s := by decide +kernel
private theorem row865ok : ∀ s : OrbitMatrix.Shift, Good 865 s := by decide +kernel
private theorem row866ok : ∀ s : OrbitMatrix.Shift, Good 866 s := by decide +kernel
private theorem row867ok : ∀ s : OrbitMatrix.Shift, Good 867 s := by decide +kernel
private theorem row868ok : ∀ s : OrbitMatrix.Shift, Good 868 s := by decide +kernel
private theorem row869ok : ∀ s : OrbitMatrix.Shift, Good 869 s := by decide +kernel
private theorem row870ok : ∀ s : OrbitMatrix.Shift, Good 870 s := by decide +kernel
private theorem row871ok : ∀ s : OrbitMatrix.Shift, Good 871 s := by decide +kernel
private theorem row872ok : ∀ s : OrbitMatrix.Shift, Good 872 s := by decide +kernel
private theorem row873ok : ∀ s : OrbitMatrix.Shift, Good 873 s := by decide +kernel
private theorem row874ok : ∀ s : OrbitMatrix.Shift, Good 874 s := by decide +kernel
private theorem row875ok : ∀ s : OrbitMatrix.Shift, Good 875 s := by decide +kernel
private theorem row876ok : ∀ s : OrbitMatrix.Shift, Good 876 s := by decide +kernel
private theorem row877ok : ∀ s : OrbitMatrix.Shift, Good 877 s := by decide +kernel
private theorem row878ok : ∀ s : OrbitMatrix.Shift, Good 878 s := by decide +kernel
private theorem row879ok : ∀ s : OrbitMatrix.Shift, Good 879 s := by decide +kernel
theorem check864 : ∀ i, 864 ≤ i → i < 880 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row864ok) (singleton row865ok)) (joinRanges (singleton row866ok) (singleton row867ok))) (joinRanges (joinRanges (singleton row868ok) (singleton row869ok)) (joinRanges (singleton row870ok) (singleton row871ok)))) (joinRanges (joinRanges (joinRanges (singleton row872ok) (singleton row873ok)) (joinRanges (singleton row874ok) (singleton row875ok))) (joinRanges (joinRanges (singleton row876ok) (singleton row877ok)) (joinRanges (singleton row878ok) (singleton row879ok)))))
end Folkman.Solution.RoundTwo.Record
