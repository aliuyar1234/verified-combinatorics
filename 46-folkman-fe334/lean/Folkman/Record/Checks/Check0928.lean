import Folkman.Record.Checks.Check0832
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row928ok : ∀ s : OrbitMatrix.Shift, Good 928 s := by decide +kernel
private theorem row929ok : ∀ s : OrbitMatrix.Shift, Good 929 s := by decide +kernel
private theorem row930ok : ∀ s : OrbitMatrix.Shift, Good 930 s := by decide +kernel
private theorem row931ok : ∀ s : OrbitMatrix.Shift, Good 931 s := by decide +kernel
private theorem row932ok : ∀ s : OrbitMatrix.Shift, Good 932 s := by decide +kernel
private theorem row933ok : ∀ s : OrbitMatrix.Shift, Good 933 s := by decide +kernel
private theorem row934ok : ∀ s : OrbitMatrix.Shift, Good 934 s := by decide +kernel
private theorem row935ok : ∀ s : OrbitMatrix.Shift, Good 935 s := by decide +kernel
private theorem row936ok : ∀ s : OrbitMatrix.Shift, Good 936 s := by decide +kernel
private theorem row937ok : ∀ s : OrbitMatrix.Shift, Good 937 s := by decide +kernel
private theorem row938ok : ∀ s : OrbitMatrix.Shift, Good 938 s := by decide +kernel
private theorem row939ok : ∀ s : OrbitMatrix.Shift, Good 939 s := by decide +kernel
private theorem row940ok : ∀ s : OrbitMatrix.Shift, Good 940 s := by decide +kernel
private theorem row941ok : ∀ s : OrbitMatrix.Shift, Good 941 s := by decide +kernel
private theorem row942ok : ∀ s : OrbitMatrix.Shift, Good 942 s := by decide +kernel
private theorem row943ok : ∀ s : OrbitMatrix.Shift, Good 943 s := by decide +kernel
theorem check928 : ∀ i, 928 ≤ i → i < 944 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row928ok) (singleton row929ok)) (joinRanges (singleton row930ok) (singleton row931ok))) (joinRanges (joinRanges (singleton row932ok) (singleton row933ok)) (joinRanges (singleton row934ok) (singleton row935ok)))) (joinRanges (joinRanges (joinRanges (singleton row936ok) (singleton row937ok)) (joinRanges (singleton row938ok) (singleton row939ok))) (joinRanges (joinRanges (singleton row940ok) (singleton row941ok)) (joinRanges (singleton row942ok) (singleton row943ok)))))
end Folkman.Solution.RoundTwo.Record
