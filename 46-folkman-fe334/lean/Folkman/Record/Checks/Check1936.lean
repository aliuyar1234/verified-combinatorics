import Folkman.Record.Checks.Check1840
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1936ok : ∀ s : OrbitMatrix.Shift, Good 1936 s := by decide +kernel
private theorem row1937ok : ∀ s : OrbitMatrix.Shift, Good 1937 s := by decide +kernel
private theorem row1938ok : ∀ s : OrbitMatrix.Shift, Good 1938 s := by decide +kernel
private theorem row1939ok : ∀ s : OrbitMatrix.Shift, Good 1939 s := by decide +kernel
private theorem row1940ok : ∀ s : OrbitMatrix.Shift, Good 1940 s := by decide +kernel
private theorem row1941ok : ∀ s : OrbitMatrix.Shift, Good 1941 s := by decide +kernel
private theorem row1942ok : ∀ s : OrbitMatrix.Shift, Good 1942 s := by decide +kernel
private theorem row1943ok : ∀ s : OrbitMatrix.Shift, Good 1943 s := by decide +kernel
private theorem row1944ok : ∀ s : OrbitMatrix.Shift, Good 1944 s := by decide +kernel
private theorem row1945ok : ∀ s : OrbitMatrix.Shift, Good 1945 s := by decide +kernel
private theorem row1946ok : ∀ s : OrbitMatrix.Shift, Good 1946 s := by decide +kernel
private theorem row1947ok : ∀ s : OrbitMatrix.Shift, Good 1947 s := by decide +kernel
private theorem row1948ok : ∀ s : OrbitMatrix.Shift, Good 1948 s := by decide +kernel
private theorem row1949ok : ∀ s : OrbitMatrix.Shift, Good 1949 s := by decide +kernel
private theorem row1950ok : ∀ s : OrbitMatrix.Shift, Good 1950 s := by decide +kernel
private theorem row1951ok : ∀ s : OrbitMatrix.Shift, Good 1951 s := by decide +kernel
theorem check1936 : ∀ i, 1936 ≤ i → i < 1952 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1936ok) (singleton row1937ok)) (joinRanges (singleton row1938ok) (singleton row1939ok))) (joinRanges (joinRanges (singleton row1940ok) (singleton row1941ok)) (joinRanges (singleton row1942ok) (singleton row1943ok)))) (joinRanges (joinRanges (joinRanges (singleton row1944ok) (singleton row1945ok)) (joinRanges (singleton row1946ok) (singleton row1947ok))) (joinRanges (joinRanges (singleton row1948ok) (singleton row1949ok)) (joinRanges (singleton row1950ok) (singleton row1951ok)))))
end Folkman.Solution.RoundTwo.Record
