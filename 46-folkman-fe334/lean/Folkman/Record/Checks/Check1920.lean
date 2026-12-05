import Folkman.Record.Checks.Check1824
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1920ok : ∀ s : OrbitMatrix.Shift, Good 1920 s := by decide +kernel
private theorem row1921ok : ∀ s : OrbitMatrix.Shift, Good 1921 s := by decide +kernel
private theorem row1922ok : ∀ s : OrbitMatrix.Shift, Good 1922 s := by decide +kernel
private theorem row1923ok : ∀ s : OrbitMatrix.Shift, Good 1923 s := by decide +kernel
private theorem row1924ok : ∀ s : OrbitMatrix.Shift, Good 1924 s := by decide +kernel
private theorem row1925ok : ∀ s : OrbitMatrix.Shift, Good 1925 s := by decide +kernel
private theorem row1926ok : ∀ s : OrbitMatrix.Shift, Good 1926 s := by decide +kernel
private theorem row1927ok : ∀ s : OrbitMatrix.Shift, Good 1927 s := by decide +kernel
private theorem row1928ok : ∀ s : OrbitMatrix.Shift, Good 1928 s := by decide +kernel
private theorem row1929ok : ∀ s : OrbitMatrix.Shift, Good 1929 s := by decide +kernel
private theorem row1930ok : ∀ s : OrbitMatrix.Shift, Good 1930 s := by decide +kernel
private theorem row1931ok : ∀ s : OrbitMatrix.Shift, Good 1931 s := by decide +kernel
private theorem row1932ok : ∀ s : OrbitMatrix.Shift, Good 1932 s := by decide +kernel
private theorem row1933ok : ∀ s : OrbitMatrix.Shift, Good 1933 s := by decide +kernel
private theorem row1934ok : ∀ s : OrbitMatrix.Shift, Good 1934 s := by decide +kernel
private theorem row1935ok : ∀ s : OrbitMatrix.Shift, Good 1935 s := by decide +kernel
theorem check1920 : ∀ i, 1920 ≤ i → i < 1936 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1920ok) (singleton row1921ok)) (joinRanges (singleton row1922ok) (singleton row1923ok))) (joinRanges (joinRanges (singleton row1924ok) (singleton row1925ok)) (joinRanges (singleton row1926ok) (singleton row1927ok)))) (joinRanges (joinRanges (joinRanges (singleton row1928ok) (singleton row1929ok)) (joinRanges (singleton row1930ok) (singleton row1931ok))) (joinRanges (joinRanges (singleton row1932ok) (singleton row1933ok)) (joinRanges (singleton row1934ok) (singleton row1935ok)))))
end Folkman.Solution.RoundTwo.Record
