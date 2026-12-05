import Folkman.Record.Checks.Check1600
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1696ok : ∀ s : OrbitMatrix.Shift, Good 1696 s := by decide +kernel
private theorem row1697ok : ∀ s : OrbitMatrix.Shift, Good 1697 s := by decide +kernel
private theorem row1698ok : ∀ s : OrbitMatrix.Shift, Good 1698 s := by decide +kernel
private theorem row1699ok : ∀ s : OrbitMatrix.Shift, Good 1699 s := by decide +kernel
private theorem row1700ok : ∀ s : OrbitMatrix.Shift, Good 1700 s := by decide +kernel
private theorem row1701ok : ∀ s : OrbitMatrix.Shift, Good 1701 s := by decide +kernel
private theorem row1702ok : ∀ s : OrbitMatrix.Shift, Good 1702 s := by decide +kernel
private theorem row1703ok : ∀ s : OrbitMatrix.Shift, Good 1703 s := by decide +kernel
private theorem row1704ok : ∀ s : OrbitMatrix.Shift, Good 1704 s := by decide +kernel
private theorem row1705ok : ∀ s : OrbitMatrix.Shift, Good 1705 s := by decide +kernel
private theorem row1706ok : ∀ s : OrbitMatrix.Shift, Good 1706 s := by decide +kernel
private theorem row1707ok : ∀ s : OrbitMatrix.Shift, Good 1707 s := by decide +kernel
private theorem row1708ok : ∀ s : OrbitMatrix.Shift, Good 1708 s := by decide +kernel
private theorem row1709ok : ∀ s : OrbitMatrix.Shift, Good 1709 s := by decide +kernel
private theorem row1710ok : ∀ s : OrbitMatrix.Shift, Good 1710 s := by decide +kernel
private theorem row1711ok : ∀ s : OrbitMatrix.Shift, Good 1711 s := by decide +kernel
theorem check1696 : ∀ i, 1696 ≤ i → i < 1712 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1696ok) (singleton row1697ok)) (joinRanges (singleton row1698ok) (singleton row1699ok))) (joinRanges (joinRanges (singleton row1700ok) (singleton row1701ok)) (joinRanges (singleton row1702ok) (singleton row1703ok)))) (joinRanges (joinRanges (joinRanges (singleton row1704ok) (singleton row1705ok)) (joinRanges (singleton row1706ok) (singleton row1707ok))) (joinRanges (joinRanges (singleton row1708ok) (singleton row1709ok)) (joinRanges (singleton row1710ok) (singleton row1711ok)))))
end Folkman.Solution.RoundTwo.Record
