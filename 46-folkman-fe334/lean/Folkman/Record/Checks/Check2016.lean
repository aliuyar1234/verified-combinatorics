import Folkman.Record.Checks.Check1920
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2016ok : ∀ s : OrbitMatrix.Shift, Good 2016 s := by decide +kernel
private theorem row2017ok : ∀ s : OrbitMatrix.Shift, Good 2017 s := by decide +kernel
private theorem row2018ok : ∀ s : OrbitMatrix.Shift, Good 2018 s := by decide +kernel
private theorem row2019ok : ∀ s : OrbitMatrix.Shift, Good 2019 s := by decide +kernel
private theorem row2020ok : ∀ s : OrbitMatrix.Shift, Good 2020 s := by decide +kernel
private theorem row2021ok : ∀ s : OrbitMatrix.Shift, Good 2021 s := by decide +kernel
private theorem row2022ok : ∀ s : OrbitMatrix.Shift, Good 2022 s := by decide +kernel
private theorem row2023ok : ∀ s : OrbitMatrix.Shift, Good 2023 s := by decide +kernel
private theorem row2024ok : ∀ s : OrbitMatrix.Shift, Good 2024 s := by decide +kernel
private theorem row2025ok : ∀ s : OrbitMatrix.Shift, Good 2025 s := by decide +kernel
private theorem row2026ok : ∀ s : OrbitMatrix.Shift, Good 2026 s := by decide +kernel
private theorem row2027ok : ∀ s : OrbitMatrix.Shift, Good 2027 s := by decide +kernel
private theorem row2028ok : ∀ s : OrbitMatrix.Shift, Good 2028 s := by decide +kernel
private theorem row2029ok : ∀ s : OrbitMatrix.Shift, Good 2029 s := by decide +kernel
private theorem row2030ok : ∀ s : OrbitMatrix.Shift, Good 2030 s := by decide +kernel
private theorem row2031ok : ∀ s : OrbitMatrix.Shift, Good 2031 s := by decide +kernel
theorem check2016 : ∀ i, 2016 ≤ i → i < 2032 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2016ok) (singleton row2017ok)) (joinRanges (singleton row2018ok) (singleton row2019ok))) (joinRanges (joinRanges (singleton row2020ok) (singleton row2021ok)) (joinRanges (singleton row2022ok) (singleton row2023ok)))) (joinRanges (joinRanges (joinRanges (singleton row2024ok) (singleton row2025ok)) (joinRanges (singleton row2026ok) (singleton row2027ok))) (joinRanges (joinRanges (singleton row2028ok) (singleton row2029ok)) (joinRanges (singleton row2030ok) (singleton row2031ok)))))
end Folkman.Solution.RoundTwo.Record
