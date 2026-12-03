import ListEdgeKn.GraphPolynomial

namespace ListEdgeKn.Solution
open Interpolation

private def five : Weights := [(0,1),(1,-4),(2,6),(3,-4),(4,1)]

private def remaining : Schedule → Schedule
  | .assign _ s => s
  | s => s

private def lastThirteen := remaining (remaining (coloringSchedule 6))

-- Split the kernel calculation by the first two colors to bound memory per proof.
private theorem pair01 : runSchedule five lastThirteen [1,0] = 4543715546604414959616 := by decide +kernel
private theorem pair02 : runSchedule five lastThirteen [2,0] = -3029143697736276639744 := by decide +kernel
private theorem pair03 : runSchedule five lastThirteen [3,0] = 4543715546604414959616 := by decide +kernel
private theorem pair04 : runSchedule five lastThirteen [4,0] = -18174862186417659838464 := by decide +kernel
private theorem pair10 : runSchedule five lastThirteen [0,1] = 4543715546604414959616 := by decide +kernel
private theorem pair12 : runSchedule five lastThirteen [2,1] = 757285924434069159936 := by decide +kernel
private theorem pair13 : runSchedule five lastThirteen [3,1] = -1135928886651103739904 := by decide +kernel
private theorem pair14 : runSchedule five lastThirteen [4,1] = 4543715546604414959616 := by decide +kernel
private theorem pair20 : runSchedule five lastThirteen [0,2] = -3029143697736276639744 := by decide +kernel
private theorem pair21 : runSchedule five lastThirteen [1,2] = 757285924434069159936 := by decide +kernel
private theorem pair23 : runSchedule five lastThirteen [3,2] = 757285924434069159936 := by decide +kernel
private theorem pair24 : runSchedule five lastThirteen [4,2] = -3029143697736276639744 := by decide +kernel
private theorem pair30 : runSchedule five lastThirteen [0,3] = 4543715546604414959616 := by decide +kernel
private theorem pair31 : runSchedule five lastThirteen [1,3] = -1135928886651103739904 := by decide +kernel
private theorem pair32 : runSchedule five lastThirteen [2,3] = 757285924434069159936 := by decide +kernel
private theorem pair34 : runSchedule five lastThirteen [4,3] = 4543715546604414959616 := by decide +kernel
private theorem pair40 : runSchedule five lastThirteen [0,4] = -18174862186417659838464 := by decide +kernel
private theorem pair41 : runSchedule five lastThirteen [1,4] = 4543715546604414959616 := by decide +kernel
private theorem pair42 : runSchedule five lastThirteen [2,4] = -3029143697736276639744 := by decide +kernel
private theorem pair43 : runSchedule five lastThirteen [3,4] = 4543715546604414959616 := by decide +kernel

private theorem sum_five (f : Nat → Int) :
    weightedInt five f = 1*f 0 + (-4*f 1 + (6*f 2 + (-4*f 3 + (1*f 4 + 0)))) := rfl

theorem coloring_sum_six : coloringSum 6 five = -363497243728353196769280 := by
  have shape : coloringSchedule 6 = .assign [] (.assign [0] lastThirteen) := rfl
  unfold coloringSum
  rw [shape]
  change weightedInt five (fun a => weightedInt five (fun b =>
    if ([0] : List Nat).any (fun k => atPos [a] k == b) then 0
    else runSchedule five lastThirteen [b,a])) = _
  simp only [sum_five, List.any_cons, List.any_nil, atPos, List.getElem?_cons_zero,
    Option.getD_some, Bool.or_false, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  rw [pair01, pair02, pair03, pair04, pair10, pair12, pair13, pair14,
    pair20, pair21, pair23, pair24, pair30, pair31, pair32, pair34, pair40, pair41, pair42, pair43]
  <;> decide

theorem lineCoefficient_six : lineCoefficient 6 = -720 := by
  have hm : ∀ e : Fin 5, (1/24 : Rat) * weighted five (fun a => (a : Rat)^e.val) =
      if e.val = 4 then 1 else 0 := by decide +kernel
  have h := coefficient_of_coloring_sum 6 five (1/24) (fun e he => hm ⟨e, by omega⟩)
  rw [coloring_sum_six] at h
  apply Rat.intCast_inj.mp
  exact h.trans (by decide +kernel)

theorem lec_k6 : Target_LEC_K6 :=
  alon_tarsi_kn 6 (by decide) (by rw [lineCoefficient_six]; decide)

end ListEdgeKn.Solution
