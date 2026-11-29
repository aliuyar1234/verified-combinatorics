import TuranK4Minus.JointSparseCache
namespace TuranK4Minus.JointCache.B0
open GramCache
set_option maxHeartbeats 0
set_option maxRecDepth 4000
private def coefficientsRow0 : Nat := 0x0
private def coefficientsRow1 : Nat := 0x0
private def coefficientsRow2 : Nat := 0x0
private def coefficientsRow3 : Nat := 0x0
private def coefficientsRow4 : Nat := 0x0
private def coefficientsPart0_5 (i : Nat) := if i < 2 then (if i < 1 then coefficientsRow0 else coefficientsRow1) else (if i < 3 then coefficientsRow2 else (if i < 4 then coefficientsRow3 else coefficientsRow4))
private def coefficients (i : Nat) := coefficientsPart0_5 i
private def column (_ : Nat) : Int := 0
private def productRow0 : Int := 0x800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000
private def productRow1 : Int := 0x800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000
private def productRow2 : Int := 0x800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000
private def productRow3 : Int := 0x800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000
private def productRow4 : Int := 0x800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000800000000000000000000000000000000000
private def productPart0_5 (i : Nat) := if i < 2 then (if i < 1 then productRow0 else productRow1) else (if i < 3 then productRow2 else (if i < 4 then productRow3 else productRow4))
private def product (i : Nat) := productPart0_5 i
def data : Data := ⟨coefficients,column,product⟩
private theorem cols : checkN 0 (data.columnOK 5) = true := by decide +kernel
private theorem fits : checkN 5 (data.rowFits 0) = true := by decide +kernel
private theorem rows : checkN 5 (data.shortRowOK 5 0) = true := by decide +kernel
def checked : Checked 5 := data.sparseChecked 5 0 (by decide) (by decide) fits cols rows (by
  intro k hk; rfl)
end TuranK4Minus.JointCache.B0
