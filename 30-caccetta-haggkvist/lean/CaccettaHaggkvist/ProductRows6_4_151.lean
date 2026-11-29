import CaccettaHaggkvist.ProductValues6_4_151
import CaccettaHaggkvist.ProductData6_4_151
import CaccettaHaggkvist.ProductTailPattern6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def preItem (h : Nat) : Bool := decide (prodCache4T151Pre h = prod4T151Groups.map (prev4 1453 4292 151 h))
private theorem prePart0 : everyNat 16 (fun j => preItem (0+j))=true := by decide +kernel
private theorem prePart16 : everyNat 16 (fun j => preItem (16+j))=true := by decide +kernel
private theorem prePart32 : everyNat 16 (fun j => preItem (32+j))=true := by decide +kernel
private theorem prePart48 : everyNat 16 (fun j => preItem (48+j))=true := by decide +kernel
private theorem prePart64 : everyNat 16 (fun j => preItem (64+j))=true := by decide +kernel
private theorem prePart80 : everyNat 1 (fun j => preItem (80+j))=true := by decide +kernel
private theorem preChecked : everyNat 81 preItem=true := by
  apply List.all_eq_true.mpr
  intro h hh
  have hhi := List.mem_range.mp hh
  by_cases c48 : h<48
  · by_cases c16 : h<16
    · simpa only [Nat.add_sub_of_le (show 0≤h by omega)] using everyNat_spec prePart0 (h-0) (by omega)
    · by_cases c32 : h<32
      · simpa only [Nat.add_sub_of_le (show 16≤h by omega)] using everyNat_spec prePart16 (h-16) (by omega)
      · simpa only [Nat.add_sub_of_le (show 32≤h by omega)] using everyNat_spec prePart32 (h-32) (by omega)
  · by_cases c64 : h<64
    · simpa only [Nat.add_sub_of_le (show 48≤h by omega)] using everyNat_spec prePart48 (h-48) (by omega)
    · by_cases c80 : h<80
      · simpa only [Nat.add_sub_of_le (show 64≤h by omega)] using everyNat_spec prePart64 (h-64) (by omega)
      · simpa only [Nat.add_sub_of_le (show 80≤h by omega)] using everyNat_spec prePart80 (h-80) (by omega)
private theorem testChecked : everyNat 81 (fun v => decide (prodCache4T151Test v = prod4T151Groups.map (last4 1453 4292 151 v))) = true := by decide +kernel
private theorem commonChecked : prodCache4T151Table.common=true := by decide +kernel
private def rowItem (h : Nat) : Bool := prodCache4T151Table.rowOK h
private theorem rowPart0 : everyNat 32 (fun j => rowItem (0+j))=true := by decide +kernel
private theorem rowPart32 : everyNat 32 (fun j => rowItem (32+j))=true := by decide +kernel
private theorem rowPart64 : everyNat 17 (fun j => rowItem (64+j))=true := by decide +kernel
private theorem rowChecked : everyNat 81 rowItem=true := by
  apply List.all_eq_true.mpr
  intro h hh
  have hhi := List.mem_range.mp hh
  by_cases c32 : h<32
  · simpa only [Nat.add_sub_of_le (show 0≤h by omega)] using everyNat_spec rowPart0 (h-0) (by omega)
  · by_cases c64 : h<64
    · simpa only [Nat.add_sub_of_le (show 32≤h by omega)] using everyNat_spec rowPart32 (h-32) (by omega)
    · simpa only [Nat.add_sub_of_le (show 64≤h by omega)] using everyNat_spec rowPart64 (h-64) (by omega)

theorem prodCache4T151_ok (h v : Nat) (hh : h<81) (hv : v<81) :
    prodCache4T151 h v = groupScore (fun _ => prod4T151) 1453 4292 (pattern4 151 h v) := by
  rw [show prod4T151 = tailBlocks prod4T151Groups by rfl, patternTail4,
    ← of_decide_eq_true (everyNat_spec preChecked h hh), ← of_decide_eq_true (everyNat_spec testChecked v hv)]
  rw [prodCache4T151Pre,prodCache4T151Test,productDot_map]
  exact prodCache4T151Table.cell_eq commonChecked h v hv (everyNat_spec rowChecked h hh)

end CaccettaHaggkvist.Canon6
