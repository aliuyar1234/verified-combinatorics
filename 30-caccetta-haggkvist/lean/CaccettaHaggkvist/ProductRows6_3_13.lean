import CaccettaHaggkvist.ProductValues6_3_13
import CaccettaHaggkvist.ProductData6_3_13
import CaccettaHaggkvist.ProductTailPattern6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def preItem (h : Nat) : Bool := decide (prodCache3T13Pre h = prod3T13Groups.map (prev3 1453 4292 13 h))
private theorem prePart0 : everyNat 16 (fun j => preItem (0+j))=true := by decide +kernel
private theorem prePart16 : everyNat 16 (fun j => preItem (16+j))=true := by decide +kernel
private theorem prePart32 : everyNat 16 (fun j => preItem (32+j))=true := by decide +kernel
private theorem prePart48 : everyNat 16 (fun j => preItem (48+j))=true := by decide +kernel
private theorem prePart64 : everyNat 16 (fun j => preItem (64+j))=true := by decide +kernel
private theorem prePart80 : everyNat 16 (fun j => preItem (80+j))=true := by decide +kernel
private theorem prePart96 : everyNat 16 (fun j => preItem (96+j))=true := by decide +kernel
private theorem prePart112 : everyNat 16 (fun j => preItem (112+j))=true := by decide +kernel
private theorem prePart128 : everyNat 16 (fun j => preItem (128+j))=true := by decide +kernel
private theorem prePart144 : everyNat 16 (fun j => preItem (144+j))=true := by decide +kernel
private theorem prePart160 : everyNat 16 (fun j => preItem (160+j))=true := by decide +kernel
private theorem prePart176 : everyNat 16 (fun j => preItem (176+j))=true := by decide +kernel
private theorem prePart192 : everyNat 16 (fun j => preItem (192+j))=true := by decide +kernel
private theorem prePart208 : everyNat 16 (fun j => preItem (208+j))=true := by decide +kernel
private theorem prePart224 : everyNat 16 (fun j => preItem (224+j))=true := by decide +kernel
private theorem prePart240 : everyNat 16 (fun j => preItem (240+j))=true := by decide +kernel
private theorem prePart256 : everyNat 16 (fun j => preItem (256+j))=true := by decide +kernel
private theorem prePart272 : everyNat 16 (fun j => preItem (272+j))=true := by decide +kernel
private theorem prePart288 : everyNat 16 (fun j => preItem (288+j))=true := by decide +kernel
private theorem prePart304 : everyNat 16 (fun j => preItem (304+j))=true := by decide +kernel
private theorem prePart320 : everyNat 16 (fun j => preItem (320+j))=true := by decide +kernel
private theorem prePart336 : everyNat 16 (fun j => preItem (336+j))=true := by decide +kernel
private theorem prePart352 : everyNat 16 (fun j => preItem (352+j))=true := by decide +kernel
private theorem prePart368 : everyNat 16 (fun j => preItem (368+j))=true := by decide +kernel
private theorem prePart384 : everyNat 16 (fun j => preItem (384+j))=true := by decide +kernel
private theorem prePart400 : everyNat 16 (fun j => preItem (400+j))=true := by decide +kernel
private theorem prePart416 : everyNat 16 (fun j => preItem (416+j))=true := by decide +kernel
private theorem prePart432 : everyNat 16 (fun j => preItem (432+j))=true := by decide +kernel
private theorem prePart448 : everyNat 16 (fun j => preItem (448+j))=true := by decide +kernel
private theorem prePart464 : everyNat 16 (fun j => preItem (464+j))=true := by decide +kernel
private theorem prePart480 : everyNat 16 (fun j => preItem (480+j))=true := by decide +kernel
private theorem prePart496 : everyNat 16 (fun j => preItem (496+j))=true := by decide +kernel
private theorem prePart512 : everyNat 16 (fun j => preItem (512+j))=true := by decide +kernel
private theorem prePart528 : everyNat 16 (fun j => preItem (528+j))=true := by decide +kernel
private theorem prePart544 : everyNat 16 (fun j => preItem (544+j))=true := by decide +kernel
private theorem prePart560 : everyNat 16 (fun j => preItem (560+j))=true := by decide +kernel
private theorem prePart576 : everyNat 16 (fun j => preItem (576+j))=true := by decide +kernel
private theorem prePart592 : everyNat 16 (fun j => preItem (592+j))=true := by decide +kernel
private theorem prePart608 : everyNat 16 (fun j => preItem (608+j))=true := by decide +kernel
private theorem prePart624 : everyNat 16 (fun j => preItem (624+j))=true := by decide +kernel
private theorem prePart640 : everyNat 16 (fun j => preItem (640+j))=true := by decide +kernel
private theorem prePart656 : everyNat 16 (fun j => preItem (656+j))=true := by decide +kernel
private theorem prePart672 : everyNat 16 (fun j => preItem (672+j))=true := by decide +kernel
private theorem prePart688 : everyNat 16 (fun j => preItem (688+j))=true := by decide +kernel
private theorem prePart704 : everyNat 16 (fun j => preItem (704+j))=true := by decide +kernel
private theorem prePart720 : everyNat 9 (fun j => preItem (720+j))=true := by decide +kernel
private theorem preChecked : everyNat 729 preItem=true := by
  apply List.all_eq_true.mpr
  intro h hh
  have hhi := List.mem_range.mp hh
  by_cases c368 : h<368
  · by_cases c176 : h<176
    · by_cases c80 : h<80
      · by_cases c32 : h<32
        · by_cases c16 : h<16
          · simpa only [Nat.add_sub_of_le (show 0≤h by omega)] using everyNat_spec prePart0 (h-0) (by omega)
          · simpa only [Nat.add_sub_of_le (show 16≤h by omega)] using everyNat_spec prePart16 (h-16) (by omega)
        · by_cases c48 : h<48
          · simpa only [Nat.add_sub_of_le (show 32≤h by omega)] using everyNat_spec prePart32 (h-32) (by omega)
          · by_cases c64 : h<64
            · simpa only [Nat.add_sub_of_le (show 48≤h by omega)] using everyNat_spec prePart48 (h-48) (by omega)
            · simpa only [Nat.add_sub_of_le (show 64≤h by omega)] using everyNat_spec prePart64 (h-64) (by omega)
      · by_cases c128 : h<128
        · by_cases c96 : h<96
          · simpa only [Nat.add_sub_of_le (show 80≤h by omega)] using everyNat_spec prePart80 (h-80) (by omega)
          · by_cases c112 : h<112
            · simpa only [Nat.add_sub_of_le (show 96≤h by omega)] using everyNat_spec prePart96 (h-96) (by omega)
            · simpa only [Nat.add_sub_of_le (show 112≤h by omega)] using everyNat_spec prePart112 (h-112) (by omega)
        · by_cases c144 : h<144
          · simpa only [Nat.add_sub_of_le (show 128≤h by omega)] using everyNat_spec prePart128 (h-128) (by omega)
          · by_cases c160 : h<160
            · simpa only [Nat.add_sub_of_le (show 144≤h by omega)] using everyNat_spec prePart144 (h-144) (by omega)
            · simpa only [Nat.add_sub_of_le (show 160≤h by omega)] using everyNat_spec prePart160 (h-160) (by omega)
    · by_cases c272 : h<272
      · by_cases c224 : h<224
        · by_cases c192 : h<192
          · simpa only [Nat.add_sub_of_le (show 176≤h by omega)] using everyNat_spec prePart176 (h-176) (by omega)
          · by_cases c208 : h<208
            · simpa only [Nat.add_sub_of_le (show 192≤h by omega)] using everyNat_spec prePart192 (h-192) (by omega)
            · simpa only [Nat.add_sub_of_le (show 208≤h by omega)] using everyNat_spec prePart208 (h-208) (by omega)
        · by_cases c240 : h<240
          · simpa only [Nat.add_sub_of_le (show 224≤h by omega)] using everyNat_spec prePart224 (h-224) (by omega)
          · by_cases c256 : h<256
            · simpa only [Nat.add_sub_of_le (show 240≤h by omega)] using everyNat_spec prePart240 (h-240) (by omega)
            · simpa only [Nat.add_sub_of_le (show 256≤h by omega)] using everyNat_spec prePart256 (h-256) (by omega)
      · by_cases c320 : h<320
        · by_cases c288 : h<288
          · simpa only [Nat.add_sub_of_le (show 272≤h by omega)] using everyNat_spec prePart272 (h-272) (by omega)
          · by_cases c304 : h<304
            · simpa only [Nat.add_sub_of_le (show 288≤h by omega)] using everyNat_spec prePart288 (h-288) (by omega)
            · simpa only [Nat.add_sub_of_le (show 304≤h by omega)] using everyNat_spec prePart304 (h-304) (by omega)
        · by_cases c336 : h<336
          · simpa only [Nat.add_sub_of_le (show 320≤h by omega)] using everyNat_spec prePart320 (h-320) (by omega)
          · by_cases c352 : h<352
            · simpa only [Nat.add_sub_of_le (show 336≤h by omega)] using everyNat_spec prePart336 (h-336) (by omega)
            · simpa only [Nat.add_sub_of_le (show 352≤h by omega)] using everyNat_spec prePart352 (h-352) (by omega)
  · by_cases c544 : h<544
    · by_cases c448 : h<448
      · by_cases c400 : h<400
        · by_cases c384 : h<384
          · simpa only [Nat.add_sub_of_le (show 368≤h by omega)] using everyNat_spec prePart368 (h-368) (by omega)
          · simpa only [Nat.add_sub_of_le (show 384≤h by omega)] using everyNat_spec prePart384 (h-384) (by omega)
        · by_cases c416 : h<416
          · simpa only [Nat.add_sub_of_le (show 400≤h by omega)] using everyNat_spec prePart400 (h-400) (by omega)
          · by_cases c432 : h<432
            · simpa only [Nat.add_sub_of_le (show 416≤h by omega)] using everyNat_spec prePart416 (h-416) (by omega)
            · simpa only [Nat.add_sub_of_le (show 432≤h by omega)] using everyNat_spec prePart432 (h-432) (by omega)
      · by_cases c496 : h<496
        · by_cases c464 : h<464
          · simpa only [Nat.add_sub_of_le (show 448≤h by omega)] using everyNat_spec prePart448 (h-448) (by omega)
          · by_cases c480 : h<480
            · simpa only [Nat.add_sub_of_le (show 464≤h by omega)] using everyNat_spec prePart464 (h-464) (by omega)
            · simpa only [Nat.add_sub_of_le (show 480≤h by omega)] using everyNat_spec prePart480 (h-480) (by omega)
        · by_cases c512 : h<512
          · simpa only [Nat.add_sub_of_le (show 496≤h by omega)] using everyNat_spec prePart496 (h-496) (by omega)
          · by_cases c528 : h<528
            · simpa only [Nat.add_sub_of_le (show 512≤h by omega)] using everyNat_spec prePart512 (h-512) (by omega)
            · simpa only [Nat.add_sub_of_le (show 528≤h by omega)] using everyNat_spec prePart528 (h-528) (by omega)
    · by_cases c640 : h<640
      · by_cases c592 : h<592
        · by_cases c560 : h<560
          · simpa only [Nat.add_sub_of_le (show 544≤h by omega)] using everyNat_spec prePart544 (h-544) (by omega)
          · by_cases c576 : h<576
            · simpa only [Nat.add_sub_of_le (show 560≤h by omega)] using everyNat_spec prePart560 (h-560) (by omega)
            · simpa only [Nat.add_sub_of_le (show 576≤h by omega)] using everyNat_spec prePart576 (h-576) (by omega)
        · by_cases c608 : h<608
          · simpa only [Nat.add_sub_of_le (show 592≤h by omega)] using everyNat_spec prePart592 (h-592) (by omega)
          · by_cases c624 : h<624
            · simpa only [Nat.add_sub_of_le (show 608≤h by omega)] using everyNat_spec prePart608 (h-608) (by omega)
            · simpa only [Nat.add_sub_of_le (show 624≤h by omega)] using everyNat_spec prePart624 (h-624) (by omega)
      · by_cases c688 : h<688
        · by_cases c656 : h<656
          · simpa only [Nat.add_sub_of_le (show 640≤h by omega)] using everyNat_spec prePart640 (h-640) (by omega)
          · by_cases c672 : h<672
            · simpa only [Nat.add_sub_of_le (show 656≤h by omega)] using everyNat_spec prePart656 (h-656) (by omega)
            · simpa only [Nat.add_sub_of_le (show 672≤h by omega)] using everyNat_spec prePart672 (h-672) (by omega)
        · by_cases c704 : h<704
          · simpa only [Nat.add_sub_of_le (show 688≤h by omega)] using everyNat_spec prePart688 (h-688) (by omega)
          · by_cases c720 : h<720
            · simpa only [Nat.add_sub_of_le (show 704≤h by omega)] using everyNat_spec prePart704 (h-704) (by omega)
            · simpa only [Nat.add_sub_of_le (show 720≤h by omega)] using everyNat_spec prePart720 (h-720) (by omega)
private theorem testChecked : everyNat 27 (fun v => decide (prodCache3T13Test v = prod3T13Groups.map (last3 1453 4292 13 v))) = true := by decide +kernel
private theorem commonChecked : prodCache3T13Table.common=true := by decide +kernel
private def rowItem (h : Nat) : Bool := prodCache3T13Table.rowOK h
private theorem rowPart0 : everyNat 32 (fun j => rowItem (0+j))=true := by decide +kernel
private theorem rowPart32 : everyNat 32 (fun j => rowItem (32+j))=true := by decide +kernel
private theorem rowPart64 : everyNat 32 (fun j => rowItem (64+j))=true := by decide +kernel
private theorem rowPart96 : everyNat 32 (fun j => rowItem (96+j))=true := by decide +kernel
private theorem rowPart128 : everyNat 32 (fun j => rowItem (128+j))=true := by decide +kernel
private theorem rowPart160 : everyNat 32 (fun j => rowItem (160+j))=true := by decide +kernel
private theorem rowPart192 : everyNat 32 (fun j => rowItem (192+j))=true := by decide +kernel
private theorem rowPart224 : everyNat 32 (fun j => rowItem (224+j))=true := by decide +kernel
private theorem rowPart256 : everyNat 32 (fun j => rowItem (256+j))=true := by decide +kernel
private theorem rowPart288 : everyNat 32 (fun j => rowItem (288+j))=true := by decide +kernel
private theorem rowPart320 : everyNat 32 (fun j => rowItem (320+j))=true := by decide +kernel
private theorem rowPart352 : everyNat 32 (fun j => rowItem (352+j))=true := by decide +kernel
private theorem rowPart384 : everyNat 32 (fun j => rowItem (384+j))=true := by decide +kernel
private theorem rowPart416 : everyNat 32 (fun j => rowItem (416+j))=true := by decide +kernel
private theorem rowPart448 : everyNat 32 (fun j => rowItem (448+j))=true := by decide +kernel
private theorem rowPart480 : everyNat 32 (fun j => rowItem (480+j))=true := by decide +kernel
private theorem rowPart512 : everyNat 32 (fun j => rowItem (512+j))=true := by decide +kernel
private theorem rowPart544 : everyNat 32 (fun j => rowItem (544+j))=true := by decide +kernel
private theorem rowPart576 : everyNat 32 (fun j => rowItem (576+j))=true := by decide +kernel
private theorem rowPart608 : everyNat 32 (fun j => rowItem (608+j))=true := by decide +kernel
private theorem rowPart640 : everyNat 32 (fun j => rowItem (640+j))=true := by decide +kernel
private theorem rowPart672 : everyNat 32 (fun j => rowItem (672+j))=true := by decide +kernel
private theorem rowPart704 : everyNat 25 (fun j => rowItem (704+j))=true := by decide +kernel
private theorem rowChecked : everyNat 729 rowItem=true := by
  apply List.all_eq_true.mpr
  intro h hh
  have hhi := List.mem_range.mp hh
  by_cases c352 : h<352
  · by_cases c160 : h<160
    · by_cases c64 : h<64
      · by_cases c32 : h<32
        · simpa only [Nat.add_sub_of_le (show 0≤h by omega)] using everyNat_spec rowPart0 (h-0) (by omega)
        · simpa only [Nat.add_sub_of_le (show 32≤h by omega)] using everyNat_spec rowPart32 (h-32) (by omega)
      · by_cases c96 : h<96
        · simpa only [Nat.add_sub_of_le (show 64≤h by omega)] using everyNat_spec rowPart64 (h-64) (by omega)
        · by_cases c128 : h<128
          · simpa only [Nat.add_sub_of_le (show 96≤h by omega)] using everyNat_spec rowPart96 (h-96) (by omega)
          · simpa only [Nat.add_sub_of_le (show 128≤h by omega)] using everyNat_spec rowPart128 (h-128) (by omega)
    · by_cases c256 : h<256
      · by_cases c192 : h<192
        · simpa only [Nat.add_sub_of_le (show 160≤h by omega)] using everyNat_spec rowPart160 (h-160) (by omega)
        · by_cases c224 : h<224
          · simpa only [Nat.add_sub_of_le (show 192≤h by omega)] using everyNat_spec rowPart192 (h-192) (by omega)
          · simpa only [Nat.add_sub_of_le (show 224≤h by omega)] using everyNat_spec rowPart224 (h-224) (by omega)
      · by_cases c288 : h<288
        · simpa only [Nat.add_sub_of_le (show 256≤h by omega)] using everyNat_spec rowPart256 (h-256) (by omega)
        · by_cases c320 : h<320
          · simpa only [Nat.add_sub_of_le (show 288≤h by omega)] using everyNat_spec rowPart288 (h-288) (by omega)
          · simpa only [Nat.add_sub_of_le (show 320≤h by omega)] using everyNat_spec rowPart320 (h-320) (by omega)
  · by_cases c544 : h<544
    · by_cases c448 : h<448
      · by_cases c384 : h<384
        · simpa only [Nat.add_sub_of_le (show 352≤h by omega)] using everyNat_spec rowPart352 (h-352) (by omega)
        · by_cases c416 : h<416
          · simpa only [Nat.add_sub_of_le (show 384≤h by omega)] using everyNat_spec rowPart384 (h-384) (by omega)
          · simpa only [Nat.add_sub_of_le (show 416≤h by omega)] using everyNat_spec rowPart416 (h-416) (by omega)
      · by_cases c480 : h<480
        · simpa only [Nat.add_sub_of_le (show 448≤h by omega)] using everyNat_spec rowPart448 (h-448) (by omega)
        · by_cases c512 : h<512
          · simpa only [Nat.add_sub_of_le (show 480≤h by omega)] using everyNat_spec rowPart480 (h-480) (by omega)
          · simpa only [Nat.add_sub_of_le (show 512≤h by omega)] using everyNat_spec rowPart512 (h-512) (by omega)
    · by_cases c640 : h<640
      · by_cases c576 : h<576
        · simpa only [Nat.add_sub_of_le (show 544≤h by omega)] using everyNat_spec rowPart544 (h-544) (by omega)
        · by_cases c608 : h<608
          · simpa only [Nat.add_sub_of_le (show 576≤h by omega)] using everyNat_spec rowPart576 (h-576) (by omega)
          · simpa only [Nat.add_sub_of_le (show 608≤h by omega)] using everyNat_spec rowPart608 (h-608) (by omega)
      · by_cases c672 : h<672
        · simpa only [Nat.add_sub_of_le (show 640≤h by omega)] using everyNat_spec rowPart640 (h-640) (by omega)
        · by_cases c704 : h<704
          · simpa only [Nat.add_sub_of_le (show 672≤h by omega)] using everyNat_spec rowPart672 (h-672) (by omega)
          · simpa only [Nat.add_sub_of_le (show 704≤h by omega)] using everyNat_spec rowPart704 (h-704) (by omega)

theorem prodCache3T13_ok (h v : Nat) (hh : h<729) (hv : v<27) :
    prodCache3T13 h v = groupScore (fun _ => prod3T13) 1453 4292 (pattern3 13 h v) := by
  rw [show prod3T13 = tailBlocks prod3T13Groups by rfl, patternTail3,
    ← of_decide_eq_true (everyNat_spec preChecked h hh), ← of_decide_eq_true (everyNat_spec testChecked v hv)]
  rw [prodCache3T13Pre,prodCache3T13Test,productDot_map]
  exact prodCache3T13Table.cell_eq commonChecked h v hv (everyNat_spec rowChecked h hh)

end CaccettaHaggkvist.Canon6
