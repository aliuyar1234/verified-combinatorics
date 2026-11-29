import CaccettaHaggkvist.ProductData6_1_0
import CaccettaHaggkvist.ProductData6_2_0
import CaccettaHaggkvist.ProductData6_2_1
import CaccettaHaggkvist.ProductData6_3_0
import CaccettaHaggkvist.ProductData6_3_1
import CaccettaHaggkvist.ProductData6_3_4
import CaccettaHaggkvist.ProductData6_3_5
import CaccettaHaggkvist.ProductData6_3_8
import CaccettaHaggkvist.ProductData6_3_13
import CaccettaHaggkvist.ProductData6_4_49
import CaccettaHaggkvist.ProductData6_4_151

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def prodList1 (t : Nat) : List (ProductBlock 1) := (if t=0 then prod1T0 else [])
def prodFamily1 (g : Matrix) := prodList1 (pack [])
def prodList2 (t : Nat) : List (ProductBlock 2) := (if t=0 then prod2T0 else (if t=1 then prod2T1 else []))
def prodFamily2 (g : Matrix) := prodList2 (pack [cell g 0 1])
def prodList3 (t : Nat) : List (ProductBlock 3) := (if t=0 then prod3T0 else (if t=1 then prod3T1 else (if t=4 then prod3T4 else (if t=5 then prod3T5 else (if t=8 then prod3T8 else (if t=13 then prod3T13 else []))))))
def prodFamily3 (g : Matrix) := prodList3 (pack [cell g 0 1,cell g 0 2,cell g 1 2])
def prodList4 (t : Nat) : List (ProductBlock 4) := (if t=49 then prod4T49 else (if t=151 then prod4T151 else []))
def prodFamily4 (g : Matrix) := prodList4 (pack [cell g 0 1,cell g 0 2,cell g 0 3,cell g 1 2,cell g 1 3,cell g 2 3])
def prodP : Nat := 1453
def prodQ : Nat := 4292
def prodPower : Nat := 4292
def productScore (g : Matrix) : Int := groupScore prodFamily1 prodP prodQ g + groupScore prodFamily2 prodP prodQ g + groupScore prodFamily3 prodP prodQ g + groupScore prodFamily4 prodP prodQ g
theorem productScore_nonneg {n} (G : OrientedGraph n) (hw : WitnessHyp G prodP prodQ) :
    0 ≤ sampleTotal (List.finRange n) (fun xs => productScore (sampled G xs)) := by
  unfold sampleTotal productScore
  simp only [total6_add]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (group_nonneg (by decide) prodFamily1 G hw) (group_nonneg (by decide) prodFamily2 G hw))
    (group_nonneg (by decide) prodFamily3 G hw)) (group_nonneg (by decide) prodFamily4 G hw)

end CaccettaHaggkvist.Canon6
