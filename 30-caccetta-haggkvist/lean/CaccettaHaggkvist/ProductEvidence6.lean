import CaccettaHaggkvist.ProductData6
import CaccettaHaggkvist.ProductLookup6
import CaccettaHaggkvist.ProductRows6_1_0
import CaccettaHaggkvist.ProductRows6_2_0
import CaccettaHaggkvist.ProductRows6_2_1
import CaccettaHaggkvist.ProductRows6_3_0
import CaccettaHaggkvist.ProductRows6_3_1
import CaccettaHaggkvist.ProductRows6_3_4
import CaccettaHaggkvist.ProductRows6_3_5
import CaccettaHaggkvist.ProductRows6_3_8
import CaccettaHaggkvist.ProductRows6_3_13
import CaccettaHaggkvist.ProductRows6_4_49
import CaccettaHaggkvist.ProductRows6_4_151

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def rootTag1 (t : Nat) := pack []
private theorem tagOK1 : everyNat 1 (fun t => decide (rootTag1 t=t))=true := by decide +kernel
theorem productLookup1_spec (t h v : Nat) (ht : t<1) (hh : h<729) (hv : v<3) :
    productLookup1 t h v = groupScore prodFamily1 prodP prodQ (pattern1 t h v) := by
  have eq : groupScore prodFamily1 prodP prodQ (pattern1 t h v) =
      groupScore (fun _ => prodList1 t) prodP prodQ (pattern1 t h v) := by
    unfold groupScore groupEval
    change s (prodList1 (rootTag1 t)) _ = s (prodList1 t) _
    rw [of_decide_eq_true (everyNat_spec tagOK1 t ht)]
  rw [eq]
  by_cases h0 : t=0
  · subst t
    exact prodCache1T0_ok h v hh hv
  simp [productLookup1,prodList1,groupScore,groupEval,s,h0]
private def rootTag2 (t : Nat) := pack [cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern2 t 0 0) i j) ((List.finRange 6).take 2)) 0 1]
private theorem tagOK2 : everyNat 3 (fun t => decide (rootTag2 t=t))=true := by decide +kernel
theorem productLookup2_spec (t h v : Nat) (ht : t<3) (hh : h<729) (hv : v<9) :
    productLookup2 t h v = groupScore prodFamily2 prodP prodQ (pattern2 t h v) := by
  have eq : groupScore prodFamily2 prodP prodQ (pattern2 t h v) =
      groupScore (fun _ => prodList2 t) prodP prodQ (pattern2 t h v) := by
    unfold groupScore groupEval
    change s (prodList2 (rootTag2 t)) _ = s (prodList2 t) _
    rw [of_decide_eq_true (everyNat_spec tagOK2 t ht)]
  rw [eq]
  by_cases h0 : t=0
  · subst t
    exact prodCache2T0_ok h v hh hv
  by_cases h1 : t=1
  · subst t
    exact prodCache2T1_ok h v hh hv
  simp [productLookup2,prodList2,groupScore,groupEval,s,h0,h1]
private def rootTag3 (t : Nat) := pack [cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern3 t 0 0) i j) ((List.finRange 6).take 3)) 0 1,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern3 t 0 0) i j) ((List.finRange 6).take 3)) 0 2,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern3 t 0 0) i j) ((List.finRange 6).take 3)) 1 2]
private theorem tagOK3 : everyNat 27 (fun t => decide (rootTag3 t=t))=true := by decide +kernel
theorem productLookup3_spec (t h v : Nat) (ht : t<27) (hh : h<729) (hv : v<27) :
    productLookup3 t h v = groupScore prodFamily3 prodP prodQ (pattern3 t h v) := by
  have eq : groupScore prodFamily3 prodP prodQ (pattern3 t h v) =
      groupScore (fun _ => prodList3 t) prodP prodQ (pattern3 t h v) := by
    unfold groupScore groupEval
    change s (prodList3 (rootTag3 t)) _ = s (prodList3 t) _
    rw [of_decide_eq_true (everyNat_spec tagOK3 t ht)]
  rw [eq]
  by_cases h0 : t=0
  · subst t
    exact prodCache3T0_ok h v hh hv
  by_cases h1 : t=1
  · subst t
    exact prodCache3T1_ok h v hh hv
  by_cases h4 : t=4
  · subst t
    exact prodCache3T4_ok h v hh hv
  by_cases h5 : t=5
  · subst t
    exact prodCache3T5_ok h v hh hv
  by_cases h8 : t=8
  · subst t
    exact prodCache3T8_ok h v hh hv
  by_cases h13 : t=13
  · subst t
    exact prodCache3T13_ok h v hh hv
  simp [productLookup3,prodList3,groupScore,groupEval,s,h0,h1,h4,h5,h8,h13]
private def rootTag4 (t : Nat) := pack [cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 0 1,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 0 2,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 0 3,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 1 2,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 1 3,cell (rootsDiagram (fun (i j : Fin 6) => cell (pattern4 t 0 0) i j) ((List.finRange 6).take 4)) 2 3]
private theorem tagOK4 : everyNat 729 (fun t => decide (rootTag4 t=t))=true := by decide +kernel
theorem productLookup4_spec (t h v : Nat) (ht : t<729) (hh : h<81) (hv : v<81) :
    productLookup4 t h v = groupScore prodFamily4 prodP prodQ (pattern4 t h v) := by
  have eq : groupScore prodFamily4 prodP prodQ (pattern4 t h v) =
      groupScore (fun _ => prodList4 t) prodP prodQ (pattern4 t h v) := by
    unfold groupScore groupEval
    change s (prodList4 (rootTag4 t)) _ = s (prodList4 t) _
    rw [of_decide_eq_true (everyNat_spec tagOK4 t ht)]
  rw [eq]
  by_cases h49 : t=49
  · subst t
    exact prodCache4T49_ok h v hh hv
  by_cases h151 : t=151
  · subst t
    exact prodCache4T151_ok h v hh hv
  simp [productLookup4,prodList4,groupScore,groupEval,s,h49,h151]

end CaccettaHaggkvist.Canon6
