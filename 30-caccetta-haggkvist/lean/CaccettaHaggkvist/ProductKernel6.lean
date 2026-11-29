import CaccettaHaggkvist.RecordGate6
import CaccettaHaggkvist.GateScore6
import CaccettaHaggkvist.ProductKeysProof6
import CaccettaHaggkvist.ClassScore6
import CaccettaHaggkvist.ProductLaneProof6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem product_gate_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length=6) :
    productGate (sampled G xs) = symmetricScore productScore (sampled G xs) :=
  two_key_average fastProductKeys productScore productKeys_matrix G xs len

def recordScore (g : Matrix) := (gatePower : Int)*Flag6Data.score g + 120*productScore g

theorem record_gate_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length=6) :
    recordGate (sampled G xs) = symmetricScore recordScore (sampled G xs) := by
  rw [recordGate_split,gatedScore_eq,class_score_sample G xs len,product_gate_sample G xs len]
  simp only [symmetricScore,recordScore,s_add,s_mul]

end CaccettaHaggkvist.Canon6
