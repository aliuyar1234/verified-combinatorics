import TuranK4Minus.Asymptotic
import TuranK4Minus.Codegree
import TuranK4Minus.Variations
import TuranK4Minus.RootCheck
import TuranK4Minus.StrongRecord

namespace TuranK4Minus

/-- Baseline sanity theorem: on 0 vertices there are 0 edges. -/
theorem empty_edge_count (H : Hypergraph3 0) : H.orderedEdgeCount = 0 := rfl

theorem turan_k4minus_one_third : Target_Turan_K4Minus 1 3 := Codegree.one_third

theorem turan_k4minus_one_third_asymptotic : Target_Turan_K4Minus_Asymptotic 1 3 :=
  asymptotic_of_all_orders turan_k4minus_one_third

theorem turan_k4minus_record : Target_Turan_K4Minus 286799357 1000000000 :=
  StrongRecord.checked

theorem turan_k4minus_record_weighted : ∀ n, Weighted.AllWeights 286799357 1000000000 n :=
  Weighted.weighted_of_target turan_k4minus_record

theorem turan_k4minus_record_asymptotic :
    Target_Turan_K4Minus_Asymptotic 286799357 1000000000 :=
  asymptotic_of_all_orders turan_k4minus_record

theorem beat_frv2013 : Target_Beat_FRV2013 :=
  ⟨286799357, 1000000000, by decide, by decide, turan_k4minus_record⟩

theorem beat_frv2013_exact : ∃ p q : Nat, 0 < q ∧
    25200000000000000 * p < 7229590138218029 * q ∧ Target_Turan_K4Minus p q :=
  ⟨286799357, 1000000000, by decide, by decide, turan_k4minus_record⟩

end TuranK4Minus
