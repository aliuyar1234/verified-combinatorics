import CaccettaHaggkvist.FlagProof
import CaccettaHaggkvist.FlagCheck
import CaccettaHaggkvist.Certified6

namespace CaccettaHaggkvist.Solution
open FlagCertificate Density

theorem ch_oriented_record : Target_CH_Oriented 3419 10000 :=
  certified_bound adjusted_lt

theorem beat_hkn2017 : Target_Beat_HKN2017 :=
  ⟨3419, 10000, by decide, by decide, ch_oriented_record⟩

theorem ch_digraph_record : Target_CH_Digraph 3419 10000 :=
  target_oriented_implies_digraph ch_oriented_record

theorem ch_oriented_record_alltime : Target_CH_Oriented 1453 4292 :=
  Canon6.certified_six

theorem beat_volec_unpublished :
    ∃ p q : Nat, 0 < q ∧ 100000 * p < 33859 * q ∧ Target_CH_Oriented p q :=
  ⟨1453, 4292, by decide, by decide, ch_oriented_record_alltime⟩

theorem ch_digraph_record_alltime : Target_CH_Digraph 1453 4292 :=
  target_oriented_implies_digraph ch_oriented_record_alltime

theorem ch_oriented_record_6 : Target_CH_Oriented 13551 40000 :=
  fun n hn G h => ch_oriented_record_alltime n hn G fun v => by
    have hv := h v
    omega

/-- A strict improvement on the four-decimal threshold 0.3388. -/
theorem beat_volec2014 :
    ∃ p q : Nat, 0 < q ∧ 10000 * p < 3388 * q ∧ Target_CH_Oriented p q :=
  ⟨13551, 40000, by decide, by decide, ch_oriented_record_6⟩

theorem ch_digraph_record_6 : Target_CH_Digraph 13551 40000 :=
  target_oriented_implies_digraph ch_oriented_record_6

end CaccettaHaggkvist.Solution
