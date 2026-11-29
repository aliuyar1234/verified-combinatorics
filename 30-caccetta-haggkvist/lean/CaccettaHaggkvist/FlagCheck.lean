import CaccettaHaggkvist.FlagCheck0
import CaccettaHaggkvist.FlagCheck1
import CaccettaHaggkvist.FlagCheck2
import CaccettaHaggkvist.FlagCheck3
import CaccettaHaggkvist.FlagCheck4
import CaccettaHaggkvist.FlagCheck5
import CaccettaHaggkvist.FlagCheck6
import CaccettaHaggkvist.FlagCheck7
import CaccettaHaggkvist.FlagCheck8
import CaccettaHaggkvist.FlagCheck9
import CaccettaHaggkvist.FlagCheck10
import CaccettaHaggkvist.FlagCheck11
import CaccettaHaggkvist.FlagCheck12
import CaccettaHaggkvist.FlagCheck13
import CaccettaHaggkvist.FlagCheck14
import CaccettaHaggkvist.FlagCheck15
import CaccettaHaggkvist.FlagCheck16
import CaccettaHaggkvist.FlagCheck17
import CaccettaHaggkvist.FlagCheck18
import CaccettaHaggkvist.FlagCheck19
import CaccettaHaggkvist.FlagCheck20
import CaccettaHaggkvist.FlagCheck21
import CaccettaHaggkvist.FlagCheck22
import CaccettaHaggkvist.FlagCheck23
import CaccettaHaggkvist.FlagCheck24
import CaccettaHaggkvist.FlagCheck25
import CaccettaHaggkvist.FlagCheck26

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
theorem all5 (ab ac ad ae bc : E) : check5 ab ac ad ae bc = true := by
  cases ab <;> cases ac <;> cases ad
  · apply checked0
  · apply checked1
  · apply checked2
  · apply checked3
  · apply checked4
  · apply checked5
  · apply checked6
  · apply checked7
  · apply checked8
  · apply checked9
  · apply checked10
  · apply checked11
  · apply checked12
  · apply checked13
  · apply checked14
  · apply checked15
  · apply checked16
  · apply checked17
  · apply checked18
  · apply checked19
  · apply checked20
  · apply checked21
  · apply checked22
  · apply checked23
  · apply checked24
  · apply checked25
  · apply checked26
theorem adjusted_lt (g : G5) (h : bad g = false) : adjusted g < 0 := by
  cases g with | mk ab ac ad ae bc bd be cd ce de =>
    have h5 := all5 ab ac ad ae bc
    have h6 := every_spec _ h5 bd
    have h7 := every_spec _ h6 be
    have h8 := every_spec _ h7 cd
    have h9 := every_spec _ h8 ce
    have h10 := every_spec _ h9 de
    simpa only [check10, h, Bool.false_or, decide_eq_true_eq] using h10
end CaccettaHaggkvist.FlagCertificate
