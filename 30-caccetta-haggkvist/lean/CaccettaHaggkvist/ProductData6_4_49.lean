import CaccettaHaggkvist.ProductGram6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def P4_49_0_7_9 : ProductBlock 4 := ⟨0,[⟨[0,1,2],2⟩],fun _ => true,(fun _ => 0),scalarGram,746784604858361341266075⟩
def prod4T49Groups : List (TailGroup 4) := [⟨⟨[0,3],0⟩,[P4_49_0_7_9]⟩]
def prod4T49 := tailBlocks prod4T49Groups

end CaccettaHaggkvist.Canon6
