import CaccettaHaggkvist.ProductGram6

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def P4_151_0_7_11 : ProductBlock 4 := ⟨0,[⟨[0,1,2],1⟩],fun _ => true,(fun _ => 0),scalarGram,1577696631434386134703744⟩
def prod4T151Groups : List (TailGroup 4) := [⟨⟨[0,1,3],3⟩,[P4_151_0_7_11]⟩]
def prod4T151 := tailBlocks prod4T151Groups

end CaccettaHaggkvist.Canon6
