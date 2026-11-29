import CaccettaHaggkvist.ProductStem6
import CaccettaHaggkvist.ProductValues6_1_0
import CaccettaHaggkvist.ProductValues6_2_0
import CaccettaHaggkvist.ProductValues6_2_1
import CaccettaHaggkvist.ProductValues6_3_0
import CaccettaHaggkvist.ProductValues6_3_1
import CaccettaHaggkvist.ProductValues6_3_4
import CaccettaHaggkvist.ProductValues6_3_5
import CaccettaHaggkvist.ProductValues6_3_8
import CaccettaHaggkvist.ProductValues6_3_13
import CaccettaHaggkvist.ProductValues6_4_49
import CaccettaHaggkvist.ProductValues6_4_151

namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def productLookup1 (t h v : Nat) : Int := if (1 : Nat).testBit t then (if t=0 then prodCache1T0 h v else 0) else 0
def productLookup2 (t h v : Nat) : Int := if (3 : Nat).testBit t then (if t=0 then prodCache2T0 h v else (if t=1 then prodCache2T1 h v else 0)) else 0
def productLookup3 (t h v : Nat) : Int := if (8499 : Nat).testBit t then (if t=0 then prodCache3T0 h v else (if t=1 then prodCache3T1 h v else (if t=4 then prodCache3T4 h v else (if t=5 then prodCache3T5 h v else (if t=8 then prodCache3T8 h v else (if t=13 then prodCache3T13 h v else 0)))))) else 0
def productLookup4 (t h v : Nat) : Int := if (2854495385411919762116571938899553222718914560 : Nat).testBit t then (if t=49 then prodCache4T49 h v else (if t=151 then prodCache4T151 h v else 0)) else 0
def fastProductKeys (e v : Nat) : Int :=
  let z := productStem e
  productLookup1 (prodField1 z / 729) (prodField1 z % 729) (v%3) +
  productLookup2 (prodField2 z / 729) (prodField2 z % 729) (v%9) +
  productLookup3 (prodField3 z / 729) (prodField3 z % 729) (v%27) +
  productLookup4 (prodField4 z / 81) (prodField4 z % 81) (v%81)
def productLane (u : Nat) := fastProductKeys ((u >>> 32)%65536) ((u >>> 64)%256)
def gatePower : Nat := 4292

end CaccettaHaggkvist.Canon6
