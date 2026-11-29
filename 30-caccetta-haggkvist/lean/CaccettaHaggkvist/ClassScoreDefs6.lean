import CaccettaHaggkvist.LinearLanes6
import CaccettaHaggkvist.LaneLookupBase6
import CaccettaHaggkvist.BatchWeightsChecked6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Flag6Data
def cachedLin (h e : Nat) : Int :=
  if h < 59049 ∧ e < 243 then
    if fiveIndex h = 0 then 0 else linearCache (fiveIndex h-1) e
  else linAt h e

def cachedFromKeys (a b t c d e f v : Nat) : Int :=
  (120*thresholdQ : Nat) * (gram0.dot 0 (index0 a) (index0 b) +
    gram2.dot t (index2 c) (index2 d) + gram4.dot c (index4 e) (index4 f)) +
    cachedLin e v

def checkedLane (u : Nat) : Int :=
  let a := u%32
  let u := u/32
  let b := u%32
  let u := u/32
  let t := u%4
  let u := u/4
  let c := u%1024
  let u := u/1024
  let d := u%1024
  let u := u/1024
  let e := u%65536
  let u := u/65536
  let f := u%65536
  let u := u/65536
  let v := u%256
  cachedFromKeys a b t c d e f v
def classScore (g : Matrix) := laneSum laneBase checkedLane 720 (fastKeys (slot g))


end CaccettaHaggkvist.Canon6
