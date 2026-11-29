import CaccettaHaggkvist.Flag6Data

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open FlagCertificate Density Flag6Data
def make5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : E) : Matrix := [
    [.z,x0,x1,x2,x3],
    [(x0).rev,.z,x4,x5,x6],
    [(x1).rev,(x4).rev,.z,x7,x8],
    [(x2).rev,(x5).rev,(x7).rev,.z,x9],
    [(x3).rev,(x6).rev,(x8).rev,(x9).rev,.z]]
def getE (l : List E) (i : Nat) : E := l[i]?.getD .z
def backFive (u : List E) : Matrix := make5 (getE u 0) (getE u 1) (getE u 2) (getE u 3) (getE u 4) (getE u 5) (getE u 6) (getE u 7) (getE u 8) (getE u 9)
def linAt (key ext : Nat) : Int :=
  if fiveIndex key = 0 then 0 else
    let v := unpack 5 ext
    linValue linearFeatures thresholdP thresholdQ (backFive (unpack 10 key))
      (fun i => getE v i == .f) (fun i => getE v i == .b)


end CaccettaHaggkvist.Canon6
