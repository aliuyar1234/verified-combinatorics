import CaccettaHaggkvist.PackedGram6

namespace CaccettaHaggkvist.Flag6Data
open Canon6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
private def coeffPack (j : Nat) : Nat :=
  (if j < 1 then 1708385284954264259 else (if j < 2 then 1766529706097354328 else 3307630258261827809))
private def dotPack (j : Nat) : Nat :=
  (if j < 1 then 13029535594862578899237800297158117843328198480841777168 else (if j < 2 then 13473202051143682092424237110431944900694031422769914220 else 25226888848877877369709305191143118786062792892738738227))
private def rowPack (j : Nat) : Int :=
  (if j < 1 then -214695757426191253581244784599609310699573361 else -8459514197617238359371824457033837926728396750)
def B0_0 : LocalGram 2 where
  size := 3
  coef i k := getSigned (coeffPack i) 31 k
  cached i j := getSigned (dotPack i) 62 j
  row := rowPack
  radius := 770117682
  base := 4611686018427387904

theorem B0_0_ok : B0_0.check = true := by decide +kernel

end CaccettaHaggkvist.Flag6Data
