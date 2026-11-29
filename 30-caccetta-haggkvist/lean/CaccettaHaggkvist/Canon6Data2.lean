import CaccettaHaggkvist.Canon6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
private def entry2Chunk (j : Nat) : Nat :=
  982426841
def entry2 (i : Nat) : Nat := (entry2Chunk (i/32) >>> (10*(i%32))) % 1024

end CaccettaHaggkvist.Canon6
