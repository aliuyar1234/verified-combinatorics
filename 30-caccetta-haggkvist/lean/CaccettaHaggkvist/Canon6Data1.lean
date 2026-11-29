import CaccettaHaggkvist.Canon6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
private def entry1Chunk (j : Nat) : Nat :=
  216
def entry1 (i : Nat) : Nat := (entry1Chunk (i/32) >>> (8*(i%32))) % 256

end CaccettaHaggkvist.Canon6
