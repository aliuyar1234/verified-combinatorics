import CaccettaHaggkvist.Canon6

namespace CaccettaHaggkvist.Canon6
set_option maxRecDepth 100000
private def entry3Chunk (j : Nat) : Nat :=
  98137179956974630886404050018992852634385328319969092704474407133
def entry3 (i : Nat) : Nat := (entry3Chunk (i/32) >>> (12*(i%32))) % 4096

end CaccettaHaggkvist.Canon6
