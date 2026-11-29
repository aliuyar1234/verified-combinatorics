import RyserConjecture.Orbit.Data
import RyserConjecture.QuotientRoots.Lookup

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

def terminalSlot4 (i : Nat) := i

def terminalCheck4 (i : Nat) :=
  let A := finishedBoard (orbitBoard6 i)
  (A == (unrestrictedRoot (terminalSlot4 i)).board)

end RyserConjecture.Replay
