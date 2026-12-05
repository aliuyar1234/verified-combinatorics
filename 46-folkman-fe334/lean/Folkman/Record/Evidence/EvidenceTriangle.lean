import Folkman.Record.Evidence.EvidenceTrianglePart000
import Folkman.Record.Evidence.EvidenceTrianglePart004
import Folkman.Record.Evidence.EvidenceTrianglePart008
import Folkman.Record.Evidence.EvidenceTrianglePart012
import Folkman.Record.Evidence.EvidenceTrianglePart016
import Folkman.Record.Evidence.EvidenceTrianglePart020
import Folkman.Record.Evidence.EvidenceTrianglePart024
import Folkman.Record.Evidence.EvidenceTrianglePart028
import Folkman.Record.Evidence.EvidenceTrianglePart032
import Folkman.Record.Evidence.EvidenceTrianglePart036
import Folkman.Record.Evidence.EvidenceTrianglePart040
import Folkman.Record.Evidence.EvidenceTrianglePart044
import Folkman.Record.Evidence.EvidenceTrianglePart048
import Folkman.Record.Evidence.EvidenceTrianglePart052
import Folkman.Record.Evidence.EvidenceTrianglePart056
import Folkman.Record.Evidence.EvidenceTrianglePart060
import Folkman.Record.Evidence.EvidenceTrianglePart064
import Folkman.Record.Evidence.EvidenceTrianglePart068
import Folkman.Record.Evidence.EvidenceTrianglePart072
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := triTest i
theorem allTriangle (i : Nat) (hi : i<18789) : (triTest i) = true := (joinRanges (joinRanges (joinRanges (joinRanges EvidenceTrianglePart000 EvidenceTrianglePart004) (joinRanges EvidenceTrianglePart008 EvidenceTrianglePart012)) (joinRanges (joinRanges EvidenceTrianglePart016 EvidenceTrianglePart020) (joinRanges EvidenceTrianglePart024 (joinRanges EvidenceTrianglePart028 EvidenceTrianglePart032)))) (joinRanges (joinRanges (joinRanges EvidenceTrianglePart036 EvidenceTrianglePart040) (joinRanges EvidenceTrianglePart044 (joinRanges EvidenceTrianglePart048 EvidenceTrianglePart052))) (joinRanges (joinRanges EvidenceTrianglePart056 EvidenceTrianglePart060) (joinRanges EvidenceTrianglePart064 (joinRanges EvidenceTrianglePart068 EvidenceTrianglePart072))))) i (Nat.zero_le i) hi
end Folkman.Solution.RoundTwo.Record
