import Folkman.Record.Evidence.EvidenceEdgePart000
import Folkman.Record.Evidence.EvidenceEdgePart004
import Folkman.Record.Evidence.EvidenceEdgePart008
import Folkman.Record.Evidence.EvidenceEdgePart012
import Folkman.Record.Evidence.EvidenceEdgePart016
import Folkman.Record.Evidence.EvidenceEdgePart020
import Folkman.Record.Evidence.EvidenceEdgePart024
import Folkman.Record.Evidence.EvidenceEdgePart028
import Folkman.Record.Evidence.EvidenceEdgePart032
import Folkman.Record.Evidence.EvidenceEdgePart036
import Folkman.Record.Evidence.EvidenceEdgePart040
import Folkman.Record.Evidence.EvidenceEdgePart044
import Folkman.Record.Evidence.EvidenceEdgePart048
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := seedValid i
theorem allEdge (i : Nat) (hi : i<3235) : (seedValid i) = true := (joinRanges (joinRanges (joinRanges EvidenceEdgePart000 (joinRanges EvidenceEdgePart004 EvidenceEdgePart008)) (joinRanges EvidenceEdgePart012 (joinRanges EvidenceEdgePart016 EvidenceEdgePart020))) (joinRanges (joinRanges EvidenceEdgePart024 (joinRanges EvidenceEdgePart028 EvidenceEdgePart032)) (joinRanges (joinRanges EvidenceEdgePart036 EvidenceEdgePart040) (joinRanges EvidenceEdgePart044 EvidenceEdgePart048)))) i (Nat.zero_le i) hi
end Folkman.Solution.RoundTwo.Record
