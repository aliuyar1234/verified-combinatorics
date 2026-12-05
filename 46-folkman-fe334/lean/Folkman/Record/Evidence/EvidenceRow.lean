import Folkman.Record.Evidence.EvidenceRowPart000
import Folkman.Record.Evidence.EvidenceRowPart004
import Folkman.Record.Evidence.EvidenceRowPart008
import Folkman.Record.Evidence.EvidenceRowPart012
import Folkman.Record.Evidence.EvidenceRowPart016
import Folkman.Record.Evidence.EvidenceRowPart020
import Folkman.Record.Evidence.EvidenceRowPart024
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := rowTest i && coeffTest i
theorem allRow (i : Nat) (hi : i<3235) : (rowTest i && coeffTest i) = true := (joinRanges (joinRanges EvidenceRowPart000 (joinRanges EvidenceRowPart004 EvidenceRowPart008)) (joinRanges (joinRanges EvidenceRowPart012 EvidenceRowPart016) (joinRanges EvidenceRowPart020 EvidenceRowPart024))) i (Nat.zero_le i) hi
end Folkman.Solution.RoundTwo.Record
