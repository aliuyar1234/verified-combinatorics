import Folkman.Record.Evidence.EvidenceCoverPart000
import Folkman.Record.Evidence.EvidenceCoverPart004
import Folkman.Record.Evidence.EvidenceCoverPart008
import Folkman.Record.Evidence.EvidenceCoverPart012
import Folkman.Record.Evidence.EvidenceCoverPart016
import Folkman.Record.Evidence.EvidenceCoverPart020
import Folkman.Record.Evidence.EvidenceCoverPart024
import Folkman.Record.Evidence.EvidenceCoverPart028
import Folkman.Record.Evidence.EvidenceCoverPart032
import Folkman.Record.Evidence.EvidenceCoverPart036
import Folkman.Record.Evidence.EvidenceCoverPart040
import Folkman.Record.Evidence.EvidenceCoverPart044
import Folkman.Record.Evidence.EvidenceCoverPart048
import Folkman.Record.Evidence.EvidenceCoverPart052
import Folkman.Record.Evidence.EvidenceCoverPart056
import Folkman.Record.Evidence.EvidenceCoverPart060
import Folkman.Record.Evidence.EvidenceCoverPart064
import Folkman.Record.Evidence.EvidenceCoverPart068
import Folkman.Record.Evidence.EvidenceCoverPart072
import Folkman.Record.Evidence.EvidenceCoverPart076
import Folkman.Record.Evidence.EvidenceCoverPart080
import Folkman.Record.Evidence.EvidenceCoverPart084
import Folkman.Record.Evidence.EvidenceCoverPart088
import Folkman.Record.Evidence.EvidenceCoverPart092
import Folkman.Record.Evidence.EvidenceCoverPart096
import Folkman.Record.Evidence.EvidenceCoverPart100
import Folkman.Record.Evidence.EvidenceCoverPart104
import Folkman.Record.Evidence.EvidenceCoverPart108
namespace Folkman.Solution.RoundTwo.Record
open OrbitMatrix Gram Punctured.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def ok (i : Nat) : Bool := found i
theorem allCover (i : Nat) (hi : i<56367) : (found i) = true := (joinRanges (joinRanges (joinRanges (joinRanges EvidenceCoverPart000 (joinRanges EvidenceCoverPart004 EvidenceCoverPart008)) (joinRanges (joinRanges EvidenceCoverPart012 EvidenceCoverPart016) (joinRanges EvidenceCoverPart020 EvidenceCoverPart024))) (joinRanges (joinRanges EvidenceCoverPart028 (joinRanges EvidenceCoverPart032 EvidenceCoverPart036)) (joinRanges (joinRanges EvidenceCoverPart040 EvidenceCoverPart044) (joinRanges EvidenceCoverPart048 EvidenceCoverPart052)))) (joinRanges (joinRanges (joinRanges EvidenceCoverPart056 (joinRanges EvidenceCoverPart060 EvidenceCoverPart064)) (joinRanges (joinRanges EvidenceCoverPart068 EvidenceCoverPart072) (joinRanges EvidenceCoverPart076 EvidenceCoverPart080))) (joinRanges (joinRanges EvidenceCoverPart084 (joinRanges EvidenceCoverPart088 EvidenceCoverPart092)) (joinRanges (joinRanges EvidenceCoverPart096 EvidenceCoverPart100) (joinRanges EvidenceCoverPart104 EvidenceCoverPart108))))) i (Nat.zero_le i) hi
end Folkman.Solution.RoundTwo.Record
