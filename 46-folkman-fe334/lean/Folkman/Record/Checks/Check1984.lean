import Folkman.Record.Checks.Check1888
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row1984ok : ∀ s : OrbitMatrix.Shift, Good 1984 s := by decide +kernel
private theorem row1985ok : ∀ s : OrbitMatrix.Shift, Good 1985 s := by decide +kernel
private theorem row1986ok : ∀ s : OrbitMatrix.Shift, Good 1986 s := by decide +kernel
private theorem row1987ok : ∀ s : OrbitMatrix.Shift, Good 1987 s := by decide +kernel
private theorem row1988ok : ∀ s : OrbitMatrix.Shift, Good 1988 s := by decide +kernel
private theorem row1989ok : ∀ s : OrbitMatrix.Shift, Good 1989 s := by decide +kernel
private theorem row1990ok : ∀ s : OrbitMatrix.Shift, Good 1990 s := by decide +kernel
private theorem row1991ok : ∀ s : OrbitMatrix.Shift, Good 1991 s := by decide +kernel
private theorem row1992ok : ∀ s : OrbitMatrix.Shift, Good 1992 s := by decide +kernel
private theorem row1993ok : ∀ s : OrbitMatrix.Shift, Good 1993 s := by decide +kernel
private theorem row1994ok : ∀ s : OrbitMatrix.Shift, Good 1994 s := by decide +kernel
private theorem row1995ok : ∀ s : OrbitMatrix.Shift, Good 1995 s := by decide +kernel
private theorem row1996ok : ∀ s : OrbitMatrix.Shift, Good 1996 s := by decide +kernel
private theorem row1997ok : ∀ s : OrbitMatrix.Shift, Good 1997 s := by decide +kernel
private theorem row1998ok : ∀ s : OrbitMatrix.Shift, Good 1998 s := by decide +kernel
private theorem row1999ok : ∀ s : OrbitMatrix.Shift, Good 1999 s := by decide +kernel
theorem check1984 : ∀ i, 1984 ≤ i → i < 2000 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row1984ok) (singleton row1985ok)) (joinRanges (singleton row1986ok) (singleton row1987ok))) (joinRanges (joinRanges (singleton row1988ok) (singleton row1989ok)) (joinRanges (singleton row1990ok) (singleton row1991ok)))) (joinRanges (joinRanges (joinRanges (singleton row1992ok) (singleton row1993ok)) (joinRanges (singleton row1994ok) (singleton row1995ok))) (joinRanges (joinRanges (singleton row1996ok) (singleton row1997ok)) (joinRanges (singleton row1998ok) (singleton row1999ok)))))
end Folkman.Solution.RoundTwo.Record
