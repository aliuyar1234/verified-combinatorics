import Folkman.Record.Checks.Check1904
import Folkman.Record.NumericalInterface
namespace Folkman.Solution.RoundTwo.Record
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem row2000ok : ∀ s : OrbitMatrix.Shift, Good 2000 s := by decide +kernel
private theorem row2001ok : ∀ s : OrbitMatrix.Shift, Good 2001 s := by decide +kernel
private theorem row2002ok : ∀ s : OrbitMatrix.Shift, Good 2002 s := by decide +kernel
private theorem row2003ok : ∀ s : OrbitMatrix.Shift, Good 2003 s := by decide +kernel
private theorem row2004ok : ∀ s : OrbitMatrix.Shift, Good 2004 s := by decide +kernel
private theorem row2005ok : ∀ s : OrbitMatrix.Shift, Good 2005 s := by decide +kernel
private theorem row2006ok : ∀ s : OrbitMatrix.Shift, Good 2006 s := by decide +kernel
private theorem row2007ok : ∀ s : OrbitMatrix.Shift, Good 2007 s := by decide +kernel
private theorem row2008ok : ∀ s : OrbitMatrix.Shift, Good 2008 s := by decide +kernel
private theorem row2009ok : ∀ s : OrbitMatrix.Shift, Good 2009 s := by decide +kernel
private theorem row2010ok : ∀ s : OrbitMatrix.Shift, Good 2010 s := by decide +kernel
private theorem row2011ok : ∀ s : OrbitMatrix.Shift, Good 2011 s := by decide +kernel
private theorem row2012ok : ∀ s : OrbitMatrix.Shift, Good 2012 s := by decide +kernel
private theorem row2013ok : ∀ s : OrbitMatrix.Shift, Good 2013 s := by decide +kernel
private theorem row2014ok : ∀ s : OrbitMatrix.Shift, Good 2014 s := by decide +kernel
private theorem row2015ok : ∀ s : OrbitMatrix.Shift, Good 2015 s := by decide +kernel
theorem check2000 : ∀ i, 2000 ≤ i → i < 2016 → ∀ s, Good i s := (joinRanges (joinRanges (joinRanges (joinRanges (singleton row2000ok) (singleton row2001ok)) (joinRanges (singleton row2002ok) (singleton row2003ok))) (joinRanges (joinRanges (singleton row2004ok) (singleton row2005ok)) (joinRanges (singleton row2006ok) (singleton row2007ok)))) (joinRanges (joinRanges (joinRanges (singleton row2008ok) (singleton row2009ok)) (joinRanges (singleton row2010ok) (singleton row2011ok))) (joinRanges (joinRanges (singleton row2012ok) (singleton row2013ok)) (joinRanges (singleton row2014ok) (singleton row2015ok)))))
end Folkman.Solution.RoundTwo.Record
