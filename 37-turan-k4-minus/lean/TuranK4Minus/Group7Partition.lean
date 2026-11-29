import TuranK4Minus.Layout7
import TuranK4Minus.RecordGate

namespace TuranK4Minus.Group7
open FlagBound Orders Layout7

structure Parts where
  root : Layout
  left : Layout
  right : Layout
deriving DecidableEq

def parts (k : Kind) (xs : Layout) : Parts :=
  let r := match k with | .one => 1 | .three => 3 | .five => 5
  let h := (7-r)/2
  ⟨xs.take r,(xs.drop r).take h,xs.drop (r+h)⟩

def perms (l : Layout) := arrangements l.length l

def expansions (p : Parts) := (perms p.root).flatMap fun r => (perms p.left).flatMap fun x =>
  (perms p.right).flatMap fun y => [r++x++y,r++y++x]

def ordered' (k : Kind) : Layout → Bool
  | [a,b,c,d,e,f,g] => match k with
    | .one => b<c && c<d && e<f && f<g && b<e
    | .three => a<b && b<c && d<e && f<g && d<f
    | .five => a<b && b<c && c<d && d<e && f<g
  | _ => false

def bases (k : Kind) := layouts.filter (ordered' k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partitions (k : Kind) : ((bases k).flatMap (fun l => expansions (parts k l))).Perm layouts := by
  cases k <;> apply Layout7.same <;> decide +kernel

theorem counts : (bases .one).length = 70 ∧ (bases .three).length = 105 ∧ (bases .five).length = 21 := by
  decide +kernel

end TuranK4Minus.Group7
