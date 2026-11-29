import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P15

namespace MMSConjecture.SignMixN33P15
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,10995600,0,1,0,0,0⟩,⟨1,1037575,0,1,0,0,0⟩,⟨8,10995600,6435,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨70756686000,[10995600,1037575,0,0,0,0,0,0,10995600]⟩
private theorem floor_ok : floorOKs floorClaim floors 15 18 := by decide +kernel
def bundle0 : Bundle := ⟨⟨843934291200,[0,0,0,649440,0,0,1102080,0,0]⟩,[3,3,3,6],843934291200,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 15 18 := by decide +kernel
def bundle1 : Bundle := ⟨⟨18605148962400,[0,0,0,9544920,4454296,7592550,0,0,0]⟩,[3,3,4,5],18605148962400,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 15 18 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1273620348000,[0,0,1306800,0,304920,0,0,10995600,0]⟩,[2,2,4,7],1273620348000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 15 18 := by decide +kernel
def bundle3 : Bundle := ⟨⟨3123586065600,[0,0,0,801240,2243472,0,0,0,0]⟩,[3,4,4,4],3123586065600,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 15 18 := by decide +kernel
def bundle4 : Bundle := ⟨⟨8338997066400,[0,0,4278120,0,3992912,3403050,0,0,0]⟩,[2,4,4,5],8338997066400,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 15 18 := by decide +kernel
def groupClaim : PoolClaim := ⟨4753562814000,[0,9958025,5410680,0,0,0,9893520,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 15 18 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,groupClaim]
private theorem budgets : compatible allClaims 10995600 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=15) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 10995600 (p:=15) (q:=18) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN33P15
