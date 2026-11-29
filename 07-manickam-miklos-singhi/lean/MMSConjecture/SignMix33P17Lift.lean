import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P17

namespace MMSConjecture.SignMixN33P17
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1055577600,0,1,0,0,0⟩,⟨1,1055577600,0,1,0,0,0⟩,⟨2,11781000,0,1,0,0,0⟩,⟨8,1055577600,24310,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨25661091456000,[1055577600,1055577600,11781000,0,0,0,0,0,1055577600]⟩
private theorem floor_ok : floorOKs floorClaim floors 17 16 := by decide +kernel
def bundle0 : Bundle := ⟨⟨1445253483273600,[0,0,0,0,1000960488,417066870,0,0,0]⟩,[4,4,4,5],1445253483273600,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 17 16 := by decide +kernel
def bundle1 : Bundle := ⟨⟨607594952764800,[0,0,0,409121790,0,175337910,409121790,0,0]⟩,[3,3,5,6],607594952764800,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 17 16 := by decide +kernel
def bundle2 : Bundle := ⟨⟨470698061433600,[0,0,432194700,0,0,407497860,0,0,0]⟩,[2,5,5,5],470698061433600,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 17 16 := by decide +kernel
def bundle3 : Bundle := ⟨⟨91882488297600,[0,0,168732900,0,0,0,61868730,295282575,0]⟩,[2,2,6,7],91882488297600,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 17 16 := by decide +kernel
def bundle4 : Bundle := ⟨⟨236579482339200,[0,0,0,159299910,54617112,0,0,760295025,0]⟩,[3,3,4,7],236579482339200,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 17 16 := by decide +kernel
def groupClaim : PoolClaim := ⟨675252638860800,[0,0,442869000,487155900,0,55674960,584587080,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 17 16 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,groupClaim]
private theorem budgets : compatible allClaims 1055577600 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=17) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1055577600 (p:=17) (q:=16) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P17
