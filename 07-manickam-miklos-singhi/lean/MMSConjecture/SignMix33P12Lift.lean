import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P12

namespace MMSConjecture.SignMixN33P12
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,44767800,0,1,0,0,0⟩,⟨1,63525,0,1,0,0,0⟩,⟨3,43788240,1119195,4,1,1,1⟩,⟨8,44767800,495,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨49029739327800,[44767800,63525,0,43788240,0,0,0,0,44767800]⟩
private theorem floor_ok : floorOKs floorClaim floors 12 21 := by decide +kernel
def bundle0 : Bundle := ⟨⟨47415681066600,[0,0,26478675,0,32009776,0,0,0,0]⟩,[2,2,4,4],47415681066600,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 12 21 := by decide +kernel
def bundle1 : Bundle := ⟨⟨744578049600,[0,1067220,0,166320,0,0,0,44767800,0]⟩,[1,1,3,7],744578049600,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 12 21 := by decide +kernel
def bundle2 : Bundle := ⟨⟨8686743912000,[0,12450900,0,0,2932160,0,44767800,0,0]⟩,[1,1,4,6],8686743912000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 12 21 := by decide +kernel
def bundle3 : Bundle := ⟨⟨21757956620400,[0,31186155,0,0,0,41311530,0,0,0]⟩,[1,1,5,5],21757956620400,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 12 21 := by decide +kernel
def bundle4 : Bundle := ⟨⟨3640696567200,[0,0,2033100,813240,0,3456270,0,0,0]⟩,[2,2,3,5],3640696567200,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 12 21 := by decide +kernel
def groupClaim : PoolClaim := ⟨19406572693200,[0,0,16256025,0,9825864,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 12 21 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,groupClaim]
private theorem budgets : compatible allClaims 44767800 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=12) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 44767800 (p:=12) (q:=21) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P12
