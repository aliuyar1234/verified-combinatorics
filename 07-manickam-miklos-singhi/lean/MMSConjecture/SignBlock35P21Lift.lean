import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P21

namespace MMSConjecture.SignBlockN35P21
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1661518098240,0,1,0,0,0⟩,⟨1,1661518098240,0,1,0,0,0⟩,⟨2,1661518098240,0,1,0,0,0⟩,⟨3,229967418060,0,1,0,0,0⟩,⟨8,1531857692904,203490,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨311717721929034960,[1661518098240,1661518098240,1661518098240,229967418060,0,0,0,0,1531857692904]⟩
private theorem floor_ok : floorOKs floorClaim floors 21 14 := by decide +kernel
def bundle0 : Bundle := ⟨⟨756720691233146640,[0,0,0,0,126309895824,204324831480,0,464838991617,0]⟩,[4,5,5,7],756720691233146640,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 21 14 := by decide +kernel
def bundle1 : Bundle := ⟨⟨1183951363924208880,[0,0,0,0,395244309216,0,239762172870,727278591039,0]⟩,[4,4,6,7],1183951363924208880,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 21 14 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨3428793721348934400,[0,0,0,0,730737072560,945659740960,580291204680,195579628244,30089173576]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,17],6122845930980240⟩
private theorem block0_ok : block0.ok 21 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨2269315994494348800,[0,0,0,251116458120,409226820640,511533525800,459559531200,273820887340,99571231760]⟩,17,4,[1,2,3,4,5,6,7,8,9,10,11,12,12,13,13,14,14,15,15,16,16],[0,0,1,2,3,4,5,6,7,8,9,10,11,17],4052349990168480⟩
private theorem block1_ok : block1.ok 21 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨987829852651802160,[0,0,0,1180434222060,0,0,381905189490,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 21 14 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,block0.claim,block1.claim,groupClaim]
private theorem budgets : compatible allClaims 1661518098240 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=21) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1661518098240 (p:=21) (q:=14) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P21
