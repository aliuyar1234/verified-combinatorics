import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P17

namespace MMSConjecture.SignBlockN35P17
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,55692000,0,1,0,0,0⟩,⟨1,22522500,0,1,0,0,0⟩,⟨8,55692000,24310,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1353872520000,[55692000,22522500,0,0,0,0,0,0,55692000]⟩
private theorem floor_ok : floorOKs floorClaim floors 17 18 := by decide +kernel
def bundle0 : Bundle := ⟨⟨66562811078400,[0,0,26364600,0,0,39546900,0,0,0]⟩,[2,5,5,5],66562811078400,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 17 18 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨41191633324800,[0,0,0,0,24038068,0,0,0,0]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],73556488080⟩
private theorem block0_ok : block0.ok 17 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨85318992460800,[0,0,0,11898185,30752232,13728675,0,0,0]⟩,17,4,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,16],[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17],152355343680⟩
private theorem block1_ok : block1.ok 17 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨2732506560000,[0,0,150750,500825,688760,577875,201000,0,0]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17],4879476000⟩
private theorem block2_ok : block2.ok 17 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨102441758328000,[0,33169500,29176650,43292990,212940,1838550,55491000,55692000,0]⟩
private theorem group_ok : groupOK scheme groupClaim 17 18 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,groupClaim]
private theorem budgets : compatible allClaims 55692000 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=17) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 55692000 (p:=17) (q:=18) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P17
