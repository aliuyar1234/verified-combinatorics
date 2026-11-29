import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P11

namespace MMSConjecture.SignBlockN35P11
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1443738055760,0,1,0,0,0⟩,⟨1,215565525,0,1,0,0,0⟩,⟨8,1657957565880,165,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨273562998370200,[1443738055760,215565525,0,0,0,0,0,0,1657957565880]⟩
private theorem floor_ok : floorOKs floorClaim floors 11 24 := by decide +kernel
def bundle0 : Bundle := ⟨⟨211409485140490560,[0,111059358480,0,30144683016,0,0,1657957565880,0,0]⟩,[1,1,3,6],211409485140490560,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 11 24 := by decide +kernel
def bundle1 : Bundle := ⟨⟨13131023921769600,[0,6898096800,1773796320,0,0,0,0,1657957565880,0]⟩,[1,1,2,7],13131023921769600,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 11 24 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1377342011001892320,[0,361778280780,186057401544,196393923852,0,1472954428890,0,0,0]⟩,[1,2,3,5],1377342011001892320,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 11 24 := by decide +kernel
def bundle3 : Bundle := ⟨⟨1229619396337405920,[0,322976855180,0,350660585624,350660585624,0,0,0,0]⟩,[1,3,3,4],1229619396337405920,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 11 24 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨3190929096821114880,[116213032320,329270258240,635021212320,804360202272,536240134848,0,0,0,0]⟩,17,4,[6,7,8,9,10,11,12,13,14,15,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,11,12,13,14,15,16,17],5698087672894848⟩
private theorem block0_ok : block0.ok 11 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨1153294755744700800,[98006477800,170397626175,220056362946,228170535621,222003764388,185003136990,0,0,0]⟩,17,4,[7,8,9,10,11,12,13,14,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9,10,11,12,13,14,15,17],2059454920972680⟩
private theorem block1_ok : block1.ok 11 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨1743175716763357800,[0,355361524700,615048792750,48227635495,549053081020,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 11 24 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,block0.claim,block1.claim,groupClaim]
private theorem budgets : compatible allClaims 1657957565880 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=11) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1657957565880 (p:=11) (q:=24) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P11
