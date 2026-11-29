import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P22

namespace MMSConjecture.SignBlockN35P22
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,2909907000,0,1,0,0,0⟩,⟨1,2909907000,0,1,0,0,0⟩,⟨2,2909907000,0,1,0,0,0⟩,⟨3,663681020,0,1,0,0,0⟩,⟨8,2598375780,319770,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨830882623170600,[2909907000,2909907000,2909907000,663681020,0,0,0,0,2598375780]⟩
private theorem floor_ok : floorOKs floorClaim floors 22 13 := by decide +kernel
def bundle0 : Bundle := ⟨⟨160832305834200,[0,0,0,0,61501104,0,0,145085325,0]⟩,[4,4,7,7],160832305834200,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 22 13 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨11157253880572800,[0,0,0,0,1885619736,2909907000,2259457200,1078377300,311531220]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,12,13,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,11,17],19923667643880⟩
private theorem block0_ok : block0.ok 22 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨1261832284112400,[0,0,0,0,241257744,0,650449800,0,0]⟩,8,2,[0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7],[0,0,0,1,2,3,4,5,6,7,8,8,8],180261754873200⟩
private theorem block1_ok : block1.ok 22 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def groupClaim : PoolClaim := ⟨2243381162022000,[0,0,0,2246225980,721528416,0,0,1686444375,0]⟩
private theorem group_ok : groupOK scheme groupClaim 22 13 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,groupClaim]
private theorem budgets : compatible allClaims 2909907000 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=22) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 2909907000 (p:=22) (q:=13) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P22
