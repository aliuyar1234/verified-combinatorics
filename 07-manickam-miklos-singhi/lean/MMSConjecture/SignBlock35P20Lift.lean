import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P20

namespace MMSConjecture.SignBlockN35P20
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,11950697058300,0,1,0,0,0⟩,⟨1,11950697058300,0,1,0,0,0⟩,⟨2,6819165641016,0,1,0,0,0⟩,⟨8,9597143396610,125970,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1208952153670961700,[11950697058300,11950697058300,6819165641016,0,0,0,0,0,9597143396610]⟩
private theorem floor_ok : floorOKs floorClaim floors 20 15 := by decide +kernel
def bundle0 : Bundle := ⟨⟨2106868385607885900,[0,0,0,0,637148946456,0,1035367037991,0,0]⟩,[4,4,6,6],2106868385607885900,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 20 15 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨8997631481638800000,[0,0,0,0,2431911796600,2487182519250,1077779091675,193447529275,0]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,17],16067199074355000⟩
private theorem block0_ok : block0.ok 20 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨13662243014860440000,[0,0,0,1567820996500,2799943850220,3292424092650,2397843877000,1007094428340,193672005450]⟩,17,4,[1,2,3,4,5,6,7,8,9,10,11,12,13,13,14,14,15,15,16,16],[0,0,1,2,3,4,5,6,7,8,9,10,11,12,17],24396862526536500⟩
private theorem block1_ok : block1.ok 20 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨30472992730493913600,[0,0,2575027740816,4609617560720,5512840798784,6171090446400,6284227104584,4679743588520,2159881656240]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,12,13,13,14,14,15,15,16,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,17],54416058447310560⟩
private theorem block2_ok : block2.ok 20 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def block3 : PoolBlocks.Plan := ⟨⟨2194533734635242000,[0,0,329675397480,0,568851666240,0,1155479947050,0,0]⟩,8,2,[0,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7],[0,0,0,1,1,1,2,3,4,5,6,7,8,8,8],313504819233606000⟩
private theorem block3_ok : block3.ok 20 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def groupClaim : PoolClaim := ⟨5646939605076369600,[0,0,2226828278988,5773258501080,0,0,0,6070411512165,0]⟩
private theorem group_ok : groupOK scheme groupClaim 20 15 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,groupClaim]
private theorem budgets : compatible allClaims 11950697058300 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=20) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 11950697058300 (p:=20) (q:=15) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P20
