import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P20

namespace MMSConjecture.SignBlockN37P20
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,366824640000,0,1,0,0,0⟩,⟨1,366824640000,0,1,0,0,0⟩,⟨2,87569040000,0,1,0,0,0⟩,⟨8,366824640000,125970,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨46208899900800000,[366824640000,366824640000,87569040000,0,0,0,0,0,366824640000]⟩
private theorem floor_ok : floorOKs floorClaim floors 20 17 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨961122380452416000,[0,0,0,72931644240,156159520608,152030302515,73467906330,15015338520,0]⟩,18,4,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16,17,17],[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18],1413415265371200⟩
private theorem block0_ok : block0.ok 20 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨663581043415180800,[0,0,35275248540,70550497080,79127224176,94413165210,94413165210,0,0]⟩,9,2,[0,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,3,3,4,4,5,6,7,8,9],82947630426897600⟩
private theorem block1_ok : block1.ok 20 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨528382983644006400,[0,0,84264798960,28088266320,85917049920,31323924450,125295697800,0,0]⟩,9,2,[0,1,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,4,5,6,7,8,9],66047872955500800⟩
private theorem block2_ok : block2.ok 20 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨389153193758784000,[0,0,82747846800,27582615600,25311106080,73824059400,55368044550,0,0]⟩,9,2,[1,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,2,2,3,3,4,4,5,6,7,8,9],48644149219848000⟩
private theorem block3_ok : block3.ok 20 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨128479392217612800,[0,0,34149125700,4553216760,15320235216,15233188425,18279826110,24373101480,0]⟩,9,2,[1,1,2,2,3,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,9],16059924027201600⟩
private theorem block4_ok : block4.ok 20 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨345206817446400000,[0,0,42818580000,163118400000,4989504000,0,0,327436200000,0]⟩
private theorem group_ok : groupOK scheme groupClaim 20 17 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,groupClaim]
private theorem budgets : compatible allClaims 366824640000 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=20) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 366824640000 (p:=20) (q:=17) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN37P20
