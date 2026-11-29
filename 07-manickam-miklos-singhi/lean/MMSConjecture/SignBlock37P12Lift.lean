import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P12

namespace MMSConjecture.SignBlockN37P12
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,380888200,0,1,0,0,0⟩,⟨1,145530,0,1,0,0,0⟩,⟨8,423977400,495,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨209868813000,[380888200,145530,0,0,0,0,0,0,423977400]⟩
private theorem floor_ok : floorOKs floorClaim floors 12 25 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨1055326991796000,[0,91474845,112858575,180573720,126401604,0,0,0,0]⟩,9,2,[1,2,3,4,5,5,6,6,7,7,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,7,8,8,9],131915873974500⟩
private theorem block0_ok : block0.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨1294284288528000,[0,140234325,166095720,152254410,155022672,177630145,0,0,0]⟩,9,2,[1,2,3,4,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,8,9],161785536066000⟩
private theorem block1_ok : block1.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨194065358256000,[0,25232130,31130550,4150740,46488288,0,87511435,0,0]⟩,9,2,[1,2,3,4,5,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,8,9],24258169782000⟩
private theorem block2_ok : block2.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨440471332224000,[0,57269520,75367680,28262880,8792896,181353480,198625240,0,0]⟩,9,2,[1,2,3,4,5,6,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,9],55058916528000⟩
private theorem block3_ok : block3.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨305675591760000,[35327600,52991400,26151600,26151600,48816320,41951525,137840725,0,0]⟩,9,2,[2,3,4,5,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,8,9],38209448970000⟩
private theorem block4_ok : block4.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨67158020160000,[7761600,14553000,7182000,1436400,9384480,23042250,0,423977400,0]⟩,9,2,[2,3,4,5,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,9],8394752520000⟩
private theorem block5_ok : block5.ok 12 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨182036210895000,[0,42076650,5191275,31147650,29071140,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 12 25 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 423977400 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=12) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 423977400 (p:=12) (q:=25) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact PoolBlocks.bound block5 block5_base xs ys hx hy neg sum block5_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN37P12
