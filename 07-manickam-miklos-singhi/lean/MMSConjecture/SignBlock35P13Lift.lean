import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P13

namespace MMSConjecture.SignBlockN35P13
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,336291121320,0,1,0,0,0⟩,⟨1,2301886125,0,1,0,0,0⟩,⟨8,793076499600,1287,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1020689454985200,[336291121320,2301886125,0,0,0,0,0,0,793076499600]⟩
private theorem floor_ok : floorOKs floorClaim floors 13 22 := by decide +kernel
def bundle0 : Bundle := ⟨⟨32288607423072000,[0,0,0,12861384000,6173464320,0,0,0,0]⟩,[3,3,3,4],32288607423072000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 13 22 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨1464074849714400000,[8175937000,61319527500,210238380000,397116940000,357405246000,0,0,0,0]⟩,17,4,[4,5,6,7,8,9,10,11,12,13,14,15,16],[0,0,1,1,2,2,3,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],2614419374490000⟩
private theorem block0_ok : block0.ok 13 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨2284119627229440000,[446437992000,450730665000,382661136000,371511336000,420338540160,518599497600,720277080000,756290934000,0]⟩,17,4,[7,8,9,10,11,12,13,14,14,15,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9,10,11,12,13,17],4078785048624000⟩
private theorem block1_ok : block1.ok 13 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨65713746922824000,[0,12702805500,9678328000,11218062000,7179559680,14209545200,71047726000,0,0]⟩,8,2,[1,2,3,4,4,5,5,6,6,7,7,7,7],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,8,8,8],9387678131832000⟩
private theorem block2_ok : block2.ok 13 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def block3 : PoolBlocks.Plan := ⟨⟨4860550353859200,[2171449280,1879138800,357931200,368777600,1062079488,1051016160,1751693600,36785565600,0]⟩,8,2,[2,3,4,5,5,5,6,6,6,7,7,7,7],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,6,8,8,8],694364336265600⟩
private theorem block3_ok : block3.ok 13 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def groupClaim : PoolClaim := ⟨414368955373573200,[0,264142476675,190140724400,0,917609952,259216440640,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 13 22 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,groupClaim]
private theorem budgets : compatible allClaims 793076499600 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=13) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 793076499600 (p:=13) (q:=22) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN35P13
