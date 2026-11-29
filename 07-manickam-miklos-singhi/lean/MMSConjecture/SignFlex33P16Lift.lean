import MMSConjecture.PoolBlockProfile
import MMSConjecture.PoolFlex
import MMSConjecture.SignFlex33P16

namespace MMSConjecture.SignFlexN33P16
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,721124434800,0,1,0,0,0⟩,⟨1,238607349750,0,1,0,0,0⟩,⟨8,721124434800,12870,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨9280871475876000,[721124434800,238607349750,0,0,0,0,0,0,721124434800]⟩
private theorem floor_ok : floorOKs floorClaim floors 16 17 := by decide +kernel
def bundle0 : Bundle := ⟨⟨691605994456977600,[0,0,0,399163123590,0,465690310855,0,0,0]⟩,[3,3,5,5],691605994456977600,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 16 17 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨459756474789612000,[0,0,44905428645,135299473320,177288965040,157849385540,61234675425,0,0]⟩,16,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,14,15,15],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,16],1010453790746400⟩
private theorem block0_ok : block0.ok 16 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_of_dvd (by decide) (by decide) (by decide : 4 ∣ 16)
def block1 : PoolBlocks.Plan := ⟨⟨44502267569760000,[0,3143227500,9088417800,12701205000,14089870080,14818072500,12393297000,5029164000,0]⟩,16,4,[3,4,5,6,7,8,9,10,11,12,13,13,14,14,15,15],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,16],97807181472000⟩
private theorem block1_ok : block1.ok 16 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_of_dvd (by decide) (by decide) (by decide : 4 ∣ 16)
def block2 : PoolBlocks.Plan := ⟨⟨303700113467150400,[0,0,29213619435,125201226150,100160980920,29213619435,199183768875,0,0]⟩,8,2,[0,1,2,2,3,3,4,4,5,5,6,6,7,7,7,7],[0,0,0,1,1,1,2,2,3,3,4,4,5,5,6,6,8],43385730495307200⟩
private theorem block2_ok : block2.ok 16 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def block3 : PoolBlocks.Plan := ⟨⟨34648586843270400,[0,31814313300,6665856120,8570386440,9141745536,6665856120,27269411400,0,0]⟩,8,2,[1,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7],[0,0,0,0,1,1,1,2,2,2,3,3,4,5,6,7,8],4949798120467200⟩
private theorem block3_ok : block3.ok 16 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def block4 : PoolBlocks.Plan := ⟨⟨324954485952096000,[0,447559544250,93774380700,40189020300,107170720800,46887190350,127874155500,716095270800,0]⟩,8,2,[1,2,3,4,4,4,5,5,5,6,6,6,7,7,7,7],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,8],46422069421728000⟩
private theorem block4_ok : block4.ok 16 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def secondWidths : Twin Nat := ⟨2,1⟩
def groupClaim : PoolClaim := ⟨558752211063446400,[0,0,537476732100,0,313272152424,0,293169126600,0,0]⟩
private theorem group_ok : PoolFlex.ok scheme secondWidths groupClaim 16 17 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,groupClaim]
private theorem budgets : compatible allClaims 721124434800 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=16) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 721124434800 (p:=16) (q:=17) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact PoolFlex.claim_bound scheme secondWidths groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignFlexN33P16
