import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P21

namespace MMSConjecture.SignBlockN37P21
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,478000723200,0,1,0,0,0⟩,⟨1,478000723200,0,1,0,0,0⟩,⟨2,341817075600,0,1,0,0,0⟩,⟨8,478000723200,203490,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨97268367163968000,[478000723200,478000723200,341817075600,0,0,0,0,0,478000723200]⟩
private theorem floor_ok : floorOKs floorClaim floors 21 16 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨361213674504883200,[0,0,0,0,87047829792,27735828120,48537699210,24268849605,0]⟩,9,2,[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,9],45151709313110400⟩
private theorem block0_ok : block0.ok 21 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨751775115957465600,[0,0,0,64702890120,86270520160,131943148480,86587691190,0,0]⟩,9,2,[0,1,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,2,2,3,3,4,4,5,6,7,8,9],93971889494683200⟩
private theorem block1_ok : block1.ok 21 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨817437553848115200,[0,0,0,87942808800,112566795264,98633895360,94150536480,109842292560,0]⟩,9,2,[0,1,1,2,2,3,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,9],102179694231014400⟩
private theorem block2_ok : block2.ok 21 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨126006031370419200,[0,0,9366082680,10844937840,15905908832,13821979600,24188464300,0,0]⟩,9,2,[0,1,2,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,3,3,4,5,6,7,8,9],15750753921302400⟩
private theorem block3_ok : block3.ok 21 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨1706132500597324800,[0,0,126817564920,220262086440,176209669152,205865871640,196508332020,343889581035,0]⟩,9,2,[0,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,3,3,4,4,5,6,7,9],213266562574665600⟩
private theorem block4_ok : block4.ok 21 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨130363833600000000,[0,0,0,94248000000,0,0,28028000000,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 21 16 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,groupClaim]
private theorem budgets : compatible allClaims 478000723200 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=21) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 478000723200 (p:=21) (q:=16) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P21
