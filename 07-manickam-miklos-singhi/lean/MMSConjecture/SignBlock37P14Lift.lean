import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P14

namespace MMSConjecture.SignBlockN37P14
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,609043535100,0,1,0,0,0⟩,⟨1,3197294100,0,1,0,0,0⟩,⟨8,609043535100,3003,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1828957735905300,[609043535100,3197294100,0,0,0,0,0,0,609043535100]⟩
private theorem floor_ok : floorOKs floorClaim floors 14 23 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨93269457926244600,[0,0,7614929850,19037324625,13153060650,0,0,0,0]⟩,9,2,[0,1,2,3,4,4,5,5,6,6,7,7,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,7,8,8,9],11658682240780575⟩
private theorem block0_ok : block0.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨1143284005902598560,[0,0,233356869900,140014121940,16122838284,241842574260,376199559960,0,0]⟩,9,2,[0,1,2,3,4,5,6,6,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,9],142910500737824820⟩
private theorem block1_ok : block1.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨1076286605962648080,[0,78396307990,102518248910,131809177170,227670396930,0,0,0,0]⟩,9,2,[1,2,3,3,4,4,5,5,6,6,7,7,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9],134535825745331010⟩
private theorem block2_ok : block2.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨1683401078432673600,[0,183927443700,160347002200,223340467350,213657174360,237396860400,0,0,0]⟩,9,2,[1,2,3,4,4,5,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,7,8,9],210425134804084200⟩
private theorem block3_ok : block3.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨343546253924633760,[0,50047557560,42072946740,42072946740,19379054256,48447635640,169566724740,0,0]⟩,9,2,[1,2,3,4,5,5,6,6,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,7,9],42943281740579220⟩
private theorem block4_ok : block4.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨384603683893228800,[0,70035966000,57568024800,23550555600,32542585920,81356464800,63277250400,609043535100,0]⟩,9,2,[1,2,3,4,5,6,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,9],48075460486653600⟩
private theorem block5_ok : block5.ok 14 23 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨357880493305635300,[0,223438965750,5565512700,29218941675,86518424700,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 14 23 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 609043535100 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=14) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 609043535100 (p:=14) (q:=23) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P14
