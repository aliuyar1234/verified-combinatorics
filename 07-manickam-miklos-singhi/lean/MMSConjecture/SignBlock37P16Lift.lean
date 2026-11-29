import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P16

namespace MMSConjecture.SignBlockN37P16
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,76045569600,0,1,0,0,0⟩,⟨1,4208404200,0,1,0,0,0⟩,⟨8,76045569600,12870,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨978706480752000,[76045569600,4208404200,0,0,0,0,0,0,76045569600]⟩
private theorem floor_ok : floorOKs floorClaim floors 16 21 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨274129851477081600,[0,0,31573632090,36084150960,34603775536,35390224980,20376190140,0,0]⟩,9,2,[0,1,2,3,4,4,5,5,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,8,9],34266231434635200⟩
private theorem block0_ok : block0.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨84628420221945600,[0,0,9747302565,14853032480,5826958896,7283698620,25161867960,0,0]⟩,9,2,[0,1,2,3,4,4,5,5,6,6,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,7,9],10578552527743200⟩
private theorem block1_ok : block1.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨53625945134361600,[0,0,10294183900,2941195400,9230828640,3461560740,11958118920,0,0]⟩,9,2,[0,1,2,3,4,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,7,8,9],6703243141795200⟩
private theorem block2_ok : block2.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨73076750562816000,[0,0,21042021000,0,10063173120,9434224800,5431826400,76045569600,0]⟩,9,2,[0,1,2,3,4,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,7,9],9134593820352000⟩
private theorem block3_ok : block3.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨9646923686400,[0,1296295,925925,1058200,1107040,1660560,717060,0,0]⟩,9,2,[1,2,3,3,4,4,5,5,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,4,4,5,5,6,6,7,8,9],1205865460800⟩
private theorem block4_ok : block4.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨29411123770828800,[0,7904176280,3387504120,1290477760,5400153088,0,13116849120,0,0]⟩,9,2,[1,2,3,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,6,7,8,9],3676390471353600⟩
private theorem block5_ok : block5.ok 16 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨118943635867056000,[0,63931692825,0,20875654800,10919573280,20474199900,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 16 21 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 76045569600 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=16) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 76045569600 (p:=16) (q:=21) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P16
