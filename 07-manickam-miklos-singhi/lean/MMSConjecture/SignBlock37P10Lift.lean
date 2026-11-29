import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P10
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1016624560,0,1,0,0,0⟩,⟨1,21560,0,1,0,0,0⟩,⟨8,2127325200,45,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨95729634000,[1016624560,21560,0,0,0,0,0,0,2127325200]⟩
private theorem floor_ok : floorOKs floorClaim floors 10 27 := by decide +kernel
def bundle0 : Bundle := ⟨⟨6892533648000,[0,2328480,0,0,0,0,0,2127325200,0]⟩,[1,1,1,7],6892533648000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 10 27 := by decide +kernel
def bundle1 : Bundle := ⟨⟨67228311150000,[0,15141000,0,6939625,0,91206500,0,0,0]⟩,[1,1,3,5],67228311150000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 10 27 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨6089896612800000,[0,514332000,971516000,942942000,206549200,0,0,0,0]⟩,9,2,[1,2,3,4,5,6,7,7,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,8,8,9],761237076600000⟩
private theorem block0_ok : block0.ok 10 27 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨1144946314512000,[64465520,128931040,128931040,177280180,116498404,0,0,0,0]⟩,9,2,[2,3,4,5,6,6,7,7,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,8,8,9],143118289314000⟩
private theorem block1_ok : block1.ok 10 27 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨6382874049552000,[359383920,898459800,718767840,576511705,1082430140,1082430140,0,0,0]⟩,9,2,[2,3,4,5,6,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,8,9],797859256194000⟩
private theorem block2_ok : block2.ok 10 27 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨2811855350304000,[474959520,356219640,237479760,326534670,381475424,953688560,0,0,0]⟩,9,2,[3,4,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,8,9],351481918788000⟩
private theorem block3_ok : block3.ok 10 27 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨1254441123936000,[211891680,211891680,70630560,97117020,340372032,0,2127325200,0,0]⟩,9,2,[3,4,5,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,8,9],156805140492000⟩
private theorem block4_ok : block4.ok 10 27 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim]
private theorem budgets : compatible allClaims 2127325200 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=10) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 2127325200 (p:=10) (q:=27) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok

#print axioms checked
end MMSConjecture.SignBlockN37P10
