import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P26
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨2,18403984060,0,1,0,0,0⟩,⟨3,59677342725,0,1,0,0,0⟩,⟨4,28046145974,0,1,0,0,0⟩,⟨8,27525479520,1562275,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨43002368517108000,[0,0,18403984060,59677342725,28046145974,0,0,0,27525479520]⟩
private theorem floor_ok : floorOKs floorClaim floors 26 11 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨178536189836004000,[0,0,0,0,4523568203,24674008380,29961295890,18505506285,0]⟩,9,2,[0,0,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,3,4,5,6,7,9],22317023729500500⟩
private theorem block0_ok : block0.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨227749196142468000,[0,0,0,0,17311431753,31475330460,26978854680,31475330460,18222559740]⟩,9,2,[0,0,1,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,4,5,6,9],28468649517808500⟩
private theorem block1_ok : block1.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨46754249918376000,[0,0,38922951980,0,9476892656,3230758860,2769221880,9692276580,11222636040]⟩,9,2,[0,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,3,4,5,9],5844281239797000⟩
private theorem block2_ok : block2.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨271154948064000,[0,0,677210160,0,20610744,46842600,0,23421300,216955200]⟩,9,2,[0,1,2,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,9],33894368508000⟩
private theorem block3_ok : block3.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨2049252365160000,[0,59710150500,1706004300,0,311531220,283210200,0,0,2459457000]⟩,9,2,[1,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,9],256156545645000⟩
private theorem block4_ok : block4.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨78817398660000,[59710150500,0,0,32807775,19969950,0,778050,13615875,63063000]⟩,9,2,[2,2,2,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,1,2,3,9],9852174832500⟩
private theorem block5_ok : block5.ok 26 11 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim]
private theorem budgets : compatible allClaims 59710150500 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=26) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 59710150500 (p:=26) (q:=11) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact PoolBlocks.bound block5 block5_base xs ys hx hy neg sum block5_ok

#print axioms checked
end MMSConjecture.SignBlockN37P26
