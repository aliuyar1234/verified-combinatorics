import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P24
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1545587403360,0,1,0,0,0⟩,⟨2,739620761880,0,1,0,0,0⟩,⟨3,1467554866960,0,1,0,0,0⟩,⟨4,104912017584,0,1,0,0,0⟩,⟨8,1305061197440,735471,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨959834663942394240,[1545587403360,0,739620761880,1467554866960,104912017584,0,0,0,1305061197440]⟩
private theorem floor_ok : floorOKs floorClaim floors 24 13 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨8906571230189592960,[0,0,0,0,879216754608,1465361257680,1060458804900,989761551240,0]⟩,9,2,[0,0,1,1,2,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,3,4,5,6,7,9],1113321403773699120⟩
private theorem block0_ok : block0.ok 24 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨2492780975641756800,[0,0,657911941225,0,492152309280,51265865550,445203569250,415523331300,0]⟩,9,2,[0,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,3,4,5,6,7,9],311597621955219600⟩
private theorem block1_ok : block1.ok 24 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨148655752968602880,[0,0,117702753630,0,22011943536,13757464710,5309898660,37169290620,75796200480]⟩,9,2,[0,1,2,3,3,3,4,4,4,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,4,5,9],18581969121075360⟩
private theorem block2_ok : block2.ok 24 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨279225092115889920,[0,847492630985,0,66995464900,32157823152,5742468420,33245869800,77573696200,47456849440]⟩,9,2,[1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,3,4,5,6,9],34903136514486240⟩
private theorem block3_ok : block3.ok 24 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨115001340421968000,[0,698094772375,30351946625,11037071500,15136555200,9460347000,1369260750,25559534000,117273156000]⟩,9,2,[1,2,3,3,3,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,4,9],14375167552746000⟩
private theorem block4_ok : block4.ok 24 13 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim]
private theorem budgets : compatible allClaims 1545587403360 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=24) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1545587403360 (p:=24) (q:=13) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok

#print axioms checked
end MMSConjecture.SignBlockN37P24
