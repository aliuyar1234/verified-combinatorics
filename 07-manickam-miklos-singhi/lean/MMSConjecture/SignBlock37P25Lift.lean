import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P25
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,21925688400,0,1,0,0,0⟩,⟨2,7619022895,0,1,0,0,0⟩,⟨3,20524551355,0,1,0,0,0⟩,⟨4,6633529280,0,1,0,0,0⟩,⟨8,15366292480,1081575,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨16619797789056000,[21925688400,0,7619022895,20524551355,6633529280,0,0,0,15366292480]⟩
private theorem floor_ok : floorOKs floorClaim floors 25 12 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨27557227572336000,[0,0,0,0,2135722512,4004479710,4004479710,2704780155,1311408560]⟩,18,4,[0,1,2,3,4,5,6,7,8,9,10,11,11,12,12,13,13,14,14,15,15,16,16,17,17],[0,1,2,3,4,5,6,7,8,9,10,18],40525334665200⟩
private theorem block0_ok : block0.ok 25 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨100388927835504000,[0,0,0,0,6012033048,16103659950,13956505290,10877033475,0]⟩,9,2,[0,0,1,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,4,5,6,7,9],12548615979438000⟩
private theorem block1_ok : block1.ok 25 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨3263186879568000,[0,0,0,447846245,325706360,348971100,348971100,565700520,377133680]⟩,9,2,[0,1,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,1,1,2,2,3,4,5,6,9],407898359946000⟩
private theorem block2_ok : block2.ok 25 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨31726461423888000,[0,0,14306665505,0,6333385520,1357154040,3392885100,6875056650,3666696880]⟩,9,2,[0,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,3,4,5,6,9],3965807677986000⟩
private theorem block3_ok : block3.ok 25 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨3473029042560000,[0,21925688400,0,953290800,485311680,111423600,222847200,903117600,1204156800]⟩,9,2,[1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,6,7,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,3,4,5,9],434128630320000⟩
private theorem block4_ok : block4.ok 25 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim]
private theorem budgets : compatible allClaims 21925688400 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=25) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 21925688400 (p:=25) (q:=12) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P25
