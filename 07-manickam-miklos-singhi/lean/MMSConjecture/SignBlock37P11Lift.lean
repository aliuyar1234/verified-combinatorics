import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P11
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,89191502400,0,1,0,0,0⟩,⟨1,9097200,0,1,0,0,0⟩,⟨8,132980848000,165,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨21941839920000,[89191502400,9097200,0,0,0,0,0,0,132980848000]⟩
private theorem floor_ok : floorOKs floorClaim floors 11 26 := by decide +kernel
def bundle0 : Bundle := ⟨⟨1140975675840000,[0,315369600,90105600,0,0,0,0,132980848000,0]⟩,[1,1,2,7],1140975675840000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 11 26 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨5882172845120000,[387587200,602521920,726851840,736415680,725895456,604912880,0,0,0]⟩,18,4,[8,9,10,11,12,13,14,15,16,17,17],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,9,10,11,12,13,14,15,16,18],8650254184000⟩
private theorem block0_ok : block0.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨443363207503216000,[0,38295973450,56896874840,76591946900,33700456636,0,0,0,0]⟩,9,2,[1,2,3,4,5,6,6,7,7,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,8,8,9],55420400937902000⟩
private theorem block1_ok : block1.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨52323435340176000,[0,5423391540,8264215680,4218193420,7954307592,5444912935,0,0,0]⟩,9,2,[1,2,3,4,5,6,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,8,9],6540429417522000⟩
private theorem block2_ok : block2.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨64905975193488000,[0,7848852690,13455176040,0,1644521516,47279993585,0,0,0]⟩,9,2,[1,2,3,4,5,6,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,9],8113246899186000⟩
private theorem block3_ok : block3.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨382707262217280000,[30620990400,52890801600,37779144000,44075668000,48483234800,79651028600,0,0,0]⟩,9,2,[2,3,4,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,8,9],47838407777160000⟩
private theorem block4_ok : block4.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨159736594617600000,[12780768000,27594840000,15768480000,7358624000,40472432000,0,132980848000,0,0]⟩,9,2,[2,3,4,5,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,8,9],19967074327200000⟩
private theorem block5_ok : block5.ok 11 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim]
private theorem budgets : compatible allClaims 132980848000 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=11) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 132980848000 (p:=11) (q:=26) (by decide) budgets _ w ht hc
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
  · exact PoolBlocks.bound block5 block5_base xs ys hx hy neg sum block5_ok

#print axioms checked
end MMSConjecture.SignBlockN37P11
