import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN35P9
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,100707523840,0,1,0,0,0⟩,⟨1,247912,0,1,0,0,0⟩,⟨8,163076513600,9,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1467688622400,[100707523840,247912,0,0,0,0,0,0,163076513600]⟩
private theorem floor_ok : floorOKs floorClaim floors 9 26 := by decide +kernel
def bundle0 : Bundle := ⟨⟨4451988821280000,[0,2255999200,0,0,0,0,163076513600,0,0]⟩,[1,1,1,6],4451988821280000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 9 26 := by decide +kernel
def bundle1 : Bundle := ⟨⟨152639616729600,[0,51565696,0,0,0,0,0,163076513600,0]⟩,[1,1,7],152639616729600,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 9 26 := by decide +kernel
def bundle2 : Bundle := ⟨⟨91173088084478400,[0,30800678384,0,16500363420,48401066032,0,0,0,0]⟩,[1,1,3,4],91173088084478400,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 9 26 := by decide +kernel
def bundle3 : Bundle := ⟨⟨46214829731070000,[0,15612590700,5575925250,0,0,141070908825,0,0,0]⟩,[1,1,2,5],46214829731070000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 9 26 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨571879867438880000,[45756978400,86938258960,124197512800,124197512800,68308632040,0,0,0,0]⟩,17,4,[8,9,10,11,12,13,14,15,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,9,10,11,12,13,14,15,16,17],1021214048998000⟩
private theorem block0_ok : block0.ok 9 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨115344577988640000,[16612011360,20457384360,20874882000,21135818025,24493194880,22005604775,0,0,0]⟩,17,4,[9,10,11,12,13,14,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,10,11,12,13,14,15,17],205972460694000⟩
private theorem block1_ok : block1.ok 9 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨48070562417077200,[0,6959788388,12428193550,1242819355,21873620648,0,0,0,0]⟩,8,2,[1,2,3,4,5,6,7,7,7],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,8,8,8],6867223202439600⟩
private theorem block2_ok : block2.ok 9 26 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,block0.claim,block1.claim,block2.claim]
private theorem budgets : compatible allClaims 163076513600 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=9) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 163076513600 (p:=9) (q:=26) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok

#print axioms checked
end MMSConjecture.SignBlockN35P9
