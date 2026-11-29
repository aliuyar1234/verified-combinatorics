import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P22

namespace MMSConjecture.SignBlockN37P22
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,118594876400,0,1,0,0,0⟩,⟨1,118594876400,0,1,0,0,0⟩,⟨2,110221889520,0,1,0,0,0⟩,⟨3,13266120340,0,1,0,0,0⟩,⟨8,118594876400,319770,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨37923083626428000,[118594876400,118594876400,110221889520,13266120340,0,0,0,0,118594876400]⟩
private theorem floor_ok : floorOKs floorClaim floors 22 15 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨148192652210803200,[0,0,0,0,27827933760,18551955840,16551254720,14482347880,0]⟩,9,2,[0,0,1,1,2,2,3,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,3,4,4,5,5,6,7,9],18524081526350400⟩
private theorem block0_ok : block0.ok 22 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨166630335106435200,[0,0,0,13511677860,16688107392,26075167800,26586445600,0,0]⟩,9,2,[0,1,1,2,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,2,2,3,3,4,5,6,7,8,9],20828791888304400⟩
private theorem block1_ok : block1.ok 22 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨509659428098620800,[0,0,0,55102843920,57422963664,69120234040,56922545680,74710841205,0]⟩,9,2,[0,1,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,2,2,3,3,4,4,5,6,7,9],63707428512327600⟩
private theorem block2_ok : block2.ok 22 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨77443765169971200,[0,0,8372986880,4186493440,11634044928,4847518720,18534630400,0,0]⟩,9,2,[0,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,3,4,5,6,7,8,9],9680470646246400⟩
private theorem block3_ok : block3.ok 22 15 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨50142813614493600,[0,0,0,32527740840,5021826656,0,0,29401687315,0]⟩
private theorem group_ok : groupOK scheme groupClaim 22 15 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,groupClaim]
private theorem budgets : compatible allClaims 118594876400 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=22) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 118594876400 (p:=22) (q:=15) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN37P22
