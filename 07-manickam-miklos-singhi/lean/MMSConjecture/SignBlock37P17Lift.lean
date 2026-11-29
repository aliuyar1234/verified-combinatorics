import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P17

namespace MMSConjecture.SignBlockN37P17
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,51524753280,0,1,0,0,0⟩,⟨1,8554225680,0,1,0,0,0⟩,⟨8,51524753280,24310,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1252566752236800,[51524753280,8554225680,0,0,0,0,0,0,51524753280]⟩
private theorem floor_ok : floorOKs floorClaim floors 17 20 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨36447381325555200,[0,0,2592835245,5185670490,4741184448,5166675360,1937503260,0,0]⟩,9,2,[0,1,2,3,3,4,4,5,5,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,4,4,5,5,6,6,7,8,9],4555922665694400⟩
private theorem block0_ok : block0.ok 17 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨26684980113792000,[0,0,3796692900,2531128600,3760533920,2837089200,4255633800,0,0]⟩,9,2,[0,1,2,3,4,4,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,7,8,9],3335622514224000⟩
private theorem block1_ok : block1.ok 17 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨79073275843161600,[0,0,11250409170,11250409170,6000218224,9808049020,12610348740,25411763370,0]⟩,9,2,[0,1,2,3,4,4,5,5,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,9],9884159480395200⟩
private theorem block2_ok : block2.ok 17 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨77880123960038400,[0,0,12927424510,923387465,17729039328,9660053480,0,0,0]⟩,9,2,[1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,9],9735015495004800⟩
private theorem block3_ok : block3.ok 17 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨128005166966476800,[0,12141569440,15176961800,10623873260,16651295232,22682052800,6804615840,0,0]⟩,9,2,[1,2,2,3,3,4,4,5,5,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9],16000645870809600⟩
private theorem block4_ok : block4.ok 17 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨80768657499129600,[0,30828958160,5780429655,21010284295,2642482128,1370833420,25916651640,26112989910,0]⟩
private theorem group_ok : groupOK scheme groupClaim 17 20 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,groupClaim]
private theorem budgets : compatible allClaims 51524753280 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=17) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 51524753280 (p:=17) (q:=20) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P17
