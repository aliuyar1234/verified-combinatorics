import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P19

namespace MMSConjecture.SignBlockN37P19
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,16508331548800,0,1,0,0,0⟩,⟨1,4139321132800,0,1,0,0,0⟩,⟨2,1767584261600,0,1,0,0,0⟩,⟨8,16508331548800,75582,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1247732715121401600,[16508331548800,4139321132800,1767584261600,0,0,0,0,0,16508331548800]⟩
private theorem floor_ok : floorOKs floorClaim floors 19 18 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨55035855088937049600,[0,0,1988674652640,5956275552760,8093125963832,7983943826040,4601247235520,1160060214040,0]⟩,18,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16,17,17],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18],80935081013142720⟩
private theorem block0_ok : block0.ok 19 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨23414627848644264960,[0,0,2765991601440,3172755072240,2220928550568,2776160688210,2820226730880,6453980403360,0]⟩,9,2,[0,1,2,3,3,4,4,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,4,4,5,5,6,7,9],2926828481080533120⟩
private theorem block1_ok : block1.ok 19 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨4880038520885149440,[0,0,1152966910320,0,1028627341560,0,1469467630800,0,0]⟩,9,2,[0,1,2,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,7,8,9],610004815110643680⟩
private theorem block2_ok : block2.ok 19 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨21511945509666393600,[0,0,5082451960800,1295526970400,2720606637840,1983775673425,2591053940800,8894290931400,0]⟩,9,2,[0,1,2,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,6,7,9],2688993188708299200⟩
private theorem block3_ok : block3.ok 19 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨19050027193900684800,[0,0,3750662162000,860446025400,2007707392600,3764451361125,1720892050800,0,0]⟩,9,2,[1,1,2,2,3,3,4,4,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9],2381253399237585600⟩
private theorem block4_ok : block4.ok 19 18 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨12666042226131840000,[0,12369010416000,0,5223327928000,437335662400,0,3305443960000,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 19 18 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,groupClaim]
private theorem budgets : compatible allClaims 16508331548800 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=19) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 16508331548800 (p:=19) (q:=18) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P19
