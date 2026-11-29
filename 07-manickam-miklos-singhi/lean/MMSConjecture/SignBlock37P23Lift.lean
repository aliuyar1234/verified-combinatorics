import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P23

namespace MMSConjecture.SignBlockN37P23
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,769224215760,0,1,0,0,0⟩,⟨1,769224215760,0,1,0,0,0⟩,⟨2,630919776000,0,1,0,0,0⟩,⟨3,433273931280,0,1,0,0,0⟩,⟨8,769224215760,490314,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨377161402126148640,[769224215760,769224215760,630919776000,433273931280,0,0,0,0,769224215760]⟩
private theorem floor_ok : floorOKs floorClaim floors 23 14 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨2338698065626322400,[0,0,0,0,329808258600,358015543875,254588831200,255524819550,0]⟩,9,2,[0,0,1,1,2,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,1,1,2,2,3,3,4,4,5,6,7,9],292337258203290300⟩
private theorem block0_ok : block0.ok 23 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨2776449299580116160,[0,0,0,293655663180,274078618968,368357542410,340022346840,404471026960,0]⟩,9,2,[0,1,1,2,2,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,2,2,3,3,4,5,6,7,9],347056162447514520⟩
private theorem block1_ok : block1.ok 23 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨240794918007964320,[0,0,39616990060,0,47540388072,0,68808456420,0,0]⟩,9,2,[0,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,1,1,1,2,3,4,5,6,7,8,9],30099364750995540⟩
private theorem block2_ok : block2.ok 23 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨599829424772978400,[0,0,98687449700,42294621300,84589242600,42851129475,89783318900,109228369250,0]⟩,9,2,[0,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,3,4,5,6,7,9],74978678096622300⟩
private theorem block3_ok : block3.ok 23 14 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨88304491301906880,[0,0,0,0,33207707520,0,16021262400,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 23 14 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,groupClaim]
private theorem budgets : compatible allClaims 769224215760 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=23) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 769224215760 (p:=23) (q:=14) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P23
