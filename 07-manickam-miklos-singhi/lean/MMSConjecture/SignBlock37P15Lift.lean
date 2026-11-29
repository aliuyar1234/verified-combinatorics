import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P15

namespace MMSConjecture.SignBlockN37P15
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,178652770296000,0,1,0,0,0⟩,⟨1,3145782139500,0,1,0,0,0⟩,⟨8,178652770296000,6435,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1149630576854760000,[178652770296000,3145782139500,0,0,0,0,0,0,178652770296000]⟩
private theorem floor_ok : floorOKs floorClaim floors 15 22 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨384337011113761305600,[0,3314109478680,22725322139520,64388412728640,77266095274368,0,0,0,0]⟩,18,4,[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],565201486932001920⟩
private theorem block0_ok : block0.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨54335743226263699200,[0,0,8669455537600,8502735238800,2040656457312,7343271342600,17623851222240,0,0]⟩,9,2,[0,1,2,3,4,5,5,6,6,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,7,9],6791967903282962400⟩
private theorem block1_ok : block1.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨116416243219099824000,[0,0,27861920658000,7286963864400,8744356637280,22026504408300,12586573947600,102790353905400,0]⟩,9,2,[0,1,2,3,4,5,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,9],14552030402387478000⟩
private theorem block2_ok : block2.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨632833798024552924800,[0,92766939620355,60582491180640,72621319556280,71300931927984,102630129290280,68420086193520,0,0]⟩,9,2,[1,2,3,4,4,5,5,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,8,9],79104224753069115600⟩
private theorem block3_ok : block3.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨142076900398863830400,[0,20827015374165,15868202189840,17786336520480,12450435564336,11520695246220,61443707979840,0,0]⟩,9,2,[1,2,3,4,4,5,5,6,6,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,7,9],17759612549857978800⟩
private theorem block4_ok : block4.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨85918738307337936000,[0,16793073597300,10966905206400,8067002387400,6453601909920,13933913214600,18578550952800,75862416390600,0]⟩,9,2,[1,2,3,4,5,5,6,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,9],10739842288417242000⟩
private theorem block5_ok : block5.ok 15 22 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨74268092677779000000,[0,41805850086000,31978473384000,0,396692524800,21198256794000,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 15 22 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 178652770296000 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=15) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 178652770296000 (p:=15) (q:=22) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact PoolBlocks.bound block5 block5_base xs ys hx hy neg sum block5_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN37P15
