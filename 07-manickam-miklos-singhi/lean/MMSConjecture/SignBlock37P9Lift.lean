import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P9
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,4610452869120,0,1,0,0,0⟩]
def floorClaim : PoolClaim := ⟨0,[4610452869120,0,0,0,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 9 28 := by decide +kernel
def bundle0 : Bundle := ⟨⟨247184358220800,[0,34793920,0,0,0,0,0,122611288800,13732464345600]⟩,[1,1,1,7,8],123592179110400,2,1,2⟩
private theorem bundle0_ok : bundle0.ok 9 28 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨60230410295799744000,[5984536521600,6981959275200,6955242594300,7134838060350,8411598555360,7510355853000,0,0,0]⟩,18,4,[10,11,12,13,14,15,16,17,17],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,11,12,13,14,15,16,18],88574132787940800⟩
private theorem block0_ok : block0.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨401965182466848000,[94143218400,36611251600,37395778420,43391804830,70114282656,158960077100,390955865300,1759301393850,0]⟩,18,4,[12,13,14,15,15,16,16,17,17],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,13,14,18],591125268333600⟩
private theorem block1_ok : block1.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤18)
def block2 : PoolBlocks.Plan := ⟨⟨40631948448400108800,[1634112604320,4766161762600,5242777938860,6152239418050,1968716613776,0,0,0,0]⟩,9,2,[2,3,4,5,6,7,7,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,8,8,9],5078993556050013600⟩
private theorem block2_ok : block2.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨7952371060464230400,[319823938560,1119383784960,1099394788800,240819810880,2311870184448,0,0,0,0]⟩,9,2,[2,3,4,5,6,7,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,9],994046382558028800⟩
private theorem block3_ok : block3.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨1932756330247142400,[233191486080,340070917200,178132385200,0,280940218944,2926460614000,0,0,0]⟩,9,2,[3,4,5,6,7,8,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,9],241594541280892800⟩
private theorem block4_ok : block4.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨3388956618131884800,[817770784320,477032957520,218640105530,153940482465,656812725184,3078809649300,13341508480300,0,0]⟩,9,2,[4,5,6,7,7,8,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,5,5,5,6,6,6,7,7,9],423619577266485600⟩
private theorem block5_ok : block5.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def block6 : PoolBlocks.Plan := ⟨⟨95562848610028800,[38432923200,11209602600,880754490,7234769025,32411765232,57878152200,0,11850551662950,0]⟩,9,2,[5,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,6,6,6,7,9],11945356076253600⟩
private theorem block6_ok : block6.ok 9 28 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block6_base : MMSHolds block6.groups block6.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,block6.claim]
private theorem budgets : compatible allClaims 13732464345600 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=9) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 13732464345600 (p:=9) (q:=28) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact PoolBlocks.bound block4 block4_base xs ys hx hy neg sum block4_ok
  · exact PoolBlocks.bound block5 block5_base xs ys hx hy neg sum block5_ok
  · exact PoolBlocks.bound block6 block6_base xs ys hx hy neg sum block6_ok

#print axioms checked
end MMSConjecture.SignBlockN37P9
