import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P18

namespace MMSConjecture.SignBlockN37P18
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,526176085344000,0,1,0,0,0⟩,⟨1,253856883280000,0,1,0,0,0⟩,⟨8,526176085344000,43758,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨23024413142482752000,[526176085344000,253856883280000,0,0,0,0,0,0,526176085344000]⟩
private theorem floor_ok : floorOKs floorClaim floors 18 19 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨2604882582129071462400,[0,50682830298240,185482122646080,310059667706880,354630744939744,354353905950720,242553544998720,76024245447360,0]⟩,18,4,[3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16,17,17],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,18],3830709679601575680⟩
private theorem block0_ok : block0.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨61584596883384382080,[0,0,1854423306060,9735722356815,9735722356815,1854423306060,14550090555240,0,0]⟩,9,2,[0,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,3,3,4,4,5,5,6,6,7,7,9],7698074610423047760⟩
private theorem block1_ok : block1.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨1123203740222599176960,[0,0,101465072375160,177563876656530,106538325993918,118375917771020,176913459525920,232198915627770,0]⟩,9,2,[0,1,2,3,3,4,4,5,5,6,6,7,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,4,4,5,5,6,6,7,9],140400467527824897120⟩
private theorem block2_ok : block2.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨12379209700191384960,[0,3412190760860,1118281005660,1304661173270,1174195055943,1491041340880,2924734937880,0,0]⟩,9,2,[1,2,3,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,4,4,5,6,7,8,9],1547401212523923120⟩
private theorem block3_ok : block3.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨131084835428277319680,[0,54198104140320,11841602585280,8634501885100,20722804524240,0,51617242038400,0,0]⟩,9,2,[1,2,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,7,8,9],16385604428534664960⟩
private theorem block4_ok : block4.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨238826204259007921920,[0,98744659880580,28765951337760,18877655565405,25170207420540,21574463503320,37617013287840,148116989820870,0]⟩,9,2,[1,2,3,4,4,5,5,5,6,6,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,6,7,9],29853275532375990240⟩
private theorem block5_ok : block5.ok 18 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨197364002339387520000,[0,65281416984000,195648632088000,0,8204085052800,28526333472000,0,69835934448000,0]⟩
private theorem group_ok : groupOK scheme groupClaim 18 19 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 526176085344000 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=18) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 526176085344000 (p:=18) (q:=19) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P18
