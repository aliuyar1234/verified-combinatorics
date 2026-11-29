import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock37P13

namespace MMSConjecture.SignBlockN37P13
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,2204682480,0,1,0,0,0⟩,⟨1,3153150,0,1,0,0,0⟩,⟨8,2204682480,1287,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨2837426351760,[2204682480,3153150,0,0,0,0,0,0,2204682480]⟩
private theorem floor_ok : floorOKs floorClaim floors 13 24 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨3534580967037120,[0,0,420844050,726912450,348917976,0,0,0,0]⟩,9,2,[0,1,2,3,4,5,5,6,6,7,7,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,7,8,8,9],441822620879640⟩
private theorem block0_ok : block0.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_pairs (by decide : 6≤9)
def block1 : PoolBlocks.Plan := ⟨⟨888364585075968,[0,0,222123132,63944538,0,298407844,234463306,0,0]⟩,9,2,[0,1,2,3,4,5,6,7,7,8,8,8,8],[0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,9],111045573134496⟩
private theorem block1_ok : block1.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_pairs (by decide : 6≤9)
def block2 : PoolBlocks.Plan := ⟨⟨6218502206716800,[0,691044200,666364050,831272325,716173080,895216350,0,0,0]⟩,9,2,[1,2,3,4,5,5,6,6,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6,7,7,8,9],777312775839600⟩
private theorem block2_ok : block2.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨3902569181102592,[0,542101560,511124328,280907172,642073536,374542896,1029992964,0,0]⟩,9,2,[1,2,3,4,5,6,6,7,7,7,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,8,9],487821147637824⟩
private theorem block3_ok : block3.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def block4 : PoolBlocks.Plan := ⟨⟨1781224706701440,[0,247427950,254497320,183160950,58611504,427375550,940226210,0,0]⟩,9,2,[1,2,3,4,5,6,6,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,9],222653088337680⟩
private theorem block4_ok : block4.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block4_base : MMSHolds block4.groups block4.take := mms_pairs (by decide : 6≤9)
def block5 : PoolBlocks.Plan := ⟨⟨726381146050560,[0,121080960,129729600,7469280,83655936,209139840,0,2204682480,0]⟩,9,2,[1,2,3,4,5,6,7,7,7,8,8,8,8],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,9],90797643256320⟩
private theorem block5_ok : block5.ok 13 24 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block5_base : MMSHolds block5.groups block5.take := mms_pairs (by decide : 6≤9)
def groupClaim : PoolClaim := ⟨1349523625610160,[0,599874660,0,111015765,355250448,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 13 24 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,block1.claim,block2.claim,block3.claim,block4.claim,block5.claim,groupClaim]
private theorem budgets : compatible allClaims 2204682480 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=13) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 2204682480 (p:=13) (q:=24) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN37P13
