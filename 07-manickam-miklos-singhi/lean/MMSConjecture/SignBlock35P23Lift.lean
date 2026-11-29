import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P23

namespace MMSConjecture.SignBlockN35P23
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,85601808646200,0,1,0,0,0⟩,⟨1,85601808646200,0,1,0,0,0⟩,⟨2,85601808646200,0,1,0,0,0⟩,⟨3,85601808646200,0,1,0,0,0⟩,⟨7,15453318538350,882566,10,3,1,3⟩,⟨8,67430219246775,490314,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨46700554048880643450,[85601808646200,85601808646200,85601808646200,85601808646200,0,0,0,15453318538350,67430219246775]⟩
private theorem floor_ok : floorOKs floorClaim floors 23 12 := by decide +kernel
def bundle0 : Bundle := ⟨⟨22378643825808501000,[0,0,0,0,0,6046010775900,3358894875500,7606908982750,0]⟩,[5,5,6,7],22378643825808501000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 23 12 := by decide +kernel
def bundle1 : Bundle := ⟨⟨1776560324362500600,[0,0,0,0,0,119992781385,133325312650,1509713099125,0]⟩,[5,6,7,7,7,7,7],888280162181250300,2,1,2⟩
private theorem bundle1_ok : bundle1.ok 23 12 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨332631961565480992800,[0,0,0,0,44719416198204,79435805088915,73551671378625,44419440754150,18171589399425]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,11,12,12,13,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,17],593985645652644630⟩
private theorem block0_ok : block0.ok 23 12 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨57017139657503221350,[0,0,0,0,40882392447996,0,8557917079425,16612427271825,0]⟩
private theorem group_ok : groupOK scheme groupClaim 23 12 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,block0.claim,groupClaim]
private theorem budgets : compatible allClaims 85601808646200 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=23) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 85601808646200 (p:=23) (q:=12) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P23
