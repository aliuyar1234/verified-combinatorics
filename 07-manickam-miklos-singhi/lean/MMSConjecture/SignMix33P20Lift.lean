import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P20

namespace MMSConjecture.SignMixN33P20
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,40930560,0,1,0,0,0⟩,⟨1,40930560,0,1,0,0,0⟩,⟨2,40930560,0,1,0,0,0⟩,⟨3,6262460,0,1,0,0,0⟩,⟨5,37214235,1108536,4,1,1,1⟩,⟨8,40930560,125970,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨46409341853160,[40930560,40930560,40930560,6262460,0,37214235,0,0,40930560]⟩
private theorem floor_ok : floorOKs floorClaim floors 20 13 := by decide +kernel
def bundle0 : Bundle := ⟨⟨61872271718400,[0,0,0,0,35721216,0,40930560,0,0]⟩,[4,4,6,6],61872271718400,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 20 13 := by decide +kernel
def bundle1 : Bundle := ⟨⟨6792970041000,[0,0,0,9259900,0,0,0,13481325,0]⟩,[3,3,7,7],6792970041000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 20 13 := by decide +kernel
def bundle2 : Bundle := ⟨⟨9023039625600,[0,0,0,0,5209344,2034900,0,8953560,0]⟩,[4,4,5,7],9023039625600,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 20 13 := by decide +kernel
def groupClaim : PoolClaim := ⟨13668747721200,[0,0,0,25408200,0,1681425,0,18495675,0]⟩
private theorem group_ok : groupOK scheme groupClaim 20 13 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,groupClaim]
private theorem budgets : compatible allClaims 40930560 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=20) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 40930560 (p:=20) (q:=13) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN33P20
