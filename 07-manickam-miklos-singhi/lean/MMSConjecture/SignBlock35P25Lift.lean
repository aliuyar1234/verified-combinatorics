import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P25

namespace MMSConjecture.SignBlockN35P25
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,992645500,0,1,0,0,0⟩,⟨1,992645500,0,1,0,0,0⟩,⟨2,992645500,0,1,0,0,0⟩,⟨3,992645500,0,1,0,0,0⟩,⟨4,685879195,0,1,0,0,0⟩,⟨8,574056000,1081575,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨620884618200000,[992645500,992645500,992645500,992645500,685879195,0,0,0,574056000]⟩
private theorem floor_ok : floorOKs floorClaim floors 25 10 := by decide +kernel
def bundle0 : Bundle := ⟨⟨414668673342000,[0,0,0,0,0,65039945,52031956,172527012,0]⟩,[5,6,7,7],414668673342000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 25 10 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨3621887507700000,[0,0,0,0,306766305,681702900,818043480,678114990,418589500]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,17],6467656263750⟩
private theorem block0_ok : block0.ok 25 10 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨682610814886000,[0,0,0,0,0,245902655,122570064,142003498,0]⟩
private theorem group_ok : groupOK scheme groupClaim 25 10 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,groupClaim]
private theorem budgets : compatible allClaims 992645500 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=25) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 992645500 (p:=25) (q:=10) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P25
