import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P26

namespace MMSConjecture.SignBlockN35P26
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,25848550,0,1,0,0,0⟩,⟨1,25848550,0,1,0,0,0⟩,⟨2,25848550,0,1,0,0,0⟩,⟨3,25848550,0,1,0,0,0⟩,⟨4,1234411,0,1,0,0,0⟩,⟨5,7434415,0,1,0,0,0⟩,⟨7,210805,1480050,4,1,1,1⟩,⟨8,9566578,1562275,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨15257627585200,[25848550,25848550,25848550,25848550,1234411,7434415,0,210805,9566578]⟩
private theorem floor_ok : floorOKs floorClaim floors 26 9 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨113052968028000,[0,0,0,0,7502055,18414135,24552180,22915368,16281972]⟩,17,4,[0,1,2,3,4,5,6,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,16],[0,1,2,3,4,5,6,7,17],201880300050⟩
private theorem block0_ok : block0.ok 26 9 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨10744677543600,[0,0,0,0,17112084,0,1296370,2722377,0]⟩
private theorem group_ok : groupOK scheme groupClaim 26 9 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,block0.claim,groupClaim]
private theorem budgets : compatible allClaims 25848550 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=26) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 25848550 (p:=26) (q:=9) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P26
