import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix35P24

namespace MMSConjecture.SignMixN35P24
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,25236750,0,1,0,0,0⟩,⟨1,25236750,0,1,0,0,0⟩,⟨2,25236750,0,1,0,0,0⟩,⟨3,25236750,0,1,0,0,0⟩,⟨4,1689670,0,1,0,0,0⟩,⟨6,3153270,1850695,4,1,1,1⟩,⟨8,25236750,735471,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨24396638781900,[25236750,25236750,25236750,25236750,1689670,0,3153270,0,25236750]⟩
private theorem floor_ok : floorOKs floorClaim floors 24 11 := by decide +kernel
def bundle0 : Bundle := ⟨⟨37718755697700,[0,0,0,0,0,10756565,0,19814725,0]⟩,[5,5,7,7],37718755697700,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 24 11 := by decide +kernel
def groupClaim : PoolClaim := ⟨73648629608400,[0,0,0,0,23547080,14480185,22083480,5422025,0]⟩
private theorem group_ok : groupOK scheme groupClaim 24 11 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,groupClaim]
private theorem budgets : compatible allClaims 25236750 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=24) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 25236750 (p:=24) (q:=11) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN35P24
