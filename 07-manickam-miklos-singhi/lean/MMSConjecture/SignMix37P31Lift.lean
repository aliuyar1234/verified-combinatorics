import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P31
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨2,14,0,1,0,0,0⟩,⟨3,14,0,1,0,0,0⟩,⟨4,14,0,1,0,0,0⟩,⟨5,14,0,1,0,0,0⟩,⟨6,9,0,1,0,0,0⟩,⟨8,14,7888725,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨110442150,[0,0,14,14,14,14,9,0,14]⟩
private theorem floor_ok : floorOKs floorClaim floors 31 6 := by decide +kernel
def bundle0 : Bundle := ⟨⟨55221075,[0,0,0,0,0,0,5,14,0]⟩,[6,7,7,7,7],55221075,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 31 6 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 14 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=31) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 14 (p:=31) (q:=6) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN37P31
