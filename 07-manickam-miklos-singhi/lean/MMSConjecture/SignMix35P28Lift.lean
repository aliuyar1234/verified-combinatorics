import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P28
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨1,63,0,1,0,0,0⟩,⟨2,63,0,1,0,0,0⟩,⟨3,63,0,1,0,0,0⟩,⟨4,63,0,1,0,0,0⟩,⟨5,63,0,1,0,0,0⟩,⟨6,19,0,1,0,0,0⟩,⟨8,63,3108105,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨195810615,[0,63,63,63,63,63,19,0,63]⟩
private theorem floor_ok : floorOKs floorClaim floors 28 7 := by decide +kernel
def bundle0 : Bundle := ⟨⟨174053880,[0,0,0,0,0,0,44,63,0]⟩,[6,6,7,7,7],174053880,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 28 7 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 63 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=28) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 63 (p:=28) (q:=7) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN35P28
