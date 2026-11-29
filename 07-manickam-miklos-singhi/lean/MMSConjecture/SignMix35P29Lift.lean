import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P29
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨2,1,0,1,0,0,0⟩,⟨3,1,0,1,0,0,0⟩,⟨4,1,0,1,0,0,0⟩,⟨5,1,0,1,0,0,0⟩,⟨6,1,0,1,0,0,0⟩,⟨7,1,1872936,5,1,1,1⟩,⟨8,1,4292145,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨6165081,[0,0,1,1,1,1,1,1,1]⟩
private theorem floor_ok : floorOKs floorClaim floors 29 6 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim]
private theorem budgets : compatible allClaims 1 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=29) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1 (p:=29) (q:=6) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok

#print axioms checked
end MMSConjecture.SignMixN35P29
