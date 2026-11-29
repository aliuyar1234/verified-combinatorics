import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P28
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨3,1,0,1,0,0,0⟩,⟨4,1,0,1,0,0,0⟩,⟨5,1,0,1,0,0,0⟩,⟨6,1,0,1,0,0,0⟩,⟨7,1,1480050,4,1,1,1⟩,⟨8,1,3108105,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨4588155,[0,0,0,1,1,1,1,1,1]⟩
private theorem floor_ok : floorOKs floorClaim floors 28 5 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim]
private theorem budgets : compatible allClaims 1 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=28) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1 (p:=28) (q:=5) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok

#print axioms checked
end MMSConjecture.SignMixN33P28
