import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P27
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨2,5,0,1,0,0,0⟩,⟨3,5,0,1,0,0,0⟩,⟨4,5,0,1,0,0,0⟩,⟨5,5,0,1,0,0,0⟩,⟨6,3,0,1,0,0,0⟩,⟨8,5,2220075,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨11100375,[0,0,5,5,5,5,3,0,5]⟩
private theorem floor_ok : floorOKs floorClaim floors 27 6 := by decide +kernel
def bundle0 : Bundle := ⟨⟨8880300,[0,0,0,0,0,0,2,5,0]⟩,[6,7,7,7],8880300,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 27 6 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 5 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=27) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 5 (p:=27) (q:=6) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN33P27
