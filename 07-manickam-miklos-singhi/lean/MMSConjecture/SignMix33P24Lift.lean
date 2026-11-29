import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P24
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,196,0,1,0,0,0⟩,⟨1,196,0,1,0,0,0⟩,⟨2,196,0,1,0,0,0⟩,⟨3,196,0,1,0,0,0⟩,⟨4,196,0,1,0,0,0⟩,⟨5,25,0,1,0,0,0⟩,⟨6,196,1211364,4,1,1,1⟩,⟨8,196,735471,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨381579660,[196,196,196,196,196,25,196,0,196]⟩
private theorem floor_ok : floorOKs floorClaim floors 24 9 := by decide +kernel
def bundle0 : Bundle := ⟨⟨305263728,[0,0,0,0,0,171,0,196,0]⟩,[5,5,7,7],305263728,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 24 9 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 196 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=24) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 196 (p:=24) (q:=9) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN33P24
