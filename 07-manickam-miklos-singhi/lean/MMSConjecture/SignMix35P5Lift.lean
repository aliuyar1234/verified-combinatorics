import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P5
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,491400,0,1,0,0,0⟩,⟨2,214380,2375100,5,2,1,2⟩,⟨3,491400,855036,5,3,1,3⟩]
def floorClaim : PoolClaim := ⟨929338628400,[491400,0,214380,491400,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 5 30 := by decide +kernel
def bundle0 : Bundle := ⟨⟨1644875505000,[0,484785,277020,0,0,0,0,0,0]⟩,[1,1,1,2],1644875505000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 5 30 := by decide +kernel
def bundle1 : Bundle := ⟨⟨65339001000,[0,6419,0,0,476840,0,0,0,0]⟩,[1,4],65339001000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 5 30 := by decide +kernel
def bundle2 : Bundle := ⟨⟨3990168000,[0,196,0,0,14560,491400,0,0,0]⟩,[1,1,4,4,5,5],997542000,4,1,4⟩
private theorem bundle2_ok : bundle2.ok 5 30 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 491400 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=5) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 491400 (p:=5) (q:=30) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN35P5
