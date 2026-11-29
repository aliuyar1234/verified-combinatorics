import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P28
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,11858,0,1,0,0,0⟩,⟨1,11858,0,1,0,0,0⟩,⟨2,11858,0,1,0,0,0⟩,⟨3,11858,0,1,0,0,0⟩,⟨4,11858,0,1,0,0,0⟩,⟨5,8063,0,1,0,0,0⟩,⟨8,11858,3108105,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨36855909090,[11858,11858,11858,11858,11858,8063,0,0,11858]⟩
private theorem floor_ok : floorOKs floorClaim floors 28 9 := by decide +kernel
def bundle0 : Bundle := ⟨⟨32374021680,[0,0,0,0,0,0,9548,3038,0]⟩,[6,6,6,6,7],32374021680,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 28 9 := by decide +kernel
def bundle1 : Bundle := ⟨⟨31329698400,[0,0,0,0,0,3795,2310,8820,0]⟩,[5,6,7,7,7],31329698400,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 28 9 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim]
private theorem budgets : compatible allClaims 11858 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=28) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 11858 (p:=28) (q:=9) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok

#print axioms checked
end MMSConjecture.SignMixN37P28
