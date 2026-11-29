import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P5
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,95004,0,1,0,0,0⟩,⟨2,50895,3624768,5,2,1,2⟩]
def floorClaim : PoolClaim := ⟨184482567360,[95004,0,50895,0,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 5 32 := by decide +kernel
def bundle0 : Bundle := ⟨⟨399241009440,[0,71169,44057,0,0,0,0,0,0]⟩,[1,1,1,2],399241009440,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 5 32 := by decide +kernel
def bundle1 : Bundle := ⟨⟨191315255040,[0,22736,0,95004,0,0,0,0,0]⟩,[1,1,3],191315255040,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 5 32 := by decide +kernel
def bundle2 : Bundle := ⟨⟨942439680,[0,84,52,0,0,95004,0,0,0]⟩,[1,1,1,2,5],471219840,2,1,2⟩
private theorem bundle2_ok : bundle2.ok 5 32 := by decide +kernel
def bundle3 : Bundle := ⟨⟨17081719200,[0,1015,0,0,95004,0,0,0,0]⟩,[1,4],17081719200,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 5 32 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim]
private theorem budgets : compatible allClaims 95004 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=5) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 95004 (p:=5) (q:=32) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok

#print axioms checked
end MMSConjecture.SignMixN37P5
