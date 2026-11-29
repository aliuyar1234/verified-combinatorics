import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P7
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,48357120,0,1,0,0,0⟩]
def floorClaim : PoolClaim := ⟨0,[48357120,0,0,0,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 7 26 := by decide +kernel
def bundle0 : Bundle := ⟨⟨73948724850000,[0,48179250,0,0,141325800,0,0,0,0]⟩,[1,1,1,4],73948724850000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 7 26 := by decide +kernel
def bundle1 : Bundle := ⟨⟨321516195000,[0,69825,0,0,0,0,141325800,0,0]⟩,[1,1,6,6],160758097500,2,1,2⟩
private theorem bundle1_ok : bundle1.ok 7 26 := by decide +kernel
def bundle2 : Bundle := ⟨⟨180131744793000,[0,78239910,37257100,78239910,0,0,0,0,0]⟩,[1,1,2,3],180131744793000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 7 26 := by decide +kernel
def bundle3 : Bundle := ⟨⟨145242644547000,[92968680,0,60081800,63085890,0,0,0,0,0]⟩,[0,2,2,3],145242644547000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 7 26 := by decide +kernel
def bundle4 : Bundle := ⟨⟨7716388680000,[0,0,1596000,0,0,141325800,0,0,0]⟩,[2,5],7716388680000,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 7 26 := by decide +kernel
def bundle5 : Bundle := ⟨⟨68313923878200,[0,14836017,42388620,0,0,0,0,0,0]⟩,[1,2,2,2],68313923878200,1,1,1⟩
private theorem bundle5_ok : bundle5.ok 7 26 := by decide +kernel
def bundle6 : Bundle := ⟨⟨7348941600,[0,798,2280,0,0,0,0,141325800,0]⟩,[1,2,2,2,7],3674470800,2,1,2⟩
private theorem bundle6_ok : bundle6.ok 7 26 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim,bundle6.claim]
private theorem budgets : compatible allClaims 141325800 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=7) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 141325800 (p:=7) (q:=26) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact bundle_bound bundle5 xs ys hx hy pos neg sum bundle5_ok
  · exact bundle_bound bundle6 xs ys hx hy pos neg sum bundle6_ok

#print axioms checked
end MMSConjecture.SignMixN33P7
