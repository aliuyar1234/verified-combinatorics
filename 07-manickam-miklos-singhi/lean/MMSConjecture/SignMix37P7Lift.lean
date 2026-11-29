import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P7
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,19950840,0,1,0,0,0⟩,⟨4,8782592,548100,7,4,1,4⟩,⟨6,19950840,2610,7,6,1,6⟩]
def floorClaim : PoolClaim := ⟨4865810367600,[19950840,0,0,0,8782592,0,19950840,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 7 30 := by decide +kernel
def bundle0 : Bundle := ⟨⟨10712304275400,[0,2255127,0,0,11168248,0,0,0,0]⟩,[1,1,1,4],10712304275400,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 7 30 := by decide +kernel
def bundle1 : Bundle := ⟨⟨1701008618400,[0,238728,0,0,0,19950840,0,0,0]⟩,[1,1,5],1701008618400,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 7 30 := by decide +kernel
def bundle2 : Bundle := ⟨⟨99509004176400,[0,13965588,7980336,19950840,0,0,0,0,0]⟩,[1,1,2,3],99509004176400,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 7 30 := by decide +kernel
def bundle3 : Bundle := ⟨⟨49753903563000,[0,3491355,11970360,0,0,0,0,0,0]⟩,[1,2,2,2],49753903563000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 7 30 := by decide +kernel
def bundle4 : Bundle := ⟨⟨1197050400,[0,42,144,0,0,0,0,19950840,0]⟩,[1,2,2,2,7],598525200,2,1,2⟩
private theorem bundle4_ok : bundle4.ok 7 30 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim]
private theorem budgets : compatible allClaims 19950840 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=7) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 19950840 (p:=7) (q:=30) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok

#print axioms checked
end MMSConjecture.SignMixN37P7
