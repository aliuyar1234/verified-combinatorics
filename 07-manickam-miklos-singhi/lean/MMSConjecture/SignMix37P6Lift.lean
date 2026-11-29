import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P6
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,101790,0,1,0,0,0⟩,⟨3,54535,1699110,2,1,1,1⟩,⟨4,101790,314650,3,2,1,2⟩,⟨5,100035,22475,6,5,1,5⟩]
def floorClaim : PoolClaim := ⟨126937473975,[101790,0,0,54535,101790,100035,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 6 31 := by decide +kernel
def bundle0 : Bundle := ⟨⟨160582886100,[0,30534,0,47255,0,0,0,0,0]⟩,[1,1,1,3],160582886100,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 6 31 := by decide +kernel
def bundle1 : Bundle := ⟨⟨94664700,[0,3,0,0,0,1755,101790,0,0]⟩,[1,5,6],47332350,2,1,2⟩
private theorem bundle1_ok : bundle1.ok 6 31 := by decide +kernel
def bundle2 : Bundle := ⟨⟨562095322425,[0,71253,101790,0,0,0,0,0,0]⟩,[1,1,2,2],562095322425,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 6 31 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 101790 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=6) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 101790 (p:=6) (q:=31) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN37P6
