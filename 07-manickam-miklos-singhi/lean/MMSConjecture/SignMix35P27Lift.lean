import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P27
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,9041760,0,1,0,0,0⟩,⟨1,9041760,0,1,0,0,0⟩,⟨2,9041760,0,1,0,0,0⟩,⟨3,9041760,0,1,0,0,0⟩,⟨4,9041760,0,1,0,0,0⟩,⟨5,9041760,0,1,0,0,0⟩,⟨8,9041760,2220075,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨20073385332000,[9041760,9041760,9041760,9041760,9041760,9041760,0,0,9041760]⟩
private theorem floor_ok : floorOKs floorClaim floors 27 8 := by decide +kernel
def bundle0 : Bundle := ⟨⟨20609695065960,[0,0,0,0,0,0,7459821,5802083,0]⟩,[6,6,6,7,7],20609695065960,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 27 8 := by decide +kernel
def bundle1 : Bundle := ⟨⟨7099210198080,[0,0,0,0,0,0,856536,2997876,0]⟩,[6,7,7,7],7099210198080,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 27 8 := by decide +kernel
def bundle2 : Bundle := ⟨⟨858906168120,[0,0,0,0,0,0,725403,241801,0]⟩,[6,6,6,6,6,6,6,7,7],858906168120,2,2,1⟩
private theorem bundle2_ok : bundle2.ok 27 8 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 9041760 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=27) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 9041760 (p:=27) (q:=8) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN35P27
