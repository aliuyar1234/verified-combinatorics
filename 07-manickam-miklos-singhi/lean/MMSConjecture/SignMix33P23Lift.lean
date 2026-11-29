import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P23
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,3603807900,0,1,0,0,0⟩,⟨1,3603807900,0,1,0,0,0⟩,⟨2,3603807900,0,1,0,0,0⟩,⟨3,3603807900,0,1,0,0,0⟩,⟨4,2016335898,0,1,0,0,0⟩,⟨5,311505705,0,1,0,0,0⟩,⟨8,3603807900,490314,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1766997466680600,[3603807900,3603807900,3603807900,3603807900,2016335898,311505705,0,0,3603807900]⟩
private theorem floor_ok : floorOKs floorClaim floors 23 10 := by decide +kernel
def bundle0 : Bundle := ⟨⟨5883003772083900,[0,0,0,0,0,2913907185,1295069860,2399688270,0]⟩,[5,5,6,7],5883003772083900,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 23 10 := by decide +kernel
def bundle1 : Bundle := ⟨⟨2951983561319100,[0,0,0,0,1587472002,0,1299684680,1204119630,0]⟩,[4,6,6,7],2951983561319100,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 23 10 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1527913642978800,[0,0,0,0,0,378395010,1009053360,0,0]⟩,[5,6,6,6],1527913642978800,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 23 10 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 3603807900 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=23) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 3603807900 (p:=23) (q:=10) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN33P23
