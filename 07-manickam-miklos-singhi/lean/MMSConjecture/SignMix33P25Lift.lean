import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P25
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1695909600,0,1,0,0,0⟩,⟨1,1695909600,0,1,0,0,0⟩,⟨2,1695909600,0,1,0,0,0⟩,⟨3,1695909600,0,1,0,0,0⟩,⟨4,1695909600,0,1,0,0,0⟩,⟨5,922674295,0,1,0,0,0⟩,⟨8,1695909600,1081575,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1834253425620000,[1695909600,1695909600,1695909600,1695909600,1695909600,922674295,0,0,1695909600]⟩
private theorem floor_ok : floorOKs floorClaim floors 25 8 := by decide +kernel
def bundle0 : Bundle := ⟨⟨1226078196235200,[0,0,0,0,0,0,741759012,318826242,0]⟩,[6,6,6,7],1226078196235200,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 25 8 := by decide +kernel
def bundle1 : Bundle := ⟨⟨347264342502000,[0,0,0,0,0,0,490209405,180603465,0]⟩,[6,6,6,6,6,6,6,7,7],347264342502000,2,2,1⟩
private theorem bundle1_ok : bundle1.ok 25 8 := by decide +kernel
def bundle2 : Bundle := ⟨⟨2300591538260400,[0,0,0,0,0,773235305,463941183,1196479893,0]⟩,[5,6,7,7],2300591538260400,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 25 8 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 1695909600 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=25) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1695909600 (p:=25) (q:=8) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN33P25
