import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P26
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨1,619850,0,1,0,0,0⟩,⟨2,619850,0,1,0,0,0⟩,⟨3,619850,0,1,0,0,0⟩,⟨4,619850,0,1,0,0,0⟩,⟨5,619850,0,1,0,0,0⟩,⟨6,285270,0,1,0,0,0⟩,⟨7,268541,1151150,4,1,1,1⟩,⟨8,619850,1562275,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨1277507130900,[0,619850,619850,619850,619850,619850,285270,268541,619850]⟩
private theorem floor_ok : floorOKs floorClaim floors 26 7 := by decide +kernel
def bundle0 : Bundle := ⟨⟨808818710700,[0,0,0,0,0,0,334580,351309,0]⟩,[6,6,7,7],808818710700,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 26 7 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 619850 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=26) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 619850 (p:=26) (q:=7) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN33P26
