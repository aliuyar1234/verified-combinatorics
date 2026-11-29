import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P6
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,5651100,0,1,0,0,0⟩,⟨2,4440150,2375100,3,1,1,1⟩,⟨5,5651100,18270,6,5,1,5⟩]
def floorClaim : PoolClaim := ⟨10649045862000,[5651100,0,4440150,0,0,5651100,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 6 29 := by decide +kernel
def bundle0 : Bundle := ⟨⟨13421927610000,[0,4299750,0,5651100,0,0,0,0,0]⟩,[1,1,1,3],13421927610000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 6 29 := by decide +kernel
def bundle1 : Bundle := ⟨⟨2013289141500,[0,429975,0,0,5651100,0,0,0,0]⟩,[1,1,4],2013289141500,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 6 29 := by decide +kernel
def bundle2 : Bundle := ⟨⟨4311896670900,[0,920885,1210306,0,0,0,0,0,0]⟩,[1,1,2,2],4311896670900,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 6 29 := by decide +kernel
def bundle3 : Bundle := ⟨⟨4588693200,[0,490,644,0,0,0,5651100,0,0]⟩,[1,1,2,2,6],2294346600,2,1,2⟩
private theorem bundle3_ok : bundle3.ok 6 29 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim]
private theorem budgets : compatible allClaims 5651100 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=6) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 5651100 (p:=6) (q:=29) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok

#print axioms checked
end MMSConjecture.SignMixN35P6
