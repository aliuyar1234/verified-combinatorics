import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P8
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,621621000,0,1,0,0,0⟩,⟨2,543180600,2072070,4,1,1,1⟩,⟨4,92409768,614250,2,1,1,1⟩,⟨6,621621000,7371,4,3,1,3⟩]
def floorClaim : PoolClaim := ⟨1186852894227000,[621621000,0,543180600,0,92409768,0,621621000,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 8 27 := by decide +kernel
def bundle0 : Bundle := ⟨⟨101821519800000,[0,42997500,0,0,0,621621000,0,0,0]⟩,[1,1,1,5],101821519800000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 8 27 := by decide +kernel
def bundle1 : Bundle := ⟨⟨134270136000,[0,18900,0,0,0,0,0,621621000,0]⟩,[1,7],134270136000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 8 27 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1405136973240000,[0,395577000,0,621621000,0,0,0,0,0]⟩,[1,1,3,3],1405136973240000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 8 27 := by decide +kernel
def bundle3 : Bundle := ⟨⟨650135376891000,[0,183027425,78440325,0,529210726,0,0,0,0]⟩,[1,1,2,4],650135376891000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 8 27 := by decide +kernel
def bundle4 : Bundle := ⟨⟨1243242000,[0,175,75,0,506,0,0,0,621621000]⟩,[1,1,2,4,8],621621000,2,1,2⟩
private theorem bundle4_ok : bundle4.ok 8 27 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim]
private theorem budgets : compatible allClaims 621621000 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=8) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 621621000 (p:=8) (q:=27) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN35P8
