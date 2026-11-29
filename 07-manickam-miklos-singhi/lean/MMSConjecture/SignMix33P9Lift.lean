import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P9
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,67836384,0,1,0,0,0⟩,⟨3,13757121,1190112,3,1,1,1⟩]
def floorClaim : PoolClaim := ⟨16372514787552,[67836384,0,0,13757121,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 9 24 := by decide +kernel
def bundle0 : Bundle := ⟨⟨104599226926656,[0,0,64761228,29296746,0,0,0,0,0]⟩,[2,2,2,3],104599226926656,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 9 24 := by decide +kernel
def bundle1 : Bundle := ⟨⟨117221271552,[0,0,0,0,0,229824,2528064,67836384,0]⟩,[5,6,7],58610635776,2,1,2⟩
private theorem bundle1_ok : bundle1.ok 9 24 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1514108090880,[0,1458240,0,0,0,0,65308320,0,0]⟩,[1,1,1,6],1514108090880,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 9 24 := by decide +kernel
def bundle3 : Bundle := ⟨⟨2340762266304,[0,0,0,0,1748304,9178596,0,0,0]⟩,[4,5],2340762266304,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 9 24 := by decide +kernel
def bundle4 : Bundle := ⟨⟨88481302088256,[0,56810992,0,24782346,66086256,0,0,0,0]⟩,[1,1,3,4],88481302088256,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 9 24 := by decide +kernel
def bundle5 : Bundle := ⟨⟨1831582368,[0,0,0,171,1824,0,0,0,67836384]⟩,[3,4,4,4,4,8],610527456,3,1,3⟩
private theorem bundle5_ok : bundle5.ok 9 24 := by decide +kernel
def bundle6 : Bundle := ⟨⟨14900533091136,[0,9567152,3075156,0,0,58427964,0,0,0]⟩,[1,1,2,5],14900533091136,1,1,1⟩
private theorem bundle6_ok : bundle6.ok 9 24 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim,bundle6.claim]
private theorem budgets : compatible allClaims 67836384 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=9) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 67836384 (p:=9) (q:=24) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P9
