import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P8
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,471086000,0,1,0,0,0⟩,⟨2,448109300,1239700,4,1,1,1⟩,⟨4,342416480,442750,2,1,1,1⟩,⟨6,471086000,6300,4,3,1,3⟩]
def floorClaim : PoolClaim := ⟨710093837530000,[471086000,0,448109300,0,342416480,0,471086000,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 8 25 := by decide +kernel
def bundle0 : Bundle := ⟨⟨60675876800000,[0,47334000,0,0,0,471086000,0,0,0]⟩,[1,1,1,5],60675876800000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 8 25 := by decide +kernel
def bundle1 : Bundle := ⟨⟨94217200000,[0,24500,0,0,0,0,0,471086000,0]⟩,[1,7],94217200000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 8 25 := by decide +kernel
def bundle2 : Bundle := ⟨⟨700806377040000,[0,364471800,0,471086000,0,0,0,0,0]⟩,[1,1,3,3],700806377040000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 8 25 := by decide +kernel
def bundle3 : Bundle := ⟨⟨113936388874000,[0,59255455,22976605,0,128668988,0,0,0,0]⟩,[1,1,2,4],113936388874000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 8 25 := by decide +kernel
def bundle4 : Bundle := ⟨⟨942172000,[0,245,95,0,532,0,0,0,471086000]⟩,[1,1,2,4,8],471086000,2,1,2⟩
private theorem bundle4_ok : bundle4.ok 8 25 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim]
private theorem budgets : compatible allClaims 471086000 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=8) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 471086000 (p:=8) (q:=25) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P8
