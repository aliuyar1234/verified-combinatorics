import MMSConjecture.PoolMixedLift
import MMSConjecture.SignAlt33P18

namespace MMSConjecture.SignAltN33P18
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1374450,0,1,0,0,0⟩,⟨1,1374450,0,1,0,0,0⟩,⟨2,288750,0,1,0,0,0⟩,⟨8,1374450,43758,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨60143183100,[1374450,1374450,288750,0,0,0,0,0,1374450]⟩
private theorem floor_ok : floorOKs floorClaim floors 18 15 := by decide +kernel
def bundle0 : Bundle := ⟨⟨1799256759300,[0,0,0,0,1292291,0,923065,0,0]⟩,[4,4,4,6],1799256759300,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 18 15 := by decide +kernel
def bundle1 : Bundle := ⟨⟨62265883680,[0,0,0,50820,0,15972,0,130438,0]⟩,[3,3,5,7],62265883680,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 18 15 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1765314991440,[0,0,0,720405,0,1358478,0,0,0]⟩,[3,5,5,5],1765314991440,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 18 15 := by decide +kernel
def bundle3 : Bundle := ⟨⟨296920784160,[0,0,775488,0,0,0,0,1244012,0]⟩,[2,2,7,7],296920784160,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 18 15 := by decide +kernel
def groupClaim : PoolClaim := ⟨642299177520,[0,0,310212,603225,82159,0,451385,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 18 15 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,groupClaim]
private theorem budgets : compatible allClaims 1374450 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=18) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1374450 (p:=18) (q:=15) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignAltN33P18
