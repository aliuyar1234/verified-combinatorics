import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN35P7
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,1087836750,0,1,0,0,0⟩,⟨4,1087815498,409500,7,4,1,4⟩]
def floorClaim : PoolClaim := ⟨445460446431000,[1087836750,0,0,0,1087815498,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 7 28 := by decide +kernel
def bundle0 : Bundle := ⟨⟨2863186326000,[0,345450,0,0,0,0,1082081000,0,0]⟩,[1,1,6,6],1431593163000,2,1,2⟩
private theorem bundle0_ok : bundle0.ok 7 28 := by decide +kernel
def bundle1 : Bundle := ⟨⟨3684511774944000,[0,889089600,465713600,1071141280,0,0,0,0,0]⟩,[1,1,2,3],3684511774944000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 7 28 := by decide +kernel
def bundle2 : Bundle := ⟨⟨28714538853000,[0,3464475,0,16695470,0,0,0,0,0]⟩,[1,3,3],28714538853000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 7 28 := by decide +kernel
def bundle3 : Bundle := ⟨⟨1615694303223000,[0,194937225,612659850,0,0,0,0,0,0]⟩,[1,2,2,2],1615694303223000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 7 28 := by decide +kernel
def bundle4 : Bundle := ⟨⟨74838817053000,[0,0,9459450,0,0,1087836750,0,0,0]⟩,[2,5],74838817053000,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 7 28 := by decide +kernel
def bundle5 : Bundle := ⟨⟨60918858000,[0,0,3850,0,21252,0,5755750,1087836750,0]⟩,[2,2,4,6,7,7],15229714500,4,1,4⟩
private theorem bundle5_ok : bundle5.ok 7 28 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim]
private theorem budgets : compatible allClaims 1087836750 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=7) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 1087836750 (p:=7) (q:=28) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact bundle_bound bundle5 xs ys hx hy pos neg sum bundle5_ok

#print axioms checked
end MMSConjecture.SignMixN35P7
