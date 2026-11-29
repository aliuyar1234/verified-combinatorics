import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P29
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,23793224,0,1,0,0,0⟩,⟨1,23793224,0,1,0,0,0⟩,⟨2,23793224,0,1,0,0,0⟩,⟨3,23793224,0,1,0,0,0⟩,⟨4,23793224,0,1,0,0,0⟩,⟨5,18243784,0,1,0,0,0⟩,⟨8,23793224,4292145,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨102123967425480,[23793224,23793224,23793224,23793224,23793224,18243784,0,0,23793224]⟩
private theorem floor_ok : floorOKs floorClaim floors 29 8 := by decide +kernel
def bundle0 : Bundle := ⟨⟨25991887849200,[0,0,0,0,0,0,5862585,4163285,0]⟩,[6,6,6,7,7],25991887849200,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 29 8 := by decide +kernel
def bundle1 : Bundle := ⟨⟨33597035002440,[0,0,0,0,0,0,15155919,10762899,0]⟩,[6,6,6,6,6,6,7,7,7,7],33597035002440,2,2,1⟩
private theorem bundle1_ok : bundle1.ok 29 8 := by decide +kernel
def bundle2 : Bundle := ⟨⟨36905329843200,[0,0,0,0,0,5549440,2774720,8867040,0]⟩,[5,6,7,7,7],36905329843200,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 29 8 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim]
private theorem budgets : compatible allClaims 23793224 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=29) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 23793224 (p:=29) (q:=8) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok

#print axioms checked
end MMSConjecture.SignMixN37P29
