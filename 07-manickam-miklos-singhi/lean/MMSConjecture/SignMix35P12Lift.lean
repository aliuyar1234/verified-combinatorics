import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix35P12

namespace MMSConjecture.SignMixN35P12
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,600634650,0,1,0,0,0⟩,⟨1,404250,0,1,0,0,0⟩,⟨3,485352210,1850695,4,1,1,1⟩,⟨8,600634650,495,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨898536222437700,[600634650,404250,0,485352210,0,0,0,0,600634650]⟩
private theorem floor_ok : floorOKs floorClaim floors 12 23 := by decide +kernel
def bundle0 : Bundle := ⟨⟨54360353193300,[0,0,24477450,0,0,0,232535775,0,0]⟩,[2,2,2,6],54360353193300,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 12 23 := by decide +kernel
def bundle1 : Bundle := ⟨⟨749391645739275,[0,0,224958025,0,341936198,0,0,0,0]⟩,[2,2,4,4],749391645739275,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 12 23 := by decide +kernel
def bundle2 : Bundle := ⟨⟨842469380398800,[0,0,252898800,113804460,0,600634650,0,0,0]⟩,[2,2,3,5],842469380398800,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 12 23 := by decide +kernel
def bundle3 : Bundle := ⟨⟨86051210206500,[0,58500750,0,0,19631940,0,368098875,0,0]⟩,[1,1,4,6],86051210206500,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 12 23 := by decide +kernel
def bundle4 : Bundle := ⟨⟨10941160784400,[0,7438200,0,1477980,0,0,0,600634650,0]⟩,[1,1,3,7],10941160784400,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 12 23 := by decide +kernel
def groupClaim : PoolClaim := ⟨589433800534425,[0,534291450,98300375,0,239066512,0,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 12 23 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,groupClaim]
private theorem budgets : compatible allClaims 600634650 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=12) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 600634650 (p:=12) (q:=23) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN35P12
