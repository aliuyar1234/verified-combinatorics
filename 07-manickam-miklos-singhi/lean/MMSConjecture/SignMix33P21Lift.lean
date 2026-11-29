import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P21

namespace MMSConjecture.SignMixN33P21
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,71628480,0,1,0,0,0⟩,⟨1,71628480,0,1,0,0,0⟩,⟨2,71628480,0,1,0,0,0⟩,⟨3,50788248,0,1,0,0,0⟩,⟨8,71628480,203490,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨14575679395200,[71628480,71628480,71628480,50788248,0,0,0,0,71628480]⟩
private theorem floor_ok : floorOKs floorClaim floors 21 12 := by decide +kernel
def bundle0 : Bundle := ⟨⟨102785078088000,[0,0,0,0,0,68878800,28699500,0,0]⟩,[5,5,5,6],102785078088000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 21 12 := by decide +kernel
def bundle1 : Bundle := ⟨⟨99947515852800,[0,0,0,0,67473408,0,27907200,71628480,0]⟩,[4,4,6,7],99947515852800,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 21 12 := by decide +kernel
def bundle2 : Bundle := ⟨⟨6670241035920,[0,0,0,6332347,0,0,5587365,0,0]⟩,[3,6,6,6],6670241035920,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 21 12 := by decide +kernel
def bundle3 : Bundle := ⟨⟨12309712430400,[0,0,0,0,4155072,2749680,6874200,0,0]⟩,[4,5,6,6],12309712430400,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 21 12 := by decide +kernel
def groupClaim : PoolClaim := ⟨4802922376560,[0,0,0,14507885,0,0,2560215,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 21 12 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,groupClaim]
private theorem budgets : compatible allClaims 71628480 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=21) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 71628480 (p:=21) (q:=12) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P21
