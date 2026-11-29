import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P19

namespace MMSConjecture.SignMixN33P19
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,156687300,0,1,0,0,0⟩,⟨1,156687300,0,1,0,0,0⟩,⟨2,116893700,0,1,0,0,0⟩,⟨8,156687300,75582,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨11842739508600,[156687300,156687300,116893700,0,0,0,0,0,156687300]⟩
private theorem floor_ok : floorOKs floorClaim floors 19 14 := by decide +kernel
def bundle0 : Bundle := ⟨⟨53110225808640,[0,0,0,54754560,0,0,21510720,75287520,0]⟩,[3,3,6,7],53110225808640,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 19 14 := by decide +kernel
def bundle1 : Bundle := ⟨⟨72596359836000,[0,0,0,37422000,18711000,0,58806000,0,0]⟩,[3,4,6,6],72596359836000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 19 14 := by decide +kernel
def bundle2 : Bundle := ⟨⟨188559878466960,[0,0,0,0,97198920,44549505,76370580,0,0]⟩,[4,4,5,6],188559878466960,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 19 14 := by decide +kernel
def bundle3 : Bundle := ⟨⟨158211178004880,[0,0,0,0,40777380,112137795,0,0,0]⟩,[4,5,5,5],158211178004880,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 19 14 := by decide +kernel
def groupClaim : PoolClaim := ⟨43066507203720,[0,0,39793600,64510740,0,0,0,81399780,0]⟩
private theorem group_ok : groupOK scheme groupClaim 19 14 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,groupClaim]
private theorem budgets : compatible allClaims 156687300 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=19) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 156687300 (p:=19) (q:=14) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P19
