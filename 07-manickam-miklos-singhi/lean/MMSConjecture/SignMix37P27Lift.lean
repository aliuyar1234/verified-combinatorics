import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN37P27
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,12,0,1,0,0,0⟩,⟨1,12,0,1,0,0,0⟩,⟨2,12,0,1,0,0,0⟩,⟨3,12,0,1,0,0,0⟩,⟨4,12,0,1,0,0,0⟩,⟨5,1,0,1,0,0,0⟩,⟨6,8,2664090,5,1,1,1⟩,⟨8,12,2220075,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨47953620,[12,12,12,12,12,1,8,0,12]⟩
private theorem floor_ok : floorOKs floorClaim floors 27 10 := by decide +kernel
def bundle0 : Bundle := ⟨⟨53281800,[0,0,0,0,0,11,4,12,0]⟩,[5,5,6,7,7],53281800,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 27 10 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim]
private theorem budgets : compatible allClaims 12 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=27) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 12 (p:=27) (q:=10) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok

#print axioms checked
end MMSConjecture.SignMixN37P27
