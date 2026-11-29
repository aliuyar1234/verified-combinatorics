import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P6
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,607200,0,1,0,0,0⟩,⟨2,607200,1480050,3,1,1,1⟩,⟨4,68816,175500,3,2,1,2⟩]
def floorClaim : PoolClaim := ⟨910763568000,[607200,0,607200,0,68816,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 6 27 := by decide +kernel
def bundle0 : Bundle := ⟨⟨980385120000,[0,552000,0,607200,0,0,0,0,0]⟩,[1,1,1,3],980385120000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 6 27 := by decide +kernel
def bundle1 : Bundle := ⟨⟨141729588000,[0,53200,0,0,538384,0,0,0,0]⟩,[1,1,4],141729588000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 6 27 := by decide +kernel
def bundle2 : Bundle := ⟨⟨10629719100,[0,1995,0,0,0,605682,0,0,0]⟩,[1,5],10629719100,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 6 27 := by decide +kernel
def bundle3 : Bundle := ⟨⟨239768100,[0,5,0,0,0,1518,607200,0,0]⟩,[1,5,6,6,6,6,6,6,6,6],26640900,9,1,9⟩
private theorem bundle3_ok : bundle3.ok 6 27 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim]
private theorem budgets : compatible allClaims 607200 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=6) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 607200 (p:=6) (q:=27) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok

#print axioms checked
end MMSConjecture.SignMixN33P6
