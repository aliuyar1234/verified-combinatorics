import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P14

namespace MMSConjecture.SignMixN33P14
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,20891640,0,1,0,0,0⟩,⟨1,533610,0,1,0,0,0⟩,⟨8,20891640,3003,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨62737594920,[20891640,533610,0,0,0,0,0,0,20891640]⟩
private theorem floor_ok : floorOKs floorClaim floors 14 19 := by decide +kernel
def bundle0 : Bundle := ⟨⟨29021162089920,[0,0,0,20569780,0,14959840,0,0,0]⟩,[3,3,3,5],29021162089920,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 14 19 := by decide +kernel
def bundle1 : Bundle := ⟨⟨304046482740,[0,0,246290,0,0,313460,0,0,0]⟩,[2,2,5,5],304046482740,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 14 19 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1362302061120,[0,0,1103520,321860,0,0,0,20891640,0]⟩,[2,2,3,7],1362302061120,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 14 19 := by decide +kernel
def bundle3 : Bundle := ⟨⟨26937785074200,[0,0,10910350,0,20828850,0,0,0,0]⟩,[2,4,4,4],26937785074200,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 14 19 := by decide +kernel
def bundle4 : Bundle := ⟨⟨5364064365660,[0,15207885,0,0,0,0,20891640,0,0]⟩,[1,1,6,6],5364064365660,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 14 19 := by decide +kernel
def groupClaim : PoolClaim := ⟨7266154175280,[0,5150145,8631480,0,62790,5618340,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 14 19 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,groupClaim]
private theorem budgets : compatible allClaims 20891640 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=14) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 20891640 (p:=14) (q:=19) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P14
