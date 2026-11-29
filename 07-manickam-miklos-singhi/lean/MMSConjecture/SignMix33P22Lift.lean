import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P22

namespace MMSConjecture.SignMixN33P22
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,13296036600,0,1,0,0,0⟩,⟨1,13296036600,0,1,0,0,0⟩,⟨2,13296036600,0,1,0,0,0⟩,⟨3,13296036600,0,1,0,0,0⟩,⟨4,2766414012,0,1,0,0,0⟩,⟨8,13296036600,319770,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨4251673623582000,[13296036600,13296036600,13296036600,13296036600,2766414012,0,0,0,13296036600]⟩
private theorem floor_ok : floorOKs floorClaim floors 22 11 := by decide +kernel
def bundle0 : Bundle := ⟨⟨19257580530342000,[0,0,0,0,0,13296036600,0,10265322375,0]⟩,[5,5,5,7],19257580530342000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 22 11 := by decide +kernel
def bundle1 : Bundle := ⟨⟨2787617979253800,[0,0,0,0,2309590488,0,0,2971899525,0]⟩,[4,4,7,7],2787617979253800,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 22 11 := by decide +kernel
def bundle2 : Bundle := ⟨⟨17819930158107000,[0,0,0,0,7382062660,0,13027169400,0,0]⟩,[4,6,6,6],17819930158107000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 22 11 := by decide +kernel
def groupClaim : PoolClaim := ⟨635742275044800,[0,0,0,0,837969440,0,268867200,58814700,0]⟩
private theorem group_ok : groupOK scheme groupClaim 22 11 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,groupClaim]
private theorem budgets : compatible allClaims 13296036600 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=22) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 13296036600 (p:=22) (q:=11) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN33P22
