import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P18

namespace MMSConjecture.SignBlockN35P18
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,629319600,0,1,0,0,0⟩,⟨1,629319600,0,1,0,0,0⟩,⟨2,14543100,0,1,0,0,0⟩,⟨8,629319600,43758,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨27537767056800,[629319600,629319600,14543100,0,0,0,0,0,629319600]⟩
private theorem floor_ok : floorOKs floorClaim floors 18 17 := by decide +kernel
def bundle0 : Bundle := ⟨⟨287490947889600,[0,0,0,113871150,0,49344165,0,531398700,0]⟩,[3,3,5,7],287490947889600,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 18 17 := by decide +kernel
def bundle1 : Bundle := ⟨⟨241598835223200,[0,0,0,95693925,0,0,191387850,0,0]⟩,[3,3,6,6],241598835223200,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 18 17 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨110581510838400,[0,0,0,0,49347766,18979910,0,0,0]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17],197466983640⟩
private theorem block0_ok : block0.ok 18 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨27893706624000,[0,0,0,3590700,8091044,6343570,1795350,0,0]⟩,17,4,[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16],[0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17],49810190400⟩
private theorem block1_ok : block1.ok 18 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨2472212879136000,[0,0,153875700,416163825,541922238,554651955,349717500,97920900,0]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,14,15,15,16,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,17],4414665855600⟩
private theorem block2_ok : block2.ok 18 17 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨218182142505600,[0,0,460900800,0,29958552,0,86418900,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 18 17 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,block0.claim,block1.claim,block2.claim,groupClaim]
private theorem budgets : compatible allClaims 629319600 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=18) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 629319600 (p:=18) (q:=17) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P18
