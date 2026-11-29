import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P15

namespace MMSConjecture.SignBlockN35P15
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,2518039524000,0,1,0,0,0⟩,⟨1,97544797350,0,1,0,0,0⟩,⟨8,2518039524000,6435,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨16203584336940000,[2518039524000,97544797350,0,0,0,0,0,0,2518039524000]⟩
private theorem floor_ok : floorOKs floorClaim floors 15 20 := by decide +kernel
def bundle0 : Bundle := ⟨⟨211372581317898000,[0,0,0,89890697325,0,0,222275178840,0,0]⟩,[3,3,3,6],211372581317898000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 15 20 := by decide +kernel
def bundle1 : Bundle := ⟨⟨324071686738800000,[0,0,159256812000,0,49002096000,0,0,2518039524000,0]⟩,[2,2,4,7],324071686738800000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 15 20 := by decide +kernel
def bundle2 : Bundle := ⟨⟨2060515869125313600,[0,0,1012588269264,0,0,601888132080,2166797275488,0,0]⟩,[2,2,5,6],2060515869125313600,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 15 20 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨3211640834539737600,[0,0,147963697596,739818487980,1183709580768,0,0,0,0]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],5735072918820960⟩
private theorem block0_ok : block0.ok 15 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨5016053549130624000,[0,100141125084,517212404280,1138967741340,1285327847232,748307308320,0,0,0]⟩,17,4,[3,4,5,6,7,8,9,10,11,12,13,14,15,16,16],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17],8957238480590400⟩
private theorem block1_ok : block1.ok 15 20 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨2706227606753470800,[0,2320353601566,681018340860,549362597355,0,1167844083600,128967069672,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 15 20 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,block0.claim,block1.claim,groupClaim]
private theorem budgets : compatible allClaims 2518039524000 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=15) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 2518039524000 (p:=15) (q:=20) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P15
