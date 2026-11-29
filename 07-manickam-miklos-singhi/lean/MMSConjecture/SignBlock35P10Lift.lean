import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P10

namespace MMSConjecture.SignBlockN35P10
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,7230792100,0,1,0,0,0⟩,⟨1,178605,0,1,0,0,0⟩,⟨8,9539491500,45,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨429277117500,[7230792100,178605,0,0,0,0,0,0,9539491500]⟩
private theorem floor_ok : floorOKs floorClaim floors 10 25 := by decide +kernel
def bundle0 : Bundle := ⟨⟨28618474500000,[0,17860500,0,0,0,0,0,9539491500,0]⟩,[1,1,1,7],28618474500000,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 10 25 := by decide +kernel
def bundle1 : Bundle := ⟨⟨891224722080000,[0,370802880,0,139786800,0,1537654800,0,0,0]⟩,[1,1,3,5],891224722080000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 10 25 := by decide +kernel
def bundle2 : Bundle := ⟨⟨5152298589553500,[0,2143664901,0,0,3879012678,0,0,0,0]⟩,[1,1,4,4],5152298589553500,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 10 25 := by decide +kernel
def bundle3 : Bundle := ⟨⟨600987964500000,[0,250047000,75411000,0,0,0,9539491500,0,0]⟩,[1,1,2,6],600987964500000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 10 25 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨39952504856880000,[2308699400,5194573650,8459734230,9399704700,5639822820,0,0,0,0]⟩,17,4,[7,8,9,10,11,12,13,14,15,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9,10,11,12,13,14,15,16,17],71343758673000⟩
private theorem block0_ok : block0.ok 10 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨384108685191000,[0,68490954,103280010,0,20656002,568040055,0,0,0]⟩,8,2,[1,2,3,4,5,6,7,7,7,7],[0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,8,8,8],54872669313000⟩
private theorem block1_ok : block1.ok 10 25 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def groupClaim : PoolClaim := ⟨4308628535442000,[0,1493873010,901066260,0,0,7433796645,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 10 25 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,block0.claim,block1.claim,groupClaim]
private theorem budgets : compatible allClaims 9539491500 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=10) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 9539491500 (p:=10) (q:=25) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P10
