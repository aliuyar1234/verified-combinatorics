import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P19

namespace MMSConjecture.SignBlockN35P19
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,3922520401800,0,1,0,0,0⟩,⟨1,3625719648894,0,1,0,0,0⟩,⟨2,677911490560,0,1,0,0,0⟩,⟨8,3181020766000,75582,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨240427911535812000,[3922520401800,3625719648894,677911490560,0,0,0,0,0,3181020766000]⟩
private theorem floor_ok : floorOKs floorClaim floors 19 16 := by decide +kernel
def bundle0 : Bundle := ⟨⟨304054570574314560,[0,0,0,0,43101896508,140081163651,0,0,0]⟩,[4,5,5,5],304054570574314560,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 19 16 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨2266306459728030720,[0,0,0,0,783083556684,565560346494,130513926114,0,0]⟩,17,4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17],4046975820942912⟩
private theorem block0_ok : block0.ok 19 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨11314063973276064000,[0,0,811471212750,1785236668050,2222476450920,2457325766610,2097414416955,1102646177325,267308164200]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,13,13,14,14,15,15,16,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,17],20203685666564400⟩
private theorem block1_ok : block1.ok 19 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨4014118058324774400,[0,296800752906,591507673340,655400355390,707222709072,759553125045,858625271790,800198108325,474191471600]⟩,17,4,[3,4,5,6,7,8,9,10,11,12,12,13,13,14,14,15,15,16,16],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,17],7168067961294240⟩
private theorem block2_ok : block2.ok 19 16 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨2962682540410713120,[0,0,1841630025150,1481883378360,166635788616,0,835966786941,2019676116150,0]⟩
private theorem group_ok : groupOK scheme groupClaim 19 16 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,groupClaim]
private theorem budgets : compatible allClaims 3922520401800 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=19) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 3922520401800 (p:=19) (q:=16) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P19
