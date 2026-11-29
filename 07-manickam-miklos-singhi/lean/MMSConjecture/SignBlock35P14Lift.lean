import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P14

namespace MMSConjecture.SignBlockN35P14
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,16193193967412,0,1,0,0,0⟩,⟨1,195417555333,0,1,0,0,0⟩,⟨8,17655907796520,3003,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨53020691112949560,[16193193967412,195417555333,0,0,0,0,0,0,17655907796520]⟩
private theorem floor_ok : floorOKs floorClaim floors 14 21 := by decide +kernel
def bundle0 : Bundle := ⟨⟨15226211072681088480,[0,0,0,6166924694040,0,5718421079928,0,0,0]⟩,[3,3,3,5],15226211072681088480,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 14 21 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨58154695835575046400,[0,893082827098,5741246745630,15309991321680,17351323497904,0,0,0,0]⟩,17,4,[3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],103847671134955440⟩
private theorem block0_ok : block0.ok 14 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨89074761069755260800,[11725053319980,15633404426640,15461608773600,14946221814480,16434596881272,18638266576176,22700452881240,17655907796520,0]⟩,17,4,[6,7,8,9,10,11,12,13,14,14,15,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,11,12,13,17],159062073338848680⟩
private theorem block1_ok : block1.ok 14 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨43891149771105436800,[13480745298020,10110558973515,7221827838225,6814442678120,7339281741528,9772626490056,14665480984408,26099584802760,26099584802760]⟩,17,4,[7,8,9,10,11,12,13,13,14,14,15,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,8,9,10,11,12,17],78377053162688280⟩
private theorem block2_ok : block2.ok 14 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def block3 : PoolBlocks.Plan := ⟨⟨3356669314753995240,[2356500013868,1178250006934,97108517055,517912090960,640327676096,0,4562334692184,0,0]⟩,8,2,[2,3,4,4,4,5,5,5,6,6,6,7,7,7],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,5,6,7,8,8,8],479524187821999320⟩
private theorem block3_ok : block3.ok 14 21 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_of_dvd (by decide) (by decide) (by decide : 2 ∣ 8)
def groupClaim : PoolClaim := ⟨25631240319984499200,[0,15744778809760,15233700724770,0,1989962802480,9626178453120,1827224041448,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 14 21 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,block0.claim,block1.claim,block2.claim,block3.claim,groupClaim]
private theorem budgets : compatible allClaims 43755492599280 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=14) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 43755492599280 (p:=14) (q:=21) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignBlockN35P14
