import MMSConjecture.PoolBlockProfile
import MMSConjecture.SignBlock35P16

namespace MMSConjecture.SignBlockN35P16
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,44630531200640,0,1,0,0,0⟩,⟨1,5500410928320,0,1,0,0,0⟩,⟨8,43069884359936,12870,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨554309411712376320,[44630531200640,5500410928320,0,0,0,0,0,0,43069884359936]⟩
private theorem floor_ok : floorOKs floorClaim floors 16 19 := by decide +kernel
def bundle0 : Bundle := ⟨⟨6516770354782047360,[0,0,0,3002345180406,0,0,0,29981460962376,0]⟩,[3,3,3,7],6516770354782047360,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 16 19 := by decide +kernel
def bundle1 : Bundle := ⟨⟨15218813866537401120,[0,0,0,4674312578793,0,7191250121220,0,0,0]⟩,[3,3,5,5],15218813866537401120,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 16 19 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨37836786623629593600,[0,0,1888445939094,7699048828614,11330675634564,5810602889520,0,0,0]⟩,17,4,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,16],[0,0,1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17],67565690399338560⟩
private theorem block0_ok : block0.ok 16 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤17)
def block1 : PoolBlocks.Plan := ⟨⟨128237721103440748800,[0,3408489082845,14066780341900,25742208025677,29020849905366,25753028625940,11037012268260,0,0]⟩,17,4,[3,4,5,6,7,8,9,10,11,12,13,14,15,15,16,16],[0,0,1,1,2,2,3,4,5,6,7,8,9,10,11,12,13,14,17],228995930541858480⟩
private theorem block1_ok : block1.ok 16 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤17)
def block2 : PoolBlocks.Plan := ⟨⟨75688952771540908800,[8941205858200,13411808787300,13284077275040,12453822445350,13220211518910,14816855422160,18555905144680,19898247218976,10501852698904]⟩,17,4,[5,6,7,8,9,10,11,12,13,13,14,14,15,15,16,16],[0,0,1,1,2,2,3,3,4,4,5,6,7,8,9,10,11,12,17],135158844234894480⟩
private theorem block2_ok : block2.ok 16 19 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_fours (by decide : 16≤17)
def groupClaim : PoolClaim := ⟨24142019697885529440,[0,31251028260375,24332433502806,0,0,0,23978819645900,3692028877488,0]⟩
private theorem group_ok : groupOK scheme groupClaim 16 19 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,block0.claim,block1.claim,block2.claim,groupClaim]
private theorem budgets : compatible allClaims 53571737058840 (binom (35-1) 7) := by decide +kernel

theorem checked (w : Fin 35→Int) (ht : 0≤totalSum w) (hc : (List.finRange 35).countP (fun i => decide (0<w i))=16) : binom (35-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 53571737058840 (p:=16) (q:=19) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignBlockN35P16
