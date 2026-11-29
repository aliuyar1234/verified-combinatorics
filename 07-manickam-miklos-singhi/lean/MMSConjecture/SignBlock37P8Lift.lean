import MMSConjecture.PoolBlockProfile

namespace MMSConjecture.SignBlockN37P8
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,2743665094800,0,1,0,0,0⟩]
def floorClaim : PoolClaim := ⟨0,[2743665094800,0,0,0,0,0,0,0,0]⟩
private theorem floor_ok : floorOKs floorClaim floors 8 29 := by decide +kernel
def bundle0 : Bundle := ⟨⟨393956695637144640,[0,94653801858,0,0,0,1925271207860,0,0,0]⟩,[1,1,1,5],393956695637144640,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 8 29 := by decide +kernel
def bundle1 : Bundle := ⟨⟨2082099349249920,[0,166751508,0,0,0,0,0,8974566160560,0]⟩,[1,7],2082099349249920,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 8 29 := by decide +kernel
def bundle2 : Bundle := ⟨⟨4418783928417418560,[0,707784557788,332225404676,0,2657803237408,0,0,0,0]⟩,[1,1,2,4],4418783928417418560,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 8 29 := by decide +kernel
def bundle3 : Bundle := ⟨⟨10256647040640,[0,205359,96393,0,771144,0,0,0,8974566160560]⟩,[1,1,2,4,8,8,8,8,8,8,8],1282080880080,8,1,8⟩
private theorem bundle3_ok : bundle3.ok 8 29 := by decide +kernel
def block0 : PoolBlocks.Plan := ⟨⟨16668210819040260480,[1884601909344,1943495719011,1824506185194,2027229094660,2653827178464,2395816202780,0,0,0]⟩,18,4,[11,12,13,14,15,16,17,17],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,12,13,14,15,16,18],24512074733882736⟩
private theorem block0_ok : block0.ok 8 29 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block0_base : MMSHolds block0.groups block0.take := mms_fours (by decide : 16≤18)
def block1 : PoolBlocks.Plan := ⟨⟨11562591719501222400,[1960997734080,1198387504160,1068765998608,1472749318656,2157986848864,4653478749920,8974566160560,0,0]⟩,18,4,[12,13,14,15,16,16,17,17],[0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,13,14,15,18],17003811352207680⟩
private theorem block1_ok : block1.ok 8 29 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block1_base : MMSHolds block1.groups block1.take := mms_fours (by decide : 16≤18)
def block2 : PoolBlocks.Plan := ⟨⟨21854518099397343360,[636468423696,2625432247746,3491646288669,2464691497884,0,0,0,0,0]⟩,9,2,[2,3,4,5,6,7,8,8],[0,0,0,0,1,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,7,8,8,9],2731814762424667920⟩
private theorem block2_ok : block2.ok 8 29 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block2_base : MMSHolds block2.groups block2.take := mms_pairs (by decide : 6≤9)
def block3 : PoolBlocks.Plan := ⟨⟨20016652829193820800,[1748832998640,2404645373130,2257422187020,3009896249360,1504948124680,0,0,0,0]⟩,9,2,[3,4,5,6,7,7,8,8],[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6,7,7,8,8,9],2502081603649227600⟩
private theorem block3_ok : block3.ok 8 29 := PoolBlocks.fast_sound _ _ _ (by decide +kernel)
private theorem block3_base : MMSHolds block3.groups block3.take := mms_pairs (by decide : 6≤9)
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,block0.claim,block1.claim,block2.claim,block3.claim]
private theorem budgets : compatible allClaims 8974566160560 (binom (37-1) 7) := by decide +kernel

theorem checked (w : Fin 37→Int) (ht : 0≤totalSum w) (hc : (List.finRange 37).countP (fun i => decide (0<w i))=8) : binom (37-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 8974566160560 (p:=8) (q:=29) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact PoolBlocks.bound block0 block0_base xs ys hx hy neg sum block0_ok
  · exact PoolBlocks.bound block1 block1_base xs ys hx hy neg sum block1_ok
  · exact PoolBlocks.bound block2 block2_base xs ys hx hy neg sum block2_ok
  · exact PoolBlocks.bound block3 block3_base xs ys hx hy neg sum block3_ok

#print axioms checked
end MMSConjecture.SignBlockN37P8
