import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P13

namespace MMSConjecture.SignMixN33P13
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,38372400,0,1,0,0,0⟩,⟨1,245025,0,1,0,0,0⟩,⟨8,38372400,1287,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨49385278800,[38372400,245025,0,0,0,0,0,0,38372400]⟩
private theorem floor_ok : floorOKs floorClaim floors 13 20 := by decide +kernel
def bundle0 : Bundle := ⟨⟨56544647702400,[0,0,0,38256300,16322688,0,0,0,0]⟩,[3,3,3,4],56544647702400,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 13 20 := by decide +kernel
def bundle1 : Bundle := ⟨⟨1316940768000,[0,0,1306800,0,0,0,0,38372400,0]⟩,[2,2,2,7],1316940768000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 13 20 := by decide +kernel
def bundle2 : Bundle := ⟨⟨514804118400,[0,0,340560,116100,0,0,1578960,0,0]⟩,[2,2,3,6],514804118400,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 13 20 := by decide +kernel
def bundle3 : Bundle := ⟨⟨29353811572800,[0,0,19418520,0,8473536,20006960,0,0,0]⟩,[2,2,4,5],29353811572800,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 13 20 := by decide +kernel
def bundle4 : Bundle := ⟨⟨14430977074800,[0,14319855,0,0,12497328,0,0,0,0]⟩,[1,4,4,4],14430977074800,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 13 20 := by decide +kernel
def bundle5 : Bundle := ⟨⟨11996133177600,[0,23807520,0,0,0,8176320,36793440,0,0]⟩,[1,1,5,6],11996133177600,1,1,1⟩
private theorem bundle5_ok : bundle5.ok 13 20 := by decide +kernel
def groupClaim : PoolClaim := ⟨14949273081600,[0,0,17306520,0,1078848,10189120,0,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 13 20 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim,groupClaim]
private theorem budgets : compatible allClaims 38372400 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=13) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 38372400 (p:=13) (q:=20) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact bundle_bound bundle5 xs ys hx hy pos neg sum bundle5_ok
  · exact group_bound scheme groupClaim closed xs ys hx hy pos neg sum group_ok

#print axioms checked
end MMSConjecture.SignMixN33P13
