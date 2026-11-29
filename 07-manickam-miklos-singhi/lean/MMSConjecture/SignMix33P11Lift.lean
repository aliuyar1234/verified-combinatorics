import MMSConjecture.PoolMixedLift
import MMSConjecture.SignMix33P11

namespace MMSConjecture.SignMixN33P11
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,20682723600,0,1,0,0,0⟩,⟨1,5457375,0,1,0,0,0⟩,⟨8,20682723600,165,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨3412649394000,[20682723600,5457375,0,0,0,0,0,0,20682723600]⟩
private theorem floor_ok : floorOKs floorClaim floors 11 22 := by decide +kernel
def bundle0 : Bundle := ⟨⟨32423250968816400,[0,0,15801901920,7462009240,13431616632,0,0,0,0]⟩,[2,2,3,4],32423250968816400,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 11 22 := by decide +kernel
def bundle1 : Bundle := ⟨⟨815188867970400,[0,869078700,0,187610640,0,0,7638433200,0,0]⟩,[1,1,3,6],815188867970400,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 11 22 := by decide +kernel
def bundle2 : Bundle := ⟨⟨150156573336000,[0,160083000,36590400,0,0,0,0,20682723600,0]⟩,[1,1,2,7],150156573336000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 11 22 := by decide +kernel
def bundle3 : Bundle := ⟨⟨13787269013548800,[0,14698706400,0,0,5711497344,19378294560,0,0,0]⟩,[1,1,4,5],13787269013548800,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 11 22 := by decide +kernel
def bundle4 : Bundle := ⟨⟨16399062667033200,[0,0,3996150480,11322426360,0,0,0,0,0]⟩,[2,3,3,3],16399062667033200,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 11 22 := by decide +kernel
def bundle5 : Bundle := ⟨⟨3716540651854800,[0,1981115325,0,1710677360,1539609624,0,0,0,0]⟩,[1,3,3,4],3716540651854800,1,1,1⟩
private theorem bundle5_ok : bundle5.ok 11 22 := by decide +kernel
def groupClaim : PoolClaim := ⟨2320187933448000,[0,2968282800,848080800,0,0,1304429040,13044290400,0,0]⟩
private theorem group_ok : groupOK scheme groupClaim 11 22 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim,groupClaim]
private theorem budgets : compatible allClaims 20682723600 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=11) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 20682723600 (p:=11) (q:=22) (by decide) budgets _ w ht hc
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
end MMSConjecture.SignMixN33P11
