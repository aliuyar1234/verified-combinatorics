import MMSConjecture.PoolMixedLift

namespace MMSConjecture.SignMixN33P10
open PoolMixed PoolSignGeometry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def floors : List PoolCredit.Floor := [⟨0,400423100,0,1,0,0,0⟩,⟨8,400423100,45,1,1,0,1⟩]
def floorClaim : PoolClaim := ⟨18019039500,[400423100,0,0,0,0,0,0,0,400423100]⟩
private theorem floor_ok : floorOKs floorClaim floors 10 23 := by decide +kernel
def bundle0 : Bundle := ⟨⟨606286622056500,[0,0,400399300,0,326039430,0,0,0,0]⟩,[2,2,2,4],606286622056500,1,1,1⟩
private theorem bundle0_ok : bundle0.ok 10 23 := by decide +kernel
def bundle1 : Bundle := ⟨⟨36038079000,[0,0,23800,0,0,80750,0,0,0]⟩,[2,2,2,5],36038079000,1,1,1⟩
private theorem bundle1_ok : bundle1.ok 10 23 := by decide +kernel
def bundle2 : Bundle := ⟨⟨1105167756000,[0,1352400,0,0,0,0,0,400423100,0]⟩,[1,1,1,7],1105167756000,1,1,1⟩
private theorem bundle2_ok : bundle2.ok 10 23 := by decide +kernel
def bundle3 : Bundle := ⟨⟨21274479303000,[0,8677900,0,5268725,0,0,400423100,0,0]⟩,[1,3,6],21274479303000,1,1,1⟩
private theorem bundle3_ok : bundle3.ok 10 23 := by decide +kernel
def bundle4 : Bundle := ⟨⟨178669588066200,[0,145759320,0,44248365,0,400342350,0,0,0]⟩,[1,1,3,5],178669588066200,1,1,1⟩
private theorem bundle4_ok : bundle4.ok 10 23 := by decide +kernel
def bundle5 : Bundle := ⟨⟨467949650737800,[0,190877540,0,347669805,0,0,0,0,0]⟩,[1,3,3,3],467949650737800,1,1,1⟩
private theorem bundle5_ok : bundle5.ok 10 23 := by decide +kernel
def bundle6 : Bundle := ⟨⟨6533703722700,[0,0,0,3236205,3513594,0,0,0,0]⟩,[3,3,4],6533703722700,1,1,1⟩
private theorem bundle6_ok : bundle6.ok 10 23 := by decide +kernel
def bundle7 : Bundle := ⟨⟨65893224912900,[0,53755940,0,0,70870076,0,0,0,0]⟩,[1,1,4,4],65893224912900,1,1,1⟩
private theorem bundle7_ok : bundle7.ok 10 23 := by decide +kernel
def allClaims : List PoolClaim := [floorClaim,bundle0.claim,bundle1.claim,bundle2.claim,bundle3.claim,bundle4.claim,bundle5.claim,bundle6.claim,bundle7.claim]
private theorem budgets : compatible allClaims 400423100 (binom (33-1) 7) := by decide +kernel

theorem checked (w : Fin 33→Int) (ht : 0≤totalSum w) (hc : (List.finRange 33).countP (fun i => decide (0<w i))=10) : binom (33-1) 7≤nonnegKSubsetCount 8 w := by
  apply support_from_claims allClaims 400423100 (p:=10) (q:=23) (by decide) budgets _ w ht hc
  intro xs ys hx hy pos neg sum c hc
  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok
  · exact bundle_bound bundle0 xs ys hx hy pos neg sum bundle0_ok
  · exact bundle_bound bundle1 xs ys hx hy pos neg sum bundle1_ok
  · exact bundle_bound bundle2 xs ys hx hy pos neg sum bundle2_ok
  · exact bundle_bound bundle3 xs ys hx hy pos neg sum bundle3_ok
  · exact bundle_bound bundle4 xs ys hx hy pos neg sum bundle4_ok
  · exact bundle_bound bundle5 xs ys hx hy pos neg sum bundle5_ok
  · exact bundle_bound bundle6 xs ys hx hy pos neg sum bundle6_ok
  · exact bundle_bound bundle7 xs ys hx hy pos neg sum bundle7_ok

#print axioms checked
end MMSConjecture.SignMixN33P10
