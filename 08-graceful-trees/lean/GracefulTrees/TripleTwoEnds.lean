import GracefulTrees.TriplePatternIndices
import GracefulTrees.TwoEnds

namespace GracefulTrees.TripleLayout

private theorem bridgeIndices (A B : RootedPattern) (i : Fin (A.bridge B 0 0).size) :
    ends (A.bridge B 0 0) i = if h : i.val<A.size then ends A ⟨i.val,h⟩
      else if g : i.val=A.size then (0,A.size+1) else
      let p := ends B ⟨i.val-(A.size+1),by have hi := i.isLt; change i.val<A.size+1+B.size at hi; omega⟩
      (A.size+1+p.1,A.size+1+p.2) := by
  induction i using (Fin.addCases (m:=A.size+1) (n:=B.size)) with
  | left i =>
    induction i using Fin.lastCases with
    | last => simp [ends,RootedPattern.bridge]
    | cast i => simp [ends,RootedPattern.bridge,i.isLt]
  | right i =>
    have h : ¬A.size+1+i.val<A.size := by omega
    have k : A.size+1+i.val≠A.size := by omega
    simp [ends,RootedPattern.bridge,h,k]

private def stub (m : Nat) := if m=1 then 2 else 1
private def oldParent (m l i : Nat) :=
  if i=m+l+6 then m+l+4
  else if l≤3 then (if i=2 ∨ i=4 then 0 else i)
  else if i=m+stub m+2 then m+stub m else if i=m+stub m+4 then 0 else i

private theorem oldSize (m l : Nat) : (two_ends_bridge m l).size=m+l+8 := by
  by_cases short : l≤3
  · rw [two_ends_bridge,ite_eq_left short]; change 4+m+l+4=m+l+8; omega
  · rw [two_ends_bridge,ite_eq_right short]
    change stub m+m+4+1+(0+(l-stub m-1)+4)=_
    unfold stub; split <;> omega

private theorem oldRoot (m l : Nat) : (two_ends_bridge m l).root.val=if l≤3 then 4+m else stub m := by
  by_cases h : l≤3
  · rw [two_ends_bridge,ite_eq_left h,ite_eq_left h]
  · rw [two_ends_bridge,ite_eq_right h,ite_eq_right h]; rfl

private theorem oldEdges (m l : Nat) (i : Fin (two_ends_bridge m l).size) :
    ends (two_ends_bridge m l) i = (oldParent m l i.val,i.val+1) := by
  by_cases short : l≤3
  · revert i; rw [two_ends_bridge,ite_eq_left short]; intro i
    change ((if i.val=2 ∨ i.val=4 then (0 : Fin (4+m+l+4+1)) else if i.val=4+m+l+2 then ⟨4+m+l,by omega⟩ else i.castSucc).val,i.val+1)=_
    unfold oldParent; simp only [short,ite_true]; grind
  · revert i; rw [two_ends_bridge,ite_eq_right short]; intro i
    let B := (two_short_spider m (stub m)).bridge (two_short_spider (l-stub m-1) 0) 0 0
    revert i; change ∀ i : Fin B.size, ends B i=(oldParent m l i.val,i.val+1); intro i
    unfold B
    rw [bridgeIndices (two_short_spider m (stub m)) (two_short_spider (l-stub m-1) 0) i]
    have ht : stub m≤2 := by unfold stub; split <;> omega
    simp only [ends,two_short_spider,TwoShortInternal.parent,Fin.val_succ,oldParent,short,ite_false]
    split <;> (repeat' split) <;> simp_all <;> omega

private def twoCoord (m l i : Nat) : Coord :=
  if i>m+l+8 then (m,4,i-(m+l+8))
  else if i>m+l+6 then (m+l,4,i-(m+l+6))
  else if i>m+l+4 then (m+l,3,i-(m+l+4))
  else if l≤3 then
    (if i≤2 then (0,3,i) else if i≤4 then (0,4,i-2) else (i-4,0,0))
  else let k := m+stub m
       if i≤k then (k-i,0,0) else if i≤k+2 then (0,3,i-k)
       else if i≤k+4 then (0,4,i-(k+2)) else (i-4,0,0)

private def twoIndex (m l : Nat) (p : Coord) :=
  let k := m+stub m
  if p.2.2=0 then
    (if l≤3 then (if p.1=0 then 0 else 4+p.1)
     else (if p.1≤k then k-p.1 else p.1+4))
  else if p.1=m then m+l+8+p.2.2
  else if p.1=m+l then m+l+4+(if p.2.1=3 then 0 else 2)+p.2.2
  else (if l≤3 then 0 else k)+(if p.2.1=3 then 0 else 2)+p.2.2

private theorem allEdges (m l c : Nat) (i : Fin ((two_ends_bridge m l).addPath c).size) :
    ends ((two_ends_bridge m l).addPath c) i =
      (if i.val<m+l+8 then oldParent m l i.val
       else if i.val=m+l+8 then (if l≤3 then 4+m else stub m) else i.val,i.val+1) := by
  rw [pathEnds]
  split <;> rename_i h
  · rw [oldEdges]; simp only [ite_eq_left (show i.val<m+l+8 by simpa only [oldSize] using h)]
  · have g : ¬i.val<m+l+8 := by simpa only [oldSize] using h
    simp only [oldSize,oldRoot,ite_eq_right g]

set_option maxHeartbeats 1000000 in
def twoEndLayout (m l c : Nat) (hm : 0<m) (hl : 0<l) (hc : 0<c) :
    Layout 2 2 m c l 2 2 ((two_ends_bridge m l).addPath c) := by
  let Q := (two_ends_bridge m l).addPath c
  let v := twoCoord m l
  let inv := twoIndex m l
  have sz : Q.size=m+l+8+c := (pathSize _ c).trans (congrArg (·+c) (oldSize m l))
  have stubBound : 1≤stub m ∧ stub m≤2 := by unfold stub; split <;> omega
  have back (i : Nat) (hi : i≤Q.size) : inv (v i)=i := by
    rw [sz] at hi
    dsimp only [v,twoCoord]
    layout_cases
    all_goals dsimp only [inv,twoIndex]; layout_cases <;> omega
  have respect (x y : Coord) (h : same x y) : inv x=inv y := by
    rcases h with ⟨h,k,z | eq⟩ <;> dsimp [inv,twoIndex] <;> grind
  refine ⟨v,?_,fun i j a b h => (back i a).symm.trans ((respect _ _ h).trans (back j b)),?_,?_⟩
  · intro i hi; rw [sz] at hi
    dsimp only [v,twoCoord]
    layout_cases
    all_goals dsimp only [valid,lengthAt]; layout_cases <;> omega
  · rintro ⟨u,j,t⟩ h
    change u≤m+l ∧ j<5 ∧ t≤lengthAt 2 2 m c l 2 2 u j at h
    rcases h with ⟨hu,hj,ht⟩
    refine ⟨inv (u,j,t),?_,?_⟩
    · rw [sz]; dsimp only [inv,twoIndex]; layout_cases
      all_goals dsimp only [lengthAt] at ht; (repeat' split at ht) <;> omega
    · rcases lengthCases ht with z | f | f | f | f | f
      all_goals dsimp only [inv,twoIndex]; layout_cases
      all_goals dsimp only [v,twoCoord]; layout_cases
      all_goals dsimp only [same]; omega
  · intro i
    have b := i.isLt; change i.val<Q.size at b; have hi : i.val<m+l+8+c := by omega
    change forward (v (ends Q i).1) (v (ends Q i).2) ∨ forward (v (ends Q i).2) (v (ends Q i).1)
    rw [allEdges]; dsimp only [oldParent]
    layout_cases
    all_goals dsimp only [v,twoCoord]; layout_cases
    all_goals dsimp only [forward]; omega

end GracefulTrees.TripleLayout
