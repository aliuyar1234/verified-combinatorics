import GracefulTrees.TriplePatternIndices
import GracefulTrees.TwoEnds

namespace GracefulTrees
namespace TripleLayout

abbrev joinedTriple (a b m c l d e : Nat) :=
  let Q := (internalThreeSpider a b m c).addPath l
  (junctionPath d e).joinAt Q.zeroFirst (junctionPath d e).root

private def coreCoord (a b m c x : Nat) : Coord :=
  if x≤a then (0,3,x)
  else if x≤a+b then (0,4,x-a)
  else if x≤a+b+m then (x-(a+b),0,0)
  else if x≤a+b+m+c then (m,4,x-(a+b+m))
  else (m+(x-(a+b+m+c)),0,0)

private def joinedCoord (a b m c l d e i : Nat) : Coord :=
  if i≤d then (m+l,3,d-i)
  else if i≤d+e then (m+l,4,i-d)
  else coreCoord a b m c (if i=d+e+(a+b+m+c+l) then 0 else i-(d+e))

private def joinedIndex (a b m c l d e : Nat) (p : Coord) :=
  if p.1=m+l then (if p.2.2=0 then d else if p.2.1=3 then d-p.2.2 else d+p.2.2)
  else let x := if p.2.2=0 then
                  (if p.1=0 then 0 else if p.1≤m then a+b+p.1 else a+b+m+c+(p.1-m))
                else if p.1=0 then (if p.2.1=3 then p.2.2 else a+p.2.2)
                else a+b+m+p.2.2
       d+e+(if x=0 then a+b+m+c+l else x)


private theorem joinedEdges (a b m c l d e : Nat) (hm : 0<m) (hl : 0<l) (i : Fin (joinedTriple a b m c l d e).size) :
    let N := a+b+m+c+l
    let put (x : Nat) := if x=N then d else if x=0 then d+e+N else d+e+x
    let k := i.val-(d+e)
    ends (joinedTriple a b m c l d e) i = if i.val<d+e then (i.val,i.val+1)
      else (put (if k=a ∨ k=a+b then 0 else if k=a+b+m+c then a+b+m else k),put (k+1)) := by
  intro N put k
  let Q := (internalThreeSpider a b m c).addPath l
  have qr : Q.root.val=N := by rw [pathRoot,ite_eq_right (by omega)]; change a+b+(m+c)+l=N; dsimp [N]; omega
  have qs : Q.size=N := by rw [pathSize]; change a+b+(m+c)+l=N; dsimp [N]; omega
  have putEq (x : Fin (Q.size+1)) :
      (rightVertex (junctionPath d e) Q.zeroFirst (junctionPath d e).root (swapRoot Q x)).val=put x := by
    by_cases a : x=Q.root
    · subst x; simp [swapRoot,rightVertex,leftVertex,put,qr,junctionPath]
    · by_cases b : x=0
      · subst x
        have z : N≠0 := by dsimp [N]; omega
        simp (disch := omega) [swapRoot,rightVertex,put,qr,junctionPath,a,Ne.symm z,z]
      · have ax : x.val≠N := by intro h; apply a; exact Fin.ext (h.trans qr.symm)
        have bx : x.val≠0 := fun h => b (Fin.ext h)
        simp [swapRoot,rightVertex,put,junctionPath,a,b,ax,bx]
  have hi : i.val<d+e+Q.size := i.isLt
  by_cases h : i.val<d+e
  · simp [ends,joinedTriple,RootedPattern.joinAt,h,leftVertex,junctionPath]
  · let j : Fin Q.size := ⟨k,by dsimp [k]; omega⟩
    have link : ends (joinedTriple a b m c l d e) i =
        (put (Q.edge j).1.val,put (Q.edge j).2.val) := by
      dsimp only [ends,joinedTriple,RootedPattern.joinAt,junctionPath,RootedPattern.zeroFirst]
      rw [dite_eq_right h]; exact Prod.ext (putEq _) (putEq _)
    have path := pathEnds (internalThreeSpider a b m c) l j
    change ends Q j=_ at path
    have pair : ends Q j=(if k=a ∨ k=a+b then 0 else if k=a+b+m+c then a+b+m else k,k+1) := by
      rw [path]
      by_cases low : k<a+b+(m+c)
      · have u : j.val<(internalThreeSpider a b m c).size := low
        rw [dite_eq_left u]
        have ne : k≠a+b+m+c := by omega
        by_cases hub : k=a ∨ k=a+b <;>
          simp only [ends,internalThreeSpider,threeArmSpider,show j.val=k from rfl,hub,
            ne,ite_true,ite_false,Fin.val_zero,Fin.val_castSucc,Fin.val_succ]
      · have u : ¬j.val<(internalThreeSpider a b m c).size := low
        rw [dite_eq_right u]
        have nh : ¬(k=a ∨ k=a+b) := by omega
        rw [ite_eq_right nh]
        change (if k=a+b+(m+c) then a+b+m else k,k+1)=(if k=a+b+m+c then a+b+m else k,k+1)
        rw [Nat.add_assoc (a+b) m c]
    rw [ite_eq_right h,link]
    exact congrArg (fun p : Nat × Nat => (put p.1,put p.2)) pair

set_option maxHeartbeats 1000000 in
def joinedLayout {a b m c l d e : Nat}
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hc : 0<c) (hl : 0<l) (he : 0<e) :
    Layout a b m c l d e (joinedTriple a b m c l d e) := by
  let Q := joinedTriple a b m c l d e
  let v := joinedCoord a b m c l d e
  let inv := joinedIndex a b m c l d e
  have sz : Q.size=d+e+(a+b+m+c+l) := by
    change d+e+((internalThreeSpider a b m c).addPath l).size=_
    rw [pathSize]; change d+e+(a+b+(m+c)+l)=_; omega
  have back (i : Nat) (hi : i≤Q.size) : inv (v i)=i := by
    rw [sz] at hi
    dsimp only [v,joinedCoord]
    layout_cases
    all_goals try dsimp only [coreCoord]; layout_cases
    all_goals dsimp only [inv,joinedIndex]; layout_cases <;> omega
  have respect (x y : Coord) (h : same x y) : inv x=inv y := by
    rcases h with ⟨h,k,z | eq⟩ <;> dsimp [inv,joinedIndex] <;> grind
  refine ⟨v,?_,fun i j a b h => (back i a).symm.trans ((respect _ _ h).trans (back j b)),?_,?_⟩
  · intro i hi; rw [sz] at hi
    dsimp only [v,joinedCoord]
    layout_cases
    all_goals try dsimp only [coreCoord]; layout_cases
    all_goals dsimp only [valid,lengthAt]; layout_cases <;> omega
  · rintro ⟨u,j,t⟩ h
    change u≤m+l ∧ j<5 ∧ t≤lengthAt a b m c l d e u j at h
    rcases h with ⟨hu,hj,ht⟩
    refine ⟨inv (u,j,t),?_,?_⟩
    · rw [sz]; dsimp only [inv,joinedIndex]; layout_cases
      all_goals dsimp only [lengthAt] at ht; (repeat' split at ht) <;> omega
    · rcases lengthCases ht with z | f | f | f | f | f
      all_goals dsimp only [inv,joinedIndex]; layout_cases
      all_goals dsimp only [v,joinedCoord]; layout_cases
      all_goals try dsimp only [coreCoord]; layout_cases
      all_goals dsimp only [same]; omega
  · intro i
    have h := i.isLt; change i.val<Q.size at h; have hi : i.val<d+e+(a+b+m+c+l) := by omega
    have edge := joinedEdges a b m c l d e hm hl i
    change forward (v (ends Q i).1) (v (ends Q i).2) ∨ forward (v (ends Q i).2) (v (ends Q i).1)
    rw [edge]
    layout_cases
    all_goals dsimp only [v,joinedCoord]; layout_cases
    all_goals try dsimp only [coreCoord]; layout_cases
    all_goals dsimp only [forward]; omega

end TripleLayout
end GracefulTrees
