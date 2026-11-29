import GracefulTrees.LongExterior
import GracefulTrees.EqualArms

namespace GracefulTrees
open PathArithmetic

/-- Some numbering of the labels gives the requested value at v.
The index carrying zero can be anywhere. -/
def PrescribedVertex (P : RootedPattern) (v : Fin (P.size+1)) (x : Nat) :=
  ∃ z, ∃ F : RootedLabeling {P with root := z}, (F.label v).val=x

private theorem hits {n : Nat} (f : Fin n → Fin n) (inj : ∀ i j, f i=f j → i=j) (x : Fin n) :
    ∃ i, f i=x := by
  let all := List.finRange n
  have nd : (all.map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h e => h (inj _ _ e))
  by_cases hx : x ∈ all.map f
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp hx; exact ⟨i,hi⟩
  · have lim := (List.nodup_cons.mpr ⟨hx,nd⟩).length_le_of_subset (l₂:=all) (fun _ _ => List.mem_finRange _)
    simp [all] at lim; omega

theorem PrescribedVertex.complement {P v x} (h : PrescribedVertex P v x) :
    PrescribedVertex P v (P.size-x) := by
  obtain ⟨z,F,h⟩ := h
  obtain ⟨w,e⟩ := hits F.label F.inj (Fin.last P.size)
  let H := F.atMaximum w (congrArg Fin.val e)
  exact ⟨w,H,by change (F.label v).rev.val=P.size-x; simp [Fin.rev,h]⟩

private theorem pathSequence {k : Nat} {f : Seq} (H : Good (k+1) f) :
    ∃ z, ∃ L : RootedLabeling {(junctionPath k 0) with root := z}, ∀ i, (L.label i).val=f i.val := by
  let l (i : Fin (k+1)) : Fin (k+1) := ⟨f i.val,H.bound _ i.isLt⟩
  have inj (i j : Fin (k+1)) (e : l i=l j) := Fin.ext (H.inj _ _ i.isLt j.isLt (congrArg Fin.val e))
  obtain ⟨z,h⟩ := hits l inj 0
  refine ⟨z,⟨l,inj,h,?_,?_⟩,fun _ => rfl⟩
  · intro i; have hi : i.val<k := i.isLt
    have ne : f i.val≠f (i.val+1) := fun eq => by
      have := H.inj _ _ (by omega) (by omega) eq; omega
    change 0 < absDiff (f i.val) (f (i.val+1)); unfold absDiff; split <;> omega
  · intro i j eq; exact Fin.ext (H.distinct _ _ (by have h : i.val<k := i.isLt; omega)
        (by have h : j.val<k := j.isLt; omega) eq)

abbrev tipPrefixPattern (P : RootedPattern) (v : Fin (P.size+1)) (k : Nat) :=
  (junctionPath k 0).bridge P (Fin.last k) v

/-- Adding a path with k+1 new vertices can preserve the prescribed tip value. -/
theorem prescribed_tip_prefix {P : RootedPattern} {v : Fin (P.size+1)} {r : Nat}
    (base : PrescribedVertex P v r) (k : Nat) (low : r≤k/2) (ok : r=0 ∨ k+1≠4*r+1) :
    PrescribedVertex (tipPrefixPattern P v k) (Fin.castAdd (P.size+1) (0 : Fin (k+1))) r := by
  obtain ⟨f,H,C,start,last⟩ := alphaStartEnds (k+1) r (by omega) (by simpa using low) ok
  obtain ⟨z,F,hf⟩ := pathSequence H
  let A : RootedPattern := {(junctionPath k 0) with root := z}
  let t : Fin (k+1) := ⟨k/2,by omega⟩
  have cut : CrossesCut F t.val := by
    intro i
    change Cross (k/2) (F.label i.castSucc).val (F.label i.succ).val
    rw [hf,hf]
    simpa using C i.val (by have h : i.val<k := i.isLt; omega)
  have hv : (F.label (Fin.last k)).val=lastLabel (k+1) r := by rw [hf]; simpa using last
  obtain ⟨w,G,val⟩ : PrescribedVertex P v (if (k+1)%2=1 then P.size-r else r) := by
    split <;> first | exact base.complement | exact base
  have lim : r ≤ P.size := by obtain ⟨_,R,h⟩ := base; have hi : (R.label v).val < P.size+1 := (R.label v).isLt; omega
  let J := F.bridge G t cut (Fin.last k) v (by
    rw [hv,val]; simp only [lastLabel,Nat.add_sub_cancel,t]
    unfold absDiff; (repeat' split) <;> omega)
  refine ⟨(A.bridge {P with root := w} (Fin.last k) v).root,J,?_⟩
  rw [RootedLabeling.bridge_left_val,hf]
  simp [start,low,t]

/-- Attach a continuation with c edges at the new zero and connect it by one
edge to an arbitrary component whose attachment vertex can carry c/2. -/
theorem short_middle_of_prescribed {P : RootedPattern} (v : Fin (P.size+1)) (c : Nat)
    (base : PrescribedVertex P v (c/2)) :
    Nonempty (RootedLabeling ((junctionPath c 0).bridge P (Fin.last c) v)) := by
  let f := rev (c+1) (zig (c+1))
  have H := revGood (zigGood (c+1))
  have C := revAlpha (zigAlpha (c+1))
  obtain ⟨z,L,h⟩ := pathSequence H
  have zero : f c=0 := by simp [f,rev,zig]
  have endZero : L.label (Fin.last c)=0 := Fin.ext ((h _).trans zero)
  let F : RootedLabeling (junctionPath c 0) := ⟨L.label,L.inj,endZero,L.positive,L.distinct⟩
  let t : Fin (c+1) := ⟨c/2,by omega⟩
  have cut : CrossesCut F t.val := by
    intro i; change Cross _ (L.label i.castSucc).val (L.label i.succ).val
    rw [h,h]; exact C i.val (by have hi : i.val<c := i.isLt; omega)
  obtain ⟨_,G,g⟩ := base.complement
  have lim : c/2≤P.size := by obtain ⟨_,R,h⟩ := base; have hi : (R.label v).val<P.size+1 := (R.label v).isLt; omega
  exact ⟨F.bridge G t cut (Fin.last c) v (by
    change absDiff (if (L.label (Fin.last c)).val≤t.val then _ else _) (t.val+1+(G.label v).val)=P.size+1
    simp [F,endZero,t,g,absDiff]; omega)⟩

/-- Attach the exterior-arm junction directly when the path from the hub
to zero has d+1 edges. Its required label depends only on c and the parity of d. -/
theorem direct_spine_of_prescribed {P : RootedPattern} (v : Fin (P.size+1)) (d c : Nat)
    (hc : 2≤c) (low : d/2≤(c-1)/2) (ok : d/2=0 ∨ c≠4*(d/2)+1)
    (base : PrescribedVertex P v (if d%2=0 then c/2 else c-c/2)) :
    Nonempty (RootedLabeling ((junctionPath d c).bridge P 0 v)) := by
  let r := d/2
  obtain ⟨g,G,D,start⟩ := alphaStart c r (by omega) low ok
  let f := rev (d+1) (zig (d+1))
  have C : Alpha (d+1) f r := by simpa [r,f] using revAlpha (zigAlpha (d+1))
  have zero : f d=0 := by simp [f,rev,zig]
  let s := graft (d+1) c r f (comp c g)
  let t := r+c/2
  have eq : d+c+1=d+1+c := by omega
  have valid : Good (d+c+1) s := by
    rw [eq]; apply graftGood (revGood (zigGood (d+1))) (compGood G) C (by dsimp [r]; omega) (by omega)
    change absDiff (lift r c (f (d+1-1))) (r+1+comp c g 0)=c
    simp [zero,lift,comp,start,absDiff]; dsimp [r] at *; omega
  have alpha : Alpha (d+c+1) s t := by
    rw [eq,show t=r+1+(c-2-(c-1)/2) by dsimp [t]; omega]
    apply graftAlpha C (compAlpha G D) (by omega)
    left; simp [zero,comp,start]; dsimp [r] at *; omega
  obtain ⟨z,L,h⟩ := pathSequence valid
  let Q := junctionPath d c
  let F : RootedLabeling Q := ⟨L.label,L.inj,Fin.ext (by
    rw [h]; change s d=0; simp [s,graft,zero,lift]),L.positive,L.distinct⟩
  let k : Fin (d+c+1) := ⟨t,by dsimp [t,r]; omega⟩
  have cut : CrossesCut F k.val := by
    intro i; change Cross t (L.label i.castSucc).val (L.label i.succ).val
    rw [h,h]; exact alpha i.val (by have hi : i.val<d+c := i.isLt; omega)
  have first : (F.label 0).val = if d%2=0 then r else d-r+c := by
    change (L.label 0).val=_; rw [h]; change s 0=_
    simp [s,graft,f,rev,zig,lift,r]; (repeat' split) <;> omega
  by_cases even : d%2=0
  · have b : PrescribedVertex P v (c/2) := by simpa [even] using base
    obtain ⟨_,G,val⟩ := b.complement
    have bound : c/2≤P.size := by obtain ⟨_,R,h⟩ := b; have hi : (R.label v).val<P.size+1 := (R.label v).isLt; omega
    refine ⟨F.bridge G k cut 0 v ?_⟩
    rw [first,val]; simp [even,k,t,absDiff]; (repeat' split) <;> omega
  · obtain ⟨_,G,val⟩ := base
    refine ⟨F.bridge G k cut 0 v ?_⟩
    rw [first,val]; simp [even,k,t,r,absDiff]; (repeat' split) <;> omega

/-- A spider with arms j, a, and b+1. The endpoint of the j-arm can carry r.
For j=0 the prescribed vertex is the junction of the two exterior arms. -/
theorem exterior_graft_prescribed_tip (a j b r : Nat) (low : r≤(a+j)/2)
    (ok : r=0 ∨ a+j+1≠4*r+1) (room : (a+j)/2≤b) :
    let u : Fin (a+j+1) := ⟨j,by omega⟩
    PrescribedVertex ((junctionPath (a+j) 0).bridge (junctionPath b 0) u 0)
      (Fin.castAdd (b+1) (0 : Fin (a+j+1))) r := by
  let n := a+j
  obtain ⟨f,H,C,start⟩ := alphaStart (n+1) r (by omega) (by simpa [n] using low) (by simpa [n] using ok)
  obtain ⟨z,F,h⟩ := pathSequence H
  let u : Fin (n+1) := ⟨j,by dsimp [n]; omega⟩
  let t : Fin (n+1) := ⟨n/2,by omega⟩
  have cut : CrossesCut F t.val := by
    intro i; change Cross _ (F.label i.castSucc).val (F.label i.succ).val
    rw [h,h]; simpa [t] using C i.val (by have hi : i.val<n := i.isLt; omega)
  have upper : (F.label u).val<n+1 := (F.label u).isLt
  obtain ⟨G,retain⟩ := alpha_attach_long_arm_labels F t cut u b
    (by dsimp [t,n]; omega) (by dsimp [t,n] at *; omega)
  have eq : (F.label 0).val=r := (h _).trans start
  exact ⟨_,G,(retain 0 (by rw [eq]; exact low)).trans eq⟩

/-- Start the j-arm at the cut of an inverted zigzag. The hub, j positions
later, is within floor(j/2) of the cut on its own side. -/
theorem cut_start_spider_tip (a j b : Nat) (room : j/2≤b) :
    let u : Fin (a+j+1) := ⟨j,by omega⟩
    PrescribedVertex ((junctionPath (a+j) 0).bridge (junctionPath b 0) u 0)
      (Fin.castAdd (b+1) (0 : Fin (a+j+1))) ((a+j)/2) := by
  let n := a+j+1
  let t := (a+j)/2
  have C : Alpha n (zig n) t := by simpa [n,t] using zigAlpha n
  have H := invGood (zigGood n) C (by dsimp [t,n]; omega)
  obtain ⟨z,F,val⟩ := pathSequence H
  let u : Fin (a+j+1) := ⟨j,by omega⟩
  let k : Fin (a+j+1) := ⟨t,by dsimp [t]; omega⟩
  have cut : CrossesCut F k.val := by
    intro i; change Cross t (F.label i.castSucc).val (F.label i.succ).val
    rw [val,val]; exact invAlpha (zigGood n) C _ (by have hi : i.val<a+j := i.isLt; dsimp [n]; omega)
  have hub : (F.label u).val=if j%2=0 then t-j/2 else t+1+j/2 := by
    rw [val]; change inv n t (zig n) j=_
    dsimp [inv,zig,n,t]; (repeat' split) <;> omega
  obtain ⟨G,retain⟩ := alpha_attach_long_arm_labels F k cut u b
    (by rw [hub]; change t≤_; split <;> omega)
    (by rw [hub]; change _≤t+b+1; split <;> omega)
  have first : (F.label 0).val=t := by rw [val]; simp [inv,zig]
  exact ⟨_,G,(retain 0 (by rw [first]; exact Nat.le_refl _)).trans first⟩

/-- A reversed zigzag puts r at position a, with zero exactly 2r positions
later. The remaining path starts at the value needed to close the gap. -/
theorem prescribed_junction_small (a b r : Nat) (room : a/2+3*r < b) :
    PrescribedVertex (junctionPath a b) (junctionPath a b).root r := by
  let p := a+2*r+1
  let n := b-2*r
  let t := (p-1)/2
  let f := rev p (zig p)
  have C := revAlpha (zigAlpha p)
  obtain ⟨g,G,start⟩ := ordinaryStart n (n-1-t) (by dsimp [p,n,t]; omega)
  have last : f (p-1)=0 := by simp [f,rev,zig]
  have eq : a+b+1=p+n := by dsimp [p,n]; omega
  let s := graft p n t f g
  have V : Good (a+b+1) s := by
    rw [eq]; apply graftGood (revGood (zigGood p)) G C (by dsimp [t,p]; omega) (by dsimp [n]; omega)
    change absDiff (lift t n (f (p-1))) (t+1+g 0)=n; rw [last,start]; simp [lift,absDiff]; dsimp [t,p,n] at *; omega
  obtain ⟨z,F,h⟩ := pathSequence V
  let Q := junctionPath a b
  let L : RootedLabeling {Q with root := z} := ⟨F.label,F.inj,F.zero,F.positive,F.distinct⟩
  refine ⟨z,L,?_⟩
  change (F.label Q.root).val=r
  rw [h]
  change graft p n t f g a=r
  have inside : a<p := by dsimp [p]; omega
  have atHub : f a=r := by
    unfold f rev; rw [show p-1-a=2*r by dsimp [p]; omega]
    unfold zig; split <;> omega
  simp [graft,inside,atHub,lift,show r≤t by dsimp [t,p]; omega]

/-- Join two alpha paths at the exterior junction, then invert both bands.
Before inversion the junction carries s. Afterwards it carries the cut minus s. -/
theorem prescribed_junction_reflected (a b s : Nat) (hb : 2≤b)
    (low : s≤a/2) (okA : s=0 ∨ a+1≠4*s+1)
    (room : a/2-s≤(b-1)/2) (okB : a/2-s=0 ∨ b≠4*(a/2-s)+1) :
    PrescribedVertex (junctionPath a b) (junctionPath a b).root
      (a/2+1+(b-2-(b-1)/2)-s) := by
  let t := a/2
  let u := t-s
  obtain ⟨f,H,C,first⟩ := alphaStart (a+1) s (by omega) (by simpa using low) okA
  obtain ⟨g,G,D,start⟩ := alphaStart b u (by omega) room okB
  let l := rev (a+1) f
  have last : l a=s := by simpa [l,rev] using first
  have cross : Alpha (a+1) l t := by simpa [t,l] using revAlpha C
  let path := graft (a+1) b t l (comp b g)
  let cut := t+1+(b-2-(b-1)/2)
  have size : a+b+1=a+1+b := by omega
  have valid : Good (a+b+1) path := by
    rw [size]; apply graftGood (revGood H) (compGood G) cross (by dsimp [t]; omega) (by omega)
    change absDiff (lift t b (l (a+1-1))) (t+1+comp b g 0)=b
    simp [last,lift,comp,start,show s≤t from low,absDiff]; dsimp [u,t] at *; split <;> omega
  have alpha : Alpha (a+b+1) path cut := by
    rw [size]; apply graftAlpha cross (compAlpha G D) (by omega)
    left; simp [last,comp,start]; dsimp [u,t] at *; omega
  have hub : path a=s := by simp [path,graft,lift,last,low,t]
  have inverted := invGood valid alpha (by dsimp [cut,t]; omega)
  obtain ⟨z,F,h⟩ := pathSequence inverted
  let Q := junctionPath a b
  let L : RootedLabeling {Q with root := z} := ⟨F.label,F.inj,F.zero,F.positive,F.distinct⟩
  refine ⟨z,L,?_⟩
  change (F.label Q.root).val=cut-s
  rw [h]; change inv (a+b+1) cut path a=cut-s
  simp [inv,hub,show s≤cut by dsimp [cut,t]; omega]

/-- For a small continuation and sufficiently long middle segment, the
prescribed label comes directly from the junction of the exterior-arm path. -/
theorem short_middle_spider_zero (a b c k : Nat) (room : a/2+3*(c/2)<b)
    (low : c/2≤k/2) (ok : c/2=0 ∨ k+1≠4*(c/2)+1) :
    let B := junctionPath a b
    Nonempty (RootedLabeling ((junctionPath c 0).bridge (tipPrefixPattern B B.root k)
      (Fin.last c) (Fin.castAdd (B.size+1) (0 : Fin (k+1))))) :=
  short_middle_of_prescribed _ c (prescribed_tip_prefix (prescribed_junction_small a b (c/2) room) k low ok)

/-- Start at a zero-labeled tip of an r-edge component. Complementing supplies
r at that tip. The middle segment adds k+1 vertices, then one joining edge. -/
theorem short_middle_from_zero_tip {B : RootedPattern} (G : RootedLabeling B)
    (c k : Nat) (size : B.size=c/2) (low : c/2≤k/2) (ok : c/2=0 ∨ k+1≠4*(c/2)+1) :
    Nonempty (RootedLabeling ((junctionPath c 0).bridge (tipPrefixPattern B B.root k)
      (Fin.last c) (Fin.castAdd (B.size+1) (0 : Fin (k+1))))) := by
  have h : PrescribedVertex B B.root 0 := ⟨B.root,G,congrArg Fin.val G.zero⟩
  have base : PrescribedVertex B B.root (c/2) := by simpa [size] using h.complement
  exact short_middle_of_prescribed _ c (prescribed_tip_prefix base k low ok)

end GracefulTrees
