import GracefulTrees.TwoShortInternal
import GracefulTrees.Bridge
import GracefulTrees.BridgeJoin

namespace GracefulTrees.TwoShortInternal
open PathArithmetic

private def Arr (xs : List Nat) (i : Nat) := xs[i]?.getD 0

private theorem pathOf {p f} (h : (∀ i : Fin p, f i<p) ∧
    (∀ i j : Fin p, f i=f j → i=j) ∧ (∀ i j : Fin (p-1), weight f i=weight f j → i=j)) :
    Good p f :=
  ⟨fun i hi => h.1 ⟨i,hi⟩,fun i j hi hj eq => congrArg Fin.val (h.2.1 ⟨i,hi⟩ ⟨j,hj⟩ eq),
    fun i j hi hj eq => congrArg Fin.val (h.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ eq)⟩

private def MiddlePath (p : Nat) := ∃ f, Good p f ∧ f 0=4 ∧ f (p-1)=p/2

private theorem midPath (p : Nat) (hp : 10≤p) : MiddlePath p := by
  by_cases small : p≤19
  · have cases : p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 ∨ p=19 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Arr [4,0,9,1,8,2,7,6,3,5],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,10,0,9,1,8,7,2,6,3,5],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,11,0,10,1,9,3,8,7,5,2,6],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,12,0,11,1,10,3,9,5,2,7,8,6],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,13,0,12,1,11,3,9,2,5,10,6,8,7],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,14,0,13,1,12,3,11,5,8,6,10,9,2,7],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,15,0,14,1,13,3,12,5,11,6,2,10,7,9,8],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,16,0,15,1,14,3,13,5,12,6,10,7,2,11,9,8],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,17,0,16,1,15,3,14,5,13,6,12,2,7,11,8,10,9],pathOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [4,18,0,17,1,16,3,15,5,14,6,13,2,8,12,7,10,11,9],pathOf (by decide),rfl,rfl⟩
  let n := p-10
  obtain ⟨g,G,start,tip⟩ := midPath n (by dsimp [n]; omega)
  let block := inv 10 4 (zig 10)
  have C : Alpha 10 block 4 := invAlpha (zigGood 10) (zigAlpha 10)
  let f := graft 10 n 4 block g
  have eq : p=10+n := by dsimp [n]; omega
  refine ⟨f,eq ▸ graftGood (invGood (zigGood 10) (zigAlpha 10) (by decide))
    G C (by decide) (by dsimp [n]; omega) ?_,rfl,?_⟩
  · change absDiff (lift 4 n 9) (4+1+g 0)=n; rw [start]; simp [lift,absDiff] <;> omega
  · change graft 10 n 4 block g (p-1)=p/2
    simp only [graft,ite_eq_right (show ¬p-1<10 by omega),show p-1-10=n-1 by dsimp [n]; omega,tip]
    dsimp [n]; omega
termination_by p
decreasing_by simp_wf; omega

private theorem midpoint {k} (hk : 16≤k) : Prescribed k ((k+4)/2) := by
  let p := k-6
  obtain ⟨g,G,start,last⟩ := midPath p (by dsimp [p]; omega)
  obtain ⟨f,F,C,h⟩ := one 6 (by decide)
  have V := extendValid F C (compGood G) (by dsimp [p]; omega) (by decide) (by
    change absDiff (5+1+comp p g 0) (lift 5 p (f 0))=p
    rw [h]; simp [comp,start,lift,absDiff]; dsimp [p]; (repeat' split) <;> omega)
  let l := extendTip p 5 (comp p g) f
  have eq : k=p+6 := by dsimp [p]; omega
  have val : l 0=5+(p+1)/2 := by
    simp [l,extendTip,concat,rev,comp,show 0<p by dsimp [p]; omega,last]; omega
  by_cases even : p%2=0
  · exact ⟨l,eq ▸ V,by rw [val]; dsimp [p] at *; omega⟩
  · exact ⟨comp (k+5) l,complementValid (eq ▸ V),by simp only [comp,val]; dsimp [p] at *; omega⟩

private theorem reflectAlpha {k f b} (F : Valid k f) (C : cutAt k f b) (hb : b<k+5) :
    Valid k (inv (k+5) b f) ∧ cutAt k (inv (k+5) b f) b := by
  have w (i : Nat) (hi : i<k+4) : wt k (inv (k+5) b f) i=k+5-wt k f i := by
    have a := F.bound (parent k i) (by unfold parent; split <;> omega)
    have z := F.bound (i+1) (by omega); have c := C i hi
    unfold Cross at c; unfold wt absDiff inv; (repeat' split) <;> omega
  constructor
  · constructor
    · intro i hi; have := F.bound _ hi; unfold inv; split <;> omega
    · intro i j hi hj eq; have := F.bound _ hi; have := F.bound _ hj
      apply F.inj _ _ hi hj; unfold inv at eq; split at eq <;> split at eq <;> omega
    · intro i hi; rw [w _ hi]; have := wtBound F hi; omega
    · intro i j hi hj eq; rw [w _ hi,w _ hj] at eq
      have := wtBound F hi; have := wtBound F hj; apply F.distinct _ _ hi hj; omega
  · intro i hi
    have := F.bound (parent k i) (by unfold parent; split <;> omega)
    have := F.bound (i+1) (by omega); have h := C i hi
    unfold Cross at *; unfold inv; (repeat' split) <;> omega

private theorem reflectedOne (k s : Nat) (hk : 3≤k) (eq : (k+4)/2=s+1) :
    ∃ f, Valid k f ∧ cutAt k f ((k+4)/2) ∧ f 0=s := by
  obtain ⟨f,F,C,h⟩ := one k hk
  obtain ⟨G,B⟩ := reflectAlpha F C (by omega)
  exact ⟨_,G,B,by simp [inv,h,eq]⟩

private theorem smallAlpha {k s} (hk : 16≤k) (hs : 0<s) (bound : 3*s≤(k+5)/2+2)
    (enough : 4*s+5≤k+5) : ∃ f, Valid k f ∧ cutAt k f ((k+4)/2) ∧ f 0=s := by
  by_cases unit : s=1
  · subst s; exact one k (by omega)
  let j := if k-(2*s-1)=4*s+1 then 2*s-2 else 2*s-1
  have choices : j=2*s-1 ∨ j=2*s-2 := by unfold j; split <;> omega
  have big : 3≤j := by unfold j; split <;> omega
  obtain ⟨g,G,B,z⟩ := reflectedOne j s big (by omega)
  let p := k-j
  have ok : p≠4*s+1 := by unfold p j; split <;> omega
  obtain ⟨f,F,C,h,last⟩ := alphaStartEnds p s (by dsimp [p]; omega) (by dsimp [p]; omega) (Or.inr ok)
  have eq : k=p+j := by dsimp [p]; omega
  have low : s≤(p-1)/2 := by dsimp [p]; omega
  have pos : 0<p := by dsimp [p]; omega
  rw [eq]
  by_cases odd : p%2=1
  · have CB : cutAt j (comp (j+5) g) (j+5-2-(j+4)/2) := by
      intro i hi
      have a := G.bound (parent j i) (by unfold parent; split <;> omega)
      have b := G.bound (i+1) (by omega); have c := B i hi
      unfold comp Cross at *; omega
    refine ⟨initialBlock p j ((p-1)/2) f (comp (j+5) g),prefixValid F C (complementValid G) (by omega) ?_,?_,?_⟩
    · simp only [Link,last,lastLabel,odd,ite_true,lift,comp,z,absDiff]; (repeat' split) <;> omega
    · rw [show (p+j+4)/2=(p-1)/2+1+(j+5-2-(j+4)/2) by omega]
      apply prefixAlpha C CB (by omega); left; simp [last,lastLabel,odd,comp,z] <;> omega
    · simp [initialBlock,concat,h,lift,low,pos]
  · refine ⟨initialBlock p j ((p-1)/2) f g,prefixValid F C G (by omega) ?_,?_,?_⟩
    · simp only [Link,last,lastLabel,odd,ite_false,lift,z,absDiff]; (repeat' split) <;> omega
    · rw [show (p+j+4)/2=(p-1)/2+1+(j+4)/2 by omega]
      apply prefixAlpha C B (by omega); right; simp [last,lastLabel,odd,z] <;> omega
    · simp [initialBlock,concat,h,lift,low,pos]

private def finiteTip : Nat → Nat → Seq
  | 1, 0 => Arr [0,5,1,4,3,2]
  | 1, 1 => Arr [1,5,0,3,4,2]
  | 1, 2 => Arr [2,0,5,1,3,4]
  | 2, 0 => Arr [0,6,1,5,2,3,4]
  | 2, 1 => Arr [1,3,0,6,2,5,4]
  | 2, 2 => Arr [2,3,0,6,4,5,1]
  | 2, 3 => Arr [3,4,0,6,1,2,5]
  | 3, 0 => Arr [0,7,1,6,2,5,4,3]
  | 3, 1 => Arr [1,2,5,0,7,3,6,4]
  | 3, 2 => Arr [2,6,1,7,0,3,5,4]
  | 3, 3 => Arr [3,6,2,0,7,1,5,4]
  | 4, 0 => Arr [0,8,1,7,2,6,3,4,5]
  | 4, 1 => Arr [1,4,6,5,0,8,2,7,3]
  | 4, 2 => Arr [2,7,5,4,0,8,1,6,3]
  | 4, 3 => Arr [3,4,7,5,0,8,1,6,2]
  | 4, 4 => Arr [4,2,7,3,0,8,1,6,5]
  | 5, 0 => Arr [0,9,1,8,2,7,3,6,5,4]
  | 5, 1 => Arr [1,7,6,3,5,0,9,2,8,4]
  | 5, 2 => Arr [2,8,6,3,7,0,9,1,5,4]
  | 5, 3 => Arr [3,6,8,2,7,0,9,1,4,5]
  | 5, 4 => Arr [4,3,8,5,7,0,9,1,6,2]
  | 6, 0 => Arr [0,10,1,9,2,8,3,7,4,5,6]
  | 6, 1 => Arr [1,8,5,3,7,6,0,10,2,9,4]
  | 6, 2 => Arr [2,5,4,9,3,7,0,10,1,8,6]
  | 6, 3 => Arr [3,9,4,2,6,7,0,10,1,8,5]
  | 6, 4 => Arr [4,9,6,5,3,7,0,10,1,8,2]
  | 6, 5 => Arr [5,4,7,9,2,6,0,10,1,8,3]
  | 7, 0 => Arr [0,11,1,10,2,9,3,8,4,7,6,5]
  | 7, 1 => Arr [1,7,5,6,9,4,8,0,11,2,10,3]
  | 7, 2 => Arr [2,10,5,6,8,4,7,0,11,1,9,3]
  | 7, 3 => Arr [3,6,7,5,10,4,8,0,11,1,9,2]
  | 7, 4 => Arr [4,5,10,3,6,2,8,0,11,1,9,7]
  | 7, 5 => Arr [5,6,4,10,7,3,8,0,11,1,9,2]
  | 8, 0 => Arr [0,12,1,11,2,10,3,9,4,8,5,6,7]
  | 8, 1 => Arr [1,8,5,7,6,10,4,9,0,12,2,11,3]
  | 8, 2 => Arr [2,6,8,7,4,11,3,9,0,12,1,10,5]
  | 8, 3 => Arr [3,7,6,8,5,11,4,9,0,12,1,10,2]
  | 8, 4 => Arr [4,6,7,3,11,8,2,9,0,12,1,10,5]
  | 8, 5 => Arr [5,7,8,4,11,6,3,9,0,12,1,10,2]
  | 8, 6 => Arr [6,5,11,3,8,4,2,9,0,12,1,10,7]
  | 9, 0 => Arr [0,13,1,12,2,11,3,10,4,9,5,8,7,6]
  | 9, 1 => Arr [1,11,7,6,8,5,10,3,9,0,13,2,12,4]
  | 9, 2 => Arr [2,8,9,5,7,4,12,3,10,0,13,1,11,6]
  | 9, 3 => Arr [3,12,8,6,7,4,9,2,10,0,13,1,11,5]
  | 9, 4 => Arr [4,12,7,6,8,5,9,3,10,0,13,1,11,2]
  | 9, 5 => Arr [5,8,6,12,3,4,9,2,10,0,13,1,11,7]
  | 9, 6 => Arr [6,9,8,3,7,5,12,4,10,0,13,1,11,2]
  | 10, 0 => Arr [0,14,1,13,2,12,3,11,4,10,5,9,6,7,8]
  | 10, 1 => Arr [1,12,7,8,6,9,5,11,3,10,0,14,2,13,4]
  | 10, 2 => Arr [2,9,5,10,8,7,4,13,3,11,0,14,1,12,6]
  | 10, 3 => Arr [3,13,7,6,9,4,8,10,2,11,0,14,1,12,5]
  | 10, 4 => Arr [4,13,7,8,6,9,5,10,3,11,0,14,1,12,2]
  | 10, 5 => Arr [5,8,6,2,9,10,4,13,3,11,0,14,1,12,7]
  | 10, 6 => Arr [6,7,10,8,3,9,5,13,4,11,0,14,1,12,2]
  | 10, 7 => Arr [7,2,6,9,8,10,4,13,3,11,0,14,1,12,5]
  | 11, 0 => Arr [0,15,1,14,2,13,3,12,4,11,5,10,6,9,8,7]
  | 11, 1 => Arr [1,13,3,8,9,7,10,6,12,4,11,0,15,2,14,5]
  | 11, 2 => Arr [2,8,9,7,10,6,11,4,14,3,12,0,15,1,13,5]
  | 11, 3 => Arr [3,14,7,9,8,5,11,6,10,2,12,0,15,1,13,4]
  | 11, 4 => Arr [4,10,5,8,6,7,14,3,11,2,12,0,15,1,13,9]
  | 11, 5 => Arr [5,10,6,9,7,8,14,4,11,3,12,0,15,1,13,2]
  | 11, 6 => Arr [6,10,9,7,2,8,11,4,14,3,12,0,15,1,13,5]
  | 11, 7 => Arr [7,6,11,8,10,3,9,5,14,4,12,0,15,1,13,2]
  | 12, 0 => Arr [0,16,1,15,2,14,3,13,4,12,5,11,6,10,7,8,9]
  | 12, 1 => Arr [1,14,3,9,8,10,7,11,6,13,4,12,0,16,2,15,5]
  | 12, 2 => Arr [2,9,8,10,7,11,6,12,4,15,3,13,0,16,1,14,5]
  | 12, 3 => Arr [3,15,7,10,8,9,5,12,6,11,2,13,0,16,1,14,4]
  | 12, 4 => Arr [4,11,5,8,10,6,7,15,3,12,2,13,0,16,1,14,9]
  | 12, 5 => Arr [5,11,6,10,7,9,8,15,4,12,3,13,0,16,1,14,2]
  | 12, 6 => Arr [6,11,10,7,9,2,8,12,4,15,3,13,0,16,1,14,5]
  | 12, 7 => Arr [7,12,9,8,6,10,3,11,5,15,4,13,0,16,1,14,2]
  | 12, 8 => Arr [8,10,11,7,2,9,6,12,4,15,3,13,0,16,1,14,5]
  | 13, 0 => Arr [0,17,1,16,2,15,3,14,4,13,5,12,6,11,7,10,9,8]
  | 13, 1 => Arr [1,16,0,17,3,14,2,15,5,9,8,10,7,13,4,12,6,11]
  | 13, 2 => Arr [2,15,1,16,0,17,5,12,4,13,3,14,8,6,11,7,9,10]
  | 13, 3 => Arr [3,14,4,13,5,12,0,17,1,16,2,15,9,11,6,10,8,7]
  | 13, 4 => Arr [4,14,5,13,6,12,1,16,0,17,3,15,2,7,11,8,9,10]
  | 13, 5 => Arr [5,12,4,13,3,14,2,15,1,16,0,17,11,6,10,7,8,9]
  | 13, 6 => Arr [6,10,7,9,8,13,4,12,5,11,1,17,0,15,2,16,3,14]
  | 13, 7 => Arr [7,10,8,9,5,12,6,11,3,17,0,16,1,13,4,14,2,15]
  | 13, 8 => Arr [8,9,7,13,10,6,11,3,12,5,16,4,14,0,17,1,15,2]
  | 14, 0 => Arr [0,18,1,17,2,16,3,15,4,14,5,13,6,12,7,11,8,9,10]
  | 14, 1 => Arr [1,17,0,18,3,15,2,16,5,12,6,14,4,13,8,11,7,10,9]
  | 14, 2 => Arr [2,16,1,17,0,18,5,14,6,13,3,15,4,10,12,7,11,9,8]
  | 14, 3 => Arr [3,15,4,14,5,13,0,18,1,17,2,16,9,10,6,12,7,8,11]
  | 14, 4 => Arr [4,14,5,13,6,12,1,17,0,18,3,15,2,16,11,7,10,9,8]
  | 14, 5 => Arr [5,14,6,13,3,15,4,17,2,16,0,18,1,7,12,8,11,10,9]
  | 14, 6 => Arr [6,13,5,11,7,12,9,10,8,17,4,14,3,15,0,18,1,16,2]
  | 14, 7 => Arr [7,12,8,11,9,10,4,14,5,13,6,17,0,18,2,16,1,15,3]
  | 14, 8 => Arr [8,11,9,10,6,13,7,12,4,16,3,14,5,15,1,17,2,18,0]
  | 14, 9 => Arr [9,13,6,12,7,8,10,2,11,14,4,17,3,15,0,18,1,16,5]
  | 15, 0 => Arr [0,19,1,18,2,17,3,16,4,15,5,14,6,13,7,12,8,11,10,9]
  | 15, 1 => Arr [1,18,0,19,3,16,2,17,5,14,4,15,7,13,6,11,8,12,9,10]
  | 15, 2 => Arr [2,17,1,18,0,19,5,14,6,13,3,16,4,15,9,7,12,8,10,11]
  | 15, 3 => Arr [3,17,2,18,1,19,0,13,6,14,5,15,4,16,10,12,7,11,9,8]
  | 15, 4 => Arr [4,16,5,15,6,14,7,13,0,19,1,18,2,17,3,8,12,9,10,11]
  | 15, 5 => Arr [5,14,6,13,3,16,4,15,1,17,2,19,0,18,12,7,11,8,9,10]
  | 15, 6 => Arr [6,14,5,15,4,16,3,17,2,18,1,19,0,7,13,8,12,9,10,11]
  | 15, 7 => Arr [7,12,8,11,9,10,4,15,5,14,6,13,1,19,0,17,2,18,3,16]
  | 15, 8 => Arr [8,11,9,10,6,13,7,12,4,15,5,14,2,16,3,18,1,17,0,19]
  | 15, 9 => Arr [9,12,11,6,10,8,15,7,13,3,14,5,18,4,16,0,19,1,17,2]
  | _, _ => fun _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finiteTipCert (k : Fin 15) (r : Fin 10) (ok : r.val≤(k.val+1+4)/2) :
    Checked (k.val+1) (finiteTip (k.val+1) r.val) ∧ finiteTip (k.val+1) r.val 0=r.val := by
  revert ok r k
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- For every positive long arm, every label can be used at its tip. -/
theorem prescribedTip (k r : Nat) (hk : 1≤k) (hr : r≤k+4) : Prescribed k r := by
  have low (r : Nat) (h : r≤(k+4)/2) : Prescribed k r := by
    by_cases finite : k≤15
    · let i : Fin 15 := ⟨k-1,by omega⟩
      let j : Fin 10 := ⟨r,by omega⟩
      have eq : i.val+1=k := by dsimp [i]; omega
      have cert := finiteTipCert i j (by dsimp [i,j]; omega)
      rw [eq] at cert; exact ⟨_,validOf cert.1,cert.2⟩
    by_cases small : 3*r+2≤k+5
    · exact smallTip (by omega) small
    by_cases mid : r=(k+4)/2
    · subst r; exact midpoint (by omega)
    let s := (k+4)/2-r
    obtain ⟨f,F,C,tip⟩ := smallAlpha (k:=k) (s:=s) (by omega) (by dsimp [s]; omega)
      (by dsimp [s]; omega) (by dsimp [s]; omega)
    obtain ⟨G,_⟩ := reflectAlpha F C (by omega)
    refine ⟨_,G,?_⟩; rw [inv,tip]; dsimp [s]; split <;> omega
  by_cases below : r≤(k+4)/2
  · exact low r below
  obtain ⟨f,F,h⟩ := low (k+4-r) (by omega)
  exact ⟨comp (k+5) f,complementValid F,by simp only [comp,h]; omega⟩

private def stub (m : Nat) := if m=1 then 2 else 1
private def threshold (m : Nat) := if m≤3 then 3 else 1+(m+2)/2
private def outerTip (m : Nat) := if m=1 then 1 else if m≤4 then 6 else m+4

private theorem nearTip (m : Nat) (hm : 1≤m) :
    ∃ f, Valid (stub m+m) f ∧ cutAt (stub m+m) f (threshold m) ∧ f (stub m)=0 ∧ f 0=outerTip m := by
  by_cases finite : m≤4
  · have cases : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ⟨Arr [1,7,0,5,2,6,3,4],validOf (by decide),cutOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [6,0,7,2,5,1,4,3],validOf (by decide),cutOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [6,0,8,1,5,2,7,3,4],validOf (by decide),cutOf (by decide),rfl,rfl⟩
    · exact ⟨Arr [6,0,9,1,8,4,7,2,5,3],validOf (by decide),cutOf (by decide),rfl,rfl⟩
  let j := m-2
  obtain ⟨g,G,B,h⟩ := one j (by dsimp [j]; omega)
  let f := Arr [1,0,2]
  have F : Good 3 f := pathOf (by decide)
  have C : Alpha 3 f 0 := by
    intro i hi; have h : ∀ i : Fin 2, (f i≤0 ∧ 0<f (i.val+1)) ∨ (f (i.val+1)≤0 ∧ 0<f i) := by decide
    exact h ⟨i,by omega⟩
  have eq : stub m+m=3+j := by dsimp [stub,j]; split <;> omega
  rw [eq]
  refine ⟨initialBlock 3 j 0 f g,prefixValid F C G (by decide) ?_,?_,?_,?_⟩
  · change absDiff (lift 0 (j+5) 2) (0+1+g 0)=j+5; rw [h]; simp [lift,absDiff] <;> omega
  · rw [show threshold m=0+1+(j+4)/2 by dsimp [threshold,j]; split <;> omega]
    apply prefixAlpha C B (by omega); right; exact ⟨by decide,by rw [h]; omega⟩
  · rw [show stub m=1 by simp [stub,show m≠1 by omega]]; rfl
  · change 1+(j+5)=outerTip m; dsimp [j,outerTip]; (repeat' split) <;> omega

end GracefulTrees.TwoShortInternal

namespace GracefulTrees
open TwoShortInternal PathArithmetic

private abbrev directEnds (m l : Nat) : RootedPattern where
  size := 4+m+l+4
  root := ⟨4+m,by omega⟩
  edge i := (if i.val=2 ∨ i.val=4 then 0 else if i.val=4+m+l+2 then ⟨4+m+l,by omega⟩ else i.castSucc,i.succ)

/-- Two two-edge arms at either end of the bridge. Its marked point is m edges
from one end and l from the other. The marked point is the root for attachment. -/
abbrev two_ends_bridge (m l : Nat) : RootedPattern :=
  if l≤3 then directEnds m l else
    (two_short_spider m (TwoShortInternal.stub m)).bridge
      (two_short_spider (l-TwoShortInternal.stub m-1) 0) 0 0

private theorem smallEnds (m l : Nat) (hm : 1≤m) (ord : m≤l) (hl : l≤3) :
    Nonempty (RootedLabeling (directEnds m l)) := by
  have cases : (m=1 ∧ l=1) ∨ (m=1 ∧ l=2) ∨ (m=2 ∧ l=2) ∨
      (m=1 ∧ l=3) ∨ (m=2 ∧ l=3) ∨ (m=3 ∧ l=3) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let f (i : Fin 11) := (#[10,1,9,3,4,0,6,2,7,8,5] : Array (Fin 11))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  · let f (i : Fin 12) := (#[11,1,10,3,9,0,7,2,6,8,5,4] : Array (Fin 12))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  · let f (i : Fin 13) := (#[1,11,2,9,3,12,0,7,10,5,4,6,8] : Array (Fin 13))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  · let f (i : Fin 13) := (#[12,1,11,3,10,0,8,2,4,9,5,7,6] : Array (Fin 13))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  · let f (i : Fin 14) := (#[1,12,2,10,3,13,0,8,5,11,9,4,7,6] : Array (Fin 14))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩
  · let f (i : Fin 15) := (#[13,2,12,4,11,1,14,0,8,3,9,5,6,7,10] : Array (Fin 15))[i.val]!
    exact ⟨⟨f,by decide,rfl,by decide,by decide⟩⟩

/-- The four-leaf core has a graceful labeling with zero at every internal bridge point. -/
theorem two_ends_middle_zero (m l : Nat) (hm : 1≤m) (ord : m≤l) :
    Nonempty (RootedLabeling (two_ends_bridge m l)) := by
  by_cases small : l≤3
  · simpa [two_ends_bridge,small] using smallEnds m l hm ord small
  let s := TwoShortInternal.stub m
  let t := TwoShortInternal.threshold m
  let x := TwoShortInternal.outerTip m
  let k := l-s-1
  have sk : s=1 ∨ s=2 := by dsimp [s,TwoShortInternal.stub]; split <;> omega
  have hk : 1≤k := by dsimp [k]; omega
  let r := if x≤t then k+5+x-t-1 else x-t-1
  have within : r≤k+4 := by
    dsimp [r,x,t,k,s,TwoShortInternal.stub,TwoShortInternal.threshold,TwoShortInternal.outerTip]
    (repeat' split) <;> omega
  obtain ⟨f,F,C,hz,ht⟩ := TwoShortInternal.nearTip m hm
  let A := two_short_spider m s
  let B := two_short_spider k 0
  let fa (v : Fin (s+m+5)) : Fin (s+m+5) := ⟨f v.val,F.bound _ v.isLt⟩
  let LA : RootedLabeling A := ⟨fa,fun i j eq => Fin.ext (F.inj _ _ i.isLt j.isLt (congrArg Fin.val eq)),
    Fin.ext hz,fun i => F.pos _ i.isLt,fun i j eq => Fin.ext (F.distinct _ _ i.isLt j.isLt eq)⟩
  have cut : CrossesCut LA t := fun i => C _ i.isLt
  obtain ⟨g,G,tip⟩ := prescribedTip k r hk within
  let gb (v : Fin (B.size+1)) : Fin (B.size+1) := ⟨g v.val,by
    have hi : v.val<0+k+5 := v.isLt; change g v.val<0+k+5; simpa using G.bound v.val (by simpa using hi)⟩
  have inj (u v : Fin (B.size+1)) (eq : gb u=gb v) : u=v := Fin.ext (G.inj _ _
    (by have h : u.val<0+k+5 := u.isLt; simpa using h)
    (by have h : v.val<0+k+5 := v.isLt; simpa using h) (congrArg Fin.val eq))
  have surj : ∃ z, gb z=0 := by
    let all := List.finRange (B.size+1)
    have nd : (all.map gb).Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne e => ne (inj _ _ e))
    by_cases h : (0 : Fin (B.size+1))∈all.map gb
    · obtain ⟨z,_,e⟩ := List.mem_map.mp h; exact ⟨z,e⟩
    · have nd' := List.nodup_cons.mpr ⟨h,nd⟩
      have b := nd'.length_le_of_subset (l₂:=all) (fun _ _ => List.mem_finRange _)
      simp [all] at b; omega
  obtain ⟨z,zero⟩ := surj
  let LB : RootedLabeling {B with root := z} := by
    refine ⟨gb,inj,zero,?_,?_⟩
    · intro i; change 0<wt (0+k) g i.val; rw [Nat.zero_add]
      apply G.pos; have h : i.val<0+k+4 := i.isLt; simpa using h
    · intro i j eq; change wt (0+k) g i.val=wt (0+k) g j.val at eq; rw [Nat.zero_add] at eq
      exact Fin.ext (G.distinct _ _ (by have h : i.val<0+k+4 := i.isLt; simpa using h)
        (by have h : j.val<0+k+4 := j.isLt; simpa using h) eq)
  let c : Fin (A.size+1) := ⟨t,by change t<s+m+5; dsimp [t,TwoShortInternal.threshold]; split <;> omega⟩
  have link : absDiff (if (LA.label 0).val≤c.val then (LA.label 0).val else (LA.label 0).val+B.size+1)
      (c.val+1+(LB.label 0).val)=B.size+1 := by
    change absDiff (if f 0≤t then f 0 else f 0+(0+k+4)+1) (t+1+g 0)=0+k+4+1
    change f 0=x at ht; rw [ht,tip]
    dsimp [r,x,t,k,s,TwoShortInternal.stub,TwoShortInternal.threshold,TwoShortInternal.outerTip,absDiff]
    (repeat' split) <;> omega
  simpa only [two_ends_bridge,ite_eq_right small] using
    (show Nonempty (RootedLabeling (A.bridge B 0 0)) from ⟨LA.bridge LB c cut 0 0 link⟩)

theorem graceful_two_ends_middle_arm {n} {T : FinTree n} (m l c : Nat) (hm : 1≤m) (ord : m≤l)
    (pattern : RealizesPattern T ((two_ends_bridge m l).addPath c)) : IsGraceful T := by
  obtain ⟨L⟩ := two_ends_middle_zero m l hm ord
  exact graceful_pendant_extension L c pattern

theorem graceful_one_two_end_triple {n} {T : FinTree n} (m c l d e : Nat)
    (hm : 1≤m) (ok : d≠2 ∨ e≠2)
    (pattern : RealizesPattern T ((junctionPath d e).joinAt
      (((two_short_spider m c).addPath l).zeroFirst) (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero d e ok
  obtain ⟨G⟩ := two_short_spider_internal_zero m c hm
  exact graceful_zero_alpha_join F (G.addPath l).zeroFirst k C rfl pattern

end GracefulTrees
