import GracefulTrees.SpinePattern
import GracefulTrees.FiveLeafReduction

namespace GracefulTrees

/-- Trimmed, oriented spine connecting the three branch vertices. -/
structure TripleHubSpine {n : Nat} (T : FinTree n) where
  m : Nat
  l : Nat
  hm : 0<m
  hl : 0<l
  path : T.Chain (m+l)
  degrees : ∀ i, T.deg (path.vertex i)=3 ↔ i.val=0 ∨ i.val=m ∨ i.val=m+l
  cap : ∀ x, T.deg x≤3
  arms : FinTree.SpineArms path
  covers : ∀ x, ∃ i, (arms.arms i).Covers x
  sorted : ∀ i j k, j<k → (arms.arms i).length j≤(arms.arms i).length k

private theorem trimThree {n q : Nat} {T : FinTree n} (P : T.Chain q)
    (i j k : Fin (q+1)) (ij : i.val<j.val) (jk : j.val<k.val)
    (cap : ∀ x, T.deg x≤3)
    (exactly : ∀ x, T.deg x=3 ↔ x=P.vertex i ∨ x=P.vertex j ∨ x=P.vertex k) :
    Nonempty (TripleHubSpine T) := by
  let m := j.val-i.val
  let l := k.val-j.val
  let ix (t : Fin (m+l+1)) : Fin (q+1) := ⟨i.val+t.val,by
    have ht := t.isLt; have hk := k.isLt; dsimp [m,l] at ht; omega⟩
  let path : T.Chain (m+l) := ⟨fun t => P.vertex (ix t),fun u v h => Fin.ext (by
    have eq := congrArg Fin.val (P.inj _ _ h); change i.val+u.val=i.val+v.val at eq; omega),
    fun t => P.step ⟨i.val+t.val,by have ht := t.isLt; have hk := k.isLt; dsimp [m,l] at ht; omega⟩⟩
  have start : path.vertex 0=P.vertex i := congrArg P.vertex (Fin.ext (by simp [ix]))
  have mid : path.vertex ⟨m,by omega⟩=P.vertex j := congrArg P.vertex (Fin.ext (by dsimp [ix,m]; omega))
  have last : path.vertex (Fin.last _)=P.vertex k := congrArg P.vertex (Fin.ext (by dsimp [ix,m,l]; omega))
  have deg (t : Fin (m+l+1)) : T.deg (path.vertex t)=3 ↔ t.val=0 ∨ t.val=m ∨ t.val=m+l := by
    rw [exactly,←start,←mid,←last]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (congrArg Fin.val (path.inj _ _ h))
      · exact Or.inr (Or.inl (congrArg Fin.val (path.inj _ _ h)))
      · exact Or.inr (Or.inr (congrArg Fin.val (path.inj _ _ h)))
    · rintro (h | h | h)
      · exact Or.inl (congrArg path.vertex (Fin.ext h))
      · exact Or.inr (Or.inl (congrArg path.vertex (Fin.ext h)))
      · exact Or.inr (Or.inr (congrArg path.vertex (Fin.ext h)))
  obtain ⟨arms,full,sort⟩ := T.sorted_spine_arms path (fun t => by have := cap (path.vertex t); omega) (by
    intro x off
    have bound := cap x
    by_cases h : T.deg x=3
    · rcases (exactly x).mp h with rfl | rfl | rfl
      · exact False.elim (off _ start)
      · exact False.elim (off _ mid)
      · exact False.elim (off _ last)
    · omega)
  exact ⟨⟨m,l,by dsimp [m]; omega,by dsimp [l]; omega,path,deg,cap,arms,full,sort⟩⟩

theorem FinTree.triple_hub_spine {n : Nat} (T : FinTree n) (h : T.branchDegrees=[3,3,3]) :
    Nonempty (TripleHubSpine T) := by
  let bs := (List.finRange n).filter (fun v => decide (3≤T.deg v))
  have mem (x) : x∈bs ↔ 3≤T.deg x := by simp [bs]
  have eq : bs.map T.deg=[3,3,3] := h
  have nd : bs.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  cases e : bs with
  | nil => simp [e] at eq
  | cons u rest =>
    cases rest with
    | nil => simp [e] at eq
    | cons v more =>
      cases more with
      | nil => simp [e] at eq
      | cons w tail =>
        have empty : tail=[] := by have := congrArg List.length eq; simpa [e] using this
        subst tail
        simp [e] at eq nd
        have exactly (x) : T.deg x=3 ↔ x=u ∨ x=v ∨ x=w := by
          have b := mem x; simp [e] at b
          constructor
          · intro d; exact b.mpr (by omega)
          · rintro (rfl | rfl | rfl) <;> simp_all
        have cap (x) : T.deg x≤3 := by
          by_cases big : 3≤T.deg x
          · have b := (mem x).mpr big; simp [e] at b
            have := (exactly x).mpr b; omega
          · omega
        obtain ⟨q,P,⟨i,ui⟩,⟨j,vj⟩,⟨k,wk⟩⟩ := T.three_on_chain u v w (by
          intro x hu hv hw; have b := exactly x; have c := cap x; grind)
        have hi : i.val≠j.val := by intro g; have := congrArg P.vertex (Fin.ext g : i=j); grind
        have hj : j.val≠k.val := by intro g; have := congrArg P.vertex (Fin.ext g : j=k); grind
        have hk : i.val≠k.val := by intro g; have := congrArg P.vertex (Fin.ext g : i=k); grind
        have pick (x y z : Fin (q+1)) (xy : x.val<y.val) (yz : y.val<z.val)
            (perm : ∀ t, t=u ∨ t=v ∨ t=w ↔ t=P.vertex x ∨ t=P.vertex y ∨ t=P.vertex z) :=
          trimThree P x y z xy yz cap (fun t => (exactly t).trans (perm t))
        by_cases ij : i.val<j.val <;> by_cases jk : j.val<k.val <;> by_cases ik : i.val<k.val
        all_goals first | exact pick i j k (by omega) (by omega) (by grind)
                        | exact pick i k j (by omega) (by omega) (by grind)
                        | exact pick j i k (by omega) (by omega) (by grind)
                        | exact pick j k i (by omega) (by omega) (by grind)
                        | exact pick k i j (by omega) (by omega) (by grind)
                        | exact pick k j i (by omega) (by omega) (by grind)


namespace TripleHubSpine

private def hub {n T} (S : @TripleHubSpine n T) (p : Fin 5) : Fin (S.m+S.l+1) :=
  if p.val<2 then 0 else if p.val=2 then ⟨S.m,by omega⟩ else Fin.last _

private def slot (p : Fin 5) : Fin 5 := if p.val=0 ∨ p.val=3 then 3 else 4

def length {n T} (S : @TripleHubSpine n T) (p : Fin 5) := (S.arms.arms (S.hub p)).length (slot p)

private theorem occupied {n T} (S : @TripleHubSpine n T) {i j}
    (pos : 0<(S.arms.arms i).length j) : ∃ p, S.hub p=i ∧ slot p=j := by
  have cap := S.cap (S.path.vertex i)
  have bound := S.arms.arm_bound (by have := S.hm; omega) i j pos (S.sorted i)
  have exactDeg := S.degrees i
  have hj := j.isLt
  by_cases first : i.val=0
  · rw [ite_eq_left (Or.inl first)] at bound
    have pick : j.val=3 ∨ j.val=4 := by omega
    rcases pick with v | v
    · exact ⟨0,Fin.ext first.symm,Fin.ext v.symm⟩
    · exact ⟨1,Fin.ext first.symm,Fin.ext v.symm⟩
  by_cases last : i.val=S.m+S.l
  · rw [ite_eq_left (Or.inr last)] at bound
    have pick : j.val=3 ∨ j.val=4 := by omega
    rcases pick with v | v
    · exact ⟨3,Fin.ext last.symm,Fin.ext v.symm⟩
    · exact ⟨4,Fin.ext last.symm,Fin.ext v.symm⟩
  rw [ite_eq_right (by omega)] at bound
  have d : T.deg (S.path.vertex i)=3 := by omega
  have h := exactDeg.mp d
  have im : i.val=S.m := by omega
  exact ⟨2,Fin.ext im.symm,Fin.ext (show 4=j.val by omega)⟩

private theorem degTwo {n} (T : FinTree n) {u v w} (f : T.adj u v=true)
    (g : T.adj u w=true) (ne : v≠w) : 2≤T.deg u := by
  have nd : [v,w].Nodup := by simp [ne]
  exact nd.length_le_of_subset (l₂:=(List.finRange n).filter (T.adj u)) (by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp_all)

private theorem spineNotLeaf {n T} (S : @TripleHubSpine n T) (i) : T.deg (S.path.vertex i)≠1 := by
  by_cases ends : i.val=0 ∨ i.val=S.m+S.l
  · have h := (S.degrees i).mpr (by omega); omega
  let u : Fin (S.m+S.l) := ⟨i.val-1,by have := i.isLt; omega⟩
  let v : Fin (S.m+S.l) := ⟨i.val,by have := i.isLt; omega⟩
  have prev := S.path.step u
  rw [show u.succ=i from Fin.ext (by dsimp [u]; omega),T.symm] at prev
  have next : T.adj (S.path.vertex i) (S.path.vertex v.succ)=true := S.path.step v
  have ne : S.path.vertex u.castSucc≠S.path.vertex v.succ := by
    intro h; have eq := congrArg Fin.val (S.path.inj _ _ h); change i.val-1=i.val+1 at eq; omega
  have := degTwo T prev next ne; omega

theorem lengths_positive {n T} (S : @TripleHubSpine n T) (five : T.leafCount=5) :
    ∀ p, 0<S.length p := by
  let tip (p : Fin 5) := (S.arms.arms (S.hub p)).vertex (slot p) (S.length p)
  let ps := (List.finRange 5).filter (fun p => decide (0<S.length p))
  let leaves := (List.finRange n).filter (fun x => T.deg x == 1)
  have nd : leaves.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have count := nd.length_le_of_subset (l₂:=ps.map tip) (by
    intro x hx
    have leaf : T.deg x=1 := by simpa [leaves] using hx
    obtain ⟨i,j,t,ht,e⟩ := S.covers x
    let E := S.arms.arms i
    change E.vertex j t=x at e
    have pos : 0<t := by
      by_cases z : t=0
      · subst t; rw [E.atHub] at e; exact False.elim (S.spineNotLeaf _ (e ▸ leaf))
      · omega
    have top : t=E.length j := by
      by_cases full : t=E.length j
      · exact full
      have next := E.step j t (by change t≤E.length j at ht; omega)
      have prev := E.step j (t-1) (by change t≤E.length j at ht; omega)
      rw [show t-1+1=t by omega,T.symm] at prev
      have ne : E.vertex j (t-1)≠E.vertex j (t+1) := by
        intro z; have := E.inj j (t-1) j (t+1) (by change t≤E.length j at ht; omega)
          (by change t≤E.length j at ht; omega) z; omega
      have bound := degTwo T prev next ne; rw [e,leaf] at bound; omega
    obtain ⟨p,h,k⟩ := S.occupied (i:=i) (j:=j) (by omega)
    subst i; subst j
    have len : S.length p=t := top.symm
    exact List.mem_map.mpr ⟨p,by simp [ps,len,pos],by simpa only [tip,len] using e⟩)
  change T.leafCount≤(ps.map tip).length at count
  simp only [five,List.length_map] at count
  intro p
  by_cases h : p∈ps
  · simpa [ps] using h
  · have ns : ps.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have b := (List.nodup_cons.mpr ⟨h,ns⟩).length_le_of_subset (l₂:=List.finRange 5) (fun _ _ => List.mem_finRange _)
    simp at b; omega

end TripleHubSpine

/-- Five exterior arms on a spine whose first and last vertices are branch vertices. -/
def tripleHubShape (a b m c l d e : Nat) (i : Fin (m+l+1)) (j : Fin 5) :=
  if i.val=0 then (if j.val=3 then a else if j.val=4 then b else 0)
  else if i.val=m then (if j.val=4 then c else 0)
  else if i.val=m+l then (if j.val=3 then d else if j.val=4 then e else 0)
  else 0

abbrev tripleHub (a b m c l d e : Nat) :=
  spinePattern (m+l) (tripleHubShape a b m c l d e)

theorem TripleHubSpine.shape {n T} (S : @TripleHubSpine n T) :
    (fun i => (S.arms.arms i).length) =
      tripleHubShape (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4) := by
  funext i j
  have hm := S.hm
  have hl := S.hl
  have zero (h : ¬∃ p, S.hub p=i ∧ TripleHubSpine.slot p=j) : (S.arms.arms i).length j=0 := by
    by_cases z : 0<(S.arms.arms i).length j
    · exact False.elim (h (S.occupied z))
    · omega
  have h0 := (show (0 : Fin (S.m+S.l+1)).val=0 from rfl)
  have hi := i.isLt
  simp only [tripleHubShape]
  repeat' split
  all_goals first
    | apply zero; rintro ⟨p,h,k⟩
      have x := congrArg Fin.val h
      have y := congrArg Fin.val k
      dsimp [TripleHubSpine.hub,TripleHubSpine.slot] at x y; grind
    | unfold TripleHubSpine.length
      congr 2 <;> apply Fin.ext <;> dsimp [TripleHubSpine.hub,TripleHubSpine.slot] <;> grind

theorem FinTree.realizes_triple_hub {n : Nat} (T : FinTree n) (h : T.branchDegrees=[3,3,3]) :
    ∃ a b m c l d e : Nat, 0<a ∧ 0<b ∧ 0<m ∧ 0<c ∧ 0<l ∧ 0<d ∧ 0<e ∧
      RealizesPattern T (tripleHub a b m c l d e) := by
  obtain ⟨S⟩ := T.triple_hub_spine h
  have count := List.length_filter_le (fun v => decide (3≤T.deg v)) (List.finRange n)
  have bound : T.branchDegrees.length≤n := by simpa [FinTree.branchDegrees] using count
  simp [h] at bound
  have leaves := T.leaves_eq_excess (by omega)
  simp [h] at leaves
  have positive := S.lengths_positive (by omega)
  exact ⟨_,_,_,_,_,_,_,positive 0,positive 1,S.hm,positive 2,S.hl,positive 3,positive 4,
    by unfold tripleHub; rw [← S.shape]; exact S.arms.realizes S.covers⟩


/-- Reverse the ordered spine, keeping each exterior arm on its original hub. -/
def TripleHubSpine.reverse {n T} (S : @TripleHubSpine n T) : TripleHubSpine T := by
  let f (i : Fin (S.l+S.m+1)) : Fin (S.m+S.l+1) := ⟨S.m+S.l-i.val,by omega⟩
  have inj (i j) (h : f i=f j) : i=j := by
    have eq := congrArg Fin.val h; have := i.isLt; have := j.isLt; dsimp [f] at eq; exact Fin.ext (by omega)
  let P : T.Chain (S.l+S.m) := ⟨fun i => S.path.vertex (f i),
    fun i j h => inj i j (S.path.inj _ _ h),fun i => by
      let k : Fin (S.m+S.l) := ⟨S.m+S.l-1-i.val,by have := i.isLt; omega⟩
      have a : f i.succ=k.castSucc := Fin.ext (by dsimp [f,k]; omega)
      have b : f i.castSucc=k.succ := Fin.ext (by have := i.isLt; dsimp [f,k]; omega)
      rw [a,b,T.symm]; exact S.path.step k⟩
  let D : FinTree.SpineArms P := ⟨fun i => S.arms.arms (f i),
    fun i j x hx hy => inj i j (S.arms.disjoint _ _ x hx hy)⟩
  refine ⟨S.l,S.m,S.hl,S.hm,P,?_,S.cap,D,?_,fun i => S.sorted (f i)⟩
  · intro i; change T.deg (S.path.vertex (f i))=3 ↔ _
    rw [S.degrees]; dsimp [f]; have := i.isLt; omega
  · intro x; obtain ⟨i,h⟩ := S.covers x
    let j : Fin (S.l+S.m+1) := ⟨S.m+S.l-i.val,by omega⟩
    have eq : f j=i := Fin.ext (by dsimp [f,j]; have := i.isLt; omega)
    exact ⟨j,show (S.arms.arms (f j)).Covers x from eq.symm ▸ h⟩

theorem TripleHubSpine.reverseLengths {n T} (S : @TripleHubSpine n T) :
    S.reverse.length 0=S.length 3 ∧ S.reverse.length 1=S.length 4 ∧
    S.reverse.length 2=S.length 2 ∧ S.reverse.length 3=S.length 0 ∧
    S.reverse.length 4=S.length 1 := by
  have h (i k : Fin (S.m+S.l+1)) (j : Fin 5) (eq : i.val=k.val) :
      (S.arms.arms i).length j=(S.arms.arms k).length j :=
    congrArg (fun u => (S.arms.arms u).length j) (Fin.ext eq)
  repeat' apply And.intro
  · apply h; change S.m+S.l-0=S.m+S.l; omega
  · apply h; change S.m+S.l-0=S.m+S.l; omega
  · apply h; change S.m+S.l-S.l=S.m; omega
  · apply h; change S.m+S.l-(S.l+S.m)=0; omega
  · apply h; change S.m+S.l-(S.l+S.m)=0; omega

private def flipSlot (left right : Bool) (m l i : Nat) (j : Fin 5) : Fin 5 :=
  if (i=0 ∧ left=true) ∨ (i=m+l ∧ right=true) then
    if j=3 then 4 else if j=4 then 3 else j
  else j

theorem TripleHubSpine.realizes_swapped {n T} (S : @TripleHubSpine n T) (left right : Bool) :
    RealizesPattern T (tripleHub (if left then S.length 1 else S.length 0)
      (if left then S.length 0 else S.length 1) S.m (S.length 2) S.l
      (if right then S.length 4 else S.length 3) (if right then S.length 3 else S.length 4)) := by
  let p (i : Fin (S.m+S.l+1)) := flipSlot left right S.m S.l i.val
  have inv (i j) : p i (p i j)=j := by dsimp [p,flipSlot]; grind
  let row (i) : T.StarEmbedding (S.path.vertex i) := {
    length := fun j => (S.arms.arms i).length (p i j)
    vertex := fun j t => (S.arms.arms i).vertex (p i j) t
    atHub := fun j => (S.arms.arms i).atHub (p i j)
    step := fun j => (S.arms.arms i).step (p i j)
    inj := fun j t k s ht hs h => by
      obtain ⟨a,b⟩ := (S.arms.arms i).inj _ _ _ _ ht hs h
      exact ⟨a,b.imp_right (fun e => (inv i j).symm.trans ((congrArg (p i) e).trans (inv i k)))⟩ }
  have same (i x) : (row i).Covers x ↔ (S.arms.arms i).Covers x := by
    constructor
    · rintro ⟨j,t,ht,e⟩; exact ⟨p i j,t,ht,e⟩
    · rintro ⟨j,t,ht,e⟩; exact ⟨p i j,t,by simpa [row,inv] using ht,by simpa [row,inv] using e⟩
  let D : FinTree.SpineArms S.path := ⟨row,fun i j x a b =>
    S.arms.disjoint i j x ((same _ _).mp a) ((same _ _).mp b)⟩
  have full (x) : ∃ i, (D.arms i).Covers x := by
    obtain ⟨i,h⟩ := S.covers x; exact ⟨i,(same _ _).mpr h⟩
  have shape := S.shape
  unfold tripleHub
  have h : (fun i => (D.arms i).length) = tripleHubShape
      (if left then S.length 1 else S.length 0) (if left then S.length 0 else S.length 1)
      S.m (S.length 2) S.l (if right then S.length 4 else S.length 3)
      (if right then S.length 3 else S.length 4) := by
    funext i j
    change (S.arms.arms i).length (p i j)=_
    have old := congrFun (congrFun shape i) (p i j)
    rw [old]
    have hm := S.hm; have hl := S.hl
    cases left <;> cases right <;> dsimp [p,flipSlot,tripleHubShape] <;> grind
  rw [← h]; exact D.realizes full

theorem TripleHubSpine.realizes_reversed {n T} (S : @TripleHubSpine n T) (left right : Bool) :
    RealizesPattern T (tripleHub (if left then S.length 4 else S.length 3)
      (if left then S.length 3 else S.length 4) S.l (S.length 2) S.m
      (if right then S.length 1 else S.length 0) (if right then S.length 0 else S.length 1)) := by
  obtain ⟨a,b,c,d,e⟩ := S.reverseLengths
  simpa only [a,b,c,d,e,show S.reverse.m=S.l from rfl,show S.reverse.l=S.m from rfl] using
    S.reverse.realizes_swapped left right

end GracefulTrees
