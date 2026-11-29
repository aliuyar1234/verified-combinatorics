import GracefulTrees.TripleHubExtraction
import GracefulTrees.InternalTransport

namespace GracefulTrees

namespace TripleLayout

/-- A coordinate gives the spine position, outward arm slot, and distance from the spine. -/
abbrev Coord := Nat × Nat × Nat

def lengthAt (a b m c l d e i j : Nat) :=
  if i=0 then (if j=3 then a else if j=4 then b else 0)
  else if i=m then (if j=4 then c else 0)
  else if i=m+l then (if j=3 then d else if j=4 then e else 0)
  else 0

def valid (a b m c l d e : Nat) (x : Coord) :=
  x.1≤m+l ∧ x.2.1<5 ∧ x.2.2≤lengthAt a b m c l d e x.1 x.2.1

theorem lengthCases {a b m c l d e u j t : Nat}
    (bound : t≤lengthAt a b m c l d e u j) :
    t=0 ∨ (u=0 ∧ j=3 ∧ t≤a) ∨ (u=0 ∧ j=4 ∧ t≤b) ∨
      (u=m ∧ j=4 ∧ t≤c) ∨ (u=m+l ∧ j=3 ∧ t≤d) ∨ (u=m+l ∧ j=4 ∧ t≤e) := by
  unfold lengthAt at bound
  (repeat' split at bound) <;> omega

def same (x y : Coord) :=
  x.1=y.1 ∧ x.2.2=y.2.2 ∧ (x.2.2=0 ∨ x.2.1=y.2.1)

def forward (x y : Coord) :=
  (x.2.2=0 ∧ y.2.2=0 ∧ x.1+1=y.1) ∨
  (x.1=y.1 ∧ x.2.2+1=y.2.2 ∧ (x.2.2=0 ∨ x.2.1=y.2.1))

structure Layout (a b m c l d e : Nat) (P : RootedPattern) where
  loc : Nat → Coord
  bounded : ∀ i, i≤P.size → valid a b m c l d e (loc i)
  injective : ∀ i j, i≤P.size → j≤P.size → same (loc i) (loc j) → i=j
  covers : ∀ x, valid a b m c l d e x → ∃ i, i≤P.size ∧ same (loc i) x
  links : ∀ i : Fin P.size, let x := loc (P.edge i).1; let y := loc (P.edge i).2
    forward x y ∨ forward y x

private structure Location {n T} (S : @TripleHubSpine n T) where
  i : Fin (S.m+S.l+1)
  j : Fin 5
  t : Nat
  bound : t≤(S.arms.arms i).length j

private def Location.coord {n T S} (v : @Location n T S) : Coord := (v.i.val,v.j.val,v.t)
private def Location.vertex {n T S} (v : @Location n T S) := (S.arms.arms v.i).vertex v.j v.t

private theorem Location.eq_iff {n T S} (x y : @Location n T S) :
    x.vertex=y.vertex ↔ same x.coord y.coord := by
  constructor
  · intro h
    have ij := S.arms.disjoint x.i y.i x.vertex ⟨x.j,x.t,x.bound,rfl⟩ ⟨y.j,y.t,y.bound,h.symm⟩
    cases x with | mk i j t ht =>
      cases y with | mk i' j' t' ht' =>
        change i=i' at ij; subst i'
        have H := (S.arms.arms i).inj j t j' t' ht ht' h
        exact ⟨rfl,H.1,H.2.imp_right (congrArg Fin.val)⟩
  · rintro ⟨h,d,c⟩
    rcases x with ⟨i,j₁,t,ht⟩
    rcases y with ⟨i',j₂,t',ht'⟩
    have ij : i=i' := Fin.ext h
    subst i'; change t=t' at d; subst t'
    rcases c with z | j
    · change t=0 at z; subst t; simp [vertex,FinTree.StarEmbedding.atHub]
    · have jj : j₁=j₂ := Fin.ext j; subst j₂; rfl

private theorem Location.step {n T S} (x y : @Location n T S) (h : forward x.coord y.coord) :
    T.adj x.vertex y.vertex=true := by
  rcases h with ⟨z,w,step⟩ | ⟨i,step,z | j⟩
  · have k : x.i.val<S.m+S.l := by have h := y.i.isLt; change x.i.val+1=y.i.val at step; omega
    let p : Fin (S.m+S.l) := ⟨x.i.val,k⟩
    have eq : p.succ=y.i := Fin.ext step
    simpa [vertex,show x.t=0 from z,show y.t=0 from w,FinTree.StarEmbedding.atHub] using
      (show T.adj (S.path.vertex x.i) (S.path.vertex y.i)=true from eq ▸ S.path.step p)
  · have ij : x.i=y.i := Fin.ext i
    change x.t=0 at z; change x.t+1=y.t at step
    have ht := y.bound
    have one : y.t=1 := by omega
    simpa only [vertex,z,one,FinTree.StarEmbedding.atHub,ij] using
      (show T.adj (S.path.vertex y.i) ((S.arms.arms y.i).vertex y.j 1)=true by
        simpa only [FinTree.StarEmbedding.atHub] using (S.arms.arms y.i).step y.j 0 (by omega))
  · have ij : x.i=y.i := Fin.ext i
    have jj : x.j=y.j := Fin.ext j
    change x.t+1=y.t at step
    have ht := y.bound
    have place := congrArg (fun i => (S.arms.arms i).vertex x.j x.t) ij
    unfold vertex; rw [place,jj]
    simpa only [step] using (S.arms.arms y.i).step y.j x.t (by omega)

theorem Layout.placement {n T P} (S : @TripleHubSpine n T)
    (G : Layout (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4) P) :
    ∃ M : PatternMap T P, ∀ x, M.Covers x := by
  have lens (i j) : (S.arms.arms i).length j=
      lengthAt (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4) i.val j.val :=
    congrFun (congrFun S.shape i) j
  let node (i : Fin (P.size+1)) : Location S := by
    have h := G.bounded i (Nat.le_of_lt_succ i.isLt)
    exact ⟨⟨(G.loc i).1,Nat.lt_succ_of_le h.1⟩,⟨(G.loc i).2.1,h.2.1⟩,(G.loc i).2.2,by rw [lens]; exact h.2.2⟩
  let M : PatternMap T P := by
    refine ⟨fun i => (node i).vertex,?_,?_⟩
    · intro i j h; exact Fin.ext (G.injective _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
        ((Location.eq_iff _ _).mp h))
    · intro i; rcases G.links i with h | h
      · exact (node _).step (node _) h
      · rw [T.symm]; exact (node _).step (node _) h
  refine ⟨M,?_⟩
  intro x
  obtain ⟨i,j,t,ht,h⟩ := S.covers x
  let w : Location S := ⟨i,j,t,ht⟩
  obtain ⟨k,b,eq⟩ := G.covers w.coord ⟨Nat.le_of_lt_succ i.isLt,j.isLt,(lens i j) ▸ ht⟩
  exact ⟨⟨k,by omega⟩, ((Location.eq_iff (node ⟨k,by omega⟩) w).mpr eq).trans h⟩

end TripleLayout
end GracefulTrees
