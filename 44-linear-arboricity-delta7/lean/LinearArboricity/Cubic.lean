import LinearArboricity.Regular
import LinearArboricity.Transversal

namespace LinearArboricity.Solution
namespace CubicProof

private def next {k} (i : Fin k) : Fin k := ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private structure Circuit {n} (G : SimpleGraph n) where
  k : Nat
  long : 3 ≤ k
  w : Fin k → Fin n
  inj : ∀ i j, i ≠ j → w i ≠ w j
  adj : ∀ i, G.adj (w i) (w (next i))

private def on {n} {G : SimpleGraph n} (C : Circuit G) (u) := ∃ i, C.w i = u
private def cyclic {n} (G : SimpleGraph n) (u) := ∃ C : Circuit G, on C u

private theorem adjacent {n} {G : SimpleGraph n} {C : Circuit G} {u} (h : on C u) :
    ∃ a b, on C a ∧ on C b ∧ G.adj u a ∧ G.adj u b ∧ a ≠ b := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨a,b,ha,hb,ne⟩ := cycle_indices C.long C.w C.inj C.adj i
  exact ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,ha,hb,ne⟩

private theorem within {α} {L : List α} (h : L.length ≤ 2) {a b c : α}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (ne : a ≠ b) : c = a ∨ c = b := by
  match L with
  | [] | [_] | [_,_] => simp_all <;> grind
  | _ :: _ :: _ :: _ => simp at h

private theorem closed {n} {G : SimpleGraph n} (deg : DegreeAtMost G 2) (C : Circuit G)
    {u v} (mem : on C u) (adj : G.adj u v) : on C v := by
  obtain ⟨a,b,ma,mb,ha,hb,ne⟩ := adjacent mem
  obtain ⟨L,sz,inc⟩ := deg u
  rcases within sz (inc _ ha) (inc _ hb) (inc _ adj) ne with rfl | rfl
  · exact ma
  · exact mb

private def link {n} (a b u v : Fin n) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)
private theorem flip {n} {a b u v : Fin n} (h : link a b u v) : link a b v u := by
  unfold link at *; grind

private def plus {n} (H : SimpleGraph n) (a b : Fin n) (ne : a ≠ b) : SimpleGraph n where
  adj u v := H.adj u v ∨ link a b u v
  symm _ _ := Or.imp (H.symm _ _) flip
  loopless := by unfold link; grind [H.loopless]

private def minus {n} (H : SimpleGraph n) (a b : Fin n) : SimpleGraph n where
  adj u v := H.adj u v ∧ ¬ link a b u v
  symm _ _ h := ⟨H.symm _ _ h.1,fun e => h.2 (flip e)⟩
  loopless _ h := H.loopless _ h.1

private def Leaf {n} (H : SimpleGraph n) (u) := ∀ v w, H.adj u v → H.adj u w → v = w

private theorem upDegree {n} {H : SimpleGraph n} (deg : DegreeAtMost H 2)
    {a b} (ne : a ≠ b) (la : Leaf H a) (lb : Leaf H b) : DegreeAtMost (plus H a b ne) 2 := by
  classical
  let get u := if h : ∃ v, H.adj u v then h.choose else u
  have pick u (leaf : Leaf H u) v (h : H.adj u v) : get u = v := by
    have ex : ∃ w, H.adj u w := ⟨v,h⟩
    simp [get,ex,leaf _ _ ex.choose_spec h]
  intro u
  by_cases ua : u = a
  · subst u
    refine ⟨[get a,b],by simp,?_⟩
    rintro v (h | h)
    · simp [pick _ la _ h]
    · unfold link at h; grind
  by_cases ub : u = b
  · subst u
    refine ⟨[get b,a],by simp,?_⟩
    rintro v (h | h)
    · simp [pick _ lb _ h]
    · unfold link at h; grind
  obtain ⟨L,le,cov⟩ := deg u
  refine ⟨L,le,?_⟩
  rintro v (h | h)
  · exact cov _ h
  · unfold link at h; grind

private theorem redundant {k} {α : Type} (f : Fin k → α) (i : Fin k)
    (all : ∀ j, j ≠ i → f j = f (next j)) : f i = f (next i) := by
  let z : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have initial (j : Nat) (h : j ≤ i.val) :
      f (⟨j,by omega⟩ : Fin k) = f z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have b : j < k := by omega
      have s : next (⟨j,b⟩ : Fin k) = ⟨j+1,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (show j+1 < k by omega))
      have neq : (⟨j,b⟩ : Fin k) ≠ i := fun e => by have e' : j = i.val := congrArg Fin.val e; omega
      have eq := all ⟨j,b⟩ neq
      rw [s] at eq
      exact eq.symm.trans (ih (by omega))
  rw [initial i.val (by omega)]
  by_cases last : i.val+1 = k
  · have e : next i = z := Fin.ext (by dsimp [next,z]; rw [last,Nat.mod_self])
    rw [e]
  · have endPart (j : Nat) (up : j < k) (low : i.val < j) : f ⟨j,up⟩ = f z := by
      induction ht : k-j using Nat.strongRecOn generalizing j with
      | ind t ih =>
        have ne : (⟨j,up⟩ : Fin k) ≠ i := fun e => by have := congrArg Fin.val e; simp at this; omega
        rw [all _ ne]
        by_cases endJ : j+1 = k
        · have e : next (⟨j,up⟩ : Fin k) = z := Fin.ext (by dsimp [next,z]; rw [endJ,Nat.mod_self])
          rw [e]
        · have b : j+1 < k := by omega
          have e : next (⟨j,up⟩ : Fin k) = ⟨j+1,b⟩ := Fin.ext (Nat.mod_eq_of_lt b)
          rw [e]
          exact ih _ (by omega) _ b (by omega) rfl
    exact (endPart _ (next i).isLt (by dsimp [next]; rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm

private theorem distinctEdge {n} {G : SimpleGraph n} (C : Circuit G) (i j : Fin C.k)
    {a b} (ha : link a b (C.w i) (C.w (next i)))
    (hb : link a b (C.w j) (C.w (next j))) : i = j := by
  have inv p q (e : C.w p = C.w q) : p = q := Classical.byContradiction (fun ne => C.inj _ _ ne e)
  have direct : i = j ∨ (i = next j ∧ j = next i) := by unfold link at *; grind
  rcases direct with eq | ⟨ij,ji⟩
  · exact eq
  · have a := congrArg Fin.val ij
    have b := congrArg Fin.val ji
    have mod (x : Fin C.k) : (x.val+1)%C.k = if x.val+1 = C.k then 0 else x.val+1 := by
      split <;> rename_i h
      · rw [h,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    dsimp [next] at a b
    rw [mod] at a b
    have := C.long
    split at a <;> split at b <;> omega

private def Safe {n} (H : SimpleGraph n) {a b} (ne : a ≠ b) :=
  ∀ C : Circuit (plus H a b ne), ∀ i, H.adj (C.w i) (C.w (next i))

/-- At most one of the two possible joins at a can close an old path. -/
private theorem oneSafe {n} {H : SimpleGraph n} (deg : DegreeAtMost H 2)
    {a b c} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (la : Leaf H a) (lb : Leaf H b) (lc : Leaf H c) : Safe H ab ∨ Safe H ac := by
  classical
  by_cases safe : Safe H ab
  · exact .inl safe
  · apply Or.inr
    unfold Safe at safe
    simp only [Classical.not_forall] at safe
    obtain ⟨C,i,missing⟩ := safe
    have endpoints := (C.adj i).resolve_left missing
    have ma : on C a := by rcases endpoints with h | h <;> exact ⟨_,by first | exact h.1 | exact h.2⟩
    have mc : ¬ on C c := by
      intro mem
      obtain ⟨u,v,_,_,hu,hv,ne⟩ := adjacent mem
      have strip w (h : (plus H a b ab).adj c w) : H.adj c w := by
        rcases h with h | h
        · exact h
        · unfold link at h; grind
      exact ne (lc _ _ (strip _ hu) (strip _ hv))
    have stay u v (h : H.adj u v) : on C u = on C v := propext
      ⟨fun m => closed (upDegree deg ab la lb) C m (.inl h),
       fun m => closed (upDegree deg ab la lb) C m (.inl (H.symm _ _ h))⟩
    intro D j
    apply Classical.byContradiction
    intro bad
    have ej := (D.adj j).resolve_left bad
    have eq := redundant (fun p => on C (D.w p)) j (by
      intro l ne
      rcases D.adj l with h | h
      · exact stay _ _ h
      · exact False.elim (ne (distinctEdge D l j h ej)))
    unfold link at ej
    rcases ej with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] at eq <;> grind

private structure Split {n} (G R B : SimpleGraph n) : Prop where
  red : DegreeAtMost R 2
  blue : DegreeAtMost B 2
  cover : ∀ u v, G.adj u v ↔ R.adj u v ∨ B.adj u v
  disj : ∀ u v, R.adj u v → ¬ B.adj u v

private theorem swap {n} {G R B : SimpleGraph n} (s : Split G R B) : Split G B R :=
  ⟨s.blue,s.red,fun u v => (s.cover u v).trans or_comm,fun u v hb hr => s.disj u v hr hb⟩

private noncomputable def bad {n} (H : SimpleGraph n) := by
  classical exact (List.finRange n).filter fun v => decide (cyclic H v)

private theorem decrease {n} {G R B : SimpleGraph n} (s : Split G R B)
    (deg : DegreeAtMost G 3) (C : Circuit R) :
    ∃ R' B', Split G R' B' ∧ (bad R').length + (bad B').length < (bad R).length + (bad B).length := by
  classical
  let i : Fin C.k := ⟨0,by have := C.long; omega⟩
  let a := C.w i
  have ma : on C a := ⟨i,rfl⟩
  obtain ⟨b,c,mb,mc,ab,ac,bc⟩ := adjacent ma
  have ab' : a ≠ b := fun e => R.loopless _ (e ▸ ab)
  have ac' : a ≠ c := fun e => R.loopless _ (e ▸ ac)
  have light v (mem : on C v) : Leaf B v := by
    obtain ⟨x,y,_,_,hx,hy,ne⟩ := adjacent mem
    obtain ⟨L,len,cov⟩ := deg v
    intro z t hz ht
    have ez : x ≠ z ∧ y ≠ z := ⟨fun e => s.disj _ _ (e ▸ hx) hz,fun e => s.disj _ _ (e ▸ hy) hz⟩
    have et : x ≠ t ∧ y ≠ t := ⟨fun e => s.disj _ _ (e ▸ hx) ht,fun e => s.disj _ _ (e ▸ hy) ht⟩
    have incl : [x,y,z,t] ⊆ L := by
      intro w hw
      apply cov
      apply (s.cover ..).mpr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      grind
    apply Classical.byContradiction; intro zt
    have nd : [x,y,z,t].Nodup := by simp [ne,ez.1,ez.2,et.1,et.2,zt]
    have := nd.length_le_of_subset incl
    simp at this
    omega
  obtain ⟨v,adj,ne,safe,mv⟩ : ∃ v, R.adj a v ∧ ∃ ne : a ≠ v, Safe B ne ∧ on C v := by
    rcases oneSafe s.blue ab' ac' bc (light _ ma) (light _ mb) (light _ mc) with h | h
    · exact ⟨b,ab,ab',h,mb⟩
    · exact ⟨c,ac,ac',h,mc⟩
  let R' := minus R a v
  let B' := plus B a v ne
  have inc u w (h : link a v u w) : R.adj u w := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact adj
    · exact R.symm _ _ adj
  have split' : Split G R' B' := by
    refine ⟨?_,upDegree s.blue ne (light _ ma) (light _ mv),?_,?_⟩
    · intro u; obtain ⟨L,le,spec⟩ := s.red u
      exact ⟨L,le,fun _ h => spec _ h.1⟩
    · intro u w; rw [s.cover]
      change _ ↔ (R.adj u w ∧ ¬ link a v u w) ∨ B.adj u w ∨ link a v u w
      grind
    · rintro u w ⟨hr,no⟩ (hb | e)
      · exact s.disj _ _ hr hb
      · exact no e
  have liftRed u (h : cyclic R' u) : cyclic R u := by
    obtain ⟨D,j,hj⟩ := h
    exact ⟨⟨D.k,D.long,D.w,D.inj,fun l => (D.adj l).1⟩,j,hj⟩
  have liftBlue u (h : cyclic B' u) : cyclic B u := by
    obtain ⟨D,j,hj⟩ := h
    exact ⟨⟨D.k,D.long,D.w,D.inj,safe D⟩,j,hj⟩
  have broken : ¬ cyclic R' a := by
    rintro ⟨D,hD⟩
    obtain ⟨x,y,_,_,hx,hy,xy⟩ := adjacent hD
    obtain ⟨L,le,cover⟩ := s.red a
    rcases within le (cover x hx.1) (cover y hy.1) (cover _ adj) xy with rfl | rfl
    · exact hx.2 (.inl ⟨rfl,rfl⟩)
    · exact hy.2 (.inl ⟨rfl,rfl⟩)
  have mem (H : SimpleGraph n) (u) : u ∈ bad H ↔ cyclic H u := by simp [bad]
  have redList : (a :: bad R').Nodup := List.nodup_cons.mpr
    ⟨fun m => broken ((mem ..).mp m),(List.nodup_finRange n).filter _⟩
  have redLe := redList.length_le_of_subset (l₂ := bad R) (by
    intro x hx; apply (mem ..).mpr
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨C,ma⟩
    · exact liftRed _ ((mem ..).mp h))
  have blueLe := List.Nodup.length_le_of_subset
    (show (bad B').Nodup from (List.nodup_finRange n).filter _) (l₂ := bad B)
    (fun u hu => (mem ..).mpr (liftBlue _ ((mem ..).mp hu)))
  simp only [List.length_cons] at redLe
  exact ⟨R',B',split',by omega⟩

private theorem partition {n} {G : SimpleGraph n} (reg : Regular G 3) : ∃ R B, Split G R B := by
  classical
  obtain ⟨f,g,adj,left,right⟩ := regular_neighbor_permutation G reg (by decide)
  let R : SimpleGraph n := {
    adj u v := f u = v ∨ f v = u
    symm := fun _ _ => Or.symm
    loopless := by intro u h; have eq := h.elim id id; exact G.loopless _ (eq ▸ adj u) }
  let B : SimpleGraph n := {
    adj u v := G.adj u v ∧ ¬ R.adj u v
    symm := fun _ _ h => ⟨G.symm _ _ h.1,fun r => h.2 (R.symm _ _ r)⟩
    loopless := fun _ h => G.loopless _ h.1 }
  have sub u v (h : R.adj u v) : G.adj u v := by
    rcases h with h | h
    · exact h ▸ adj u
    · exact h ▸ G.symm _ _ (adj v)
  refine ⟨R,B,?_,?_,?_,fun _ _ hr hb => hb.2 hr⟩
  · intro u
    refine ⟨[f u,g u],by simp,?_⟩
    rintro v (h | h)
    · simp [h]
    · have eq := congrArg g h
      rw [left] at eq
      simp [eq]
  · intro u
    obtain ⟨L,_,len,spec⟩ := reg u
    have mem := (spec _).mpr (adj u)
    exact ⟨L.erase (f u),by rw [List.length_erase_of_mem mem,len]; decide,fun v h =>
      (List.mem_erase_of_ne (fun eq => h.2 (.inl eq.symm))).mpr ((spec _).mpr h.1)⟩
  · intro u v
    change G.adj u v ↔ R.adj u v ∨ G.adj u v ∧ ¬ R.adj u v
    grind

private def Sub {n} (A B : SimpleGraph n) := ∀ u v, A.adj u v → B.adj u v

private theorem maximal {n} (Q : SimpleGraph n → Prop) (existsQ : ∃ H, Q H) :
    ∃ H, Q H ∧ ∀ T, Q T → Sub H T → Sub T H := by
  classical
  let pairs := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)
  let missing (H : SimpleGraph n) := pairs.filter fun e => decide (¬ H.adj e.1 e.2)
  have member H (u v : Fin n) : (u,v) ∈ missing H ↔ ¬ H.adj u v := by simp [missing,pairs]
  have nd : pairs.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _ => (List.nodup_finRange n).map _ (by grind), (List.nodup_finRange n).imp ?_⟩
    simp only [List.mem_map]; grind
  obtain ⟨H,h,m⟩ := minimumWitness (fun H => (missing H).length) existsQ
  refine ⟨H,h,?_⟩
  intro T ht sub u v adj
  apply Classical.byContradiction; intro fail
  have nd' : ((u,v) :: missing T).Nodup := List.nodup_cons.mpr ⟨fun h => (member ..).mp h adj,nd.filter _⟩
  have le := nd'.length_le_of_subset (l₂ := missing H) (by
    rintro ⟨a,b⟩ mem
    rcases List.mem_cons.mp mem with eq | old
    · exact eq ▸ (member ..).mpr fail
    · exact (member ..).mpr (fun h => (member ..).mp old (sub _ _ h)))
  have := m _ ht
  simp at le
  omega

private theorem plusForest {n} {H : SimpleGraph n} (lin : IsLinearForest H)
    {a b} (ne : a ≠ b) (la : Leaf H a) (lb : Leaf H b) (safe : Safe H ne) :
    IsLinearForest (plus H a b ne) := by
  refine ⟨upDegree lin.1 ne la lb,?_⟩
  rintro ⟨k,hk,w,inj,adj⟩
  exact lin.2 ⟨k,hk,w,inj,safe ⟨k,hk,w,inj,adj⟩⟩

/-- Removing a spanning linear forest from a positive regular graph leaves
at most one neighbor of residual maximum degree at any residual maximum-degree vertex. -/
theorem peel {n d} (G : SimpleGraph n) (reg : Regular G (d+1)) :
    ∃ F H : SimpleGraph n, IsLinearForest F ∧ DegreeAtMost H d ∧
      (∀ u v, G.adj u v ↔ F.adj u v ∨ H.adj u v) ∧
      (∀ u v, F.adj u v → ¬ H.adj u v) ∧
      ∀ u v w, (neighbors H u).length = d → (neighbors H v).length = d →
        (neighbors H w).length = d → H.adj u v → H.adj u w → v = w := by
  classical
  obtain ⟨f,g,adj,left,_⟩ := regular_neighbor_permutation G reg (by omega)
  let D : SimpleGraph n := {
    adj u v := f u = v ∨ f v = u
    symm := fun _ _ => Or.symm
    loopless := by intro u h; have eq := h.elim id id; exact G.loopless _ (eq ▸ adj u) }
  have dg : Sub D G := by
    rintro u v (h | h)
    · exact h ▸ adj _
    · exact h ▸ G.symm _ _ (adj _)
  have cap : DegreeAtMost D 2 := by
    intro u
    refine ⟨[f u,g u],by simp,?_⟩
    rintro v (h | h)
    · simp [h]
    · have eq := congrArg g h
      rw [left] at eq
      simp [eq]
  let empty : SimpleGraph n := ⟨fun _ _ => False,by simp,by simp⟩
  have emp : IsLinearForest empty := by
    refine ⟨fun _ => ⟨[],by simp,by simp [empty]⟩,?_⟩
    rintro ⟨k,hk,w,_,adj⟩; exact adj ⟨0,by omega⟩
  obtain ⟨A,⟨linA,ad⟩,maxA⟩ := maximal (fun A => IsLinearForest A ∧ Sub A D)
    ⟨empty,emp,by simp [Sub,empty]⟩
  have sat u : ∃ v, A.adj u v := by
    apply Classical.byContradiction; intro none
    let v := f u
    have uv : D.adj u v := .inl rfl
    have ne : u ≠ v := fun e => D.loopless _ (e ▸ uv)
    have bare w (h : A.adj u w) : False := none ⟨_,h⟩
    have leaf : Leaf A v := by
      obtain ⟨L,len,mem⟩ := cap v
      intro a b ha hb
      by_cases eq : a = b
      · exact eq
      · rcases within len (mem _ (ad _ _ ha)) (mem _ (ad _ _ hb)) (mem _ (D.symm _ _ uv)) eq with rfl | rfl
        · exact False.elim (bare _ (A.symm _ _ ha))
        · exact False.elim (bare _ (A.symm _ _ hb))
    have safe : Safe A ne := by
      intro C i
      rcases C.adj i with h | e
      · exact h
      · have mu : on C u := by rcases e with h | h <;> exact ⟨_,by first | exact h.1 | exact h.2⟩
        obtain ⟨a,b,_,_,ha,hb,ab⟩ := adjacent mu
        have only z (h : (plus A u v ne).adj u z) : z = v := by
          rcases h with h | h
          · exact False.elim (bare _ h)
          · unfold link at h; grind
        exact False.elim (ab ((only _ ha).trans (only _ hb).symm))
    apply none
    refine ⟨v,maxA (plus A u v ne) ⟨plusForest linA ne (fun _ _ h => False.elim (bare _ h)) leaf safe,?_⟩
      (fun _ _ h => .inl h) _ _ (.inr (.inl ⟨rfl,rfl⟩))⟩
    rintro a b (h | h)
    · exact ad _ _ h
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact uv
      · exact D.symm _ _ uv
  obtain ⟨F,⟨lin,fg,af⟩,maxF⟩ := maximal (fun T => IsLinearForest T ∧ Sub T G ∧ Sub A T)
    ⟨A,linA,fun _ _ h => dg _ _ (ad _ _ h),fun _ _ h => h⟩
  let H : SimpleGraph n := {
    adj u v := G.adj u v ∧ ¬ F.adj u v
    symm := fun _ _ h => ⟨G.symm _ _ h.1,fun e => h.2 (F.symm _ _ e)⟩
    loopless := fun _ h => G.loopless _ h.1 }
  have mem u v : v ∈ neighbors H u ↔ H.adj u v := by simp [neighbors]
  have nd u : (neighbors H u).Nodup := (List.nodup_finRange n).filter _
  have high u (h : (neighbors H u).length = d) : Leaf F u := by
    obtain ⟨L,_,len,spec⟩ := reg u
    intro a b ha hb
    apply Classical.byContradiction; intro ne
    have nd' : (a :: b :: neighbors H u).Nodup := by
      simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨ne,fun m => ((mem ..).mp m).2 ha⟩,fun m => ((mem ..).mp m).2 hb,nd _⟩
    have le := nd'.length_le_of_subset (l₂ := L) (by
      intro v hv; apply (spec _).mpr
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fg _ _ ha
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fg _ _ hb
      · exact ((mem ..).mp hv).1)
    simp [h,len] at le
    omega
  refine ⟨F,H,lin,?_,?_,fun _ _ h e => e.2 h,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := sat u
    obtain ⟨L,_,len,spec⟩ := reg u
    have m := (spec _).mpr (fg _ _ (af _ _ hv))
    exact ⟨L.erase v,by rw [List.length_erase_of_mem m,len]; omega,fun w hw =>
      (List.mem_erase_of_ne (fun (e : w = v) => hw.2 (e.symm ▸ af _ _ hv))).mpr ((spec _).mpr hw.1)⟩
  · intro u v; change G.adj u v ↔ F.adj u v ∨ G.adj u v ∧ ¬ F.adj u v; have := fg u v; grind
  · intro u v w hu hv hw uv uw
    apply Classical.byContradiction; intro vw
    have grow z (hz : H.adj u z) (lz : Leaf F z) (ne : u ≠ z) (safe : Safe F ne) : False := by
      apply hz.2
      apply maxF (plus F u z ne) ⟨plusForest lin ne (high _ hu) lz safe,?_,fun _ _ h => .inl (af _ _ h)⟩
        (fun _ _ h => .inl h) _ _ (.inr (.inl ⟨rfl,rfl⟩))
      rintro a b (h | h)
      · exact fg _ _ h
      · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hz.1
        · exact G.symm _ _ hz.1
    have vn : u ≠ v := fun e => H.loopless _ (e ▸ uv)
    have wn : u ≠ w := fun e => H.loopless _ (e ▸ uw)
    rcases oneSafe lin.1 vn wn vw (high _ hu) (high _ hv) (high _ hw) with h | h
    · exact grow _ uv (high _ hv) vn h
    · exact grow _ uw (high _ hw) wn h


end CubicProof
open CubicProof in
/-- The edges of every subcubic simple graph partition into two linear forests. -/
theorem lac_delta3 : Target_LAC_Delta3 := by
  apply (regularReduction 3 2).mpr
  intro n G reg
  have deg : DegreeAtMost G 3 := fun v => by
    obtain ⟨L,_,len,spec⟩ := reg v
    exact ⟨L,Nat.le_of_eq len,fun u => (spec u).mpr⟩
  let cost (p : SimpleGraph n × SimpleGraph n) := (bad p.1).length + (bad p.2).length
  obtain ⟨R,B,s⟩ := partition reg
  obtain ⟨⟨X,Y⟩,h,minimal⟩ := minimumWitness cost (P := fun p => Split G p.1 p.2) ⟨(R,B),s⟩
  have forest (U V : SimpleGraph n) (s : Split G U V) (eq : cost (U,V) = cost (X,Y)) :
      IsLinearForest U := by
    refine ⟨s.red,?_⟩
    rintro ⟨k,hk,w,inj,adj⟩
    obtain ⟨U',V',new,less⟩ := decrease s deg ⟨k,hk,w,inj,adj⟩
    have bound := minimal (U',V') new
    change cost (U',V') < cost (U,V) at less
    omega
  let F (c : Fin 2) := if c = 0 then X else Y
  refine ⟨F,?_,?_,?_,?_⟩
  · intro c
    match c with
    | 0 => exact forest _ _ h rfl
    | 1 => exact forest _ _ (swap h) (Nat.add_comm ..)
  · intro c u v adj
    apply (h.cover ..).mpr
    match c with
    | 0 => exact .inl adj
    | 1 => exact .inr adj
  · intro c d u v hc hd
    match c,d with
    | 0,0 | 1,1 => rfl
    | 0,1 => exact False.elim (h.disj _ _ hc hd)
    | 1,0 => exact False.elim (h.disj _ _ hd hc)
  · intro u v adj
    rcases (h.cover ..).mp adj with a | b
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩

end LinearArboricity.Solution
