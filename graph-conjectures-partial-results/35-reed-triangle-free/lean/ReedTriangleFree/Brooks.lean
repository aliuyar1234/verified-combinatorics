import ReedTriangleFree.Twins

namespace ReedTriangleFree
namespace FinGraph

variable {n k : Nat} {G : FinGraph n}

/-- A cut between two vertices distinct from p has an edge avoiding p. -/
private theorem boundary (h : G.VertexCritical k) (hk : 0 < k)
    (P : Fin n → Prop) (p : Fin n) (inside : ∃ a, P a ∧ a ≠ p)
    (outside : ∃ b, ¬ P b ∧ b ≠ p) :
    ∃ a b, P a ∧ ¬ P b ∧ a ≠ p ∧ b ≠ p ∧ G.adj a b = true := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, pi, ni⟩ := inside
  obtain ⟨j, pj, nj⟩ := outside
  let left := fun a => decide (P a ∨ a = p)
  let right := fun b => decide (¬ P b ∨ b = p)
  have cover (u v : Fin n) (e : G.adj u v = true) :
      (left u = true ∧ left v = true) ∨ (right u = true ∧ right v = true) := by
    simp only [left, right, decide_eq_true_eq]
    by_cases pu : P u <;> by_cases pv : P v
    · exact Or.inl ⟨.inl pu, .inl pv⟩
    · by_cases a : u = p <;> by_cases b : v = p <;> first
        | exact Or.inl ⟨.inl pu, .inr b⟩
        | exact Or.inr ⟨.inr a, .inl pv⟩
        | exact False.elim (hn ⟨u,v,pu,pv,a,b,e⟩)
    · by_cases a : u = p <;> by_cases b : v = p <;> first
        | exact Or.inl ⟨.inr a, .inl pv⟩
        | exact Or.inr ⟨.inl pu, .inr b⟩
        | exact False.elim (hn ⟨v,u,pv,pu,b,a,(G.symm v u).trans e⟩)
    · exact Or.inr ⟨.inl pu, .inl pv⟩
  obtain ⟨w, wl, wr, wp⟩ := h.no_small_separator hk left right
    ⟨j, by simp [left, pj, nj]⟩ ⟨i, by simp [right, pi, ni]⟩ cover p
  simp_all [left, right]

/-- A list of pairwise adjacent vertices has length at most k. Looplessness
ensures that such a list has no repetitions. -/
def CliqueBound (G : FinGraph n) (k : Nat) : Prop :=
  ∀ xs : List (Fin n), xs.Pairwise (fun u v => G.adj u v = true) → xs.length ≤ k

private structure Fork (G : FinGraph n) where
  x : Fin n
  y : Fin n
  z : Fin n
  nonedge : G.adj x y = false
  xy : x ≠ y
  zx : G.adj z x = true
  zy : G.adj z y = true
  root : Fin n
  vs : List (Fin n)
  growth : Growth G root vs
  ox : x ∉ vs
  oy : y ∉ vs

private theorem growth_length {r xs} (g : Growth G r xs) : xs.length ≤ n := by
  simpa using g.nodup.length_le_of_subset (l₂ := List.finRange n) (fun u _ => List.mem_finRange u)

private theorem connected_fork (h : G.VertexCritical k) (hd : G.MaxDegAtMost k)
    (clique : G.CliqueBound k) (hk : 3 ≤ k) :
    ∃ F : Fork G, ∀ u, u ∉ F.vs → u = F.x ∨ u = F.y := by
  classical
  have pos : 0 < k := by omega
  have vertex : 0 < n := by
    cases n with
    | zero => exact False.elim (h.obstruction ⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩)
    | succ => omega
  let z : Fin n := ⟨0, vertex⟩
  have pair : ∃ x y, G.adj z x = true ∧ G.adj z y = true ∧ x ≠ y ∧ G.adj x y = false := by
    apply Classical.byContradiction
    intro no
    have nd : (G.neighbors z).Nodup := (List.nodup_finRange n).filter _
    have cl : (z :: G.neighbors z).Pairwise (fun u v => G.adj u v = true) := by
      apply List.pairwise_cons.mpr
      refine ⟨fun _ => mem_neighbors.mp, nd.imp_of_mem ?_⟩
      intro x y hx hy xy
      cases e : G.adj x y
      · exact False.elim (no ⟨x,y,mem_neighbors.mp hx,mem_neighbors.mp hy,xy,e⟩)
      · rfl
    have big := h.min_degree pos z
    change k ≤ (G.neighbors z).length at big
    have small := clique _ cl
    simp at small
    omega
  obtain ⟨x,y,zx,zy,xy,miss⟩ := pair
  have nx : x ≠ z := by intro eq; simp [eq, G.loopless] at zx
  have ny : y ≠ z := by intro eq; simp [eq, G.loopless] at zy
  let start : Fork G := ⟨x,y,z,miss,xy,zx,zy,z,[z],.start,by simpa using nx,by simpa using ny⟩
  obtain ⟨F, best⟩ := minimize (fun f : Fork G => n - f.vs.length) start
  have maximal (D : Fork G) : D.vs.length ≤ F.vs.length := by
    have := best D
    have := growth_length D.growth
    have := growth_length F.growth
    omega
  have sealed (v w) (hv : v ∈ F.vs) (hw : w ∉ F.vs) (e : G.adj v w = true) :
      w = F.x ∨ w = F.y := by
    apply Classical.byContradiction
    intro no
    let D : Fork G := {F with
      vs := w :: F.vs
      growth := .add F.growth hw hv ((G.symm w v).trans e)
      ox := by simp only [List.mem_cons]; exact fun hh => hh.elim (fun eq => no (.inl eq.symm)) F.ox
      oy := by simp only [List.mem_cons]; exact fun hh => hh.elim (fun eq => no (.inr eq.symm)) F.oy}
    have := maximal D
    change F.vs.length + 1 ≤ F.vs.length at this
    omega
  refine ⟨F, fun t outside => ?_⟩
  apply Classical.byContradiction
  intro no
  have tx : t ≠ F.x := fun eq => no (.inl eq)
  have ty : t ≠ F.y := fun eq => no (.inr eq)
  let beyond := fun w => w ∉ F.vs ∧ w ≠ F.x ∧ w ≠ F.y
  have rootX : F.root ≠ F.x := fun eq => F.ox (eq ▸ F.growth.root_mem)
  have rootY : F.root ≠ F.y := fun eq => F.oy (eq ▸ F.growth.root_mem)
  obtain ⟨v, a, hv, ha, _, ax, eva⟩ := boundary h pos (· ∈ F.vs) F.x
    ⟨F.root,F.growth.root_mem,rootX⟩ ⟨t,outside,tx⟩
  have ay := (sealed v a hv ha eva).resolve_left ax
  subst a
  obtain ⟨q, a, hq, ha, _, ay, eqa⟩ := boundary h pos (· ∈ F.vs) F.y
    ⟨F.root,F.growth.root_mem,rootY⟩ ⟨t,outside,ty⟩
  have ax := (sealed q a hq ha eqa).resolve_right ay
  subst a
  -- If a neighbor of one endpoint could escape its neighborhood in the far side,
  -- the old connected list, grown by the other endpoint, would contradict maximality.
  have force {l r w b c} (lr : l ≠ r) (ol : l ∉ F.vs) (orr : r ∉ F.vs)
      (wm : w ∈ F.vs) (ew : G.adj w r = true) (bl : G.adj b l = true)
      (bc : G.adj b c = true) (oc : c ∉ F.vs) (cl : c ≠ l) (cr : c ≠ r) :
      G.adj l c = true := by
    cases e : G.adj l c with
    | true => rfl
    | false =>
      let D : Fork G := ⟨l,c,b,e,Ne.symm cl,bl,bc,F.root,r :: F.vs,
        .add F.growth orr wm ((G.symm _ _).trans ew),by simp [lr,ol],by simp [cr,oc]⟩
      have imp := maximal D
      change F.vs.length + 1 ≤ F.vs.length at imp
      omega
  obtain ⟨b, p, hb, hp, _, py, ebp⟩ := boundary h pos beyond F.y
    ⟨t,⟨outside, tx, ty⟩,ty⟩ ⟨F.root,fun hh => hh.1 F.growth.root_mem,rootY⟩
  have pOut : p ∉ F.vs := fun pin =>
    (sealed p b pin hb.1 ((G.symm p b).trans ebp)).elim hb.2.1 hb.2.2
  have px : p = F.x := Classical.byContradiction fun ne => hp ⟨pOut,ne,py⟩
  subst p
  let zone := fun w => beyond w ∧ G.adj w F.x = true
  obtain ⟨u, p, hu, hp, _, px, eup⟩ := boundary h pos zone F.x
    ⟨b,⟨hb,ebp⟩,hb.2.1⟩ ⟨F.root, fun hh => hh.1.1 F.growth.root_mem,rootX⟩
  have outsideOf {w j} (hw : beyond w) (e : G.adj w j = true) : j ∉ F.vs := fun inside =>
    (sealed j w inside hw.1 ((G.symm j w).trans e)).elim hw.2.1 hw.2.2
  have outP := outsideOf hu.1 eup
  have py : p = F.y := by
    apply Classical.byContradiction
    intro py
    exact hp ⟨⟨outP,px,py⟩,(G.symm _ _).trans (force F.xy F.ox F.oy hv eva hu.2 eup outP px py)⟩
  subst p
  let common := (G.neighbors F.x).filter (G.adj F.y)
  have um : u ∈ common := by simp [common,(G.symm F.x u).trans hu.2,(G.symm F.y u).trans eup]
  have sub : G.neighbors u ⊆ common.erase u ++ [F.x,F.y] := by
    intro c hc
    have ec := mem_neighbors.mp hc
    by_cases cx : c = F.x
    · simp [cx]
    by_cases cy : c = F.y
    · simp [cy]
    have oc := outsideOf hu.1 ec
    have ex := force F.xy F.ox F.oy hv eva hu.2 ec oc cx cy
    have ey := force (Ne.symm F.xy) F.oy F.ox hq eqa eup ec oc cy cx
    have ne : c ≠ u := by intro e; simp [e,G.loopless] at ec
    exact List.mem_append_left _ ((List.mem_erase_of_ne ne).mpr (by simp [common,ex,ey]))
  have nd : (G.neighbors u).Nodup := (List.nodup_finRange n).filter _
  have lower := nd.length_le_of_subset sub
  simp [List.length_erase_of_mem um] at lower
  have dU : k ≤ (G.neighbors u).length := h.min_degree pos u
  have privateCount (x y : Fin n) : (G.neighbors x).length =
      ((G.neighbors x).filter (G.adj y)).length +
        ((G.neighbors x).filter (fun j => !G.adj y j)).length := by
    simpa [List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (G.adj y) (l := G.neighbors x))
  have eqCommon : (G.neighbors F.y).filter (G.adj F.x) = common := by
    simp [common,neighbors,List.filter_filter,Bool.and_comm]
  have lx := privateCount F.x F.y
  have ly := privateCount F.y F.x
  rw [eqCommon] at ly
  change (G.neighbors F.x).length = common.length + _ at lx
  have dx : (G.neighbors F.x).length ≤ k := hd _
  have dy : (G.neighbors F.y).length ≤ k := hd _
  have count := h.private_degree_sum pos _ _ F.xy F.nonedge (fun w _ _ => hd w)
  have nz := List.length_pos_of_mem um
  omega

theorem Growth.reroot {r vs} (g : Growth G r vs) (z : Fin n) (hz : z ∈ vs) :
    ∃ ws, Growth G z ws ∧ ws ⊆ vs ∧ vs ⊆ ws := by
  classical
  let Choices := {ws : List (Fin n) // Growth G z ws ∧ ws ⊆ vs}
  let start : Choices := ⟨[z], .start, by simpa using hz⟩
  obtain ⟨C, best⟩ := minimize (fun w : Choices => n - w.val.length) start
  refine ⟨C.val, C.property.1, C.property.2, ?_⟩
  apply g.propagate (· ∈ C.val) _ ⟨z,hz,C.property.1.root_mem⟩
  intro u _ v hv e hu
  apply Classical.byContradiction
  intro fresh
  let D : Choices := ⟨v :: C.val, .add C.property.1 fresh hu ((G.symm _ _).trans e),
    fun a ha => (List.mem_cons.mp ha).elim (fun eq => eq ▸ hv) (fun hr => C.property.2 hr)⟩
  have small := growth_length D.property.1
  have bestD := best D
  change _ + 1 ≤ n at small
  change n - C.val.length ≤ n - (C.val.length+1) at bestD
  omega

/-- Brooks's theorem for maximum degree at most k ≥ 3 and clique number at most k. -/
theorem brooks (hk : 3 ≤ k) (hd : G.MaxDegAtMost k) (clique : G.CliqueBound k) : G.Colorable k := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Classical.byContradiction
    intro bad
    have h : G.VertexCritical k := by
      refine ⟨bad, fun pos s omitted => colorOn_of_onList pos s ?_⟩
      let xs := (List.finRange n).filter s
      obtain ⟨v,hv⟩ := omitted
      have small : xs.length < n := by
        simpa [xs] using (List.length_filter_lt_length_iff_exists (p := s)).mpr
          ⟨v,List.mem_finRange v,by simp [hv]⟩
      apply ih xs.length small (G := G.onList xs)
      · intro i
        rw [G.deg_onList, List.countP_filter]
        apply Nat.le_trans _ (hd xs[i.val])
        simp only [deg, ← List.countP_eq_length_filter (p := G.adj xs[i.val])]
        apply List.countP_mono_left
        simp +contextual
      · intro l hl
        have hp : (l.map (fun i => xs[i.val])).Pairwise (fun a b => G.adj a b = true) :=
          List.pairwise_map.mpr hl
        simpa using clique _ hp
    obtain ⟨F, covers⟩ := connected_fork h hd clique hk
    have zz := G.loopless F.z
    have zx : F.z ≠ F.x := by intro eq; have := F.zx; grind
    have zy : F.z ≠ F.y := by intro eq; have := F.zy; grind
    have member : F.z ∈ F.vs := Classical.byContradiction fun hn => (covers _ hn).elim zx zy
    obtain ⟨xs, grow, sub, sup⟩ := F.growth.reroot F.z member
    have classify (u : Fin n) (hu : u ∉ xs) := covers u (fun hm => hu (sup hm))
    have nonedge := F.nonedge
    apply bad
    apply color_growth hd F.xy F.zx F.zy grow (fun hx => F.ox (sub hx)) (fun hy => F.oy (sub hy))
      (fun _ => ⟨0, by omega⟩) rfl
    intro u v hu hv e
    rcases classify u hu with a|a <;> rcases classify v hv with b|b <;>
      subst u <;> subst v <;> simp_all [G.loopless, G.symm F.y F.x]

theorem TriangleFree.cliqueBound (ht : G.TriangleFree) : G.CliqueBound 2 := by
  intro xs hp
  match xs with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: l =>
    have e := List.pairwise_cons.mp hp
    have bad := ht a b c (e.1 b (by simp)) ((List.pairwise_cons.mp e.2).1 c (by simp))
    have := e.1 c (by simp)
    simp [bad] at this

end FinGraph

theorem brooks_triangleFree (k : Nat) (hk : 3 ≤ k) : Target_Reed_TriangleFree k k :=
  fun _ _ ht hd => FinGraph.brooks hk hd (fun l h => Nat.le_trans (ht.cliqueBound l h) (by omega))

theorem brooks_delta3 : Target_Brooks_TriangleFree_Delta3 := brooks_triangleFree 3 (by decide)

theorem brooks_delta4 : Target_Brooks_TriangleFree_Delta4 := brooks_triangleFree 4 (by decide)

end ReedTriangleFree
