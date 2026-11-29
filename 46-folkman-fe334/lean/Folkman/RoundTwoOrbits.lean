import Folkman.Orbit
import Folkman.RoundTwoData

namespace Folkman.Solution.RoundTwo
open Punctured Punctured.Orbit

def kept (a : Residue) : Bool := keepBits.testBit a.val

set_option maxRecDepth 16384 in
private theorem decoded : ∀ a : Residue, kept a → label (vertexFor a) = a.val := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem vertex_decode : ∀ v : Vertex, v.val < top →
    let a : Residue := ⟨label v % 785,Nat.mod_lt _ (by decide)⟩
    label v < 785 ∧ kept a = true ∧ vertexFor a = v := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem keep_action : ∀ x : Residue, ∀ r : Rotation,
    kept (rotate r x) = kept x ∧ (rotate r x).val % 5 = x.val % 5 := by decide +kernel

def OrderedEdge (a b : Residue) : Prop :=
  kept a = true ∧ kept b = true ∧ a.val % 5 < b.val % 5 ∧ near a.val b.val = true

def OrderedTriangle (t : Cell) : Prop :=
  OrderedEdge t.a t.b ∧ OrderedEdge t.b t.c ∧ OrderedEdge t.a t.c

theorem rotation_class (r : Rotation) (x : Residue) : (rotate r x).val % 5 = x.val % 5 :=
  (keep_action x r).2

private theorem edge_rotate {a b : Residue} (h : OrderedEdge a b) (r : Rotation) :
    OrderedEdge (rotate r a) (rotate r b) := by
  refine ⟨(keep_action a r).1.trans h.1,(keep_action b r).1.trans h.2.1,?_,?_⟩
  · rw [(keep_action a r).2,(keep_action b r).2]
    exact h.2.2.1
  · change steps.testBit (delta (rotate r a) (rotate r b)).val = true
    rw [rotate_delta]
    exact (phase_law (delta a b) h.2.2.2 r).2

theorem move_triangle {t : Cell} (h : OrderedTriangle t) (r : Rotation) :
    OrderedTriangle (move r t) :=
  ⟨edge_rotate h.1 r,edge_rotate h.2.1 r,edge_rotate h.2.2 r⟩

private theorem back : ∀ d : Residue, steps.testBit d.val =
    steps.testBit ((785-d.val)%785) := by decide +kernel

theorem edge_adj {a b : Residue} (h : OrderedEdge a b) :
    candidate.adj (vertexFor a) (vertexFor b) := by
  have ha := decoded a h.1
  have hb := decoded b h.2.1
  change label (vertexFor a) = a.val at ha
  change label (vertexFor b) = b.val at hb
  have ne : vertexFor a ≠ vertexFor b := by
    intro e
    rw [e,hb] at ha
    have := h.2.2.1
    omega
  have hn : near b.val a.val = true := by
    have eq : diff b.val a.val = (785-(delta a b).val)%785 := by
      dsimp [delta,diff]; omega
    unfold near
    rw [eq,← back]
    exact h.2.2.2
  refine ⟨ne,?_,?_⟩ <;> simp [ha,hb,join,show a.val ≠ 786 by omega,
    show b.val ≠ 786 by omega,a.isLt,b.isLt,h.2.2.2,hn]

private def add (a d : Residue) : Residue := ⟨(a.val+d.val)%785,Nat.mod_lt _ (by decide)⟩
private theorem add_diff (a b : Residue) : add a (delta a b) = b := Fin.ext (translate a b)

def directions := (List.finRange 785).filter fun d => steps.testBit d.val && decide (phase d.val = 0)
def extensions (d : Residue) := (List.finRange 785).filter fun q => steps.testBit q.val && near d.val q.val

def edgeReps := ((List.finRange 785).flatMap fun a => directions.map fun d =>
    (⟨a,add a d,a⟩ : Cell)).filter fun t =>
    kept t.a && kept t.b && decide (t.a.val%5 < t.b.val%5)

def triangleReps := ((List.finRange 785).flatMap fun a => directions.flatMap fun d =>
    (extensions d).map fun q => (⟨a,add a d,add a q⟩ : Cell)).filter fun t =>
    kept t.a && kept t.b && kept t.c && decide (t.a.val%5 < t.b.val%5 ∧ t.b.val%5 < t.c.val%5)

private theorem delta_add (a d : Residue) : delta a (add a d) = d := by
  apply Fin.ext; dsimp [delta,diff,add]; omega
private theorem delta_shift (a b c : Residue) :
    delta (delta a b) (delta a c) = delta b c := by
  apply Fin.ext; dsimp [delta,diff]; omega

private theorem dir (d : Residue) :
    d ∈ directions ↔ steps.testBit d.val = true ∧ phase d.val = 0 := by simp [directions]
private theorem extn (d q : Residue) :
    q ∈ extensions d ↔ steps.testBit q.val = true ∧ near d.val q.val = true := by simp [extensions]

private theorem map_nodup {xs : List α} (h : xs.Nodup) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun a b ne eq => ne (inj a b eq)) h

private theorem flat_nodup {xs : List α} (h : xs.Nodup) (f : α → List β)
    (key : β → α) (inner : ∀ a, (f a).Nodup) (owns : ∀ a, ∀ v ∈ f a, key v = a) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => inner a,List.Pairwise.imp (fun {a b} ne x hx y hy eq => ?_) h⟩
  exact ne ((owns a x hx).symm.trans ((congrArg key eq).trans (owns b y hy)))

private theorem dir_unique : directions.Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange 785)
private theorem ext_unique (d : Residue) : (extensions d).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange 785)

theorem edge_reps_nodup : edgeReps.Nodup := by
  apply List.Pairwise.filter
  apply flat_nodup (List.nodup_finRange 785) _ Cell.a
  · intro a
    apply map_nodup dir_unique
    intro d e eq
    have h := congrArg (fun t : Cell => delta a t.b) eq
    simpa only [delta_add] using h
  · intro a v hv
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    rfl

theorem triangle_reps_nodup : triangleReps.Nodup := by
  apply List.Pairwise.filter
  apply flat_nodup (List.nodup_finRange 785) _ Cell.a
  · intro a
    apply flat_nodup dir_unique _ (fun t : Cell => delta a t.b)
    · intro d
      apply map_nodup (ext_unique d)
      intro q r eq
      have h := congrArg (fun t : Cell => delta a t.c) eq
      simpa only [delta_add] using h
    · intro d v hv
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
      exact delta_add a d
  · intro a v hv
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hv
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hd
    rfl

theorem edge_reps (t : Cell) : t ∈ edgeReps ↔ OrderedEdge t.a t.b ∧ offset t = 0 ∧ t.c = t.a := by
  constructor
  · intro mem
    obtain ⟨mem,conds⟩ := List.mem_filter.mp mem
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hm
    subst t
    obtain ⟨join,ph⟩ := (dir d).mp hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at conds
    refine ⟨⟨conds.1.1,conds.1.2,conds.2,?_⟩,?_,rfl⟩
    · change steps.testBit (delta a (add a d)).val = true; rwa [delta_add]
    · change phase (delta a (add a d)).val = 0; rwa [delta_add]
  · rintro ⟨h,off,eq⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨t.a,by simp,List.mem_map.mpr
      ⟨delta t.a t.b,(dir _).mpr ⟨h.2.2.2,off⟩,?_⟩⟩,?_⟩
    · cases t; simp_all [add_diff]
    · simp [h.1,h.2.1,h.2.2.1]

theorem triangle_reps (t : Cell) : t ∈ triangleReps ↔ OrderedTriangle t ∧ offset t = 0 := by
  constructor
  · intro mem
    obtain ⟨mem,conds⟩ := List.mem_filter.mp mem
    obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
    subst t
    obtain ⟨join,ph⟩ := (dir d).mp hd
    obtain ⟨join',rel⟩ := (extn d q).mp hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at conds
    have joined (e : Residue) (h : steps.testBit e.val = true) : near a.val (add a e).val = true := by
      change steps.testBit (delta a (add a e)).val = true; rwa [delta_add]
    have val := delta_shift a (add a d) (add a q)
    rw [delta_add,delta_add] at val
    have last : near (add a d).val (add a q).val = true := by
      change steps.testBit (delta (add a d) (add a q)).val = true
      rw [← val]; exact rel
    refine ⟨⟨⟨conds.1.1.1,conds.1.1.2,conds.2.1,joined d join⟩,
      ⟨conds.1.1.2,conds.1.2,conds.2.2,last⟩,
      ⟨conds.1.1.1,conds.1.2,Nat.lt_trans conds.2.1 conds.2.2,joined q join'⟩⟩,?_⟩
    change phase (delta a (add a d)).val = 0; rwa [delta_add]
  · rintro ⟨h,off⟩
    apply List.mem_filter.mpr
    have ext : delta t.a t.c ∈ extensions (delta t.a t.b) := by
      refine (extn _ _).mpr ⟨h.2.2.2.2.2,?_⟩
      change steps.testBit (delta (delta t.a t.b) (delta t.a t.c)).val = true
      rw [delta_shift]; exact h.2.1.2.2.2
    refine ⟨List.mem_flatMap.mpr ⟨t.a,by simp,List.mem_flatMap.mpr
      ⟨delta t.a t.b,(dir _).mpr ⟨h.1.2.2.2,off⟩,List.mem_map.mpr
      ⟨delta t.a t.c,ext,?_⟩⟩⟩,?_⟩
    · cases t; simp [add_diff]
    · simp [h.1.1,h.1.2.1,h.2.2.2.1,h.1.2.2.1,h.2.1.2.2.1]

theorem triangle_expansion {t : Cell} (h : OrderedTriangle t) :
    representative t ∈ triangleReps ∧ move (offset t) (representative t) = t ∧
    ∀ s ∈ triangleReps, ∀ r, move r s = t → r = offset t ∧ s = representative t := by
  refine ⟨(triangle_reps _).mpr ⟨move_triangle h _,normalized h.1.2.2.2⟩,reconstruct t,?_⟩
  intro s hs r eq
  obtain ⟨phys,off⟩ := (triangle_reps _).mp hs
  have ⟨a,b⟩ := unique_expansion phys.1.2.2.2 off eq
  exact ⟨a.symm,b.symm⟩

theorem edge_expansion {a b : Residue} (h : OrderedEdge a b) :
    let t : Cell := ⟨a,b,a⟩
    representative t ∈ edgeReps ∧ move (offset t) (representative t) = t ∧
    ∀ s ∈ edgeReps, ∀ r, move r s = t → r = offset t ∧ s = representative t := by
  let t : Cell := ⟨a,b,a⟩
  change representative t ∈ edgeReps ∧ _
  refine ⟨(edge_reps _).mpr ⟨edge_rotate h _,normalized h.2.2.2,rfl⟩,reconstruct t,?_⟩
  intro s hs r eq
  obtain ⟨phys,off,_⟩ := (edge_reps _).mp hs
  have ⟨u,v⟩ := unique_expansion phys.2.2.2 off eq
  exact ⟨u.symm,v.symm⟩

def residueOf (v : Vertex) : Residue := ⟨label v % 785,Nat.mod_lt _ (by decide)⟩

theorem core_facts {v w : Vertex} (hv : v.val < top) (hw : w.val < top)
    (h : candidate.adj v w) :
    near (residueOf v).val (residueOf w).val = true ∧ label v % 5 ≠ label w % 5 := by
  have A := (vertex_decode v hv).1
  have B := (vertex_decode w hw).1
  have J := h.2.1
  change join (label v) (label w) at J
  simp [join,show label v ≠ 786 by omega,show label w ≠ 786 by omega] at J
  refine ⟨by simpa [residueOf,Nat.mod_eq_of_lt A,Nat.mod_eq_of_lt B] using J.2.2,?_⟩
  have unit : ∀ d : Residue, steps.testBit d.val = true → d.val % 5 ≠ 0 := by decide +kernel
  have hd := unit ⟨diff (label v) (label w),Nat.mod_lt _ (by decide)⟩ J.2.2
  change diff (label v) (label w) % 5 ≠ 0 at hd
  unfold diff at hd
  omega

theorem ordered_of_graph {v w : Vertex} (hv : v.val < top) (hw : w.val < top)
    (h : candidate.adj v w) (ord : label v % 5 < label w % 5) :
    OrderedEdge (residueOf v) (residueOf w) := by
  have A := vertex_decode v hv
  have B := vertex_decode w hw
  exact ⟨A.2.1,B.2.1,by simpa [residueOf,Nat.mod_eq_of_lt A.1,Nat.mod_eq_of_lt B.1] using ord,
    (core_facts hv hw h).1⟩

def SameThree (a b c u v w : Vertex) : Prop :=
  (a,b,c) = (u,v,w) ∨ (a,b,c) = (u,w,v) ∨ (a,b,c) = (v,u,w) ∨
  (a,b,c) = (v,w,u) ∨ (a,b,c) = (w,u,v) ∨ (a,b,c) = (w,v,u)

theorem graph_triangle_expands {u v w : Vertex}
    (hu : u.val < top) (hv : v.val < top) (hw : w.val < top)
    (uv : candidate.adj u v) (vw : candidate.adj v w) (uw : candidate.adj u w) :
    ∃ s ∈ triangleReps, ∃ r, let t := move r s
      SameThree (vertexFor t.a) (vertexFor t.b) (vertexFor t.c) u v w := by
  have build (a b c : Vertex) (ha : a.val < top) (hb : b.val < top) (hc : c.val < top)
      (ab : candidate.adj a b) (bc : candidate.adj b c) (ac : candidate.adj a c)
      (ord : label a % 5 < label b % 5 ∧ label b % 5 < label c % 5)
      (orderEq : SameThree a b c u v w) : ∃ s ∈ triangleReps, ∃ r, let t := move r s
        SameThree (vertexFor t.a) (vertexFor t.b) (vertexFor t.c) u v w := by
    let t : Cell := ⟨residueOf a,residueOf b,residueOf c⟩
    have ht : OrderedTriangle t := ⟨ordered_of_graph ha hb ab ord.1,ordered_of_graph hb hc bc ord.2,
      ordered_of_graph ha hc ac (Nat.lt_trans ord.1 ord.2)⟩
    obtain ⟨mem,eq,_⟩ := triangle_expansion ht
    refine ⟨_,mem,offset t,?_⟩
    dsimp only
    rw [eq]
    change SameThree (vertexFor (residueOf a)) (vertexFor (residueOf b)) (vertexFor (residueOf c)) u v w
    simpa only [(vertex_decode a ha).2.2,(vertex_decode b hb).2.2,(vertex_decode c hc).2.2,residueOf] using orderEq
  have n₁ := (core_facts hu hv uv).2
  have n₂ := (core_facts hv hw vw).2
  have n₃ := (core_facts hu hw uw).2
  have vu := candidate.symm _ _ uv
  have wv := candidate.symm _ _ vw
  have wu := candidate.symm _ _ uw
  by_cases x : label u%5 < label v%5 <;> by_cases y : label v%5 < label w%5 <;>
    by_cases z : label u%5 < label w%5
  all_goals first
    | exact build u v w hu hv hw uv vw uw (by omega) (by simp [SameThree])
    | exact build u w v hu hw hv uw wv uv (by omega) (by simp [SameThree])
    | exact build v u w hv hu hw vu uw vw (by omega) (by simp [SameThree])
    | exact build v w u hv hw hu vw wu vu (by omega) (by simp [SameThree])
    | exact build w u v hw hu hv wu uv wv (by omega) (by simp [SameThree])
    | exact build w v u hw hv hu wv vu wu (by omega) (by simp [SameThree])

end Folkman.Solution.RoundTwo
