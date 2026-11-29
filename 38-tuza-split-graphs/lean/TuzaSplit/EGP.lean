import TuzaSplit.Books

namespace TuzaSplit.EGP

def key (a b : Fin n) : Edge n  := if a ≤ b then (a,b) else (b,a)

theorem key_comm (a b : Fin n) : key a b = key b a := by
  unfold key
  split <;> split <;> simp_all <;> omega

theorem key_cases (a b : Fin n) : key a b = (a,b) ∨ key a b = (b,a) := by
  unfold key
  split <;> simp

private theorem key_inj (a b c : Fin n) (h : key a b = key a c) : b = c := by
  rcases key_cases a b with h₁|h₁ <;> rcases key_cases a c with h₂|h₂ <;> grind

private def neighbors (V : List (Fin n)) (E : List (Edge n)) (a : Fin n) :=
  V.filter (fun b => E.contains (key a b))

private theorem neighbor {V : List (Fin n)} {E : List (Edge n)} {a b} :
    b ∈ neighbors V E a ↔ b ∈ V ∧ key a b ∈ E := by simp [neighbors]

private theorem least {α} (f : α → Nat) (V : List α) (hh : V ≠ []) :
    ∃ v ∈ V, ∀ u ∈ V, f v ≤ f u := by
  induction V with
  | nil => contradiction
  | cons a as ih =>
    by_cases he : as = []
    · subst as; exact ⟨a,by simp,by simp⟩
    obtain ⟨b,hb,hmin⟩ := ih he
    by_cases hab : f a ≤ f b
    · exact ⟨a,by simp,fun u hu => (List.mem_cons.mp hu).elim (by rintro rfl; omega)
        (fun h => Nat.le_trans hab (hmin u h))⟩
    · exact ⟨b,List.mem_cons_of_mem _ hb,fun u hu => (List.mem_cons.mp hu).elim
        (by rintro rfl; omega) (hmin u)⟩

private theorem intersect {α} {A B V : List α} (ha : A.Nodup) (hb : B.Nodup)
    (subA : A ⊆ V) (subB : B ⊆ V) (large : V.length < A.length + B.length) :
    ∃ x ∈ A, x ∈ B := by
  apply Classical.byContradiction
  intro h
  have nd : (A ++ B).Nodup := List.nodup_append.mpr ⟨ha,hb,by grind⟩
  have := nd.length_le_of_subset (show A ++ B ⊆ V by grind)
  simp at this
  omega

/-- Select t disjoint bases inside the unused neighbors of the pivot. -/
private theorem pair_neighbors (V : List (Fin n)) (E : List (Edge n))
    (nv : V.Nodup) (simple : ∀ e ∈ E, e.1 < e.2)
    (d : Nat) (leastDegree : ∀ a ∈ V, d ≤ (neighbors V E a).length)
    (t : Nat) (U : List (Fin n)) (nu : U.Nodup) (sub : U ⊆ V)
    (enough : 2*t ≤ U.length) (dense : t > 0 → V.length + 2*t ≤ U.length + d + 1) :
    ∃ P : List (Edge n), P.length = t ∧
      (P.flatMap (fun e => [e.1,e.2])).Nodup ∧
      ∀ e ∈ P, e ∈ E ∧ e.1 ∈ U ∧ e.2 ∈ U := by
  induction t generalizing U with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show U.length > 0 by omega)
    have h := dense (by omega)
    have hd := leastDegree a (sub ha)
    obtain ⟨b,hb,hab⟩ := intersect nu (B := neighbors V E a) (nv.filter _) sub
      (show neighbors V E a ⊆ V from fun _ hx => (neighbor.mp hx).1) (by omega)
    have he := (neighbor.mp hab).2
    have ne : a ≠ b := by
      rintro rfl
      have := simple _ he
      simp [key] at this
    let W := (U.erase a).erase b
    have hb' : b ∈ U.erase a := by
      have := (List.perm_cons_erase ha).mem_iff.mp hb
      grind
    have lw : W.length + 2 = U.length := by
      simp only [W,List.length_erase_of_mem hb',List.length_erase_of_mem ha]
      omega
    have sw : W ⊆ U := fun _ hx => List.erase_subset (List.erase_subset hx)
    obtain ⟨P,lp,np,sp⟩ := ih W ((nu.erase a).erase b) (fun _ hx => sub (sw hx)) (by omega)
      (by intro; omega)
    have absent : a ∉ W ∧ b ∉ W := ⟨fun h => nu.not_mem_erase (List.erase_subset h),
      (nu.erase a).not_mem_erase⟩
    have ends : ∀ u ∈ P.flatMap (fun e => [e.1,e.2]), u ∈ W := by
      simpa only [List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using
        (show ∀ u, (∃ e ∈ P, u = e.1 ∨ u = e.2) → u ∈ W by grind)
    refine ⟨key a b :: P,by simp [lp],?_,?_⟩
    · rcases key_cases a b with kk|kk <;>
        simp only [List.flatMap_cons,kk,List.cons_append,List.nil_append,List.nodup_cons] <;> grind
    · intro e hh
      rcases List.mem_cons.mp hh with rfl|hp
      · rcases key_cases a b with kk|kk <;> grind
      · exact ⟨(sp e hp).1,sw (sp e hp).2.1,sw (sp e hp).2.2⟩

def triple (v : Fin n) (e : Edge n) : Triangle n :=
  if v < e.1 then (v,e.1,e.2) else if v < e.2 then (e.1,v,e.2) else (e.1,e.2,v)

theorem triple_spec {v : Fin n} {e : Edge n} (lt : e.1 < e.2)
    (na : v ≠ e.1) (nb : v ≠ e.2) :
    let t := triple v e
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    ∀ f, f ∈ triEdges t ↔ f = e ∨ f = key v e.1 ∨ f = key v e.2 := by
  obtain ⟨a,b⟩ := e
  dsimp only at lt na nb
  simp only [triple]
  split <;> (try split) <;> simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false,key]
  all_goals grind (splits := 8)

private theorem floor_step (s : Nat) : (s+1)*(s+1)/4 = s*s/4 + (s+1)/2 := by
  have he : s = 2*(s/2) + s%2 := by omega
  generalize hh : s/2 = u at he
  have hh' : s%2 = 0 ∨ s%2 = 1 := by omega
  rcases hh' with h|h <;> rw [h] at he <;> rw [he] <;>
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.add_zero,Nat.mul_assoc] <;> omega

private theorem spoke_vs_base {v a : Fin n} {e : Edge n} (ha : v ≠ e.1) (hb : v ≠ e.2) :
    key v a ≠ e := by
  rcases key_cases v a with eq|eq <;> grind

/-- Select triangles from a simple edge list until the remaining singleton edges
and the selected triangles use at most the balanced-cut bound in total. -/
theorem packing (V : List (Fin n)) (E : List (Edge n)) (nv : V.Nodup) (ne : E.Nodup)
    (edges : ∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) :
    ∃ p : List (Triangle n), p.Pairwise TriEdgeDisjoint ∧
      (∀ t ∈ p, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ∀ e ∈ triEdges t, e ∈ E) ∧
      E.length ≤ V.length * V.length / 4 + 2*p.length := by
  classical
  by_cases empty : V = []
  · subst V
    have : E = [] := by
      cases E with
      | nil => rfl
      | cons e es => exact False.elim (by simpa using (edges e List.mem_cons_self).2.1)
    subst E
    exact ⟨[],by simp,by simp,by simp⟩
  obtain ⟨v,hv,hmin⟩ := least (fun a => (neighbors V E a).length) V empty
  let U := neighbors V E v
  let d := U.length
  have notself : v ∉ U := by
    intro hh
    have := (edges _ (neighbor.mp hh).2).1
    simp [key] at this
  let W := V.erase v
  have sizeW : W.length + 1 = V.length := by
    have := List.length_pos_iff_exists_mem.mpr ⟨_,hv⟩
    simp only [W,List.length_erase_of_mem hv]; omega
  have inW {a} (ha : a ∈ V) (diff : a ≠ v) : a ∈ W := by
    have := (List.perm_cons_erase hv).mem_iff.mp ha
    grind
  have subU : U ⊆ W := fun _ hu => inW (neighbor.mp hu).1 (fun eq => notself (eq ▸ hu))
  have small : d ≤ W.length := List.Nodup.length_le_of_subset (nv.filter _) subU
  let t := d - V.length/2
  obtain ⟨P,lp,np,sp⟩ := pair_neighbors V E nv (fun e he => (edges e he).1)
    d hmin t U (nv.filter _) (fun _ hu => (neighbor.mp hu).1) (by dsimp [t]; omega)
    (by dsimp [t]; omega)
  let R := E.filter (fun e => e.1 != v && e.2 != v && !P.contains e)
  have residual (e) : e ∈ R ↔ e ∈ E ∧ e.1 ≠ v ∧ e.2 ≠ v ∧ e ∉ P := by
    simp [R,and_assoc]
  have Rspec e (hr : e ∈ R) : e.1 < e.2 ∧ e.1 ∈ W ∧ e.2 ∈ W := by
    have ⟨he,ha,hb,_⟩ := (residual e).mp hr
    have ⟨lt,va,vb⟩ := edges _ he
    exact ⟨lt,inW va ha,inW vb hb⟩
  obtain ⟨p,dis,valid,bound⟩ := packing W R (nv.erase _) (ne.filter _) Rspec
  have spec (e) (hp : e ∈ P) := triple_spec (v := v) (edges _ (sp _ hp).1).1
    (fun h => notself (h ▸ (sp e hp).2.1)) (fun h => notself (h ▸ (sp e hp).2.2))
  have basefree {e} (he : e ∈ P) (a) : key v a ≠ e :=
    spoke_vs_base (fun eq => notself (eq ▸ (sp _ he).2.1)) (fun eq => notself (eq ▸ (sp _ he).2.2))
  have between := (List.pairwise_flatMap.mp np).2
  have disP : (P.map (triple v)).Pairwise TriEdgeDisjoint := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have diff := List.pairwise_iff_getElem.mp between i j hi hj hij
    have h₁ := List.getElem_mem (l := P) hi
    have h₂ := List.getElem_mem (l := P) hj
    intro f hf hg
    have A := ((spec _ h₁).2.2 f).mp hf
    have B := ((spec _ h₂).2.2 f).mp hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at diff
    grind [key_inj]
  have pieces : ((P.map (triple v)) ++ p).Pairwise TriEdgeDisjoint := by
    refine List.pairwise_append.mpr ⟨disP,dis,?_⟩
    intro s hs u hu f hf hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    have ⟨_,ha,hb,hp⟩ := (residual f).mp ((valid u hu).2.2 f hg)
    rcases ((spec e he).2.2 f).mp hf with rfl|rfl|rfl
    · contradiction
    all_goals exact spoke_vs_base (Ne.symm ha) (Ne.symm hb) rfl
  refine ⟨_,pieces,?_,?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
      have ⟨h₁,h₂,eq⟩ := spec e he
      refine ⟨h₁,h₂,fun f hf => ?_⟩
      rcases (eq f).mp hf with rfl|rfl|rfl
      · exact (sp _ he).1
      · exact (neighbor.mp (sp e he).2.1).2
      · exact (neighbor.mp (sp e he).2.2).2
    · have ⟨h₁,h₂,h₃⟩ := valid s hs
      exact ⟨h₁,h₂,fun f hf => ((residual f).mp (h₃ f hf)).1⟩
  · have count := ne.length_le_of_subset (l₂ := U.map (key v) ++ P ++ R) (by
      intro e he
      have ⟨lt,ha,hb⟩ := edges _ he
      have ke : key e.1 e.2 = e := by simp [key,show e.1 ≤ e.2 by omega]
      by_cases eq : e.1 = v
      · apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨e.2,neighbor.mpr ⟨hb,by simpa [← eq,ke] using he⟩,eq ▸ ke⟩
      by_cases eq' : e.2 = v
      · have ke' : key v e.1 = e := by rw [← eq',key_comm,ke]
        apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨e.1,neighbor.mpr ⟨ha,by rw [ke']; exact he⟩,ke'⟩
      by_cases hp : e ∈ P
      · simp [hp]
      · exact List.mem_append_right _ ((residual e).mpr ⟨he,eq,eq',hp⟩))
    simp only [List.length_append,List.length_map,lp] at count ⊢
    rw [← sizeW,floor_step]
    change d + t + R.length ≥ E.length at count
    dsimp [t] at *
    omega
termination_by V.length
decreasing_by exact Nat.lt_of_succ_le (Nat.le_of_eq sizeW)

/-- Edge-and-triangle form of the Erdős–Goodman–Pósa theorem. The permutation
states that every input edge occurs exactly once among the pieces. -/
theorem decomposition (V : List (Fin n)) (E : List (Edge n)) (nv : V.Nodup) (ne : E.Nodup)
    (edges : ∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) :
    ∃ (p : List (Triangle n)) (single : List (Edge n)),
      (∀ t ∈ p, t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
      ((p.flatMap triEdges) ++ single).Perm E ∧
      p.length + single.length ≤ V.length * V.length / 4 := by
  obtain ⟨p,dis,good,bound⟩ := packing V E nv ne edges
  let used := p.flatMap triEdges
  let single := E.filter (fun e => !used.contains e)
  have fresh e : e ∈ single ↔ e ∈ E ∧ e ∉ used := by simp [single]
  have nd : used.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro t ht
      have ⟨ab,bc,_⟩ := good _ ht
      change (triEdges t).Nodup
      simp [triEdges, Fin.ne_of_lt ab, Fin.ne_of_lt bc]
    · apply dis.imp
      intro t u diff e he f hf eq
      exact diff _ he (eq ▸ hf)
  have per : (used ++ single).Perm E := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd,ne.filter _,
      fun a ha b hb eq => ((fresh _).mp hb).2 (eq ▸ ha)⟩) ne).mpr
    intro e
    constructor
    · intro he
      rcases List.mem_append.mp he with h|h
      · obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp h
        exact (good _ ht).2.2 e he
      · exact ((fresh _).mp h).1
    · intro he
      by_cases h : e ∈ used
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((fresh _).mpr ⟨he,h⟩)
  have size (q : List (Triangle n)) : (q.flatMap triEdges).length = 3*q.length := by
    induction q with
    | nil => rfl
    | cons t q ih => simp [triEdges,List.flatMap_cons] at ih ⊢; omega
  have len := per.length_eq
  simp only [List.length_append,used,size] at len
  exact ⟨p,single,fun t ht => ⟨(good _ ht).1,(good _ ht).2.1⟩,per,by omega⟩

end TuzaSplit.EGP
