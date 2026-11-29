import TuzaSplit.Pattern

namespace TuzaSplit.Pattern

private theorem twoNeighbors (f : Nat → Fin n) (G : FinGraph n) (x : Fin n)
    (A : List Nat) (nd : A.Nodup)
    (h : 1 < ((A.map f).filter (G.adj x)).length) :
    ∃ e ∈ pairs A, G.adj x (f e.1) = true ∧ G.adj x (f e.2) = true := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    by_cases ok : G.adj x (f a) = true
    · have pos : 0 < ((A.map f).filter (G.adj x)).length := by simpa [ok] using h
      have he := List.getElem_mem (l := (A.map f).filter (G.adj x)) pos
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      exact ⟨(a,y),List.mem_append_left _ (List.mem_map.mpr ⟨y,hy,rfl⟩),ok,
        eq ▸ (List.mem_filter.mp he).2⟩
    · obtain ⟨e,he,adj⟩ := ih (List.nodup_cons.mp nd).2 (by simpa [ok] using h)
      exact ⟨e,List.mem_append_right _ he,adj⟩

def growFour (p : State) (e z : Pair) (c : Nat) := grow (grow p e.1 e.2 c) z.1 z.2 c

structure CutReply (k v : Nat) where
  a : Pair
  b : Pair
  c : Nat
  child : State
  labels : List Nat
  win : Closed k v child

def obligations (A B : List Nat) (k size : Nat) : List (Pair × Pair × Nat) :=
  (pairs A).flatMap fun a => (pairs B).flatMap fun b =>
    ((List.range (size+1)).filter (fun c => k ≤ c)).map fun c => (a,b,c)

def cutOK (k v : Nat) (p : State) (A B : List Nat) (rs : List (CutReply k v)) : Bool :=
  decide (A.Nodup ∧ B.Nodup) && (A++B).all (· < k) &&
  (List.range k).all (A++B).contains &&
  chooseTwo A.length + chooseTwo B.length + k*k/4 ≤ chooseTwo k &&
  rs.all (fun r => mapOK k (growFour p r.a r.b r.c) r.child r.labels) &&
  (rs.map (fun r => (r.a,r.b,r.c)) == obligations A B k p.size)

theorem closeCut (ok : cutOK k v p A B rs = true) : Closed k v p := by
  intro n G cl f hind model hv
  simp only [cutOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,List.mem_range,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ndA,ndB⟩,bound⟩,span⟩,budget⟩,maps⟩,all⟩ := ok
  let K := (List.range k).map f
  let D := (List.finRange n).filter cl
  have equiv (a) : a ∈ K ↔ a ∈ D := by simp [K,D,model.span,List.mem_map]
  have lim := model.size
  have unique : K.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp at hi hj eq
    have := model.inj i j (by omega) (by omega) eq
    omega
  have card : D.length = k := by
    have l := unique.length_le_of_subset (fun _ h => (equiv _).mp h)
    have r := List.Nodup.length_le_of_subset (l₁ := D) ((List.nodup_finRange n).filter cl) (fun _ h => (equiv _).mpr h)
    simp [K] at l r
    omega
  have complete (a b) (ne : a ≠ b) (ha : cl a = true) (hb : cl b = true) : G.adj a b = true := by
    obtain ⟨i,hi,rfl⟩ := (model.span _).mp ha
    obtain ⟨j,hj,rfl⟩ := (model.span _).mp hb
    have ij : i ≠ j := fun eq => ne (congrArg f eq)
    exact model.adj _ _ (by omega) (by omega) (by simp [edge,hi,hj,ij])
  by_cases good : ∀ x, cl x = false →
      min (((A.map f).filter (G.adj x)).length) (((B.map f).filter (G.adj x)).length) ≤ 1
  · apply tuza_split_star_cut G cl complete hind (A.map f) (B.map f) _ _ good hv
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := (model.span a).mp ha
      exact (List.mem_append.mp (span i hi)).imp (List.mem_map_of_mem) (List.mem_map_of_mem)
    · change _ + D.length * D.length / 4 ≤ chooseTwo D.length
      simpa [card] using budget
  obtain ⟨x,hx⟩ := Classical.not_forall.mp good
  obtain ⟨outside,large⟩ := Classical.not_imp.mp hx
  obtain ⟨a,am,aa,ab⟩ := twoNeighbors f G x A ndA (by omega)
  obtain ⟨b,bm,ba,bb⟩ := twoNeighbors f G x B ndB (by omega)
  have endpoints {e : Pair} {L : List Nat} (he : e ∈ pairs L) : e.1 ∈ L ∧ e.2 ∈ L := by
    induction L with
    | nil => simp [pairs] at he
    | cons u L ih =>
      rcases List.mem_append.mp he with h|h
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hl⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
  have ai := bound a.1 (List.mem_append_left B (endpoints am).1)
  have aj := bound a.2 (List.mem_append_left B (endpoints am).2)
  have bi := bound b.1 (List.mem_append_right A (endpoints bm).1)
  have bj := bound b.2 (List.mem_append_right A (endpoints bm).2)
  obtain ⟨c,g,hc,one,gx,agree⟩ := grow_real model a.1 a.2 ai aj x
    ((G.symm _ _).trans aa) ((G.symm _ _).trans ab)
  obtain ⟨d,h,hd,two,hx,agree'⟩ := grow_real one b.1 b.2 bi bj x
    (by rw [agree _ (by omega),G.symm]; exact ba)
    (by rw [agree _ (by omega),G.symm]; exact bb)
  have hc' : c < (grow p a.1 a.2 c).size := by simp [grow]; omega
  have dc : d = c := two.inj _ _ (by simp [grow]; omega) (by simp [grow]; omega) (hx.trans ((agree' _ hc').trans gx).symm)
  subst d
  have kc : ¬ c < k := by
    intro ck
    have eq := (one.span x).mpr ⟨c,ck,gx⟩
    simp [outside] at eq
  have hit : (a,b,c) ∈ rs.map (fun r => (r.a,r.b,r.c)) := by
    rw [all]
    exact List.mem_flatMap.mpr ⟨a,am,List.mem_flatMap.mpr ⟨b,bm,List.mem_map.mpr
      ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp; omega⟩,rfl⟩⟩⟩
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hit
  have ⟨ra,rb,rc⟩ : r.a = a ∧ r.b = b ∧ r.c = c := by simpa using eq
  have win : Closed k v (growFour p r.a r.b r.c) := transport (maps _ hr) r.win
  rw [ra,rb,rc] at win
  exact win n G cl h hind two hv

end TuzaSplit.Pattern
