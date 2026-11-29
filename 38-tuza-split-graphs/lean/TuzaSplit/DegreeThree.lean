import TuzaSplit.EGP
import TuzaSplit.Konig

namespace TuzaSplit

def FinGraph.IsSplitWithMaxIndepDeg (G : FinGraph n) (d : Nat) : Prop :=
  ∃ cl : Fin n → Bool,
    (∀ u v, u ≠ v → cl u = true → cl v = true → G.adj u v = true) ∧
    (∀ u v, cl u = false → cl v = false → G.adj u v = false) ∧
    ∀ x, cl x = false → ((List.finRange n).filter (G.adj x)).length ≤ d

private theorem binomial (k : Nat) : 2*chooseTwo k + k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [chooseTwo,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]; omega

private theorem balanced (k : Nat) :
    chooseTwo (k/2) + chooseTwo (k-k/2) + k*k/4 = chooseTwo k := by
  let a := k/2
  have ha : k = a+a ∨ k = a+a+1 := by dsimp [a]; omega
  have aux := binomial k
  have aux' := binomial a
  have aux'' := binomial (a+1)
  change chooseTwo a + chooseTwo (k-a) + k*k/4 = chooseTwo k
  rcases ha with h|h
  · rw [show k-a = a by omega]
    rw [h,Nat.add_mul,Nat.mul_add] at aux ⊢
    omega
  · rw [show k-a = a+1 by omega]
    rw [h] at aux ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at aux aux'' ⊢
    omega

private theorem pairs_spec (V : List (Fin n)) (sorted : V.Pairwise (· < ·)) :
    (pairs V).Nodup ∧ ∀ e ∈ pairs V, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V := by
  induction V with
  | nil => simp [pairs]
  | cons a V ih =>
    have ⟨before,hs⟩ := List.pairwise_cons.mp sorted
    obtain ⟨nd,mem⟩ := ih hs
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.pairwise_map.mpr (hs.imp (by intro x y h eq; simp at eq; omega)),nd,?_⟩
      intro x hx y hy eq
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain rfl := eq
      have := before _ (mem _ hy).2.1
      exact (Nat.lt_irrefl _) this
    · intro e he
      rcases List.mem_append.mp he with hm|hr
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
        exact ⟨before _ hz,List.mem_cons_self,List.mem_cons_of_mem _ hz⟩
      · have ⟨lt,h₁,h₂⟩ := mem _ hr
        exact ⟨lt,List.mem_cons_of_mem _ h₁,List.mem_cons_of_mem _ h₂⟩

private theorem adjacent_key (G : FinGraph n) (a b : Fin n) (h : G.adj a b = true) :
    G.adj (EGP.key a b).1 (EGP.key a b).2 = true := by
  rcases EGP.key_cases a b with eq|eq <;> rw [eq] <;> first | exact h | exact (G.symm _ _).trans h

private theorem valid_of_edges (G : FinGraph n) (t : Triangle n)
    (sorted : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (adj : ∀ e ∈ triEdges t, G.adj e.1 e.2 = true) : G.IsTri t :=
  ⟨sorted.1,sorted.2,adj (t.1,t.2.1) (by simp [triEdges]),adj (t.2.1,t.2.2) (by simp [triEdges]),adj (t.1,t.2.2) (by simp [triEdges])⟩

theorem tri_classify (G : FinGraph n) (cl : Fin n → Bool)
    (hind : ∀ u v, cl u = false → cl v = false → G.adj u v = false)
    (t : Triangle n) (ht : G.IsTri t) :
    (cl t.1 = true ∧ cl t.2.1 = true ∧ cl t.2.2 = true) ∨
    ∃ (x : Fin n) (e : Edge n), t = EGP.triple x e ∧ cl x = false ∧
      cl e.1 = true ∧ cl e.2 = true ∧ e.1 < e.2 ∧ G.adj x e.1 = true ∧ G.adj x e.2 = true := by
  obtain ⟨a,b,c⟩ := t
  have ⟨ab,bc,h₁,h₂,h₃⟩ := ht
  dsimp only at ab bc h₁ h₂ h₃
  have ac := Nat.lt_trans ab bc
  cases ha : cl a <;> cases hb : cl b <;> cases hc : cl c
  all_goals first | exact False.elim (by grind) | skip
  · exact .inr ⟨a,(b,c),by simp [EGP.triple,show a < b from ab],ha,hb,hc,bc,h₁,h₃⟩
  · exact .inr ⟨b,(a,c),by simp [EGP.triple,show ¬b < a by omega,show b < c from bc],
      hb,ha,hc,ac,(G.symm _ _).trans h₁,h₂⟩
  · exact .inr ⟨c,(a,b),by simp [EGP.triple,show ¬c < a by omega,show ¬c < b by omega],
      hc,ha,hb,ab,(G.symm _ _).trans h₃,(G.symm _ _).trans h₂⟩
  · exact .inl ⟨rfl,rfl,rfl⟩

theorem pair_mem {V : List (Fin n)} (sorted : V.Pairwise (· < ·)) {a b}
    (ha : a ∈ V) (hb : b ∈ V) (lt : a < b) : (a,b) ∈ pairs V := by
  rcases pairs_contains V ha hb (Fin.ne_of_lt lt) with h|h
  · exact h
  · exact False.elim (Nat.lt_asymm lt (((pairs_spec V sorted).2 _ h).1))

private theorem all_sorted (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa using lt

def Eligible (G : FinGraph n) (cl : Fin n → Bool) (E : List (Edge n))
    (z : Fin n × Edge n) :=
  cl z.1 = false ∧ z.2 ∈ E ∧ G.adj z.1 z.2.1 = true ∧ G.adj z.1 z.2.2 = true

/-- At distinct centers the base must be different. At a shared center the
two bases must also have disjoint endpoints. -/
def CompatibleBases (z w : Fin n × Edge n) : Prop :=
  z.2 ≠ w.2 ∧ (z.1 = w.1 →
    z.2.1 ≠ w.2.1 ∧ z.2.1 ≠ w.2.2 ∧ z.2.2 ≠ w.2.1 ∧ z.2.2 ≠ w.2.2)

/-- A family of disjoint base matchings extends by EGP to a packing of
size at least half the balanced-cut deletion cost plus half the base count. -/
theorem matching_egp_bound (G : FinGraph n) (cl : Fin n → Bool) (V : List (Fin n))
    (sorted : V.Pairwise (· < ·)) (mem : ∀ a, a ∈ V ↔ cl a = true)
    (complete : ∀ a b, a ≠ b → cl a = true → cl b = true → G.adj a b = true)
    (M : List (Fin n × Edge n)) (matchable : M.Pairwise CompatibleBases)
    (eligible : ∀ z ∈ M, Eligible G cl (pairs V) z) (hv : G.TriPackingAtMost v) :
    chooseTwo V.length + M.length ≤ V.length*V.length/4 + 2*v := by
  classical
  let E := pairs V
  have ⟨nd,edge⟩ := pairs_spec V sorted
  have color (e : Edge n) (he : e ∈ E) : cl e.1 = true ∧ cl e.2 = true :=
    ⟨(mem _).mp (edge _ he).2.1,(mem _).mp (edge _ he).2.2⟩
  have adj (e : Edge n) (he : e ∈ E) := complete _ _ (Fin.ne_of_lt (edge _ he).1)
    (color _ he).1 (color _ he).2
  let R := E.filter (fun e => !(M.map Prod.snd).contains e)
  have rem (e) : e ∈ R ↔ e ∈ E ∧ e ∉ M.map Prod.snd := by simp [R]
  obtain ⟨p,hp,good,count⟩ := EGP.packing V R (sorted.imp (fun h => Fin.ne_of_lt h))
    (nd.filter _) (fun e h => edge _ ((rem e).mp h).1)
  let make (z : Fin n × Edge n) := EGP.triple z.1 z.2
  have spec z (h : z ∈ M) := EGP.triple_spec (v := z.1) (edge _ (eligible _ h).2.1).1
    (show z.1 ≠ z.2.1 by have := eligible _ h; have := color _ this.2.1; grind [Eligible])
    (show z.1 ≠ z.2.2 by have := eligible _ h; have := color _ this.2.1; grind [Eligible])
  have noclash {x a y b : Fin n} (cx : cl x = false) (ca : cl a = true)
      (cy : cl y = false) (cb : cl b = true) (diff : x = y → a ≠ b) : EGP.key x a ≠ EGP.key y b := by
    rcases EGP.key_cases x a with h|h <;> rcases EGP.key_cases y b with h'|h' <;> grind
  have nobase {x a : Fin n} {e : Edge n} (cx : cl x = false) (he : e ∈ E) :
      EGP.key x a ≠ e := by
    have := color e he
    rcases EGP.key_cases x a with h|h <;> grind
  have dp : (M.map make).Pairwise TriEdgeDisjoint := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij f hf hg
    have h₁ := List.getElem_mem (l := M) hi
    have h₂ := List.getElem_mem (l := M) hj
    have diff := List.pairwise_iff_getElem.mp matchable i j hi hj hij
    have ⟨cx,ex,_,_⟩ := eligible _ h₁
    have ⟨cy,ey,_,_⟩ := eligible _ h₂
    have ⟨ax,bx⟩ := color _ ex; have ⟨ay,byy⟩ := color _ ey
    have A := ((spec _ h₁).2.2 f).mp hf
    have B := ((spec _ h₂).2.2 f).mp hg
    rcases A with A|A|A <;> rcases B with B|B|B
    all_goals first
      | exact diff.1 (A.symm.trans B)
      | exact nobase cx ey (A.symm.trans B)
      | exact nobase cy ex (B.symm.trans A)
      | exact noclash cx ax cy ay (fun eq => (diff.2 eq).1) (A.symm.trans B)
      | exact noclash cx ax cy byy (fun eq => (diff.2 eq).2.1) (A.symm.trans B)
      | exact noclash cx bx cy ay (fun eq => (diff.2 eq).2.2.1) (A.symm.trans B)
      | exact noclash cx bx cy byy (fun eq => (diff.2 eq).2.2.2) (A.symm.trans B)
  have dis : (M.map make ++ p).Pairwise TriEdgeDisjoint := by
    refine List.pairwise_append.mpr ⟨dp,hp,?_⟩
    intro s hs u hu f hf hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    have ⟨fe,fm⟩ := (rem f).mp ((good _ hu).2.2 f hg)
    have outside := (eligible _ hz).1
    rcases ((spec _ hz).2.2 f).mp hf with eq|eq|eq
    · exact fm (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
    all_goals exact nobase outside fe eq.symm
  have len := packing_length_le G _ (by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have ⟨_,ez,xa,xb⟩ := eligible _ hz
      have ⟨lt,lt',keys⟩ := spec _ hz
      apply valid_of_edges G _ ⟨lt,lt'⟩
      intro f hf
      rcases (keys f).mp hf with rfl|rfl|rfl
      · exact adj _ ez
      · exact adjacent_key _ _ _ xa
      · exact adjacent_key _ _ _ xb
    · have ⟨lt,lt',ok⟩ := good _ h
      exact valid_of_edges G _ ⟨lt,lt'⟩ (fun e he => adj _ ((rem e).mp (ok _ he)).1)) dis hv
  have total := nd.length_le_of_subset (l₂ := M.map Prod.snd ++ R) (by
    intro e he
    by_cases h : e ∈ M.map Prod.snd
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ ((rem e).mpr ⟨he,h⟩))
  simp only [List.length_append,List.length_map,pairs_length] at len total
  omega

private theorem singleton_cost {α β} (P : List α) (f : α → List β)
    (cost : ∀ x ∈ P, (f x).length ≤ 1) : (P.flatMap f).length ≤ P.length := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    have := cost x List.mem_cons_self
    have := ih (fun a h => cost _ (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- A balanced cut can support arbitrary outside degrees when every outside
neighborhood has at most one vertex on one of the two sides. -/
theorem tuza_split_star_cut (G : FinGraph n) (cl : Fin n → Bool)
    (complete : ∀ u v, u ≠ v → cl u = true → cl v = true → G.adj u v = true)
    (hind : ∀ u v, cl u = false → cl v = false → G.adj u v = false)
    (A B : List (Fin n))
    (parts : ∀ a, cl a = true → a ∈ A ∨ a ∈ B)
    (budget : chooseTwo A.length + chooseTwo B.length +
        ((List.finRange n).filter cl).length * ((List.finRange n).filter cl).length / 4
        ≤ chooseTwo ((List.finRange n).filter cl).length)
    (stars : ∀ x, cl x = false →
      min (A.filter (G.adj x)).length (B.filter (G.adj x)).length ≤ 1)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  classical
  let V := (List.finRange n).filter cl
  let E := pairs V
  have vm a : a ∈ V ↔ cl a = true := by simp [V]
  have sorted : V.Pairwise (· < ·) := (all_sorted n).filter _
  have edge := (pairs_spec V sorted).2
  have adj e (he : e ∈ E) := complete _ _ (Fin.ne_of_lt (edge _ he).1)
    ((vm _).mp (edge _ he).2.1) ((vm _).mp (edge _ he).2.2)
  let Z := (List.finRange n).flatMap (fun x => (E.filter (fun e =>
    !cl x && G.adj x e.1 && G.adj x e.2)).map (fun e => (x,e)))
  have zm (z : Fin n × Edge n) : z ∈ Z ↔ Eligible G cl E z := by
    obtain ⟨x,e⟩ := z
    simp [Z,Eligible,and_assoc,and_left_comm,and_comm]
    grind
  obtain ⟨M,P,D,sub,ind,cov,len⟩ := Konig.packing_cover Z
  have pack := matching_egp_bound G cl V sorted vm complete M
    (ind.imp (fun h => ⟨h.2,fun eq => False.elim (h.1 eq)⟩)) (fun _ h => (zm _).mp (sub h)) hv
  let short x := if (A.filter (G.adj x)).length ≤ (B.filter (G.adj x)).length then
      A.filter (G.adj x) else B.filter (G.adj x)
  let spoke x := if cl x then [] else (short x).map (EGP.key x)
  have sc x (outside : cl x = false) : (short x).length ≤ 1 := by
    have := stars x outside
    dsimp [short]; split <;> omega
  have unit x : (spoke x).length ≤ 1 := by
    cases h : cl x <;> simp [spoke,h,sc]
  obtain ⟨core,corelen,coreadj,same⟩ := internal_edges G A B
  let DD := D.filter E.contains
  let S := core ++ DD ++ P.flatMap spoke
  refine ⟨S,?_,?_,?_⟩
  · have du : DD.length ≤ D.length := List.length_filter_le ..
    have pu := singleton_cost P spoke (fun x _ => unit x)
    change chooseTwo A.length + chooseTwo B.length + V.length*V.length/4 ≤ chooseTwo V.length at budget
    simp only [S,List.length_append]
    omega
  · intro e he
    rcases List.mem_append.mp he with h|h
    · rcases List.mem_append.mp h with h|h
      · exact coreadj _ h
      · exact adj _ (by simpa using (List.mem_filter.mp h).2)
    · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
      cases eq : cl x <;> simp only [spoke,eq,Bool.false_eq_true,ite_false,ite_true,List.not_mem_nil] at hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      apply adjacent_key
      dsimp [short] at ha
      split at ha <;> exact (List.mem_filter.mp ha).2
  · intro t ht
    have corehit {e : Edge n} (h : ContainsEdge core e.1 e.2) (he : e ∈ triEdges t) :
        ∃ f ∈ S, HitsTri f t := by
      rcases h with h|h
      · exact ⟨e,by simp [S,h],.inl he⟩
      · exact ⟨(e.2,e.1),by simp [S,h],.inr he⟩
    rcases tri_classify G cl hind t ht with ⟨ca,cb,cc⟩|⟨x,e,te,cx,ca,cb,lt,xa,xb⟩
    · have ⟨_,_,hab,hbc,hac⟩ := ht
      rcases parts _ ca with ha|ha <;> rcases parts _ cb with hb|hb <;> rcases parts _ cc with hc|hc
      all_goals first
        | exact corehit (e := (t.1,t.2.1)) (same hab (by solve | exact .inl ⟨ha,hb⟩ | exact .inr ⟨ha,hb⟩)) (by simp [triEdges])
        | exact corehit (e := (t.1,t.2.2)) (same hac (by solve | exact .inl ⟨ha,hc⟩ | exact .inr ⟨ha,hc⟩)) (by simp [triEdges])
        | exact corehit (e := (t.2.1,t.2.2)) (same hbc (by solve | exact .inl ⟨hb,hc⟩ | exact .inr ⟨hb,hc⟩)) (by simp [triEdges])
    · subst t
      have he : e ∈ E := pair_mem sorted ((vm _).mpr ca) ((vm _).mpr cb) lt
      have keys := (EGP.triple_spec (v := x) lt (by grind) (by grind)).2.2
      have base := (keys e).mpr (Or.inl rfl)
      rcases cov (x,e) ((zm _).mpr ⟨cx,he,xa,xb⟩) with hx|hd
      · have hit (y) (hy : y ∈ short x) (endpoint : y = e.1 ∨ y = e.2) :
            ∃ f ∈ S, HitsTri f (EGP.triple x e) := by
          refine ⟨EGP.key x y,List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,?_⟩),
            .inl ((keys _).mpr (.inr (endpoint.imp (congrArg _) (congrArg _))))⟩
          simp only [spoke,cx,Bool.false_eq_true,ite_false]
          exact List.mem_map.mpr ⟨y,hy,rfl⟩
        rcases parts _ ca with ha|ha <;> rcases parts _ cb with hb|hb
        · exact corehit (same (adj _ he) (.inl ⟨ha,hb⟩)) base
        · dsimp [short] at hit
          split at hit
          · exact hit _ (List.mem_filter.mpr ⟨ha,xa⟩) (.inl rfl)
          · exact hit _ (List.mem_filter.mpr ⟨hb,xb⟩) (.inr rfl)
        · dsimp [short] at hit
          split at hit
          · exact hit _ (List.mem_filter.mpr ⟨hb,xb⟩) (.inr rfl)
          · exact hit _ (List.mem_filter.mpr ⟨ha,xa⟩) (.inl rfl)
        · exact corehit (same (adj _ he) (.inr ⟨ha,hb⟩)) base
      · have hm : e ∈ DD := List.mem_filter.mpr ⟨hd,by simpa using he⟩
        exact ⟨e,by simp [S,hm],.inl base⟩

/-- All clique orders, all neighborhood multiplicities, outside degrees at most three. -/
theorem tuza_split_degree_three (G : FinGraph n) (hs : G.IsSplitWithMaxIndepDeg 3)
    (hv : G.TriPackingAtMost v) : G.HasTriCoverAtMost (2*v) := by
  obtain ⟨cl,complete,hind,low⟩ := hs
  let V := (List.finRange n).filter cl
  have vm a : a ∈ V ↔ cl a = true := by simp [V]
  let A := V.take (V.length/2)
  let B := V.drop (V.length/2)
  have ab : A ++ B = V := List.take_append_drop ..
  have side a (h : cl a = true) : a ∈ A ∨ a ∈ B := List.mem_append.mp (ab ▸ (vm a).mpr h)
  apply tuza_split_star_cut G cl complete hind A B side _ _ hv
  · change chooseTwo A.length + chooseTwo B.length + V.length*V.length/4 ≤ chooseTwo V.length
    simp only [A,B,List.length_take,List.length_drop,Nat.min_eq_left (Nat.div_le_self ..)]
    exact Nat.le_of_eq (balanced V.length)
  · intro x outside
    have nd : (V.filter (G.adj x)).Nodup := ((List.nodup_finRange n).filter cl).filter _
    have total := nd.length_le_of_subset (l₂ := (List.finRange n).filter (G.adj x)) (by
      intro a ha; simp only [List.mem_filter,List.mem_finRange,true_and] at *; exact ha.2)
    have cut := congrArg (fun l => (List.filter (G.adj x) l).length) ab
    simp only [List.filter_append,List.length_append] at cut
    have deg := low x outside
    omega

/-- Every triangle has a clique edge, regardless of outside degrees. -/
theorem split_clique_edge_cover (G : FinGraph n) (hs : G.IsSplitCliqueAtMost k) :
    G.HasTriCoverAtMost (chooseTwo k) := by
  obtain ⟨cl,le,complete,hind⟩ := hs
  let V := (List.finRange n).filter cl
  have vm a : a ∈ V ↔ cl a = true := by simp [V]
  have sorted : V.Pairwise (· < ·) := (all_sorted n).filter _
  have mono (a b : Nat) (h : a ≤ b) : chooseTwo a ≤ chooseTwo b := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => simp only [chooseTwo]; omega
  refine ⟨pairs V,(pairs_length V) ▸ mono _ _ le,?_,?_⟩
  · intro e he
    have ⟨lt,ha,hb⟩ := (pairs_spec V sorted).2 e he
    exact complete _ _ (Fin.ne_of_lt lt) ((vm _).mp ha) ((vm _).mp hb)
  · intro t ht
    rcases tri_classify G cl hind t ht with ⟨a,b,_⟩|⟨x,e,rfl,cx,ca,cb,lt,_,_⟩
    · exact ⟨(t.1,t.2.1),pair_mem sorted ((vm _).mpr a) ((vm _).mpr b) ht.1,
        .inl (by simp [triEdges])⟩
    · exact ⟨e,pair_mem sorted ((vm _).mpr ca) ((vm _).mpr cb) lt,
        .inl (((EGP.triple_spec (v := x) lt (by grind) (by grind)).2.2 e).mpr (.inl rfl))⟩

end TuzaSplit
