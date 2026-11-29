import LinearArboricity.Konig

namespace LinearArboricity.Solution

/-- Restricting a decomposition along an embedding with a vertex retraction. -/
theorem restrictDecomposition {n m k} {G : SimpleGraph n} {H : SimpleGraph m}
    (f : Fin n → Fin m) (p : Fin m → Fin n) (hf : ∀ v, p (f v) = v)
    (edge : ∀ u v, G.adj u v → H.adj (f u) (f v))
    (h : LinearArboricityAtMost H k) : LinearArboricityAtMost G k := by
  obtain ⟨F, lin, _, disj, cover⟩ := h
  let R (c : Fin k) : SimpleGraph n := {
    adj := fun u v => G.adj u v ∧ (F c).adj (f u) (f v)
    symm := fun u v h => ⟨G.symm u v h.1, (F c).symm _ _ h.2⟩
    loopless := fun v h => G.loopless v h.1 }
  refine ⟨R, ?_, fun _ _ _ h => h.1, fun a b _ _ ha hb => disj a b _ _ ha.2 hb.2, ?_⟩
  · intro c
    refine ⟨?_, ?_⟩
    · intro v
      obtain ⟨L, len, mem⟩ := (lin c).1 (f v)
      refine ⟨L.map p, by simpa using len, fun u hu => ?_⟩
      exact List.mem_map.mpr ⟨f u, mem _ hu.2, hf u⟩
    · rintro ⟨s, hs, w, inj, adj⟩
      apply (lin c).2
      refine ⟨s, hs, f ∘ w, fun i j hij eq => inj i j hij ?_, fun i => (adj i).2⟩
      simpa [Function.comp, hf] using congrArg p eq
  · intro u v huv
    obtain ⟨c, hc⟩ := cover _ _ (edge u v huv)
    exact ⟨c, huv, hc⟩

private structure Lists {n} (G : SimpleGraph n) (lo hi : Nat) where
  nbr : Fin n → List (Fin n)
  distinct : ∀ v, (nbr v).Nodup
  lower : ∀ v, lo ≤ (nbr v).length
  upper : ∀ v, (nbr v).length ≤ hi
  spec : ∀ v u, u ∈ nbr v ↔ G.adj v u

private noncomputable def startLists {n d} (G : SimpleGraph n) (h : DegreeAtMost G d) :
    Lists G 0 d := by
  classical
  let nbr (v : Fin n) := (List.finRange n).filter (fun u => decide (G.adj v u))
  have spec : ∀ v u, u ∈ nbr v ↔ G.adj v u := by simp [nbr]
  have nd : ∀ v, (nbr v).Nodup := fun _ => (List.nodup_finRange n).filter _
  refine ⟨nbr, nd, fun _ => Nat.zero_le _, ?_, spec⟩
  intro v
  obtain ⟨L, len, cover⟩ := h v
  exact Nat.le_trans ((nd v).length_le_of_subset (fun _ hu => cover _ ((spec _ _).mp hu))) len

private def base {n} : Fin (n+n) → Fin n := Fin.addCases id id
private def side {n : Nat} : Fin (n+n) → Bool := Fin.addCases (fun _ => false) (fun _ => true)
private def copy {n} (b : Bool) (v : Fin n) : Fin (n+n) :=
  if b then Fin.natAdd n v else Fin.castAdd n v

@[simp] private theorem base_copy {n} (b : Bool) (v : Fin n) : base (copy b v) = v := by
  cases b <;> simp [base, copy, -Fin.natAdd_eq_addNat]
@[simp] private theorem side_copy {n} (b : Bool) (v : Fin n) : side (copy b v) = b := by
  cases b <;> simp [side, copy, -Fin.natAdd_eq_addNat]
@[simp] private theorem copy_base {n} (v : Fin (n+n)) : copy (side v) (base v) = v := by
  induction v using Fin.addCases <;> simp [base, side, copy, -Fin.natAdd_eq_addNat]

private def double {n lo d} {G : SimpleGraph n} (L : Lists G lo d) : SimpleGraph (n+n) where
  adj x y := (side x = side y ∧ G.adj (base x) (base y)) ∨
    (side x ≠ side y ∧ base x = base y ∧ (L.nbr (base x)).length < d)
  symm := by rintro x y (⟨hs, hg⟩ | ⟨hs, hb, hl⟩)
             · exact Or.inl ⟨hs.symm, G.symm _ _ hg⟩
             · exact Or.inr ⟨Ne.symm hs, hb.symm, hb ▸ hl⟩
  loopless := by rintro x (⟨_, hg⟩ | ⟨hs, _⟩)
                 · exact G.loopless _ hg
                 · exact hs rfl

private def nextLists {n lo d} {G : SimpleGraph n} (L : Lists G lo d) (lt : lo < d) :
    Lists (double L) (lo+1) d := by
  let row (x : Fin (n+n)) := (L.nbr (base x)).map (copy (side x))
  let twin (x : Fin (n+n)) := copy (!side x) (base x)
  let nbr (x : Fin (n+n)) := if (L.nbr (base x)).length < d then twin x :: row x else row x
  have row_spec (x y) : y ∈ row x ↔ side x = side y ∧ G.adj (base x) (base y) := by
    constructor
    · rintro hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      simp [L.spec] at hu
      simpa using hu
    · rintro ⟨hs, hg⟩
      exact List.mem_map.mpr ⟨base y, (L.spec _ _).mpr hg, hs ▸ copy_base y⟩
  have twin_spec (x y) : y = twin x ↔ side x ≠ side y ∧ base x = base y := by
    constructor
    · rintro rfl
      simp [twin]
    · rintro ⟨hs, hb⟩
      have hh : (!side x) = side y := by cases a : side x <;> cases b : side y <;> simp_all
      simp [twin, hh, hb]
  have length_row (x) : (row x).length = (L.nbr (base x)).length := by simp [row]
  refine ⟨nbr, ?_, ?_, ?_, ?_⟩
  · intro x
    have nd : (row x).Nodup := (L.distinct _).map (copy (side x)) (fun a b (hne : a ≠ b) eq =>
      hne (by simpa using congrArg base eq))
    have hnot : twin x ∉ row x := fun h => ((twin_spec _ _).mp rfl).1 ((row_spec _ _).mp h).1
    simp only [nbr]
    split <;> simp_all
  · intro x
    have := L.lower (base x)
    simp only [nbr]
    split <;> simp [length_row] <;> omega
  · intro x
    have := L.upper (base x)
    simp only [nbr]
    split <;> simp [length_row] <;> omega
  · intro x y
    simp only [nbr, double]
    split <;> simp_all [List.mem_cons] <;> grind

private theorem reduceWith (d k : Nat) (P : ∀ {n}, SimpleGraph n → Prop)
    (liftP : ∀ {n lo} {G : SimpleGraph n} (L : Lists G lo d), P G → P (double L)) :
    (∀ n (G : SimpleGraph n), DegreeAtMost G d → P G → LinearArboricityAtMost G k) ↔
    (∀ n (G : SimpleGraph n), Regular G d → P G → LinearArboricityAtMost G k) := by
  constructor
  · intro h n G reg pg
    apply h _ _ _ pg
    intro v
    obtain ⟨S, _, len, mem⟩ := reg v
    exact ⟨S, by omega, fun u hu => (mem u).mpr hu⟩
  · intro h
    suffices step : ∀ r lo, lo + r = d → ∀ n (G : SimpleGraph n),
        Lists G lo d → P G → LinearArboricityAtMost G k by
      exact fun n G deg => step d 0 (by omega) n G (startLists G deg)
    intro r
    induction r with
    | zero =>
      intro lo he n G L pg
      apply h _ _ _ pg
      intro v
      exact ⟨L.nbr v, L.distinct v, by have := L.lower v; have := L.upper v; omega, L.spec v⟩
    | succ r ih =>
      intro lo he n G L pg
      apply restrictDecomposition (copy false) base (base_copy false) (H := double L)
      · intro u v huv
        exact Or.inl (by simpa using huv)
      · exact ih (lo+1) (by omega) _ _ (nextLists L (by omega)) (liftP L pg)

/-- The regular reduction works at every degree and every number of forests. -/
theorem regularReduction (d k : Nat) :
    (∀ n (G : SimpleGraph n), DegreeAtMost G d → LinearArboricityAtMost G k) ↔
    (∀ n (G : SimpleGraph n), Regular G d → LinearArboricityAtMost G k) := by
  simpa using reduceWith d k (fun _ => True) (fun _ _ => trivial)

theorem delta7_iff_regular : Target_LAC_Delta7 ↔ Target_LAC_7Regular := regularReduction 7 4

private theorem double_bip {n lo d} {G : SimpleGraph n} (L : Lists G lo d)
    (h : Bipartite G) : Bipartite (double L) := by
  obtain ⟨col, proper⟩ := h
  refine ⟨fun x => xor (side x) (col (base x)), ?_⟩
  rintro x y (⟨hs,hg⟩ | ⟨hs,hb,_⟩)
  · dsimp only
    have := proper _ _ hg
    rw [hs]
    cases side y <;> simp_all
  · dsimp only
    rw [hb]
    revert hs
    cases side x <;> cases side y <;> cases col (base y) <;> decide

theorem bipartite_regular_reduction : Target_LAC_Delta7_Bipartite ↔
    ∀ n (G : SimpleGraph n), Regular G 7 → Bipartite G → LinearArboricityAtMost G 4 :=
  reduceWith 7 4 Bipartite double_bip

private theorem triangle_side {n lo d} {G : SimpleGraph n} (L : Lists G lo d)
    (a b c : Fin (n+n)) (ab : (double L).adj a b) (ac : (double L).adj a c)
    (bc : (double L).adj b c) : side a = side b := by
  simp only [double] at ab ac bc
  cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> grind [G.loopless]

private theorem project_edge {n lo d} {G : SimpleGraph n} (L : Lists G lo d)
    {a b : Fin (n+n)} (h : (double L).adj a b) (s : side a = side b) : G.adj (base a) (base b) := by
  rcases h with ⟨_, hg⟩ | ⟨hs,_⟩
  · exact hg
  · exact False.elim (hs s)

private theorem project_triangle {n lo d} {G : SimpleGraph n} (L : Lists G lo d)
    {a b c} (ab : (double L).adj a b) (ac : (double L).adj a c) (bc : (double L).adj b c) :
    G.adj (base a) (base b) ∧ G.adj (base a) (base c) ∧ G.adj (base b) (base c) := by
  have s := triangle_side L _ _ _ ab ac bc
  have t := triangle_side L _ _ _ ac ab ((double L).symm _ _ bc)
  exact ⟨project_edge L ab s, project_edge L ac t, project_edge L bc (s.symm.trans t)⟩

theorem triangleFree_regular_reduction : Target_LAC_Delta7_TriangleFree ↔
    ∀ n (G : SimpleGraph n), Regular G 7 → TriangleFree G → LinearArboricityAtMost G 4 := by
  apply reduceWith
  intro n lo G L ht a b c ab bc ac
  obtain ⟨ab,ac,bc⟩ := project_triangle L ab ac bc
  exact ht _ _ _ ab bc ac

theorem k4Free_regular_reduction : Target_LAC_Delta7_K4Free ↔
    ∀ n (G : SimpleGraph n), Regular G 7 → K4Free G → LinearArboricityAtMost G 4 := by
  apply reduceWith
  intro n lo G L ht a b c d ab ac ad bc bd cd
  obtain ⟨ab',ac',bc'⟩ := project_triangle L ab ac bc
  obtain ⟨_,ad',bd'⟩ := project_triangle L ab ad bd
  exact ht _ _ _ _ ab' ac' ad' bc' bd' (project_triangle L ac ad cd).2.2

private theorem double_class1 {n lo} {G : SimpleGraph n} (L : Lists G lo 7)
    (h : EdgeColorable G 7) : EdgeColorable (double L) 7 := by
  classical
  obtain ⟨col, sym, proper⟩ := h
  have avail v (low : (L.nbr v).length < 7) : ∃ c : Fin 7, ∀ u, G.adj v u → col v u ≠ c := by
    apply Classical.byContradiction
    intro hn
    have sub : List.finRange 7 ⊆ (L.nbr v).map (col v) := by
      intro c _
      apply Classical.byContradiction
      intro hm
      exact hn ⟨c, fun u hu he => hm (List.mem_map.mpr ⟨u, (L.spec _ _).mpr hu, he⟩)⟩
    have := (List.nodup_finRange 7).length_le_of_subset sub
    simp at this
    omega
  let fresh v := if h : (L.nbr v).length < 7 then (avail v h).choose else 0
  have diff v u (hu : G.adj v u) (low : (L.nbr v).length < 7) : col v u ≠ fresh v := by
    simp only [fresh, dite_eq_left low]
    exact (avail v low).choose_spec _ hu
  let paint (x y : Fin (n+n)) := if side x = side y then col (base x) (base y)
    else if base x = base y then fresh (base x) else 0
  refine ⟨paint, ?_, ?_⟩
  · intro u v
    by_cases hs : side u = side v
    · simpa only [paint, ite_eq_left hs, ite_eq_left hs.symm] using sym (base u) (base v)
    · by_cases hb : base u = base v
      · simp [paint, hs, Ne.symm hs, hb]
      · simp [paint, hs, Ne.symm hs, hb, Ne.symm hb]
  · intro v x y hx hy ne
    have ident {s t : Fin (n+n)} (hs : side s = side t) (hb : base s = base t) : s = t := by
      rw [← copy_base s, ← copy_base t, hs, hb]
    simp only [double] at hx hy
    simp only [paint]
    rcases hx with ⟨sx, gx⟩ | ⟨sx, bx, lx⟩ <;> rcases hy with ⟨sy, gy⟩ | ⟨sy, byy, ly⟩
    · simp only [ite_eq_left sx, ite_eq_left sy]
      exact proper _ _ _ gx gy (fun e => ne (ident (sx.symm.trans sy) e))
    · simpa only [ite_eq_left sx, ite_eq_right sy, ite_eq_left byy] using diff _ _ gx ly
    · simpa only [ite_eq_right sx, ite_eq_left bx, ite_eq_left sy] using Ne.symm (diff _ _ gy lx)
    · have boolLaw : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
      exact False.elim (ne (ident (boolLaw _ _ _ sx sy) (bx.symm.trans byy)))

theorem class1_regular_reduction : Target_LAC_Delta7_Class1 ↔
    ∀ n (G : SimpleGraph n), Regular G 7 → EdgeColorable G 7 → LinearArboricityAtMost G 4 :=
  reduceWith 7 4 (fun G => EdgeColorable G 7) double_class1

/-- A positive-degree regular graph admits a permutation taking each vertex to a
neighbor. Its unoriented edges give a spanning subgraph of degrees one and two. -/
theorem regular_neighbor_permutation {n d} (G : SimpleGraph n) (reg : Regular G d) (pos : 0 < d) :
    ∃ f g : Fin n → Fin n, (∀ v, G.adj v (f v)) ∧ (∀ v, g (f v) = v) ∧ ∀ v, f (g v) = v := by
  classical
  let D : SimpleGraph (n+n) := {
    adj x y := side x ≠ side y ∧ G.adj (base x) (base y)
    symm := fun _ _ h => ⟨Ne.symm h.1,G.symm _ _ h.2⟩
    loopless := fun _ h => h.1 rfl }
  have regD : Regular D d := by
    intro x
    obtain ⟨L,nd,len,spec⟩ := reg (base x)
    refine ⟨L.map (copy (!side x)), nd.map _ (by
      intro a b ne eq; exact ne (by simpa using congrArg base eq)),by simpa using len,?_⟩
    intro y
    constructor
    · intro mem
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact ⟨by simp,by simpa using (spec _).mp hz⟩
    · rintro ⟨hs,hb⟩
      have eq : (!side x) = side y := by cases ex : side x <;> cases ey : side y <;> simp_all
      exact List.mem_map.mpr ⟨base y,(spec _).mpr hb,by rw [eq,copy_base]⟩
  obtain ⟨col,sym,proper⟩ := bipartite_edgeColorable D pos
    (fun v => by obtain ⟨L,_,h,s⟩ := regD v; exact ⟨L,Nat.le_of_eq h,fun u => (s u).mpr⟩)
    ⟨side,fun _ _ h => h.1⟩
  let zero : Fin d := ⟨0,pos⟩
  have sat v : ∃ u, D.adj v u ∧ col v u = zero := by
    obtain ⟨L,nd,len,s⟩ := regD v
    apply Classical.byContradiction
    intro fail
    have order : (L.map (col v)).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
      intro a b ha hb ne; exact proper _ _ _ ((s _).mp ha) ((s _).mp hb) ne))
    have nd' : (zero :: L.map (col v)).Nodup := List.nodup_cons.mpr ⟨by
      intro m; obtain ⟨u,hu,eq⟩ := List.mem_map.mp m; exact fail ⟨u,(s _).mp hu,eq⟩,order⟩
    have le := nd'.length_le_of_subset (l₂ := List.finRange d) (by intro x _; simp)
    simp [len] at le
    omega
  let m v := (sat v).choose
  have spec v := (sat v).choose_spec
  have inv v : m (m v) = v := by
    apply Classical.byContradiction; intro ne
    exact proper _ _ _ (spec (m v)).1 (D.symm _ _ (spec v).1) ne
      ((spec (m v)).2.trans ((spec v).2.symm.trans (sym ..)))
  have partner (b : Bool) (v : Fin n) : copy (!b) (base (m (copy b v))) = m (copy b v) := by
    have ne := (spec (copy b v)).1.1
    rw [side_copy] at ne
    have eq : (!b) = side (m (copy b v)) := by
      exact (by decide : ∀ x y : Bool, x ≠ y → (!x) = y) _ _ ne
    rw [eq,copy_base]
  exact ⟨fun v => base (m (copy false v)),fun v => base (m (copy true v)),
    fun v => by simpa using (spec (copy false v)).1.2,
    fun v => by simpa only [inv,base_copy] using congrArg (fun z => base (m z)) (partner false v),
    fun v => by simpa only [inv,base_copy] using congrArg (fun z => base (m z)) (partner true v)⟩

end LinearArboricity.Solution
