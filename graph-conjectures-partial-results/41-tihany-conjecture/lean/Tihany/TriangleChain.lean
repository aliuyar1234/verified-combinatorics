import Tihany.OddWalk

namespace Tihany.Solution

variable {n : Nat} {G : FinGraph n}

/-- A chain of overlapping four-cliques forces a periodic four-color sequence. -/
private def ChainColors (d : Nat) (c : Nat → Fin 4) :=
  ∀ i j, i < j → j < d → j ≤ i+3 → c i ≠ c j

private theorem fourth_unique (a b c x y : Fin 4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) : x = y := by
  revert a b c x y
  decide

private theorem color_mod_four {d : Nat} {c : Nat → Fin 4} (hc : ChainColors d c)
    (i : Nat) (hi : i<d) : c i = c (i%4) := by
  by_cases small : i<4
  · rw [Nat.mod_eq_of_lt small]
  · have step : c i = c (i-4) :=
      fourth_unique (c (i-3)) (c (i-2)) (c (i-1)) _ _
        (hc _ _ (by omega) (by omega) (by omega)) (hc _ _ (by omega) (by omega) (by omega))
        (hc _ _ (by omega) (by omega) (by omega)) (Ne.symm (hc _ _ (by omega) hi (by omega)))
        (Ne.symm (hc _ _ (by omega) hi (by omega))) (Ne.symm (hc _ _ (by omega) hi (by omega)))
        (hc _ _ (by omega) (by omega) (by omega)) (hc _ _ (by omega) (by omega) (by omega))
        (hc _ _ (by omega) (by omega) (by omega))
    rw [step, color_mod_four hc (i-4) (by omega), show (i-4)%4=i%4 by omega]
termination_by i
decreasing_by omega

private theorem rigidity {d : Nat} {c b : Nat → Fin 4} (hc : ChainColors d c)
    (hb : ChainColors d b) (i j : Nat) (hi : i<d) (hj : j<d)
    (eq : c i = c j) : b i = b j := by
  rw [color_mod_four hc i hi,color_mod_four hc j hj] at eq
  by_cases lt : i%4 < j%4
  · exact False.elim (hc _ _ lt (by have := Nat.mod_le j 4; omega) (by omega) eq)
  by_cases gt : j%4 < i%4
  · exact False.elim (hc _ _ gt (by have := Nat.mod_le i 4; omega) (by omega) eq.symm)
  rw [color_mod_four hb i hi,color_mod_four hb j hj, show i%4=j%4 by omega]

private def TightChain (G : FinGraph n) (m : Nat) (f : Nat → Fin n) :=
  (∀ i j, i<j → j<m → f i ≠ f j) ∧
  ∀ i j, i<j → j<m → j≤i+3 → G.adj (f i) (f j) = true

private theorem window_clique {m : Nat} {f : Nat → Fin n} (chain : TightChain G m f)
    (off : Nat) (bound : off+3 ≤ m) : CliqueMap G (fun i : Fin 3 => f (off+i.val)) := by
  intro i j ne
  have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  by_cases lt : i.val < j.val
  · exact chain.2 _ _ (by omega) (by omega) (by omega)
  · rw [G.symm]
    exact chain.2 _ _ (by omega) (by omega) (by omega)

theorem five_clique_of_common_edge {T : Fin 3 → Fin n} (tri : CliqueMap G T)
    {x y : Fin n} (e : G.adj x y = true)
    (cx : ∀ i, G.adj x (T i) = true) (cy : ∀ i, G.adj y (T i) = true) : G.HasClique 5 := by
  let g (i : Fin 2) := if i.val=0 then x else y
  have edge : CliqueMap G g := by
    intro i j ne
    match i,j with
    | ⟨0,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ => exact False.elim (ne rfl)
    | ⟨0,_⟩,⟨1,_⟩ => exact e
    | ⟨1,_⟩,⟨0,_⟩ => exact G.symm _ _ ▸ e
  exact joined_clique tri edge (fun i j => by
    unfold g; split <;> first | exact cx i | exact cy i)

private theorem chain_ne {m f} (chain : TightChain G m f) {i j : Nat}
    (hi : i<m) (hj : j<m) (ne : i ≠ j) : f i ≠ f j := by
  by_cases lt : i<j
  · exact chain.1 i j lt hj
  · exact Ne.symm (chain.1 j i (by omega) hi)

private theorem chain_fresh (hchi : G.ChromaticAtLeast 7) (cap : ¬G.HasClique 5)
    (no : ¬G.IsTihanySplittable 3 5) {m f} (chain : TightChain G m f) (hm : 3≤m) :
    ∃ v, (∀ i, i<m → v ≠ f i) ∧ ∀ j : Fin 3, G.adj v (f (m-3+j.val)) = true := by
  classical
  let X (i : Fin 3) := f (0+i.val)
  let T (i : Fin 3) := f (m-3+i.val)
  have triX : CliqueMap G X := window_clique chain 0 (by omega)
  have triT : CliqueMap G T := window_clique chain (m-3) (by omega)
  obtain ⟨ref,refOK,_⟩ := clique_complement_colors X triX hchi no
  obtain ⟨alt,altOK,represent⟩ := clique_complement_colors T triT hchi no
  have outX (i) (lo : 3≤i) (hi : i<m) : ¬InImage X (f i) := by
    rintro ⟨j,eq⟩
    exact chain_ne chain (i := 0+j.val) (j := i) (by omega) hi (by omega) eq
  have outT (i) (hi : i<m-3) : ¬InImage T (f i) := by
    rintro ⟨j,eq⟩
    exact chain_ne chain (i := m-3+j.val) (j := i) (by omega) (by omega) (by omega) eq
  have midCol (c : Fin n → Fin 4) (ok : ∀ i j, 3≤i → i<j → j<m-3 → j≤i+3 → c (f i) ≠ c (f j)) :
      ChainColors (m-6) (fun i => c (f (3+i))) := by
    intro i j lt bound near
    exact ok _ _ (by omega) (by omega) (by omega) (by omega)
  have rc := midCol ref (fun i j lo lt bound near =>
    refOK _ _ (outX i lo (by omega)) (outX j (by omega) (by omega))
      (chain.2 i j lt (by omega) near))
  have ac := midCol alt (fun i j _ lt bound near =>
    altOK _ _ (outT i (by omega)) (outT j bound) (chain.2 i j lt (by omega) near))
  have prefixEnd (i) (hi : i<m) (e : ∀ j, G.adj (f i) (T j) = true) : i<m-3 := by
    apply Nat.lt_of_not_ge
    intro after
    have h := e ⟨i-(m-3),by omega⟩
    simp [T,show m-3+(i-(m-3))=i by omega,G.loopless] at h
  have sameMiddle (i j) (ilo : 3≤i) (jlo : 3≤j) (hi : i<m-3) (hj : j<m-3)
      (ei : ∀ b, G.adj (f i) (T b) = true) (ej : ∀ b, G.adj (f j) (T b) = true) :
      alt (f i) = alt (f j) := by
    have outside (b : Fin 3) : ¬InImage X (T b) := outX _ (by omega) (by omega)
    have distinct (a b : Fin 3) (ne : a ≠ b) : ref (T a) ≠ ref (T b) :=
      refOK _ _ (outside a) (outside b) (triT a b ne)
    have avoid (a) (low : 3≤a) (high : a<m-3) (e : ∀ b, G.adj (f a) (T b) = true) (b) :
        ref (f a) ≠ ref (T b) := refOK _ _ (outX _ low (by omega)) (outside b) (e b)
    have ri := avoid i ilo hi ei
    have rj := avoid j jlo hj ej
    have same := fourth_unique _ _ _ _ _ (distinct 0 1 (by decide))
      (distinct 0 2 (by decide)) (distinct 1 2 (by decide)) (ri 0) (ri 1) (ri 2) (rj 0) (rj 1) (rj 2)
    have pi : 3+(i-3)=i := by omega
    have pj : 3+(j-3)=j := by omega
    apply Eq.mp (by rw [pi,pj] : (alt (f (3+(i-3)))=alt (f (3+(j-3)))) = _)
    exact rigidity rc ac (i-3) (j-3) (by omega) (by omega) (by simpa [pi,pj] using same)
  apply Classical.byContradiction
  intro stuck
  have atIndex (color : Fin 4) : ∃ i, i<m-3 ∧ alt (f i)=color ∧ ∀ j, G.adj (f i) (T j) = true := by
    obtain ⟨v,hv,e⟩ := represent color
    by_cases present : ∃ i, i<m ∧ v=f i
    · obtain ⟨i,hi,rfl⟩ := present
      exact ⟨i,prefixEnd i hi e,hv,e⟩
    · exact False.elim (stuck ⟨v,fun i hi eq => present ⟨i,hi,eq⟩,e⟩)
  let idx (j : Fin 4) := (atIndex j).choose
  have info (j : Fin 4) := (atIndex j).choose_spec
  have opp (a b : Fin 4) (ne : a ≠ b) : (idx a < 3) ↔ ¬idx b < 3 := by
    have ha := info a
    have hb := info b
    change idx a < m-3 ∧ alt (f (idx a)) = a ∧ _ at ha
    change idx b < m-3 ∧ alt (f (idx b)) = b ∧ _ at hb
    have diff : idx a ≠ idx b := fun h => ne (ha.2.1.symm.trans ((congrArg (fun i => alt (f i)) h).trans hb.2.1))
    constructor
    · intro ia ib
      exact cap (five_clique_of_common_edge triT (triX ⟨idx a,ia⟩ ⟨idx b,ib⟩
        (fun eq => diff (congrArg Fin.val eq))) (by simpa [X,idx] using ha.2.2)
        (by simpa [X,idx] using hb.2.2))
    · intro ib
      apply Nat.lt_of_not_ge
      intro ia
      exact ne (ha.2.1.symm.trans ((sameMiddle _ _ ia (by omega) ha.1 hb.1 ha.2.2 hb.2.2).trans hb.2.1))
  have ab := opp 0 1 (by decide)
  have bc := opp 1 2 (by decide)
  have ca := opp 2 0 (by decide)
  omega

theorem tihany_35 : Target_Tihany_35 := by
  intro n G hchi cap
  by_cases big : G.HasClique 5
  · exact split_of_two_cliques 3 3 G hchi cap (smaller_clique (by decide : 3≤5) big) big
  by_cases triangle : G.HasClique 3
  · apply Classical.byContradiction
    intro no
    obtain ⟨g,inj,edge⟩ := triangle
    have chains (d : Nat) : ∃ f, TightChain G (3+d) f := by
      induction d with
      | zero =>
        let f (i : Nat) := if h : i<3 then g ⟨i,h⟩ else g 0
        refine ⟨f,?_,?_⟩
        · intro i j ij bound
          simp only [f,dite_eq_left (show i<3 by omega),dite_eq_left (show j<3 by omega)]
          exact inj _ _ (fun eq => (Nat.ne_of_lt ij) (congrArg Fin.val eq))
        · intro i j ij bound _
          simp only [f,dite_eq_left (show i<3 by omega),dite_eq_left (show j<3 by omega)]
          exact edge _ _ (fun eq => (Nat.ne_of_lt ij) (congrArg Fin.val eq))
      | succ d ih =>
        obtain ⟨f,chain⟩ := ih
        obtain ⟨v,fresh,adj⟩ := chain_fresh hchi big no chain (by omega)
        let extend (i : Nat) := if i=3+d then v else f i
        refine ⟨extend,?_,?_⟩
        · intro i j lt bound
          have il : i≠3+d := by omega
          by_cases endAt : j=3+d
          · simpa [extend,endAt,il] using Ne.symm (fresh i (by omega))
          · simpa [extend,endAt,il] using chain.1 i j lt (by omega)
        · intro i j lt bound near
          have il : i≠3+d := by omega
          by_cases endAt : j=3+d
          · have e := adj ⟨i-d,by omega⟩
            have eq : (3+d)-3+(i-d)=i := by omega
            simpa only [extend,endAt,ite_eq_left rfl,ite_eq_right il,eq] using (G.symm _ _ ▸ e : G.adj (f ((3+d)-3+(i-d))) v = true)
          · simpa [extend,endAt,il] using chain.2 i j lt (by omega) near
    obtain ⟨f,chain⟩ := chains n
    have bound := fin_injection_bound (fun i : Fin (3+n) => f i.val)
      (fun i j ne => chain_ne chain i.isLt j.isLt (fun eq => ne (Fin.ext eq)))
    omega
  · exact triangle_free_split_three G 3 triangle hchi

/-- At clique number four, failure of (3,6) forces each triangle to
    have five independent common neighbors. -/
theorem obstruction_36_at_clique_four (hchi : G.ChromaticAtLeast 8)
    (cap : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 3 6)
    (T : Fin 3 → Fin n) (tri : CliqueMap G T) :
    ∃ g : Fin 5 → Fin n, (∀ i j, i ≠ j → g i ≠ g j) ∧
      (∀ i j, G.adj (g i) (T j) = true) ∧ (∀ i j, G.adj (g i) (g j) = false) := by
  obtain ⟨c,_,rep⟩ := clique_complement_colors T tri hchi no
  let g (i : Fin 5) := (rep i).choose
  have near (i j) : G.adj (g i) (T j) = true := (rep i).choose_spec.2 j
  refine ⟨g,?_,near,?_⟩
  · intro i j ne eq
    exact ne ((rep i).choose_spec.1.symm.trans ((congrArg c eq).trans (rep j).choose_spec.1))
  · intro i j
    cases e : G.adj (g i) (g j) with
    | false => rfl
    | true => exact False.elim (cap (five_clique_of_common_edge tri e (near i) (near j)))

end Tihany.Solution
