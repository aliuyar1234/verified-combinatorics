import Tihany.Targets

namespace Tihany.Solution

variable {n s t k : Nat} {G : FinGraph n}

def CliqueMap (G : FinGraph n) (f : Fin s → Fin n) : Prop :=
  ∀ i j, i ≠ j → G.adj (f i) (f j) = true

def InImage (f : Fin s → Fin n) (x : Fin n) := ∃ i, f i = x

private theorem ends_ne {x y : Fin n} (h : G.adj x y = true) : x ≠ y := by
  intro e
  subst y
  simp [G.loopless] at h

theorem fin_injection_bound (f : Fin s → Fin k) (hf : ∀ i j, i ≠ j → f i ≠ f j) : s ≤ k := by
  have h := (List.nodup_finRange s).map f hf
  have sub : (List.finRange s).map f ⊆ List.finRange k := fun _ _ => List.mem_finRange _
  simpa using List.Nodup.length_le_of_subset h sub

private theorem clique_lower {f : Fin s → Fin n} (hf : CliqueMap G f)
    {S : Fin n → Bool} (hs : ∀ i, S (f i) = true) : G.ChromaticOnAtLeast S s := by
  intro c hc ⟨col, proper⟩
  have h := fin_injection_bound (fun i => col ⟨f i, hs i⟩)
    (fun i j hij => proper _ _ (hf i j hij))
  omega

private noncomputable def imageMask (f : Fin s → Fin n) (x : Fin n) : Bool :=
  @decide (InImage f x) (Classical.propDecidable _)

private theorem mask_spec (f : Fin s → Fin n) (x : Fin n) :
    imageMask f x = true ↔ InImage f x := by simp [imageMask]

private theorem outside_spec (f : Fin s → Fin n) (x : Fin n) :
    (!imageMask f x) = true ↔ ¬ InImage f x := by simp [imageMask]

private theorem outside_coloring (f : Fin s → Fin n) (hf : CliqueMap G f)
    (hno : ¬ G.IsTihanySplittable s (k+1)) :
    G.HasColoringOn (fun x => !imageMask f x) k := by
  classical
  apply Classical.byContradiction
  intro bad
  apply hno
  refine ⟨imageMask f, clique_lower hf (fun i => (mask_spec ..).2 ⟨i, rfl⟩), ?_⟩
  intro c hc ⟨col, proper⟩
  apply bad
  exact ⟨fun x => (col x).castLE (by omega), fun x y e eq =>
    proper x y e (Fin.ext (congrArg (Fin.val (n := k)) eq))⟩

/-- In any coloring of the complement of an indexed set, every color has a
    representative adjacent to the entire set at the tight chromatic bound. -/
private theorem common_color (f : Fin s → Fin n)
    (hchi : G.ChromaticAtLeast (s+k+1))
    (col : {x // (!imageMask f x) = true} → Fin (k+1))
    (proper : ∀ x y, G.adj x.val y.val = true → col x ≠ col y) (j : Fin (k+1)) :
    ∃ x, col x = j ∧ ∀ i, G.adj x.val (f i) = true := by
  classical
  apply Classical.byContradiction
  intro none
  have missing (x : {x // (!imageMask f x) = true}) (hx : col x = j) :
      ∃ i, G.adj x.val (f i) = false := by
    apply Classical.byContradiction
    intro h
    exact none ⟨x, hx, fun i => by cases e : G.adj x.val (f i) <;> simp_all⟩
  let lo (i : Fin s) : Fin (s+k) := ⟨i.val, by omega⟩
  let hi (c : Fin (k+1)) (h : c ≠ j) : Fin (s+k) :=
    ⟨s + (if c.val < j.val then c.val else c.val - 1), by
      have : c.val ≠ j.val := fun e => h (Fin.ext e)
      split <;> omega⟩
  let out (x : {x // (!imageMask f x) = true}) : Fin (s+k) :=
    if h : col x = j then lo (missing x h).choose else hi (col x) h
  have cross (x : {x // (!imageMask f x) = true}) (i : Fin s)
      (e : G.adj x.val (f i) = true) : out x ≠ lo i := by
    intro eq
    unfold out at eq
    split at eq
    next h =>
      have same : (missing x h).choose = i := Fin.ext (congrArg (Fin.val (n := s+k)) eq)
      have := (missing x h).choose_spec
      simp_all
    next h =>
      have := congrArg Fin.val eq
      simp only [lo, hi] at this
      omega
  have extProper (x y : {x // (!imageMask f x) = true}) (e : G.adj x.val y.val = true) :
      out x ≠ out y := by
    have diff := proper x y e
    have dv : (col x).val ≠ (col y).val := fun eq => diff (Fin.ext eq)
    intro eq
    have v := congrArg Fin.val eq
    by_cases a : col x = j <;> by_cases b : col y = j
    · exact diff (a.trans b.symm)
    · simp only [out, dite_eq_left a, dite_eq_right b, lo, hi] at v
      have := (missing x a).choose.isLt
      omega
    · simp only [out, dite_eq_right a, dite_eq_left b, lo, hi] at v
      have := (missing y b).choose.isLt
      omega
    · have av : (col x).val ≠ j.val := fun h => a (Fin.ext h)
      have bv : (col y).val ≠ j.val := fun h => b (Fin.ext h)
      simp only [out, dite_eq_right a, dite_eq_right b, hi] at v
      split at v <;> split at v <;> omega
  apply hchi (s+k) (by omega)
  refine ⟨fun x => if h : InImage f x then lo h.choose
      else out ⟨x, (outside_spec ..).2 h⟩, ?_⟩
  intro x y e
  by_cases a : InImage f x <;> by_cases b : InImage f y <;> simp only [a, b, dite_true, dite_false]
  · intro eq
    have same : a.choose = b.choose := Fin.ext (congrArg (Fin.val (n := s+k)) eq)
    exact ends_ne e (a.choose_spec.symm.trans ((congrArg f same).trans b.choose_spec))
  · apply Ne.symm (cross _ _ _)
    rw [a.choose_spec, G.symm]
    exact e
  · apply cross
    rw [b.choose_spec]
    exact e
  · exact extProper _ _ e


/-- Every proper coloring of the complement hits every color on a common neighbor. -/
theorem common_neighbor_each_color (f : Fin s → Fin n) (hchi : G.ChromaticAtLeast (s+k+1))
    (c : Fin n → Fin (k+1))
    (proper : ∀ x y, ¬InImage f x → ¬InImage f y → G.adj x y = true → c x ≠ c y)
    (j : Fin (k+1)) : ∃ x, c x = j ∧ ∀ i, G.adj x (f i) = true := by
  obtain ⟨x,color,near⟩ := common_color f hchi (fun x => c x.val)
    (fun x y => proper x.val y.val ((outside_spec ..).mp x.property) ((outside_spec ..).mp y.property)) j
  exact ⟨x.val,color,near⟩

theorem joined_clique {f : Fin s → Fin n} {g : Fin t → Fin n}
    (hf : CliqueMap G f) (hg : CliqueMap G g)
    (cross : ∀ i j, G.adj (g j) (f i) = true) : G.HasClique (s+t) := by
  let u (p : Fin (s+t)) := if h : p.val < s then f ⟨p.val,h⟩
    else g ⟨p.val-s, by omega⟩
  have adj : CliqueMap G u := by
    intro i j ne
    have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
    by_cases a : i.val < s <;> by_cases b : j.val < s <;> simp only [u, a, b, dite_true, dite_false]
    · apply hf
      intro eq
      exact diff (congrArg (Fin.val (n := s)) eq)
    · rw [G.symm]
      exact cross _ _
    · exact cross _ _
    · apply hg
      intro eq
      have h := congrArg Fin.val eq
      simp at h
      omega
  exact ⟨u, fun i j h => ends_ne (adj i j h), adj⟩

/-- A complement coloring with a common neighbor in each color class.
    Values of the coloring on the clique itself are arbitrary. -/
theorem clique_complement_colors (f : Fin s → Fin n) (hf : CliqueMap G f)
    (hchi : G.ChromaticAtLeast (s+k+1)) (no : ¬G.IsTihanySplittable s (k+2)) :
    ∃ c : Fin n → Fin (k+1),
      (∀ u v, ¬InImage f u → ¬InImage f v → G.adj u v = true → c u ≠ c v) ∧
      ∀ j, ∃ v, c v = j ∧ ∀ i, G.adj v (f i) = true := by
  classical
  obtain ⟨col,proper⟩ := outside_coloring f hf no
  let c (v : Fin n) := if h : InImage f v then (0 : Fin (k+1))
    else col ⟨v,(outside_spec ..).2 h⟩
  refine ⟨c,?_,?_⟩
  · intro u v a b e
    simpa [c,a,b] using proper ⟨u,(outside_spec ..).2 a⟩ ⟨v,(outside_spec ..).2 b⟩ e
  · intro j
    obtain ⟨x,hx,all⟩ := common_color f hchi col proper j
    have out := (outside_spec ..).1 x.property
    exact ⟨x.val,by simpa [c,out] using hx,all⟩

theorem split_of_maximum_clique (G : FinGraph n) (s k : Nat)
    (hchi : G.ChromaticAtLeast (s+k+1)) (cl : G.HasClique s)
    (cap : ¬G.HasClique (s+1)) : G.IsTihanySplittable s (k+2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,_,hf⟩ := cl
  obtain ⟨_,_,all⟩ := clique_complement_colors f hf hchi no
  obtain ⟨x,_,near⟩ := all 0
  exact cap (joined_clique hf (g := fun _ : Fin 1 => x)
    (fun i j ne => False.elim (ne (Subsingleton.elim i j))) (fun i _ => near i))

/-- A clique of either required size can be moved off a fixed clique of the
    other size. The two cliques in the hypotheses may overlap completely. -/
theorem split_of_two_cliques (fsize rest : Nat) (G : FinGraph n)
    (hchi : G.ChromaticAtLeast (fsize+rest+1))
    (cap : ¬ G.HasClique (fsize+(rest+1)))
    (left : G.HasClique fsize) (right : G.HasClique (rest+2)) :
    G.IsTihanySplittable fsize (rest+2) := by
  classical
  rcases left with ⟨start, _, hstart⟩
  rcases right with ⟨fixed, _, fixedAdj⟩
  apply Classical.byContradiction
  intro noSplit
  have fresh (f : Fin fsize → Fin n) (hf : CliqueMap G f) :
      ∃ v, ¬ InImage fixed v ∧ ∀ i, G.adj v (f i) = true := by
    rcases outside_coloring f hf noSplit with ⟨col, proper⟩
    have rep := common_color f hchi col proper
    let g (j : Fin (rest+1)) := (rep j).choose.val
    have gj (j : Fin (rest+1)) : col (rep j).choose = j := (rep j).choose_spec.1
    have cross (i j) : G.adj (g j) (f i) = true := (rep j).choose_spec.2 i
    apply Classical.byContradiction
    intro noFresh
    have inside (j) : InImage fixed (g j) := by
      apply Classical.byContradiction
      exact fun h => noFresh ⟨g j, h, fun i => cross i j⟩
    apply cap (joined_clique hf (g := g) ?_ cross)
    intro i j ne
    rw [←(inside i).choose_spec, ←(inside j).choose_spec]
    apply fixedAdj
    intro eq
    have same : g i = g j := (inside i).choose_spec.symm.trans
      ((congrArg fixed eq).trans (inside j).choose_spec)
    exact ne ((gj i).symm.trans ((congrArg col (Subtype.ext same)).trans (gj j)))
  have move (m : Nat) (bound : m ≤ fsize) :
      ∃ f : Fin fsize → Fin n, CliqueMap G f ∧ ∀ i, i.val < m → ¬ InImage fixed (f i) := by
    induction m with
    | zero => exact ⟨start, hstart, by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨f,hf,old⟩
      rcases fresh f hf with ⟨v,hv,common⟩
      let g (i : Fin fsize) := if i.val = m then v else f i
      refine ⟨g, ?_, ?_⟩
      · intro i j ne
        have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
        by_cases a : i.val = m <;> by_cases b : j.val = m <;> simp only [g,a,b,ite_true,ite_false]
        · omega
        · exact common j
        · rw [G.symm]
          exact common i
        · exact hf i j ne
      · intro i hi
        by_cases a : i.val = m
        · simpa [g,a] using hv
        · simpa [g,a] using old i (by omega)
  rcases move fsize (Nat.le_refl _) with ⟨f,hf,away⟩
  apply noSplit
  refine ⟨imageMask f, clique_lower hf (fun i => (mask_spec ..).2 ⟨i,rfl⟩),
    clique_lower fixedAdj (fun j => (outside_spec ..).2 ?_)⟩
  rintro ⟨i,eq⟩
  exact away i i.isLt ⟨j,eq.symm⟩

theorem tihany_44_withK4 : Target_Tihany_44_WithK4 := by
  intro n G h cap cl
  exact split_of_two_cliques 4 2 G h cap cl cl

theorem smaller_clique {s t : Nat} (le : s ≤ t) (h : G.HasClique t) : G.HasClique s := by
  rcases h with ⟨f,inj,adj⟩
  have diff (i j : Fin s) (ne : i ≠ j) : i.castLE le ≠ j.castLE le :=
    fun eq => ne (Fin.ext (congrArg (Fin.val (n := t)) eq))
  exact ⟨fun i => f (i.castLE le), fun i j h => inj _ _ (diff i j h),
    fun i j h => adj _ _ (diff i j h)⟩

theorem tihany_44_withK5 : Target_Tihany_44_WithK5 := by
  intro n G h cap cl
  exact tihany_44_withK4 n G h cap (smaller_clique (by decide : 4 ≤ 5) cl)

theorem tihany_36_withK6 (G : FinGraph n) (h : G.ChromaticAtLeast 8)
    (cap : G.CliqueAtMost 7) (cl : G.HasClique 6) : G.IsTihanySplittable 3 6 :=
  split_of_two_cliques 3 4 G h cap (smaller_clique (by decide : 3 ≤ 6) cl) cl

end Tihany.Solution
