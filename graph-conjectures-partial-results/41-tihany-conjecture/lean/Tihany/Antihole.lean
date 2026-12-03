import Tihany.Wheel

namespace Tihany.Solution

variable {n : Nat}

def sevenAntiholeEdge (i j : Nat) : Bool :=
  decide (i+1 < j ∧ j < i+6 ∨ j+1 < i ∧ i < j+6)

private def shade (i : Fin 7) : Fin 4 := ⟨i.val/2,by omega⟩

private theorem anti_proper : ∀ i j : Fin 7, sevenAntiholeEdge i j = true → shade i ≠ shade j := by decide

private theorem anti_lower (c : Fin 7 → Fin 3) : ∃ i j : Fin 7, sevenAntiholeEdge i j = true ∧ c i = c j := by
  classical
  apply Classical.byContradiction
  intro no
  have edge (i j : Fin 7) (h : sevenAntiholeEdge i j = true) : c i ≠ c j :=
    fun eq => no ⟨i,j,h,eq⟩
  have three : ∀ i j k : Fin 7, i<j → j<k → sevenAntiholeEdge i j = true ∨
      sevenAntiholeEdge j k = true ∨ sevenAntiholeEdge i k = true := by decide
  let earlier (i : Fin 7) := ∃ j, j<i ∧ c j=c i
  let code (i : Fin 7) : Fin 6 := ⟨2*(c i).val + (if earlier i then 1 else 0), by
    have := (c i).isLt; split <;> omega⟩
  have strict (i j : Fin 7) (lt : i<j) (eq : code i = code j) : False := by
    have val := congrArg Fin.val eq
    change 2*(c i).val+(if earlier i then 1 else 0) =
      2*(c j).val+(if earlier j then 1 else 0) at val
    have same : c i=c j := Fin.ext (by split at val <;> split at val <;> omega)
    have ej : earlier j := ⟨i,lt,same⟩
    have ei : earlier i := by
      apply Classical.byContradiction
      intro nope
      simp [nope,ej,same] at val
    obtain ⟨k,ki,ck⟩ := ei
    rcases three k i j ki lt with h|h|h
    · exact edge _ _ h ck
    · exact edge _ _ h same
    · exact edge _ _ h (ck.trans same)
  have := fin_injection_bound code (fun i j ne eq =>
    if h : i<j then strict i j h eq else strict j i (by omega) eq.symm)
  omega

-- Vertex 7 is the attachment. The first table entry is a center and the
-- next five entries describe an odd closed walk in its neighborhood.
private def obstruction : Vector (Vector (Fin 8) 6) 8 := #v[
  #v[0,2,4,2,4,7],
  #v[0,2,4,2,5,7],
  #v[0,2,4,7,3,5],
  #v[0,2,5,3,7,5],
  #v[1,3,6,4,7,6],
  #v[2,0,4,6,7,5],
  #v[1,3,5,3,6,7],
  #v[1,3,5,3,5,7]]

private def touched (a b c : Fin 2) (x : Fin 8) := x.val=a.val ∨ x.val=2+b.val ∨ x.val=4+c.val ∨ x.val=6
private def template (a b c : Fin 2) (x y : Fin 8) : Prop :=
  (x.val<7 ∧ y.val<7 ∧ sevenAntiholeEdge x y = true) ∨
  (x.val=7 ∧ touched a b c y) ∨ (y.val=7 ∧ touched a b c x)

private def row (a b c : Fin 2) := obstruction[4*a.val+2*b.val+c.val]'(by omega)

private theorem certified : ∀ a b c : Fin 2,
    let w := row a b c
    (∀ j : Fin 5, template a b c w[0] w[j.val+1]) ∧
    ∀ j : Fin 5, template a b c w[j.val+1] w[(j.val+1)%5+1] := by
  unfold template touched row
  decide

private theorem odd_five (color : Fin 5 → Fin 2) :
    ∃ j : Fin 5, color j = color ⟨(j.val+1)%5,by omega⟩ := by
  by_cases h : color 0 = color 1
  · exact ⟨0,h⟩
  by_cases b : color 1 = color 2
  · exact ⟨1,b⟩
  by_cases d : color 2 = color 3
  · exact ⟨2,d⟩
  by_cases e : color 3 = color 4
  · exact ⟨3,e⟩
  refine ⟨4,Fin.ext ?_⟩
  change (color 4).val = (color 0).val
  apply Classical.byContradiction
  intro ne
  apply h
  apply Fin.ext
  have B := fun eq => b (Fin.ext eq)
  have D := fun eq => d (Fin.ext eq)
  have E := fun eq => e (Fin.ext eq)
  omega

private theorem antihole_palette (G : FinGraph n)
    (localBip : ∀ v, G.HasColoringOn (G.adj v) 2)
    (f : Fin 7 → Fin n) (induced : ∀ i j, G.adj (f i) (f j) = sevenAntiholeEdge i j) :
    ∃ S : Fin n → Bool, (∀ x, S x = true → InImage f x) ∧ G.ChromaticOnAtLeast S 4 ∧
      ∃ base : {x // S x = true} → Fin 4,
        (∀ u v, G.adj u.val v.val = true → base u ≠ base v) ∧
        ∀ z, S z = false → ∃ j, ∀ y, G.adj z y.val = true → j ≠ base y := by
  classical
  let S (v : Fin n) := decide (InImage f v)
  have mem (i) : S (f i) = true := decide_eq_true ⟨i,rfl⟩
  have loc (x : {x // S x = true}) : InImage f x.val := of_decide_eq_true x.property
  let base (x : {x // S x = true}) := shade (loc x).choose
  have proper (x y) (e : G.adj x.val y.val = true) : base x ≠ base y := by
    exact anti_proper _ _ (by rw [←induced,(loc x).choose_spec,(loc y).choose_spec]; exact e)
  have miss (z : Fin n) (_ : S z = false) :
      ∃ j, ∀ y, G.adj z y.val = true → j ≠ base y := by
    apply Classical.byContradiction
    intro full
    have rep (j : Fin 4) : ∃ i : Fin 7, shade i=j ∧ G.adj z (f i) = true := by
      apply Classical.byContradiction
      intro bad
      apply full ⟨j,?_⟩
      intro y e eq
      exact bad ⟨(loc y).choose,eq.symm,by rw [(loc y).choose_spec]; exact e⟩
    obtain ⟨i0,h0,e0⟩ := rep 0
    obtain ⟨i1,h1,e1⟩ := rep 1
    obtain ⟨i2,h2,e2⟩ := rep 2
    obtain ⟨i3,h3,e3⟩ := rep 3
    have v0 := congrArg Fin.val h0
    have v1 := congrArg Fin.val h1
    have v2 := congrArg Fin.val h2
    have v3 := congrArg Fin.val h3
    simp [shade] at v0 v1 v2 v3
    let a : Fin 2 := ⟨i0.val,by omega⟩
    let b : Fin 2 := ⟨i1.val-2,by omega⟩
    let c : Fin 2 := ⟨i2.val-4,by omega⟩
    let map (x : Fin 8) := if h : x.val<7 then f ⟨x.val,h⟩ else z
    have near (x : Fin 8) (t : touched a b c x) : G.adj z (map x) = true := by
      rcases t with t|t|t|t
      all_goals try dsimp only [a,b,c] at t
      all_goals have hx : x.val<7 := by omega
      all_goals simp only [map,dite_eq_left hx]
      · simpa [show (⟨x.val,by omega⟩ : Fin 7)=i0 from Fin.ext (by change x.val = i0.val; omega)] using e0
      · simpa [show (⟨x.val,by omega⟩ : Fin 7)=i1 from Fin.ext (by change x.val = i1.val; omega)] using e1
      · simpa [show (⟨x.val,by omega⟩ : Fin 7)=i2 from Fin.ext (by change x.val = i2.val; omega)] using e2
      · simpa [show (⟨x.val,by omega⟩ : Fin 7)=i3 from Fin.ext (by change x.val = i3.val; omega)] using e3
    have realizes (x y) (ed : template a b c x y) : G.adj (map x) (map y) = true := by
      rcases ed with ⟨hx,hy,ed⟩|⟨hx,hy⟩|⟨hy,hx⟩
      · simpa [map,hx,hy,induced] using ed
      · simpa only [map,dite_eq_right (show ¬x.val<7 by omega)] using near y hy
      · rw [G.symm]
        simpa only [map,dite_eq_right (show ¬y.val<7 by omega)] using near x hx
    let w := row a b c
    obtain ⟨col,ok⟩ := localBip (map w[0])
    let pt (j : Fin 5) : {x // G.adj (map w[0]) x = true} :=
      ⟨map w[j.val+1],realizes _ _ ((certified a b c).1 j)⟩
    obtain ⟨j,eq⟩ := odd_five (fun j => col (pt j))
    exact ok _ _ (realizes _ _ ((certified a b c).2 j)) eq
  refine ⟨S,fun _ h => of_decide_eq_true h,?_,base,proper,miss⟩
  intro d hd ⟨col,ok⟩
  obtain ⟨i,j,ed,eq⟩ := anti_lower (fun i => (col ⟨_,mem i⟩).castLE (by omega))
  exact ok ⟨_,mem i⟩ ⟨_,mem j⟩ ((induced i j).trans ed) (Fin.ext (congrArg (Fin.val (n := 3)) eq))


/-- In a locally bipartite graph an induced complement of a seven-cycle
    has a four-color palette that extends to each outside vertex. -/
theorem split_of_seven_antihole (G : FinGraph n) (k : Nat) (hchi : G.ChromaticAtLeast (4+k+1))
    (localBip : ∀ v, G.HasColoringOn (G.adj v) 2)
    (f : Fin 7 → Fin n)
    (induced : ∀ i j, G.adj (f i) (f j) = sevenAntiholeEdge i j) : G.IsTihanySplittable 4 (k+2) := by
  obtain ⟨S,_,lo,base,proper,miss⟩ := antihole_palette G localBip f induced
  refine ⟨S,lo,?_⟩
  intro d hd ⟨col,ok⟩
  have out : G.HasColoringOn (fun x => !S x) (k+1) :=
      ⟨fun x => (col x).castLE (by omega),fun x y e eq => ok x y e (Fin.ext (congrArg (Fin.val (n := k+1)) eq))⟩
  exact hchi _ (by omega) (reuse_palette base proper miss out)

/-- A clique joined to an induced seven-antihole splits off. If the
    common neighborhood fails local bipartiteness, a larger clique and
    the odd-wheel theorem already yield the requested partition. -/
theorem clique_antihole_split {r k} (G : FinGraph n) (q : Fin r → Fin n) (cl : CliqueMap G q)
    (free : ¬G.HasClique (r+4)) (hchi : G.ChromaticAtLeast (r+4+k+1))
    (f : Fin 7 → Fin n) (induced : ∀ i j, G.adj (f i) (f j) = sevenAntiholeEdge i j)
    (cross : ∀ j i, G.adj (f j) (q i) = true) : G.IsTihanySplittable (r+4) (k+2) := by
  classical
  apply Classical.byContradiction
  intro no
  let D := commonNeighborhood G q
  let H : FinGraph n := {
    adj := fun x y => (D x && D y) && G.adj x y
    symm := fun x y => by rw [Bool.and_comm (D x),G.symm]
    loopless := fun x => by simp [G.loopless] }
  have edge {x y} : H.adj x y = true ↔ D x = true ∧ D y = true ∧ G.adj x y = true := by
    simp [H,and_assoc]
  have near {x} : D x = true ↔ ∀ i, G.adj x (q i) = true := by simp [D,commonNeighborhood]
  have localBip (v) : H.HasColoringOn (H.adj v) 2 := by
    by_cases hv : D v = true
    · let Q : Fin (r+1) → Fin n := Fin.cases v q
      have adj : CliqueMap G Q := by
        intro i j ne
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact False.elim (ne rfl)
        · exact near.mp hv _
        · exact G.symm _ _ ▸ near.mp hv _
        · exact cl _ _ (fun eq => ne (congrArg Fin.succ eq))
      have nb : G.HasColoringOn (commonNeighborhood G Q) 2 := Classical.byContradiction
        (fun bad => no (generalized_odd_wheel_split (k := k) G Q adj free bad hchi))
      obtain ⟨c,ok⟩ := nb
      have inside (x : {x // H.adj v x = true}) : commonNeighborhood G Q x.val = true := by
        apply decide_eq_true
        intro i
        cases i using Fin.cases
        · exact G.symm _ _ ▸ (edge.mp x.property).2.2
        · exact near.mp (edge.mp x.property).2.1 _
      exact ⟨fun x => c ⟨_,inside x⟩,fun x y e => ok ⟨_,inside x⟩ ⟨_,inside y⟩ (edge.mp e).2.2⟩
    · exact ⟨fun _ => 0, fun x => False.elim (hv (edge.mp x.property).1)⟩
  have df (j) := near.mpr (cross j)
  have core (i j) : H.adj (f i) (f j) = sevenAntiholeEdge i j := by simp [H,df,induced]
  obtain ⟨S,mem,lo,base,valid,miss⟩ := antihole_palette H localBip f core
  have inside {x} (hx : S x = true) : D x = true := by
    obtain ⟨j,rfl⟩ := mem x hx
    exact df j
  apply no (split_of_joined_palette G q cl S (fun _ hx => near.mp (inside hx))
    (fun c hc ⟨paint,ok⟩ => lo c hc ⟨paint,fun x y e => ok x y (edge.mp e).2.2⟩) base
    (fun x y e => valid x y (edge.mpr ⟨inside x.property,inside y.property,e⟩)) _ hchi)
  intro z hz dz
  obtain ⟨j,hj⟩ := miss z hz
  exact ⟨j,fun y e => hj y (edge.mpr ⟨near.mpr dz,inside y.property,e⟩)⟩

end Tihany.Solution
