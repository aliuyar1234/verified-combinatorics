import Tihany.OddWalk

namespace Tihany.Solution

variable {n r k : Nat} {G : FinGraph n}

/-- Boolean mask for the common neighborhood of the displayed clique. -/
def commonNeighborhood (G : FinGraph n) (q : Fin r → Fin n) (x : Fin n) : Bool :=
  decide (∀ i, G.adj x (q i) = true)

private def masked (G : FinGraph n) (D : Fin n → Bool) : FinGraph n where
  adj x y := (D x && D y) && G.adj x y
  loopless x := by simp [G.loopless]
  symm x y := by rw [Bool.and_comm (D x), G.symm]

private theorem join_lower (q : Fin r → Fin n) (cl : CliqueMap G q) (S W : Fin n → Bool)
    (qs : ∀ i, W (q i) = true) (sw : ∀ x, S x = true → W x = true)
    (cross : ∀ x, S x = true → ∀ i, G.adj x (q i) = true)
    (lo : G.ChromaticOnAtLeast S k) : G.ChromaticOnAtLeast W (r+k) := by
  classical
  intro c hc ⟨col,proper⟩
  let used (i : Fin r) := col ⟨q i,qs i⟩
  let mask (z : Fin c) := decide (InImage used z)
  let colors := List.finRange c
  let unused := colors.filter (fun z => !mask z)
  have count : r ≤ (colors.filter mask).length := by
    have sub : (List.finRange r).map used ⊆ colors.filter mask := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (show InImage used (used i) from ⟨i,rfl⟩)⟩
    simpa using List.Nodup.length_le_of_subset ((List.nodup_finRange r).map used
      (fun i j ne => proper _ _ (cl i j ne))) sub
  have sum : c = (colors.filter mask).length + unused.length := by
    simpa [unused,colors,List.countP_eq_length_filter] using List.length_eq_countP_add_countP mask (l := colors)
  let old (x : {x // S x = true}) := col ⟨x.val,sw x.val x.property⟩
  have mem (x) : old x ∈ unused := by
    have out : ¬ InImage used (old x) := by
      rintro ⟨i,eq⟩
      exact proper _ _ (cross _ x.property i) eq.symm
    simp [unused,colors,mask,List.mem_finRange,out]
  let index (x) : Fin unused.length := ⟨unused.idxOf (old x), List.idxOf_lt_length_of_mem (mem x)⟩
  have recover (x) : unused[index x] = old x := List.getElem_idxOf ..
  apply lo unused.length (by omega)
  refine ⟨index, fun x y e eq => proper ⟨_,sw _ x.property⟩ ⟨_,sw _ y.property⟩ e ?_⟩
  exact (recover x).symm.trans ((congrArg (fun i : Fin unused.length => unused[i]) eq).trans (recover y))

/-- Join a clique to a palette in its common neighborhood. Only vertices
    seeing the whole clique need to miss a color of the smaller palette. -/
theorem split_of_joined_palette (G : FinGraph n) (q : Fin r → Fin n) (cl : CliqueMap G q)
    {p k : Nat} (S : Fin n → Bool) (inside : ∀ x, S x = true → ∀ i, G.adj x (q i) = true)
    (lo : G.ChromaticOnAtLeast S p) (base : {x // S x = true} → Fin p)
    (proper : ∀ u v, G.adj u.val v.val = true → base u ≠ base v)
    (miss : ∀ z, S z = false → (∀ i, G.adj z (q i) = true) →
      ∃ j, ∀ y, G.adj z y.val = true → j ≠ base y)
    (hchi : G.ChromaticAtLeast (r+p+k+1)) : G.IsTihanySplittable (r+p) (k+2) := by
  classical
  let W (x : Fin n) := decide (InImage q x ∨ S x = true)
  have qs (i) : W (q i) = true := decide_eq_true (Or.inl ⟨i,rfl⟩)
  have sw (x) (h : S x = true) : W x = true := decide_eq_true (Or.inr h)
  have lower : G.ChromaticOnAtLeast W (r+p) :=
    join_lower q cl S W qs sw inside lo
  have onCycle (x : {x // W x = true}) (out : ¬ InImage q x.val) : S x.val = true :=
    (of_decide_eq_true x.property).resolve_left out
  let paint (x : {x // W x = true}) : Fin (r+p) :=
    if h : InImage q x.val then h.choose.castAdd p
    else Fin.natAdd r (base ⟨x.val,onCycle x h⟩)
  have valid (x y) (e : G.adj x.val y.val = true) : paint x ≠ paint y := by
    intro eq
    have v := congrArg Fin.val eq
    by_cases a : InImage q x.val <;> by_cases b : InImage q y.val <;>
      simp only [paint,a,b,dite_true,dite_false,Fin.val_castAdd,Fin.val_natAdd] at v
    · have same := a.choose_spec.symm.trans ((congrArg q (Fin.ext v)).trans b.choose_spec)
      simp [same,G.loopless] at e
    · have := a.choose.isLt
      omega
    · have := b.choose.isLt
      omega
    · exact proper ⟨_,onCycle x a⟩ ⟨_,onCycle y b⟩ e (Fin.ext (by omega))
  have extend (z) (hz : W z = false) :
      ∃ j, ∀ y, G.adj z y.val = true → j ≠ paint y := by
    have outside : ¬ (InImage q z ∨ S z = true) := by simpa [W] using hz
    by_cases all : ∀ i, G.adj z (q i) = true
    · obtain ⟨j,hj⟩ := miss z (by cases hs : S z <;> simp_all) all
      refine ⟨Fin.natAdd r j,?_⟩
      intro y e eq
      have v := congrArg Fin.val eq
      by_cases a : InImage q y.val <;> simp only [paint,a,dite_true,dite_false,Fin.val_castAdd,Fin.val_natAdd] at v
      · have := a.choose.isLt
        omega
      · exact hj ⟨_,onCycle y a⟩ e
          (Fin.ext (by omega))
    · obtain ⟨i,absent⟩ := Classical.not_forall.mp all
      refine ⟨i.castAdd p,?_⟩
      intro y e eq
      have v := congrArg Fin.val eq
      by_cases a : InImage q y.val <;> simp only [paint,a,dite_true,dite_false,Fin.val_castAdd,Fin.val_natAdd] at v
      · exact absent (by rw [show i=a.choose from Fin.ext v,a.choose_spec]; exact e)
      · have := i.isLt
        omega
  refine ⟨W,lower,?_⟩
  intro c hc ⟨f,ok⟩
  have out : G.HasColoringOn (fun x => !W x) (k+1) :=
    ⟨fun x => (f x).castLE (by omega),fun x y e eq => ok x y e (Fin.ext (congrArg (Fin.val (n := k+1)) eq))⟩
  exact hchi _ (by omega) (reuse_palette paint valid extend out)

/-- With r clique vertices and a non-bipartite common neighborhood, a
    shortest odd cycle in that neighborhood gives an (r+3)-chromatic side. -/
theorem generalized_odd_wheel_split (G : FinGraph n) (q : Fin r → Fin n)
    (cl : CliqueMap G q) (free : ¬G.HasClique (r+3))
    (nonbip : ¬G.HasColoringOn (commonNeighborhood G q) 2)
    (hchi : G.ChromaticAtLeast (r+3+k+1)) : G.IsTihanySplittable (r+3) (k+2) := by
  classical
  let D := commonNeighborhood G q
  let H := masked G D
  have edge {x y} : H.adj x y = true ↔ D x = true ∧ D y = true ∧ G.adj x y = true := by
    simp [H,masked,and_assoc]
  have near {x} : D x = true ↔ ∀ i, G.adj x (q i) = true := by simp [D,commonNeighborhood]
  have tf : ¬H.HasClique 3 := by
    rintro ⟨f,_,hf⟩
    apply free (joined_clique cl (g := f) (fun i j ne => (edge.mp (hf i j ne)).2.2) ?_)
    intro i j
    let j' : Fin 3 := if j=0 then 1 else 0
    have ne : j ≠ j' := by by_cases e : j=0 <;> simp_all [j']
    exact near.mp (edge.mp (hf j j' ne)).1 i
  have nb : ¬ H.HasColoring 2 := by
    rintro ⟨c,ok⟩
    exact nonbip ⟨fun x => c x.val, fun x y e => ok _ _ (edge.mpr ⟨x.property,y.property,e⟩)⟩
  obtain ⟨S,lo,incident,base,proper,miss⟩ := odd_palette H tf nb
  have inside {x} (hx : S x = true) : D x = true := by
    obtain ⟨_,e⟩ := incident x hx
    exact (edge.mp e).1
  apply split_of_joined_palette G q cl S (fun _ h => near.mp (inside h))
    (fun c hc ⟨f,ok⟩ => lo c hc ⟨f,fun x y e => ok x y (edge.mp e).2.2⟩) base
    (fun u v e => proper u v (edge.mpr ⟨inside u.property,inside v.property,e⟩)) _ hchi
  intro z hz all
  obtain ⟨j,hj⟩ := miss z hz
  exact ⟨j,fun y e => hj y (edge.mpr ⟨near.mpr all,inside y.property,e⟩)⟩

theorem locally_bipartite_of_tihany_44_counterexample (G : FinGraph n)
    (hchi : G.ChromaticAtLeast 7) (cap : G.CliqueAtMost 6)
    (no : ¬G.IsTihanySplittable 4 4) (v : Fin n) : G.HasColoringOn (G.adj v) 2 := by
  classical
  apply Classical.byContradiction
  intro bad
  let q (_ : Fin 1) := v
  have same : commonNeighborhood G q = G.adj v := by
    funext x
    simp [commonNeighborhood,q,G.symm x v]
  exact no (generalized_odd_wheel_split (k := 2) G q (fun i j ne => False.elim (ne (Subsingleton.elim i j)))
    (fun four => no (tihany_44_withK4 n G hchi cap four)) (same ▸ bad) hchi)

/-- The center can reuse an antineighborhood color as it has no edges there. -/
theorem antineighborhood_44 (G : FinGraph n) (hchi : G.ChromaticAtLeast 7)
    (cap : G.CliqueAtMost 6) (no : ¬G.IsTihanySplittable 4 4) (v : Fin n) :
    G.ChromaticOnAtLeast (fun x => !G.adj v x && decide (x ≠ v)) 5 := by
  obtain ⟨a,ha⟩ := locally_bipartite_of_tihany_44_counterexample G hchi cap no v
  intro k hk ⟨b,hb⟩
  let c (x : Fin n) : Fin 6 := if h : G.adj v x = true then (a ⟨x,h⟩).castAdd 4
    else if e : x = v then 2 else
      ⟨2+(b ⟨x,by simp [h,e]⟩).val,by have := (b ⟨x,by simp [h,e]⟩).isLt; omega⟩
  apply hchi 6 (by decide)
  refine ⟨c,?_⟩
  intro x y edge eq
  have val := congrArg Fin.val eq
  by_cases hx : G.adj v x = true <;> by_cases hy : G.adj v y = true
  all_goals simp [c,hx,hy] at val
  · exact ha ⟨x,hx⟩ ⟨y,hy⟩ edge (Fin.ext val)
  · have := (a ⟨x,hx⟩).isLt
    split at val <;> simp at val <;> omega
  · have := (a ⟨y,hy⟩).isLt
    split at val <;> simp at val <;> omega
  · by_cases ex : x=v
    · exact hy (ex ▸ edge)
    by_cases ey : y=v
    · exact hx (ey ▸ (G.symm _ _ ▸ edge))
    simp only [ex,ey,dite_false] at val
    exact hb ⟨x,by simp [hx,ex]⟩ ⟨y,by simp [hy,ey]⟩ edge (Fin.ext (by omega))

theorem closed_neighborhood_44 (G : FinGraph n) (hchi : G.ChromaticAtLeast 7)
    (cap : G.CliqueAtMost 6) (no : ¬G.IsTihanySplittable 4 4) (v : Fin n) :
    G.HasColoringOn (fun x => G.adj v x || decide (x=v)) 3 := by
  obtain ⟨c,ok⟩ := locally_bipartite_of_tihany_44_counterexample G hchi cap no v
  let color (x : {x // (G.adj v x || decide (x=v)) = true}) : Fin 3 :=
    if h : G.adj v x.val = true then (c ⟨_,h⟩).castSucc else 2
  refine ⟨color,?_⟩
  intro x y e eq
  have val := congrArg Fin.val eq
  by_cases a : G.adj v x.val = true <;> by_cases b : G.adj v y.val = true <;>
    simp [color,a,b] at val
  · exact ok ⟨_,a⟩ ⟨_,b⟩ e (Fin.ext val)
  · have := (c ⟨_,a⟩).isLt; omega
  · have := (c ⟨_,b⟩).isLt; omega
  · have ex : x.val=v := by simpa [a] using x.property
    have ey : y.val=v := by simpa [b] using y.property
    simp [ex,ey,G.loopless] at e

theorem split_symm {s t : Nat} (split : G.IsTihanySplittable s t) : G.IsTihanySplittable t s := by
  obtain ⟨S,lo,hi⟩ := split
  exact ⟨fun x => !S x,hi,by simpa using lo⟩

/-- Switching the two parts rules out odd cycles in triangle links even
    in the five-clique branch, where edges in those links are possible. -/
theorem triangle_link_bipartite_36 (G : FinGraph n) (hchi : G.ChromaticAtLeast 8)
    (free : ¬G.HasClique 6) (no : ¬G.IsTihanySplittable 3 6) (q : Fin 3 → Fin n)
    (cl : CliqueMap G q) : G.HasColoringOn (commonNeighborhood G q) 2 := by
  apply Classical.byContradiction
  exact fun nb => no (split_symm (generalized_odd_wheel_split (k := 1) G q cl free nb hchi))

theorem edge_link_bipartite_25 (G : FinGraph n) (hchi : G.ChromaticAtLeast 6)
    (free : ¬G.HasClique 5) (no : ¬G.IsTihanySplittable 2 5) (q : Fin 2 → Fin n)
    (cl : CliqueMap G q) : G.HasColoringOn (commonNeighborhood G q) 2 := by
  apply Classical.byContradiction
  exact fun nb => no (split_symm (generalized_odd_wheel_split (k := 0) G q cl free nb hchi))

/-- If a vertex neighborhood needs exactly p colors, its closed
    neighborhood splits off at the threshold for (p+1,k+2). -/
theorem split_of_exact_neighborhood {p k} (G : FinGraph n) (v : Fin n)
    (hchi : G.ChromaticAtLeast (p+k+2)) (lo : G.ChromaticOnAtLeast (G.adj v) p)
    (upper : G.HasColoringOn (G.adj v) p) : G.IsTihanySplittable (p+1) (k+2) := by
  let W (x : Fin n) := G.adj v x || decide (x=v)
  let q (_ : Fin 1) := v
  have lower := join_lower q (G := G) (fun i j ne => False.elim (ne (Subsingleton.elim i j)))
    (G.adj v) W (fun _ => by simp [W,q]) (fun x h => by simp [W,h])
    (fun x hx _ => G.symm _ _ ▸ hx) lo
  refine ⟨W,by simpa [Nat.add_comm] using lower,?_⟩
  intro d hd ⟨b,hb⟩
  obtain ⟨a,ha⟩ := upper
  let col (x : Fin n) : Fin (p+(k+1)) := if h : G.adj v x = true then (a ⟨x,h⟩).castAdd (k+1)
    else Fin.natAdd p (if e : x=v then 0 else (b ⟨x,by simp [W,h,e]⟩).castLE (by omega))
  apply hchi (p+(k+1)) (by omega)
  refine ⟨col,?_⟩
  intro x y edge eq
  have val := congrArg Fin.val eq
  by_cases hx : G.adj v x = true <;> by_cases hy : G.adj v y = true
  all_goals simp [col,hx,hy] at val
  · exact ha ⟨_,hx⟩ ⟨_,hy⟩ edge (Fin.ext val)
  · have := (a ⟨_,hx⟩).isLt; omega
  · have := (a ⟨_,hy⟩).isLt; omega
  · by_cases ex : x=v
    · exact hy (ex ▸ edge)
    by_cases ey : y=v
    · exact hx (ey ▸ (G.symm _ _ ▸ edge))
    exact hb ⟨x,by simp [W,hx,ex]⟩ ⟨y,by simp [W,hy,ey]⟩ edge
      (Fin.ext (by simpa [ex,ey] using val))

end Tihany.Solution
