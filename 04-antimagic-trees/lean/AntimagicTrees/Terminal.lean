import AntimagicTrees.ExtendAtBranch

namespace AntimagicTrees

def hasLeafNeighbor {n} (T : FinTree n) (v : Fin n) :=
  ∃ l, T.deg l=1 ∧ T.adj v l=true

theorem adjacent_list_two {n} (T : FinTree n) (v x y : Fin n) (ne : x≠y) (deg : T.deg v=2)
    (ax : T.adj v x=true) (ay : T.adj v y=true) :
    ∀ u, T.adj v u=true → u=x ∨ u=y := by
  let ns := (List.finRange n).filter (T.adj v)
  have pm : [x,y].Perm ns := by
    apply perm_of_subset_length (by simp [ne]) _ (by change 2=T.deg v; exact deg.symm)
    intro w hw
    simp at hw
    apply List.mem_filter.mpr
    exact ⟨List.mem_finRange w,by rcases hw with rfl | rfl <;> assumption⟩
  intro u hu
  have := pm.mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_finRange u,hu⟩)
  simpa using this

theorem two_terminal_arms {n} (T : FinTree n) (r a b : Fin n) (ar : a≠r) (br : b≠r) (ab : a≠b)
    (pa : parent T r a=r) (pb : parent T r b=r)
    (size : (children T r r).length=2) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1) (la : hasLeafNeighbor T a) (lb : hasLeafNeighbor T b) : n≤5 := by
  have rr := degree_children T r r; simp [size] at rr
  have endInfo (u) (ur : u≠r) (pu : parent T r u=r) (single : (children T r u).length=1)
      (term : hasLeafNeighbor T u) : ∃ k, children T r u=[k] ∧ children T r k=[] := by
    obtain ⟨k,kdeg,adj⟩ := term
    have kr : k≠r := fun e => by rw [e] at kdeg; omega
    have pk : parent T r k=u := by rcases adjacent_orientation T r u k adj with h | h <;> grind
    have mem := (member_child ..).2 ⟨kr,pk⟩
    obtain ⟨z,eq⟩ := singleton_of_length _ single
    change k ∈ children T r u at mem
    rw [eq] at mem; simp at mem; subst z
    have kd := degree_children T r k
    simp [kr] at kd
    exact ⟨k,eq,List.length_eq_zero_iff.mp (by omega)⟩
  obtain ⟨x,cx,tx⟩ := endInfo a ar pa aa la
  obtain ⟨y,cy,ty⟩ := endInfo b br pb bb lb
  have root : [a,b].Perm (children T r r) := by
    apply perm_of_subset_length (by simp [ab]) _ (by simpa using size.symm)
    intro v hv
    simp at hv; apply (member_child ..).2; grind
  have member (v) : v ∈ [r,a,b,x,y] := by
    apply rooted_induction T r (P := fun z => z ∈ [r,a,b,x,y]) (by simp) _ v
    intro w u hw hu
    simp at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · have := root.mem_iff.mpr hu; simp at this ⊢; grind
    · simp [cx] at hu; simp [hu]
    · simp [cy] at hu; simp [hu]
    · simp [tx] at hu
    · simp [ty] at hu
  simpa using length_bound (List.nodup_finRange n) (fun v _ => member v)

theorem two_terminal_root_zero {q} (T : FinTree q) (r a b : Fin q)
    (odd : q%2=1) (smallRoot : (children T r r).length=2)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1) (other : ∀ v, v≠a → v≠b → (children T r v).length≠1)
    (nonadj : T.adj a b=false) (ta : hasLeafNeighbor T a) (tb : hasLeafNeighbor T b) : GracefulAt T r := by
  have solve (a b : Fin q) (ar : a≠r) (br : b≠r) (ab : a≠b)
      (aa : (children T r a).length=1) (bb : (children T r b).length=1)
      (ta : hasLeafNeighbor T a) (tb : hasLeafNeighbor T b) (sh : GadgetShape) (L : SitePlan T r a b sh) :
      GracefulAt T r := by
    apply install_swap_plan_at T r a b sh ar br ab odd L
    by_cases n : q=11
    · subst q
      by_cases bad : sh=.twoPairs
      · subst sh
        have pr : L.p≠r := by
          intro e
          have bound := two_terminal_arms T r a b ar br ab (L.parentA.trans e)
            (by simpa [e] using L.parentB) smallRoot aa bb ta tb
          omega
        let cap := fun v => reservedSlots a b L.p L.s L.h v .twoPairs
        let f := putBlocks [(a,[1]),(b,[1]),(L.p,[1,1])]
        have fLen v : (f v).length=cap v := by simp [f,cap,reservedSlots,widths,putBlocks]; grind
        have size := (putBlocks_perm [(a,[1]),(b,[1]),(L.p,[1,1])]).length_eq
        change ((List.finRange 11).flatMap f).length=4 at size
        rw [List.length_flatMap] at size; simp only [fLen] at size
        have bounds := capacity_accounting T r cap 2 size (fun v => (L.capacity v).1) (fun v => (L.capacity v).2)
        have free : 0<pairSlots ((children T r r).length-cap r) := by
          simp [pairSlots,smallRoot,cap,reservedSlots,widths,Ne.symm ar,Ne.symm br,Ne.symm pr]
        exact .inr (.inr (bounds.2.2 rfl rfl ⟨r,free⟩))
      · exact .inr (.inl bad)
    · exact .inl n
  obtain ⟨sh,hp⟩ := choose_swap_plan T r a b odd ar br ab aa bb other nonadj
  rcases hp with l | l
  · exact solve a b ar br ab aa bb ta tb sh (Classical.choice l)
  · exact solve b a br ar (Ne.symm ab) bb aa tb ta sh (Classical.choice l)

end AntimagicTrees
