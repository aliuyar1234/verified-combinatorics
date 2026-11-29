import AntimagicTrees.FourChain
import AntimagicTrees.FourAtCenter

namespace AntimagicTrees

/-- In odd order an even number of degree-two sites cannot account for
all even-degree vertices. -/
theorem even_branch_of_four {q} (T : FinTree q) (odd : q%2=1) (count : T.deg2Count=4) :
    ∃ r, 4≤T.deg r ∧ T.deg r%2=0 := by
  obtain ⟨a,b,c,d,_,names⟩ := four_names T count
  have pos v : 0<T.deg v := by
    by_cases va : v=a
    · subst v; rw [(names a).2 (by simp)]; decide
    · have de := degree_children T a v; simp [va] at de; omega
  apply Classical.byContradiction
  intro no
  have non v (hv : T.deg v≠2) : T.deg v%2=1 := by
    have := pos v
    by_cases zero : T.deg v%2=0
    · exact False.elim (no ⟨v,by omega,zero⟩)
    · omega
  have parity (xs : List (Fin q)) :
      ((xs.map T.deg).sum+(xs.filter fun v => T.deg v==2).length)%2=xs.length%2 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases dx : T.deg x=2
      · simp [dx] <;> omega
      · have := non x dx; simp [dx]; omega
  have eq := parity (List.finRange q)
  have sum := degree_sum T a
  change ((List.finRange q).map T.deg).sum=2*(q-1) at sum
  change (((List.finRange q).map T.deg).sum+T.deg2Count)%2=(List.finRange q).length%2 at eq
  simp only [List.length_finRange] at eq
  omega

private theorem chain_forward {q} (T : FinTree q) (r u v w : Fin q)
    (uw : u≠w) (pv : parent T r v=u) (e : T.adj v w=true) : parent T r w=v := by
  rcases adjacent_orientation T r v w e with h | h
  · exact False.elim (uw (pv.symm.trans h.1))
  · exact h.1

private theorem chain_children {q} (T : FinTree q) (r a b c d : Fin q)
    (dr : 4≤T.deg r) (names : ∀ v, T.deg v=2 ↔ v∈[a,b,c,d]) :
    ∀ v, (children T r v).length=1 ↔ v∈[a,b,c,d] := by
  intro v
  have de := degree_children T r v
  rw [←names]
  by_cases vr : v=r
  · subst v; simp at de; omega
  · simp [vr] at de; omega

private theorem ordered_chain_case {q} (T : FinTree q) (r a b c d : Fin q) (odd : q%2=1)
    (nd : [r,a,b,c,d].Nodup) (dr : 4≤T.deg r ∧ T.deg r%2=0)
    (names : ∀ v, T.deg v=2 ↔ v∈[a,b,c,d])
    (pb : parent T r b=a) (pc : parent T r c=b) (pd : parent T r d=c)
    (ab : T.adj a b=true) (bc : T.adj b c=true) (cd : T.adj c d=true) :
    IsEdgeGraceful T := by
  let p := parent T r a
  have sep := nd; simp at sep
  have tap := parent_spec T r a (by grind)
  have adjP : T.adj p a=true := tap.1
  have lt := tap.2
  have lb := (parent_spec T r b (by grind)).2
  have lc := (parent_spec T r c (by grind)).2
  have ld := (parent_spec T r d (by grind)).2
  change depth T r p<depth T r a at lt
  rw [pb] at lb; rw [pc] at lc; rw [pd] at ld
  have outside : p∉[a,b,c,d] := by simp; grind
  have arity := chain_children T r a b c d dr.1 names
  have positive := List.length_pos_of_mem ((member_child T r p a).2 ⟨by grind,rfl⟩)
  have rp := degree_children T r r; simp at rp
  by_cases three : (children T r p).length=3
  · have pr : p≠r := by intro he; rw [he] at three; omega
    have dp := degree_children T r p; simp [three,pr] at dp
    have nd' : [p,a,b,c,d].Nodup := by simp at outside ⊢; grind
    have pa' := parent_of_root_neighbor T p a (by simp at outside; grind) adjP
    have pb' := chain_forward T p p a b (by simp at outside; grind) pa' ab
    have pc' := chain_forward T p a b c (by grind) pb' bc
    have pd' := chain_forward T p b c d (by grind) pc' cd
    have pp := degree_children T p p; simp [dp] at pp
    exact (four_chain_even_branch T p p a b c d odd nd' outside pa' pb' pc' pd'
      (chain_children T p a b c d (by omega) names) (by omega) (by omega)).edgeGraceful
  · have cp : (children T r p).length≠1 := fun e => outside ((arity p).1 e)
    exact (four_chain_even_branch T r p a b c d odd nd outside rfl pb pc pd arity
      (by omega) (by omega)).edgeGraceful

/-- All odd-order trees whose four degree-two vertices form a path. -/
theorem odd_four_induced_chain {q} (T : FinTree q) (odd : q%2=1) (count : T.deg2Count=4)
    (a b c d : Fin q) (distinct : [a,b,c,d].Nodup)
    (names : ∀ v, T.deg v=2 ↔ v∈[a,b,c,d])
    (ab : T.adj a b=true) (bc : T.adj b c=true) (cd : T.adj c d=true) : IsEdgeGraceful T := by
  obtain ⟨r,dr⟩ := even_branch_of_four T odd count
  have out : r∉[a,b,c,d] := by intro hr; have := (names r).2 hr; omega
  have nd := List.nodup_cons.mpr ⟨out,distinct⟩
  have hn := nd; simp at hn
  have arity := chain_children T r a b c d dr.1 names
  rcases adjacent_orientation T r b c bc with cb | bc'
  · have pA := chain_forward T r c b a (by grind) cb.1 ((T.symm b a).trans ab)
    have pC : parent T r c=d := by
      rcases adjacent_orientation T r c d cd with e | e
      · exact e.1
      obtain ⟨w,hw⟩ := singleton_of_length _ ((arity c).2 (by simp))
      have one := (member_child T r c b).2 ⟨by grind,cb.1⟩
      have two := (member_child T r c d).2 ⟨by grind,e.1⟩
      rw [hw] at one two; simp at one two; grind
    exact ordered_chain_case T r d c b a odd (by simp; grind) dr
      (fun v => by rw [names]; simp; grind) pC cb.1 pA
      ((T.symm d c).trans cd) ((T.symm c b).trans bc) ((T.symm b a).trans ab)
  · have pD := chain_forward T r b c d (by grind) bc'.1 cd
    have pB : parent T r b=a := by
      rcases adjacent_orientation T r a b ab with e | e
      · obtain ⟨w,hw⟩ := singleton_of_length _ ((arity b).2 (by simp))
        have one := (member_child T r b a).2 ⟨by grind,e.1⟩
        have two := (member_child T r b c).2 ⟨by grind,bc'.1⟩
        rw [hw] at one two; simp at one two; grind
      · exact e.1
    exact ordered_chain_case T r a b c d odd nd dr names pB bc'.1 pD ab bc cd

end AntimagicTrees
