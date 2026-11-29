import AntimagicTrees.FourLowRows

namespace AntimagicTrees

private def compositions : Nat → Nat → List (List Nat)
  | 0, n => if n=0 then [[]] else []
  | fuel+1, n => if n=0 then [[]] else (List.range n).flatMap fun i =>
      (compositions fuel (n-(i+1))).map ((i+1)::·)

private theorem sum_pos {xs : List Nat} (ne : xs≠[]) (pos : ∀ i∈xs, 0<i) :
    0<xs.sum := by
  cases xs with
  | nil => contradiction
  | cons i is => simpa only [List.sum_cons] using
      Nat.add_pos_left (pos i (by simp)) is.sum

private theorem mem_compositions {xs : List Nat} {fuel : Nat}
    (len : xs.length≤fuel) (pos : ∀ i∈xs, 0<i) : xs∈compositions fuel xs.sum := by
  induction fuel generalizing xs with
  | zero =>
    have eq : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [eq,compositions]
  | succ k ih =>
    cases xs with
    | nil => simp [compositions]
    | cons a tail =>
      have ap := pos a (by simp)
      have diff : (a+tail.sum)-(a-1+1)=tail.sum := by omega
      have nonzero : a+tail.sum≠0 := by omega
      have smaller : a-1<a+tail.sum := by omega
      have tailmem := ih (xs:=tail) (by simpa using len) (fun i hi => pos _ (by simp [hi]))
      simp only [List.sum_cons,compositions,nonzero,↓reduceIte]
      refine List.mem_flatMap.mpr ⟨a-1,List.mem_range.mpr smaller,?_⟩
      rw [diff]
      exact List.mem_map.mpr ⟨tail,tailmem,congrArg (·::tail) (by omega)⟩

private def twoAssignments : List Nat → List FourGroups
  | [] => [[]]
  | n::ns => (compositions 2 n).flatMap fun ls => (twoAssignments ns).map ((ls,2)::·)

private theorem two_mem {gs : FourGroups} (all : ∀ g∈gs, FourGroupBounds g ∧ g.2=2) :
    gs∈twoAssignments (gs.map fun g => g.1.sum) := by
  induction gs with
  | nil => simp [twoAssignments]
  | cons g gs ih =>
    obtain ⟨⟨_,_,pos,_,cap,_⟩,eq⟩ := all g (by simp)
    have member := mem_compositions (xs:=g.1) (fuel:=2) (by omega) pos
    apply List.mem_flatMap.mpr
    refine ⟨_,member,List.mem_map.mpr ⟨gs,ih (fun h hm => all h (by simp [hm])),?_⟩⟩
    cases g with | mk ls w => simp_all

theorem four_catalog_or_low (gs : FourGroups) (num : gs.length≤4)
    (total : (gs.map fun g => g.1.sum).sum=4) (bounds : ∀ g∈gs, FourGroupBounds g) :
    CanonicalFourGroups gs∈fourProfileTable.map Prod.fst ∨ CanonicalFourGroups gs∈fourLowKeys := by
  by_cases high : ∃ g∈gs, 3≤g.2
  · exact .inl (four_profile_member gs num total bounds high)
  have all g (hg : g∈gs) : FourGroupBounds g ∧ g.2=2 := by
    have h := bounds _ hg
    have no : ¬3≤g.2 := fun d => high ⟨g,hg,d⟩
    exact ⟨h,by have := h.2.2.2.1; omega⟩
  have sizes := mem_compositions (xs:=gs.map fun g => g.1.sum) (fuel:=4) (by simpa using num)
    (by intro x hx; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
        exact sum_pos (bounds g hg).1 (bounds g hg).2.2.1)
  rw [total] at sizes
  have small : ∀ gs∈(compositions 4 4).flatMap twoAssignments, CanonicalFourGroups gs∈fourLowKeys := by
    decide +kernel
  exact .inr (small _ (List.mem_flatMap.mpr ⟨_,sizes,two_mem all⟩))

end AntimagicTrees
