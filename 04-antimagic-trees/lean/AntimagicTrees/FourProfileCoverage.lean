import AntimagicTrees.FourProfileRows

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

private def choices (size : Nat) : List (List Nat × Nat) :=
  (compositions 4 size).flatMap fun lengths =>
    ((List.range (lengths.length+4)).filter fun w => decide (2≤w ∧ lengths.length≤w)).map
      fun w => (lengths,w)

private def assignments : List Nat → List FourGroups
  | [] => [[]]
  | n::ns => (choices n).flatMap fun h => (assignments ns).map (h::·)

private def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y::insertBy le x ys

private def lengthsBefore : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => if x=y then lengthsBefore xs ys else decide (x<y)

def CanonicalFourGroups (groups : FourGroups) : FourGroups :=
  let sorted := groups.map fun g => (g.1.foldr (insertBy (fun a b => decide (a≤b))) [],g.2)
  sorted.foldr (insertBy fun a b =>
    if a.1=b.1 then decide (a.2≤b.2) else lengthsBefore a.1 b.1) []

def FourGroupBounds (g : List Nat × Nat) : Prop :=
  g.1≠[] ∧ g.1.length≤4 ∧ (∀ k∈g.1, 0<k) ∧ 2≤g.2 ∧ g.1.length≤g.2 ∧ g.2≤g.1.length+3

private theorem mem_assignments {gs : FourGroups} (bounds : ∀ g∈gs, FourGroupBounds g) :
    gs∈assignments (gs.map fun g => g.1.sum) := by
  induction gs with
  | nil => simp [assignments]
  | cons g gs ih =>
    obtain ⟨_,len,pos,regular,lo,hi⟩ := bounds g (by simp)
    have mem : g∈choices g.1.sum := List.mem_flatMap.mpr ⟨g.1,mem_compositions len pos,
      List.mem_map.mpr ⟨g.2,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨regular,lo⟩⟩,rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨g,mem,List.mem_map.mpr ⟨gs,ih (fun h hh => bounds _ (by simp [hh])),rfl⟩⟩

private def candidates := ((compositions 4 4).flatMap assignments).filter
  fun gs => gs.any fun g => decide (3≤g.2)

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The checked rows exhaust every grouping of four sites into chains
and regular parents with normalized widths, in arbitrary input order. -/
theorem four_profile_member (gs : FourGroups) (num : gs.length≤4)
    (total : (gs.map fun g => g.1.sum).sum=4) (bounds : ∀ g∈gs, FourGroupBounds g)
    (branch : ∃ g∈gs, 3≤g.2) :
    CanonicalFourGroups gs∈fourProfileTable.map Prod.fst := by
  have sizes := mem_compositions (xs:=gs.map fun g => g.1.sum) (fuel:=4) (by simpa using num)
    (by intro s hs; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hs
        exact sum_pos (bounds _ hg).1 (bounds _ hg).2.2.1)
  rw [total] at sizes
  have member : gs∈candidates := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨_,sizes,mem_assignments bounds⟩,by simpa using branch⟩
  have checked : ∀ p∈candidates, CanonicalFourGroups p∈fourProfileTable.map Prod.fst := by
    decide +kernel
  exact checked gs member

theorem four_profile_coverage (gs : FourGroups) (num : gs.length≤4)
    (total : (gs.map fun g => g.1.sum).sum=4) (bounds : ∀ g∈gs, FourGroupBounds g)
    (branch : ∃ g∈gs, 3≤g.2) :
    ∃ a b, FitsFourProfile (CanonicalFourGroups gs) 2 a ∧ FitsFourProfile (CanonicalFourGroups gs) 3 b := by
  obtain ⟨⟨_,a,b⟩,row,eq⟩ := List.mem_map.mp (four_profile_member gs num total bounds branch)
  exact ⟨a,b,eq ▸ fourProfileTable_checked _ row⟩

end AntimagicTrees
