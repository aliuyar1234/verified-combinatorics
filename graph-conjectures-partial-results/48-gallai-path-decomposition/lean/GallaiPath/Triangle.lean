import GallaiPath.Defs

namespace GallaiPath.Solution

/-- Sum a weight over the consecutive steps of a vertex list. -/
def stepSum {α : Type} (w : α → α → Nat) : List α → Nat
  | [] | [_] => 0
  | a :: b :: r => w a b + stepSum w (b :: r)

theorem stepSum_cut {α : Type} (w : α → α → Nat) (l : List α) (a : α) (r : List α) :
    stepSum w (l ++ a :: r) = stepSum w (l ++ [a]) + stepSum w (a :: r) := by
  induction l with
  | nil => simp [stepSum]
  | cons x l ih =>
    cases l with
    | nil => simp [stepSum]
    | cons y l => simpa [stepSum, Nat.add_assoc] using congrArg (w x y + ·) ih

private theorem reverseSum {α : Type} {w : α → α → Nat} (hs : ∀ a b, w a b = w b a)
    (l : List α) : stepSum w l.reverse = stepSum w l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at ih ⊢
      rw [stepSum_cut, ih, stepSum, stepSum, stepSum, hs y x]
      omega

/-- A local replacement works for arbitrary symmetric edge weights. Indicators then
    recover the multiplicity of every undirected edge. -/
def SplitsTriangle {α : Type} (p : List α) (a b c : α) : Prop :=
  ∃ u v : List α, u.Nodup ∧ v.Nodup ∧ ∀ w : α → α → Nat,
    (∀ x y, w x y = w y x) →
    stepSum w u + stepSum w v = stepSum w p + w a b + w b c + w c a

/-- A path-end rotation at x replaces the incident edge zx by yx.
    The path that used to start at y now starts at z. -/
theorem path_pivot_exchange {α : Type} {y z x : α} {l r : List α}
    (simple : (y :: (l ++ z :: x :: r)).Nodup) :
    (z :: (l.reverse ++ y :: x :: r)).Nodup ∧
    ∀ w : α → α → Nat, (∀ a b, w a b = w b a) →
      stepSum w (z :: (l.reverse ++ y :: x :: r)) + w z x =
      stepSum w (y :: (l ++ z :: x :: r)) + w y x := by
  constructor
  · simp_all [List.nodup_cons,List.nodup_append] <;> grind
  · intro w hs
    have before := stepSum_cut w (y :: l) z (x :: r)
    have after := stepSum_cut w (z :: l.reverse) y (x :: r)
    have rev := reverseSum hs (y :: (l ++ [z]))
    simp at rev
    simp only [List.cons_append,stepSum] at before after
    omega

private theorem splitsOne {α : Type} {l r : List α} {a b c : α}
    (hd : (l ++ a :: r).Nodup) (freshB : b ∉ l ++ a :: r)
    (freshC : c ∉ l ++ a :: r) (bc : b ≠ c) :
    SplitsTriangle (l ++ a :: r) a b c := by
  refine ⟨l ++ [a,b,c], c :: a :: r, ?_, ?_, ?_⟩
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · intro w hs
    rw [stepSum_cut w l a [b,c], stepSum_cut w l a r]
    simp [stepSum]
    omega

private theorem splitsTwo {α : Type} {l m r : List α} {a b c : α}
    (hd : (l ++ a :: (m ++ b :: r)).Nodup) (fresh : c ∉ l ++ a :: (m ++ b :: r)) :
    SplitsTriangle (l ++ a :: (m ++ b :: r)) a b c := by
  refine ⟨l ++ a :: (m ++ [b,c]), c :: a :: b :: r, ?_, ?_, ?_⟩
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · intro w hs
    rw [stepSum_cut w l a, stepSum_cut w l a (m ++ b :: r)]
    have cutMid (s : List α) := stepSum_cut w (a :: m) b s
    simp only [List.cons_append] at cutMid
    rw [cutMid [c], cutMid r]
    simp [stepSum]
    omega

private theorem splitsThree {α : Type} {l m s r : List α} {a b c t : α}
    (hd : (l ++ a :: (m ++ b :: t :: (s ++ c :: r))).Nodup) :
    SplitsTriangle (l ++ a :: (m ++ b :: t :: (s ++ c :: r))) a b c := by
  refine ⟨l ++ a :: (m ++ b :: c :: (s.reverse ++ [t])), t :: b :: a :: c :: r, ?_, ?_, ?_⟩
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · simp_all [List.nodup_append, List.nodup_cons] <;> grind
  · intro w hs
    have rev := reverseSum hs (t :: (s ++ [c]))
    simp at rev
    have mid (z : List α) := stepSum_cut w (a :: m) b z
    have lastCut := stepSum_cut w (t :: s) c r
    simp only [List.cons_append] at mid lastCut
    rw [stepSum_cut w l a, stepSum_cut w l a (m ++ b :: t :: (s ++ c :: r)), mid (c :: (s.reverse ++ [t])), mid (t :: (s ++ c :: r))]
    simp only [stepSum] at *
    rw [lastCut]
    have e₁ := hs t b
    have e₂ := hs b a
    have e₃ := hs a c
    omega

private theorem firstHit {α : Type} {test : α → Prop} {p : List α}
    (hit : ∃ x ∈ p, test x) :
    ∃ l x r, p = l ++ x :: r ∧ test x ∧ ∀ y ∈ l, ¬test y := by
  classical
  induction p with
  | nil => simp at hit
  | cons h p ih =>
    by_cases hh : test h
    · exact ⟨[],h,p,rfl,hh,by simp⟩
    have ⟨l,x,r,e,hx,hl⟩ := ih (by grind)
    exact ⟨h :: l,x,r,by simp [e],hx,by grind⟩

private theorem rotate {α : Type} {a b c : α} {p : List α}
    (h : SplitsTriangle p b c a) : SplitsTriangle p a b c := by
  obtain ⟨u,v,hu,hv,hw⟩ := h
  exact ⟨u,v,hu,hv,fun w hs => by have := hw w hs; omega⟩

private theorem swapLast {α : Type} {a b c : α} {p : List α}
    (h : SplitsTriangle p a c b) : SplitsTriangle p a b c := by
  obtain ⟨u,v,hu,hv,hw⟩ := h
  refine ⟨u,v,hu,hv,fun w hs => ?_⟩
  rw [hw w hs, hs a c, hs c b, hs b a]
  omega

private theorem afterTwo {α : Type} {a b c : α} {l m r : List α}
    (hd : (l ++ a :: (m ++ b :: r)).Nodup)
    (fresh : c ∉ l ++ a :: (m ++ [b]))
    (gap : ∀ tail, r ≠ c :: tail) :
    SplitsTriangle (l ++ a :: (m ++ b :: r)) a b c := by
  by_cases hc : c ∈ r
  · obtain ⟨s,t,eq⟩ := List.mem_iff_append.mp hc
    cases s with
    | nil => exact False.elim (gap t eq)
    | cons x s => subst r; exact splitsThree hd
  · exact splitsTwo hd (by simpa using (show c ∉ l ∧ c ≠ a ∧ c ∉ m ∧ c ≠ b ∧ c ∉ r by
                             simpa [hc] using fresh))

private theorem afterOne {α : Type} {a b c : α} {l r : List α}
    (hd : (l ++ a :: r).Nodup) (hb : b ∉ l ++ [a]) (hc : c ∉ l ++ [a])
    (bc : b ≠ c)
    (gap : ∀ s x y t, r = s ++ x :: y :: t → (x = b ∨ x = c) → (y = b ∨ y = c) → False) :
    SplitsTriangle (l ++ a :: r) a b c := by
  by_cases hit : ∃ x ∈ r, x = b ∨ x = c
  · obtain ⟨m,x,t,rfl,hx,hm⟩ := firstHit hit
    rcases hx with rfl | rfl
    · apply afterTwo hd
      · simp_all
        grind
      · intro tail eq
        exact gap m _ _ tail (by rw [eq]) (Or.inl rfl) (Or.inr rfl)
    · apply swapLast
      apply afterTwo hd
      · simp_all
        grind
      · intro tail eq
        exact gap m _ _ tail (by rw [eq]) (Or.inr rfl) (Or.inl rfl)
  · apply splitsOne hd _ _ bc <;> simp_all <;> grind

/-- A simple path meeting an edge-disjoint triangle can absorb it at a cost
    of one additional path. The input list may meet one, two, or three corners. -/
theorem path_triangle_split {α : Type} {p : List α} {a b c : α}
    (hd : p.Nodup) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (hit : ∃ x ∈ p, x ∈ [a,b,c])
    (disjoint : ∀ l x y r, p = l ++ x :: y :: r → x ∈ [a,b,c] → y ∈ [a,b,c] → False) :
    SplitsTriangle p a b c := by
  obtain ⟨l,x,r,rfl,hx,hl⟩ := firstHit hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hl disjoint
  rcases hx with rfl | rfl | rfl
  all_goals
    first | apply afterOne hd _ _ bc | apply rotate (afterOne hd _ _ ca _) |
      apply rotate (rotate (afterOne hd _ _ ab _))
  all_goals first
    | solve | simp_all <;> grind
    | intro s x y t eq hx hy
      exact disjoint (l ++ [_] ++ s) x y t (by simp [List.append_assoc, eq])
        (by grind) (by grind)

end GallaiPath.Solution
