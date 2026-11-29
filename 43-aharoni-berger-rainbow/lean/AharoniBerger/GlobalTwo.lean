import AharoniBerger.Global

namespace AharoniBerger.TwoPatterns

private def skip {k : Nat} (hole : Fin (k+1)) (x : Fin k) : Fin (k+1) :=
  ⟨if x.val < hole.val then x.val else x.val+1, by split <;> omega⟩

private theorem skip_inj (hole : Fin (k+1)) : Function.Injective (skip hole) := by
  intro x y he
  apply Fin.ext
  have h := congrArg Fin.val he
  simp only [skip] at h
  split at h <;> split at h <;> omega

private theorem skip_misses (hole : Fin (k+1)) (x : Fin k) : hole ≠ skip hole x := by
  intro he
  have h := congrArg Fin.val he
  simp only [skip] at h
  split at h <;> omega

structure Edges (α β : Type) (m : Nat) where
  left : Fin m → α
  right : Fin m → β
  left_inj : Function.Injective left
  right_inj : Function.Injective right

private def remove (e : Edges α β (m+1)) (hole : Fin (m+1)) : Edges α β m where
  left := fun i => e.left (skip hole i)
  right := fun i => e.right (skip hole i)
  left_inj := fun _ _ h => skip_inj hole (e.left_inj h)
  right_inj := fun _ _ h => skip_inj hole (e.right_inj h)

/-- The two injections select distinct edges inside each source pattern. The
last field says their images are mutually disjoint on both vertex sides. -/
structure Selection (r : Edges α β m) (b : Edges α β k) (p q : Nat) where
  red : Fin p → Fin m
  blue : Fin q → Fin k
  red_inj : Function.Injective red
  blue_inj : Function.Injective blue
  disjoint : ∀ i j, r.left (red i) ≠ b.left (blue j) ∧ r.right (red i) ≠ b.right (blue j)

/-- With one extra red edge, any prescribed split of the total size can be
realized. Choose a red edge with its left endpoint outside the whole blue
matching; it costs at most one blue edge on the right. -/
theorem quotas (p q : Nat) (r : Edges α β (q+p+1)) (b : Edges α β (q+p)) :
    Nonempty (Selection r b p q) := by
  induction p with
  | zero =>
    exact ⟨⟨Fin.elim0, id, fun x => x.elim0, fun _ _ h => h, fun x => x.elim0⟩⟩
  | succ p ih =>
    classical
    obtain ⟨x,hx⟩ := Helpers.exists_avoiding (m := q+p+2) (k := q+p+1) (by omega)
      (fun i j => r.left i = b.left j) (fun _ _ _ ha hb => r.left_inj (ha.trans hb.symm))
    have removeBlue : ∃ y : Fin (q+p+1), ∀ j, r.right x ≠ b.right (skip y j) := by
      by_cases collide : ∃ y, r.right x = b.right y
      · obtain ⟨y,hy⟩ := collide
        exact ⟨y, fun j he => skip_misses y j (b.right_inj (hy.symm.trans he))⟩
      · exact ⟨0, fun _ he => collide ⟨_, he⟩⟩
    obtain ⟨y,hy⟩ := removeBlue
    obtain ⟨sel⟩ := ih (remove r x) (remove b y)
    refine ⟨⟨Fin.cases x (fun i => skip x (sel.red i)), fun j => skip y (sel.blue j),
      ?_, fun _ _ he => sel.blue_inj (skip_inj y he), ?_⟩⟩
    · intro i j he
      induction i using Fin.cases <;> induction j using Fin.cases
      · rfl
      · exact False.elim (skip_misses x _ he)
      · exact False.elim (skip_misses x _ he.symm)
      · exact congrArg Fin.succ (sel.red_inj (skip_inj x he))
    · intro i j
      induction i using Fin.cases with
      | zero => exact ⟨hx _, hy _⟩
      | succ i => exact sel.disjoint i j

end AharoniBerger.TwoPatterns

namespace AharoniBerger.TwoPatterns

def edge (e : Edges α β m) (i : Fin m) : α × β := (e.left i, e.right i)

/-- The color contains every edge in the pattern, in any order. -/
def Contains (F : MatchingFamily n m L R) (c : Fin n)
    (e : Edges (Fin L) (Fin R) k) : Prop := ∀ i, ∃ j, F.edge c j = edge e i

private theorem equalQuotas (p q n : Nat) (sum : q+p = n) (r b : Edges α β (n+1)) :
    Nonempty (Selection r b p q) := by
  subst n
  let b' : Edges α β (q+p) := {
    left := fun j => b.left j.castSucc, right := fun j => b.right j.castSucc,
    left_inj := fun _ _ h => Fin.ext (congrArg (fun z : Fin (q+p+1) => z.val) (b.left_inj h)),
    right_inj := fun _ _ h => Fin.ext (congrArg (fun z : Fin (q+p+1) => z.val) (b.right_inj h)) }
  obtain ⟨s⟩ := quotas p q r b'
  exact ⟨⟨s.red, fun i => (s.blue i).castSucc, s.red_inj,
    fun _ _ h => s.blue_inj (Fin.ext (congrArg (fun z : Fin (q+p+1) => z.val) h)), s.disjoint⟩⟩

private theorem split_lengths (xs : List α) (f : α → Bool) :
    (xs.filter (fun x => !(f x))).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

private def rank {xs : List (Fin n)} (c : Fin n) (hc : c ∈ xs) : Fin xs.length :=
  ⟨xs.idxOf c, List.idxOf_lt_length_of_mem hc⟩

private theorem rank_inj {xs : List (Fin n)} {c d : Fin n} {hc : c ∈ xs} {hd : d ∈ xs}
    (eq : rank c hc = rank d hd) : c = d := by
  have h := congrArg xs.get eq
  exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)).symm.trans
    (h.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hd)))

end AharoniBerger.TwoPatterns

namespace AharoniBerger.Solution
open TwoPatterns

/-- The conjectured bound holds at every order when at most two distinct
matching patterns occur, allowing arbitrary repetitions and edge reindexings. -/
theorem ab_two_patterns (F : MatchingFamily n m L R) (r b : Edges (Fin L) (Fin R) (n+1))
    (hF : ∀ c, Contains F c r ∨ Contains F c b) : F.HasRainbowMatching := by
  classical
  let useR := fun c => decide (Contains F c r)
  let rs := (List.finRange n).filter useR
  let bs := (List.finRange n).filter (fun c => !(useR c))
  have sum : bs.length + rs.length = n := by
    simpa [rs,bs] using split_lengths (List.finRange n) useR
  obtain ⟨s⟩ := equalQuotas rs.length bs.length n sum r b
  have inR (c : Fin n) (h : Contains F c r) : c ∈ rs := by
    simp [rs,useR,h,List.mem_finRange]
  have inB (c : Fin n) (h : ¬ Contains F c r) : c ∈ bs := by
    simp [bs,useR,h,List.mem_finRange]
  let desired (c : Fin n) := if h : Contains F c r then edge r (s.red (rank c (inR c h)))
    else edge b (s.blue (rank c (inB c h)))
  have realizable (c : Fin n) : ∃ i, F.edge c i = desired c := by
    dsimp only [desired]
    split <;> rename_i hc
    · exact hc _
    · exact ((hF c).resolve_left hc) _
  refine ⟨fun c => (realizable c).choose, ?_⟩
  intro c d hcd
  rw [(realizable c).choose_spec, (realizable d).choose_spec]
  dsimp only [desired]
  split <;> rename_i hc <;> split <;> rename_i hd
  · exact ⟨fun h => hcd (rank_inj (s.red_inj (r.left_inj h))),
      fun h => hcd (rank_inj (s.red_inj (r.right_inj h)))⟩
  · exact s.disjoint _ _
  · exact ⟨(s.disjoint _ _).1.symm, (s.disjoint _ _).2.symm⟩
  · exact ⟨fun h => hcd (rank_inj (s.blue_inj (b.left_inj h))),
      fun h => hcd (rank_inj (s.blue_inj (b.right_inj h)))⟩

end AharoniBerger.Solution
