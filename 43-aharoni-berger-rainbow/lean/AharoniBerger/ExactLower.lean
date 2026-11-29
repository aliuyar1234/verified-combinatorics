import AharoniBerger.Targets
import Std

namespace AharoniBerger.Solution

private def canFinish (F : MatchingFamily n m L R) (left : List (Fin L))
    (right : List (Fin R)) : List (Fin n) → Bool
  | [] => true
  | c :: cs => (List.finRange m).any fun i =>
    let e := F.edge c i
    !left.contains e.1 && !right.contains e.2 && canFinish F (e.1::left) (e.2::right) cs

private theorem canFinish_of_pick (F : MatchingFamily n m L R) {p : Fin n → Fin m}
    (hp : F.IsRainbowMatching p) {cs : List (Fin n)} (nd : cs.Nodup)
    (left : List (Fin L)) (right : List (Fin R))
    (free : ∀ c ∈ cs, (F.edge c (p c)).1 ∉ left ∧ (F.edge c (p c)).2 ∉ right) :
    canFinish F left right cs = true := by
  induction cs generalizing left right with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,hd⟩ := List.nodup_cons.mp nd
    obtain ⟨h₁,h₂⟩ := free c (.head _)
    apply List.any_eq_true.mpr
    refine ⟨p c, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨by simpa using h₁, by simpa using h₂⟩, ih hd _ _ ?_⟩
    intro d hm
    obtain ⟨u,v⟩ := hp d c (fun eq => hc (eq ▸ hm))
    obtain ⟨x,y⟩ := free d (.tail _ hm)
    exact ⟨fun h => (List.mem_cons.mp h).elim u x, fun h => (List.mem_cons.mp h).elim v y⟩

private theorem negative (F : MatchingFamily n m L R) (simple : F.IsSimple)
    (h : canFinish F [] [] (List.finRange n) = false) : ¬ AharoniBergerSimpleAt n m := by
  intro hpos
  obtain ⟨p,hp⟩ := hpos _ _ F simple
  have ht := canFinish_of_pick F hp (List.nodup_finRange n) [] [] (by simp)
  simp [h] at ht

private def board (f : Fin n → Fin m → Fin R)
    (hinj : ∀ c i j, i ≠ j → f c i ≠ f c j) : MatchingFamily n m m R where
  edge := fun c i => (i, f c i)
  left_inj := fun _ _ _ h => h
  right_inj := hinj

private def shifts (n m : Nat) (hpos : 0 < n) (hm : m ≤ n) : MatchingFamily n m m n :=
  board (fun c i => ⟨(c.val+i.val)%n, Nat.mod_lt _ hpos⟩) (by
    intro c i j hn h
    apply hn
    have he := congrArg Fin.val h
    apply Fin.ext
    simp only at he
    have hi := i.isLt
    have hj := j.isLt
    have hc := c.isLt
    by_cases hci : c.val+i.val < n <;> by_cases hcj : c.val+j.val < n
    all_goals first | rw [Nat.mod_eq_of_lt hci] at he | rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hci), Nat.mod_eq_of_lt (by omega)] at he
    all_goals first | rw [Nat.mod_eq_of_lt hcj] at he | rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hcj), Nat.mod_eq_of_lt (by omega)] at he
    all_goals omega)

private def fiveTable (c i : Fin 5) : Fin 6 :=
  ([[4,1,2,3,0], [3,2,0,5,4], [1,0,3,4,5], [2,4,5,1,3], [0,5,4,2,1]] :
    List (List (Fin 6)))[c.val]![i.val]!

private def badFive := board fiveTable (by decide)

/-- The two color classes of an alternating four-cycle. -/
theorem simple_two_lower : ¬ AharoniBergerSimpleAt 2 2 :=
  negative (shifts 2 2 (by decide) (by decide)) (by unfold MatchingFamily.IsSimple; decide) (by decide)

/-- Simple size-three threshold at three colours is sharp. -/
theorem simple_three_lower : ¬ AharoniBergerSimpleAt 3 2 :=
  negative (shifts 3 2 (by decide) (by decide)) (by unfold MatchingFamily.IsSimple; decide) (by decide)

/-- The cyclic Latin square of order four. -/
theorem simple_four_lower : ¬ AharoniBergerSimpleAt 4 4 :=
  negative (shifts 4 4 (by decide) (by decide)) (by unfold MatchingFamily.IsSimple; decide) (by decide)

/-- A simple obstruction on five left vertices and six right vertices. -/
theorem simple_five_lower : ¬ AharoniBergerSimpleAt 5 5 :=
  negative badFive (by unfold MatchingFamily.IsSimple; decide) (by decide)

/-- The cyclic Latin square of order six. -/
theorem simple_six_lower : ¬ AharoniBergerSimpleAt 6 6 :=
  negative (shifts 6 6 (by decide) (by decide)) (by unfold MatchingFamily.IsSimple; decide) (by decide)

end AharoniBerger.Solution
