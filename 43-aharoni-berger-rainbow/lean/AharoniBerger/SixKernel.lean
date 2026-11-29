import AharoniBerger.Defs
import Std

namespace AharoniBerger.Solution
namespace SupportKernel

abbrev RowInj {n m v : Nat} (e : Fin n → Fin m → Fin v) :=
  ∀ c i j, i ≠ j → e c i ≠ e c j

abbrev Covered {n m v : Nat} (e : Fin n → Fin m → Fin v) :=
  ∀ a b : Fin v, a ≠ b → ∃ c i j, e c i = a ∧ e c j = b

private def merge {v : Nat} (a b : Fin v) (hne : a ≠ b) (x : Fin v) : Fin (v-1) :=
  let y := if x = a then b else x
  ⟨if y.val < a.val then y.val else y.val - 1, by
    have hy : y ≠ a := by dsimp [y]; split <;> grind
    have : y.val ≠ a.val := fun h => hy (Fin.ext h)
    split <;> omega⟩

private theorem merge_collision {v : Nat} {a b x y : Fin v} (h : a ≠ b)
    (he : merge a b h x = merge a b h y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have he' := congrArg Fin.val he
  simp only [merge] at he'
  split at he' <;> split at he' <;> grind [Fin.ext_iff]

theorem compact {n m v : Nat} (e : Fin n → Fin m → Fin v) (hi : RowInj e) :
    ∃ w, ∃ f : Fin v → Fin w, RowInj (fun c i => f (e c i)) ∧ Covered (fun c i => f (e c i)) := by
  classical
  by_cases hc : Covered e
  · exact ⟨v, id, hi, hc⟩
  · simp only [Covered, Classical.not_forall] at hc
    obtain ⟨a,b,hne,hbad⟩ := hc
    let f := merge a b hne
    have hinj : RowInj (fun c i => f (e c i)) := by
      intro c i j hij he
      rcases merge_collision hne he with heq | ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact hi _ _ _ hij heq
      · exact hbad ⟨c,i,j,ha,hb⟩
      · exact hbad ⟨c,j,i,ha,hb⟩
    obtain ⟨w,g,hg,hcover⟩ := compact (fun c i => f (e c i)) hinj
    exact ⟨w,g ∘ f,hg,hcover⟩
termination_by v
decreasing_by have := a.isLt; omega

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.succ_mul, Nat.add_comm]

private theorem counts_budget {v : Nat} (xs : List (Fin v)) (vs : List (Fin v))
    (hu : vs.Nodup) : ((vs.map (fun x => xs.count x)).sum) ≤ xs.length := by
  induction vs generalizing xs with
  | nil => simp
  | cons a as ih =>
    have hno := (List.nodup_cons.mp hu).1
    have ht := (List.nodup_cons.mp hu).2
    let ys := xs.filter (fun x => decide (x ≠ a))
    have hlen : ys.length + xs.count a = xs.length := by
      simp only [ys, ← List.countP_eq_length_filter, List.count_eq_countP]
      have := List.length_eq_countP_add_countP (fun x => x == a) (l := xs)
      simpa only [Nat.add_comm, beq_iff_eq] using this.symm
    have hsame : (as.map (fun x => xs.count x)) = (as.map (fun x => ys.count x)) := by
      apply List.map_congr_left
      intro x hx
      have hxa : x ≠ a := by grind
      simp [ys, List.count_filter, hxa]
    have hrec := ih ys ht
    simp only [List.map_cons,List.sum_cons,hsame]
    omega

private theorem min_witness {α : Type} (f : α → Nat) (x : α) :
    ∃ a, ∀ b, f a ≤ f b := by
  classical
  by_cases h : ∀ b, f x ≤ f b
  · exact ⟨x,h⟩
  · simp only [Classical.not_forall, Nat.not_le] at h
    obtain ⟨y,hy⟩ := h
    exact min_witness f y
termination_by f x

private theorem sum_lower {α : Type} (xs : List α) (f : α → Nat) (d : Nat)
    (h : ∀ x, d ≤ f x) : xs.length * d ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Nat.add_one_mul, List.map_cons, List.sum_cons]
    have := h x
    omega

/-- An admissible side size has enough incidences for a minimum degree d,
and the colors through one degree-d vertex cover all the other vertices. -/
def Admissible (n m v : Nat) : Prop :=
  ∃ d : Nat, v * d ≤ n * m ∧ v ≤ 1 + d * (m - 1)

theorem bound {n m v : Nat} (e : Fin n → Fin m → Fin v)
    (hc : Covered e) (hv : 0 < v) : Admissible n m v := by
  let rows := fun c => (List.finRange m).map (e c)
  let colors := List.finRange n
  let xs := colors.flatMap rows
  have hrow (c : Fin n) : (rows c).length = m := by simp [rows]
  have htotal : xs.length = n * m := by
    dsimp [xs]
    rw [flat_length colors rows m (fun c _ => hrow c)]
    simp [colors]
  obtain ⟨a,ha⟩ := min_witness (fun x => xs.count x) (⟨0,hv⟩ : Fin v)
  let d := xs.count a
  refine ⟨d, ?_, ?_⟩
  · have hs := sum_lower (List.finRange v) (fun x => xs.count x) d ha
    have hb := counts_budget xs (List.finRange v) (List.nodup_finRange v)
    simp only [List.length_finRange] at hs
    omega
  · let cs := colors.filter (fun c => (rows c).contains a)
    let ys := cs.flatMap (fun c => (rows c).erase a)
    have hcs : cs.length ≤ d := by
      change (colors.filter _).length ≤ (colors.flatMap rows).count a
      generalize colors = colors'
      induction colors' with
      | nil => simp
      | cons c rest ih =>
        simp only [List.filter_cons, List.flatMap_cons, List.count_append]
        split
        · have hpos : 0 < (rows c).count a := List.count_pos_iff.mpr (by simpa using ‹(rows c).contains a = true›)
          simp only [List.length_cons]
          omega
        · omega
    have hys : ys.length = cs.length * (m - 1) := by
      apply flat_length
      intro c h
      have ha' : a ∈ rows c := by simpa [cs] using (List.mem_filter.mp h).2
      rw [List.length_erase_of_mem ha', hrow]
    have hsub : List.finRange v ⊆ a :: ys := by
      intro b _
      by_cases hab : a = b
      · simp [hab]
      obtain ⟨c,i,j,hi,hj⟩ := hc a b hab
      have hm (k : Fin m) : e c k ∈ rows c := by simp [rows]
      have hca : a ∈ rows c := hi ▸ hm i
      have hcb : b ∈ rows c := hj ▸ hm j
      have hc' : c ∈ cs := by simp [cs,colors,hca]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨c,hc', (List.mem_erase_of_ne (Ne.symm hab)).mpr hcb⟩
    have hcount := (List.nodup_finRange v).length_le_of_subset hsub
    simp only [List.length_finRange, List.length_cons,hys] at hcount
    have := Nat.mul_le_mul_right (m-1) hcs
    omega
/-- If the two inequalities force a size of at most k on each shore,
testing all families on a single k by k board suffices. -/
theorem fixed_board_iff {n m k : Nat} (hk : ∀ v, Admissible n m v → v ≤ k) :
    AharoniBergerAt n m ↔ ∀ F : MatchingFamily n m k k, F.HasRainbowMatching := by
  refine ⟨fun h F => h k k F, ?_⟩
  intro h L R F
  obtain ⟨u,f,hl,hu⟩ := compact (fun c i => (F.edge c i).1) F.left_inj
  obtain ⟨v,g,hr,hv⟩ := compact (fun c i => (F.edge c i).2) F.right_inj
  have hu' : u ≤ k := by
    cases u with
    | zero => omega
    | succ u => exact hk _ (bound _ hu (by omega))
  have hv' : v ≤ k := by
    cases v with
    | zero => omega
    | succ v => exact hk _ (bound _ hv (by omega))
  let G : MatchingFamily n m k k := {
    edge := fun c i => ((f (F.edge c i).1).castLE hu', (g (F.edge c i).2).castLE hv')
    left_inj := fun c i j hij he => hl c i j hij (Fin.ext (congrArg (fun x : Fin k => x.val) he))
    right_inj := fun c i j hij he => hr c i j hij (Fin.ext (congrArg (fun x : Fin k => x.val) he))
  }
  obtain ⟨p,hp⟩ := h G
  refine ⟨p, fun c t hct => ?_⟩
  obtain ⟨h₁,h₂⟩ := hp c t hct
  exact ⟨fun he => h₁ (congrArg (fun x => (f x).castLE hu') he),
         fun he => h₂ (congrArg (fun x => (g x).castLE hv') he)⟩

private theorem size_bound {v n m k t : Nat} (h : Admissible n m v)
    (hs : 1+t*(m-1) ≤ k) (hl : n*m < (k+1)*(t+1)) : v ≤ k := by
  obtain ⟨d,hd,hv⟩ := h
  by_cases hdt : d ≤ t
  · have := Nat.mul_le_mul_right (m-1) hdt
    omega
  · apply Classical.byContradiction
    intro h
    have hle : (k+1)*(t+1) ≤ v*d := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Four colors of size five reduce to a 9 by 9 board. -/
theorem n4_board_iff : AharoniBergerAt 4 5 ↔
    ∀ F : MatchingFamily 4 5 9 9, F.HasRainbowMatching :=
  fixed_board_iff (fun _ h => size_bound (t := 2) h (by decide) (by decide))

/-- Five colors of size six reduce to an 11 by 11 board. -/
theorem n5_board_iff : AharoniBergerAt 5 6 ↔
    ∀ F : MatchingFamily 5 6 11 11, F.HasRainbowMatching :=
  fixed_board_iff (fun _ h => size_bound (t := 2) h (by decide) (by decide))

/-- Six colors of size seven reduce to a 14 by 14 board. -/
theorem n6_board_iff : AharoniBergerAt 6 7 ↔
    ∀ F : MatchingFamily 6 7 14 14, F.HasRainbowMatching :=
  fixed_board_iff (fun _ h => size_bound (t := 2) h (by decide) (by decide))

end SupportKernel
end AharoniBerger.Solution
