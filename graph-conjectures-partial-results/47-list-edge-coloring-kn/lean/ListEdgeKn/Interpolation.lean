import Std

namespace ListEdgeKn.Solution.Interpolation

/-- A rational linear combination of evaluations, supported on a palette. -/
structure Probe (α : Type) (allowed : α → Prop) where
  run : (α → Rat) → Rat
  add : ∀ f g, run (fun x => f x + g x) = run f + run g
  scale : ∀ (c : Rat) f, run (fun x => c * f x) = c * run f
  localize : ∀ f, (∀ x, allowed x → f x = 0) → run f = 0

private theorem Probe.congrOn {α P} (T : Probe α P) (f g : α → Rat)
    (h : ∀ x, P x → f x = g x) : T.run f = T.run g := by
  have hz := T.localize (fun x => f x + (-1) * g x) (by intro x hx; rw [h x hx] <;> grind)
  rw [T.add, T.scale] at hz
  grind

/-- Normalized divided differences kill lower powers and send the top power to one. -/
theorem palette_probe (xs : List Nat) (a : Nat) (hd : (a :: xs).Nodup) :
    ∃ T : Probe Nat (· ∈ a :: xs), ∀ e ≤ xs.length,
      T.run (fun x => (x : Rat)^e) = if e = xs.length then 1 else 0 := by
  induction xs generalizing a with
  | nil =>
    refine ⟨⟨fun f => f a, by intros; rfl, by intros; rfl,
      fun f h => h a (by simp)⟩, ?_⟩
    intro e he
    have : e = 0 := by simpa using he
    simp [this]
  | cons b bs ih =>
    obtain ⟨T, hm⟩ := ih b (List.nodup_cons.mp hd).2
    let q (f : Nat → Rat) (x : Nat) := (f x - f a) / ((x : Rat) - a)
    let U : Probe Nat (· ∈ a :: b :: bs) := {
      run := fun f => T.run (q f)
      add := by
        intro f g
        rw [← T.add]
        congr 1
        funext x
        simp only [q, Rat.div_def]
        grind
      scale := by
        intro c f
        rw [← T.scale]
        congr 1
        funext x
        simp only [q, Rat.div_def]
        grind
      localize := by
        intro f hf
        apply T.localize
        intro x hx
        simp [q, hf a (by simp), hf x (by simp [hx]), Rat.div_def] <;> grind
    }
    have recur (e : Nat) :
        U.run (fun x => (x : Rat)^(e+1)) =
          T.run (fun x => (x : Rat)^e) + (a : Rat) * U.run (fun x => (x : Rat)^e) := by
      change T.run _ = _ + _ * T.run _
      rw [← T.scale, ← T.add]
      apply T.congrOn
      intro x hx
      have hxa : x ≠ a := fun h => (List.nodup_cons.mp hd).1 (h ▸ hx)
      have hcast : (x : Rat) ≠ (a : Rat) := by exact_mod_cast hxa
      have hn : (x : Rat) - a ≠ 0 := by grind
      simp only [q, Rat.pow_succ]
      grind
    refine ⟨U, ?_⟩
    intro e
    induction e with
    | zero =>
      intro _
      change T.run _ = _
      rw [T.localize _ (by intro x hx; simp [q, Rat.div_def] <;> grind)]
      simp
    | succ e ih' =>
      intro he
      have hle : e ≤ bs.length := by simpa using he
      rw [recur, hm e hle, ih' (by simp; omega)]
      simp only [List.length_cons, Nat.add_left_inj]
      grind

variable {ι : Type} [DecidableEq ι]

def monomial (x : ι → Nat) : List ι → Rat
  | [] => 1
  | i :: w => (x i : Rat) * monomial x w

def replace (x : ι → Nat) (i : ι) (a : Nat) (j : ι) := if j = i then a else x j

private theorem split_word (x : ι → Nat) (i : ι) (a : Nat) (w : List ι) :
    monomial (replace x i a) w =
      (a : Rat)^(w.count i) * monomial x (w.filter (· != i)) := by
  induction w with
  | nil => simp [monomial] <;> grind
  | cons j w ih =>
    by_cases h : j = i
    · subst j
      simp [monomial, replace, ih, Rat.pow_succ]
      grind
    · simp [monomial, replace, h, ih]
      grind

/-- Checks the exponent of each variable in a word. -/
def balanced (d : Nat) : List ι → List ι → Bool
  | [], w => w.isEmpty
  | i :: vs, w => w.count i == d && balanced d vs (w.filter (· != i))

private theorem split_length (w : List ι) (i : ι) :
    (w.filter (· != i)).length + w.count i = w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    by_cases h : j = i
    · subst j; simp; omega
    · simp [h]; omega

private theorem balanced_length (d : Nat) (vs w : List ι) (h : balanced d vs w) :
    w.length = vs.length * d := by
  induction vs generalizing w with
  | nil => cases w <;> simp_all [balanced]
  | cons i vs ih =>
    simp only [balanced, Bool.and_eq_true, beq_iff_eq] at h
    have := ih _ h.2
    have := split_length w i
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The first coordinate in the list is the innermost finite sum. -/
def tensor (op : ι → (Nat → Rat) → Rat) : List ι → ((ι → Nat) → Rat) → Rat
  | [], f => f (fun _ => 0)
  | i :: vs, f => tensor op vs (fun x => op i (fun a => f (replace x i a)))

theorem tensor_probe (d : Nat) (L : ι → List Nat) (op : ι → (Nat → Rat) → Rat)
    (vs : List ι) (hv : vs.Nodup)
    (hl : ∀ i ∈ vs, ∃ U : Probe Nat (· ∈ L i), U.run = op i ∧
      ∀ e ≤ d, U.run (fun a => (a : Rat)^e) = if e = d then 1 else 0) :
    ∃ T : Probe (ι → Nat) (fun x => ∀ i ∈ vs, x i ∈ L i), T.run = tensor op vs ∧
      ∀ w : List ι, w.length ≤ vs.length * d →
        T.run (fun x => monomial x w) = if balanced d vs w then 1 else 0 := by
  induction vs with
  | nil =>
    refine ⟨⟨fun f => f (fun _ => 0), by intros; rfl, by intros; rfl,
      fun f h => h _ (by simp)⟩, rfl, ?_⟩
    intro w hw
    have : w = [] := by simpa using hw
    simp [this, monomial, balanced]
  | cons i vs ih =>
    obtain ⟨T, hT, ht⟩ := ih (List.nodup_cons.mp hv).2 (fun j hj => hl j (by simp [hj]))
    obtain ⟨U, hU, hu⟩ := hl i (by simp)
    let V : Probe (ι → Nat) (fun x => ∀ j ∈ i :: vs, x j ∈ L j) := {
      run := fun f => T.run (fun x => U.run (fun a => f (replace x i a)))
      add := by intro f g; simp only [U.add, T.add]
      scale := by intro c f; simp only [U.scale, T.scale]
      localize := by
        intro f hf
        apply T.localize
        intro x hx
        apply U.localize
        intro a ha
        apply hf
        intro j hj
        rcases List.mem_cons.mp hj with h | h
        · subst j; simpa [replace] using ha
        · have hji : j ≠ i := fun he => (List.nodup_cons.mp hv).1 (he ▸ h)
          simpa [replace, hji] using hx j h
    }
    refine ⟨V, ?_, ?_⟩
    · funext f; simp only [V, hT, hU, tensor]
    intro w hw
    change T.run _ = _
    have inner (x : ι → Nat) :
        U.run (fun a => monomial (replace x i a) w) =
        U.run (fun a => (a : Rat)^(w.count i)) * monomial x (w.filter (· != i)) := by
      simp only [split_word]
      rw [Rat.mul_comm, ← U.scale]
      congr 1; funext a <;> grind
    simp only [inner, T.scale, balanced]
    have hsplit := split_length w i
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hw
    by_cases h : w.count i < d
    · rw [hu _ (by omega)]
      simp [show w.count i ≠ d by omega] <;> grind
    · rw [ht _ (by omega)]
      by_cases heq : w.count i = d
      · rw [hu _ (by omega)]; simp [heq] <;> grind
      · have hb : balanced d vs (w.filter (· != i)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hh
          have := balanced_length _ _ _ hh
          omega
        simp [hb] <;> grind


theorem grid_probe (d : Nat) (L : ι → List Nat) (vs : List ι) (hv : vs.Nodup)
    (hl : ∀ i ∈ vs, (L i).Nodup ∧ d < (L i).length) :
    ∃ T : Probe (ι → Nat) (fun x => ∀ i ∈ vs, x i ∈ L i),
      ∀ w : List ι, w.length ≤ vs.length * d →
        T.run (fun x => monomial x w) = if balanced d vs w then 1 else 0 := by
  classical
  have pick (i : ι) (hi : i ∈ vs) : ∃ U : Probe Nat (· ∈ L i),
      ∀ e ≤ d, U.run (fun x => (x : Rat)^e) = if e = d then 1 else 0 := by
    obtain ⟨hn, hlen⟩ := hl i hi
    let pal := (L i).take (d+1)
    have hp : pal.length = d+1 := by simp [pal, Nat.min_eq_left (by omega : d+1 ≤ (L i).length)]
    have hnd : pal.Nodup := hn.sublist (List.take_sublist ..)
    have small : ∀ a ∈ pal, a ∈ L i := fun _ ha => List.mem_of_mem_take ha
    obtain ⟨U, hu⟩ : ∃ U : Probe Nat (· ∈ pal), ∀ e ≤ d,
        U.run (fun x => (x : Rat)^e) = if e = d then 1 else 0 := by
      cases hh : pal with
      | nil => simp [hh] at hp
      | cons a xs =>
        rw [hh] at hnd hp
        simp only [List.length_cons, Nat.add_left_inj] at hp
        simpa [hp] using palette_probe xs a hnd
    exact ⟨{ U with localize := fun f h => U.localize f (fun a ha => h a (small a ha)) }, hu⟩
  let op i := if h : i ∈ vs then ((pick i h).choose).run else fun _ => 0
  obtain ⟨T, _, ht⟩ := tensor_probe d L op vs hv (by
    intro i hi
    exact ⟨(pick i hi).choose, by simp [op, hi], (pick i hi).choose_spec⟩)
  exact ⟨T, ht⟩

/-- Coefficient of the balanced monomial, with a word already accumulated. -/
def coefficient (d : Nat) (vs : List ι) (w : List ι) : List (ι × ι) → Int
  | [] => if balanced d vs w then 1 else 0
  | (i,j) :: ps => coefficient d vs (i :: w) ps - coefficient d vs (j :: w) ps

def polynomial (x : ι → Nat) : List (ι × ι) → Rat
  | [] => 1
  | (i,j) :: ps => ((x i : Rat) - x j) * polynomial x ps

theorem read_coefficient {P : (ι → Nat) → Prop} (T : Probe _ P) (d : Nat) (vs : List ι)
    (ht : ∀ w : List ι, w.length ≤ vs.length * d →
        T.run (fun x => monomial x w) = if balanced d vs w then 1 else 0)
    (ps : List (ι × ι)) (w : List ι) (h : w.length + ps.length ≤ vs.length * d) :
    T.run (fun x => monomial x w * polynomial x ps) = (coefficient d vs w ps : Rat) := by
  induction ps generalizing w with
  | nil =>
    simp only [polynomial, Rat.mul_one, coefficient]
    rw [ht _ (by simpa using h)]
    split <;> rfl
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    have he (x : ι → Nat) :
        monomial x w * polynomial x ((i,j) :: ps) =
        monomial x (i :: w) * polynomial x ps +
        (-1 : Rat) * (monomial x (j :: w) * polynomial x ps) := by
      simp only [monomial, polynomial]; grind
    simp only [he, T.add, T.scale, coefficient]
    have hb (v : ι) : (v :: w).length + ps.length ≤ vs.length * d := by
      simp only [List.length_cons] at *; omega
    rw [ih _ (hb i), ih _ (hb j)]
    grind

/-- Alon–Tarsi coefficient criterion for a product of coordinate differences. -/
theorem color_from_coefficient (d : Nat) (L : ι → List Nat) (vs : List ι)
    (hv : vs.Nodup) (hl : ∀ i ∈ vs, (L i).Nodup ∧ d < (L i).length)
    (ps : List (ι × ι)) (hp : ps.length ≤ vs.length * d)
    (hc : coefficient d vs [] ps ≠ 0) :
    ∃ x : ι → Nat, (∀ i ∈ vs, x i ∈ L i) ∧ ∀ ij ∈ ps, x ij.1 ≠ x ij.2 := by
  obtain ⟨T, ht⟩ := grid_probe d L vs hv hl
  have h := read_coefficient T d vs ht ps [] (by simpa using hp)
  have nz : T.run (fun x => polynomial x ps) ≠ 0 := by
    simp only [monomial, Rat.one_mul] at h
    rw [h]; exact_mod_cast hc
  have ⟨x, hx, hx'⟩ : ∃ x : ι → Nat, (∀ i ∈ vs, x i ∈ L i) ∧ polynomial x ps ≠ 0 := by
    apply Classical.byContradiction
    intro hh
    apply nz
    apply T.localize
    grind
  refine ⟨x, hx, ?_⟩
  clear hp h hc nz
  induction ps with
  | nil => simp
  | cons ij ps ih =>
    simp only [polynomial] at hx'
    intro ab hab
    rcases List.mem_cons.mp hab with rfl | hm
    · intro he; rw [he] at hx'; grind
    · exact ih (by intro he; rw [he] at hx'; grind) ab hm

end ListEdgeKn.Solution.Interpolation
