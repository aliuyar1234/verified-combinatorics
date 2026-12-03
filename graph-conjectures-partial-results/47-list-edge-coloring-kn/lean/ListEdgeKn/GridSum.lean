import ListEdgeKn.Interpolation

namespace ListEdgeKn.Solution.Interpolation

abbrev Weights := List (Nat × Int)

def weighted (W : Weights) (f : Nat → Rat) : Rat :=
  match W with
  | [] => 0
  | (a,b) :: ws => b * f a + weighted ws f

private theorem weighted_add (W : Weights) (f g : Nat → Rat) :
    weighted W (fun x => f x + g x) = weighted W f + weighted W g := by
  induction W with
  | nil => simp [weighted] <;> grind
  | cons ab ws ih => simp only [weighted, ih]; grind

private theorem weighted_scale (W : Weights) (c : Rat) (f : Nat → Rat) :
    weighted W (fun x => c * f x) = c * weighted W f := by
  induction W with
  | nil => simp [weighted] <;> grind
  | cons ab ws ih => simp only [weighted, ih]; grind

private def normProbe (W : Weights) (c : Rat) : Probe Nat (· ∈ W.map Prod.fst) where
  run := fun f => c * weighted W f
  add := by intros; rw [weighted_add]; grind
  scale := by intros; rw [weighted_scale]; grind
  localize := by
    intro f h
    suffices weighted W f = 0 by simp [this]
    induction W with
    | nil => rfl
    | cons ab ws ih =>
      simp only [weighted, h ab.1 (by simp), ih (fun x hx => h x (by simp [hx]))]; grind

variable {ι : Type} [DecidableEq ι]

def forward (op : (Nat → Rat) → Rat) : List ι → (ι → Nat) → ((ι → Nat) → Rat) → Rat
  | [], x, f => f x
  | i :: vs, x, f => op (fun a => forward op vs (replace x i a) f)

private theorem forward_concat (op : (Nat → Rat) → Rat) (vs : List ι) (i : ι) (x f) :
    forward op (vs ++ [i]) x f = forward op vs x (fun y => op (fun a => f (replace y i a))) := by
  induction vs generalizing x with
  | nil => rfl
  | cons j vs ih => simp [forward, ih]

private theorem tensor_forward (op : (Nat → Rat) → Rat) (vs : List ι) (f) :
    tensor (fun _ => op) vs f = forward op vs.reverse (fun _ => 0) f := by
  induction vs generalizing f with
  | nil => rfl
  | cons i vs ih => simp [tensor, List.reverse_cons, forward_concat, ih]

def weightedInt (W : Weights) (f : Nat → Int) : Int :=
  match W with
  | [] => 0
  | (a,b) :: ws => b * f a + weightedInt ws f

private theorem cast_weighted (W : Weights) (f : Nat → Int) :
    ((weightedInt W f : Int) : Rat) = weighted W (fun x => (f x : Rat)) := by
  induction W with
  | nil => rfl
  | cons ab ws ih => simp only [weightedInt, weighted, Rat.intCast_add, Rat.intCast_mul, ih]

def intPoly (x : ι → Nat) : List (ι × ι) → Int
  | [] => 1
  | (i,j) :: ps => ((x i : Int) - x j) * intPoly x ps

omit [DecidableEq ι] in
private theorem cast_poly (x : ι → Nat) (ps : List (ι × ι)) :
    ((intPoly x ps : Int) : Rat) = polynomial x ps := by
  induction ps with
  | nil => rfl
  | cons ij ps ih => simp [intPoly, polynomial, Rat.intCast_mul, Rat.intCast_sub, ih] <;> rfl

private theorem vanishing (W : Weights) (c : Rat) (ps : List (ι × ι)) (vs : List ι)
    (x : ι → Nat) (ij : ι × ι) (hm : ij ∈ ps)
    (hi : ij.1 ∉ vs) (hj : ij.2 ∉ vs) (he : x ij.1 = x ij.2) :
    forward (fun f => c * weighted W f) vs x (fun y => polynomial y ps) = 0 := by
  induction vs generalizing x with
  | nil =>
    change polynomial x ps = 0
    induction ps with
    | nil => simp at hm
    | cons ab ps ih =>
      rcases List.mem_cons.mp hm with rfl | h
      · simp [polynomial, he]; grind
      · simp [polynomial, ih h]
  | cons i vs ih =>
    have iz : ij.1 ≠ i := by grind
    have jz : ij.2 ≠ i := by grind
    have h (a : Nat) := ih (replace x i a) (by grind) (by grind) (by simp [replace, iz, jz, he])
    simp only [forward, h]
    exact (normProbe W c).localize _ (by simp)

/-- Positions refer to the previously assigned colors, most recent first. -/
inductive Schedule
  | finish (pairs : List (Nat × Nat))
  | assign (neighbors : List Nat) (rest : Schedule)
deriving Repr

def schedule (ps : List (ι × ι)) (past : List ι) : List ι → Schedule
  | [] => .finish (ps.map fun (u,v) => (past.idxOf u, past.idxOf v))
  | i :: vs =>
    let left := (ps.filter (fun (u,v) => u == i && past.contains v)).map (fun e => past.idxOf e.2)
    let right := (ps.filter (fun (u,v) => v == i && past.contains u)).map (fun e => past.idxOf e.1)
    .assign (left ++ right) (schedule ps (i :: past) vs)

def atPos (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def runSchedule (W : Weights) : Schedule → List Nat → Int
  | .finish ps, xs => intPoly (atPos xs) ps
  | .assign ns rest, xs => weightedInt W fun a =>
      if ns.any (fun j => atPos xs j == a) then 0 else runSchedule W rest (a :: xs)

def signedGrid (W : Weights) (ps : List (ι × ι)) (vs : List ι) : Int :=
  runSchedule W (schedule ps [] vs) []

private theorem extend_lookup (past : List ι) (xs : List Nat) (i : ι) (a : Nat) :
    (fun j => atPos (a :: xs) ((i :: past).idxOf j)) =
      replace (fun j => atPos xs (past.idxOf j)) i a := by
  funext j
  by_cases h : j = i
  · subst j; simp [atPos, replace]
  · simp [List.idxOf_cons, atPos, replace, h, Ne.symm h]

private theorem map_poly (ps : List (ι × ι)) (past : List ι) (xs : List Nat) :
    intPoly (atPos xs) (ps.map fun (u,v) => (past.idxOf u, past.idxOf v)) =
    intPoly (fun j => atPos xs (past.idxOf j)) ps := by
  induction ps with
  | nil => rfl
  | cons ij ps ih => simp [intPoly, ih]

private theorem forward_grid (W : Weights) (c : Rat) (ps : List (ι × ι)) (vs past : List ι)
    (xs : List Nat) (hn : vs.Nodup) (hd : ∀ j ∈ past, j ∉ vs) :
    forward (fun f => c * weighted W f) vs (fun j => atPos xs (past.idxOf j)) (fun y => polynomial y ps) =
    c^vs.length * (runSchedule W (schedule ps past vs) xs : Rat) := by
  induction vs generalizing xs past with
  | nil => simp [forward, runSchedule, schedule, map_poly, cast_poly]
  | cons i vs ih =>
    simp only [forward, runSchedule, schedule, List.length_cons, Rat.pow_succ, cast_weighted]
    rw [show c ^ vs.length * c = c * c ^ vs.length by grind, Rat.mul_assoc]
    apply congrArg (c * ·)
    rw [← weighted_scale W (c ^ vs.length)]
    apply congrArg (weighted W)
    funext a
    have hi := (List.nodup_cons.mp hn).1
    have disj : ∀ j ∈ i :: past, j ∉ vs := by grind
    split
    next h =>
      obtain ⟨k, hk, ha⟩ := List.any_eq_true.mp h
      simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hk
      have bad : ∃ ij ∈ ps, ij.1 ∉ vs ∧ ij.2 ∉ vs ∧
          replace (fun j => atPos xs (past.idxOf j)) i a ij.1 =
          replace (fun j => atPos xs (past.idxOf j)) i a ij.2 := by
        rcases hk with ⟨⟨u,v⟩, ⟨hm, hi', hv⟩, rfl⟩ | ⟨⟨u,v⟩, ⟨hm, hi', hu⟩, rfl⟩
        · change u = i at hi'
          subst u
          refine ⟨(_,v), hm, hi, disj v (by simp [hv]), ?_⟩
          simp_all [replace]
        · change v = i at hi'
          subst v
          refine ⟨(u,_), hm, disj u (by simp [hu]), hi, ?_⟩
          simp_all [replace]
      obtain ⟨ij, hm, h1, h2, h3⟩ := bad
      rw [vanishing W c ps vs _ ij hm h1 h2 h3]; simp
    next =>
      rw [← extend_lookup]
      exact ih _ _ (List.nodup_cons.mp hn).2 disj

/-- The signed common-palette evaluation equals the graph coefficient after normalization. -/
theorem signed_grid_identity (d : Nat) (vs : List ι) (hv : vs.Nodup)
    (ps : List (ι × ι)) (hp : ps.length ≤ vs.length * d)
    (W : Weights) (c : Rat)
    (hm : ∀ e ≤ d, c * weighted W (fun a => (a : Rat)^e) = if e = d then 1 else 0) :
    (coefficient d vs [] ps : Rat) = c^vs.length * (signedGrid W ps vs.reverse : Rat) := by
  obtain ⟨T, hT, ht⟩ := tensor_probe d (fun _ : ι => W.map Prod.fst)
    (fun _ => (normProbe W c).run) vs hv (fun _ _ => ⟨normProbe W c, rfl, hm⟩)
  have h := read_coefficient T d vs ht ps [] (by simpa using hp)
  simp only [monomial, Rat.one_mul, hT, tensor_forward] at h
  rw [← h]
  simpa [normProbe, signedGrid, atPos] using forward_grid W c ps vs.reverse [] [] (by rw [List.Nodup, List.pairwise_reverse]; exact hv.imp (fun h => Ne.symm h)) (by simp)

end ListEdgeKn.Solution.Interpolation
