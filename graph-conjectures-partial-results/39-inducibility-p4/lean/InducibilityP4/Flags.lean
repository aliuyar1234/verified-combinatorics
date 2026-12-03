import InducibilityP4.Blowup

namespace InducibilityP4.Flags

/-- Multiplicity in the list is the sampling weight. -/
def total (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem total_add (l : List α) (f g : α → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l <;> simp_all [total, Int.add_assoc, Int.add_left_comm]

theorem total_mul (l : List α) (a : Int) (f : α → Int) :
    total l (fun x => a * f x) = a * total l f := by
  induction l <;> simp_all [total, Int.mul_add]

theorem total_const (l : List α) (a : Int) :
    total l (fun _ => a) = (l.length : Int) * a := by
  induction l <;> simp_all [total, Int.add_mul, Int.add_comm]

private theorem total_comm (l : List α) (m : List β) (f : α → β → Int) :
    total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [total, List.map_const']
  | cons x xs ih =>
    change total m (f x) + total xs _ = total m (fun y => f x y + _)
    rw [ih, total_add]
    rfl

theorem total_mono (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    exact Int.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem total_nonneg (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ total l f := by simpa [total_const] using total_mono l (fun _ => 0) f h

/-- Unnormalized sum over ordered independent draws with replacement. -/
def sample (l : List α) : Nat → (List α → Int) → Int
  | 0, f => f []
  | k+1, f => total l (fun x => sample l k (fun xs => f (x::xs)))

theorem sample_congr (l : List α) (k) (f g : List α → Int)
    (h : ∀ xs, xs.length = k → f xs = g xs) : sample l k f = sample l k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold sample
    congr 1
    funext x
    exact ih _ _ (fun xs he => h _ (by simp [he]))

theorem sample_mono (l : List α) (k) (f g : List α → Int)
    (h : ∀ xs, xs.length = k → f xs ≤ g xs) : sample l k f ≤ sample l k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    apply total_mono
    intro x _
    exact ih _ _ (fun xs he => h _ (by simp [he]))

theorem sample_append (l : List α) (i j : Nat) (f : List α → Int) :
    sample l (i+j) f = sample l i (fun xs => sample l j (fun ys => f (xs++ys))) := by
  induction i generalizing f with
  | zero => simp [sample]
  | succ i ih =>
    rw [Nat.succ_add]
    unfold sample
    congr 1
    funext x
    exact ih _

theorem sample_mul (l : List α) (k) (a : Int) (f : List α → Int) :
    sample l k (fun xs => a*f xs) = a*sample l k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [sample, ih, total_mul]

private theorem sample_mul_right (l : List α) (k) (a : Int) (f : List α → Int) :
    sample l k (fun xs => f xs*a) = sample l k f*a := by
  simp only [Int.mul_comm _ a, sample_mul]

theorem sample_const (l : List α) (k) (a : Int) :
    sample l k (fun _ => a) = (l.length : Int)^k*a := by
  induction k with
  | zero => simp [sample]
  | succ k ih =>
    simp only [sample, ih, total_const, Int.pow_succ]
    ac_rfl

theorem sample_add (l : List α) (k) (f g : List α → Int) :
    sample l k (fun xs => f xs + g xs) = sample l k f + sample l k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [sample, ih, total_add]

theorem sample_rows (l : List α) (k) (rows : List β) (f : β → List α → Int) :
    sample l k (fun xs => total rows (fun j => f j xs)) =
      total rows (fun j => sample l k (f j)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sample, ih]
    exact total_comm _ _ _

/-- Conditioning on fixed roots, the two independently sampled extensions give
    the sum of squares of the row totals. Rows may have negative coefficients. -/
theorem gram_identity (l : List α) (e : Nat) (rows : List β) (f : β → List α → Int) :
    sample l e (fun left => sample l e (fun right =>
      total rows (fun row => f row left * f row right))) =
      total rows (fun row => sample l e (f row) * sample l e (f row)) := by
  simp only [sample_rows, sample_mul, sample_mul_right]

/-- An independently sampled witness may have either sign on a single draw.
    Its total at each fixed root must be nonnegative. -/
theorem witnessed_gram_nonneg (l : List α) (r e w : Nat) (rows : List β)
    (f : List α → β → List α → Int) (witness : List α → List α → Int)
    (hw : ∀ roots, roots.length = r → 0 ≤ sample l w (witness roots)) :
    0 ≤ sample l r (fun roots => sample l e (fun left => sample l e (fun right =>
      sample l w (fun test => total rows (fun j => f roots j left * f roots j right)
        * witness roots test)))) := by
  have h (roots : List α) (hr : roots.length = r) : 0 ≤
      sample l e (fun left => sample l e (fun right => sample l w (fun test =>
        total rows (fun j => f roots j left * f roots j right) * witness roots test))) := by
    simp only [sample_mul, sample_mul_right, gram_identity]
    apply Int.mul_nonneg _ (hw roots hr)
    exact total_nonneg _ _ (fun j _ => by
      simpa [Int.pow_succ] using Int.sq_nonneg (sample l e (f roots j)))
  simpa only [sample_const, Int.mul_zero] using sample_mono l r (fun _ => 0) _ h

abbrev Diagram := List (List Bool)

def diagram (adj : α → α → Bool) (xs : List α) : Diagram :=
  xs.map (fun x => xs.map (adj x))

private theorem diagram_map (adj : β → β → Bool) (f : α → β) (xs : List α) :
    diagram adj (xs.map f) = diagram (fun x y => adj (f x) (f y)) xs := by
  simp [diagram, List.map_map, Function.comp_def]

/-- Each factor row reads the rooted flag on the roots followed by one extension. -/
structure GramBlock where
  roots : Nat
  extension : Nat
  factors : List (Diagram → Int)

def GramBlock.order (b : GramBlock) := b.roots + (b.extension + b.extension)

def GramBlock.eval (b : GramBlock) (adj : α → α → Bool) (xs : List α) : Int :=
  let roots := xs.take b.roots
  let arms := xs.drop b.roots
  let left := diagram adj (roots ++ arms.take b.extension)
  let right := diagram adj (roots ++ arms.drop b.extension)
  total b.factors (fun f => f left * f right)

theorem GramBlock.eval_map (b : GramBlock) (adj : β → β → Bool) (f : α → β) (xs : List α) :
    b.eval adj (xs.map f) = b.eval (fun x y => adj (f x) (f y)) xs := by
  simp only [GramBlock.eval, ← List.map_take, ← List.map_drop, ← List.map_append, diagram_map]

theorem GramBlock.nonneg (b : GramBlock) (adj : α → α → Bool) (l : List α) :
    0 ≤ sample l b.order (b.eval adj) := by
  rw [GramBlock.order, sample_append]
  have h (roots : List α) (hr : roots.length = b.roots) :
      0 ≤ sample l (b.extension + b.extension) (fun ys => b.eval adj (roots++ys)) := by
    rw [sample_append]
    let f (row : Diagram → Int) (ys : List α) := row (diagram adj (roots ++ ys))
    have eq : sample l b.extension (fun left => sample l b.extension (fun right =>
         b.eval adj (roots ++ (left ++ right)))) =
       sample l b.extension (fun left => sample l b.extension (fun right =>
         total b.factors (fun row => f row left * f row right))) := by
      apply sample_congr
      intro left hl
      apply sample_congr
      intro right _
      simp only [GramBlock.eval, List.take_left' hr, List.drop_left' hr,
        List.take_left' hl, List.drop_left' hl, f]
    rw [eq, gram_identity]
    exact total_nonneg _ _ (fun row _ => by simpa [Int.pow_succ] using Int.sq_nonneg (sample l b.extension (f row)))
  simpa only [sample_const, Int.mul_zero] using
    sample_mono l b.roots (fun _ => 0) _ h

/-- Swapping adjacent sample positions preserves the total, including at repeated vertices. -/
def swapAt : Nat → List α → List α
  | 0, x::y::xs => y::x::xs
  | i+1, x::xs => x::swapAt i xs
  | _, xs => xs

private theorem swapAt_nil (i : Nat) : swapAt i ([] : List α) = [] := by cases i <;> rfl
private theorem swapAt_singleton (i : Nat) (x : α) : swapAt i [x] = [x] := by
  cases i <;> simp [swapAt, swapAt_nil]

theorem sample_swap (l : List α) (k i : Nat) (f : List α → Int) :
    sample l k (fun xs => f (swapAt i xs)) = sample l k f := by
  induction k generalizing i f with
  | zero => simp [sample, swapAt_nil]
  | succ k ih =>
    cases i with
    | succ i =>
      unfold sample
      congr 1
      funext x
      exact ih i (fun xs => f (x::xs))
    | zero =>
      cases k with
      | zero => rfl
      | succ k => exact total_comm l l _

def reorder (moves : List Nat) (xs : List α) :=
  moves.foldl (fun ys i => swapAt i ys) xs

theorem sample_reorder (l : List α) (k) (moves : List Nat) (f : List α → Int) :
    sample l k (fun xs => f (reorder moves xs)) = sample l k f := by
  induction moves generalizing f with
  | nil => rfl
  | cons j tail ih => exact (sample_swap l k j (fun xs => f (reorder tail xs))).trans (ih f)

/-- A list of adjacent-swap words chooses the permutations used in a host check. -/
def symmetrize (orders : List (List Nat)) (f : List α → Int) (xs : List α) :=
  total orders (fun moves => f (reorder moves xs))

theorem sample_symmetrize (l : List α) (k) (orders : List (List Nat)) (f : List α → Int) :
    sample l k (symmetrize orders f) = (orders.length : Int) * sample l k f := by
  change sample l k (fun xs => total orders (fun w => f (reorder w xs))) = _
  rw [sample_rows]
  simp only [sample_reorder, total_const]

private theorem map_swapAt (f : α → β) (i : Nat) (xs : List α) :
    (swapAt i xs).map f = swapAt i (xs.map f) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [swapAt, ih]

theorem reorder_map (f : α → β) (w : List Nat) (xs : List α) :
    reorder w (xs.map f) = (reorder w xs).map f := by
  induction w generalizing xs with
  | nil => rfl
  | cons j tail ih => exact (congrArg (reorder tail) (map_swapAt f j xs).symm).trans (ih _)

def directedPath {n} (G : FinGraph n) : List (Fin n) → Int
  | a::b::c::d::_ => if G.isPath4 a b c d then 1 else 0
  | _ => 0

theorem directed_map {n m} (G : FinGraph n) (f : Fin m → Fin n) (xs : List (Fin m)) :
    directedPath G (xs.map f) = directedPath (G.pullback f) xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
        cases xs with
        | nil => rfl
        | cons d xs => simp only [List.map_cons, directedPath, FinGraph.isPath4_pullback]

private theorem total_cast (l : List α) (f : α → Nat) :
    total l (fun a => (f a : Int)) = ((l.map f).sum : Nat) := by
  induction l <;> simp_all [total, Int.natCast_add]

theorem total_fin_cast {n} (f : Fin n → Nat) :
    total (List.finRange n) (fun a => (f a : Int)) = (FinGraph.sumFin f : Int) := by
  rw [total_cast, FinGraph.sumFin_eq_sum, List.finRange, List.map_ofFn]
  rfl

theorem sample_path {n : Nat} (G : FinGraph n) (e : Nat) :
    sample (List.finRange n) (4+e) (directedPath G) =
      (n : Int)^e * (G.p4DirectedCount : Int) := by
  have h (a b c d : Fin n) :
      sample (List.finRange n) e (fun tail => directedPath G (a::b::c::d::tail)) =
        (n : Int)^e * ((if G.isPath4 a b c d then 1 else 0 : Nat) : Int) := by
    cases hb : G.isPath4 a b c d <;> simp [directedPath, hb, sample_const]
  rw [sample_append]
  simp only [sample, List.cons_append, List.nil_append, h, total_mul,
    total_fin_cast, FinGraph.p4DirectedCount]

/-- The local expression is evaluated on an ordered, labeled host. -/
def score {n : Nat} (G : FinGraph n) (q : Nat) (blocks : List GramBlock) (xs : List (Fin n)) :
    Int := (q : Int) * 12 * directedPath G xs + total blocks (fun b => b.eval G.adj xs)

theorem symmetrize_score_map {n m : Nat} (G : FinGraph n) (f : Fin m → Fin n)
    (q : Nat) (blocks : List GramBlock) (orders : List (List Nat)) (xs : List (Fin m)) :
    symmetrize orders (score G q blocks) (xs.map f) =
    symmetrize orders (score (G.pullback f) q blocks) xs := by
  simp only [symmetrize, reorder_map, score, directed_map, GramBlock.eval_map,
    FinGraph.pullback]

private theorem upper_of_sample_bound (e p q : Nat) (hq : 0 < q) (blocks : List GramBlock)
    (hsizes : ∀ b ∈ blocks, b.order = 4+e)
    (h : ∀ n, 0 < n → ∀ G : FinGraph n,
      sample (List.finRange n) (4+e) (score G q blocks) ≤ (n : Int)^(4+e)*p) :
    Target_InducibilityP4_AllOrders p q := by
  refine ⟨hq, ?_⟩
  intro n G
  cases n with
  | zero => simp [FinGraph.p4DirectedCount, FinGraph.sumFin_eq_sum]
  | succ t =>
    let n := t+1
    let V := List.finRange n
    have hscore := h n (Nat.succ_pos _) G
    change sample V (4+e) (fun xs => (q : Int)*12*directedPath G xs +
        total blocks (fun b => b.eval G.adj xs)) ≤ _ at hscore
    simp only [sample_add, sample_mul, sample_rows, V, sample_path] at hscore
    have hg : 0 ≤ total blocks (fun b => sample V (4+e) (b.eval G.adj)) := by
      apply total_nonneg
      intro b hb
      rw [← hsizes b hb]
      exact b.nonneg G.adj V
    have hpath : (q : Int)*12*((n : Int)^e * G.p4DirectedCount) ≤ (n : Int)^(4+e)*p := by
      exact Int.le_trans (Int.le_add_of_nonneg_right hg) hscore
    rw [Int.pow_add] at hpath
    have hcancel : (n : Int)^e * ((q : Int)*(12*G.p4DirectedCount)) ≤
        (n : Int)^e * (p*(n : Int)^4) := by
      simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hpath
    have hn : 0 < (n : Int) := by dsimp [n]; omega
    have hfinal := Int.le_of_mul_le_mul_left hcancel (Int.pow_pos hn)
    apply Int.ofNat_le.mp
    simp only [Int.natCast_mul, Int.natCast_pow, show ((12 : Nat) : Int) = 12 by decide]
    exact hfinal

private theorem sample_labels {α} {k : Nat} (xs : List α) (hlen : xs.length = k) :
    ∃ f : Fin k → α, (List.finRange k).map f = xs := by
  let f (i : Fin k) := xs[i.val]'(by rw [hlen]; exact i.isLt)
  refine ⟨f, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp [f]

/-- A bound checked on every labeled host of order `4+e` proves the frozen all-orders
    upper target. Each Gram block may use a different number of roots. An arbitrary
    nonempty list of permutation words suffices, since each word preserves the sampling law. -/
theorem upper_of_host_checks (e p q : Nat) (hq : 0 < q) (blocks : List GramBlock)
    (orders : List (List Nat)) (horders : 0 < orders.length)
    (hsizes : ∀ b ∈ blocks, b.order = 4+e)
    (hhost : ∀ H : FinGraph (4+e), symmetrize orders (score H q blocks) (List.finRange (4+e)) ≤
      (orders.length : Int) * p) : Target_InducibilityP4_AllOrders p q := by
  apply upper_of_sample_bound e p q hq blocks hsizes
  intro n _ G
  have hlocal (xs : List (Fin n)) (hlen : xs.length = 4+e) :
      symmetrize orders (score G q blocks) xs ≤ (orders.length : Int) * p := by
    obtain ⟨f, rfl⟩ := sample_labels xs hlen
    rw [symmetrize_score_map]
    exact hhost _
  have h := sample_mono (List.finRange n) (4+e) _ _ hlocal
  rw [sample_symmetrize, sample_const, List.length_finRange, Int.mul_left_comm] at h
  exact Int.le_of_mul_le_mul_left h (by omega)

/-- Dropping any fixed position gives the same total over the remaining draws. -/
theorem sample_delete (l : List α) (k i : Nat) (hi : i ≤ k) (f : List α → Int) :
    sample l (k+1) (fun xs => f (xs.eraseIdx i)) = (l.length : Int) * sample l k f := by
  induction k generalizing i f with
  | zero =>
    have hz : i = 0 := by omega
    simp [hz, sample, total_const]
  | succ k ih =>
    cases i with
    | zero => change total l (fun _ => sample l (k+1) f) = _; rw [total_const]
    | succ i =>
      have hi' : i ≤ k := by omega
      change total l (fun a => sample l (k+1) (fun xs => f (a :: xs.eraseIdx i))) = _
      have h (a : α) := ih i hi' (fun xs => f (a::xs))
      simp only [h, total_mul]
      rfl

/-- Sum of the card scores from deleting each of the `k+1` positions. -/
def deletionDeck (k : Nat) (f : List α → Int) (xs : List α) :=
  total (List.finRange (k+1)) (fun i => f (xs.eraseIdx i.val))

theorem sample_deletionDeck (l : List α) (k) (f : List α → Int) :
    sample l (k+1) (deletionDeck k f) =
      ((k+1 : Nat) : Int) * ((l.length : Int) * sample l k f) := by
  change sample l (k+1) (fun xs => total (List.finRange (k+1)) (fun i => f (xs.eraseIdx i.val))) = _
  rw [sample_rows]
  simp only [sample_delete l k _ (Nat.le_of_lt_succ (Fin.isLt _)), total_const,
    List.length_finRange]

private theorem eraseIdx_map (g : α → β) (xs : List α) (i : Nat) :
    (xs.map g).eraseIdx i = (xs.eraseIdx i).map g := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i <;> simp [ih]

private theorem symmetrized_blocks_nonneg {k : Nat} (l : List α) (adj : α → α → Bool)
    (blocks : List GramBlock) (hsizes : ∀ b ∈ blocks, b.order = k)
    (orders : List (List Nat)) : 0 ≤ sample l k
      (symmetrize orders (fun xs => total blocks (fun b => b.eval adj xs))) := by
  rw [sample_symmetrize, sample_rows]
  apply Int.mul_nonneg (by omega)
  apply total_nonneg
  intro b hb
  rw [← hsizes b hb]
  exact b.nonneg adj l

/-- Lift a card certificate through its deletion deck. The optional larger-order Gram blocks
    can compare adjacent cards: eight roots and one extension give two nine-vertex cards
    sharing the eight roots inside a ten-vertex host. -/
theorem upper_of_deck_checks (e p q : Nat) (hq : 0 < q)
    (blocks bonus : List GramBlock) (orders bonusOrders : List (List Nat))
    (horders : 0 < orders.length) (hsizes : ∀ b ∈ blocks, b.order = 4+e)
    (hbonus : ∀ b ∈ bonus, b.order = (4+e)+1)
    (hhost : ∀ H : FinGraph ((4+e)+1),
      deletionDeck (4+e) (symmetrize orders (score H q blocks)) (List.finRange ((4+e)+1)) +
      symmetrize bonusOrders (fun xs => total bonus (fun b => b.eval H.adj xs))
        (List.finRange ((4+e)+1)) ≤ (((4+e)+1 : Nat) : Int) * ((orders.length : Int) * p)) :
    Target_InducibilityP4_AllOrders p q := by
  apply upper_of_sample_bound e p q hq blocks hsizes
  intro n hn G
  let k := 4+e
  let V := List.finRange n
  let A := symmetrize orders (score G q blocks)
  let B := symmetrize bonusOrders (fun xs => total bonus (fun b => b.eval G.adj xs))
  have hlocal (xs : List (Fin n)) (hxs : xs.length = k+1) :
      deletionDeck k A xs + B xs ≤ ((k+1 : Nat) : Int)*((orders.length : Int)*p) := by
    obtain ⟨f, rfl⟩ := sample_labels xs hxs
    simpa only [k, A, B, deletionDeck, eraseIdx_map, symmetrize_score_map, symmetrize,
      reorder_map, GramBlock.eval_map, FinGraph.pullback] using hhost (G.pullback f)
  have h := sample_mono V (k+1) _ _ hlocal
  rw [sample_add, sample_deletionDeck, sample_const] at h
  have hb : 0 ≤ sample V (k+1) B := symmetrized_blocks_nonneg V G.adj bonus hbonus bonusOrders
  have hc := Int.le_trans (Int.le_add_of_nonneg_right hb) h
  dsimp only [V, A] at hc
  rw [sample_symmetrize, List.length_finRange, Int.pow_succ] at hc
  have hc' : (((k+1 : Nat) : Int)*(n : Int)*orders.length) *
        sample V k (score G q blocks) ≤
      (((k+1 : Nat) : Int)*(n : Int)*orders.length) * ((n : Int)^k * p) := by
    simpa only [V, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hc
  exact Int.le_of_mul_le_mul_left hc' (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))

end InducibilityP4.Flags
