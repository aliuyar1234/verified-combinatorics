set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

namespace TuranK4Minus.PackedPermutation

-- The middle digit in a product computes an integer dot product. Lower digits
-- must have enough headroom for all terms in the sum.
def radix : Nat := 2^41
def place : Nat := 2^(41*34)
def middle (v : Nat) := v / place % radix

private theorem sum_split (l : List Nat) :
    l.sum = place * (radix * (l.map (fun x => x/place/radix)).sum +
      (l.map middle).sum) + (l.map (· % place)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ha := Nat.mod_add_div x place
    have hb := Nat.mod_add_div (x/place) radix
    simp only [List.map_cons,List.sum_cons]
    unfold middle at *
    have hh := congrArg (place*·) hb
    simp only [Nat.mul_add] at *
    omega

theorem middle_sum (l : List Nat)
    (low : (l.map (· % place)).sum < place) (mid : (l.map middle).sum < radix) :
    middle l.sum = (l.map middle).sum := by
  rw [middle, sum_split]
  have hp : place > 0 := by decide
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt low, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt mid]

private theorem sum_bound (l : List Nat) (k : Nat) (h : ∀ x ∈ l, x ≤ k) :
    l.sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

/-- Each term supplies at most a thirty-fifth share of the available carry space. -/
theorem middle_sum_small (l : List Nat) (hlen : l.length ≤ 35)
    (hlo : ∀ x ∈ l, x % place ≤ (place-1)/35)
    (hmid : ∀ x ∈ l, middle x ≤ (radix-1)/35) :
    middle l.sum = (l.map middle).sum := by
  apply middle_sum
  · have h := sum_bound (l.map (· % place)) ((place-1)/35) (by simpa using hlo)
    rw [List.length_map] at h
    have hn := Nat.mul_le_mul_right ((place-1)/35) hlen
    have hh : 35*((place-1)/35) < place := by decide
    omega
  · have h := sum_bound (l.map middle) ((radix-1)/35) (by simpa using hmid)
    rw [List.length_map] at h
    have hn := Nat.mul_le_mul_right ((radix-1)/35) hlen
    have hh : 35*((radix-1)/35) < radix := by decide
    omega

private theorem mul_sum (k : Nat) (l : List Nat) : k*l.sum = (l.map (k*·)).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.sum_cons,List.map_cons,Nat.mul_add,ih]

/-- A checked list of basis-vector images determines the image of every edge set. -/
theorem apply_kernel (kernel : Nat) (indices : List Nat) (hlen : indices.length ≤ 35)
    (unit dest : Nat → Nat)
    (single : ∀ i ∈ indices, middle (kernel*unit i) = dest i)
    (low : ∀ i ∈ indices, kernel*unit i % place ≤ (place-1)/35)
    (mid : ∀ i ∈ indices, dest i ≤ (radix-1)/35) :
    middle (kernel*(indices.map unit).sum) = (indices.map dest).sum := by
  rw [mul_sum, List.map_map]
  rw [middle_sum_small]
  · simp only [List.map_map]; congr 1
    apply List.map_congr_left; intro i hi; exact single i hi
  · simpa using hlen
  · simpa [Function.comp_def] using low
  · simp only [List.mem_map, forall_exists_index, and_imp]
    intro x i hi hx
    subst x
    simpa [Function.comp_def,single i hi] using mid i hi

end TuranK4Minus.PackedPermutation
