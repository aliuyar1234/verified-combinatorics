import MMSConjecture.Averaging

namespace MMSConjecture.PoolCone

def dot (vars : List ν) (c w : ν → Int) : Int := (vars.map (fun j => c j * w j)).sum

private theorem dot_add (vs : List ν) (c d w : ν → Int) :
    dot vs (fun j => c j + d j) w = dot vs c w + dot vs d w := by
  induction vs with
  | nil => rfl
  | cons j vs ih => simp only [dot,List.map_cons,List.sum_cons,Int.add_mul] at *; omega

private theorem dot_scale (vs : List ν) (a : Int) (c w : ν → Int) :
    dot vs (fun j => a*c j) w = a*dot vs c w := by
  induction vs with
  | nil => simp [dot]
  | cons j vs ih => simp only [dot,List.map_cons,List.sum_cons,Int.mul_assoc,Int.mul_add] at *; rw [ih]

private theorem dot_zero (vs : List ν) (w : ν → Int) : dot vs (fun _ => 0) w = 0 := by
  induction vs with
  | nil => rfl
  | cons j vs ih => simpa [dot] using ih

private theorem dot_mono (vs : List ν) (c d w : ν → Int) (hw : ∀ j∈vs, 0≤w j)
    (h : ∀ j∈vs, c j≤d j) : dot vs c w≤dot vs d w := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons j vs ih =>
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (h j (by simp)) (hw j (by simp)))
      (ih (fun k hk => hw k (by simp [hk])) (fun k hk => h k (by simp [hk])))

abbrev MulRow (α : Type) := Nat × α

private def column (c : α → ν → Int) (rs : List (MulRow α)) (j : ν) : Int :=
  (rs.map (fun r => (r.1:Int)*c r.2 j)).sum

private def value (vs : List ν) (c : α → ν → Int) (rs : List (MulRow α)) (w : ν → Int) : Int :=
  (rs.map (fun r => (r.1:Int)*dot vs (c r.2) w)).sum

private theorem value_dot (vs : List ν) (c : α → ν → Int) (rs : List (MulRow α)) (w : ν → Int) :
    value vs c rs w = dot vs (column c rs) w := by
  induction rs with
  | nil => symm; exact dot_zero vs w
  | cons r rs ih =>
    change (r.1:Int)*dot vs (c r.2) w + value vs c rs w =
      dot vs (fun j => (r.1:Int)*c r.2 j + column c rs j) w
    rw [dot_add,dot_scale,ih]

def dual (vs : List ν) (c : α → ν → Int) (neg pos : List (MulRow α)) :=
  neg.any (fun r => decide (0<r.1)) && vs.all (fun j => decide (column c pos j≤column c neg j))

private theorem nonneg_sum (l : List Int) (h : ∀ a∈l,0≤a) : 0≤l.sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => exact Int.add_nonneg (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem nonpos_sum (l : List Int) (h : ∀ a∈l,a≤0) : l.sum≤0 := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih => exact Int.add_nonpos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem strict_sum (l : List Int) (h : ∀ a∈l,a≤0) (ex : ∃ a∈l, a<0) : l.sum<0 := by
  induction l with
  | nil => simp at ex
  | cons a l ih =>
    have rest := fun x (hx : x∈l) => h x (by simp [hx])
    obtain ⟨x,hx,hn⟩ := ex
    rcases List.mem_cons.mp hx with e|ein
    · subst x; have := nonpos_sum l rest; simp only [List.sum_cons]; omega
    · have := ih rest ⟨x,ein,hn⟩; have := h a (by simp); simp only [List.sum_cons]; omega

theorem dual_false (vs : List ν) (c : α → ν → Int) (neg pos : List (MulRow α)) (w : ν → Int)
    (hw : ∀ j∈vs,0≤w j) (hn : ∀ r∈neg,dot vs (c r.2) w<0) (hp : ∀ r∈pos,0≤dot vs (c r.2) w)
    (ok : dual vs c neg pos) : False := by
  simp only [dual,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨r,hr,hrpos⟩,cols⟩ := ok
  have pr : 0≤value vs c pos w := by
    apply nonneg_sum
    intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact Int.mul_nonneg (Int.natCast_nonneg _) (hp e he)
  have nr : value vs c neg w<0 := by
    apply strict_sum
    · intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (Int.le_of_lt (hn e he))
    · exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,Int.mul_neg_of_pos_of_neg (by exact_mod_cast hrpos) (hn r hr)⟩
  rw [value_dot] at pr nr
  have := dot_mono vs (column c pos) (column c neg) w hw cols
  omega

structure Model (α ν : Type) where
  vars : List ν
  cost : α → ν → Int
  items : List (Nat × α)
  covers : α → α → Bool
  target : Nat

def score (m : Model α ν) (good : α → Bool) : Nat :=
  (m.items.map (fun e => if good e.2 then e.1 else 0)).sum

def closure (m : Model α ν) (pos : List α) := score m (fun a => pos.any (m.covers a))

def Valid (m : Model α ν) := ∀ a b, m.covers a b → ∀ j∈m.vars, m.cost b j≤m.cost a j

private theorem score_mono (m : Model α ν) (f g : α → Bool) (h : ∀ a, f a → g a) :
    score m f ≤ score m g := by
  unfold score
  induction m.items with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    cases hf : f e.2 with
    | false => simp
    | true => simp [h _ hf]

theorem forced (m : Model α ν) (valid : Valid m) (w : ν → Int) (hw : ∀ j∈m.vars,0≤w j)
    (hno : ¬m.target≤score m (fun a => decide (0≤dot m.vars (m.cost a) w)))
    (pos : List α) (hp : ∀ a∈pos,0≤dot m.vars (m.cost a) w) (r : α)
    (enough : m.target≤closure m (r::pos)) : dot m.vars (m.cost r) w<0 := by
  apply Classical.byContradiction; intro hon
  apply hno
  apply Nat.le_trans enough
  apply score_mono; intro a ha
  obtain ⟨b,hb,hc⟩ := List.any_eq_true.mp ha
  have hs := dot_mono m.vars (m.cost b) (m.cost a) w hw (valid a b hc)
  rcases List.mem_cons.mp hb with rfl|hb
  · exact decide_eq_true (by omega)
  · exact decide_eq_true (Int.le_trans (hp b hb) hs)

inductive Tree (α : Type) where
  | stored
  | split (edge : α) (positive negative : Tree α)
  | leaf (negative positive : List (MulRow α))

def Excludes (m : Model α ν) (p q : List α) : Prop :=
  ∀ w : ν → Int, (∀ j∈m.vars,0≤w j) → ¬m.target≤score m (fun a => decide (0≤dot m.vars (m.cost a) w)) →
    (∀ a∈p,0≤dot m.vars (m.cost a) w) → (∀ a∈q,dot m.vars (m.cost a) w<0) → False

def Tree.check [DecidableEq α] (m : Model α ν) (saved : List (List α × List α)) (p q : List α) : Tree α → Bool
  | .stored => saved.contains (p,q)
  | .split e l r => l.check m saved (e::p) q && r.check m saved p (e::q)
  | .leaf ns ps =>
    ns.all (fun a => q.contains a.2 || decide (m.target≤closure m (a.2::p))) &&
      ps.all (fun a => p.contains a.2) && dual m.vars m.cost ns ps

theorem verify [DecidableEq α] (m : Model α ν) (valid : Valid m) (saved : List (List α × List α))
    (hs : ∀ z∈saved, Excludes m z.1 z.2) (p q : List α) (t : Tree α) (check : t.check m saved p q) : Excludes m p q := by
  induction t generalizing p q with
  | stored => exact hs (p,q) (List.contains_iff_mem.mp check)
  | split e l r il ir =>
    simp only [Tree.check,Bool.and_eq_true] at check
    intro w hw hno hp hn
    by_cases he : 0≤dot m.vars (m.cost e) w
    · apply il (e::p) q check.1 w hw hno _ hn
      intro a ha; rcases List.mem_cons.mp ha with rfl|ha <;> first | exact he | exact hp a ha
    · apply ir p (e::q) check.2 w hw hno hp
      intro a ha; rcases List.mem_cons.mp ha with rfl|ha <;> first | exact Int.lt_of_not_ge he | exact hn a ha
  | leaf ns ps =>
    simp only [Tree.check,Bool.and_eq_true,List.all_eq_true] at check
    intro w hw hno hp hn
    apply dual_false m.vars m.cost ns ps w hw _ _ check.2
    · intro r hr
      have sign := check.1.1 r hr
      simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at sign
      rcases sign with given|enough
      · exact hn r.2 given
      · exact forced m valid w hw hno p hp r.2 enough
    · intro r hr; exact hp r.2 (List.contains_iff_mem.mp (check.1.2 r hr))

theorem of_root (m : Model α ν) (h : Excludes m [] []) (w : ν → Int) (hw : ∀ j∈m.vars,0≤w j) :
    m.target≤score m (fun a => decide (0≤dot m.vars (m.cost a) w)) := by
  apply Classical.byContradiction
  intro hn; exact h w hw hn (by simp) (by simp)

end MMSConjecture.PoolCone
