import AharoniBerger.Defs
import AharoniBerger.Balancing
import Std

namespace AharoniBerger.Reserve

def inside (F : MatchingFamily n m L R) (l : Fin L → Bool) (r : Fin R → Bool) (c : Fin n) :=
  (List.finRange m).filter fun i => l (F.edge c i).1 && r (F.edge c i).2

def outside (F : MatchingFamily n m L R) (l : Fin L → Bool) (r : Fin R → Bool) (c : Fin n) :=
  (List.finRange m).filter fun i => !(l (F.edge c i).1) && !(r (F.edge c i).2)

private def CanSlice (N V m q d : Nat) : Prop :=
  ∀ rows : Fin N → List (Fin V), (∀ c, (rows c).Nodup) → (∀ c, (rows c).length ≤ m) →
    ∃ f : Fin V → Bool, ∀ c,
      (rows c).length ≤ q * ((rows c).filter f).length + d ∧
      q * ((rows c).filter f).length ≤ (rows c).length + d

private theorem dyadic (t : Nat) (room : 3*N*m^2 < e^4) : CanSlice N V m (2^t) ((2^t-1)*e) := by
  intro rows nd len
  induction t with
  | zero =>
    refine ⟨fun _ => true, fun c => ?_⟩
    have h : (rows c).filter (fun _ => true) = rows c := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [h]
    simp
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih
    let kept (c : Fin N) := (rows c).filter a
    obtain ⟨b, hb⟩ := Balancing.exists_bisection kept (fun c => (nd c).filter a)
      (fun c => Nat.le_trans (List.length_filter_le _ _) (len c)) room
    refine ⟨fun v => b v && a v, fun c => ?_⟩
    have eq : (kept c).filter b = (rows c).filter (fun v => b v && a v) := List.filter_filter
    rw [← eq]
    let q := 2^t
    have h₁ : (rows c).length ≤ q*(kept c).length + (q-1)*e := (ha c).1
    have h₂ : q*(kept c).length ≤ (rows c).length + (q-1)*e := (ha c).2
    have h₃ := Nat.mul_le_mul_left q (hb c).1
    have h₄ := Nat.mul_le_mul_left q (hb c).2
    change (rows c).length ≤ (q*2)*((kept c).filter b).length + (q*2-1)*e ∧
      (q*2)*((kept c).filter b).length ≤ (rows c).length + (q*2-1)*e
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h₃ h₄
    have hq : 1 ≤ q := Nat.two_pow_pos t
    have deq : (q*2-1)*e = (q-1)*e + q*e := by
      rw [← Nat.add_mul, show q*2-1 = q-1+q by omega]
    rw [deq]
    omega

private theorem union_count (s : List α) (p q : α → Bool) :
    s.length ≤ (s.filter p).length + (s.filter q).length +
      (s.filter fun i => !(p i) && !(q i)).length := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] <;> omega

private theorem reserve_ratio (F : MatchingFamily n m L R)
    (bl : CanSlice n L m q d) (br : CanSlice (n+n) R m q d) :
    ∃ l : Fin L → Bool, ∃ r : Fin R → Bool, ∀ c,
      m ≤ (q*q) * (inside F l r c).length + (q+1)*d ∧
      q*m ≤ q * (outside F l r c).length + 2*m + 2*d := by
  let slots := List.finRange m
  let left (c : Fin n) (i : Fin m) := (F.edge c i).1
  let right (c : Fin n) (i : Fin m) := (F.edge c i).2
  let leftRows (c : Fin n) := slots.map (left c)
  have lnd c : (leftRows c).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange m).imp (F.left_inj c _ _))
  obtain ⟨l, hl⟩ := bl leftRows lnd (by simp [leftRows, slots])
  let kept c := slots.filter (l ∘ left c)
  let allRows (c : Fin n) := slots.map (right c)
  let keptRows (c : Fin n) := (kept c).map (right c)
  let both := Fin.addCases (motive := fun _ : Fin (n+n) => List (Fin R)) allRows keptRows
  have snd (s : List (Fin m)) (c : Fin n) (h : s.Nodup) : (s.map (right c)).Nodup :=
    List.pairwise_map.mpr (h.imp (F.right_inj c _ _))
  have rnd : ∀ i, (both i).Nodup := by
    intro i
    induction i using Fin.addCases with
    | left c => simpa [both, allRows] using snd slots c (List.nodup_finRange m)
    | right c =>
      rw [show both (Fin.natAdd n c) = keptRows c from Fin.addCases_right c]
      exact snd _ c ((List.nodup_finRange m).filter (l ∘ left c))
  have rlen : ∀ i, (both i).length ≤ m := by
    intro i
    induction i using Fin.addCases with
    | left c => simp [both, allRows, slots]
    | right c =>
      rw [show both (Fin.natAdd n c) = keptRows c from Fin.addCases_right c]
      simpa [keptRows, kept, slots] using List.length_filter_le (l ∘ left c) slots
  obtain ⟨r, hr⟩ := br both rnd rlen
  refine ⟨l, r, fun c => ?_⟩
  have hleft := hl c
  have hall := hr (Fin.castAdd n c)
  have hkept := hr (Fin.natAdd n c)
  simp only [both, Fin.addCases_left, allRows, List.filter_map, List.length_map] at hall
  simp only [both, Fin.addCases_right, keptRows, List.filter_map, List.length_map] at hkept
  simp only [leftRows, List.filter_map, List.length_map] at hleft
  change (kept c).length ≤ q*((kept c).filter (r ∘ right c)).length + d ∧ _ at hkept
  have insideEq : (kept c).filter (r ∘ right c) = inside F l r c := by
    simp [kept, slots, inside, left, right, List.filter_filter, Function.comp_def, Bool.and_comm]
  have hcount := union_count slots (l ∘ left c) (r ∘ right c)
  change slots.length ≤ (kept c).length + (slots.filter (r ∘ right c)).length +
    (outside F l r c).length at hcount
  change slots.length ≤ q*(kept c).length + d ∧ q*(kept c).length ≤ slots.length + d at hleft
  rw [insideEq] at hkept
  have sl : slots.length = m := List.length_finRange
  have mulInside := Nat.mul_le_mul_left q hkept.1
  have mulOutside := Nat.mul_le_mul_left q hcount
  rw [sl] at hleft hall hcount mulOutside
  constructor
  · calc
      m ≤ q*(kept c).length + d := hleft.1
      _ ≤ q*(q*(inside F l r c).length + d) + d := Nat.add_le_add_right mulInside d
      _ = _ := by simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  · simp only [Nat.mul_add] at mulOutside
    omega


private theorem exact_reserve (F : MatchingFamily n m L R) (t : Nat)
    (room : 3*(2*n)*m^2 < e^4) :
    ∃ l : Fin L → Bool, ∃ r : Fin R → Bool, ∀ c, let s := 2^t
      m ≤ (s*s)*(inside F l r c).length + (s+1)*((s-1)*e) ∧
      s*m ≤ s*(outside F l r c).length + 2*m + 2*((s-1)*e) := by
  apply reserve_ratio F
  · apply dyadic
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))) room
  · apply dyadic
    simpa only [Nat.two_mul] using room

/-- Every colour retains edges entirely inside the reserve and edges entirely outside it. -/
theorem exists_reserve (F : MatchingFamily n m L R) (room : 3*(2*n)*m^2 < e^4) :
    ∃ l : Fin L → Bool, ∃ r : Fin R → Bool, ∀ c,
      m ≤ 64 * (inside F l r c).length + 63*e ∧
      3*m ≤ 4 * (outside F l r c).length + 7*e := by
  obtain ⟨l,r,h⟩ := exact_reserve F 3 room
  refine ⟨l,r,fun c => ?_⟩
  have hs : m ≤ 64*(inside F l r c).length + 9*(7*e) ∧
      8*m ≤ 8*(outside F l r c).length + 2*m + 2*(7*e) := h c
  omega

/-- Reserving a dyadic fraction on each shore permits an arbitrarily small fixed loss outside. -/
theorem exists_reserve_pow (F : MatchingFamily n m L R) (t : Nat)
    (room : 3*(2*n)*m^2 < e^4) :
    ∃ l : Fin L → Bool, ∃ r : Fin R → Bool, ∀ c, let s := 2^t
      m ≤ (s*s)*(inside F l r c).length + 2*(s*s)*e ∧
      s*m ≤ s*(outside F l r c).length + 2*m + 2*s*e := by
  let s := 2^t
  obtain ⟨l,r,h⟩ := exact_reserve F t room
  have hpos : 1 ≤ s := Nat.two_pow_pos t
  have he₁ : (s+1)*((s-1)*e) ≤ 2*(s*s)*e := by
    have hh := Nat.mul_le_mul (show s+1 ≤ 2*s by omega) (Nat.sub_le s 1)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right e hh
  have he₂ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right e (Nat.sub_le s 1))
  rw [← Nat.mul_assoc] at he₂
  refine ⟨l,r,fun c => ?_⟩
  exact ⟨Nat.le_trans (h c).1 (Nat.add_le_add_left he₁ _),
    Nat.le_trans (h c).2 (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using he₂) _)⟩

end AharoniBerger.Reserve
