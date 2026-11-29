import GrahamPebbling.FactorCheck
import GrahamPebbling.TwoPebbling

namespace GrahamPebbling.FactorCheck

def augmented {n} (C : Fin n → Nat) := totalPebbles (fun v => C v + min 1 (C v))

theorem augmented_eq {n} (C : Fin n → Nat) :
    augmented C = totalPebbles C + supportSize C := by
  unfold augmented totalPebbles supportSize
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
    by_cases h : C x = 0
    · simp [h, ih]
    · have one : min 1 (C x) = 1 := Nat.min_eq_left (by omega)
      simp [h,one,ih]; omega

private theorem mono {n} {A B : Fin n → Nat} (le : ∀ v, A v ≤ B v) :
    augmented A ≤ augmented B := by
  unfold augmented totalPebbles
  induction List.finRange n with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add (le _) (by have := le v; omega)) ih

abbrev Exception {n} (xs : List (Fin n → Nat)) (C : Fin n → Nat) :=
  xs.any (fun x => decide (∀ v, C v ≤ x v)) = true

def checkTwo {n G} {r : Fin n} (ps : Array (Packet G r)) (xs : List (Fin n → Nat))
    (l h : Fin n → Nat) : Test n → Bool
  | .small => decide (augmented h ≤ 16) || decide (Exception xs h)
  | .use j =>
    let a := ps[j / ps.size]?
    let b := ps[j % ps.size]?
    a.any fun p => b.any fun q => decide (∀ u, p.input u + q.input u ≤ l u)
  | .split v k a b =>
    checkTwo ps xs l (set h v k) a && checkTwo ps xs (set l v (k+1)) h b

theorem checkedTwo {n G} {r : Fin n} {ps : Array (Packet G r)} {xs l h}
    (t : Test n) (ok : checkTwo ps xs l h t = true) (C : Fin n → Nat)
    (low : ∀ v, l v ≤ C v) (high : ∀ v, C v ≤ h v) :
    G.RootReachableAt C r 2 ∨ augmented C ≤ 16 ∨ Exception xs C := by
  induction t generalizing l h with
  | small =>
    simp only [checkTwo,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with s | e
    · exact Or.inr (Or.inl (Nat.le_trans (mono high) s))
    · obtain ⟨x,hx,w⟩ := List.any_eq_true.mp e
      have wx : ∀ u, h u ≤ x u := of_decide_eq_true w
      exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨x,hx,decide_eq_true (fun v => Nat.le_trans (high v) (wx v))⟩))
  | use j =>
    obtain ⟨p,q,req⟩ : ∃ p q : Packet G r, ∀ u, p.input u + q.input u ≤ l u := by
      cases e : ps[j / ps.size]? with
      | none => simp [checkTwo,e] at ok
      | some p =>
        cases f : ps[j % ps.size]? with
        | none => simp [checkTwo,e,f] at ok
        | some q => exact ⟨p,q,by simpa [checkTwo,e,f] using ok⟩
    left
    apply reachableAtMonotone ⟨_,joinPackets p.reach q.reach,by simp [pile]⟩
    exact fun u => Nat.le_trans (req u) (low u)
  | split v m a b ha hb =>
    obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : C v ≤ m
    · apply ha wa low _; intro u; by_cases q : u=v <;> simp [set,q,e,high]
    · apply hb wb _ high; intro u; by_cases q : u=v
      · subst u; simp [set]; omega
      · simp [set,q,low]

theorem twoAtRoot {n G} {r : Fin n} (ps : Array (Packet G r)) (xs : List (Fin n → Nat))
    (t : Test n) (ok : checkTwo ps xs (fun _ => 0) (fun _ => 16) t = true)
    (stacks : ∀ u, ∃ j : Fin ps.size, ∀ v, ps[j].input v ≤ pile u 8 v)
    (C : Fin n → Nat) : G.RootReachableAt C r 2 ∨ augmented C ≤ 16 ∨ Exception xs C := by
  by_cases H : ∀ u, C u ≤ 16
  · exact checkedTwo t ok C (by simp) H
  · obtain ⟨u,h⟩ := Classical.not_forall.mp H
    obtain ⟨i,req⟩ := stacks u
    let p := ps[i]
    left
    apply reachableAtMonotone ⟨_,joinPackets p.reach p.reach,by simp [pile]⟩
    intro v; have w := req v
    by_cases e : v = u <;> simp [together,pile,p,e] at w ⊢ <;> omega

end GrahamPebbling.FactorCheck
