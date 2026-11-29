import GrahamPebbling.Box
import GrahamPebbling.Obstruction

namespace GrahamPebbling.FactorCheck

/-- A certified pebble, assembled from two other pebbles at the sending endpoint. -/
inductive Packet {n : Nat} (G : FinGraph n) : Fin n → Type where
  | stock (v) : Packet G v
  | send {v w} (edge : G.adj v w = true) (a b : Packet G v) : Packet G w

def Packet.input {n G} {v : Fin n} : Packet G v → Fin n → Nat
  | .stock u => pile u 1
  | .send _ a b => together a.input b.input

private theorem trans {n} {G : FinGraph n} {A B C} (p : G.PebbleReach A B)
    (q : G.PebbleReach B C) : G.PebbleReach A C := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

theorem Packet.reach {n G} {v : Fin n} (p : Packet G v) :
    G.PebbleReach p.input (pile v 1) := by
  induction p with
  | stock => exact .refl _
  | send e a b ha hb =>
    apply trans (joinPackets ha hb)
    exact routeBatch (.cons e (.nil _)) 1

/-- The split tree checks coordinate intervals. Each terminal box either has too
few pebbles or contains the input of a packet at its lower corner. -/
inductive Test (n : Nat) where
  | small
  | use (packet : Nat)
  | split (v : Fin n) (k : Nat) (l h : Test n)

def set {n} (f : Fin n → Nat) (v : Fin n) (k : Nat) :=
  fun u => if u=v then k else f u

def check {n G} {r : Fin n} (ps : Array (Packet G r)) (size : Nat)
    (l h : Fin n → Nat) : Test n → Bool
  | .small => decide (totalPebbles h < size)
  | .use j => (ps[j]?).any fun p => decide (∀ u, p.input u ≤ l u)
  | .split v k a b => check ps size l (set h v k) a && check ps size (set l v (k+1)) h b

theorem checked {n G} {r : Fin n} {ps : Array (Packet G r)} {k l h}
    (t : Test n) (ok : check ps k l h t = true) (C : Fin n → Nat)
    (low : ∀ v, l v ≤ C v) (high : ∀ v, C v ≤ h v) (mass : k ≤ totalPebbles C) :
    G.RootSolvable C r := by
  induction t generalizing l h with
  | small =>
    have small : totalPebbles h < k := of_decide_eq_true ok
    have mono (xs : List (Fin n)) : (xs.map C).sum ≤ (xs.map h).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (high x) ih
    have H := mono (List.finRange n)
    change totalPebbles C ≤ totalPebbles h at H
    omega
  | use j =>
    obtain ⟨p,w⟩ : ∃ p : Packet G r, ∀ u, p.input u ≤ l u := by
      cases e : ps[j]? with
      | none => simp [check,e] at ok
      | some p => exact ⟨p,by simpa [check,e] using ok⟩
    apply rootMonotone ⟨_,p.reach,by simp [pile]⟩
    intro u
    exact Nat.le_trans (w u) (low u)
  | split v m a b ha hb =>
    obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : C v ≤ m
    · apply ha wa low _; intro u; by_cases q : u=v <;> simp [set,q,e,high]
    · apply hb wb _ high; intro u; by_cases q : u=v
      · subst u; simp [set]; omega
      · simp [set,q,low]

theorem atRoot {n G} {r : Fin n} (ps : Array (Packet G r)) (k : Nat) (t : Test n)
    (h : check ps k (fun _ => 0) (fun _ => k) t = true) :
    ∀ C, k ≤ totalPebbles C → G.RootSolvable C r :=
  fun C mass => boundedSuffices (fun A cap hk => checked t h A (by simp) cap hk) C mass

end GrahamPebbling.FactorCheck

namespace GrahamPebbling.BoxProof

theorem packetLeaf {n G} {r : Fin n} {k l h} (p : FactorCheck.Packet G r)
    (fits : ∀ v, p.input v ≤ l v) : Reject G r k l h := by
  intro C low _ _ fail
  exact fail (rootMonotone ⟨_,p.reach,by simp [pile]⟩ (fun v => Nat.le_trans (fits _) (low _)))

end GrahamPebbling.BoxProof
