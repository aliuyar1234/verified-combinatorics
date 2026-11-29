import GrahamPebbling.Embedding
import GrahamPebbling.PrismExceptional
import GrahamPebbling.FactorTwo

namespace GrahamPebbling
open FactorCheck

theorem totalMono {n} {A B : Fin n → Nat} (le : ∀ v, A v ≤ B v) :
    totalPebbles A ≤ totalPebbles B := by
  unfold totalPebbles; induction List.finRange n with
  | nil => simp
  | cons v vs ih => simpa only [List.sum_cons,List.map_cons] using Nat.add_le_add (le _) ih

private theorem prismTotal (C : Fin 16 → Nat) :
    totalPebbles C = totalPebbles (fun u => C (inner u)) + totalPebbles (fun u => C (outer u)) := by
  have order : List.finRange 16 = (List.finRange 8).map inner ++ (List.finRange 8).map outer := by decide
  simp [totalPebbles,order,List.map_map,Function.comp_def]

private theorem countLayers (A B : Fin 8 → Nat) (tot : 16 ≤ totalPebbles A + totalPebbles B)
    (few : totalPebbles (fun u => A u + B u / 2) < 8) : 18 ≤ augmented B := by
  have count (vs : List (Fin 8)) :
      2*(vs.map A).sum + 2*(vs.map B).sum ≤
        2*(vs.map fun v => A v+B v/2).sum + (vs.map fun v => B v+min 1 (B v)).sum := by
    induction vs with
    | nil => simp
    | cons u vs ih =>
      simp only [List.map_cons,List.sum_cons]
      by_cases h : B u=0
      · simp [h]; omega
      · have e : min 1 (B u) = 1 := Nat.min_eq_left (by omega)
        rw [e]; omega
  have h := count (List.finRange 8)
  unfold totalPebbles at few tot; unfold augmented totalPebbles; omega

private theorem augmentExt {n} {B E : Fin n → Nat} (le : ∀ v, B v ≤ E v)
    (ge : augmented E ≤ augmented B) : B=E := by
  have all (vs : List (Fin n)) :
      (vs.map fun v => B v + min 1 (B v)).sum ≤ (vs.map fun v => E v + min 1 (E v)).sum ∧
      ((vs.map fun v => E v + min 1 (E v)).sum ≤ (vs.map fun v => B v + min 1 (B v)).sum →
        ∀ v ∈ vs, B v = E v) := by
    induction vs with
    | nil => simp
    | cons u vs ih =>
      have h := le u
      have m : min 1 (B u) ≤ min 1 (E u) := by omega
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      constructor
      · omega
      · intro k v hv; rcases hv with rfl | ht
        · omega
        · exact ih.2 (by omega) v ht
  exact funext fun v => (all (List.finRange n)).2 ge v (List.mem_finRange _)

private theorem exceptionalEq {B : Fin 8 → Nat} {r} (force : 18 ≤ augmented B)
    (h : Exception (lemkeExceptions r) B) : r = 1 ∧ B = violatingPile := by
  have maxima : ∀ i : Fin 8, (lemkeExceptions i).all (fun E =>
    decide (augmented E ≤ 18 ∧ (18 ≤ augmented E → i=1 ∧ ∀ v, E v = violatingPile v))) = true := by decide
  obtain ⟨E,mem,q⟩ := List.any_eq_true.mp h
  have le : ∀ v, B v ≤ E v := of_decide_eq_true q
  have info : augmented E ≤ 18 ∧ (18 ≤ augmented E → r=1 ∧ ∀ v, E v = violatingPile v) :=
    of_decide_eq_true (List.all_eq_true.mp (maxima _) _ mem)
  have eq := augmentExt le (by omega)
  subst B
  obtain ⟨rr,ee⟩ := info.2 force
  exact ⟨rr,funext ee⟩

/-- In a prism, either the center can solve after collecting all opposite pairs,
or the opposite layer can deliver two. The single remaining placement uses
the finite packet certificate. -/
theorem prismBound (r : Fin 8) (C : Fin 16 → Nat) (mass : 16 ≤ totalPebbles C) :
    lemkePrism.RootSolvable C (inner r) := by
  let A := fun u => C (inner u)
  let B := fun u => C (outer u)
  have fi : ∀ a b, inner a = inner b → a=b := by decide
  have gi : ∀ a b, outer a = outer b → a=b := by decide
  have dis : ∀ a b, inner a ≠ outer b := by decide
  have crossing : ∀ i, lemkePrism.adj (outer i) (inner i) = true := by decide
  by_cases enough : 8 ≤ totalPebbles (fun u => A u + B u / 2)
  · obtain ⟨D,p,eq⟩ := collapseMatching inner outer fi gi dis crossing C
    have h := lemke1_pebbling_le_8 _ r enough
    obtain ⟨E,q,k⟩ := copyDelivery (H := lemkePrism) inner fi (by decide) h
      (C := D) (fun u => Nat.le_of_eq (eq u).symm)
    exact ⟨E,reachTrans p q,k⟩
  · have size : 16 ≤ totalPebbles A + totalPebbles B := (prismTotal C) ▸ mass
    have force := countLayers A B size (by omega)
    have two := lemkeTwoExceptions B r (by rw [← augmented_eq]; omega)
    rcases two with win | exc
    · obtain ⟨D,p,k⟩ := copyDelivery (H := lemkePrism) outer gi (by decide) win (C := C) (fun _ => Nat.le_refl _)
      have q := batchAt (crossing r) D 1 k
      exact ⟨_,reachTrans p q,by simp [dis]⟩
    · obtain ⟨rfl,special⟩ := exceptionalEq force exc
      apply prismExceptional C _ _ mass
      · intro v
        by_cases innerSide : v.val < 8
        · simp [prismLo,innerSide]
        · let u : Fin 8 := ⟨v.val%8,by omega⟩
          have eq : outer u = v := Fin.ext (by simp [outer,u]; omega)
          simpa [prismLo,innerSide,u,B,eq] using Nat.le_of_eq (congrFun special u).symm
      · intro v
        by_cases innerSide : v.val < 8
        · let u : Fin 8 := ⟨v.val,innerSide⟩
          have hu : A u ≤ totalPebbles (fun i => A i+B i/2) := by
            have mem : A u+B u/2 ∈ (List.finRange 8).map (fun i => A i+B i/2) :=
              List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩
            have single (xs : List Nat) (a : Nat) (hp : a ∈ xs) : a ≤ xs.sum := by
              induction xs with
              | nil => simp at hp
              | cons v vs ih => simp only [List.mem_cons] at hp; simp only [List.sum_cons]; rcases hp with rfl | hp <;> first | omega | exact Nat.le_trans (ih hp) (by omega)
            have le := single _ _ mem
            unfold totalPebbles; omega
          simpa [prismHi,innerSide,A,inner,u] using (show A u ≤ 16 by omega)
        · let u : Fin 8 := ⟨v.val%8,by omega⟩
          have eq : outer u = v := Fin.ext (by simp [outer,u]; omega)
          simpa [prismHi,prismLo,innerSide,u,B,eq] using Nat.le_of_eq (congrFun special u)

end GrahamPebbling
