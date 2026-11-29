import GracefulTrees.AlphaReverse
import GracefulTrees.Round2Witnesses

namespace GracefulTrees

/-- Path in linear order, rooted d edges from its first end. -/
abbrev junctionPath (d e : Nat) : RootedPattern where
  size := d+e
  root := ⟨d, by omega⟩
  edge := fun i => (i.castSucc, i.succ)

/-- Hub first, followed by the three arms in outward order. -/
abbrev threeArmSpider (a b c : Nat) : RootedPattern where
  size := a+b+c
  root := 0
  edge := fun i => (if i.val = a ∨ i.val = a+b then 0 else i.castSucc, i.succ)

private def decode (P : RootedPattern) (code : Nat) (v : Fin (P.size+1)) : Fin (P.size+1) :=
  Fin.ofNat (P.size+1) ((code >>> (6*v.val)) &&& 63)

private def Good (P : RootedPattern) (code : Nat) : Prop :=
  let f := decode P code
  let w := fun i => edgeWeight (fun v => (f v).val) (P.edge i)
  ((List.finRange (P.size+1)).map f).Nodup ∧ f P.root = 0 ∧
    (∀ i, 0 < w i) ∧ ((List.finRange P.size).map w).Nodup

private instance (P : RootedPattern) (code : Nat) : Decidable (Good P code) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem injOfMap {n : Nat} {α : Type} {f : Fin n → α}
    (h : ((List.finRange n).map f).Nodup) (u v : Fin n) (eq : f u = f v) : u = v := by
  have pair := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h)
  have sep (i j : Fin n) (lt : i.val < j.val) : f i ≠ f j := by
    simpa using pair i.val j.val (by simp) (by simp) lt
  apply Fin.ext
  by_cases lt : u.val < v.val
  · exact False.elim (sep u v lt eq)
  · by_cases gt : v.val < u.val
    · exact False.elim (sep v u gt eq.symm)
    · omega

private def unpack {P : RootedPattern} {code : Nat} (h : Good P code) : RootedLabeling P :=
  ⟨decode P code, injOfMap h.1, h.2.1, h.2.2.1, injOfMap h.2.2.2⟩

private def pathCut (d e : Nat) : Fin (d+e+1) :=
  ⟨if d%2 = 0 then (d+e)/2 else (d+e-1)/2, by split <;> omega⟩

private def pathCode (d e : Nat) := (pathWitnessRow d)[e]?.getD 0

private def Separated (P : RootedPattern) (code c : Nat) : Prop :=
  ∀ i : Fin P.size,
    let x := (decode P code (P.edge i).1).val
    let y := (decode P code (P.edge i).2).val
    (x ≤ c ∧ c < y) ∨ (y ≤ c ∧ c < x)

private instance (P : RootedPattern) (code c : Nat) : Decidable (Separated P code c) :=
  inferInstanceAs (Decidable (∀ _ : Fin P.size, (_ ∧ _) ∨ (_ ∧ _)))

private def PathRow (d : Fin 21) : Prop := ∀ e : Fin 21, (d.val ≠ 2 ∨ e.val ≠ 2) →
  Good (junctionPath d e) (pathCode d e) ∧
  Separated (junctionPath d e) (pathCode d e) (pathCut d e).val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem pathTable : ∀ d, PathRow d := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' apply And.intro
  all_goals unfold PathRow
  all_goals as_aux_lemma => decide +kernel

/-- Lemma A for both end distances at most 20. -/
theorem bounded_junction_alpha (d e : Fin 21) (h : d.val ≠ 2 ∨ e.val ≠ 2) :
    ∃ (F : RootedLabeling (junctionPath d e)) (cut : Fin (d.val+e.val+1)), CrossesCut F cut.val :=
  let cert := pathTable d e h
  ⟨unpack cert.1, pathCut d e, cert.2⟩

private def spiderCode (a b c : Nat) := (spiderWitnessRow a b)[c-b]?.getD 0

private def SpiderRow (a b : Fin 20) : Prop := ∀ c : Fin 20, a.val ≤ b.val → b.val ≤ c.val →
  Good (threeArmSpider (a.val+1) (b.val+1) (c.val+1)) (spiderCode (a.val+1) (b.val+1) (c.val+1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem spiderTable : ∀ a b, SpiderRow a b := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' apply And.intro
  all_goals unfold SpiderRow
  all_goals as_aux_lemma => decide +kernel

/-- Lemma B for sorted positive arm lengths at most 20. -/
def bounded_three_arm_hub_zero (a b c : Fin 20) (hab : a ≤ b) (hbc : b ≤ c) :
    RootedLabeling (threeArmSpider (a.val+1) (b.val+1) (c.val+1)) :=
  unpack (spiderTable a b c hab hbc)

/-- Join the bounded path and three-arm components at their prescribed zero vertices. -/
theorem graceful_bounded_five_arm_join {n : Nat} {T : FinTree n}
    (d e : Fin 21) (hp : d.val ≠ 2 ∨ e.val ≠ 2) (a b c : Fin 20) (hab : a ≤ b) (hbc : b ≤ c)
    (hT : RealizesPattern T ((junctionPath d e).joinAt
      (threeArmSpider (a.val+1) (b.val+1) (c.val+1)) (junctionPath d e).root)) : IsGraceful T := by
  obtain ⟨F, cut, cross⟩ := bounded_junction_alpha d e hp
  exact graceful_zero_alpha_join F (bounded_three_arm_hub_zero a b c hab hbc) cut cross rfl hT

end GracefulTrees
