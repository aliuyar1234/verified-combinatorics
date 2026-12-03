import WoodallConjecture.Targets
import WoodallConjecture.ArcList

namespace WoodallConjecture
open ArcList

private def pairs (n : Nat) : List (Edge n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (Prod.mk u))

private def arcs {n} (G : FinSimpleDigraph n) := (pairs n).filter (fun e => G.adj e.1 e.2)

private theorem belongs {n} (G : FinSimpleDigraph n) (u v) :
    (u,v) ∈ arcs G ↔ G.adj u v = true := by
  simp [arcs, pairs]

private theorem unique {n} (G : FinSimpleDigraph n) : (arcs G).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun h he => h (congrArg Prod.snd he))
  · apply (List.nodup_finRange n).imp
    intro u v huv x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact huv (congrArg Prod.fst eq)

private theorem simple_size {n} (G : FinSimpleDigraph n) (S) :
    (listed (arcs G)).dicutSize S = G.dicutSize S := by
  rw [listed_size, arcs, List.countP_filter, pairs, List.countP_flatMap]
  unfold FinSimpleDigraph.dicutSize
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply, List.countP_map]
  cases h : S u <;> simp [leaves, Function.comp_def, h, List.countP_eq_length_filter, Bool.and_comm]

private theorem simple_cut {n} (G : FinSimpleDigraph n) (S) :
    (listed (arcs G)).IsDicutSet S ↔ G.IsDicutSet S := by
  have adj (i : Fin (arcs G).length) :=
    (belongs G ((arcs G)[i.val]).1 ((arcs G)[i.val]).2).mp (List.getElem_mem i.isLt)
  constructor
  · rintro ⟨⟨i, hs, ht⟩, cl⟩
    refine ⟨⟨_, _, adj i, hs, ht⟩, ?_⟩
    intro u v ha
    obtain ⟨i, hi⟩ := index_of_mem ((belongs G u v).mpr ha)
    simpa [listed, hi] using cl i
  · rintro ⟨⟨u, v, ha, hs, ht⟩, cl⟩
    obtain ⟨i, hi⟩ := index_of_mem ((belongs G u v).mpr ha)
    exact ⟨⟨i, by simpa [listed, hi] using And.intro hs ht⟩, fun j => cl _ _ (adj j)⟩

private theorem toSimple {k} (h : Target_Woodall k) : Target_Woodall_Simple k := by
  classical
  intro n G minCut
  obtain ⟨J, hit, disj⟩ := h _ _ (listed (arcs G)) (fun S hs => by
    rw [simple_size]; exact minCut S ((simple_cut G S).mp hs))
  let P (i : Fin k) (u v : Fin n) := ∃ a : Fin (arcs G).length, (arcs G)[a.val] = (u,v) ∧ J i a = true
  refine ⟨fun i u v => decide (P i u v), ?_, ?_⟩
  · intro i
    constructor
    · intro u v hp
      obtain ⟨a, ha, _⟩ := of_decide_eq_true hp
      apply (belongs G u v).mp
      exact ha ▸ List.getElem_mem a.isLt
    · intro S hs
      obtain ⟨a, ha, hu, hv⟩ := hit i S ((simple_cut G S).mpr hs)
      exact ⟨_, _, decide_eq_true (show P i _ _ from ⟨a, rfl, ha⟩), hu, hv⟩
  · intro i j u v ij hi
    apply decide_eq_false
    rintro ⟨b, hb, hj⟩
    obtain ⟨a, ha, hi⟩ := of_decide_eq_true hi
    have eq : a = b := Fin.ext ((unique G).getElem_inj.mp (ha.trans hb.symm))
    subst b
    simp_all [disj i j a ij hi]

-- Each labelled arc gets its own private vertex linked in both directions to its tail.
private abbrev base {n} (m) (u : Fin n) := u.castAdd m
private abbrev port {m} (n) (a : Fin m) := a.natAdd n
private def join {n m} {α : Type} (f : Fin n → α) (g : Fin m → α) : Fin (n+m) → α :=
  Fin.addCases (motive := fun _ => α) f g

@[local simp] private theorem join_base {n m α} (f : Fin n → α) (g : Fin m → α) (u) :
    join f g (base m u) = f u := Fin.addCases_left _
@[local simp] private theorem join_port {n m α} (f : Fin n → α) (g : Fin m → α) (a) :
    join f g (port n a) = g a := Fin.addCases_right _

private def blown {n m} (D : FinMultiDigraph n m) : FinSimpleDigraph (n+m) where
  adj := join (fun u => join (fun _ => false) (fun a => u == D.src a))
    (fun a => join (fun v => (v == D.src a) || (v == D.dst a)) (fun _ => false))
  loopless := by apply Fin.addCases <;> intro <;> simp

private def lifted {n m} (D : FinMultiDigraph n m) (S : Fin n → Bool) :=
  join S (fun a => S (D.src a))

private theorem backArc {n m} {D : FinMultiDigraph n m} {S : Fin (n+m) → Bool}
    (hs : (blown D).IsDicutSet S) (a) : S (port n a) = S (base m (D.src a)) := by
  have p := hs.2 (base m (D.src a)) (port n a) (by simp [blown])
  have q := hs.2 (port n a) (base m (D.src a)) (by simp [blown])
  cases h : S (port n a) <;> cases g : S (base m (D.src a)) <;> simp_all

private theorem crossing {n m} {D : FinMultiDigraph n m} {S : Fin n → Bool} (u v)
    (ha : (blown D).adj u v = true) (hs : lifted D S u = true) (ht : lifted D S v = false) :
    ∃ a, u = port n a ∧ v = base m (D.dst a) ∧ S (D.src a) = true ∧ S (D.dst a) = false := by
  revert ha hs ht
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp [blown, lifted] <;> grind

private theorem blown_cut {n m} (D : FinMultiDigraph n m) (S) :
    (blown D).IsDicutSet (lifted D S) ↔ D.IsDicutSet S := by
  constructor
  · rintro ⟨⟨u, v, ha, hs, ht⟩, cl⟩
    obtain ⟨a, _, _, hs, ht⟩ := crossing u v ha hs ht
    refine ⟨⟨a, hs, ht⟩, ?_⟩
    intro e
    simpa [lifted] using cl (port n e) (base m (D.dst e)) (by simp [blown])
  · rintro ⟨⟨a, hs, ht⟩, cl⟩
    refine ⟨⟨port n a, base m (D.dst a), by simp [blown], by simpa [lifted] using hs,
      by simpa [lifted] using ht⟩, ?_⟩
    intro u v
    induction u using Fin.addCases <;> induction v using Fin.addCases <;>
      simp [blown, lifted] <;> grind

private theorem range_sum {n m} (f : Fin (n+m) → Nat) :
    ((List.finRange (n+m)).map f).sum =
      ((List.finRange n).map (fun u => f (base m u))).sum +
      ((List.finRange m).map (fun a => f (port n a))).sum := by
  simp only [List.finRange, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_add (n := n) (m := m), List.sum_append]
  rfl

private theorem sum_indicator {α} (L : List α) (p : α → Bool) :
    (L.map fun a => if p a then 1 else 0).sum = L.countP p := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

private theorem range_count {n m} (p : Fin (n+m) → Bool) :
    (List.finRange (n+m)).countP p =
      (List.finRange n).countP (fun u => p (base m u)) +
      (List.finRange m).countP (fun a => p (port n a)) := by
  simpa only [← sum_indicator] using range_sum (fun x => if p x then 1 else 0)

private theorem blown_size {n m} (D : FinMultiDigraph n m) (S) :
    (blown D).dicutSize (lifted D S) = D.dicutSize S := by
  rw [FinSimpleDigraph.dicutSize, range_sum]
  simp only [← List.countP_eq_length_filter, range_count, lifted, blown, join_base, join_port]
  have zero (u : Fin n) (hu : S u = true) :
      (List.finRange m).countP (fun a => (u == D.src a) && !S (D.src a)) = 0 := by
    simp [List.countP_eq_length_filter, List.filter_eq_nil_iff]
    grind
  have one (a : Fin m) (ha : S (D.src a) = true) :
      (List.finRange n).countP (fun v => ((v == D.src a) || (v == D.dst a)) && !S v)
        = if S (D.dst a) then 0 else 1 := by
    cases hd : S (D.dst a)
    · rw [show (fun v => ((v == D.src a) || (v == D.dst a)) && !S v) = (fun v => v == D.dst a) by
        funext v; apply Bool.eq_iff_iff.mpr; simp; grind]
      exact List.nodup_iff_count_of_mem.mp (List.nodup_finRange n) _ (List.mem_finRange _)
    · simp [List.countP_eq_length_filter, List.filter_eq_nil_iff]
      grind
  rw [FinMultiDigraph.dicutSize, ← List.countP_eq_length_filter]
  have erase (u : Fin n) : (if S u then (List.finRange m).countP
      (fun a => (u == D.src a) && !S (D.src a)) else 0) = 0 := by
    cases hu : S u <;> simp [zero, hu]
  simp only [Bool.false_and, List.countP_false, Function.const_apply, Nat.zero_add, Nat.add_zero, erase]
  have sum_zero (L : List (Fin n)) : (L.map fun _ => (0:Nat)).sum = 0 := by
    induction L <;> simp_all
  rw [sum_zero, Nat.zero_add]
  conv => rhs; rw [← sum_indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases ha : S (D.src a) <;> simp [ha, one]
  cases S (D.dst a) <;> rfl

private theorem toMulti {k} (h : Target_Woodall_Simple k) : Target_Woodall k := by
  intro n m D minCut
  have minBlown : (blown D).MinDicutAtLeast k := by
    intro S cut
    let T := fun u => S (base m u)
    have eq : S = lifted D T := by
      funext u
      induction u using Fin.addCases with
      | left u => simp [lifted, T]
      | right a => simpa [lifted, T] using backArc cut a
    rw [eq, blown_size]
    exact minCut T ((blown_cut D T).mp (eq ▸ cut))
  obtain ⟨J, hit, disj⟩ := h _ (blown D) minBlown
  refine ⟨fun c a => J c (port n a) (base m (D.dst a)), ?_, fun i j a => disj i j _ _⟩
  intro c S cut
  obtain ⟨u, v, mem, hs, ht⟩ := (hit c).2 _ ((blown_cut D S).mpr cut)
  obtain ⟨a, rfl, rfl, hs, ht⟩ := crossing _ _ ((hit c).1 _ _ mem) hs ht
  exact ⟨a, mem, hs, ht⟩

theorem simple_equivalence (k : Nat) : Target_Woodall k ↔ Target_Woodall_Simple k :=
  ⟨toSimple, toMulti⟩

theorem general_simple_equivalence : Target_Woodall_General ↔ Target_Woodall_Simple_General :=
  ⟨fun h k => (simple_equivalence k).mp (h k), fun h k => (simple_equivalence k).mpr (h k)⟩

end WoodallConjecture
