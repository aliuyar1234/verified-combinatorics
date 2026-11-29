import RamseyMult.Blowup

namespace RamseyMult.Cayley
open RamseyMult.Blowup (sumFin)

private theorem sum_vertices (xs : List (Fin n)) (h : xs.Nodup) :
    sumFin n (fun v => if v ∈ xs then 1 else 0) = xs.length := by
  unfold sumFin
  induction xs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons a xs ih =>
    have ha := (List.nodup_cons.mp h).1
    have hv (v : Fin n) : (if v ∈ a::xs then 1 else 0) =
        (if v=a then 1 else 0) + (if v∈xs then 1 else 0) := by
      by_cases h1 : v=a <;> by_cases h2 : v∈xs <;> simp_all
    simp only [hv]
    have lin (l : List (Fin n)) : (l.map (fun v => (if v=a then 1 else 0) + (if v∈xs then 1 else 0))).sum =
        l.count a + (l.map (fun v => if v∈xs then 1 else 0)).sum := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
        by_cases he : x=a <;> simp [he] <;> omega
    rw [lin, ih (List.nodup_cons.mp h).2]
    have hc : (List.finRange n).count a = 1 :=
      (List.nodup_finRange n).count_of_mem (List.mem_finRange a)
    simp [hc, Nat.add_comm]

private theorem sum_commute (ls : List α) (vs : List β) (f : α → β → Nat) :
    (ls.map (fun x => (vs.map (f x)).sum)).sum =
    (vs.map (fun v => (ls.map (fun x => f x v)).sum)).sum := by
  induction ls with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction vs with
    | nil => simp
    | cons v vs iv => simp only [List.map_cons, List.sum_cons]; omega

/-- Double counting incidences. A translation and its inverse induce a
    permutation of the unordered cliques; its image contains the identity
    precisely when the original clique contains the specified vertex. -/
theorem clique_incidence {m k : Nat} (identity : Fin m) (cliques : List (List (Fin m)))
    (size : ∀ c ∈ cliques, c.length = k) (distinct : ∀ c ∈ cliques, c.Nodup)
    (trans : ∀ v : Fin m, ∃ move : List (Fin m) → List (Fin m),
      (cliques.map move).Perm cliques ∧ ∀ c ∈ cliques, (identity ∈ move c ↔ v ∈ c)) :
    k * cliques.length = m * (cliques.map (fun c => if identity ∈ c then 1 else 0)).sum := by
  let pin (v : Fin m) := (cliques.map (fun c => if v ∈ c then 1 else 0)).sum
  have eqpin (v : Fin m) : pin v = pin identity := by
    obtain ⟨move, hp, hm⟩ := trans v
    have h := (hp.map (fun c => if identity ∈ c then 1 else 0)).sum_nat
    rw [List.map_map] at h
    unfold pin
    rw [← h]
    congr 1
    apply List.map_congr_left
    intro c hc
    simp [Function.comp, hm c hc]
  have inner (c) (hc : c ∈ cliques) : ((List.finRange m).map
      (fun v => if v ∈ c then 1 else 0)).sum = k := (sum_vertices c (distinct c hc)).trans (size c hc)
  have hs := sum_commute cliques (List.finRange m) (fun c v => if v ∈ c then 1 else 0)
  rw [List.map_congr_left inner] at hs
  change _ = ((List.finRange m).map pin).sum at hs
  rw [show pin = fun _ => pin identity from funext eqpin] at hs
  simpa [List.map_const',List.sum_replicate_nat,pin,Nat.mul_comm] using hs

end RamseyMult.Cayley
