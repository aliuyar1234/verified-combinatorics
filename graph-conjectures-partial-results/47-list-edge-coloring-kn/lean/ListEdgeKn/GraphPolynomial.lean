import ListEdgeKn.GridSum
import ListEdgeKn.Targets

namespace ListEdgeKn.Solution
open Interpolation

private def key {n} (u v : Fin n) := if u < v then (u,v) else (v,u)

private theorem key_symm {n} (u v : Fin n) : key u v = key v u := by
  unfold key
  split <;> split <;> grind

private def keys (n : Nat) := (List.finRange n).flatMap fun u =>
  ((List.finRange n).filter (fun v => u < v)).map (Prod.mk u)

private theorem mem_keys {n} (e : Fin n × Fin n) : e ∈ keys n ↔ e.1 < e.2 := by
  obtain ⟨u,v⟩ := e
  simp [keys, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange]

private theorem distinct_keys (n : Nat) : (keys n).Nodup := by
  unfold keys List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro u hu
    rw [List.pairwise_map]
    simpa using ((List.nodup_finRange n).filter (fun v => decide (u < v)))
  · apply (List.nodup_finRange n).imp
    intro a b hab x hx y hy
    simp only [List.mem_map] at hx hy
    grind

private def spokes {n} (e : Fin n × Fin n) :=
  (((List.finRange n).erase e.1).erase e.2).map fun w => (key w e.1, key w e.2)

private theorem spokes_length {n} (e : Fin n × Fin n) (h : e.1 < e.2) :
    (spokes e).length = n - 2 := by
  have hn : e.2 ≠ e.1 := by grind
  simp only [spokes, List.length_map,
    List.length_erase_of_mem ((List.mem_erase_of_ne hn).mpr (List.mem_finRange _)),
    List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
  omega

private theorem constraints_length (n : Nat) :
    ((keys n).flatMap spokes).length = (keys n).length * (n-2) := by
  suffices h : ∀ es : List (Fin n × Fin n), (∀ e ∈ es, e.1 < e.2) →
      (es.flatMap spokes).length = es.length * (n-2) from h _ (fun e => (mem_keys e).mp)
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro he
    simp [spokes_length e (he e (by simp)), ih (fun a ha => he a (by simp [ha])), Nat.add_mul]
    omega

/-- Balanced coefficient of the complete graph's line-graph polynomial.
For endpoints u < v and a third vertex w the factor is x_{wu} - x_{wv}. -/
def lineCoefficient (n : Nat) : Int :=
  coefficient (n-2) (keys n) [] ((keys n).flatMap spokes)

/-- Weighted common-palette sum. Equal adjacent colors have zero contribution. -/
def coloringSchedule (n : Nat) : Schedule :=
  schedule ((keys n).flatMap spokes) [] (keys n).reverse

def coloringSum (n : Nat) (W : Weights) : Int :=
  runSchedule W (coloringSchedule n) []

theorem coefficient_of_coloring_sum (n : Nat) (W : Weights) (c : Rat)
    (hm : ∀ e ≤ n-2, c * weighted W (fun a => (a : Rat)^e) = if e = n-2 then 1 else 0) :
    (lineCoefficient n : Rat) = c^(keys n).length * (coloringSum n W : Rat) :=
  signed_grid_identity _ _ (distinct_keys n) _ (Nat.le_of_eq (constraints_length n)) W c hm

/-- The balanced integer coefficient certifies list edge-colorability. -/
theorem alon_tarsi_kn (n : Nat) (hn : 2 ≤ n) (hc : lineCoefficient n ≠ 0) :
    KnEdgeChoosable n (n-1) := by
  intro A
  let L (e : Fin n × Fin n) := A.list e.1 e.2
  have hl (e) (he : e ∈ keys n) : (L e).Nodup ∧ n-2 < (L e).length := by
    have hlt := (mem_keys _).mp he
    have hne : e.1 ≠ e.2 := by grind
    have := A.card_ge _ _ hne
    exact ⟨A.nodup _ _ hne, by dsimp [L]; omega⟩
  obtain ⟨x, hx, proper⟩ := color_from_coefficient (n-2) L (keys n) (distinct_keys n) hl
    _ (Nat.le_of_eq (constraints_length n)) hc
  refine ⟨fun u v => x (key u v), fun u v => congrArg x (key_symm u v), ?_, ?_⟩
  · intro u v huv
    by_cases h : u < v
    · exact (by simpa [key, h, L] using hx (u,v) ((mem_keys _).mpr h))
    · have h' : v < u := by grind
      rw [A.symm]
      simpa [key, h, L] using hx (v,u) ((mem_keys _).mpr h')
  · have step (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v < w) :
        x (key u v) ≠ x (key u w) := by
      apply proper (key u v, key u w)
      apply List.mem_flatMap.mpr
      refine ⟨(v,w), (mem_keys _).mpr hvw, List.mem_map.mpr ⟨u, ?_, rfl⟩⟩
      exact (List.mem_erase_of_ne huw).mpr ((List.mem_erase_of_ne huv).mpr (List.mem_finRange _))
    intro u v w huv huw hvw
    if h : v < w then exact step u v w huv huw h
    else exact Ne.symm (step u w v huw huv (by grind))

theorem alon_tarsi_coloring_sum (n : Nat) (hn : 2 ≤ n) (W : Weights) (c : Rat)
    (hc : c ≠ 0)
    (hm : ∀ e ≤ n-2, c * weighted W (fun a => (a : Rat)^e) = if e = n-2 then 1 else 0)
    (hs : coloringSum n W ≠ 0) : KnEdgeChoosable n (n-1) := by
  apply alon_tarsi_kn n hn
  intro hz
  have hh := coefficient_of_coloring_sum n W c hm
  have hy : (coloringSum n W : Rat) ≠ 0 := by exact_mod_cast hs
  have hp : c^(keys n).length ≠ 0 := by
    generalize (keys n).length = t
    induction t with
    | zero => simp
    | succ t ih => rw [Rat.pow_succ]; grind
  rw [hz] at hh
  grind

end ListEdgeKn.Solution
