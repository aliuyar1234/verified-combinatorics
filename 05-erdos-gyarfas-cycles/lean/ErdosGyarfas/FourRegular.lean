import ErdosGyarfas.Claw
import ErdosGyarfas.Strips

namespace ErdosGyarfas.FourRegular

open Local Strips
variable {n : Nat} {G : FinGraph n}

private def pool (bs : List (Fin n × Fin n)) (z : Fin n) := vertices bs ++ [z]

private theorem rootMem {a bs z} (s : Strip G a bs z) : a ∈ pool bs z := by
  cases s <;> simp [pool, vertices]

private def Completion (G : FinGraph n) (a root p q : Fin n) (allowed : List (Fin n)) :=
  ∃ cs, Strip G a cs root ∧ (vertices cs).Nodup ∧ 2 ≤ cs.length ∧
    ∀ u ∈ vertices cs, u ∈ allowed ∨ u = p ∨ u = q

private theorem finish {a b s root p q : Fin n} (ab : Edge G a b) (as_ : Edge G a s)
    (sb : Edge G s b) (br : Edge G b root) (bt : Edge G b q) (qr : Edge G q root)
    (aq : a ≠ q) (sq : s ≠ q) (allowed : List (Fin n)) (ha : a ∈ allowed)
    (hs : s ∈ allowed) (hb : b ∈ allowed) : Completion G a root p q allowed := by
  refine ⟨[(a,s),(b,q)], .step ab as_ sb (.step br bt qr (.nil _)), ?_, by simp, ?_⟩
  · simp [vertices, List.nodup_cons, distinct ab, distinct as_, distinct sb, distinct bt, aq, sq]
  · intro u hu
    simp [vertices] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp_all

private theorem swapCompletion {a root p q : Fin n} {xs : List (Fin n)}
    (h : Completion G a root q p xs) : Completion G a root p q xs := by
  obtain ⟨bs, strip, nd, len, support⟩ := h
  exact ⟨bs, strip, nd, len, fun u hu => (support u hu).imp_right Or.symm⟩

private theorem prepend {a b s root p q : Fin n} {tail : List (Fin n)}
    (ab : Edge G a b) (as_ : Edge G a s) (sb : Edge G s b)
    (nd : (a::s::tail).Nodup) (ap : a ≠ p) (aq : a ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h : Completion G b root p q tail) : Completion G a root p q (a::s::tail) := by
  obtain ⟨bs, strip, simple, len, support⟩ := h
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have miss {v} (hn : v ∉ tail) (hp : v ≠ p) (hq : v ≠ q) : v ∉ vertices bs := by
    intro hv
    exact (support v hv).elim hn (fun hh => hh.elim hp hq)
  refine ⟨(a,s)::bs, .step ab as_ sb strip, ?_, by simp; omega, ?_⟩
  · change (a::s::vertices bs).Nodup
    simp [List.nodup_cons, distinct as_, miss nd.1.2 ap aq, miss nd.2.1 sp sq, simple]
  · intro u hu
    change u ∈ a::s::vertices bs at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp
    rcases List.mem_cons.mp hu with rfl | hu
    · simp
    exact (support u hu).imp_left fun h => by simp [h]

/-- Follow the strip up to the first triangle touching one of the closing ports. -/
private theorem closeOnHit {root p q : Fin n} (hc : ¬G.HasCycleOfLen 4)
    (rp : Edge G root p) (rq : Edge G root q) (pq : Edge G p q)
    {a bs z} (strip : Strip G a bs z) (nd : (pool bs z).Nodup)
    (hr : root ∉ pool bs z) (ap : a ≠ p) (aq : a ≠ q)
    (hit : p ∈ pool bs z ∨ q ∈ pool bs z) : Completion G a root p q (pool bs z) := by
  induction strip with
  | nil => simp [pool, vertices, Ne.symm ap, Ne.symm aq] at hit
  | @step a b s z bs ab as_ sb rest ih =>
    change (a::s::pool bs z).Nodup at nd
    change root ∉ a::s::pool bs z at hr
    change p ∈ a::s::pool bs z ∨ q ∈ a::s::pool bs z at hit
    change Completion G a root p q (a::s::pool bs z)
    have ar : a ≠ root := by intro h; subst a; simp at hr
    have notBoth (pa : Edge G a p) (qa : Edge G a q) : False :=
      ar (Claw.commonUnique hc (distinct pq) (reverse pa) (reverse qa) (reverse rp) (reverse rq))
    have ha : a ∈ a::s::pool bs z := by simp
    have hs : s ∈ a::s::pool bs z := by simp
    have hb : b ∈ a::s::pool bs z := by simp [rootMem rest]
    by_cases bp : b = p
    · subst b
      exact finish ab as_ sb (reverse rp) pq (reverse rq) aq
        (fun h => notBoth ab (h ▸ as_)) _ ha hs hb
    by_cases bq : b = q
    · subst b
      exact swapCompletion (finish ab as_ sb (reverse rq) (reverse pq) (reverse rp) ap
        (fun h => notBoth (h ▸ as_) ab) _ ha hs hb)
    by_cases sp : s = p
    · subst s
      exact finish as_ ab (reverse sb) (reverse rp) pq (reverse rq) aq bq _ ha hb hs
    by_cases sq : s = q
    · subst s
      exact swapCompletion (finish as_ ab (reverse sb) (reverse rq) (reverse pq) (reverse rp)
        ap bp _ ha hb hs)
    apply prepend ab as_ sb nd ap aq sp sq
    apply ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    · intro hh
      exact hr (by simp [hh])
    · exact bp
    · exact bq
    · simpa [Ne.symm ap, Ne.symm aq, Ne.symm sp, Ne.symm sq] using hit

private theorem otherPair {a b s : Fin n} (ab : Edge G a b) (as_ : Edge G a s)
    (sb : Edge G s b) (md : G.MinDegAtLeast 4) (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) :
    ∃ p q, Edge G a p ∧ Edge G a q ∧ Edge G p q ∧ b ≠ p ∧ b ≠ q ∧ s ≠ p ∧ s ≠ q := by
  obtain ⟨p, ap, hp⟩ := neighborOutside (G := G) a [b,s] (Nat.lt_of_lt_of_le (by simp) (md a))
  obtain ⟨q, aq, hq⟩ := neighborOutside (G := G) a [b,s,p] (Nat.lt_of_lt_of_le (by simp) (md a))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp hq
  have bp := Ne.symm hp.1
  have bq := Ne.symm hq.1
  have sp := Ne.symm hp.2
  have sq := Ne.symm hq.2.1
  have choices := Claw.triple cf ab ap aq bp bq (Ne.symm hq.2.2)
  have away {v} (av : Edge G a v) (sv : s ≠ v) : ¬Edge G b v :=
    fun bv => sv (Claw.mateUnique hc ab as_ av (reverse sb) bv)
  exact ⟨p, q, ap, aq, (choices.resolve_left (away ap sp)).resolve_left (away aq sq), bp, bq, sp, sq⟩

private theorem grow (md : G.MinDegAtLeast 4) (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4)
    {a b s z : Fin n} {bs} (ab : Edge G a b) (as_ : Edge G a s) (sb : Edge G s b)
    (rest : Strip G b bs z) (nd : (a::s::pool bs z).Nodup) : G.HasPow2Cycle := by
  obtain ⟨p, q, ap, aq, pq, bp, bq, sp, sq⟩ := otherPair ab as_ sb md cf hc
  by_cases hit : p ∈ pool bs z ∨ q ∈ pool bs z
  · have split := List.nodup_cons.mp nd
    have comp := closeOnHit hc ap aq pq rest (List.nodup_cons.mp split.2).2
      (fun h => split.1 (List.mem_cons_of_mem _ h)) bp bq hit
    obtain ⟨cs, strip, simple, len, _⟩ :=
      prepend ab as_ sb nd (distinct ap) (distinct aq) sp sq comp
    exact closedStrip strip simple len
  simp only [not_or] at hit
  have fresh : (p::q::a::s::pool bs z).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd ⊢
    exact ⟨⟨distinct pq, (distinct ap).symm, sp.symm, hit.1⟩,
      ⟨⟨(distinct aq).symm, sq.symm, hit.2⟩, nd⟩⟩
  exact grow md cf hc (reverse ap) pq (reverse aq) (.step ab as_ sb rest) fresh
termination_by n - (pool bs z).length
decreasing_by
  have bound := nd.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
  simp only [List.length_finRange, List.length_cons] at bound
  change n - ((a::s::pool bs z).length) < n - (pool bs z).length
  simp only [List.length_cons]
  omega

theorem clawFreeMinDegreeFour : Target_ClawFree_MinDeg4 := by
  intro n positive G cf md
  by_cases hc : G.HasCycleOfLen 4
  · exact ⟨4, ⟨2, by decide, rfl⟩, hc⟩
  let v : Fin n := ⟨0, positive⟩
  obtain ⟨a, va, _⟩ := neighborOutside (G := G) v [] (Nat.lt_of_lt_of_le (by simp) (md v))
  obtain ⟨b, vb, hb⟩ := neighborOutside (G := G) v [a] (Nat.lt_of_lt_of_le (by simp) (md v))
  obtain ⟨c, vc, hcs⟩ := neighborOutside (G := G) v [a,b] (Nat.lt_of_lt_of_le (by simp) (md v))
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hcs
  have start {x y} (vx : Edge G v x) (vy : Edge G v y) (xy : Edge G x y) : G.HasPow2Cycle := by
    apply grow md cf hc vx vy (reverse xy) (.nil x)
    simp [pool, vertices, List.nodup_cons, distinct vx, distinct vy, (distinct xy).symm]
  rcases Claw.triple cf va vb vc (Ne.symm hb) (Ne.symm hcs.1) (Ne.symm hcs.2) with e | e | e
  · exact start va vb e
  · exact start va vc e
  · exact start vb vc e

end ErdosGyarfas.FourRegular
