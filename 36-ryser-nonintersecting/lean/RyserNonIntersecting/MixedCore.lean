import RyserNonIntersecting.Residual

namespace RyserNonIntersecting.MixedCore
open PartiteHypergraph

/-- Rows for the q=3 case of the two-plane construction of Bishnoi and Pepe. -/
def entries : List (List Nat) := [
  [0,0,0,0],[1,0,1,2],[1,1,2,0],[1,2,0,1],[2,0,2,1],[2,1,0,2],[2,2,1,0],
  [0,3,3,3],[0,4,4,4],[3,3,4,5],[3,5,3,4],[4,3,5,4],[4,4,3,5],[3,0,0,0],[5,3,3,4]]

def entry (a : Fin 15) (p : Fin 4) : Fin 6 :=
  ⟨((entries[a.val]?.getD [])[p.val]?.getD 0) % 6,Nat.mod_lt _ (by decide)⟩

/-- One six-cover for each of the six choices of two parts. -/
def queries : List (List (Fin 4 × Fin 6)) := [
  [(1,0),(1,3),(1,4),(1,1),(1,2),(0,3)],
  [(2,0),(2,3),(2,4),(2,1),(2,2),(0,4)],
  [(3,0),(0,0),(0,1),(0,2),(3,4),(3,5)],
  [(1,0),(1,3),(1,4),(1,1),(1,2),(2,3)],
  [(1,0),(1,3),(3,4),(1,1),(1,2),(1,4)],
  [(2,0),(2,3),(3,4),(2,1),(2,2),(2,4)]]

private def blocks (x : Fin 4 → Fin 7) (a b : Fin 15) : Prop :=
  ∀ p, entry a p ≠ entry b p ∧ (entry a p).castSucc ≠ x p ∧ (entry b p).castSucc ≠ x p

private instance (x a b) : Decidable (blocks x a b) := inferInstanceAs (Decidable (∀ _, _))

private def tuple (u v w z : Fin 7) (i : Fin 4) : Fin 7 := [u,v,w,z][i.val]

set_option maxHeartbeats 0 in
private theorem checked : ∀ u v w z : Fin 7,
    let x := tuple u v w z
    (∀ Q ∈ queries, ∃ s ∈ Q, x s.1 = s.2.castSucc) ∨ ∃ a b, blocks x a b := by
  decide +kernel

structure Embedding (H : PartiteHypergraph 4 m) where
  label : Fin 4 → Fin 6 → Nat
  injective : ∀ p u v, label p u = label p v → u = v
  row : Fin 15 → Fin m
  spec : ∀ a p, H.edge (row a) p = label p (entry a p)

/-- Each listed query covers every possible extension that preserves matching number two. -/
theorem cover_extension {H : PartiteHypergraph 4 m} (E : Embedding H) (hm : H.MatchingAtMost 2)
    {Q} (hq : Q ∈ queries) (e : Fin m) : ∃ s ∈ Q, H.edge e s.1 = E.label s.1 s.2 := by
  classical
  let seen (p : Fin 4) := ∃ v, H.edge e p = E.label p v
  let x (p : Fin 4) : Fin 7 := if h : seen p then h.choose.castSucc else 6
  have rel (p v) : x p = v.castSucc ↔ H.edge e p = E.label p v := by
    by_cases h : seen p
    · have hs := h.choose_spec
      simp only [x,dite_eq_left h,Fin.castSucc_inj]
      exact ⟨fun eq => eq ▸ hs,fun eq => E.injective _ _ _ (hs.symm.trans eq)⟩
    · have n : (6 : Fin 7) ≠ v.castSucc := by intro eq; have := congrArg Fin.val eq; simp at this; omega
      simp only [x,dite_eq_right h,n,false_iff]
      exact fun eq => h ⟨v,eq⟩
  have same : tuple (x 0) (x 1) (x 2) (x 3) = x := by
    funext p
    have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  have test := checked (x 0) (x 1) (x 2) (x 3)
  dsimp only at test
  rw [same] at test
  rcases test with all | ⟨a,b,miss⟩
  · obtain ⟨s,hs,eq⟩ := all Q hq
    exact ⟨s,hs,(rel _ _).1 eq⟩
  · exfalso
    apply hm
    let f (i : Fin 3) := if i = 0 then e else if i = 1 then E.row a else E.row b
    refine ⟨f,?_⟩
    intro i j ne ⟨p,eq⟩
    have h := miss p
    have inj := E.injective p (entry a p) (entry b p)
    have ha := rel p (entry a p)
    have hb := rel p (entry b p)
    have cases3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      simp_all [f,E.spec] <;> grind

end RyserNonIntersecting.MixedCore
