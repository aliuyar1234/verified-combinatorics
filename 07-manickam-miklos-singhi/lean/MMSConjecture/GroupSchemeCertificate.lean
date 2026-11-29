import MMSConjecture.GroupSchemeMasks
import MMSConjecture.GroupSchemeDual

namespace MMSConjecture.GroupScheme

abbrev Context (d : Design) := List (Box d.pairs d.singles) × List (Box d.pairs d.singles)

def Excludes (d : Design) (pos neg : List (Box d.pairs d.singles)) : Prop :=
  ∀ (a : Fin d.pairs → Int) (b : Fin d.singles → Int), Descending a → Descending b →
    0≤totalSum a+totalSum b → ¬d.target≤score d a b →
    (∀ e∈pos,0≤weight a b e) → (∀ e∈neg,weight a b e<0) → False

inductive Certificate (d : Design) where
  | stored
  | split (e : Box d.pairs d.singles) (positive negative : Certificate d)
  | leaf (negative positive : List (Row d.pairs d.singles)) (baseline : Nat)

def Certificate.check {d : Design} (saved : List (Context d)) (m : List Nat) (pos neg : List (Box d.pairs d.singles)) : Certificate d → Bool
  | .stored => saved.contains (pos,neg)
  | .split e left right =>
      left.check saved (addMask d m e) (e::pos) neg && right.check saved m pos (e::neg)
  | .leaf ns ps base =>
      ns.all (fun r => neg.contains r.2 || decide (d.target≤estimate d (addMask d m r.2))) &&
      ps.all (fun r => pos.contains r.2) && dual ns ps base

def Solved {d : Design} (saved : List (Context d)) := ∀ z∈saved,Excludes d z.1 z.2

theorem solved_nil {d : Design} : Solved (d:=d) [] := by intro z hz; simp at hz

theorem solved_cons {d : Design} {p q : List (Box d.pairs d.singles)} {saved : List (Context d)} (ok : Excludes d p q) (rest : Solved saved) :
    Solved ((p,q)::saved) := by
  intro z h; rcases List.mem_cons.mp h with rfl|h
  · exact ok
  · exact rest z h

theorem verify (d : Design) (hyp : Admissible d) (saved : List (Context d)) (solved : Solved saved)
    (pos neg : List (Box d.pairs d.singles)) (tree : Certificate d) (ok : tree.check saved (unionMasks d pos) pos neg) : Excludes d pos neg := by
  induction tree generalizing pos neg with
  | stored => exact solved (pos,neg) (List.contains_iff_mem.mp ok)
  | split e left right hl hr =>
    simp only [Certificate.check,Bool.and_eq_true,add_union] at ok
    intro a b ha hb ht hno hp hn
    by_cases h : 0≤weight a b e
    · apply hl (e::pos) neg ok.1 a b ha hb ht hno _ hn
      intro v hv; rcases List.mem_cons.mp hv with rfl|hv <;> first | exact h | exact hp v hv
    · apply hr pos (e::neg) ok.2 a b ha hb ht hno hp
      intro v hv; rcases List.mem_cons.mp hv with rfl|hv <;> first | exact Int.lt_of_not_ge h | exact hn v hv
  | leaf ns ps base =>
    intro a b ha hb ht hno hp hn
    simp only [Certificate.check,Bool.and_eq_true,List.all_eq_true] at ok
    apply dual_false d hyp ha hb ht ns ps base _ _ ok.2
    · intro r hr
      have sign := ok.1.1 r hr
      simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at sign
      rcases sign with explicit|enough
      · exact hn r.2 explicit
      · exact forced d hyp ha hb hno pos hp r.2 enough
    · intro r hr; exact hp r.2 (List.contains_iff_mem.mp (ok.1.2 r hr))

theorem proves (d : Design) (hyp : Admissible d) (root : Excludes d [] []) : MMSHolds (2*d.pairs+d.singles) 8 := by
  apply of_sorted_score d hyp
  intro a b ha hb ht; apply Classical.byContradiction; intro hno
  exact root a b ha hb ht hno (by simp) (by simp)

end MMSConjecture.GroupScheme
