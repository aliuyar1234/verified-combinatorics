import AharoniBerger.Five

namespace AharoniBerger.SixBoard

abbrev Row := Fin 5 → Fin 7 → Fin 7
abbrev Cell := Fin 5 × Fin 7 × Fin 7

def Win (f : Row) : Prop := ∃ (p : Fin 5 → Fin 7) (z : Fin 7),
  Function.Injective p ∧ Function.Injective (fun c => f c (p c)) ∧
  ∀ c, z ≠ p c ∧ z ≠ f c (p c)

def code (a : Cell) := 49*a.1.val + 7*a.2.1.val + a.2.2.val

def Real (s : Nat) (f : Row) := ∀ a : Cell, s.testBit (code a) → f a.1 a.2.1 = a.2.2

def add (s : Nat) (a : Cell) := s ||| 2 ^ code a

theorem real_add {s : Nat} {f : Row} {a : Cell} (h : Real s f) (ha : f a.1 a.2.1 = a.2.2) : Real (add s a) f := by
  intro b hb
  simp only [add, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | eq
  · exact h b hb
  · have : a = b := by
      rcases a with ⟨c,x,y⟩
      rcases b with ⟨d,u,v⟩
      simp only [code] at eq
      have hc : c.val = d.val := by omega
      have hx : x.val = u.val := by omega
      have hy : y.val = v.val := by omega
      exact Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext hx) (Fin.ext hy))
    exact this ▸ ha

def vertex (n : Nat) : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩
def color (n : Nat) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩
def digit (v : Nat) (c : Fin 5) := vertex (v / 7^c.val)

def cell (v : Nat) : Cell := (color (v/49), vertex (v/7), vertex v)

def splitCell (q : Nat) (k : Fin 7) : Cell :=
  (color (q/7), if q < 35 then vertex q else k, if q < 35 then k else vertex q)

def conflict (s : Nat) (v : Nat) : Bool :=
  let a := cell (v / 245)
  let b := cell v
  decide (s.testBit (code a) ∧ s.testBit (code b) ∧ a.1 = b.1 ∧
    ((a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨ (a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2)))

def witness (s : Nat) (v : Nat) : Bool :=
  let x := digit (v / 7)
  let y := digit (v / 7^6)
  let z := vertex v
  decide ((∀ c : Fin 5, s.testBit (code (c,x c,y c)) ∧ z ≠ x c ∧ z ≠ y c) ∧
    (∀ c d, x c = x d → c = d) ∧ (∀ c d, y c = y d → c = d))

/-- A branch records a cell query or an inverse query followed by seven child offsets.
Leaves identify two incompatible observations or give an explicit rainbow. -/
def readWord (data : Array Nat) (i : Nat) : Nat :=
  ((data[i / 32]?.getD 0) >>> (40 * (i % 32))) % (2^40)

def anchors (v : Nat) : Nat :=
  (List.finRange 5).foldl (fun s c => add s (c,c.castLE (by decide),digit v c)) 0

def check (tape : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, i, s =>
    let w := tape i
    if w % 3 = 1 then conflict s (w/3)
    else if w % 3 = 2 then witness s (w/3)
    else (List.finRange 7).all fun k =>
      check tape fuel (tape (i+1+k.val)) (add s (splitCell (w/3) k))

def Handles (s : Nat) := ∀ f : Row, (∀ c, Function.Injective (f c)) →
  (∀ c, Function.Surjective (f c)) → Real s f → Win f

theorem split_handles (q s : Nat)
    (h0 : Handles (add s (splitCell q 0)))
    (h1 : Handles (add s (splitCell q 1)))
    (h2 : Handles (add s (splitCell q 2)))
    (h3 : Handles (add s (splitCell q 3)))
    (h4 : Handles (add s (splitCell q 4)))
    (h5 : Handles (add s (splitCell q 5)))
    (h6 : Handles (add s (splitCell q 6)))
    : Handles s := by
  intro f hi ho hr
  have all : ∀ k, Handles (add s (splitCell q k)) := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h0,h1,h2,h3,h4,h5,h6⟩
  by_cases small : q < 35
  · let k := f (color (q/7)) (vertex q)
    exact all k f hi ho (real_add hr (by simp [splitCell,small,k]))
  · obtain ⟨k,hk⟩ := ho (color (q/7)) (vertex q)
    exact all k f hi ho (real_add hr (by simpa [splitCell,small] using hk))

theorem check_sound (f : Row) (inj : ∀ c, Function.Injective (f c))
    (onto : ∀ c, Function.Surjective (f c)) (tape : Nat → Nat) (fuel i s)
    (ok : check tape fuel i s = true) (h : Real s f) : Win f := by
  induction fuel generalizing i s with
  | zero => simp [check] at ok
  | succ fuel ih =>
    simp only [check] at ok
    split at ok
    · simp only [conflict, decide_eq_true_eq] at ok
      obtain ⟨ha,hb,hc,he⟩ := ok
      have a := h _ ha
      have b := h _ hb
      rw [hc] at a
      rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rw [hx] at a
        exact False.elim (hy (a.symm.trans b))
      · exact False.elim (hx (inj _ (a.trans (hy.trans b.symm))))
    · split at ok
      · simp only [witness,decide_eq_true_eq] at ok
        obtain ⟨entries,hx,hy⟩ := ok
        refine ⟨_,vertex ((tape i)/3),fun {_ _} eq => hx _ _ eq, ?_, ?_⟩
        · intro a b eq
          exact hy a b (((h _ (entries a).1).symm.trans eq).trans (h _ (entries b).1))
        · intro c
          exact ⟨(entries c).2.1, by rw [h _ (entries c).1]; exact (entries c).2.2⟩
      · let q := (tape i)/3
        have ex : ∃ k, f (splitCell q k).1 (splitCell q k).2.1 = (splitCell q k).2.2 := by
          by_cases small : q < 35
          · exact ⟨f (color (q/7)) (vertex q), by simp [splitCell,small]⟩
          · obtain ⟨k,hk⟩ := onto (color (q/7)) (vertex q)
            exact ⟨k, by simpa [splitCell,small] using hk⟩
        obtain ⟨k,hk⟩ := ex
        apply ih _ _ (List.all_eq_true.mp ok k (List.mem_finRange _))
        exact real_add h hk

end AharoniBerger.SixBoard
