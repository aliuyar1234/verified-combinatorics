import VertexFolkman.Refutation

namespace VertexFolkman.Refutation

structure Triple where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited

def rotate (period r v : Nat) := v / period * period + (v % period + r) % period

def Triple.shift (t : Triple) (period r : Nat) : Triple :=
  ⟨rotate period r t.a, rotate period r t.b, rotate period r t.c⟩

def Triple.mono (t : Triple) (f : Nat → Nat) := f t.a = f t.b ∧ f t.b = f t.c

def Avoid (tab : Nat → Triple) (period cap : Nat) (f : Nat → Nat) :=
  ∀ i, i < cap → ∀ r, r < period → ¬ ((tab i).shift period r).mono f

def swap (c x : Nat) := if x = 0 then c else if x = c then 0 else x

def fact (f : Nat → Nat) (period r c i : Nat) :=
  f (rotate period r (i/3)) = swap c (i%3)

theorem fact_at (f : Nat → Nat) (period r c v x : Nat) (hx : x < 3) :
    fact f period r c (3*v+x) ↔ f (rotate period r v) = swap c x := by
  simp only [fact]
  rw [show (3*v+x)/3 = v by omega, show (3*v+x)%3 = x by omega]

def bound (three : Bool) := if three then 3 else 2

private theorem covered (three : Bool) (x c : Nat)
    (hx : x < bound three) (hc : c < bound three) :
    x = swap c 0 ∨ x = swap c 1 ∨ three = true ∧ x = swap c 2 := by
  cases three <;> simp [bound] at hx hc <;> simp [swap] <;> split <;> (try split) <;> omega

def citation (mask : Nat → Nat) (cap j : Nat) := mask (j/3 % cap) <<< (j%3)

def Listed (tab : Nat → Triple) (mask : Nat → Nat) (len : Nat) :=
  ∀ i : Fin len, ∀ c : Fin 3,
    let t := tab i.val
    let m := mask i.val <<< c.val
    m.testBit (3*t.a+c.val) = true ∧ m.testBit (3*t.b+c.val) = true ∧
      m.testBit (3*t.c+c.val) = true

instance {tab mask len} : Decidable (Listed tab mask len) := inferInstanceAs (Decidable (∀ _, _))

theorem model_of {tab mask len period cap f n three r c}
    (listed : Listed tab mask len) (hp : 0 < cap) (hl : cap ≤ len)
    (hr : r < period) (hc : c < bound three) (hf : ∀ v, f v < bound three)
    (avoid : Avoid tab period cap f) :
    Model n three (citation mask cap) (fact f period r c) where
  colors v _ := by
    simpa only [fact_at _ _ _ _ _ _ (by decide : 0 < 3),
      fact_at _ _ _ _ _ _ (by decide : 1 < 3),
      fact_at _ _ _ _ _ _ (by decide : 2 < 3)] using covered three _ c (hf _) hc
  valid j h := by
    let i := j/3 % cap
    have hi : i < cap := Nat.mod_lt _ hp
    have hc3 : j%3 < 3 := Nat.mod_lt _ (by decide)
    have L := listed ⟨i, by omega⟩ ⟨j%3,hc3⟩
    have ha := (fact_at f period r c (tab i).a _ hc3).mp (h _ L.1)
    have hb := (fact_at f period r c (tab i).b _ hc3).mp (h _ L.2.1)
    have hd := (fact_at f period r c (tab i).c _ hc3).mp (h _ L.2.2)
    exact avoid i hi r hr ⟨ha.trans hb.symm, hb.trans hd.symm⟩

def start (t : Triple) := put (put (put 0 t.a 0) t.b 0) t.c 0

theorem empty_holds (p : Nat → Prop) : Holds p 0 := by simp [Holds]

theorem start_holds {f : Nat → Nat} {period r t} (hm : (Triple.shift t period r).mono f) :
    Holds (fact f period r (f (rotate period r t.a))) (start t) := by
  let c := f (rotate period r t.a)
  have ha : fact f period r c (3*t.a+0) := (fact_at _ _ _ _ _ _ (by decide)).mpr rfl
  have hb : fact f period r c (3*t.b+0) := (fact_at _ _ _ _ _ _ (by decide)).mpr hm.1.symm
  have hd : fact f period r c (3*t.c+0) :=
    (fact_at _ _ _ _ _ _ (by decide)).mpr (hm.1.trans hm.2).symm
  exact holds_put (holds_put (holds_put (empty_holds _) ha) hb) hd

def family (tab : Nat → Triple) (period cap : Nat) (t : Triple) :=
  ∀ i r : Fin period,
    let s := (tab (cap+i.val)).shift period r.val
    let u := t.shift period ((i.val+r.val)%period)
    s.a = u.a ∧ s.b = u.b ∧ s.c = u.c

instance {tab period cap t} : Decidable (family tab period cap t) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem add_family {tab period cap t f}
    (prev : Avoid tab period cap f) (members : family tab period cap t)
    (new : ∀ r, r < period → ¬ (t.shift period r).mono f) :
    Avoid tab period (cap+period) f := by
  intro i hi r hr
  by_cases old : i < cap
  · exact prev i old r hr
  · have idx : cap+(i-cap) = i := by omega
    have hh := members ⟨i-cap,by omega⟩ ⟨r,hr⟩
    dsimp only at hh
    rw [idx] at hh
    intro eqs
    apply new (((i-cap)+r)%period) (Nat.mod_lt _ (by omega))
    simpa only [Triple.mono, ← hh.1, ← hh.2.1, ← hh.2.2] using eqs

end VertexFolkman.Refutation
