import AharoniBerger.CoverNormalize

namespace AharoniBerger.CoverOrbit
open CoverNormalize
abbrev Profile := List Nat × List Nat

def digit (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def Admissible (k m : Nat) (simple : Bool) (v : List Nat) :=
  (∀ i j : Fin k, i ≠ j →
    (digit v i = m ∨ digit v i ≠ digit v j) ∧
    (digit v (k+i) = m ∨ digit v (k+i) ≠ digit v (k+j))) ∧
  (if simple then ∀ i : Fin k, digit v i = m ∨ digit v i ≠ digit v (k+i)
   else ∃ i : Fin k, digit v i = m ∨ digit v (k+i) = m)

instance (k m b v) : Decidable (Admissible k m b v) := by
  unfold Admissible
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

def renamed {m : Nat} (g : Fin m → Fin m) (x : Nat) :=
  if h : x < m then (g ⟨x,h⟩).val else m

def Matches (v : List Nat) (pat : Profile) (p : Fin k → Fin k) (g : Fin m → Fin m) :=
  ∀ i : Fin k, digit v (p i) = renamed g (digit pat.1 i) ∧
               digit v (k+(p i).val) = renamed g (digit pat.2 i)

instance (v pat p g) : Decidable (@Matches k m v pat p g) := by
  unfold Matches
  infer_instance

def Covered (cat : List Profile) (k m : Nat) (v : List Nat) :=
  ∃ pat ∈ cat, ∃ (p : Fin k → Fin k) (g : Fin m → Fin m),
    Function.Injective p ∧ Function.Injective g ∧ Matches v pat p g

def Classifies (cat : List Profile) (k m : Nat) (b : Bool) :=
  ∀ v, v.length = 2*k → Valid m 0 v → (∀ z : Fin m, z.val ∈ v) →
    Admissible k m b v → Covered cat k m v

def unpack (n : Nat) [NeZero n] (w : Nat) (i : Fin n) : Fin n :=
  Fin.ofNat n ((w >>> (3*i.val)) % 8)

def leaf (cat : List Profile) (k m : Nat) [NeZero k] [NeZero m]
    (b : Bool) (v : List Nat) (word : Nat) : Bool :=
  !decide (Admissible k m b v) ||
  let p := unpack k (word >>> 6)
  let g := unpack m (word >>> (6+3*k))
  let idx := word % 64
  decide (idx < cat.length ∧ (∀ i j, p i = p j → i=j) ∧ (∀ i j, g i = g j → i=j) ∧
    Matches v (cat[idx]?.getD ([],[])) p g)

theorem leaf_sound {k m : Nat} [NeZero k] [NeZero m] (ha : Admissible k m b v)
    (ok : leaf cat k m b v word = true) : Covered cat k m v := by
  simp only [leaf,decide_eq_true ha,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  obtain ⟨hi,hp,hg,hv⟩ := ok
  exact ⟨_,by simpa [List.getElem?_eq_getElem hi] using List.getElem_mem (l := cat) hi,
    _,_,fun {_ _} => hp _ _,fun {_ _} => hg _ _,hv⟩

def scan (m : Nat) (test : List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, t, pre => (t < m) || test pre
  | fuel+1, t, pre => (t+fuel+1 < m) ||
    (m :: List.range (min (t+1) m)).all fun x => scan m test fuel (next m t x) (pre++[x])

private theorem bound (hv : Valid m t xs) : ∀ x ∈ xs, x = m ∨ x < t+xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    obtain ⟨hy,ht⟩ := hv
    rcases List.mem_cons.mp hx with rfl | h
    · simp only [List.length_cons]; omega
    · have hh := ih ht x h
      simp [next] at hh
      split at hh <;> simp only [List.length_cons] <;> omega

theorem scan_sound {m fuel t : Nat} {pre xs : List Nat} (hv : Valid m t xs)
    (hp : ∀ x ∈ pre, x = m ∨ x < t) (len : xs.length = fuel)
    (all : ∀ z : Fin m, z.val ∈ pre ++ xs) (ok : scan m test fuel t pre = true) :
    test (pre++xs) = true := by
  have capacity {us ps : List Nat} {u : Nat} (valid : Valid m u us)
      (prev : ∀ x ∈ ps, x = m ∨ x < u) (covers : ∀ z : Fin m, z.val ∈ ps ++ us) :
      m ≤ u+us.length := by
    apply Classical.byContradiction
    intro no
    have mem : u+us.length ∈ ps++us := covers ⟨_,by omega⟩
    rcases List.mem_append.mp mem with h|h
    · have := prev _ h; omega
    · have := bound valid _ h; omega
  induction xs generalizing t pre fuel with
  | nil =>
    have enough := capacity hv hp all
    simp at enough
    subst fuel
    simpa [scan,show ¬ t < m by omega] using ok
  | cons x xs ih =>
    have enough := capacity hv hp all
    subst fuel
    obtain ⟨allowed,hv⟩ := hv
    have mem : x ∈ m :: List.range (min (t+1) m) := by
      simp; omega
    simp only [List.length_cons,scan,show ¬ t+xs.length+1 < m by simp at enough; omega,
      decide_false,Bool.false_or] at ok
    have sub := List.all_eq_true.mp ok x mem
    have nlo : t ≤ next m t x := by unfold next; split <;> omega
    have nx : x = m ∨ x < next m t x := by unfold next; split <;> omega
    rw [show pre ++ x::xs = (pre++[x])++xs by simp]
    apply ih hv (fuel := xs.length) (pre := pre++[x]) (len := rfl) (all := by simpa using all) (ok := sub)
    · intro i hi
      simp at hi
      rcases hi with h|rfl
      · have := hp i h; omega
      · exact nx


end AharoniBerger.CoverOrbit

namespace AharoniBerger.CoverOrbit

theorem scan_step (hs : ∀ x ∈ m :: List.range (min (t+1) m),
    scan m test fuel (CoverNormalize.next m t x) (pre++[x]) = true) :
    scan m test (fuel+1) t pre = true := by
  simp [scan,List.all_eq_true.mpr hs]

def key (v : List Nat) := v.foldl (fun a x => 8*a+x) 0

theorem classifies_of_scan {k m : Nat} [NeZero k] [NeZero m]
    (table : Nat → Nat) (ok : scan m (fun v => leaf cat k m b v (table (key v))) (2*k) 0 [] = true) :
    Classifies cat k m b := by
  intro v len val covers ad
  exact leaf_sound ad (scan_sound (pre := []) val (by simp) len (by simpa using covers) ok)

end AharoniBerger.CoverOrbit
