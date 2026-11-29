import Folkman.Apex
import Folkman.Targets

namespace Folkman.Solution.Punctured

abbrev Pair := Vertex × Vertex

def pairIndex (e : Pair) : Nat :=
  let a := label e.1 % 5
  let b := label e.2 % 5
  let h := max a b
  h * (h - 1) / 2 + min a b

def CorePair (e : Pair) : Prop :=
  e.1.val < 655 ∧ e.2.val < 655 ∧ candidate.adj e.1 e.2

structure WeightedTriangle where
  a : Vertex
  b : Vertex
  c : Vertex
  ab : candidate.adj a b
  bc : candidate.adj b c
  ac : candidate.adj a c
  weight : Int

def energyTerm (x : Pair → Int) (t : WeightedTriangle) : Int :=
  let a := x (t.a,t.b)
  let b := x (t.b,t.c)
  let c := x (t.a,t.c)
  t.weight * (3 * (a+b+c)^2 - (a^2+b^2+c^2))

/-- A graph-specific quadratic inequality over arbitrary symmetric integer vectors.
    The same triangle weights and the same list of coordinates serve every pair. -/
def IntegerCertificate : Prop :=
  ∃ (triangles : List WeightedTriangle) (edges : List Pair), edges.length ≤ 50000 ∧
    ∀ (x : Pair → Int), (∀ u v, x (u,v) = x (v,u)) →
    ∀ e f, CorePair e → CorePair f → pairIndex e = pairIndex f →
      100000000 * (x e - x f)^2 ≤
        2 * (triangles.map (energyTerm x)).sum + 2592 * (edges.map (fun i => (x i)^2)).sum

def sign (b : Bool) : Int := if b then 1 else -1

private theorem zero_energy {col : Vertex → Vertex → Bool} (h : ¬HasMonoTriangle candidate col)
    (ts : List WeightedTriangle) :
    (ts.map (energyTerm (fun e => sign (col e.1 e.2)))).sum = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have mixed (k : Bool) (a : col t.a t.b = k) (b : col t.b t.c = k) :
        col t.a t.c ≠ k := fun c => h ⟨t.a,t.b,t.c,k,t.ab,t.bc,t.ac,a,b,c⟩
    simp only [List.map_cons,List.sum_cons,ih,Int.add_zero,energyTerm]
    cases a : col t.a t.b <;> cases b : col t.b t.c <;> cases c : col t.a t.c <;>
      first | exact False.elim (mixed _ a b c) | simp [sign,Int.reduceNeg]

theorem norm_count {α : Type} (s : α → Bool) (es : List α) :
    (es.map (fun i => (sign (s i))^2)).sum = (es.length : Int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
    cases h : s e <;> simp [sign,Int.add_comm]

def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bit (f : Nat → Bool) (n i : Nat) :
    (pack f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,Nat.testBit_or,ih]
    by_cases h : n = i
    · subst n; cases hi : f i <;> simp
    · have rel : i < n+1 ↔ i < n := by omega
      cases hn : f n <;> simp [h,rel]

private theorem valid_index (e : Pair) (he : CorePair e) : pairIndex e < 10 := by
  have joinAB := he.2.2.2.1
  have table : ∀ i : Vertex, i.val < 655 → label i < 785 := by decide +kernel
  have hA : label e.1 ≠ 786 := by have := table e.1 he.1; omega
  have hB : label e.2 ≠ 786 := by have := table e.2 he.2.1; omega
  simp [join,hA,hB] at joinAB
  obtain ⟨ha,hb,hn⟩ := joinAB
  have unit : ∀ k : Fin 785, steps.testBit k.val = true → k.val % 5 ≠ 0 := by decide +kernel
  have hd := unit ⟨diff (label e.1) (label e.2), Nat.mod_lt _ (by decide)⟩ hn
  change diff (label e.1) (label e.2) % 5 ≠ 0 at hd
  have ne : label e.1 % 5 ≠ label e.2 % 5 := by unfold diff at hd; omega
  have idx : ∀ a b : Fin 5, a ≠ b →
      max a.val b.val * (max a.val b.val - 1) / 2 + min a.val b.val < 10 := by decide
  exact idx ⟨_,Nat.mod_lt (label e.1) (by decide)⟩ ⟨_,Nat.mod_lt (label e.2) (by decide)⟩
    (fun h => ne (congrArg Fin.val h))

theorem rigidCore_of_integerCertificate (cert : IntegerCertificate) : RigidCore := by
  intro col symm no
  obtain ⟨ts,es,limit,ineq⟩ := cert
  let x : Pair → Int := fun e => sign (col e.1 e.2)
  have eq e f (he : CorePair e) (hf : CorePair f) (hi : pairIndex e = pairIndex f) :
      col e.1 e.2 = col f.1 f.2 := by
    have h := ineq x (fun u v => congrArg sign (symm u v)) e f he hf hi
    rw [show (ts.map (energyTerm x)).sum = 0 from zero_energy no ts,
      show (es.map (fun i => (x i)^2)).sum = (es.length : Int) from norm_count _ es] at h
    cases a : col e.1 e.2 <;> cases b : col f.1 f.2 <;> simp_all [x,sign] <;> omega
  classical
  let f : Nat → Bool := fun i => decide (∃ e, CorePair e ∧ pairIndex e = i ∧ col e.1 e.2 = true)
  refine ⟨⟨pack f 10 % 1024,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro a b ha hb hab
  let e := (a,b)
  have he : CorePair e := ⟨ha,hb,hab⟩
  have bound := valid_index e he
  change col a b = (pack f 10 % 2^10).testBit (pairIndex e)
  rw [Nat.testBit_mod_two_pow,pack_bit]
  simp only [decide_eq_true bound,Bool.true_and]
  cases hc : col a b with
  | true => exact (decide_eq_true (show ∃ d, CorePair d ∧ pairIndex d = pairIndex e ∧
      col d.1 d.2 = true from ⟨e,he,rfl,hc⟩)).symm
  | false =>
    symm; apply decide_eq_false
    rintro ⟨d,hd,hi,colD⟩
    exact Bool.noConfusion (hc.symm.trans ((eq e d he hd hi.symm).trans colD))

theorem upper656_of_integerCertificate (cert : IntegerCertificate) : FolkmanUpper 656 :=
  upper656_of_rigidCore (rigidCore_of_integerCertificate cert)

theorem milestones_of_integerCertificate (cert : IntegerCertificate) :
    Target_Fe334_Beat786 ∧ Target_Fe334_Beat785 ∧ Target_Fe334_Le700 := by
  have upper := upper656_of_integerCertificate cert
  exact ⟨⟨656, by decide, upper⟩, ⟨656, by decide, upper⟩, ⟨656, by decide, upper⟩⟩

end Folkman.Solution.Punctured
