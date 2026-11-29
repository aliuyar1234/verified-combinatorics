import Folkman.RoundTwoApex
import Folkman.Quadratic

namespace Folkman.Solution.RoundTwo
open Punctured (sign norm_count pack pack_bit steps diff join)

abbrev Pair := Vertex × Vertex

def pairIndex (e : Pair) : Nat :=
  let a := label e.1 % 5
  let b := label e.2 % 5
  let h := max a b
  h * (h - 1) / 2 + min a b

def CorePair (e : Pair) : Prop :=
  e.1.val < top ∧ e.2.val < top ∧ candidate.adj e.1 e.2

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
      200000 * (x e - x f)^2 ≤
        2 * (triangles.map (energyTerm x)).sum + 4 * (edges.map (fun i => (x i)^2)).sum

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

theorem valid_index (e : Pair) (he : CorePair e) : pairIndex e < 10 := by
  have joinAB := he.2.2.2.1
  have table : ∀ i : Vertex, i.val < top → label i < 785 := by decide +kernel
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

theorem upper_of_integerCertificate (cert : IntegerCertificate) : FolkmanUpper order :=
  upper_of_rigidCore (rigidCore_of_integerCertificate cert)

theorem milestones_of_integerCertificate (cert : IntegerCertificate) :
    Target_Fe334_Beat786 ∧ Target_Fe334_Beat785 ∧ Target_Fe334_Le700 := by
  have upper := upper_of_integerCertificate cert
  exact ⟨⟨order, by decide, upper⟩, ⟨order, by decide, upper⟩, ⟨order, by decide, upper⟩⟩

end Folkman.Solution.RoundTwo
