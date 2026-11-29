import CaccettaHaggkvist.BlowupDensity

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000

inductive E where | z | f | b deriving DecidableEq, Repr

def E.rev : E → E | .z => .z | .f => .b | .b => .f

def rel {n} (G : OrientedGraph n) (x y : Fin n) : E :=
  if G.arc x y then .f else if G.arc y x then .b else .z

theorem rel_rev {n} (G : OrientedGraph n) (x y : Fin n) : (rel G x y).rev = rel G y x := by
  cases h : G.arc x y <;> cases k : G.arc y x <;> try rfl
  all_goals simp_all [rel, E.rev, G.asymm]

structure G5 where
  ab : E
  ac : E
  ad : E
  ae : E
  bc : E
  bd : E
  be : E
  cd : E
  ce : E
  de : E
def sample {n} (G : OrientedGraph n) (a b c d e : Fin n) : G5 :=
  ⟨rel G a b, rel G a c, rel G a d, rel G a e, rel G b c, rel G b d, rel G b e, rel G c d, rel G c e, rel G d e⟩
theorem rel_f {n} (G : OrientedGraph n) (x y : Fin n) : rel G x y = .f ↔ G.arc x y = true := by
  cases h : G.arc x y <;> cases k : G.arc y x <;> simp [rel, h, k]

def cycle3 (x y z : E) : Bool :=
  (x == .f && y == .f && z == .b) || (x == .b && y == .b && z == .f)

theorem noCycle {n} (G : OrientedGraph n) (h : ¬G.HasDirectedTriangle) (x y z : Fin n) :
    cycle3 (rel G x y) (rel G y z) (rel G x z) = false := by
  have hf : ∀ u v, rel G u v = .f → G.arc u v = true := by
    intro u v; cases h₁ : G.arc u v <;> cases h₂ : G.arc v u <;> simp [rel, h₁, h₂]
  have hb : ∀ u v, rel G u v = .b → G.arc v u = true := by
    intro u v; cases h₁ : G.arc u v <;> cases h₂ : G.arc v u <;> simp [rel, h₁, h₂]
  cases h₁ : rel G x y <;> cases h₂ : rel G y z <;> cases h₃ : rel G x z <;> try rfl
  · exact False.elim (h ⟨x,y,z,hf _ _ h₁,hf _ _ h₂,hb _ _ h₃⟩)
  · exact False.elim (h ⟨z,y,x,hb _ _ h₂,hb _ _ h₁,hf _ _ h₃⟩)

def bad (g : G5) : Bool :=
  cycle3 g.ab g.bc g.ac ||
  cycle3 g.ab g.bd g.ad ||
  cycle3 g.ab g.be g.ae ||
  cycle3 g.ac g.cd g.ad ||
  cycle3 g.ac g.ce g.ae ||
  cycle3 g.ad g.de g.ae ||
  cycle3 g.bc g.cd g.bd ||
  cycle3 g.bc g.ce g.be ||
  cycle3 g.bd g.de g.be ||
  cycle3 g.cd g.de g.ce
theorem bad_sample {n} (G : OrientedGraph n) (h : ¬G.HasDirectedTriangle) (a b c d e : Fin n) :
    bad (sample G a b c d e) = false := by simp [bad, sample, noCycle G h]
def swap0 (g : G5) : G5 := ⟨(g.ab).rev, g.bc, g.bd, g.be, g.ac, g.ad, g.ae, g.cd, g.ce, g.de⟩
theorem sample_swap0 {n} (G : OrientedGraph n) (a b c d e : Fin n) :
    swap0 (sample G a b c d e) = sample G b a c d e := by simp [swap0, sample, rel_rev]
theorem exchange0 (l : List α) (f : Five α) :
    total l (fun a b c d e => f b a c d e) = total l f := by
  unfold total
  apply s_comm
def swap1 (g : G5) : G5 := ⟨g.ac, g.ab, g.ad, g.ae, (g.bc).rev, g.cd, g.ce, g.bd, g.be, g.de⟩
theorem sample_swap1 {n} (G : OrientedGraph n) (a b c d e : Fin n) :
    swap1 (sample G a b c d e) = sample G a c b d e := by simp [swap1, sample, rel_rev]
theorem exchange1 (l : List α) (f : Five α) :
    total l (fun a b c d e => f a c b d e) = total l f := by
  unfold total
  congr 1; funext a
  apply s_comm
def swap2 (g : G5) : G5 := ⟨g.ab, g.ad, g.ac, g.ae, g.bd, g.bc, g.be, (g.cd).rev, g.de, g.ce⟩
theorem sample_swap2 {n} (G : OrientedGraph n) (a b c d e : Fin n) :
    swap2 (sample G a b c d e) = sample G a b d c e := by simp [swap2, sample, rel_rev]
theorem exchange2 (l : List α) (f : Five α) :
    total l (fun a b c d e => f a b d c e) = total l f := by
  unfold total
  congr 1; funext a
  congr 1; funext b
  apply s_comm
def swap3 (g : G5) : G5 := ⟨g.ab, g.ac, g.ae, g.ad, g.bc, g.be, g.bd, g.ce, g.cd, (g.de).rev⟩
theorem sample_swap3 {n} (G : OrientedGraph n) (a b c d e : Fin n) :
    swap3 (sample G a b c d e) = sample G a b c e d := by simp [swap3, sample, rel_rev]
theorem exchange3 (l : List α) (f : Five α) :
    total l (fun a b c d e => f a b c e d) = total l f := by
  unfold total
  congr 1; funext a
  congr 1; funext b
  congr 1; funext c
  apply s_comm
end CaccettaHaggkvist.FlagCertificate
