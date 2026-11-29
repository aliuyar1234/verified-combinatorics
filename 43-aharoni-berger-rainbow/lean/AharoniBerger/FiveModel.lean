import AharoniBerger.Defs

namespace AharoniBerger.FiveModel

abbrev Rel (m n : Nat) := Fin m → Fin n → Bool

structure Inc where
  ab : Rel 4 4
  ac : Rel 4 4
  ad : Rel 4 5
  bc : Rel 4 4
  bd : Rel 4 5
  cd : Rel 4 5

def Bi (m : Rel s t) : Prop :=
  (∀ i j k, j ≠ k → ¬(m i j ∧ m i k)) ∧
  (∀ i j k, j ≠ k → ¬(m j i ∧ m k i))

def Tri (m : Rel s t) (n : Rel s u) (p : Rel t u) : Prop :=
  ∀ i j k, (m i j → n i k = p j k) ∧ (n i k → m i j = p j k)

def Valid (u : Inc) : Prop :=
  Bi u.ab ∧ Bi u.ac ∧ Bi u.ad ∧ Bi u.bc ∧ Bi u.bd ∧ Bi u.cd ∧
  Tri u.ab u.ac u.bc ∧ Tri u.ab u.ad u.bd ∧ Tri u.ac u.ad u.cd ∧ Tri u.bc u.bd u.cd

def Diag (m : Rel s t) : Prop := ∀ i j, m i j → j.val = i.val

def Aligned (u : Inc) : Prop := Diag u.ab ∧ Diag u.ac ∧ Diag u.ad

def Blocked (u v : Inc) : Prop :=
  ∀ i j k t, u.ab i j ∨ u.ac i k ∨ u.ad i t ∨ u.bc j k ∨ u.bd j t ∨ u.cd k t ∨
             v.ab i j ∨ v.ac i k ∨ v.ad i t ∨ v.bc j k ∨ v.bd j t ∨ v.cd k t

end AharoniBerger.FiveModel
