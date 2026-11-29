import ErdosGyarfas.Diameter
import ErdosGyarfas.FourRegular
import ErdosGyarfas.Projection
import ErdosGyarfas.DetourExample
import ErdosGyarfas.BipartiteDiameter
import ErdosGyarfas.CubicDiameter
import ErdosGyarfas.DiameterCertificates
import ErdosGyarfas.TriangleCertificates
import ErdosGyarfas.Path17
import ErdosGyarfas.Diameter4Results
import ErdosGyarfas.GirthCertificates

namespace ErdosGyarfas.Solution

theorem diam2_four_or_eight {n : Nat} (positive : 0 < n) (G : FinGraph n)
    (diam : G.HasDiamAtMost2) (degree : G.MinDegAtLeast 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  Diameter.four_or_eight positive G diam degree

theorem diam2 : Target_Diam2 := by
  intro n positive G diam degree
  rcases diam2_four_or_eight positive G diam degree with four | eight
  · exact ⟨4, ⟨2, by decide, rfl⟩, four⟩
  · exact ⟨8, ⟨3, by decide, rfl⟩, eight⟩

theorem claw_free_min_deg4 : Target_ClawFree_MinDeg4 := FourRegular.clawFreeMinDegreeFour

theorem claw_free_max_degree {n : Nat} (G : FinGraph n) (cf : G.IsClawFree)
    (hc : ¬G.HasCycleOfLen 4) : G.MaxDegAtMost 4 := Claw.maxDegreeFour cf hc

open Cubic Lifting

theorem contracted_cycle_interval {n m L} {G : FinGraph n} {C : Contraction G}
    (cycle : ContractedCycle C m) (lo : 2*m ≤ L) (hi : L ≤ 3*m) : G.HasCycleOfLen L :=
  triangleRingInterval (toRing cycle) (by have := cycle.1; omega) lo hi

theorem cubic_clawfree_iff_contracted_gaps {n} (positive : 0 < n) (G : FinGraph n)
    (cu : G.IsCubic) (cf : G.IsClawFree) (hc : ¬G.HasCycleOfLen 4) :
    G.IsEGCounterexample ↔
      ∀ m, ContractedCycle (contraction cf hc cu) m → ¬HitsGapInterval m := by
  constructor
  · rintro ⟨_,_,hn⟩ m cycle hit
    exact hn (ringForcesPower (toRing cycle) hit)
  · intro gaps
    refine ⟨positive, fun v => Nat.le_of_eq (cu v).symm, ?_⟩
    rintro ⟨L,⟨k,hk,rfl⟩,cyc⟩
    have big : 4 ≤ 2^k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    obtain ⟨m,c,lo,hi⟩ := Projection.project big cyc cf hc cu
    exact gaps m c ⟨k,hk,lo,hi⟩

/-- Every cycle one longer than a power of two forces that power in a cubic
claw-free graph without a square. -/
theorem cubic_successor_cycle {n k} (G : FinGraph n) (cu : G.IsCubic) (cf : G.IsClawFree)
    (hc : ¬G.HasCycleOfLen 4) (hk : 2 ≤ k) (cyc : G.HasCycleOfLen (2^k+1)) :
    G.HasCycleOfLen (2^k) := by
  have big : 4 ≤ 2^k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  obtain ⟨m,c,lo,hi⟩ := Projection.project (by omega) cyc cf hc cu
  cases k with
  | zero => omega
  | succ j =>
    simp only [Nat.pow_succ] at lo hi ⊢
    exact contracted_cycle_interval c (by omega) (by omega)

theorem claw_free_partial_subdivision {n} (G : FinGraph n) (cf : G.IsClawFree)
    (hc : ¬G.HasCycleOfLen 4) (md : G.MinDegAtLeast 3) : Krausz.PartialSubdivision G :=
  Krausz.partialSubdivision cf hc md


theorem mixed_detour_counterexample :
    DetourExample.core.IsCubic ∧ DetourExample.core.HasCycleOfLen 14 ∧
    DetourExample.line.IsClawFree ∧ (∀ v, DetourExample.line.deg v = 4) ∧
    ¬DetourExample.line.HasCycleOfLen 4 ∧ ¬DetourExample.line.HasCycleOfLen 28 :=
  ⟨DetourExample.coreCubic, DetourExample.coreHamiltonian, DetourExample.lineClawFree,
    DetourExample.lineFourRegular, DetourExample.lineNoSquare, DetourExample.lineNoTwentyEight⟩


theorem claw_free_short_cycle {n L} (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (cf : G.IsClawFree) (lo : 4 ≤ L) (hi : L ≤ 8) (cycle : G.HasCycleOfLen L) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  ShortCycles.shortCycle lo hi cycle md cf

theorem diam3_short_cycle {n} (positive : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (diam : G.HasDiamAtMost3) : ∃ L, 4 ≤ L ∧ L ≤ 7 ∧ G.HasCycleOfLen L :=
  ShortCycles.diameterThreeSmallCycle positive G md diam

theorem claw_free_diam3 {n} (positive : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (cf : G.IsClawFree) (diam : G.HasDiamAtMost3) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  by
    obtain ⟨L,lo,hi,cycle⟩ := diam3_short_cycle positive G md diam
    exact claw_free_short_cycle G md cf lo (by omega) cycle

theorem bipartite_diam3 {n} (positive : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)
    (bi : BipartiteDiameter.Bipartite G) (diam : G.HasDiamAtMost3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  BipartiteDiameter.fourOrEight positive G bi diam md

theorem diameter_three_core_complete {n} {G : FinGraph n} (C : Contraction G)
    (diam : G.HasDiamAtMost3) {a b : Fin n} (apart : ¬Together G a b) :
    ∃ p, Together G a p ∧ Together G (C.mate p) b :=
  CubicDiameter.contractedComplete C diam apart

/-- Without a triangle, square, or pentagon, diameter three forces an octagon. -/
theorem diam3_girth_ge_six {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 3) (diam : G.HasDiamAtMost3)
    (no3 : ¬G.HasCycleOfLen 3) (no4 : ¬G.HasCycleOfLen 4) (no5 : ¬G.HasCycleOfLen 5) :
    G.HasCycleOfLen 8 := by
  have lower {l} (c : G.HasCycleOfLen l) : 6 ≤ l := by
    have lo := c.1
    apply Classical.byContradiction
    intro h
    have cases : l = 3 ∨ l = 4 ∨ l = 5 := by omega
    rcases cases with rfl | rfl | rfl
    · exact no3 c
    · exact no4 c
    · exact no5 c
  by_cases six : G.HasCycleOfLen 6
  · obtain ⟨l,short | rfl,c⟩ := DiameterCertificates.fromCycle6 G md diam six
    · have := lower c; omega
    · exact c
  · obtain ⟨l,_,hi,c⟩ := diam3_short_cycle positive G md diam
    have lo := lower c
    have ne : l ≠ 6 := fun eq => six (eq ▸ c)
    have eq : l = 7 := by omega
    obtain ⟨j,short | rfl,cyc⟩ := DiameterCertificates.fromCycle7 G md diam (eq ▸ c)
    · have lo' := lower cyc
      have eq' : j = 6 := by omega
      exact False.elim (six (eq' ▸ cyc))
    · exact cyc

theorem triangle_free_diam3 {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 3) (diam : G.HasDiamAtMost3) (no3 : ¬G.HasCycleOfLen 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases four : G.HasCycleOfLen 4
  · exact Or.inl four
  apply Or.inr
  by_cases five : G.HasCycleOfLen 5
  · obtain ⟨l,short | rfl,c⟩ := DiameterCertificates.fromCycle5 G md diam five
    · have lo := c.1
      have either : l = 3 ∨ l = 4 := by omega
      rcases either with rfl | rfl
      · exact False.elim (no3 c)
      · exact False.elim (four c)
    · exact c
  · exact diam3_girth_ge_six positive G md diam no3 four five

theorem diam3_four_or_eight {n} (positive : 0 < n) (G : FinGraph n)
    (diam : G.HasDiamAtMost3) (md : G.MinDegAtLeast 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases tri : G.HasCycleOfLen 3
  · obtain ⟨l,allowed,c⟩ := DiameterCertificates.fromCycle3 G md diam tri
    change l = 4 ∨ l = 8 at allowed
    rcases allowed with rfl | rfl
    · exact Or.inl c
    · exact Or.inr c
  · exact triangle_free_diam3 positive G md diam tri

theorem diam3 : Target_Diam3 := by
  intro n positive G diam md
  rcases diam3_four_or_eight positive G diam md with four | eight
  · exact ⟨4,⟨2,by decide,rfl⟩,four⟩
  · exact ⟨8,⟨3,by decide,rfl⟩,eight⟩

theorem p8_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 8) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free8 positive G md free

theorem p10_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 10) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free10 positive G md free

theorem pk_free_short_cycle {n k} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 2) (free : G.IsPkFree k) : ∃ L, L ≤ k ∧ G.HasCycleOfLen L :=
  PathGirth.shortCycle positive G md free

theorem p14_free_short_cycle {n} (positive : 0 < n) (G : FinGraph n)
    (md : G.MinDegAtLeast 3) (free : G.IsPkFree 14) : ∃ L, L ≤ 8 ∧ G.HasCycleOfLen L :=
  GirthCertificates.atMostEight positive G md free

theorem p13_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 13) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free13 positive G md free

theorem p14_free : Target_P14Free := by
  intro n positive G free md
  exact PathCertificates.free14 positive G md free

theorem p15_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 15) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free15 positive G md free

theorem p16_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 16) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free16 positive G md free

theorem p17_free {n} (positive : 0 < n) (G : FinGraph n)
    (free : G.IsPkFree 17) (md : G.MinDegAtLeast 3) : G.HasPow2Cycle :=
  PathCertificates.free17 positive G md free

end ErdosGyarfas.Solution
