import AharoniBerger.Classify
import AharoniBerger.Forcing
import AharoniBerger.FourLift

namespace AharoniBerger.Solution

/-- Three simple colours of size three have a rainbow, since the unique
obstruction requires two parallel colour classes. -/
theorem ab_simple_three_by_three : AharoniBergerSimpleAt 3 3 := by
  intro L R F simple
  apply Classical.byContradiction
  intro no
  obtain ⟨_, _, hp | hp | hp⟩ := (obstruction_three F).mp no
  · obtain ⟨i, eq⟩ := hp.1.1 0
    exact simple 0 1 0 i (by decide) eq
  · obtain ⟨i, eq⟩ := hp.1.1 0
    exact simple 0 2 0 i (by decide) eq
  · obtain ⟨i, eq⟩ := hp.1.1 0
    exact simple 1 2 0 i (by decide) eq

/-- Four matchings of five edges have a rainbow of size four, including when
different colours contain parallel copies of the same edge. -/
theorem ab_n4 : Target_AB_n4 := by
  intro L R F
  exact FourLift.lift F (FourLift.simpleOfSimple ab_simple_three_by_three)
    (FourLift.fourOfSupports (fun G no => ((obstruction_three G).mp no).2.1.2.2.1))
    (fun c e => safeSlots_two F c e (by decide))
    (fun c i => safeSlots_parallel F c i (by decide))

theorem ab_simple_n4 : Target_AB_Simple_n4 := by
  intro L R F _
  exact ab_n4 L R F

end AharoniBerger.Solution
