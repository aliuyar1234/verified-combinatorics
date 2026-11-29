import GrahamPebbling.Symmetry
import GrahamPebbling.Orbits.Root0
import GrahamPebbling.Orbits.Root1
import GrahamPebbling.Orbits.Root2
import GrahamPebbling.Orbits.Root3
import GrahamPebbling.Orbits.Root4
import GrahamPebbling.Orbits.Root6
import GrahamPebbling.Fibers.Fiber9Proof
import GrahamPebbling.Orbits.Root10
import GrahamPebbling.Orbits.Root11
import GrahamPebbling.Fibers.Fiber12Proof
import GrahamPebbling.Orbits.Root14
import GrahamPebbling.Orbits.Root18
import GrahamPebbling.Orbits.Root19
import GrahamPebbling.Orbits.Root20
import GrahamPebbling.Root22
import GrahamPebbling.Orbits.Root27
import GrahamPebbling.Orbits.Root28
import GrahamPebbling.Orbits.Root30
import GrahamPebbling.Fibers.Fiber36Proof
import GrahamPebbling.Orbits.Root38
import GrahamPebbling.Root54

namespace GrahamPebbling

/-- Published name of the original eight-vertex Lemke graph. -/
abbrev lemke1 : FinGraph 8 := lemke

/-- A kernel-checked upper bound over every labelled root of the original Lemke square. -/
theorem lemkeSquare_upper : (lemke1.cartesianProd lemke1).PebblingLe 78 := by
  apply squareBoundOfRepresentatives
  intro r hr
  simp only [orbitRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro C h; exact lemkeSquareRoot0 C (by omega)
  · intro C h; exact lemkeSquareRoot1 C (by omega)
  · intro C h; exact lemkeSquareRoot2 C (by omega)
  · intro C h; exact lemkeSquareRoot3 C (by omega)
  · intro C h; exact lemkeSquareRoot4 C (by omega)
  · intro C h; exact lemkeSquareRoot6 C (by omega)
  · intro C h; exact Fiber9.bound C (by omega)
  · intro C h; exact lemkeSquareRoot10 C (by omega)
  · intro C h; exact lemkeSquareRoot11 C (by omega)
  · intro C h; exact Fiber12.bound C (by omega)
  · intro C h; exact lemkeSquareRoot14 C (by omega)
  · intro C h; exact lemkeSquareRoot18 C (by omega)
  · intro C h; exact lemkeSquareRoot19 C (by omega)
  · intro C h; exact lemkeSquareRoot20 C (by omega)
  · intro C h; exact lemkeSquareRoot22 C (by omega)
  · intro C h; exact lemkeSquareRoot27 C (by omega)
  · intro C h; exact lemkeSquareRoot28 C (by omega)
  · intro C h; exact lemkeSquareRoot30 C (by omega)
  · intro C h; exact Fiber36.bound C (by omega)
  · intro C h; exact lemkeSquareRoot38 C (by omega)
  · intro C h; exact lemkeSquareRoot54 C (by omega)

end GrahamPebbling
