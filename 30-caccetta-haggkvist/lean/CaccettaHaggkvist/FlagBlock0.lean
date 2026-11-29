import CaccettaHaggkvist.FlagGraphs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
def idx0_0 : E → Fin 3
  | .z => (1)
  | .f => (2)
  | .b => (2)
abbrev idx0 := idx0_0
def rows0 : List (Array Int) := [
  #[0, -9, -20],
  #[0, -2504, 1156]]
def gram0 (g : G5) : Int := s rows0 (fun row => row[(idx0 g.ab).val]?.getD 0 * row[(idx0 g.cd).val]?.getD 0)
def mat0 : Array (Array Int) := #[
  #[0, 0, 0],
  #[0, 6270097, -2894444],
  #[0, -2894444, 1336736]]
def fast0 (i j : Fin 3) : Int := ((mat0[i.val]?.getD #[])[j.val]?).getD 0
set_option maxHeartbeats 0 in
theorem dot0 : ∀ i j : Fin 3, fast0 i j = s rows0 (fun row => row[i.val]?.getD 0 * row[j.val]?.getD 0) := by decide
def block0 (g : G5) := fast0 (idx0 g.ab) (idx0 g.cd)
theorem blockGram0 (g : G5) : block0 g = gram0 g := dot0 _ _
end CaccettaHaggkvist.FlagCertificate
