import CaccettaHaggkvist.FlagGraphs

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
def idx6_0 : E → Fin 9
  | .z => (0)
  | .f => (0)
  | .b => (0)
def idx6_1 : E → E → Fin 9
  | .z => idx6_0
  | .f => idx6_0
  | .b => idx6_0
def idx6_2 : E → Fin 9
  | .z => (1)
  | .f => (4)
  | .b => (6)
def idx6_3 : E → Fin 9
  | .z => (2)
  | .f => (5)
  | .b => (7)
def idx6_4 : E → Fin 9
  | .z => (3)
  | .f => (0)
  | .b => (8)
def idx6_5 : E → E → Fin 9
  | .z => idx6_2
  | .f => idx6_3
  | .b => idx6_4
def idx6_6 : E → E → E → Fin 9
  | .z => idx6_1
  | .f => idx6_5
  | .b => idx6_1
abbrev idx6 := idx6_6
def rows6 : List (Array Int) := [
  #[0, 24, 1, 31, 31, 30, 1, 30, 30],
  #[0, 52, -1, -47, -47, 51, -1, -46, 51],
  #[0, -368, 699, 227, 192, 227, 591, -510, 113],
  #[0, -891, 51, 359, -119, -314, -1083, -314, 1137],
  #[0, 1124, 399, 1441, -141, -32, -1106, -1193, -999],
  #[0, 995, 1498, -1288, 1314, -1250, -622, 56, 336],
  #[0, -1136, 2596, -888, -1170, 2587, -2047, 1980, -1536],
  #[0, -1680, -2752, -2234, 4903, 3181, -1850, -2791, -1628]]
def gram6 (g : G5) : Int := s rows6 (fun row => row[(idx6 g.ab g.ac g.bc).val]?.getD 0 * row[(idx6 g.ab g.ad g.bd).val]?.getD 0)
def mat6 : Array (Array Int) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 7298882, 3310589, 4694907, -5725301, -9363020, 4318795, 1620170, 2640101],
  #[0, 3310589, 17207129, 2665315, -14490046, -3780890, -1237984, 12056365, 734480],
  #[0, 4694907, 2665315, 9698305, -11805922, -7902386, 4903464, 2460209, 3560960],
  #[0, -5725301, -14490046, -11805922, 27208981, 11011148, -7094495, -15816538, -5717675],
  #[0, -9363020, -3780890, -7902386, 11011148, 18528480, -9893349, -3806355, -9868198],
  #[0, 4318795, -1237984, 4903464, -7094495, -9893349, 10745001, 2433644, 5887285],
  #[0, 1620170, 12056365, 2460209, -15816538, -3806355, 2433644, 13498178, 2296997],
  #[0, 2640101, 734480, 3560960, -5717675, -9868198, 5887285, 2296997, 7429616]]
def fast6 (i j : Fin 9) : Int := ((mat6[i.val]?.getD #[])[j.val]?).getD 0
set_option maxHeartbeats 0 in
theorem dot6 : ∀ i j : Fin 9, fast6 i j = s rows6 (fun row => row[i.val]?.getD 0 * row[j.val]?.getD 0) := by decide
def block6 (g : G5) := fast6 (idx6 g.ab g.ac g.bc) (idx6 g.ab g.ad g.bd)
theorem blockGram6 (g : G5) : block6 g = gram6 g := dot6 _ _
end CaccettaHaggkvist.FlagCertificate
