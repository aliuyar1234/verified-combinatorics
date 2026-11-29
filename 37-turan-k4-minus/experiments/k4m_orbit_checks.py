"""Generate bounded kernel reduction proofs for the edge-extension witness table."""

from pathlib import Path

root = Path(__file__).resolve().parents[1] / "lean/TuranK4Minus"
out = root / "OrbitCheck.lean"
with out.open("w") as f:
    f.write("""import TuranK4Minus.OrbitData

namespace TuranK4Minus.Orbit


-- A token either identifies a forbidden pattern, an edge already present,
-- or the permutation and representative whose image is the extension.
def step (i j : Nat) : Bool :=
  let base := host i
  let enlarged := base ||| (1 <<< j)
  let val := ((tokens i) >>> (26*j)) &&& 67108863
  if val < 140 then
    let bad := forbidden val
    (enlarged &&& bad) == bad
  else if val = 140 then enlarged == base
  else
    let u := val-141
    let target := u / 5040
    let perm := u % 5040
    decide (target < 8157) &&
      (((expanded target * kernels perm) >>> 1394) &&& 2199023255551 == enlarged)

def orbitChunk (k : Nat) : Bool := (List.range (min 64 (8157-k*64))).all fun ix =>
  (List.range 35).all (step (k*64+ix))

set_option maxHeartbeats 0
set_option maxRecDepth 20000
""")
    n = (8157 + 63) // 64
    for i in range(n):
        f.write(
            f"private theorem part{i} : orbitChunk {i} = true := by decide +kernel\n"
        )
    f.write("""
private theorem chunk_ok (k : Nat) (h : orbitChunk k = true) (i j : Nat)
    (lo : 64*k ≤ i) (hi : i < 64*k+64) (bound : i < 8157) (hj : j < 35) :
    step i j = true := by
  have hix : i-k*64 ∈ List.range (min 64 (8157-k*64)) := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h _ hix
  simpa [Nat.add_sub_of_le (show k*64 ≤ i by omega)] using List.all_eq_true.mp hrow j (List.mem_range.mpr hj)

theorem all_steps (i j : Nat) (hi : i < 8157) (hj : j < 35) : step i j = true := by
""")

    def split(a, b, ind):
        if a + 1 == b:
            return ind + f"exact chunk_ok {a} part{a} i j (by omega) (by omega) hi hj\n"
        m = (a + b) // 2
        return (
            ind
            + f"by_cases h{m} : i < {64 * m}\n"
            + ind
            + "· "
            + split(a, m, ind + "  ").lstrip()
            + ind
            + "· "
            + split(m, b, ind + "  ").lstrip()
        )

    f.write(split(0, n, "  ") + "\nend TuranK4Minus.Orbit\n")
