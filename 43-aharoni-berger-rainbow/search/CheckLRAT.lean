import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Sat Std.Tactic.BVDecide

/-- Read the one-clause-per-line DIMACS emitted by sat_kernel.py. -/
def readDimacs (path : System.FilePath) : IO (CNF Nat) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let ["p", "cnf", v, k] := lines.head!.splitOn " "
    | throw <| IO.userError "invalid header"
  let some variables := v.toNat? | throw <| IO.userError "invalid variable count"
  let some count := k.toNat? | throw <| IO.userError "invalid clause count"
  let mut clauses := #[]
  for line in lines.tail! do
    if line.isEmpty then continue
    let tokens := line.splitOn " "
    if tokens.getLast? != some "0" then throw <| IO.userError "unterminated clause"
    let clause ← tokens.dropLast.mapM fun token => do
      let some x := token.toInt? | throw <| IO.userError "invalid literal"
      if x == 0 || x.natAbs > variables then throw <| IO.userError "literal out of range"
      return (x.natAbs - 1, decide (x > 0))
    clauses := clauses.push clause
  if clauses.size != count then throw <| IO.userError "incorrect clause count"
  return ⟨clauses⟩

def main (stems : List String) : IO Unit := do
  if stems.isEmpty then throw <| IO.userError "expected one or more certificate file stems"
  for stem in stems do
    let cnf ← readDimacs (stem ++ ".cnf")
    let proof ← LRAT.loadLRATProof (stem ++ ".lrat")
    if !(LRAT.check proof cnf) then throw <| IO.userError ("invalid proof " ++ stem)
    IO.println ("verified " ++ stem)
