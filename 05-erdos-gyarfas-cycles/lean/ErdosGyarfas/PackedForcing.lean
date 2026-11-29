import Lean
import ErdosGyarfas.ForcingTree

namespace ErdosGyarfas.PackedForcing

/-- The first `last` names have a full adjacency matrix, in row-major order.
The newest name has two masks specifying its known edges and nonedges. -/
structure Layout where
  last : Nat
  square : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Inhabited

def one (i : Nat) := (1 : Nat) <<< i

def oldRow (s : Layout) (i : Nat) := (s.square >>> (i*s.last)) % one s.last

def row (s : Layout) (i : Nat) :=
  if i == s.last then s.yes % one s.last
  else oldRow s i ||| (if s.yes.testBit i then one s.last else 0)

def known (s : Layout) (i : Nat) :=
  if i == s.last then s.yes ||| s.no ||| one s.last
  else (one s.last - 1) ||| (if (s.yes ||| s.no).testBit i then one s.last else 0)

def edge (s : Layout) (a b : Nat) :=
  if a == s.last then b != s.last && s.yes.testBit b
  else if b == s.last then s.yes.testBit a
  else s.square.testBit (a*s.last+b)

def matchRow (s : Layout) (i dom val : Nat) := (row s i &&& dom == val) && (known s i &&& dom == dom)

/-- Certificate names are base-64 digits, starting at the least significant digit. -/
def atPos (p i : Nat) := (p >>> (6*i)) % 64

/-- Every digit must be in bounds, distinct from earlier digits and satisfy
the local test. The final test can compare the resulting set to a supplied mask. -/
def scan (size p : Nat) (test : Nat → Nat → Bool) (finish : Nat → Bool) :
    Nat → Nat → Nat → Bool
  | 0, _, seen => finish seen
  | t+1, i, seen =>
    let x := atPos p i
    (x < size && !seen.testBit x && test i x) && scan size p test finish t (i+1) (seen ||| one x)

def cycle (s : Layout) (e p : Nat) :=
  2 ≤ e && e ≤ 5 && scan (s.last+1) p
    (fun i x => edge s x (atPos p ((i+1) % (2^e)))) (fun _ => true) (2^e) 0 0

def pathRow (s : Layout) (k p dom i x : Nat) :=
  let prev := if 0<i then one (atPos p (i-1)) else 0
  let next := if i+1<k then one (atPos p (i+1)) else 0
  matchRow s x dom (prev ||| next)

def path (s : Layout) (k p dom : Nat) :=
  scan (s.last+1) p (pathRow s k p dom) (fun seen => seen == dom) k 0 0

def mapRow (p bits : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i =>
    if bits >>> i == 0 then 0 else
      (if bits.testBit i then one (atPos p i) else 0) ||| mapRow p bits fuel (i+1)

def graftRow (s r : Layout) (p dom w i x : Nat) :=
  x != w && matchRow s x dom (mapRow p (oldRow r i) r.last 0) &&
    (!r.yes.testBit i || edge s w x) && (!r.no.testBit i || ((known s w).testBit x && !edge s w x))

def graft (s r : Layout) (p dom : Nat) :=
  let w := atPos p r.last
  w ≤ s.last && scan (s.last+1) p (graftRow s r p dom w) (fun seen => seen == dom) r.last 0 0

inductive Rule
  | cycle (e p : Nat)
  | path (p dom : Nat)
  | same (i : Nat)
  | graft (i p dom : Nat)
  | split (j : Nat) (yes no : Rule)

def valid (k : Nat) (refs : List Layout) (s : Layout) : Rule → Bool
  | .cycle e p => cycle s e p
  | .path p dom => path s k p dom
  | .same i => refs[i]? == some s
  | .graft i p dom => match refs[i]? with | none => false | some r => graft s r p dom
  | .split j y z => j < s.last &&
      valid k refs {s with yes := s.yes ||| one j} y &&
      valid k refs {s with no := s.no ||| one j} z

inductive Segment
  | fresh (u : Nat) (next : Layout) (t : Rule)
  | plain (t : Rule)

def verifies (k : Nat) (refs : List Layout) (s : Layout) : Segment → Bool
  | .plain t => valid k refs s t
  | .fresh u next t => u ≤ s.last && (s.yes ||| s.no) == one s.last-1 &&
    ((List.range (s.last+1)).filter (edge s u)).length ≤ 2 &&
    next.last == s.last+1 && next.yes == one u && next.no == 0 &&
    ((List.range (s.last+1)).all fun i => oldRow next i == row s i) &&
    valid k refs next t

open Lean Elab Term

/-- Parse postfix data into ordinary constructor terms checked by the kernel. -/
elab "packed%" data:str : term => do
  let mut stack : List Expr := []
  for item in data.getString.splitOn ";" do
    let ns ← (item.splitOn " ").mapM fun s => match s.toNat? with
      | some n => pure n
      | none => throwError "invalid number"
    let z := mkRawNatLit
    match ns, stack with
    | [0,e,p], _ => stack := mkApp2 (mkConst ``Rule.cycle) (z e) (z p) :: stack
    | [1,p,d], _ => stack := mkApp2 (mkConst ``Rule.path) (z p) (z d) :: stack
    | [4,i], _ => stack := mkApp (mkConst ``Rule.same) (z i) :: stack
    | [5,i,p,d], _ => stack := mkApp3 (mkConst ``Rule.graft) (z i) (z p) (z d) :: stack
    | [2,j], n::y::xs => stack := mkApp3 (mkConst ``Rule.split) (z j) y n :: xs
    | _, _ => throwError "bad rule"
  let [tree] := stack | throwError "bad tree"
  return tree

end ErdosGyarfas.PackedForcing
