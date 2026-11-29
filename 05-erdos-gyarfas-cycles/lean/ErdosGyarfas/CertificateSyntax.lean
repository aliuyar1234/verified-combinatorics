import Lean
import ErdosGyarfas.ForcingTree

namespace ErdosGyarfas.ForcingTree
open Lean Elab Term

/-- Read postfix certificate data into ordinary constructor terms. Kernel checking
uses the same Tree and check as a hand-written certificate. -/
elab "cert%" data:str : term => do
  let mut stack : List Expr := []
  for item in data.getString.splitOn ";" do
    let ns ← (item.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some n => pure (mkRawNatLit n)
      | none => throwError "invalid certificate numeral"
    let list (xs : List Expr) := xs.foldr (fun x tail =>
      mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) x tail)
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))
    match ns, stack with
    | op :: e :: vs, _ =>
      if op == mkRawNatLit 0 then
        stack := mkApp2 (mkConst ``Tree.cycle) e (list vs) :: stack
        continue
      if op == mkRawNatLit 1 then
        stack := mkApp (mkConst ``Tree.path) (list (e::vs)) :: stack
        continue
      if op == mkRawNatLit 2 then
        if let ([b], z::y::rest) := (vs,stack) then
          stack := mkApp4 (mkConst ``Tree.split) e b y z :: rest
          continue
      if op == mkRawNatLit 3 then
        if let ([], next::rest) := (vs,stack) then
          stack := mkApp2 (mkConst ``Tree.grow) e next :: rest
          continue
      if op == mkRawNatLit 4 && vs.isEmpty then
        stack := mkApp (mkConst ``Tree.use) e :: stack
        continue
    | _, _ => pure ()
    throwError "malformed certificate instruction"
  let [tree] := stack | throwError "certificate does not encode one tree"
  return tree

end ErdosGyarfas.ForcingTree
