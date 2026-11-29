import Lean
import MMSConjecture.Triples

namespace MMSConjecture
open Lean Elab Term

-- The elaborator only proposes a numeral. A separate kernel equality proves
-- that the numeral is the union of the specified masks.
elab "unionDigits%" n:num d:num full:num parent:ident boxes:("[" num,* "]")* : term => do
  let parentName ← realizeGlobalConstNoOverloadWithInfo parent
  let info ← getConstInfo parentName
  let some value := info.value? | throwError "expected a numeral definition"
  let some start ← Meta.getNatValue? value | throwError "expected a numeral value"
  match n.getNat with
  | 0 => throwError "empty index domain"
  | width+1 =>
    let mut result := start
    for b in boxes do
      let values := b.raw[1].getSepArgs.map (fun v => v.isNatLit?.getD 0)
      let box := values.toList.map (fun a => Fin.ofNat (width+1) a)
      result := result ||| (if full.getNat=0 then starMask d.getNat box else fullMask d.getNat box)
    return mkNatLit result

end MMSConjecture
