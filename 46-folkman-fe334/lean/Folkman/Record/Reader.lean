import Lean

namespace Folkman.CertificateReader
open Lean Elab Command

private def part (bs : ByteArray) (i : Nat) := ((bs.extract i (i+8)).toUInt64LE!).toNat

-- Combine adjacent limbs in pairs so large literals take logarithmic assembly depth.
private def combine : Nat → Array Nat → Nat → Nat
  | 0, xs, _ => xs[0]?.getD 0
  | k+1, xs, width => Id.run do
    if xs.size ≤ 1 then return xs[0]?.getD 0
    let mut next := #[]
    for i in [:((xs.size+1)/2)] do
      next := next.push (xs[2*i]! + ((xs[2*i+1]?.getD 0) <<< width))
    return combine k next (2*width)

/-- Read proposed integers. Each generated definition contains an ordinary
kernel numeral. The reader supplies data only. -/
elab "recordNumerals" file:str first:num count:num : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let ns ← getCurrNamespace
  let mut cursor := 0
  for k in [:count.getNat] do
    let len := part bytes cursor
    let sign := bytes[cursor+8]!
    let shift := part bytes (cursor+9)
    cursor := cursor+17
    let mut limbs := #[]
    for _ in [:len] do
      limbs := limbs.push (part bytes cursor)
      cursor := cursor+8
    let mag := combine 24 limbs 64
    let num := mkApp2 (mkConst ``Nat.shiftLeft) (mkNatLit mag) (mkNatLit shift)
    let pos := mkApp (mkConst ``Int.ofNat) num
    let val := if sign=0 then pos else mkApp (mkConst ``Int.neg) pos
    liftCoreM <| addDecl <| .defnDecl {
      name := ns ++ Name.mkSimple ("number" ++ toString (first.getNat+k))
      levelParams := []
      type := mkConst ``Int
      value := val
      hints := .abbrev
      safety := .safe }
  unless cursor=bytes.size do throwError "Numeral file has trailing bytes"

end Folkman.CertificateReader

namespace Folkman.CertificateReader
open Lean Elab Command

private def little (bs : ByteArray) (i len : Nat) : Nat := Id.run do
  let mut v := if len<8 then 0 else part bs i
  let start := if len<8 then 0 else 8
  for j in [start:len] do
    v := v + (bs[i+j]!.toNat <<< (8*j))
  return v

/-- Read fixed-point factor rows whose redundant sign-extension bytes have
been removed. Widening is performed while elaborating each numeral. -/
elab "recordFactors" file:str first:num count:num : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let ns ← getCurrNamespace
  let mut cursor := 0
  for k in [:count.getNat] do
    let len := little bytes cursor 4
    let sign := bytes[cursor+4]!
    let shift := 160*little bytes (cursor+5) 2
    cursor := cursor+7
    let mut digits := #[]
    for block in [:(len+63)/64] do
      let narrow := bytes[cursor]!.toNat
      cursor := cursor+1
      unless 0<narrow && narrow≤20 do throwError "Invalid numeral width"
      let extension := (1 <<< 160) - (1 <<< (8*narrow))
      for _ in [:min 64 (len-block*64)] do
        let v := little bytes cursor narrow
        cursor := cursor+narrow
        digits := digits.push (if bytes[cursor-1]! < 128 then v else v+extension)
    let num := mkApp2 (mkConst ``Nat.shiftLeft) (mkNatLit (combine 24 digits 160)) (mkNatLit shift)
    let pos := mkApp (mkConst ``Int.ofNat) num
    let val := if sign=0 then pos else mkApp (mkConst ``Int.neg) pos
    liftCoreM <| addDecl <| .defnDecl {
      name := ns ++ Name.mkSimple ("number" ++ toString (first.getNat+k))
      levelParams := []
      type := mkConst ``Int
      value := val
      hints := .abbrev
      safety := .safe }
  unless cursor=bytes.size do throwError "Factor file has trailing bytes"

end Folkman.CertificateReader
