"""Build three small lookup tables for the permutation score and certify their meaning."""

import argparse
import json
import re
from pathlib import Path

from ch6_hosts import hosts
from ch_check import flag
from gen_canon6 import packed

ROOT = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"


def generate(certificate):
    block = next(b for b in certificate["squares"] if b["roots"] == 0)
    rows = [(d, dict(row)) for d, row in block["factors"]]
    first = min(key for _, row in rows for key in row)
    # The packed index table fills its five unused trailing entries with index zero.
    labels = [flag(i, 3, 0) for i in range(27)] + [first] * 5
    small = [
        sum(d * r.get(a, 0) * r.get(b, 0) for d, r in rows)
        for a in labels
        for b in labels
    ]
    encoded = [2 * x if x >= 0 else -2 * x - 1 for x in small]
    four = sum(1 << h for h in hosts(4))
    five = sum(1 << h for h in hosts(5))
    s = """import CaccettaHaggkvist.ClassScoreDefs6

namespace CaccettaHaggkvist.Canon6
open Flag6Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    s += packed("smallCode", encoded, max(encoded).bit_length())
    s += f"private def live4 : Nat := 0x{four:x}\nprivate def live5 : Nat := 0x{five:x}\n"
    s += """private def smallDot (a b : Nat) : Int :=
  let z := smallCode (32*a+b)
  if z%2=0 then (z/2 : Nat) else -((z/2+1 : Nat) : Int)

private theorem smallChecked : everyNat 32 (fun a => everyNat 32 (fun b =>
    decide (smallDot a b = gram0.dot 0 (index0 a) (index0 b)))) = true := by decide +kernel

private theorem fourChecked : everyNat 1024 (fun c =>
    live4.testBit c || decide (dimension4 c = 0)) = true := by decide +kernel

private theorem rep5Live : everyNat 317 (fun i => live5.testBit (repCode5 i)) = true := by decide +kernel

private def fastLin (e v : Nat) : Int :=
  if e < 59049 ∧ v < 243 then
    (if live5.testBit e then (if fiveIndex e = 0 then 0 else linearCache (fiveIndex e-1) v) else 0)
  else linAt e v

private theorem fastLin_eq (e v : Nat) : fastLin e v = cachedLin e v := by
  unfold fastLin cachedLin
  split
  · rename_i h
    by_cases z : fiveIndex e = 0
    · simp [z]
    · have tags := everyNat_spec tagChecked e h.1
      simp [tagOK,z] at tags
      have live := everyNat_spec rep5Live _ tags.1
      rw [tags.2] at live
      simp [live,z]
  · rfl

private def gatedKeys (a b t c d e f v : Nat) : Int :=
  let two := if t < 2 then gram2.dot t (index2 c) (index2 d) else 0
  let four := if live4.testBit c then gram4.dot c (index4 e) (index4 f) else 0
  (120*thresholdQ : Nat) * (smallDot a b + two + four) + fastLin e v

private theorem gatedKeys_eq (a b t c d e f v : Nat) (ha : a<32) (hb : b<32)
    (ht : t<4) (hc : c<1024) : gatedKeys a b t c d e f v = cachedFromKeys a b t c d e f v := by
  have sm := of_decide_eq_true (everyNat_spec (everyNat_spec smallChecked a ha) b hb)
  have two : (if t < 2 then gram2.dot t (index2 c) (index2 d) else 0) =
      gram2.dot t (index2 c) (index2 d) := by
    split
    · rfl
    · rename_i h
      have z : dimension2 t = 0 := by
        rcases (show t=2 ∨ t=3 by omega) with rfl | rfl <;> decide
      exact (inactive2 z _ _).symm
  have four : (if live4.testBit c then gram4.dot c (index4 e) (index4 f) else 0) =
      gram4.dot c (index4 e) (index4 f) := by
    cases h : live4.testBit c with
    | true => rfl
    | false =>
      have z := everyNat_spec fourChecked c hc
      have hz : dimension4 c = 0 := by simpa [h] using z
      exact (inactive4 hz _ _).symm
  simp only [gatedKeys, cachedFromKeys, sm, two, four, fastLin_eq]

def fastLane (u : Nat) : Int :=
  gatedKeys (u%32) ((u >>> 5)%32) ((u >>> 10)%4) ((u >>> 12)%1024)
    ((u >>> 22)%1024) ((u >>> 32)%65536) ((u >>> 48)%65536) ((u >>> 64)%256)

private theorem fastLane_eq (u : Nat) : fastLane u = checkedLane u := by
  unfold fastLane
  rw [gatedKeys_eq _ _ _ _ _ _ _ _ (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  simp only [checkedLane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

def gatedScore (g : Matrix) := laneSum laneBase fastLane 720 (fastKeys (slot g))

theorem gatedScore_eq (g : Matrix) : gatedScore g = classScore g := by
  have h : fastLane = checkedLane := funext fastLane_eq
  simp only [gatedScore, classScore, h]

end CaccettaHaggkvist.Canon6
"""
    header, declarations = s.split("set_option maxHeartbeats 0\n", 1)
    header += "set_option maxHeartbeats 0\n"
    footer = "end CaccettaHaggkvist.Canon6\n"
    sections = re.split(
        r"(?m)(?=^(?:private )?(?:def|theorem) )", declarations.removesuffix(footer)
    )
    numeric = "".join(
        section for section in sections if section.startswith(("def ", "private def "))
    )
    for name in ("live4", "live5", "smallDot", "fastLin", "gatedKeys"):
        numeric = numeric.replace(f"private def {name} ", f"def {name} ")
    evidence = "".join(
        section
        for section in sections
        if section.startswith(("theorem ", "private theorem "))
    )
    proof_header = header.replace(
        "import CaccettaHaggkvist.ClassScoreDefs6",
        "import CaccettaHaggkvist.GateLookup6\nimport CaccettaHaggkvist.LinearTags6",
    )
    for filename, text in [
        ("GateLookup6", header + numeric + footer),
        ("GateScore6", proof_header + evidence + footer),
    ]:
        path = ROOT / (filename + ".lean")
        if not path.exists() or path.read_text() != text:
            path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    generate(json.loads(parser.parse_args().certificate.read_text()))
