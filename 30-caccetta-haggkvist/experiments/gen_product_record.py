"""Update the public fractions and the independent maximum-score example."""

import argparse
import json
from pathlib import Path
from ch6_mul_round import table_scores
from ch6_verify_exact import TABLES

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"


def build(cert):
    p, q = cert["p"], cert["q"]
    if 100000 * p >= 33859 * q:
        raise ValueError("the selected fraction must be below 0.33859")
    target = root / "Solution.lean"
    text = target.read_text()
    a = text.index("theorem ch_oriented_record_alltime")
    b = text.index("theorem ch_oriented_record_6", a)
    text = (
        text[:a]
        + f"""theorem ch_oriented_record_alltime : Target_CH_Oriented {p} {q} :=
  Canon6.certified_six

theorem beat_volec_unpublished :
    ∃ p q : Nat, 0 < q ∧ 100000 * p < 33859 * q ∧ Target_CH_Oriented p q :=
  ⟨{p}, {q}, by decide, by decide, ch_oriented_record_alltime⟩

theorem ch_digraph_record_alltime : Target_CH_Digraph {p} {q} :=
  target_oriented_implies_digraph ch_oriented_record_alltime

"""
        + text[b:]
    )
    target.write_text(text)
    target = root / "Verify.lean"
    text = target.read_text()
    a = text.index("-- The independent Python maximum")
    extra = text[text.index("#print axioms Density.witnessedTerm_sum") :]
    best, host = max((v, h) for h, v in table_scores(cert).items())
    hs = [
        int(line[2:])
        for line in TABLES.read_text().splitlines()
        if line.startswith("H ")
    ]
    idx = hs.index(host)
    text = (
        text[:a]
        + f"""-- The independent Python maximum uses the same score, divided by 5!.
example : Canon6.repCode 6 {idx} = {host} := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : Canon6.recordGate (Canon6.tables.rep 6 {idx}) =
    120 * ({best} : Int) := by decide +kernel

example : Target_CH_Oriented {p} {q} := Solution.ch_oriented_record_alltime
example : ∃ p q : Nat, 0 < q ∧ 100000 * p < 33859 * q ∧ Target_CH_Oriented p q :=
  Solution.beat_volec_unpublished
example : Target_CH_Digraph {p} {q} := Solution.ch_digraph_record_alltime
example {{n : Nat}} (G : OrientedGraph n) (free : ¬G.HasDirectedTriangle)
    (w : Fin n → Nat) (pos : 0 < ((List.finRange n).map w).sum) :
    ∃ v, 0 < w v ∧ {q} * (((List.finRange n).filter (G.arc v)).map w).sum <
      {p} * ((List.finRange n).map w).sum := Canon6.weighted_six G free w pos
#print axioms Solution.ch_oriented_record_alltime
#print axioms Solution.beat_volec_unpublished
#print axioms Solution.ch_digraph_record_alltime

"""
        + extra
    )
    target.write_text(text)

    # A sparser certificate can make whole rooted-type modules obsolete.
    active = {(b["roots"], b["type"]) for b in cert["products"]}
    for prefix in ("ProductData6", "ProductRows6", "ProductValues6"):
        for module in root.glob(f"{prefix}_[0-9]*_[0-9]*.lean"):
            _, r, t = module.stem.split("_")
            if (int(r), int(t)) not in active:
                module.unlink()
                # Namespace-wide kernel replay also discovers old compiled modules.
                build_dir = root.parent / ".lake/build"
                for out_dir in ("lib/lean", "ir"):
                    cache = build_dir / out_dir / root.name
                    for artifact in cache.glob(f"{module.stem}.*"):
                        artifact.unlink()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    build(json.loads(p.parse_args().certificate.read_text()))
