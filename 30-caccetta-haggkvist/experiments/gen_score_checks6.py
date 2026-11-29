"""Split the 6583 exact class-score checks into independent Lean modules."""

from pathlib import Path

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"


def emit(name, imports, body):
    path = root / (name + ".lean")
    text = (
        "".join("import CaccettaHaggkvist." + m + "\n" for m in imports)
        + "\nnamespace CaccettaHaggkvist.Canon6\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
        + body
        + "\nend CaccettaHaggkvist.Canon6\n"
    )
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


emit(
    "ClassCheckDefs6",
    ["RecordGate6"],
    """def scoreRows (start count : Nat) :=
  everyNat count (fun j => decide (recordGate (tables.rep 6 (start+j)) < 0))

theorem scoreRows_spec {start count} (h : scoreRows start count = true)
    (i : Nat) (lo : start ≤ i) (hi : i < start+count) : recordGate (tables.rep 6 i) < 0 := by
  have h₁ := of_decide_eq_true (everyNat_spec h (i-start) (by omega))
  simpa [Nat.add_sub_of_le lo] using h₁
""",
)


def cover(items, indent, leaf):
    if len(items) == 1:
        return indent + leaf(items[0])
    half = len(items) // 2
    m = items[half]
    return (
        indent
        + f"by_cases h{m} : i < {m}\n"
        + indent
        + "· "
        + cover(items[:half], indent + "  ", leaf).lstrip()
        + "\n"
        + indent
        + "· "
        + cover(items[half:], indent + "  ", leaf).lstrip()
    )


mods = []
for start in range(0, 6583, 64):
    end = min(start + 64, 6583)
    name = f"ClassCheck6_{start}"
    mods.append(name)
    parts = list(range(start, end, 4))
    body = "".join(
        f"private theorem part{i} : scoreRows {i} {min(4, end - i)} = true := by decide +kernel\n"
        for i in parts
    )
    body += f"theorem negativeFrom{start} (i : Nat) (lo : {start} ≤ i) (hi : i < {end}) : recordGate (tables.rep 6 i) < 0 := by\n"
    body += (
        cover(
            parts,
            "  ",
            lambda i: f"exact scoreRows_spec part{i} i (by omega) (by omega)",
        )
        + "\n"
    )
    emit(name, ["ClassCheckDefs6"], body)
body = "theorem negative_classes (i : Nat) (hi : i < 6583) : recordGate (tables.rep 6 i) < 0 := by\n"
body += (
    cover(
        list(range(0, 6583, 64)),
        "  ",
        lambda i: f"exact negativeFrom{i} i (by omega) (by omega)",
    )
    + "\n"
)
emit("ClassChecks6", mods, body)
