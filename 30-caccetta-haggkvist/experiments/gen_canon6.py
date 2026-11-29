"""Emit relabeling witnesses for each extension of a canonical parent."""

from array import array
from itertools import permutations
from pathlib import Path

from ch6_hosts import hosts, orbit
from ch_check import digits, encode

ROOT = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"


def packed(name, values, bits, group=32):
    literals = [
        sum(v << (bits * j) for j, v in enumerate(values[i : i + group]))
        for i in range(0, len(values), group)
    ]

    def tree(lo, hi):
        if hi - lo == 1:
            return str(literals[lo])
        mid = (lo + hi) // 2
        return f"(if j < {mid} then {tree(lo, mid)} else {tree(mid, hi)})"

    return (
        f"private def {name}Chunk (j : Nat) : Nat :=\n  {tree(0, len(literals))}\n"
        f"def {name} (i : Nat) : Nat := ({name}Chunk (i/{group}) >>> ({bits}*(i%{group}))) % {2**bits}\n"
    )


def word_code(p):
    cur = list(range(len(p)))
    moves = []
    for i, a in enumerate(p):
        j = cur.index(a)
        while j > i:
            cur[j], cur[j - 1] = cur[j - 1], cur[j]
            moves.append(j)
            j -= 1
    return sum(v << (3 * k) for k, v in enumerate(moves))


def emit(name, imports, body):
    header = "".join(f"import CaccettaHaggkvist.{mod}\n" for mod in imports)
    (ROOT / (name + ".lean")).write_text(
        header
        + "\nnamespace CaccettaHaggkvist.Canon6\n"
        + "set_option maxRecDepth 100000\n"
        + body
        + "\nend CaccettaHaggkvist.Canon6\n"
    )


def generate():
    reps = [[0], [0]] + [sorted(hosts(k)) for k in range(2, 7)]
    assert list(map(len, reps)) == [1, 1, 2, 6, 32, 317, 6583]
    data = []
    parts = []
    for k in range(7):
        data.append(packed(f"repCode{k}", reps[k], max(1, max(reps[k]).bit_length())))
        perms = list(permutations(range(k)))
        data.append(
            packed(
                f"wordCode{k}",
                [word_code(p) for p in perms],
                max(1, 3 * k * (k - 1) // 2),
            )
        )
        if k == 0:
            continue
        inv = {p: i for i, p in enumerate(perms)}
        back = [inv[tuple(p.index(i) for i in range(k))] for p in perms]
        table = array("I", [0]) * (3 ** (k * (k - 1) // 2))
        for i, h in enumerate(reps[k]):
            for b, code in zip(back, orbit(k, h) if k >= 2 else [0], strict=True):
                table[code] = 216 + 720 * i + b
        entries = []
        for h in reps[k - 1]:
            g = digits(h, k - 1)
            for e in range(3 ** (k - 1)):
                rel = [e // 3**j % 3 for j in range(k - 1)]
                a = [[0] + [(-v) % 3 for v in rel]] + [
                    [v] + row for v, row in zip(rel, g, strict=True)
                ]
                code = encode(a, tuple(range(k)))
                v = table[code]
                if not v:
                    u, j, z = next(
                        (u, j, z)
                        for u, j, z in permutations(range(k), 3)
                        if a[u][j] == a[j][z] == a[z][u] == 1
                    )
                    v = 36 * u + 6 * j + z
                entries.append(v)
        part = f"Canon6Data{k}"
        emit(part, ["Canon6"], packed(f"entry{k}", entries, max(entries).bit_length()))
        parts.append(part)
    for name, lst in [
        ("repCode", [f"repCode{k}" for k in range(7)]),
        ("wordCode", [f"wordCode{k}" for k in range(7)]),
        ("entryCode", [f"entry{k}" for k in range(1, 7)]),
    ]:
        data.append(
            f"def {name} : Nat → Nat → Nat\n"
            + "".join(f"  | {i} => {v}\n" for i, v in enumerate(lst))
            + "  | _ => fun _ => 0\n"
        )
    data.append(
        "def repCount : Nat → Nat\n"
        + "".join(f"  | {k} => {len(row)}\n" for k, row in enumerate(reps))
        + "  | _ => 0\n"
    )
    data.append("""def wordDigits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => if v == 0 then [] else (v%8 - 1) :: wordDigits n (v/8)

private def digit (k h i j : Nat) : FlagCertificate.E :=
  let a := min i j
  let b := max i j
  let index := a*(2*k-a-1)/2 + (b-a-1)
  let e := match h/3^index%3 with
    | 0 => FlagCertificate.E.z | 1 => .f | _ => .b
  if i == j then .z else if i < j then e else e.rev

def tables : Tables where
  count := repCount
  rep k i := (List.range k).map fun a => (List.range k).map (digit k (repCode k i) a)
  entry k i e := entryCode k (i*3^k+e)
  word k i := wordDigits 15 (wordCode k i)
""")
    emit("Canon6Tables", parts, "\n".join(data))


def checks():
    imports = []
    theorems = []
    for k, num in enumerate([1, 1, 2, 6, 32, 317]):
        per = 8 if k == 5 else 32
        names = []
        for start in range(0, num, per):
            size = min(per, num - start)
            name = f"Canon6Check{k}_{start}"
            imports.append(name)
            names.append((start, size))
            (ROOT / (name + ".lean")).write_text(
                "import CaccettaHaggkvist.Canon6CheckDefs\n"
                "namespace CaccettaHaggkvist.Canon6\n"
                "set_option maxRecDepth 100000\n"
                "set_option maxHeartbeats 0\n"
                f"theorem rows{k}_{start} : rows {k} {start} {size} = true := by decide\n"
                "end CaccettaHaggkvist.Canon6\n"
            )

        def tree(items, indent):
            if len(items) == 1:
                lo, sz = items[0]
                return (
                    indent
                    + f"exact rows_spec rows{k}_{lo} i e (by omega) (by omega) he"
                )
            m = len(items) // 2
            return (
                indent
                + f"by_cases h{items[m][0]} : i < {items[m][0]}\n"
                + indent
                + "· "
                + tree(items[:m], indent + "  ").lstrip()
                + "\n"
                + indent
                + "· "
                + tree(items[m:], indent + "  ").lstrip()
            )

        theorems.append(
            f"theorem level{k} (i e : Nat) (hi : i < {num}) (he : e < 3^{k}) : step tables {k} i e = true := by\n"
            + tree(names, "  ")
        )
    s = (
        "".join("import CaccettaHaggkvist." + n + "\n" for n in imports)
        + "\nnamespace CaccettaHaggkvist.Canon6\n"
        + "\n\n".join(theorems)
    )
    s += "\n\ntheorem checked : ∀ k < 6, ∀ i < tables.count k, ∀ e < 3^k, step tables k i e = true := by\n  intro k hk i hi e he\n"
    for k in range(6):
        s += f"  by_cases h : k = {k}\n  · subst k; exact level{k} i e hi he\n"
    s += "  omega\n\nend CaccettaHaggkvist.Canon6\n"
    (ROOT / "Canon6Checked.lean").write_text(s)


if __name__ == "__main__":
    generate()
    checks()
