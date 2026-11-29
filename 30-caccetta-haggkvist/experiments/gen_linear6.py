"""Cache the signed value of the linear rows on each canonical five-root extension."""

import itertools
import json
import sys
from pathlib import Path

from ch6_hosts import hosts
from ch_check import digits, encode
from gen_canon6 import packed

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"
cert = json.loads(Path(sys.argv[1]).read_text())
p = cert["p"]
q = cert["q"]
weights = {(k, t, m): v for k, t, m, v in cert["linear"]}
types = sorted(hosts(5))


def emit(name, imports, body):
    out = root / (name + ".lean")
    text = (
        "".join("import CaccettaHaggkvist." + x + "\n" for x in imports)
        + "\nnamespace CaccettaHaggkvist.Canon6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + body
        + "\nend CaccettaHaggkvist.Canon6\n"
    )
    if not out.exists() or out.read_text() != text:
        out.write_text(text)


chunks = []
for start in range(0, len(types), 8):
    vals = []
    for t in types[start : start + 8]:
        a = digits(t, 5)
        auto = [v for v in itertools.permutations(range(5)) if encode(a, v) == t]
        rows = []
        for m in range(1, 32):
            parents = [i for i in range(5) if m & 1 << i]
            stab = sum({v[i] for i in parents} == set(parents) for v in auto)
            scale = 120 // stab
            for kind in (0, 1):
                if (kind, t, m) in weights:
                    rows.append((kind, parents, scale * weights[kind, t, m]))
        for e in range(243):
            trits = [e // 3**j % 3 for j in range(5)]
            val = 0
            for kind, par, w in rows:
                if kind == 0:
                    val += w * (q * (trits[par[0]] == 1) - p)
                elif not all(trits[j] == 1 for j in par):
                    val += w * (q * all(trits[j] != 2 for j in par) - p)
            vals.append(2 * val if val >= 0 else -2 * val - 1)
    name = f"LinearLanes6_{start}"
    chunks.append(name)
    # Isolate the numeric data from the slower semantic validation.
    emit(
        name,
        ["PackedGram6"],
        packed(f"linearPack{start}", vals, max(vals).bit_length(), group=9),
    )


def tree(a, b):
    if b - a == 1:
        return f"linearPack{8 * a} ((i-{8 * a})*243+e)"
    m = (a + b) // 2
    return f"(if i < {8 * m} then {tree(a, m)} else {tree(m, b)})"


body = (
    "def linearCache (i e : Nat) : Int :=\n  let v := "
    + tree(0, len(chunks))
    + "\n  if v%2=0 then (v/2 : Nat) else -((v/2 : Nat) : Int)-1\n"
)
emit("LinearLanes6", chunks, body)

header = """def tagOK (h : Nat) := fiveIndex h == 0 ||
  (decide (fiveIndex h - 1 < 317) && repCode5 (fiveIndex h-1) == h)

def linearRows (start size : Nat) :=
  everyNat size (fun j => everyNat 243 (fun e => decide
    (linearCache (start+j) e = linAt (repCode5 (start+j)) e)))

theorem linearRows_spec {start size} (h : linearRows start size = true)
    (i e : Nat) (lo : start ≤ i) (hi : i < start+size) (he : e < 243) :
    linearCache i e = linAt (repCode5 i) e := by
  have h₁ := everyNat_spec h (i-start) (by omega)
  have h₂ := of_decide_eq_true (everyNat_spec h₁ e he)
  simpa [Nat.add_sub_of_le lo] using h₂
"""
emit(
    "LinearCacheDefs6", ["LinearLanes6", "LaneLookupBase6"], "open Flag6Data\n" + header
)
target = []
for start in range(0, 317, 8):
    size = min(317 - start, 8)
    name = f"LinearCacheCheck6_{start}"
    target.append(name)
    emit(
        name,
        ["LinearCacheDefs6"],
        f"theorem linRows_{start} : linearRows {start} {size} = true := by decide +kernel\n",
    )
# Check one packed word for each inactive group, and all 32 lanes in each
# of the 61 active groups. The packed word is inferred from fiveIndex.
chunks = sorted({h // 32 for h in types})
tag_proof = """open Flag6Data
/-- The only 32-index words that contain a canonical five-vertex type. -/
private def activeChunks : List Nat := CHUNKS
private theorem activeChecked : activeChunks.all (fun j =>
    everyNat 32 (fun i => tagOK (32*j+i))) = true := by decide +kernel

private theorem emptyPacked {f : Nat → Nat}
    (hf : everyNat 1846 (fun j => decide (f j = 0) || decide (j ∈ activeChunks)) = true)
    (e : Nat) (he : e < 59049) (hm : e/32 ∉ activeChunks) :
    (f (e/32) >>> (9*(e%32))) % 512 = 0 := by
  have hh := everyNat_spec hf (e/32) (by omega)
  have h0 : f (e/32)=0 := by simpa [hm] using hh
  simp [h0]

theorem tagChecked : everyNat 59049 tagOK = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he := List.mem_range.mp he
  by_cases hm : e/32 ∈ activeChunks
  · have hv := everyNat_spec (List.all_eq_true.mp activeChecked _ hm) (e%32) (Nat.mod_lt _ (by decide))
    simpa only [Nat.div_add_mod] using hv
  · have hz : fiveIndex e=0 := by
      unfold fiveIndex
      apply emptyPacked (e:=e) (he:=he) (hm:=hm)
      decide +kernel
    simp [tagOK,hz]
""".replace("CHUNKS", str(chunks))
emit("LinearTags6", ["LinearCacheDefs6"], tag_proof)


def cover(items, indent):
    if len(items) == 1:
        a = items[0]
        return (
            indent + f"exact linearRows_spec linRows_{a} i e (by omega) (by omega) he"
        )
    m = len(items) // 2
    return (
        indent
        + f"by_cases h{items[m]} : i < {items[m]}\n"
        + indent
        + "· "
        + cover(items[:m], indent + "  ").lstrip()
        + "\n"
        + indent
        + "· "
        + cover(items[m:], indent + "  ").lstrip()
    )


body = (
    """open Flag6Data
theorem linCache_ok (i e : Nat) (hi : i < 317) (he : e < 243) :
    linearCache i e = linAt (repCode5 i) e := by
"""
    + cover(list(range(0, 317, 8)), "  ")
    + """

def cachedLin (h e : Nat) : Int :=
  if h < 59049 ∧ e < 243 then
    if fiveIndex h = 0 then 0 else linearCache (fiveIndex h-1) e
  else linAt h e

theorem cachedLin_eq (h e : Nat) : cachedLin h e = linAt h e := by
  unfold cachedLin
  split
  · rename_i hr
    by_cases empty : fiveIndex h = 0
    · simp [empty,linAt]
    · rw [if_neg empty]
      have tags := everyNat_spec tagChecked h hr.1
      simp [tagOK, empty] at tags
      rw [linCache_ok _ _ tags.1 hr.2, tags.2]
  · rfl

def cachedFromKeys (a b t c d e f v : Nat) : Int :=
  (120*thresholdQ : Nat) * (gram0.dot 0 (index0 a) (index0 b) +
    gram2.dot t (index2 c) (index2 d) + gram4.dot c (index4 e) (index4 f)) +
    cachedLin e v

def checkedLane (u : Nat) : Int :=
"""
)
fields = ["a", "b", "t", "c", "d", "e", "f", "v"]
for i, (n, b) in enumerate(
    zip(fields, [32, 32, 4, 1024, 1024, 65536, 65536, 256], strict=True)
):
    body += f"  let {n} := u%{b}\n"
    if i < 7:
        body += f"  let u := u/{b}\n"
body += "  cachedFromKeys a b t c d e f v\n"
body += """theorem lane_agrees (u : Nat) : checkedLane u = laneEval u := by
  have eqf : cachedLin = linAt := by funext h e; exact cachedLin_eq h e
  simp only [checkedLane, laneEval, cachedFromKeys, fromKeys, eqf]

def classScore (g : Matrix) := laneSum laneBase checkedLane 720 (fastKeys (slot g))

theorem class_score_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    classScore (sampled G xs) = symmetricScore Flag6Data.score (sampled G xs) := by
  unfold classScore
  rw [show checkedLane = laneEval from funext lane_agrees]
  exact fast_sample G xs len
"""
# Sign checks need only the concrete evaluator. They can run concurrently
# with the independent proof that its lookup tables agree with the flag rows.
a = body.index("def cachedLin")
b = body.index("theorem cachedLin_eq")
c = body.index("def cachedFromKeys")
d = body.index("theorem lane_agrees")
e = body.index("def classScore")
f = body.index("theorem class_score_sample")
emit(
    "ClassScoreDefs6",
    ["LinearLanes6", "LaneLookupBase6", "BatchWeightsChecked6"],
    "open Flag6Data\n" + body[a:b] + body[c:d] + body[e:f],
)
emit(
    "ClassScore6",
    ["ClassScoreDefs6", "BatchScore6", "LinearTags6", *target],
    body[:a] + body[b:c] + body[d:e] + body[f:],
)
