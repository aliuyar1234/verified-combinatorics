"""Pack the feature indices of all 720 permutations into lanes of one integer."""

import sys
from itertools import combinations, permutations
from pathlib import Path

D = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"
items = [
    ("left3", (0, 1, 2), 5),
    ("right3", (3, 4, 5), 5),
    ("root2", (0, 1), 2),
    ("left4", (0, 1, 2, 3), 10),
    ("right4", (0, 1, 4, 5), 10),
    ("left5", (0, 1, 2, 3, 4), 16),
    ("right5", (0, 1, 2, 3, 5), 16),
    ("last", None, 8),
]
edges = [
    list(combinations(v, 2)) if v else [(i, 5) for i in range(5)] for _, v, _ in items
]


def file(name, imports, body):
    p = D / (name + ".lean")
    s = (
        "".join("import CaccettaHaggkvist." + x + "\n" for x in imports)
        + "\nnamespace CaccettaHaggkvist.Canon6\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + body
        + "\nend CaccettaHaggkvist.Canon6\n"
    )
    if not p.exists() or p.read_text() != s:
        p.write_text(s)


def nested(exprs, base):
    s = "0"
    for k, x in reversed(list(enumerate(exprs))):
        s = f"{x} + {base[k]}*({s})"
    return s


def masked(exprs, base):
    s = "linear_zero"
    for k, x in reversed(list(enumerate(exprs))):
        s = f"linear_add ({x}) (linear_scale ({s}) {base[k]})"
    return s


def bounded(parts):
    acc = "(by decide : 0 < 1)"
    for value in reversed(parts):
        acc = f"(digitBound ({value}) {acc})"
    return acc


body = """private theorem digitBound {a b B k : Nat} (ha : a < B) (hb : b < k) :
    a + B*b < B*k := by
  calc
    a+B*b < B+B*b := Nat.add_lt_add_right ha _
    _ = B*(b+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ B*k := Nat.mul_le_mul_left B hb

"""
for (name, vs, b), terms in zip(items, edges, strict=True):
    body += (
        f"def {name}Key (m : Grid) : Nat := "
        + nested([f"m {i} {j}" for i, j in terms], [3] * len(terms))
        + "\n"
    )
    body += (
        f"private theorem {name}Linear (p) : GridLinear (fun m => {name}Key (reorderGrid p m)) :=\n  "
        + masked(
            [f"linear_entry (origin p {i}) (origin p {j})" for i, j in terms],
            [3] * len(terms),
        )
        + "\n"
    )
    body += f"theorem {name}Bound (m : Grid) (h : ∀ i j, m i j < 3) : {name}Key m < {2**b} := by\n"
    body += (
        "  exact Nat.lt_of_lt_of_le "
        + bounded([f"h {i} {j}" for i, j in terms])
        + " (by decide)\n"
    )

body += (
    "\ndef laneKey (m : Grid) : Nat := "
    + nested([f"{name}Key m" for name, _, _ in items], [2**b for _, _, b in items])
    + "\n"
)
body += (
    "theorem laneLinear (p) : GridLinear (fun m => laneKey (reorderGrid p m)) :=\n  "
    + masked([f"{name}Linear p" for name, _, _ in items], [2**b for _, _, b in items])
    + "\n"
)
B = 2 ** sum(b for _, _, b in items)
body += f"def laneBase : Nat := {B}\n"
body += (
    "theorem laneBound (m : Grid) (h : ∀ i j, m i j < 3) : laneKey m < laneBase := by\n"
)
body += "  exact " + bounded([f"{name}Bound m h" for name, _, _ in items]) + "\n"
body += "def keysOfOrders (m : Grid) := evalBase laneBase (fun p => laneKey (reorderGrid p m)) 720\n"
body += "theorem keysLinear : GridLinear keysOfOrders := linear_evalBase laneLinear laneBase 720\n"
file("BatchKeys6", ["Batch6"], body)
# Coefficients in a lane for cells of a permuted grid
weight = [[0] * 6 for _ in range(6)]
offset = 0
for (_, _, b), pairs in zip(items, edges, strict=True):
    for k, (i, j) in enumerate(pairs):
        weight[i][j] += 3**k << offset
    offset += b
perms = list(permutations(range(6)))
packed = [[0] * 6 for _ in range(6)]
for p in perms:
    for i in range(6):
        for j in range(6):
            packed[p[i]][p[j]] = B * packed[p[i]][p[j]] + weight[i][j]

sys.set_int_max_str_digits(0)
body = "def laneWeights (i j : Fin 6) : Nat :=\n  "
body += (
    "match i.val, j.val with\n"
    + "".join(
        f"  | {i}, {j} => {packed[i][j]}\n"
        for i in range(6)
        for j in range(6)
        if i != j
    )
    + "  | _, _ => 0\n"
)
file("BatchWeights6", ["BatchKeys6"], body)
for i in range(6):
    body = f"theorem weightRow{i} : (List.finRange 6).all (fun j => decide (keysOfOrders (unitGrid {i} j) = laneWeights {i} j)) = true := by decide +kernel\n"
    file(f"BatchWeightRow{i}", ["BatchWeights6"], body)
body = "theorem weights_ok (i j : Fin 6) : keysOfOrders (unitGrid i j) = laneWeights i j := by\n  rcases i with ⟨i,h⟩\n  match i with\n"
for i in range(6):
    body += f"  | {i} => exact of_decide_eq_true (List.all_eq_true.mp weightRow{i} j (by simp))\n"
body += "  | k+6 => omega\n"
body += "def fastKeys (m : Grid) := nsum (List.finRange 6) (fun i => nsum (List.finRange 6) (fun j => m i j * laneWeights i j))\n"
body += "theorem fastKeys_eq (m : Grid) : fastKeys m = keysOfOrders m := by\n  rw [linear_cells keysLinear]; simp only [weights_ok]; rfl\n"
file("BatchWeightsChecked6", [f"BatchWeightRow{i}" for i in range(6)], body)


s = """import CaccettaHaggkvist.Flag6Data
import CaccettaHaggkvist.BatchWeightsChecked6

namespace CaccettaHaggkvist.Canon6
open FlagCertificate Density Flag6Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

"""
for n in [5, 6]:
    edges = list(combinations(range(n), 2))
    lookup = {v: f"x{k}" for k, v in enumerate(edges)}

    def matrix(n):
        rows = []
        for i in range(n):
            r = []
            for j in range(n):
                t = (
                    ".z"
                    if i == j
                    else (lookup[i, j] if i < j else f"({lookup[j, i]}).rev")
                )
                r.append(t)
            rows.append("[" + ",".join(r) + "]")
        return "[\n    " + ",\n    ".join(rows) + "]"

    s += (
        f"def make{n} ("
        + " ".join(lookup.values())
        + " : E) : Matrix := "
        + matrix(n)
        + "\n"
    )
s += """private theorem self_rel {n} (G : OrientedGraph n) (x : Fin n) : rel G x x = .z := by
  simp [rel,G.loopless]

private theorem sample_six {n} (G : OrientedGraph n) (a b c d e z : Fin n) :
    sampled G [a,b,c,d,e,z] = make6 """
names = "abcdez"
s += " ".join(f"(rel G {a} {b})" for a, b in combinations(names, 2))
s += " := by simp [sampled, make6, rel_rev, self_rel]\n"
s += (
    """private def getE (l : List E) (i : Nat) : E := l[i]?.getD .z
def backFive (u : List E) : Matrix := make5 """
    + " ".join(f"(getE u {i})" for i in range(10))
    + "\n"
)
s += """def linAt (key ext : Nat) : Int :=
  if fiveIndex key = 0 then 0 else
    let v := unpack 5 ext
    linValue linearFeatures thresholdP thresholdQ (backFive (unpack 10 key))
      (fun i => getE v i == .f) (fun i => getE v i == .b)

def fromKeys (a b t c d e f v : Nat) : Int :=
  (120*thresholdQ : Nat) * (gram0.dot 0 (index0 a) (index0 b) +
    gram2.dot t (index2 c) (index2 d) + gram4.dot c (index4 e) (index4 f)) +
    linAt e v

def laneEval (u : Nat) : Int :=
"""
widths = [32, 32, 4, 1024, 1024, 65536, 65536, 256]
fields = ["left3", "right3", "root2", "left4", "right4", "left5", "right5", "last"]
for i, (name, w) in enumerate(zip(fields, widths)):
    s += f"  let {name} := u%{w}\n"
    if i < 7:
        s += f"  let u := u/{w}\n"
s += "  fromKeys " + " ".join(fields) + "\n"
s += (
    """private theorem digitHead {b x} (hx : x < b) (y : Nat) : (x+b*y)%b = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem digitTail {b x} (hx : x < b) (y : Nat) : (x+b*y)/b = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem eval_keys (m : Grid) (h : ∀ i j, m i j < 3) : laneEval (laneKey m) =
    fromKeys """
    + " ".join(f"({x}Key m)" for x in fields)
    + " := by\n"
)
s += (
    "  simp only [laneEval, laneKey, "
    + ",\n    ".join(
        w
        for x in fields
        for w in (f"digitHead ({x}Bound m h)", f"digitTail ({x}Bound m h)")
    )
    + "]\n"
)
s += """private theorem slotBound (g : Matrix) : ∀ i j, slot g i j < 3 := by
  intro i j
  unfold slot; cases cell g i j <;> decide

"""
args = [f"x{i}" for i in range(15)]
# head-to-tail variable order on six positions
lab = dict(zip(combinations(range(6), 2), args))
first = [lab[i, j] for i, j in combinations(range(5), 2)]
last = [lab[i, 5] for i in range(5)]
s += """private theorem congrTwo (f : α → β → γ) {a b : α} {x y : β}
    (h : a=b) (e : x=y) : f a x = f b y := by cases h; cases e; rfl

"""
s += (
    "attribute [local irreducible] gram0 gram2 gram4 index0 index2 index4 fiveIndex linearFeatures thresholdP thresholdQ linValue score fromKeys\nprivate theorem linear_keys ("
    + " ".join(args)
    + " : E) :\n"
)
g = "(make6 " + " ".join(args) + ")"
s += f"    linAt (left5Key (slot {g})) (lastKey (slot {g})) =\n      linScore linearFeatures thresholdP thresholdQ {g} := by\n"
s += (
    "  let u : List E := ["
    + ",".join(first)
    + "]\n  let v : List E := ["
    + ",".join(last)
    + "]\n"
)
s += (
    """  change linAt (pack u) (pack v) = _
  have hu : unpack 10 (pack u) = u := unpack_pack u
  have hv : unpack 5 (pack v) = v := unpack_pack v
  let stem := make5 """
    + " ".join(first)
    + """
  have hp : key5 stem = pack u := rfl
  unfold linAt
  by_cases h : fiveIndex (pack u) = 0
  · rw [if_pos h]
    change 0 = linValue linearFeatures thresholdP thresholdQ stem _ _
    obtain ⟨hd, hw⟩ := Flag6Data.zero_rows stem (by rwa [hp])
    simp [linValue, hd, hw, s]
  · rw [if_neg h, hu, hv]
    unfold linScore
    apply congrTwo (linValue linearFeatures thresholdP thresholdQ stem)
    · funext i; rcases i with ⟨i,hi⟩
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | k+5 => omega
    · funext i; rcases i with ⟨i,hi⟩
      have revF (e : E) : (e == .b) = (e.rev == .f) := by cases e <;> rfl
      match i with
      | 0 => exact revF x4
      | 1 => exact revF x8
      | 2 => exact revF x11
      | 3 => exact revF x13
      | 4 => exact revF x14
      | k+5 => omega

private theorem eval_matrix ("""
    + " ".join(args)
    + f""" : E) :
    laneEval (laneKey (slot {g})) = Flag6Data.score {g} := by
  rw [eval_keys _ (slotBound _)]
  unfold fromKeys Flag6Data.score rawScore
  apply congrTwo Int.add
  · rfl
  · exact linear_keys ..

theorem eval_sample {{n}} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    laneEval (laneKey (slot (sampled G xs))) = Flag6Data.score (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  rw [← he]
  change laneEval (laneKey (slot (sampled G [root 0,root 1,root 2,root 3,root 4,root 5]))) = Flag6Data.score (sampled G [root 0,root 1,root 2,root 3,root 4,root 5])
  exact (sample_six G (root 0) (root 1) (root 2) (root 3) (root 4) (root 5)) ▸ eval_matrix ..

def fastScore (g : Matrix) := laneSum laneBase laneEval 720 (fastKeys (slot g))

theorem fast_sample {{n}} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length = 6) :
    fastScore (sampled G xs) = symmetricScore Flag6Data.score (sampled G xs) := by
  let root (i : Fin 6) := xs[i.val]'(by rw [len]; exact i.isLt)
  have he : (List.finRange 6).map root = xs := by
    apply List.ext_getElem <;> simp [root,len]
  unfold fastScore
  rw [fastKeys_eq]
  unfold keysOfOrders
  rw [laneSum_evalBase (by decide : 0 < laneBase)]
  · unfold symmetricScore s
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [← he, ← grid_move, move_sampled, eval_sample]
    exact (perm_moves ..).length_eq.trans (by simp)
  · intro p _
    apply laneBound
    intro i j
    exact slotBound _ _ _

end CaccettaHaggkvist.Canon6
"""
)
a = s.index("def make5")
b = s.index("def make6")
c = s.index("private def getE")
d = s.index("def fromKeys")
file(
    "LaneLookupBase6",
    ["Flag6Data"],
    "open FlagCertificate Density Flag6Data\n"
    + s[a:b]
    + s[c:d].replace("private def getE", "def getE"),
)
s = s[:a] + s[b:c] + s[d:]
s = s.replace(
    "import CaccettaHaggkvist.Flag6Data", "import CaccettaHaggkvist.LaneLookupBase6"
)
(D / "BatchScore6.lean").write_text(s)
