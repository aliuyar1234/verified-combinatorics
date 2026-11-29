"""Connect the checked pattern tables to the ordinary packed lane evaluator."""

import json
import sys
from pathlib import Path
from itertools import combinations
from gen_product_data import emit, mkey
from gen_product_gate import CAP


def build(cert):
    groups = sorted({(b["roots"], b["type"]) for b in cert["products"]})
    out = ""
    for r in range(1, 5):
        bound = 3 ** (r * (r - 1) // 2)
        rt = f"rootsDiagram (fun (i j : Fin 6) => cell (pattern{r} t 0 0) i j) ((List.finRange 6).take {r})"
        out += f"private def rootTag{r} (t : Nat) := {mkey(r, '(' + rt + ')')}\n"
        out += f"private theorem tagOK{r} : everyNat {bound} (fun t => decide (rootTag{r} t=t))=true := by decide +kernel\n"
        out += f"""theorem productLookup{r}_spec (t h v : Nat) (ht : t<{bound}) (hh : h<{CAP[r]}) (hv : v<{3**r}) :
    productLookup{r} t h v = groupScore prodFamily{r} prodP prodQ (pattern{r} t h v) := by
  have eq : groupScore prodFamily{r} prodP prodQ (pattern{r} t h v) =
      groupScore (fun _ => prodList{r} t) prodP prodQ (pattern{r} t h v) := by
    unfold groupScore groupEval
    change s (prodList{r} (rootTag{r} t)) _ = s (prodList{r} t) _
    rw [of_decide_eq_true (everyNat_spec tagOK{r} t ht)]
  rw [eq]
"""
        tags = [t for rr, t in groups if rr == r]
        for t in tags:
            out += f"  by_cases h{t} : t={t}\n  · subst t\n    exact prodCache{r}T{t}_ok h v hh hv\n"
        # All remaining types are inactive in this table.
        hypotheses = "".join(f",h{t}" for t in tags)
        out += f"  simp [productLookup{r},prodList{r},groupScore,groupEval,s{hypotheses}]\n"
    emit(
        "ProductEvidence6",
        ["ProductData6", "ProductLookup6"]
        + [f"ProductRows6_{r}_{t}" for r, t in groups],
        out,
    )
    out = (
        """private theorem lastChecked : everyNat 243 (fun v =>
  """
        + " &&\n  ".join(
            f"decide (v%{3**r}=pack ((unpack 5 v).take {r}))" for r in range(1, 5)
        )
        + ") = true := by decide +kernel\n"
    )
    out += """theorem productKeys_matrix (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    fastProductKeys (left5Key (slot g)) (lastKey (slot g)) = productScore g := by
  let u : List E := [x0,x1,x2,x3,x5,x6,x7,x9,x10,x12]
  let w : List E := [x4,x8,x11,x13,x14]
  change fastProductKeys (pack u) (pack w) = _
  have hv : pack w<243 := by
    rw [← (show (3:Nat)^5=243 by decide)]
    exact pack_lt w
  obtain ⟨f1,f2,f3,f4⟩ := stemOnWords x0 x1 x2 x3 x5 x6 x7 x9 x10 x12
  have hw : unpack 5 (pack w) = w := unpack_pack w
  have lv := everyNat_spec lastChecked _ hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, hw, and_assoc] at lv
  obtain ⟨l1,l2,l3,l4⟩ := lv
  unfold fastProductKeys productScore
  dsimp only
"""
    for r in range(1, 5):
        length = r * (r - 1) // 2
        five = list(combinations(range(5), 2))

        def edges(pairs):
            return (
                "[" + ",".join(f"prodEdge u {five.index(pair)}" for pair in pairs) + "]"
            )

        typ = edges(list(combinations(range(r), 2)))
        prefix = edges(
            [(i, j) for j in range(r, 5) for i in range(r)]
            + ([(1, 2), (3, 4)] if r == 1 else [])
        )
        out += f"""  have ht{r} : productType{r} u < {3**length} := by
    rw [← (show (3:Nat)^{length}={3**length} by decide)]
    exact pack_lt {typ}
  have hh{r} : productPrefix{r} u < {CAP[r]} := by
    rw [← (show (3:Nat)^{6 if r < 4 else 4}={CAP[r]} by decide)]
    exact pack_lt {prefix}
  have a{r} : prodField{r} (productStem (pack u)) / {CAP[r]} = productType{r} u := by
    rw [f{r},Nat.add_comm,Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hh{r},Nat.zero_add]
  have b{r} : prodField{r} (productStem (pack u)) % {CAP[r]} = productPrefix{r} u := by
    rw [f{r},Nat.mul_add_mod_of_lt hh{r}]
  rw [a{r}, b{r}, productLookup{r}_spec _ _ _ ht{r} hh{r} (Nat.mod_lt _ (by decide)), l{r}]
"""
    terms = [
        f"(pattern{r}_eq prodFamily{r} prodP prodQ "
        + " ".join(f"x{i}" for i in range(15))
        + ")"
        for r in range(1, 5)
    ]
    rhs = terms[0]
    for term in terms[1:]:
        rhs = f"(prodCongr₂ (·+·) {rhs} {term})"
    out += "  exact " + rhs + "\n"
    out = (
        "private theorem prodCongr₂ (f : α → β → γ) {a b : α} {x y : β} (h : a=b) (e : x=y) : f a x=f b y := by cases h; cases e; rfl\n"
        + out
    )
    emit(
        "ProductKeysProof6",
        ["ProductEvidence6", "ProductStemChecked6", "BatchScore6"],
        out,
    )


if __name__ == "__main__":
    build(json.loads(Path(sys.argv[1]).read_text()))
