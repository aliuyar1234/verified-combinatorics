"""Regenerate the checked Lean modules for an eight-element signed-pool proof."""

import argparse
import json
from itertools import combinations, product
from math import comb
from pathlib import Path

import numpy as np

from round6_support import verify_claims


OPTIONS = (
    "set_option Elab.async false\n"
    "set_option maxHeartbeats 0\n"
    "set_option maxRecDepth 65536\n"
)


def list_literal(items):
    return "[" + ",".join(map(str, items)) + "]"


def record(*items):
    return "⟨" + ",".join(map(str, items)) + "⟩"


def shape(items):
    return record(record(*items[:2]), record(*items[2:]))


def packed(values):
    return int.from_bytes(np.asarray(values, dtype="<u2").tobytes(), "little")


def put(folder, module, text):
    target = folder / (module + ".lean")
    if not target.exists() or target.read_text() != text:
        target.write_text(text)


def cost_vector(box, sizes):
    frequencies = [
        [(sum(x < rank for x in indices), rank) for rank in range(1, size + 1)]
        for indices, size in zip(box, sizes)
    ]
    positive = frequencies[0] + frequencies[1]
    negative = frequencies[2] + frequencies[3]
    return [a * j - b * i for a, i in positive for b, j in negative]


def used_edges(tree, edges):
    if tree[0] == "leaf":
        edges.update(index for index, _ in tree[1] + tree[2])
        return
    _, index, left, right = tree
    edges.add(index)
    used_edges(left, edges)
    used_edges(right, edges)


def axis_profiles(choices, sizes, stride):
    profiles = []
    for group, size in enumerate(sizes):
        for rank in range(1, size + 1):
            profile = sum(
                sum(x < rank for x in box[group]) << (16 * stride * i)
                for i, box in enumerate(choices)
            )
            profiles.append((rank, profile))
    return profiles


def make_bank(design, namespace, tree):
    sizes = design["sizes"]
    kinds = design["types"]
    positive_width, _, negative_width, _ = design["physical"]
    boxes = []
    starts = [0]
    for counts, _ in kinds:
        for box in product(*(combinations(range(size), k) for size, k in zip(sizes, counts))):
            reversed_negative = tuple(
                tuple(sorted(size - x - 1 for x in indices))
                for size, indices in zip(sizes[2:], box[2:])
            )
            boxes.append(box[:2] + reversed_negative)
        starts.append(len(boxes))
    matrix = np.asarray([cost_vector(box, sizes) for box in boxes], dtype=np.int16)
    chosen = set()
    used_edges(tree, chosen)
    used = sorted(chosen)
    header = (
        f"import MMSConjecture.PoolAxes\nnamespace {namespace}\n"
        "open MMSConjecture.PoolSignGeometry\nopen MMSConjecture.PoolSignGeometry.Wide\n"
        f"open MMSConjecture.PoolCone\n{OPTIONS}\n"
    )
    kinds_literal = list_literal(record(shape(counts), weight) for counts, weight in kinds)
    scheme = record(shape(sizes), positive_width, negative_width, design["scale"], design["goal"], kinds_literal)
    bank = [header, f"def scheme : Design := {scheme}\n"]
    matrices = []
    for i, (counts, _) in enumerate(kinds):
        order = sorted(range(starts[i], starts[i + 1]), key=boxes.__getitem__)
        layer = matrix[order]
        matrices.append(layer)
        choices = [list(combinations(range(m), k)) for m, k in zip(sizes, counts)]
        left = list(product(*choices[:2]))
        right = list(product(*choices[2:]))
        width = len(right)
        left_profile = axis_profiles(left, sizes[:2], width)
        right_profile = axis_profiles(right, sizes[2:], 1)
        all_bits = (1 << (16 * len(layer))) - 1
        left_stride = all_bits // ((1 << (16 * width)) - 1)
        right_stride = ((1 << (16 * width)) - 1) // 65535
        stripe = all_bits // 65535
        symbolic = [
            (16384 * right_stride - a_rank * b) * left_stride + b_rank * a * right_stride
            for a_rank, a in left_profile for b_rank, b in right_profile
        ]
        if symbolic != [packed(column + 16384) for column in layer.T.astype(np.int32)]:
            raise ValueError("packed axes disagree with the integer coefficient matrix")
        axes = record(hex(left_stride), hex(right_stride), hex(stripe),
                      list_literal(hex(a) for _, a in left_profile), list_literal(hex(b) for _, b in right_profile))
        full = record(hex(stripe), list_literal(hex(c) for c in symbolic))
        bank.append(f"private def layer{i} : MMSConjecture.PoolRectangle.AxisBlock := {axes}\n")
        bank.append(f"private def full{i} : Block := {full}\n")
    bank.append("private def axes : List MMSConjecture.PoolRectangle.AxisBlock := " +
                list_literal(f"layer{i}" for i in range(len(kinds))) + "\n")
    bank.append("def bank : List Block := " + list_literal(f"full{i}" for i in range(len(kinds))) + "\n")
    bank.append("private theorem evaluated : bank=MMSConjecture.PoolRectangle.build scheme axes := by rfl\n"
                "theorem bank_correct : bankOK scheme scheme.kinds bank := by\n  rw [evaluated]\n"
                "  exact MMSConjecture.PoolRectangle.sound scheme scheme.kinds axes (by decide +kernel) "
                "(by constructor <;> decide) (by constructor <;> decide)\n")
    for index in used:
        box_literal = shape([list_literal(indices) for indices in boxes[index]])
        bank.append(f"def e{index} : Box := {box_literal}\n")
    bank.append(f"end {namespace}\n")
    return "".join(bank), matrices, matrix, used


def make_regions(folder, module, namespace, tree):
    regions = {}
    def previous_path(indices):
        return list_literal("e" + str(i) for i in reversed(indices))
    def write_region(node, pos, neg):
        number = len(regions) + 1
        used = set(pos) | set(neg)
        dependencies = set()
        def serialize(value):
            if value[0] == "stored":
                dependencies.add(value[1])
                return ".stored"
            if value[0] == "split":
                _, index, left, right = value
                used.add(index)
                return f"(.split e{index} {serialize(left)} {serialize(right)})"
            def rows(values):
                used.update(index for index, _ in values)
                return list_literal(record(weight, "e" + str(index)) for index, weight in values)
            return f"(.leaf {rows(value[1])} {rows(value[2])})"
        term = serialize(node)
        dependencies = sorted(dependencies)
        imports = [module + f"Part{i:04}" for i in dependencies] or [module + "Rows"]
        saved = list_literal(record(previous_path(regions[i][0]), previous_path(regions[i][1])) for i in dependencies)
        text = "".join(f"import MMSConjecture.{m}\n" for m in imports)
        text += (f"namespace {namespace}\nopen MMSConjecture.PoolSignGeometry\n"
                 f"open MMSConjecture.PoolSignGeometry.Wide\nopen MMSConjecture.PoolCone\n{OPTIONS}"
                 f"private def tree : Tree Box := {term}\n"
                 f"private def table : List (Entry scheme) := {list_literal('m'+str(i) for i in sorted(used))}\n"
                 f"theorem region{number} : Excludes (model scheme) {previous_path(pos)} {previous_path(neg)} := by\n"
                 f"  refine verify_initial scheme table {saved} ?_ {previous_path(pos)} {previous_path(neg)} tree ?_\n")
        if dependencies:
            text += "  · intro z hz\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz\n"
            if len(dependencies) == 1:
                text += f"    subst z; exact region{dependencies[0]}\n"
            else:
                text += "    rcases hz with " + " | ".join("rfl" for _ in dependencies) + "\n"
                text += "".join(f"    · exact region{i}\n" for i in dependencies)
        else:
            text += "  · simp\n"
        put(folder, module + f"Part{number:04}", text + f"  · decide +kernel\n\nend {namespace}\n")
        regions[number] = pos, neg
        return ("stored", number), 0
    def visit(node, pos=(), neg=()):
        if node[0] == "leaf":
            value, size = node, 1
        else:
            _, index, positive, negative = node
            right, right_size = visit(negative, pos, neg + (index,))
            left, left_size = visit(positive, pos + (index,), neg)
            value, size = ("split", index, left, right), 1 + left_size + right_size
        if size >= 80 or (not pos and not neg):
            return write_region(value, pos, neg)
        return value, size
    root, _ = visit(tree)
    put(folder, module, f"import MMSConjecture.{module}Part{root[1]:04}\nnamespace {namespace}\n"
        f"open MMSConjecture.PoolSignGeometry MMSConjecture.PoolCone\n"
        f"theorem closed : Excludes (model scheme) [] [] := region{root[1]}\nend {namespace}\n")


def make_local_model(folder, module, namespace, design, tree):
    bank, layers, matrix, used = make_bank(design, namespace, tree)
    put(folder, module + "Bank", bank)
    text = (f"import MMSConjecture.{module}Bank\nnamespace {namespace}\n"
            f"open MMSConjecture.PoolSignGeometry\nopen MMSConjecture.PoolSignGeometry.Wide\n{OPTIONS}")
    rows = [text]
    for index in used:
        masks = list_literal(hex(packed(np.all(layer >= matrix[index], axis=1))) for layer in layers)
        lookup = f"entry scheme bank bank_correct e{index}"
        rows.append(f"def m{index} : Entry scheme := ⟨e{index},{masks}, "
                    f"(show {masks}=({lookup}).value by decide +kernel).trans ({lookup}).correct⟩\n")
    put(folder, module + "Rows", "".join(rows) + f"end {namespace}\n")
    make_regions(folder, module, namespace, tree)


def make_transfer(folder, module, namespace, design, has_tree):
    n, p, scale = (design[k] for k in ("n", "p", "scale"))
    q = n - p
    floors = design["credits"]
    floor_weights = [0] * 9
    floor_total = 0
    for i, reserve, value, *_ in floors:
        floor_weights[i] = reserve
        floor_total += reserve * value
    allocated = floor_weights.copy()
    def consume(layers, reserves):
        weights = [0] * 9
        for i, v in zip(layers, reserves):
            weights[i] = v
            allocated[i] += v
        return list_literal(weights)
    block_mode = "blocks" in design
    flex = design["physical"][1] != 1 or design["physical"][3] != 1
    base = "PoolBlockProfile" if block_mode else "PoolMixedLift"
    imports = f"import MMSConjecture.{base}\n"
    if flex:
        imports += "import MMSConjecture.PoolFlex\n"
    if has_tree:
        imports += f"import MMSConjecture.{module}\n"
    text = (imports + f"\nnamespace {namespace}\nopen PoolMixed PoolSignGeometry\n{OPTIONS}\n"
            f"def floors : List PoolCredit.Floor := {list_literal(record(*z) for z in floors)}\n"
            f"def floorClaim : PoolClaim := {record(floor_total, list_literal(floor_weights))}\n"
            f"private theorem floor_ok : floorOKs floorClaim floors {p} {q} := by decide +kernel\n")
    names = ["floorClaim"]
    proofs = ["floors_bound floorClaim floors xs ys hx hy pos neg sum floor_ok"]
    for j, (layers, mult, need, copies, reserves) in enumerate(design["bundles"]):
        slots = [i for i, count in zip(layers, mult) for _ in range(count)]
        lower = sum(slots) // p
        upper = (8 * len(slots) - sum(slots) + q - 1) // q
        claim = record(copies * need, consume(layers, reserves))
        bundle = record(claim, list_literal(slots), copies, lower, upper, need)
        text += (f"def bundle{j} : Bundle := {bundle}\n"
                 f"private theorem bundle{j}_ok : bundle{j}.ok {p} {q} := by decide +kernel\n")
        names.append(f"bundle{j}.claim")
        proofs.append(f"bundle_bound bundle{j} xs ys hx hy pos neg sum bundle{j}_ok")
    for j, (width, counts, layers, _, need, copies, reserves) in enumerate(design.get("blocks", [])):
        groups = [i for i, count in enumerate(counts) for _ in range(count)]
        m, take = len(groups), 8 // width
        positive = [g for g, i in enumerate(groups) for _ in range(i)]
        negative = [g for g, i in enumerate(groups) for _ in range(width - i)] + [m] * (n - m * width)
        claim = record(copies * need, consume(layers, reserves))
        block = record(claim, m, take, list_literal(positive), list_literal(negative), copies)
        if m % take == 0:
            known = f"mms_of_dvd (by decide) (by decide) (by decide : {take} ∣ {m})"
        elif take == 2:
            known = f"mms_pairs (by decide : 6≤{m})"
        else:
            known = f"mms_fours (by decide : 16≤{m})"
        text += (f"def block{j} : PoolBlocks.Plan := {block}\n"
                 f"private theorem block{j}_ok : block{j}.ok {p} {q} := PoolBlocks.fast_sound _ _ _ (by decide +kernel)\n"
                 f"private theorem block{j}_base : MMSHolds block{j}.groups block{j}.take := {known}\n")
        names.append(f"block{j}.claim")
        proofs.append(f"PoolBlocks.bound block{j} block{j}_base xs ys hx hy neg sum block{j}_ok")
    if has_tree:
        remaining = [scale - allocated[i] if i <= p and 8 - i <= q else 0 for i in range(9)]
        claim = record(design["goal"], list_literal(remaining))
        if flex:
            text += f"def secondWidths : Twin Nat := {record(design['physical'][1], design['physical'][3])}\n"
        check = "PoolFlex.ok scheme secondWidths" if flex else "groupOK scheme"
        bound = "PoolFlex.claim_bound scheme secondWidths" if flex else "group_bound scheme"
        text += (f"def groupClaim : PoolClaim := {claim}\n"
                 f"private theorem group_ok : {check} groupClaim {p} {q} := by decide +kernel\n")
        names.append("groupClaim")
        proofs.append(f"{bound} groupClaim closed xs ys hx hy pos neg sum group_ok")
    text += (f"def allClaims : List PoolClaim := {list_literal(names)}\n"
             f"private theorem budgets : compatible allClaims {scale} (binom ({n}-1) 7) := by decide +kernel\n"
             f"\ntheorem checked (w : Fin {n}→Int) (ht : 0≤totalSum w) "
             f"(hc : (List.finRange {n}).countP (fun i => decide (0<w i))={p}) : "
             f"binom ({n}-1) 7≤nonnegKSubsetCount 8 w := by\n"
             f"  apply support_from_claims allClaims {scale} (p:={p}) (q:={q}) (by decide) budgets _ w ht hc\n"
             "  intro xs ys hx hy pos neg sum c hc\n  simp only [allClaims,List.mem_cons,List.not_mem_nil,or_false] at hc\n"
             "  rcases hc with " + " | ".join("rfl" for _ in names) + "\n")
    text += "".join("  · exact " + proof + "\n" for proof in proofs)
    put(folder, module + "Lift", text + f"\n#print axioms checked\nend {namespace}\n")


def render_size(folder, certificates):
    n = certificates[0]["design"]["n"]
    required = [p for p in range(n + 1) if n < 8 * p and comb(p, 8) < comb(n - 1, 7)]
    counts = [c["design"]["p"] for c in certificates]
    if counts != required:
        raise ValueError(f"the size-{n} certificate does not cover the required sign counts")
    imports, closing = [], []
    for certificate in certificates:
        design, tree, module = (certificate[k] for k in ("design", "tree", "module"))
        p = design["p"]
        suffix = f"{n}P{p}"
        brand = module.removesuffix(suffix)
        if design["n"] != n or brand not in {"SignAlt", "SignMix", "SignFlex", "SignBlock"} or module != brand + suffix:
            raise ValueError(f"invalid module name or mismatched size in {module}")
        verify_claims(design)
        ns = f"MMSConjecture.{brand}N{n}P{p}"
        if tree is not None:
            make_local_model(folder, module, ns, design, tree)
        make_transfer(folder, module, ns, design, tree is not None)
        imports.append(f"import MMSConjecture.{module}Lift\n")
        closing.append(f"  · exact {brand}N{n}P{p}.checked\n")
    last = counts[-1]
    cases = " ∨ ".join(f"p={i}" for i in counts)
    root = ("import MMSConjecture.PoolFinish\n" + "".join(imports) +
            "\nnamespace MMSConjecture\nopen PoolSignGeometry\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n"
            f"\ntheorem size_{n}_8_signed : MMSHolds {n} 8 := by\n  apply from_support_cases (by decide)\n"
            f"  intro p hs hb hp\n  have hmax : p≤{last} := by\n    by_cases h : p≤{last}\n    · exact h\n"
            f"    · have hm := binom_mono (show {last + 1}≤p by omega) 8\n"
            f"      have hg : binom ({n}-1) 7≤binom {last + 1} 8 := by decide +kernel\n      omega\n"
            f"  have cases : {cases} := by omega\n  rcases cases with " + " | ".join("rfl" for _ in counts) + "\n" +
            "".join(closing) + f"\n#print axioms size_{n}_8_signed\nend MMSConjecture\n")
    put(folder, f"SignSize{n}K8", root)
    put(folder, f"Size{n}K8", f"import MMSConjecture.SignSize{n}K8\n\nnamespace MMSConjecture\n\n"
        f"theorem size_{n}_8 : MMSHolds {n} 8 := size_{n}_8_signed\n\nend MMSConjecture\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path, nargs="+")
    parser.add_argument("--output", required=True, type=Path, help="Directory for MMSConjecture module sources")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for certificate_file in args.certificates:
        render_size(args.output, json.loads(certificate_file.read_text()))
