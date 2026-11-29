"""Emit kernel-checkable arithmetic case proofs from ISL decision trees.

Each module fixes the residues of a, b, and m modulo four and proves all
four residues of c. At a construction leaf, specialize conditional affine
expressions and retain the guards needed to justify its witnesses. Convex
hull inequalities turn long lists of negated guards into small hypotheses.
Lean independently proves those inequalities and the construction premises.

Run without arguments to emit all 64 modules, or pass three residues to
regenerate one module.
"""

from pathlib import Path
from ast import literal_eval
from itertools import product
import islpy as isl
from round6_partition import partition
from round5_complete_cover import integer_set, regions, usable, half

SYMBOL = {
    "and_": "∧",
    "and_then": "∧",
    "or_": "∨",
    "or_else": "∨",
    "eq": "=",
    "le": "≤",
    "lt": "<",
    "ge": "≥",
    "gt": ">",
    "add": "+",
    "sub": "-",
    "mul": "*",
    "div": "/",
    "pdiv_q": "/",
    "fdiv_q": "/",
    "pdiv_r": "%",
    "zdiv_r": "%",
}


def expr(x):
    kind = x.get_type()
    if kind == isl.ast_expr_type.int:
        return str(x.get_val().to_python())
    if kind == isl.ast_expr_type.id:
        return x.get_id().get_name()
    op = x.op_get_type().name
    args = [expr(x.op_get_arg(k)) for k in range(x.op_get_n_arg())]
    if op in SYMBOL:
        return "(" + (" " + SYMBOL[op] + " ").join(args) + ")"
    if op == "minus":
        return "(-" + args[0] + ")"
    if op in ("select", "cond"):
        a, b, c = args
        return f"(if {a} then {b} else {c})"
    if op in ("min", "max"):
        return "(" + op + " " + " ".join(args) + ")"
    raise ValueError(op)


ARITH = "first | omega | ((repeat' split) <;> omega) | grind (splits := 64)"


def leaf(x):
    name = expr(x.op_get_arg(0))
    i = int(name[1:])
    args = [
        f"(({expr(x.op_get_arg(k))} : Int).toNat)" for k in range(1, x.op_get_n_arg())
    ]
    swap = i in (5, 6, 7) or 20 <= i <= 29
    body = ["apply internalThreeSpider_swap hb ha hm"] if swap else []
    e, f = ("hb", "ha") if swap else ("ha", "hb")
    if i == 0:
        return [
            "by_cases h : c=1",
            "· subst c; exact internal_zero_unit ha hb hm",
            "have h₁ : a=2 := by omega",
            "have h₂ : b=2 := by omega",
            "subst a; subst b; exact internal_zero_two_short m c hm",
        ]
    if i == 1:
        return [
            "by_cases h : a=2 ∧ b=2",
            "· obtain ⟨rfl,rfl⟩ := h; exact internal_zero_two_short m c hm",
            "apply internal_zero_long_middle ha hb hm <;> omega",
        ]
    if i in (2, 5):
        return body + ["apply internal_zero_half_exterior hm <;> omega"]
    if i in (3, 6):
        return body + [
            f"apply internal_zero_exterior_prefix {f} hm (by omega)",
            "· unfold startFits; omega",
            "· split <;> omega",
        ]
    if i in (4, 7):
        s, r = args
        body += [
            f"apply internal_zero_shifted (s:={s}) (r:={r}) {e} {f} (by omega)",
            "· " + ARITH,
            "· unfold endpointFits startFits; " + ARITH,
            "· unfold startFits; " + ARITH,
            "· " + ARITH,
        ]
        return body
    if i >= 30:
        d, r = args
        j, v = "0", r
    else:
        j, d, r, v = args
    body += [
        f"apply internal_zero_split (j:={j}) (r:={r}) (v:={v}) {e} {f} (by omega)",
        "· " + ARITH,
        "· unfold endpointFits startFits; " + ARITH,
        "· " + ARITH,
    ]
    # Select only the tip construction used by the originating ISL statement.
    tag = (i - 8) // 2 % 6 if 10 <= i < 30 else 0
    if 20 <= i <= 29:
        tag = 1 + (i - 20) // 2
    if i >= 30:
        tag = 6 + i - 30
    intro = ["left", "right; left", "right; right; left"]
    if tag <= 2:
        body += ["· unfold tipFits; " + intro[tag] + "; " + ARITH]
    else:
        idx = tag - 3
        select = ("right; " * idx) + ("left; " if idx < 4 else "")
        body += [
            "· unfold tipFits; right; right; right; constructor",
            "  · unfold startFits; " + ARITH,
            "  · " + select + ARITH,
        ]
    return body


def sufficient(initial, target, sources):
    """Drop antecedents while the remaining integer set implies the target."""
    keep = list(sources)
    bad = initial.subtract(target).coalesce()
    for n, c in sources:
        possibility = bad
        for k, g in keep:
            if k != n:
                possibility = possibility.intersect(g)
        if possibility.is_empty():
            keep = [(k, g) for k, g in keep if k != n]
    return keep


def constraint_atom(initial, h):
    if any(
        not h.get_coefficient_val(isl.dim_type.div, k).is_zero()
        for k in range(h.dim(isl.dim_type.div))
    ):
        return None
    terms = [[], []]
    const = h.get_constant_val().to_python()
    if const:
        terms[const < 0].append(str(abs(const)))
    for i, q in enumerate("ABMC"):
        v = h.get_coefficient_val(isl.dim_type.set, i).to_python()
        if v:
            terms[v < 0].append(q if abs(v) == 1 else f"{abs(v)}*{q}")
    lhs, rhs = (" + ".join(row) or "0" for row in terms)
    op = "=" if h.is_equality() else ">="
    cell = isl.Set("{ [A,B,M,C] : (" + lhs + ") " + op + " (" + rhs + ") }")
    return cell, f"({lhs} : Int) {'=' if h.is_equality() else '≥'} {rhs}"


def hull_facts(initial, zone):
    cells = []
    for k, h in enumerate(zone.polyhedral_hull().get_constraints()):
        cell, prop = constraint_atom(initial, h)
        if not initial.is_subset(cell):
            cells.append((f"bound{k}", cell, prop))
    return cells


def case_split(name, proposition, when_true, when_false):
    return (
        [f"by_cases {name} : {proposition}", "· " + when_true[0]]
        + ["  " + line for line in when_true[1:]]
        + when_false
    )


def affine_proof(base, target, available, depth=0):
    needed = sufficient(base, target, available)
    names = {n for n, _ in needed}
    drop = [n for n, c in available if n not in names]
    pre = ["clear " + " ".join(drop)] if drop else []
    complex_guards = [c for _, c in needed if c.gist(base).coalesce().n_basic_set() > 1]
    if len(complex_guards) <= 2 or depth >= 6:
        return pre + ["first | omega | grind (splits := 64)"]
    bad = base.subtract(target).coalesce()
    candidates = {}
    for c in complex_guards:
        opposite = c.complement().coalesce()
        for piece in opposite.get_basic_sets():
            for h in piece.get_constraints():
                atom = constraint_atom(base, h)
                if atom:
                    candidates[atom[1]] = atom[0]
    best = None
    for prop, atom in sorted(candidates.items(), key=lambda item: len(item[0]))[:48]:
        if bad.is_subset(atom) or bad.is_disjoint(atom):
            continue
        children = [base.intersect(q).coalesce() for q in (atom, atom.complement())]
        costs = []
        for child in children:
            req = sufficient(child, target, needed)
            count = sum(c.gist(child).coalesce().n_basic_set() > 1 for _, c in req)
            costs.append(20 * count + len(req))
        rank = (max(costs), sum(costs), len(prop))
        if best is None or rank < best[0]:
            best = (rank, prop, children)
    if best is None:
        return pre + ["first | omega | grind (splits := 64)"]
    _, prop, (yes, no) = best
    left = affine_proof(yes, target, needed, depth + 1)
    right = affine_proof(no, target, needed, depth + 1)
    return pre + case_split(f"split{depth}", prop, left, right)


class GuardProof:
    def __init__(self, res):
        self.res = res
        self.mapping = isl.Map(
            "{ [A,B,M,C] -> [a,b,m,c] : "
            + " and ".join(f"{x}=4*{q}+{r}" for x, q, r in zip("abmc", "ABMC", res))
            + " }"
        )
        self.initial = self.mapping.intersect_range(
            integer_set("1<=a<=b and m>=1 and c>=1 and (a+b+m!=3 or c!=2)")
        ).domain()
        self.rules = list(regions())
        self.basic = isl.LocalSpace.from_space(self.initial.get_space())

    def value(self, x):
        K = isl.ast_expr_type
        if x.get_type() == K.int:
            return isl.PwAff.from_aff(isl.Aff.val_on_domain(self.basic, x.get_val()))
        if x.get_type() == K.id:
            i = "ABMC".index(x.get_id().get_name())
            return isl.PwAff.from_aff(
                isl.Aff.var_on_domain(self.basic, isl.dim_type.set, i)
            )
        op = x.op_get_type().name
        v = [self.value(x.op_get_arg(n)) for n in range(x.op_get_n_arg())]
        a = v[0]
        if op == "minus":
            return -a
        b = v[1]
        if op == "mul":
            return a.mul(b)
        if op == "add":
            return a.add(b)
        if op == "sub":
            return a.sub(b)
        if op in ("fdiv_q", "div", "pdiv_q"):
            return a.div(b).floor()
        if op in ("zdiv_r", "pdiv_r"):
            return a.sub(a.div(b).floor().mul(b))
        if op in ("ge", "gt", "lt", "le", "eq"):
            return getattr(a, op + "_set")(b)
        if op in ("and_", "and_then"):
            return a.intersect(b)
        if op in ("or_", "or_else"):
            return a.union(b)
        if op in ("cond", "select"):
            return b.intersect_domain(a).union_add(v[2].subtract_domain(a))
        if op in ("max", "min"):
            return getattr(a, op)(b)
        raise ValueError(op)

    def drop(self, call, guards):
        name = expr(call.op_get_arg(0))
        if name == "Residual":
            valid = self.initial
            for _, cond in self.rules:
                valid = valid.subtract(
                    self.mapping.intersect_range(integer_set(cond)).domain()
                ).coalesce()
        else:
            cond = self.rules[int(name[1:])][1]
            if cond.startswith("exists ("):
                vs, body = cond[8:-1].split(" : ", 1)
                relation = isl.Map("{[a,b,m,c]->[" + vs + "]:" + body + "}")
                outputs = [
                    self.value(call.op_get_arg(n)).as_map()
                    for n in range(1, call.op_get_n_arg())
                ]
                graph = outputs[0]
                for field in outputs[1:]:
                    graph = graph.flat_range_product(field)
                valid = (
                    self.mapping.apply_range(relation)
                    .intersect(graph)
                    .domain()
                    .coalesce()
                )
            else:
                valid = self.mapping.intersect_range(integer_set(cond)).domain()
        if name != "Residual" and int(name[1:]) in {3, 4, 6, 7, *range(8, 32)}:
            valid = valid.intersect(
                self.mapping.intersect_range(integer_set("c>=2")).domain()
            )
        keep = sufficient(self.initial, valid, guards)
        zone = self.initial
        for _, g in keep:
            zone = zone.intersect(g)
        assert zone.is_subset(valid)
        endpoint = None
        if name != "Residual" and cond.startswith("exists ("):
            key = "s" if vs == "s,r" else "d"
            forms = [
                f"{key}=0 and r=floor(c/2)",
                f"{key}=1 and r=floor((c+1)/2)",
                usable("c", half(key))
                + f" and (({key} mod 2=0 and r=floor(c/2)) or ({key} mod 2=1 and r=floor((c+1)/2)))",
                "r=floor(c/2) and " + usable(key, "r"),
                "r=floor((c+1)/2) and " + usable(key + "-1", "r"),
            ]
            for k, form in enumerate(forms):
                bound = isl.Map("{[a,b,m,c]->[" + vs + "]:" + form + "}")
                fit = self.mapping.apply_range(bound).intersect(graph).domain()
                if zone.is_subset(fit):
                    endpoint = k
                    valid = valid.intersect(fit)
                    break
        facts = []
        if len(keep) >= 3:
            cells = hull_facts(self.initial, zone)
            props = {k: p for k, _, p in cells}
            augmented = sufficient(
                self.initial, valid, keep + [(n, c) for n, c, _ in cells]
            )
            needed = [(n, c) for n, c in augmented if n in props]
            needed.sort(key=lambda item: len(sufficient(self.initial, item[1], keep)))
            available = keep.copy()
            for n, c in needed:
                facts.append(f"have {n} : {props[n]} := by")
                facts.extend(
                    "  " + line for line in affine_proof(self.initial, c, available)
                )
                available.append((n, c))
            selected = {n for n, c in augmented}
            unused = [n for n, c in keep if n not in selected]
            if unused:
                facts.append("clear " + " ".join(unused))
        return [n for n, c in guards if all(k != n for k, s in keep)], endpoint, facts


def select_condition(x):
    if x.get_type() != isl.ast_expr_type.op:
        return None
    if x.op_get_type().name in ("cond", "select"):
        return x.op_get_arg(0)
    for k in range(x.op_get_n_arg()):
        cond = select_condition(x.op_get_arg(k))
        if cond is not None:
            return cond
    return None


def specialize(x, cond, truth):
    if x.get_type() != isl.ast_expr_type.op:
        return x
    if x.op_get_type().name in ("cond", "select") and x.op_get_arg(0).is_equal(cond):
        return specialize(x.op_get_arg(1 if truth else 2), cond, truth)
    for k in range(x.op_get_n_arg()):
        x = x.set_op_arg(k, specialize(x.op_get_arg(k), cond, truth))
    return x


def prove_leaf(call, check, guards, labels):
    cond = select_condition(call)
    if cond is not None:
        ws = check.value(cond)
        name = f"h{len(guards)}"
        domain = check.initial
        for _, g in guards:
            domain = domain.intersect(g)
        if domain.is_subset(ws):
            return prove_leaf(specialize(call, cond, True), check, guards, labels)
        if domain.is_disjoint(ws):
            return prove_leaf(specialize(call, cond, False), check, guards, labels)

        def child(value):
            extra = ws if value else ws.complement()
            return prove_leaf(
                specialize(call, cond, value),
                check,
                guards + ((name, extra),),
                labels + ((name, ("" if value else "¬") + expr(cond)),),
            )

        return case_split(name, expr(cond), child(True), child(False))
    drops, endpoint, facts = check.drop(call, guards)
    if expr(call.op_get_arg(0)) == "Residual":
        fn = (
            Path(__file__).resolve().parents[1]
            / "lean/GracefulTrees/InternalCertificates.lean"
        )
        body = fn.read_text().split("def roundFiveResiduals", 1)[1].split(":=", 1)[1]
        rows = [
            r
            for r in literal_eval(body.split("]", 1)[0].strip() + "]")
            if tuple(t % 4 for t in r) == check.res
        ]
        pattern = " ∨ ".join(
            "(" + " ∧ ".join(x + "=" + str(t) for x, t in zip("abmc", r)) + ")"
            for r in rows
        )
        proof = [
            "have points : " + pattern + " := by first | omega | grind (splits := 64)",
            "rcases points with "
            + " | ".join(["⟨rfl,rfl,rfl,rfl⟩"] * len(rows))
            + " <;> exact round_five_residual_internal_zero _ _ _ _ (by decide)",
        ]
    else:
        proof = leaf(call)
    if endpoint is not None:
        choices = "right; " * endpoint + ("left; " if endpoint < 4 else "")
        proof = [
            line.replace(
                "unfold endpointFits startFits;",
                "unfold endpointFits; "
                + choices
                + ("unfold startFits; " if endpoint >= 2 else ""),
            )
            for line in proof
        ]
    keep = [(name, goal) for name, goal in labels if name not in drops]
    fn = check.prefix + "Case" + str(len(check.lemmas))
    params = " ".join(f"({n} : {g})" for n, g in keep)
    check.lemmas.append(
        "private theorem "
        + fn
        + " "
        + params
        + " : "
        + check.target
        + " := by\n"
        + "\n".join("  " + line for line in facts + proof)
    )
    return [f"apply {fn} (A:=A) (B:=B) (M:=M) (C:=C) <;> assumption"]


def decision(node, check, guards=(), tail=(), labels=()):
    T = isl.ast_node_type
    if node.get_type() == T.user:
        return prove_leaf(node.user_get_expr(), check, guards, labels)
    if node.get_type() == T.block:
        kids = node.block_get_children()
        seq = [kids.get_at(i) for i in range(kids.n_ast_node())] + list(tail)
        return decision(seq[0], check, guards, seq[1:], labels)
    if node.get_type() != T.if_:
        raise ValueError(node.to_C_str())
    cond = node.if_get_cond()
    g = check.value(cond)
    name = f"h{len(guards)}"
    when_true = decision(
        node.if_get_then_node(),
        check,
        guards + ((name, g),),
        tail,
        labels + ((name, expr(cond)),),
    )
    false = guards + ((name, g.complement()),)
    otherwise = labels + ((name, "¬" + expr(cond)),)
    if node.if_has_else():
        when_false = decision(node.if_get_else_node(), check, false, tail, otherwise)
    elif tail:
        when_false = decision(tail[0], check, false, tail[1:], otherwise)
    else:
        when_false = ["exfalso; omega"]
    return case_split(name, expr(cond), when_true, when_false)


def theorem(res):
    key = "".join(map(str, res))
    h = "\n".join(
        f"    (h{x} : ({x} : Int)=4*{q}+{r})" for x, q, r in zip("abmc", "ABMC", res)
    )
    checker = GuardProof(res)
    checker.prefix = "residue" + key
    checker.lemmas = []
    checker.target = "Nonempty (RootedLabeling (internalThreeSpider a b m c))"
    body = decision(partition(res), checker)
    params = f"""(a b m c : Nat) (A B M C : Int)
    (ha : 0<a) (hb : 0<b) (hm : 0<m) (hc : 0<c) (ord : a≤b)
    (hne : ¬(a=1 ∧ b=1 ∧ m=1 ∧ c=2))
{h.replace("(ha :", "(qa :").replace("(hb :", "(qb :").replace("(hm :", "(qm :").replace("(hc :", "(qc :")}"""
    return (
        "section\nvariable "
        + params
        + "\ninclude ha hb hm hc ord hne qa qb qm qc\n\n"
        + "\n\n".join(checker.lemmas)
        + "\n\ntheorem residue"
        + key
        + " : "
        + checker.target
        + " := by\n"
        + "\n".join("  " + line for line in body)
        + "\nend\n"
    )


def module(prefix):
    directory = Path(__file__).resolve().parents[1] / "lean/GracefulTrees/RoundSix"
    directory.mkdir(exist_ok=True)
    name = "Cover" + "".join(map(str, prefix))
    rows = [theorem((*prefix, c)) for c in range(4)]
    path = directory / (name + ".lean")
    path.write_text(
        "import GracefulTrees.InternalTransport\n\n"
        "-- Generated by experiments/round6_lean_cover.py.\n"
        "namespace GracefulTrees.RoundSix\n"
        "set_option linter.unusedVariables false\n"
        "set_option linter.unusedSectionVars false\nset_option maxHeartbeats 1000000\n"
        "set_option maxRecDepth 12000\n\n"
        + "\n".join(rows)
        + "\nend GracefulTrees.RoundSix\n"
    )
    return name


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 1:
        from multiprocessing import Pool

        with Pool(4) as pool:
            for name in pool.imap_unordered(module, product(range(4), repeat=3)):
                print(name, flush=True)
    else:
        print(module(tuple(map(int, sys.argv[1:]))))
