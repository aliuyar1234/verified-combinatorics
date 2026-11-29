"""Emit small separately checked Lean declarations for a sign tree."""


def render(search, tree):
    n, k = search.n, search.k
    goal = search.goal
    d = goal.bit_length()
    out = [
        "import MMSConjecture.SignCertificate",
        "import MMSConjecture.CertificateLiterals",
        "",
        "namespace MMSConjecture",
        "",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 0",
        "",
    ]
    names = {}

    def box(i):
        if i not in names:
            name = f"box{len(names)}"
            names[i] = name
            values = ",".join(map(str, search.sets[i]))
            out.append(
                f"private noncomputable def {name} : List (Fin {n}) := [{values}]"
            )
        return names[i]

    stack = [tree]
    full = False
    while stack:
        t = stack.pop()
        if t[0] == "split":
            full |= t[1] >= goal
            stack.extend(t[2:])
    check = "checkAll" if full else "check"
    method = "provesAll" if full else "proves"
    masker = "fullMask" if full else "starMask"
    if full:
        from math import comb

        d = comb(n, k).bit_length()
    binary = k >= 7
    extra_arg = ""
    columns_arg = ""
    mask_width = d
    if binary:
        from math import comb

        size = comb(n, k)
        d = size.bit_length()
        columns = (size + d - 1) // d
        extra_arg = f"{columns} "
        columns_arg = f" (columns:={columns})"
        full = True
        mask_width = 1
        masker = "fullMask"
        check = "checkBinary"
        method = "provesBinary"
        out[0] = "import MMSConjecture.BinaryCertificate"
    nodes = 0
    out.append("private noncomputable def initialMask : Nat := 0")

    def node(t, m, p, q, last, steps):
        nonlocal nodes
        number = nodes
        nodes += 1
        name = f"tree{number}"
        args = f"{k - 1} {goal} {d} {extra_arg}{m} {p} {q}"
        if t[0] == "split":
            x = box(t[1])
            tail = steps + [t[1]]
            cached = len(tail) >= 8
            eqname = f"maskEq{number}"
            if cached:
                terms = " ".join(
                    "[" + ",".join(map(str, search.sets[j])) + "]" for j in tail
                )
                out.append(
                    f"private noncomputable def mask{number} : Nat := unionDigits% {n} {mask_width} {int(full)} {last} {terms}"
                )
                out.append(
                    f"private theorem {eqname} : {masker} {mask_width} {x} ||| {m} = mask{number} := by decide +kernel"
                )
            else:
                out.append(
                    f"private noncomputable def mask{number} := {masker} {mask_width} {x} ||| {m}"
                )
            out.extend(
                [
                    f"private noncomputable def pos{number} := {x} :: {p}",
                    f"private noncomputable def neg{number} := {x} :: {q}",
                ]
            )
            right_node = node(t[3], m, p, f"neg{number}", last, steps)
            left_node = node(
                t[2],
                f"mask{number}",
                f"pos{number}",
                q,
                f"mask{number}" if cached else last,
                [] if cached else tail,
            )
            out.append(
                f"private noncomputable def {name} : SignCertificate.Tree {n} := .split {x} tree{left_node} tree{right_node}"
            )
            left = (
                f"ok{left_node}" if not cached else f"({eqname}.symm ▸ ok{left_node})"
            )
            out.append(
                f"private theorem ok{number} : {name}.{check} {args} := SignCertificate.both (SignCertificate.both (by decide) {left}) ok{right_node}"
            )
        else:
            _, ns, ps = t

            def rows(rs):
                return "[" + ",".join(f"({n * v},{box(i)})" for i, v in rs) + "]"

            b = k * (sum(v for i, v in ns) - sum(v for i, v in ps))
            out.extend(
                [
                    f"private noncomputable def {name} : SignCertificate.Tree {n} := .leaf {rows(ns)} {rows(ps)} {b}",
                    f"private theorem ok{number} : {name}.{check} {args} := by decide +kernel",
                ]
            )
        return number

    node(tree, "initialMask", "[]", "[]", "initialMask", [])
    out.extend(
        [
            "",
            f"theorem size_{n}_{k} : MMSHolds {n} {k} :=",
            f"  SignCertificate.{method} (n:={n - 1}) (k:={k - 1}) (threshold:={goal}) (d:={d}){columns_arg} tree0 (by decide) (by decide +kernel) ok0",
            "",
            "end MMSConjecture",
            "",
        ]
    )
    return "\n".join(out)
