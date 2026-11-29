"""Exact Presburger coverage of the two-block spider constructions (islpy 2026.2.2).

The variables a,b are the sorted exterior arms, m is the distance from the hub
to the zero, and c is the continuation. All four lengths count edges.
"""
from collections import Counter
from itertools import product

import islpy as isl


def integer_set(condition):
    return isl.Set("{ [a,b,m,c] : " + condition + " }")


def half(expression):
    return f"floor(({expression})/2)"


def regular(n, r):
    return f"(({r})=0 or ({n})!=4*({r})+1)"


def usable(n, r):
    return f"2*({r})+1<=({n}) and " + regular(n, r)


def exists(variables, condition):
    return f"exists ({variables} : {condition})"


def endpoint(s, c, r):
    """EndpointBlock with zero at c and band distance r at the opposite tip."""
    lo, hi = half(c), half(c+"+1")
    alternatives = [
        f"{s}=0 and {r}={lo}",
        f"{s}=1 and {r}={hi}",
        f"{usable(c,half(s))} and (({s} mod 2=0 and {r}={lo}) or ({s} mod 2=1 and {r}={hi}))",
        f"{r}={lo} and {usable(s,r)}",
        f"{r}={hi} and {usable(s+'-1',r)}",
    ]
    return "(" + " or ".join(f"({alt})" for alt in alternatives) + ")"


def junction(x, y):
    """Three established constructions prescribing v at the exterior junction."""
    k = half(x)
    s = f"({k}+{half(y)}-v)"
    u = f"({k}-{s})"
    yield "small junction", f"{k}+3v<{y}"
    yield "exterior junction", f"v<={k}<{y} and {regular(x+'+1','v')}"
    yield "reflected junction", (
        f"{y}>=2 and 0<={s}<={k} and {regular(x+'+1',s)} "
        f"and 0<={u}<={half(y+'-1')} and {regular(y,u)}"
    )


def tip_conditions():
    yield "zero tip", "v=0"
    for x,y in [("a","b"), ("b","a")]:
        k = half(x+"+j")
        yield "cut tip", f"v={k} and {half('j')}<{y}"
        yield "exterior tip", f"v<={k}<{y} and {regular(x+'+j+1','v')}"
        for name, condition in junction(x,y):
            yield name, f"({condition}) and (j=0 or ({usable('j','v')}))"


def regions():
    yield "unit or two short arms", "c=1 or (a=2 and b=2)"
    yield "long middle", f"c>={half('a+b+m')}+3"
    for x,y in [("a","b"), ("b","a")]:
        d = x+"+m"
        yield "half exterior", f"({d}!=2 or c!=2) and {y}>{half(d+'+c')}"
        yield "exterior prefix", (
            f"{usable('c',half(d))} and "
            f"((m mod 2=0 and {y}>{half(d)}+{half('c')}-{half('m')}) "
            f"or (m mod 2=1 and {y}>{d}-{half('m')}+c-{half(d)}-{half('c')}-1))"
        )
        yield "shifted inner", exists("s,r", (
            f"0<=s<m and {endpoint('s','c','r')} and {usable(d+'-s','r')} and {d}-s<=2{y}"
        ))
    for name, condition in tip_conditions():
        for v in ["r", "a+b+j-r"]:
            yield name, exists("j,d,r,v", (
                f"0<=j<m and d=m-1-j and {endpoint('d','c','r')} "
                f"and v={v} and v>=0 and ({condition})"
            ))
    for a,r in [(5,7), (9,12)]:
        yield "fixed junction value", exists("d,r", (
            f"a={a} and b={a} and d=m-1 and {endpoint('d','c','r')} and r={r}"
        ))


def kernel():
    gap = integer_set("1<=a<=b and m>=1 and c>=1 and (a+b+m!=3 or c!=2)")
    for _, condition in regions():
        gap = gap.subtract(integer_set(condition)).coalesce()
    assert gap.is_bounded(), str(gap)
    # This equality checks the box and also rules out every scaling family
    # outside it, without sampling coefficients or choosing a maximum k.
    box = integer_set("1<=a<=b<=60 and 1<=m<=60 and 1<=c<=60")
    assert gap.is_equal(gap.intersect(box))
    points = []
    gap.foreach_point(lambda p: points.append(tuple(
        p.get_coordinate_val(isl.dim_type.set,i).to_python() for i in range(4)
    )))
    return sorted(points)


def explain(a, b, m, c):
    """Return a construction and its auxiliary integer witnesses at one point."""
    if min(a,b,m,c) < 1:
        raise ValueError("All arm lengths and the root distance must be positive")
    a,b = sorted((a,b))
    if (a,b,m,c) == (1,1,1,2):
        return "known obstruction", {}
    point = integer_set(f"a={a} and b={b} and m={m} and c={c}")
    for name, condition in regions():
        if point.intersect(integer_set(condition)).is_empty():
            continue
        if not condition.startswith("exists ("):
            return name, {}
        variables, body = condition[len("exists ("):-1].split(" : ", 1)
        relation = isl.Map("{ [a,b,m,c] -> [" + variables + "] : " + body + " }")
        chosen = relation.intersect_domain(point).lexmin().range().sample_point()
        return name, {
            var: chosen.get_coordinate_val(isl.dim_type.set,i).to_python()
            for i,var in enumerate(variables.split(","))
        }
    return "finite certificate", {}


def audit_round_four(limit):
    from round4_coverage import find, validate
    from round4_ranges import covered
    counts = Counter()
    for a in range(1,limit+1):
        for b,m,c in product(range(a,limit+1),range(1,limit+1),range(1,limit+1)):
            if not covered(a,b,m,c):
                kind, labels = find(a,b,m,c)
                validate((a,b,m+c),a+b+m,labels)
                counts[kind] += 1
    print("Round-four misses by construction:", dict(counts))


if __name__ == "__main__":
    import argparse
    from round4_coverage import find, validate, path_values

    parser = argparse.ArgumentParser()
    parser.add_argument("--diagnose-round-four", type=int, metavar="LIMIT")
    parser.add_argument("--explain", type=int, nargs=4, metavar=("A","B","M","C"))
    args = parser.parse_args()
    if args.explain:
        print(explain(*args.explain))
    if args.diagnose_round_four:
        audit_round_four(args.diagnose_round_four)
    for a,r in [(5,7),(9,12)]:
        hub = path_values(a,a)[r]
        validate((a,a),hub.index(0),hub)
        assert hub[0] == r
    residual = kernel()
    assert len(residual) == 22 and max(max(q) for q in residual) == 14
    # Confirm that the separate Lean theorem lists exactly the same points.
    from pathlib import Path
    from ast import literal_eval
    lean = (Path(__file__).resolve().parents[1] / "lean/GracefulTrees/InternalCertificates.lean").read_text()
    table = lean.split("def roundFiveResiduals", 1)[1].split(":=", 1)[1].split("]", 1)[0]
    assert residual == literal_eval(table.strip() + "]")
    for a,b,m,c in residual:
        kind,h = find(a,b,m,c)
        validate((a,b,m+c),a+b+m,h)
        print(a,b,m,c,kind)
    print("Unbounded integer complement consists of 22 points. All 22 labelings verified.")
