"""Extract explicit piecewise affine witnesses and check the unbounded cover.

Use --pieces for one line per affine output vector. Coordinates
are ordered as in the existential binder in round5_complete_cover.regions().
"""

import argparse
from ast import literal_eval
from pathlib import Path

import islpy as isl

from round5_complete_cover import integer_set, regions


def explicit_cover(show_pieces=False):
    gap = integer_set("1<=a<=b and m>=1 and c>=1 and (a+b+m!=3 or c!=2)")
    for index, (name, condition) in enumerate(regions()):
        before = gap
        if condition.startswith("exists ("):
            variables, body = condition[len("exists (") : -1].split(" : ", 1)
            relation = isl.Map("{ [a,b,m,c] -> [" + variables + "] : " + body + " }")
            eligible = relation.intersect_domain(before)
            selector = eligible.lexmin_pw_multi_aff().coalesce()
            # Re-test each output formula using the original constraints. The
            # guard is exactly their substitution, with no search variables.
            pieces = []
            selector.foreach_piece(lambda _, values: pieces.append(values))
            remaining = eligible.domain()
            for values in pieces:
                graph = isl.Map.from_multi_aff(values)
                valid = relation.intersect(graph).domain().coalesce()
                remaining = remaining.subtract(valid).coalesce()
                if show_pieces:
                    print(index, name, values)
            assert remaining.is_empty(), str(remaining)
            covered = eligible.domain()
            print(index, name, selector.n_piece(), "affine pieces")
        else:
            covered = before.intersect(integer_set(condition))
        original = integer_set(condition)
        assert covered.is_equal(before.intersect(original))
        gap = before.subtract(original).coalesce()

    source = (
        Path(__file__).resolve().parents[1]
        / "lean/GracefulTrees/InternalCertificates.lean"
    )
    table = source.read_text().split("def roundFiveResiduals", 1)[1].split(":=", 1)[1]
    rows = literal_eval(table.split("]", 1)[0].strip() + "]")
    assert len(set(rows)) == 22
    expected = isl.Set.empty(gap.get_space())
    for a, b, m, c in rows:
        expected = expected.union(integer_set(f"a={a} and b={b} and m={m} and c={c}"))
    assert gap.is_equal(expected)
    print("The explicit cover leaves exactly the 22 kernel-certified sorted tuples.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pieces", action="store_true")
    explicit_cover(parser.parse_args().pieces)
