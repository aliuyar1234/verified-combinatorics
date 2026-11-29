"""Construct an ISL decision tree for one residue class of the four lengths."""

import islpy as isl
from round5_complete_cover import integer_set, regions


def partition(residues):
    args = ["A", "B", "M", "C"]
    lengths = ["a", "b", "m", "c"]
    mapping = isl.Map(
        "{ [A,B,M,C] -> [a,b,m,c] : "
        + " and ".join(f"{x}=4*{q}+{r}" for x, q, r in zip(lengths, args, residues))
        + " }"
    )
    initial = integer_set("1<=a<=b and m>=1 and c>=1 and (a+b+m!=3 or c!=2)")
    gap = mapping.intersect_range(initial).domain().coalesce()

    def parametric(s):
        return s.move_dims(isl.dim_type.param, 0, isl.dim_type.set, 0, 4)

    context = parametric(gap).params()
    schedule = []
    for index, (name, condition) in enumerate(regions()):
        if condition.startswith("exists ("):
            variables, body = condition[8:-1].split(" : ", 1)
            relation = isl.Map("{ [a,b,m,c] -> [" + variables + "] : " + body + " }")
            relation = mapping.apply_range(relation).intersect_domain(gap)
        else:
            domain = mapping.intersect_range(integer_set(condition)).domain()
            relation = domain.intersect(gap).identity()
        if relation.is_empty():
            continue
        # Move inputs to parameters so code generation selects a construction
        # and its witnesses for a single input, without enumerating lengths.
        sel = relation.lexmin().move_dims(isl.dim_type.param, 0, isl.dim_type.in_, 0, 4)
        statement = sel.range().set_tuple_name("R" + str(index))
        schedule.append(
            isl.Map.from_domain(statement)
            .add_dims(isl.dim_type.out, 1)
            .fix_val(isl.dim_type.out, 0, isl.Val.int_from_si(context.get_ctx(), index))
        )
        gap = gap.subtract(relation.domain()).coalesce()
    if not gap.is_empty():
        leaf = parametric(gap).set_tuple_name("Residual")
        schedule.append(
            isl.Map.from_domain(leaf)
            .add_dims(isl.dim_type.out, 1)
            .fix_val(isl.dim_type.out, 0, isl.Val.int_from_si(context.get_ctx(), 32))
        )
    plan = isl.UnionMap.from_map(schedule[0])
    for step in schedule[1:]:
        plan = plan.union(step)
    return isl.AstBuild.from_context(context).node_from_schedule_map(plan)


if __name__ == "__main__":
    import sys

    print(partition(tuple(map(int, sys.argv[1:]))).to_C_str())
