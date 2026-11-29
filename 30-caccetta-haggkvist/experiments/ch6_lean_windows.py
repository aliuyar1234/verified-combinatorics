"""Generate independent bounded kernel reductions without retaining a whole table."""


def windows(name, count, chunk, binder):
    s = f"private def {name}Item (h : Nat) : Bool := {binder}\n"
    starts = list(range(0, count, chunk))
    for start in starts:
        size = min(chunk, count - start)
        s += f"private theorem {name}Part{start} : everyNat {size} (fun j => {name}Item ({start}+j))=true := by decide +kernel\n"
    s += f"private theorem {name}Checked : everyNat {count} {name}Item=true := by\n  apply List.all_eq_true.mpr\n  intro h hh\n  have hhi := List.mem_range.mp hh\n"

    def cases(xs, indent):
        if len(xs) == 1:
            start = xs[0]
            return f"{indent}simpa only [Nat.add_sub_of_le (show {start}≤h by omega)] using everyNat_spec {name}Part{start} (h-{start}) (by omega)\n"
        i = len(xs) // 2
        return (
            f"{indent}by_cases c{xs[i]} : h<{xs[i]}\n{indent}· "
            + cases(xs[:i], indent + "  ").lstrip()
            + f"{indent}· "
            + cases(xs[i:], indent + "  ").lstrip()
        )

    return s + cases(starts, "  ")
