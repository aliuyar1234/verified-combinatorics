"""Render an exhaustive C++ tree as independently kernel-checked Lean segments."""
import re
import subprocess
import sys


def state_term(s):
    return "⟨" + ",".join(map(str, s)) + "⟩"


def add(s, a, b, present):
    size, base, yes, no = s
    mask = 1 << (max(a,b)**2 + min(a,b))
    if present:
        return size, base, yes | mask, no & ~mask
    return size, base, yes & ~mask, no | mask


def segments(k, source, initial=None, label="", patterns=None, girth=None):
    tokens = iter(re.findall(r'\w+|\)', source))
    declarations = []
    serial = 0

    def make(s, code, references):
        nonlocal serial
        name = f"step{k}_{label}{serial}"
        serial += 1
        refs = "[" + ",".join(state_term(ctx) for _, ctx in references) + "]"
        proof = "True.intro"
        for ref, _ in reversed(references):
            proof = f"⟨{ref},{proof}⟩"
        conclusion = f"Closed {k}" if girth is None else f"GirthForcing.Impossible {k} {girth}"
        rule = "segment" if girth is None else "GirthForcing.block"
        from_list = "fromList" if girth is None else "GirthForcing.fromList"
        certified = f"Certified {k}" if girth is None else f"GirthForcing.Certified {k} {girth}"
        declarations.extend([f"private theorem {name} : {conclusion} {state_term(s)} :=",
            f"  {rule} {refs} ({from_list} ({proof} : {certified} {refs}))",
            f'    (cert% "{";".join(code)}") (by decide +kernel)', ""])
        return name

    def walk(s):
        op = next(tokens)
        refs = []
        if op == "pattern":
            target = int(next(tokens))
            indices = []
            while (t := next(tokens)) != ")":
                indices.append(int(t))
            theorem = patterns[target]
            proof = f"(embed (big := {state_term(s)}) {theorem} {indices} (by decide +kernel))"
            return ["4 0"], [(proof,s)]
        if op in ('cycle', 'short', 'path'):
            if op=='short' and girth is None:
                raise ValueError('short-cycle leaf requires a girth hypothesis')
            args = ['0'] if op=='short' else []
            while (t := next(tokens)) != ')':
                args.append(t)
            code = [" ".join((["1" if op=="path" else "0"] + args))]
        else:
            a = int(next(tokens))
            if op == "split":
                b = int(next(tokens))
                children = [add(s,a,b,True), add(s,a,b,False)]
                instruction = f"2 {a} {b}"
            elif op == "grow":
                children = [add((s[0]+1,*s[1:]),a,s[0],True)]
                instruction = f"3 {a}"
            else:
                raise ValueError(op)
            code = []
            for child in children:
                ops, subrefs = walk(child)
                offset = len(refs)
                code.extend(f"4 {int(i[2:])+offset}" if i.startswith("4 ") else i for i in ops)
                refs.extend(subrefs)
            code.append(instruction)
            assert next(tokens) == ")"
        if len(code) >= 40:
            return ["4 0"], [(make(s,code,refs),s)]
        return code, refs

    root = initial or (k-1,k-1,0,0)
    code, refs = walk(root)
    assert next(tokens,None) is None
    name = make(root,code,refs)
    return declarations, name


def module(binary, start, last, budget):
    lines = ["import ErdosGyarfas.CertificateSyntax" if start==2 else
             f"import ErdosGyarfas.Path{start-1}", "",
             "namespace ErdosGyarfas.PathCertificates", "", "open ForcingTree",
             "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", ""]
    if start==2:
        lines += ["private theorem free1 {n} (pos : 0 < n) (G : FinGraph n)",
             "    (free : G.IsPkFree 1) : G.HasPow2Cycle := by",
             "  apply False.elim ∘ free", "  refine ⟨fun _ => ⟨0,pos⟩, fun _ _ _ => Subsingleton.elim _ _, ?_⟩",
             "  intro i j", "  have hi := i.isLt", "  have hj := j.isLt",
             "  simp only [G.loopless, Bool.false_eq_true, false_iff]", "  omega", ""]
    for k in range(start, last+1):
        tree = subprocess.check_output([binary, str(k), str(budget)], text=True).strip()
        declarations, root = segments(k, tree)
        prev = "fun h => free1 pos G h" if k==2 else f"free{k-1} pos G md"
        lines += declarations + [f"theorem free{k} {{n}} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)",
                  f"    (free : G.IsPkFree {k}) : G.HasPow2Cycle :=",
                  f"  rung pos G (l := {k-1}) md free ({prev}) {root}", ""]
    return "\n".join(lines + ["end ErdosGyarfas.PathCertificates", ""])

if __name__ == "__main__":
    print(module(sys.argv[1], *map(int,sys.argv[2:])), end="")
