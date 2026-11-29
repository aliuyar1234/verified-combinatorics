"""Write closed, independently checkable parts of a learned path certificate."""
import re
import sys
from pathlib import Path
from path_certificates import add, state_term
from pattern_certificates import read_records, dependencies


def emit_facts(records, write_fact):
    facts = {}
    def walk(tokens, state):
        op = next(tokens)
        if op in ("path","cycle","pattern"):
            args = []
            while (t:=next(tokens)) != ")":
                args.append(int(t))
            if op!="pattern":
                return [(0 if op=="cycle" else 1,args)]
            dest,*vs = args
            ref = facts[dest]
            if state==records[dest][0] and vs==list(range(state[0])):
                return [(4,[ref])]
            return [(5,[ref,*vs])]
        a = int(next(tokens))
        if op=="grow":
            child = add((state[0]+1,*state[1:]),a,state[0],True)
            result = walk(tokens,child)+[(3,[a])]
        elif op=="split":
            b = int(next(tokens))
            result = walk(tokens,add(state,a,b,True))+walk(tokens,add(state,a,b,False))+[(2,[a,b])]
        else:
            raise ValueError(op)
        assert next(tokens)==")"
        if len(result)>180:
            return [(4,[write_fact(state,result)])]
        return result

    for label in dependencies(records):
        state,tree = records[label]
        tokens = iter(re.findall(r"\w+|\)",tree))
        ops = walk(tokens,state)
        assert next(tokens,None) is None
        facts[label] = write_fact(state,ops)
    return facts[0]


def generate(k, input_path, directory):
    directory = Path(directory)
    parts = directory / "Patterns"
    parts.mkdir(exist_ok=True)
    records = read_records(k,input_path)
    part = 0
    serial = 0
    size = 0
    body = []
    namespace = f"ErdosGyarfas.Patterns.K{k}"

    def flush():
        nonlocal part,size,body
        if not body:
            return
        parent = f"ErdosGyarfas.Patterns.K{k}Part{part}" if part else "ErdosGyarfas.PatternTree"
        part += 1
        text = [f"import {parent}","",f"namespace {namespace}","open ForcingTree PatternTree",
                "set_option maxRecDepth 20000","set_option maxHeartbeats 0",""] + body
        (parts/f"K{k}Part{part}.lean").write_text("\n".join(text+[f"end {namespace}",""]))
        size,body = 0,[]

    def write_fact(state, ops):
        nonlocal serial,size
        if size >= 12000:
            flush()
        serial += 1
        seen = {}
        data = []
        for op, args in ops:
            if op in (4,5):
                ref,*vertices = args
                seen.setdefault(ref,len(seen))
                args = [seen[ref], *vertices]
            data.append(" ".join(str(x) for x in [op,*args]))
        refs = "["+",".join(f"⟨s{i},f{i}⟩" for i in seen)+"]"
        name = serial
        body.extend([f"def s{name} : State := {state_term(state)}",
                     f"theorem f{name} : Closed {k} s{name} :=",
                     f'  discharge {refs} (pattern% "{";".join(data)}") (by decide +kernel)', ""])
        size += len(ops)
        return name

    root = emit_facts(records,write_fact)
    flush()
    output=[f"import ErdosGyarfas.Patterns.K{k}Part{part}",f"import ErdosGyarfas.Path{k-1}","",
            "namespace ErdosGyarfas.PathCertificates","open ForcingTree","",
            f"theorem free{k} {{n}} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)",
            f"    (free : G.IsPkFree {k}) : G.HasPow2Cycle :=",
            f"  rung pos G (l := {k-1}) md free (free{k-1} pos G md) {namespace}.f{root}","",
            "end ErdosGyarfas.PathCertificates",""]
    (directory/f"Path{k}.lean").write_text("\n".join(output))
    print(f"k={k} configurations={serial} parts={part}")


if __name__=="__main__":
    generate(int(sys.argv[1]),sys.argv[2],sys.argv[3])
