"""Independently replay full-neighborhood proof segments in bounded parallel batches."""
from pathlib import Path
import sys
from path_certificates import add
from pattern_certificates import read_records
from pattern_batches import emit_facts


def layout(state, packed=False):
    n,base,yes,no = state
    def entry(i,j):
        if i==j:
            return False
        flag = 1 << (max(i,j)**2+min(i,j))
        if yes & flag:
            return True
        if no & flag:
            return False
        if max(i,j)<base:
            return abs(i-j)==1
        return None
    rows = []
    for i in range(n-1):
        values = [entry(i,j) for j in range(n-1)]
        if None in values:
            raise ValueError("the old vertices must induce a fully specified graph")
        rows.append([j for j,v in enumerate(values) if v])
    y = sum(1<<j for j in range(n-1) if entry(n-1,j) is True)
    z = sum(1<<j for j in range(n-1) if entry(n-1,j) is False)
    if packed:
        last = n-1
        square = sum(1 << (i*last+j) for i,row in enumerate(rows) for j in row)
        return f"⟨{last},{hex(square)},{y},{z}⟩"
    return f"⟨{rows},{y},{z}⟩"


def packed_args(opcode, args, last):
    if opcode == 2:
        a,b = args
        if a != last or b >= last:
            raise ValueError("a split must decide an edge of the newest vertex")
        return [b]
    if opcode == 4:
        return args
    if opcode not in (0,1,5):
        raise ValueError("a growth step must be the outermost rule of its segment")
    header = [] if opcode == 1 else args[:1]
    vertices = args[len(header):]
    if any(v < 0 or v >= 64 for v in vertices):
        raise ValueError("packed vertex names use six bits")
    encoded = sum(v << (6*i) for i,v in enumerate(vertices))
    if opcode == 0:
        if len(vertices) != 2**header[0]:
            raise ValueError("wrong cycle length")
        return header + [encoded]
    domain = vertices if opcode == 1 else vertices[:-1]
    return header + [encoded, sum(1 << v for v in domain)]


def generate(k, log, directory):
    directory = Path(directory)
    packed = k >= 16
    batch_size = 20000 if packed else 12000
    backend = "PackedForcing" if packed else "RowForcing"
    parts = directory/"Rows"
    parts.mkdir(exist_ok=True)
    prefix=f"ErdosGyarfas.Rows.K{k}"
    namespace=prefix
    data, proofs, states = [],[],{}
    size = part = 0
    local_states = {}

    def write_part():
        nonlocal part,size,data,proofs,local_states
        if not data:
            return
        part+=1
        # Four validation chains keep a clean build from launching every shard at once.
        data_imports = [f"import {prefix}Data{part-4}"] if part>4 else [f"import ErdosGyarfas.{backend}"]
        # Preserve the 15-vertex source layout. Packed batches can be checked
        # independently while the previous rung is being compiled.
        if part<=4 and k==15:
            data_imports.append(f"import ErdosGyarfas.Path{k-1}")
        proof_imports = [f"import {prefix}Data{part}"]
        if packed and part==1:
            proof_imports.append("import ErdosGyarfas.PackedSound")
        if part>1:
            proof_imports.append(f"import {prefix}Proof{part-1}")
        header=["",f"namespace {namespace}",("open PackedForcing" if packed else "open RowForcing PatternTree"),
                "set_option maxRecDepth 20000","set_option maxHeartbeats 0",""]
        footer=[f"end {namespace}",""]
        (parts/f"K{k}Data{part}.lean").write_text("\n".join(data_imports+header+data+footer))
        (parts/f"K{k}Proof{part}.lean").write_text("\n".join(proof_imports+header+proofs+footer))
        data,proofs,size,local_states=[],[],0,{}

    def fact(state,ops):
        nonlocal size
        if size>=batch_size:
            write_part()
        i=len(states)+1
        states[i]=layout(state,packed)
        refs={}
        raw=[]
        root_grow = ops[-1][0]==3
        for opcode,args in ops[:-1] if root_grow else ops:
            if opcode in (4,5):
                dest,*image=args
                refs.setdefault(dest,len(refs))
                args=[refs[dest],*image]
            if packed:
                args=packed_args(opcode,args,state[0] if root_grow else state[0]-1)
            raw.append(" ".join(str(x) for x in [opcode,*args]))
        syntax = "packed%" if packed else "pattern%"
        instructions = ";".join(raw)
        parsed = f'({syntax} "{instructions}")'
        if root_grow:
            u=ops[-1][1][0]
            child=add((state[0]+1,*state[1:]),u,state[0],True)
            term=f".fresh {u} {layout(child,packed)} {parsed}"
        else:
            term=f".plain {parsed}"
        for r in refs:
            if r not in local_states:
                local_states[r]=f"imported{r}"
                data.append(f"private noncomputable def imported{r} : Layout := {states[r]}")
        refs_data="["+",".join(local_states[r] for r in refs)+"]"
        local_states[i]=f"s{i}"
        refs_proofs="["+",".join(f"⟨s{r},f{r}⟩" for r in refs)+"]"
        data.extend([f"noncomputable def s{i} : Layout := {states[i]}",f"noncomputable def seg{i} : Segment := {term}",
            f"theorem valid{i} : verifies {k} {refs_data} s{i} seg{i} = true := by decide +kernel",""])
        # Lean elaborates long list literals in several chunks. Give every
        # reference a concrete type before comparing it with the validated list.
        if len(refs) >= 32:
            name = f"facts{i}"
            proofs.append(f"private noncomputable def {name} : List ({backend}.Fact {k}) := {refs_proofs}")
            refs_proofs = name
        proofs.extend([f"theorem f{i} : {backend}.Closed {k} s{i} :=",
                       f"  checked {refs_proofs} seg{i} valid{i}",""])
        size+=len(ops)
        return i

    root=emit_facts(read_records(k,log),fact)
    write_part()
    output=[f"import {prefix}Proof{part}",f"import ErdosGyarfas.Path{k-1}","",
       "namespace ErdosGyarfas.PathCertificates","",
       f"theorem free{k} {{n}} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)",
       f"    (free : G.IsPkFree {k}) : G.HasPow2Cycle :=",
       f"  ForcingTree.rung pos G (l := {k-1}) md free (free{k-1} pos G md)",
       f"    ({backend}.pathRoot {prefix}.f{root} (by decide +kernel))","",
       "end ErdosGyarfas.PathCertificates",""]
    (directory/f"Path{k}.lean").write_text("\n".join(output))
    print(f"k={k} configurations={len(states)} validation batches={part}")

if __name__=="__main__":
    generate(int(sys.argv[1]),*sys.argv[2:])
