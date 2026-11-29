"""Generate kernel-checkable degree and diameter proofs above cycles and an induced path."""

from functools import lru_cache
from pathlib import Path
from diam3_certificates import slot


def section(seed, moves, mode=None, policy=None):
    girth = seed if mode is None else mode
    alternative = {0:".odd", 1:".fourToEight"}.get(girth, f"(.shorter {girth})")
    out = []
    number = 0

    def state(n, edges):
        return f"(⟨{n},{seed if policy else 0},{sum(1 << slot(*e) for e in edges)},0⟩ : State)"

    @lru_cache(None)
    def advance(edges, a, b):
        e = tuple(sorted((a,b)))
        if policy and max(e) < seed and abs(a-b) != 1:
            return edges, "nonedge"
        if e in edges:
            return edges, None
        extra = edges | {e}
        # Every new cycle uses the edge just inserted. Search the old graph
        # for the rest of the cycle; Lean checks the actual witness vertices.
        def dfs(p, length):
            if len(p) == length-1:
                if tuple(sorted((p[-1], b))) in edges:
                    return p+[b]
                return
            for i,j in edges:
                if j == p[-1]:
                    i,j = j,i
                if i == p[-1] and j != b and j not in p:
                    w = dfs(p+[j],length)
                    if w:
                        return w
        extra_lengths = range(3,girth) if girth >= 3 else (
            range(3, max(max(e) for e in extra)+2, 2) if girth == 0 else range(4,9))
        for length in sorted(set(extra_lengths) | {4,8,16}):
            w = dfs([a],length)
            if w:
                return extra, w
        return extra, None

    def step(n, edges, index, depth, u, v, refs):
        nonlocal number
        if u == v:
            name = move(n,edges,index+1)
            i = len(refs)
            refs.append((state(n,edges),name))
            return f".prior {i}"
        if depth == 0:
            return ".skip"
        def child(i):
            if i == u:
                return ".skip"
            new,cycle = advance(edges,u,i)
            return ".skip" if cycle == "nonedge" else f".cycle {cycle}" if cycle else step(max(n,i+1),new,index,depth-1,i,v,refs)
        if depth == 1:
            return f".last ({child(v)})"
        return ".step [" + ",".join(child(i) for i in range(n+1))+"]"

    def move(n, edges, index):
        nonlocal number
        if not policy and index == len(moves):
            raise ValueError(f"unclosed configuration {n} vertices after {moves}")
        rows = tuple(sum(1 << (b if i == a else a) for a,b in edges if i in (a,b)) for i in range(n))
        action = policy[rows] if policy else moves[index]
        u,v = action(n) if callable(action) else action
        if v is None:
            avoid = [j for j in range(n) if tuple(sorted((u,j))) in edges]
            cases = []
            for i in range(n+1):
                if i == u or i in avoid:
                    continue
                new,w = advance(edges,u,i)
                st = state(max(n,i+1),new)
                if w:
                    if len(w) in (4,8,16):
                        exp = len(w).bit_length()-1
                        length = f"Or.inr ⟨{exp},by decide,rfl⟩"
                    else:
                        length = "Or.inl (by decide)"
                    proof = f"⟨{len(w)},{length},cycleWitness (p := {w}) m (by decide) (by decide) (by decide)⟩"
                else:
                    proof = move(max(n,i+1),new,index+1)+" G md diam _ m"
                cases.append((st,proof))
            number += 1
            name = f"degree{girth}_{number}"
            out.extend([f"private theorem {name} : Closed {alternative} {state(n,edges)} := by",
                        "  intro n G md diam f h",
                        f"  obtain ⟨r,mem,q,m⟩ := degreeStep h md (refs := [{','.join(st for st,_ in cases)}])",
                        f"    (u := {u}) (avoid := {avoid}) (by decide +kernel)"])
            for _,proof in cases:
                out.extend(["  rcases List.mem_cons.mp mem with rfl | mem","  · exact "+proof])
            out.extend(["  contradiction",""])
            return name
        refs = []
        # Walks can revisit named vertices, including the target. Cover all
        # lengths up to four; no shortest-path assumption enters the checker.
        witness = step(n,edges,index,4,u,v,refs)
        number += 1
        name = f"shortcut{girth}_{number}"
        out.extend([f"private def route{girth}_{number} : Witness := {witness}",
                    f"private theorem {name} : Closed {alternative} {state(n,edges)} := by",
                    "  intro n G md diam f h",
                    f"  apply checked (u := {u}) (v := {v}) (w := route{girth}_{number}) (refs := [{','.join(s for s,_ in refs)}]) md diam _ h",
                    "    (by decide) (by decide) (diam _ _) (by decide +kernel)",
                    "  intro r hr"])
        for _,proof in refs:
            out.extend(["  rcases List.mem_cons.mp hr with rfl | hr",f"  · exact {proof}"])
        out.extend(["  contradiction",""])
        return name

    ring = frozenset(tuple(sorted((i,(i+1)%seed))) for i in range(seed))
    if policy:
        ring = ring - {(0,seed-1)}
    root = move(seed,ring,0)
    name = {0:"fromSixOddOrPow",1:"fromPath12"}.get(girth,f"fromCycle{girth}")
    hyp = f"G.HasInducedPath {seed}" if policy else f"G.HasCycleOfLen {seed}"
    lemma = "pathSeed" if policy else "ForcingTree.seed"
    out.extend([f"theorem {name} {{n}} (G : FinGraph n) (md : G.MinDegAtLeast 3)",
                f"    (diam : G.HasDiamAtMost4) (w : {hyp}) : Outcome G {alternative} := by",
                f"  obtain ⟨f,h⟩ := {lemma} (s := {state(seed,ring)}) w (by decide +kernel)",
                f"  exact {root} G md diam f h",""])
    return out

def generate():
    header = ["import ErdosGyarfas.Diameter4Forcing", "",
           "namespace ErdosGyarfas.Diameter4", "open ForcingTree",
           "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", ""]
    out = header + section(7, [(0,None),(3,None),(1,None),(5,None),(7,8),(9,10)])
    out += section(9, [(0,None),(4,9),(5,9)])
    out += section(6, [(i,None) for i in range(6)] + [
        (6,None), lambda n: (7,10) if n == 12 else (8,12), (7,10)], mode=0)
    rows = {}
    for line in Path(__file__).with_name("diam4_path_policy.txt").read_text().splitlines():
        graph,move = line.split(":")
        rows[tuple(map(int,graph.split()))] = tuple(map(int,move.split()))
    out += section(12, [], mode=1, policy=rows)
    out += ["end ErdosGyarfas.Diameter4",""]
    return "\n".join(out)


if __name__ == "__main__":
    print(generate(),end="")
