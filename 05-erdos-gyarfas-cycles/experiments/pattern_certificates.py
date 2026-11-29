"""Render the proof-relevant part of a successful learned-pattern rung."""
import re
import sys
from path_certificates import add, segments


def read_records(k, path):
    records = {}
    for line in open(path, encoding="utf-8"):
        header, tree = line.split(" (",1)
        h = header.split()
        number, size = map(int,h[:2])
        if h[2:3] == ["partial"]:
            yes,no = map(int,h[3:])
            s = (size,k-1,0,0)
            for i in range(k-1):
                if (yes|no)&(1<<i):
                    s = add(s,i,k-1,bool(yes & (1<<i)))
            records[number] = (s,"("+tree)
            continue
        masks = list(map(int,h[2:]))
        assert size == k-1+len(masks)
        s = (size,k-1,0,0)
        for j,mask in enumerate(masks,k-1):
            for i in range(j):
                s = add(s,i,j,bool(mask & (1<<i)))
        records[number] = (s,"("+tree)
    return records


def dependencies(records):
    needed = set()
    def mark(number):
        if number in needed:
            return
        needed.add(number)
        for earlier in re.findall(r'\(\.pattern (\d+) ',records[number][1]):
            earlier = int(earlier)
            if number:
                assert earlier < number
            mark(earlier)
    mark(0)
    return sorted(needed-{0})+[0]


def module(k, path):
    records = read_records(k,path)
    output = ["import ErdosGyarfas.CertificateSyntax", "import ErdosGyarfas.PatternEmbedding",
              f"import ErdosGyarfas.Path{k-1}", "", "namespace ErdosGyarfas.PathCertificates",
              "", "open ForcingTree", "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", ""]
    patterns = {}
    for number in dependencies(records):
        s, tree = records[number]
        decls, name = segments(k,tree,initial=s,label=f"p{number}_",patterns=patterns)
        output.extend(decls)
        patterns[number] = name
    output.extend([f"theorem free{k} {{n}} (pos : 0 < n) (G : FinGraph n) (md : G.MinDegAtLeast 3)",
        f"    (free : G.IsPkFree {k}) : G.HasPow2Cycle :=",
        f"  rung pos G (l := {k-1}) md free (free{k-1} pos G md) {patterns[0]}", "",
        "end ErdosGyarfas.PathCertificates", ""])
    return "\n".join(output)

if __name__=="__main__":
    print(module(int(sys.argv[1]),sys.argv[2]),end="")
