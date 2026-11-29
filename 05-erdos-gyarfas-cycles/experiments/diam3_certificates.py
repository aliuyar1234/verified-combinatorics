"""Convert complete local girth forcing trees to a checked Lean module."""
import subprocess
import sys

def slot(i,j):
    return max(i,j)**2+min(i,j)

def generate(binary, triangle=False):
    out=["import ErdosGyarfas.DiameterForcing", "import ErdosGyarfas.ShortCycles", "",
         "namespace ErdosGyarfas.DiameterCertificates", "open ForcingTree",
         "set_option maxRecDepth 20000", "set_option maxHeartbeats 0", "",
         "private def pos (n edges : Nat) : State := ⟨n,0,edges,0⟩", ""]
    for girth in ((3,) if triangle else (5,6,7)):
        lines=iter(subprocess.check_output([binary,str(girth),str({3:10,5:8,6:6,7:6}[girth]),"50000",str(girth)],
                       text=True).splitlines())
        seed=sum(1<<slot(i,(i+1)%girth) for i in range(girth))
        serial=0
        def walk(n,edges,header):
            nonlocal serial
            kind,u,v=header.split()
            u,v=int(u),int(v)
            leaves,refs=[],[]
            if kind=="neighbor":
                avoid=[j for j in range(n) if edges & (1<<slot(u,j))]
                count=n-len(avoid)
                move=f"(.degree {u} {avoid})"
            else:
                assert kind=="diam"
                count=1+(n-1)+(n-2)*(n-2)+(n-1)
                move=f"(.diameter {u} {v})"
            for _ in range(count):
                case,*p=next(lines).split()
                assert case=="case"
                p=list(map(int,p))
                size=max(n,max(p)+1)
                mask=edges
                for a,b in zip(p,p[1:]):
                    mask |= 1<<slot(a,b)
                child=next(lines)
                if child.startswith("cycle "):
                    vertices=list(map(int,child.split()[1:]))
                    leaves.append(f"(pos {size} {mask},{vertices})")
                else:
                    refs.append((f"pos {size} {mask}",walk(size,mask,child)))
            serial+=1
            name=f"g{girth}_{serial}"
            context="["+",".join(s for s,_ in refs)+"]"
            body=["    intro r hr"]
            for s,ref in refs:
                body += ["    rcases List.mem_cons.mp hr with rfl | hr", f"    · exact {ref}"]
            body+=["    contradiction"]
            out.extend([f"private theorem {name} : ShortClosed {girth} (pos {n} {edges}) := by",
                        f"  apply shortStep {move} {context} _", "    ["+",\n     ".join(leaves)+"]",
                        "  · decide +kernel","  · "+body[0].strip()]+body[1:]+[""])
            return name
        root=walk(girth,seed,next(lines))
        assert next(lines,None) is None
        out.extend([f"theorem fromCycle{girth} {{n}} (G : FinGraph n) (md : G.MinDegAtLeast 3)",
                    f"    (diam : G.HasDiamAtMost3) (cyc : G.HasCycleOfLen {girth}) :",
                    f"    ∃ L, AllowedLength {girth} L ∧ G.HasCycleOfLen L := by",
                    f"  obtain ⟨f,h⟩ := seed (s := pos {girth} {seed}) cyc (by decide +kernel)",
                    f"  exact {root} G md diam f h",""])
    return "\n".join(out+["end ErdosGyarfas.DiameterCertificates",""])

if __name__=="__main__":
    print(generate(sys.argv[1],len(sys.argv)>2 and sys.argv[2]=="triangle"),end="")
