"""Prove the remaining high-girth cases of the P14-free cycle bound."""
import subprocess
import sys
from path_certificates import add, segments, state_term

def module(binary):
    output=["import ErdosGyarfas.GirthForcing","import ErdosGyarfas.CertificateSyntax","",
            "namespace ErdosGyarfas.GirthCertificates","open ForcingTree",
            "set_option maxRecDepth 20000","set_option maxHeartbeats 0",""]
    for g in range(9,15):
        tree=subprocess.check_output([binary,"14","150000",str(g)],text=True)
        root=add((g,g,0,0),0,g-1,True)
        decls,name=segments(14,tree,initial=root,label=f"g{g}_",girth=g)
        output+=decls+[f"private theorem noGirth{g} {{n}} (G : FinGraph n) (md : G.MinDegAtLeast 3)",
            f"    (free : G.IsPkFree 14) (cycle : G.HasCycleOfLen {g})",
            f"    (minimal : ∀ j, j < {g} → ¬G.HasCycleOfLen j) : False := by",
            f"  obtain ⟨f,h⟩ := PathGirth.shortestSeed (s := {state_term(root)}) cycle minimal (by decide +kernel)",
            f"  exact {name} G md free minimal f h",""]
    output+=["theorem atMostEight {n} (positive : 0 < n) (G : FinGraph n)",
             "    (md : G.MinDegAtLeast 3) (free : G.IsPkFree 14) : ∃ l, l ≤ 8 ∧ G.HasCycleOfLen l := by",
             "  obtain ⟨l,hl,cyc⟩ := PathGirth.shortCycle positive G (fun v => Nat.le_trans (by decide) (md v)) free",
             "  obtain ⟨g,bound,c,smallest⟩ := GirthForcing.minimalCycle cyc hl",
             "  by_cases small : g ≤ 8","  · exact ⟨g,small,c⟩",
             "  have cases : "+" ∨ ".join(f"g = {g}" for g in range(9,15))+" := by omega",
             "  rcases cases with "+" | ".join("rfl" for _ in range(9,15))]
    for g in range(9,15):
        output.append(f"  · exact False.elim (noGirth{g} G md free c smallest)")
    return "\n".join(output+["","end ErdosGyarfas.GirthCertificates",""])

if __name__=="__main__":
    print(module(sys.argv[1]),end="")
