"""Generate the four common-neighborhood tests from an integer certificate."""
from itertools import combinations


def induction_terms(cert, trie_defs):
    src=['''def outBit : E → Bool | .f => true | _ => false
def inBit : E → Bool | .b => true | _ => false

theorem out_rel {n} (G : OrientedGraph n) (a b : Fin n) :
    outBit (rel G a b) = G.arc a b := by
  cases h : G.arc a b <;> cases k : G.arc b a <;> simp [rel, h, k, outBit]

theorem in_rel {n} (G : OrientedGraph n) (a b : Fin n) :
    inBit (rel G a b) = G.arc b a := by
  cases h : G.arc a b <;> cases k : G.arc b a <;> simp_all [rel, inBit, G.asymm]
''']
    terms=[]
    positive=[]
    p,q=cert['p'],cert['q']
    edges=[''.join(e) for e in combinations('abcd',2)]
    gargs=' '.join('g.'+e for e in edges)
    relargs=' '.join(f'(rel G {i} {j})' for i,j in edges)
    for block in cert['blocks']:
        if block['kind'] != 'induction':
            continue
        k=block['parents']
        parents='abcd'[:k]
        # For one parent that parent's own out-neighbors always supply the bound
        # in the empty-intersection case.
        choices='a' if k==1 else 'abcd'
        conds=[]
        for j in choices:
            es=[('outBit '+i+j if i<j else 'inBit '+j+i) for i in parents if i!=j]
            conds.append('('+' && '.join(es)+')' if es else 'true')
        src+=trie_defs(f'w{k}',6,{int(x):w for x,w in block['weights'].items()},'Nat')
        names=' '.join(e if any(e in cond for cond in conds) else '_'+e for e in edges)
        src.append(f'def wit{k} ({names} : E) : Bool := '+' || '.join(conds))
        inside=' && '.join('outBit g.'+i+'e' for i in parents)
        allowed=' && '.join('!inBit g.'+i+'e' for i in parents)
        src.append(f'def loc{k} (g : G5) : Int := (w{k} {gargs} : Int) *\n  (if wit{k} {gargs} then (if {inside} then 0 else ({q} : Int)*indicator ({allowed}) - {p}) else 0)')
        terms.append(f'loc{k} g')
        ps='['+', '.join(parents)+']'
        positive+= [f'  have hloc{k} : 0 ≤ total l (fun a b c d e => loc{k} (sample G a b c d e)) := by',
            '    apply s_nonneg; intro a; apply s_nonneg; intro b; apply s_nonneg; intro c; apply s_nonneg; intro d',
            f'    cases hw : wit{k} {relargs}',
            f'    · simp [loc{k}, sample, hw, s_const]',
            f'    · have witness : ∃ u, ∀ t ∈ ({ps} : List (Fin n)), t = u ∨ G.arc t u = true := by']
        if k>1:
            positive.extend([f'        simp only [wit{k}, out_rel, in_rel, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at hw',
                '        rcases hw with '+ ' | '.join(['hs']*4)])
        for j in choices:
            start='        · ' if k>1 else '        '
            positive+=[start+f'refine ⟨{j}, ?_⟩; intro t ht',
                ('          ' if k>1 else '        ')+'simp only [List.mem_cons, List.not_mem_nil, or_false] at ht',
                ('          ' if k>1 else '        ')+'rcases ht with '+' | '.join(['rfl']*k)+' <;> simp_all']
        assoc = ', Bool.and_assoc' if k >= 3 else ''
        positive += ['      obtain ⟨u,hu⟩ := witness',
            f'      have hh := local_sum G hfree h ih {ps} (by simp) u hu',
            f'      have ht := Int.mul_nonneg (Int.natCast_nonneg (w{k} {relargs})) hh',
            '      rw [←s_mul] at ht',
            '      apply Int.le_trans ht; apply Int.le_of_eq; congr 1; funext e',
            f'      simp [loc{k}, sample, hw, locTerm, inside, allowed, out_rel, in_rel{assoc}]']
    return src,terms,positive
