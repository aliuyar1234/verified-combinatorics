"""Emit Lean certificates for the small range below the defect-six Langford cutoff."""
from itertools import combinations
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def packing(q, indices, need):
    rows = [set(row) for row in combinations(sorted(indices), 3)
            if row[0]+row[1] == row[2] or sum(row) == q]

    def search(pool, active, k):
        if k == 0:
            return []
        if len(pool) < 3*k:
            return
        by = {i: [] for i in pool}
        for row in active:
            for x in row:
                by[x].append(row)
        i = min(by, key=lambda x: (len(by[x]), x))
        for s in by[i]:
            more = search(pool-s, [r for r in active if r.isdisjoint(s)], k-1)
            if more is not None:
                return [tuple(sorted(s))]+more
        if len(pool) > 3*k:
            return search(pool-{i}, [r for r in active if i not in r], k)
    return search(indices, rows, need)


def certificate(q):
    K = q//2
    for a,c in [(1,4),*combinations(range(1,K+1),2)]:
        holes = {a,c,2*a,a+c,c-a}
        if len(holes) != 5 or max(holes)>K:
            continue
        ts = packing(q,set(range(1,K+1))-holes,(K-6)//3)
        if ts is not None:
            return a,c,ts
    raise ValueError(q)


if __name__ == '__main__':
    lines = ['import AntimagicTrees.Packing', '', 'namespace AntimagicTrees', '',
             'def siblingUsed (q a c : Nat) :=',
             '  [a,q-a,c,q-c,q-2*a,a+c,q-(c-a),2*a,q-(a+c),c-a]', '',
             'def siblingPacking (q a c : Nat) (ts : List IndexTriple) : Prop :=',
             '  0<a ∧ a<c ∧ 2*(a+c)<q ∧ (siblingUsed q a c).Nodup ∧',
             '  ts.length=(q/2-6)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧',
             '  ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p,',
             '    x∉siblingUsed q a c ∧ q-x∉siblingUsed q a c','',
             'set_option maxRecDepth 10000 in',
             'theorem sibling_small {q : Nat} (lo : 13≤q) (hi : q<133) (odd : q%2=1) :',
             '    ∃ a c ts, siblingPacking q a c ts := by']
    for q in range(13,133,2):
        a,c,ts=certificate(q)
        terms=','.join('('+','.join(map(str,t))+')' for t in ts)
        lines.extend([f'  by_cases e : q={q}',
                      f'  · subst q; exact ⟨{a},{c},[{terms}],by unfold siblingPacking; decide +kernel⟩'])
    lines.extend(['  omega','','end AntimagicTrees',''])
    (root/'lean/AntimagicTrees/ThreeSiblingSupply.lean').write_text('\n'.join(lines))
