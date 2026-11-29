"""Produce a finite inverse to a permutation-invariant statistic on the catalog.

A hash collision only creates a larger bucket. For the ambiguous buckets here,
marking each possible row in turn distinguishes the remaining representatives.
Lean verifies both invariance and every proposed identification.
"""
import argparse
from collections import defaultdict
from pathlib import Path


def mix(x):
    mask = (1<<64)-1
    x = ((x^(x>>30))*0xbf58476d1ce4e5b9) & mask
    x = ((x^(x>>27))*0x94d049bb133111eb) & mask
    return x^(x>>31)


def signature(board, anchor=None):
    rows, cols = range(6), range(4)
    blocks = [[[j for j in rows if board[i][p]==board[j][p]] for p in cols] for i in rows]
    columns = [sum(8**len(blocks[i][p]) for i in rows) for p in cols]
    colors = [sum(mix(columns[p]*16+len(blocks[i][p])) for p in cols) + int(i==anchor)
              for i in rows]
    for _ in range(2):
        groups = [[sum(mix(colors[j]) for j in blocks[i][p]) for p in cols] for i in rows]
        columns = [sum(mix(groups[i][p]) for i in rows) for p in cols]
        colors = [sum(mix(mix(columns[p])+groups[i][p]) for p in cols) for i in rows]
    return mix(sum(mix(c) for c in colors))


def tree(entries, tag):
    if len(entries)==1:
        return entries[0][1]
    mid = len(entries)//2
    return f'(.{tag} {entries[mid][0]} {tree(entries[:mid],tag)} {tree(entries[mid:],tag)})'


def generate(roots, destination):
    destination.mkdir(parents=True,exist_ok=True)
    boards=[]
    for record in roots.open():
        s=record[:36]
        boards.append([s[6*j:6*j+4] for j in range(6)])
    buckets=defaultdict(list)
    for i,b in enumerate(boards):
        buckets[signature(b)].append(i)
    base=[]
    for key,ids in sorted(buckets.items()):
        if len(ids)==1:
            base.append((key,f'(.index {ids[0]})'))
        else:
            extra=[(sum(signature(boards[i],j) for j in range(6)), f'(.index {i})') for i in ids]
            if len({k for k,_ in extra})!=len(extra):
                raise ValueError(f'indistinguishable orbit ids: {ids}')
            base.append((key,tree(sorted(extra),'byMarked')))
    ns='namespace RyserConjecture.Replay.OrbitInvariant'
    end='end RyserConjecture.Replay.OrbitInvariant'
    data=['import RyserConjecture.OrbitInvariant',ns,'set_option maxRecDepth 100000',
          'inductive Classifier where\n  | index (i : Nat)\n  | byBase (cut : Nat) (low high : Classifier)\n  | byMarked (cut : Nat) (low high : Classifier)',
          '''def Classifier.lookup (a b : Nat) : Classifier → Nat
  | .index i => i
  | .byBase cut low high => if a < cut then low.lookup a b else high.lookup a b
  | .byMarked cut low high => if b < cut then low.lookup a b else high.lookup a b''',
          'private def classifier : Classifier := '+tree(base,'byBase'),
          'def identify (A : Board) := classifier.lookup (unmarked A) (marked A)',
          '''theorem identify_eq (T : Action A B) : identify A = identify B := by
  obtain ⟨ha,hb⟩ := signatures_eq T
  simp only [identify,ha,hb]''',end]
    (destination/'Data.lean').write_text('\n\n'.join(data)+'\n')
    shards=[]
    for a in range(0,len(boards),256):
        b=min(len(boards),a+256);name=f'Group{a}';shards.append((name,a,b))
        chk='(fun j => identify (orbitBoard6 j) == j)'
        ls=['import RyserConjecture.OrbitDistinct.Data',ns,'set_option maxHeartbeats 0','set_option maxRecDepth 100000']
        for i in range(a,b,16):
            ls.append(f'private theorem verify{i} : ((List.range {min(16,b-i)}).all fun t => {chk} ({i}+t)) = true := by decide +kernel')
        st=f'theorem ids{a} (j : Nat) (lo : {a} ≤ j) (hi : j < {b}) : identify (orbitBoard6 j) = j := by\n  apply beq_iff_eq.mp\n'
        for i in range(a,b,16):
            if i+16<b:
                st+=f'  by_cases h{i} : j < {i+16}\n  · exact orbitInterval (p := {chk}) verify{i} (by omega) (by omega)\n'
            else:st+=f'  exact orbitInterval (p := {chk}) verify{i} (by omega) (by omega)'
        (destination/f'{name}.lean').write_text('\n\n'.join(ls+[st,end])+'\n')
    content=['\n'.join(f'import RyserConjecture.OrbitDistinct.{n}' for n,_,_ in shards),ns]
    st='theorem representative_id (i : Nat) (h : i < 5919) : identify (orbitBoard6 i) = i := by\n'
    for name,a,b in shards:
        if b<len(boards):
            st+=f'  by_cases h{a} : i < {b}\n  · exact ids{a} i (by omega) h{a}\n'
        else:st+=f'  exact ids{a} i (by omega) h'
    content.append(st)
    content+=['''theorem representatives_distinct {i j : Nat} (hi : i < 5919) (hj : j < 5919)
    (T : Action (orbitBoard6 i) (orbitBoard6 j)) : i = j :=
  (representative_id i hi).symm.trans ((identify_eq T).trans (representative_id j hj))''',end]
    (destination/'Theorem.lean').write_text('\n\n'.join(content)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('roots',type=Path);p.add_argument('destination',type=Path)
    a=p.parse_args();generate(a.roots,a.destination)
