"""Generate the finite row-prefix classification checks from explicit orbit maps."""
import argparse
from pathlib import Path


def table(words):
    if len(words) == 1:
        return f'(.leaf 0x{words[0]:x})'
    return '(.fork ' + table(words[::2]) + ' ' + table(words[1::2]) + ')'


def write(dst, name, lines):
    (dst / f'{name}.lean').write_text('\n\n'.join(lines + ['end RyserConjecture.Replay']) + '\n')


def board_word(digits):
    return sum(int(x) << (3 * i) for i, x in enumerate(digits))


def generate(dag, roots, dst):
    dst.mkdir(parents=True, exist_ok=True)
    boards = [[] for _ in range(7)]
    routes = [[] for _ in range(6)]
    for line in dag.read_text().splitlines():
        digits, data = line.split(':')
        d = len(digits) // 4
        boards[d].append(board_word(digits))
        value = 0
        for step in reversed(data.split()):
            index, maps = step.split(',')
            order = board_word(maps[:6]) + sum(int(x) << (18 + 2*i) for i, x in enumerate(maps[6:]))
            value = (value << 39) | (order << 13) | int(index)
        routes[d].append(value)
    for line in roots.open():
        digits = line.split(' ', 1)[0]
        boards[6].append(board_word(''.join(digits[6*i:6*i+4] for i in range(6))))
    ns = 'namespace RyserConjecture.Replay'
    opts = ['set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
    data = ['import RyserConjecture.OrbitReplay', ns] + opts
    for i, bs in enumerate(boards):
        data += [f'private def keys{i} : SeedTable := '+table(bs),
                 f'def orbitBoard{i} (j : Nat) := unpackSeed {i} (keys{i}.read j)']
        if i < 6:
            data += [f'private def moves{i} : SeedTable := '+table(routes[i]),
                     f'def orbitMove{i} (i : Nat) := moves{i}.read i']
    data += ['''theorem orbitInterval {p : Nat → Bool} {start size i : Nat}
    (h : ((List.range size).all fun j => p (start+j)) = true)
    (lo : start ≤ i) (hi : i < start+size) : p i = true := by
  have q := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  simpa [show start+(i-start) = i by omega] using q''']
    write(dst, 'Data', data)
    shardnames = []
    for d in range(6):
        n, m = len(boards[d]), len(boards[d+1])
        expr = f'(fun j => orbitStep (orbitBoard{d} j) orbitBoard{d+1} {m} (orbitMove{d} j))'
        sizes = 32 if d >= 5 else 64
        for start in range(0, n, sizes):
            end = min(n, start+sizes)
            name = f'Layer{d}Group{start}'
            shardnames.append((name,d,start,end))
            code = ['import RyserConjecture.Orbit.Data', ns]+opts
            for a in range(start, end, 4):
                count = min(4, end-a)
                code.append(f'private theorem block{a} : ((List.range {count}).all fun j => {expr} ({a}+j)) = true := by decide +kernel')
            stmt = f'theorem checked{name} (j : Nat) (lo : {start} ≤ j) (hi : j < {end}) : {expr} j = true := by\n'
            for a in range(start,end,4):
                count = min(4, end-a)
                if a+count < end:
                    stmt += f'  by_cases b{a} : j < {a+count}\n  · exact orbitInterval (p := {expr}) block{a} (by omega) (by omega)\n'
                else:
                    stmt += f'  exact orbitInterval (p := {expr}) block{a} (by omega) (by omega)'
            write(dst, name, code+[stmt])
    code = ['\n'.join(f'import RyserConjecture.Orbit.{g}' for g, *_ in shardnames), ns]+opts
    for d in range(6):
        n,m=len(boards[d]),len(boards[d+1])
        stmt = f'theorem layer{d}_checked (j : Nat) (hj : j < {n}) : orbitStep (orbitBoard{d} j) orbitBoard{d+1} {m} (orbitMove{d} j) = true := by\n'
        for g,_,a,b in (x for x in shardnames if x[1]==d):
            if b<n:
                stmt+=f'  by_cases h{a} : j < {b}\n  · exact checked{g} j (by omega) h{a}\n'
            else:stmt+=f'  exact checked{g} j (by omega) hj'
        code.append(stmt)
        stmt = f'private theorem step{d} (j : Nat) (hj : j < {n}) (S : PartialSeed k (orbitBoard{d} j)) : ∃ i < {m}, Nonempty (PartialSeed k (orbitBoard{d+1} i)) :=\n  orbitStep_sound S (layer{d}_checked j hj)'
        code.append(stmt)
    stmt='''theorem projectedSeedClassification (M : Model 6 k []) :
    ∃ i < 5919, Nonempty (Model 6 k (finishedBoard (orbitBoard6 i))) := by
  obtain ⟨s0⟩ := partialSeed_empty M
  obtain ⟨j1,h1,⟨s1⟩⟩ := step0 0 (by decide) s0'''
    for d in range(1,6):stmt+=f'\n  obtain ⟨j{d+1},h{d+1},⟨s{d+1}⟩⟩ := step{d} j{d} h{d} s{d}'
    stmt+='\n  exact ⟨_,h6,partialSeed_complete s6 (by simp [orbitBoard6,unpackSeed])⟩'
    write(dst,'Classification',code+[stmt])


if __name__=='__main__':
    p=argparse.ArgumentParser()
    for field in ('dag','roots','dst'):p.add_argument(field,type=Path)
    a=p.parse_args()
    generate(a.dag,a.roots,a.dst)
