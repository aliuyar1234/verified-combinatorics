"""Three-tree lookahead for all diameter-four pairs at orders 15 and 13."""

import ctypes
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory

from coverage15 import coverage
from order15 import array, join, module, moves_text
from search_order15 import Matcher, pack, prior_hosts
from tree_catalogue import catalogue, edges, half, mask


def distances(t, source):
    levels = {source: 0}
    queue = [source]
    for x in queue:
        for y in range(len(t)):
            if t[x] >> y & 1 and y not in levels:
                queue.append(y)
                levels[y] = levels[x] + 1
    return levels


def far(t):
    first = distances(t, 0)
    x = max(first, key=first.get)
    levels = distances(t, x)
    y = max(levels, key=levels.get)
    if levels[y] <= 4:
        return 0
    return pack([y, x] + [min(5, levels[i]) for i in range(len(t))])


def gates(trees):
    ids = {}
    for k in [13, 15]:
        vals = [far(t) for t in trees[k]]
        ids[k] = [i for i, v in enumerate(vals) if not v]
        header = f"DiamIds{k}"
        module(header, ["DiamCheck"], f"def diamIds{k} : List Nat := {ids[k]}\n")
        parts = []
        names = []
        for lo in range(0, len(vals), 128):
            chunks = []
            body = ""
            for start in range(lo, min(lo + 128, len(vals)), 8):
                ws = vals[start : start + 8]
                fn = f"diam{k}at{start}"
                body += f"private def dist{k}_{start} : Array Nat := {array(map(str, ws))}\n"
                body += f"private theorem {fn} : Segment (DiamGate {k} diamIds{k}) {start} {len(ws)} := diamGateBlock _ dist{k}_{start} (by decide +kernel)\n"
                chunks.append((len(ws), fn))
            n, pr = join(chunks)
            fn = f"diam{k}from{lo}"
            body += (
                f"theorem {fn} : Segment (DiamGate {k} diamIds{k}) {lo} {n} := {pr}\n"
            )
            name = f"DiamGate{k}At{lo}"
            module(name, [header] if len(names) < 4 else [names[-4]], body)
            names.append(name)
            parts.append((n, fn))
        body = f"theorem diamGate{k} (i : Fin (trees15 {k}).size) : DiamGate {k} diamIds{k} i := by\n  have h : Segment (DiamGate {k} diamIds{k}) 0 (trees15 {k}).size := {join(parts)[1]}\n  simpa only [Nat.zero_add] using h i\n"
        module(f"DiamGate{k}", names, body)
    return ids


def find_patches(trees, ids, mat):
    old = prior_hosts()
    small = prior_hosts(9)
    full = (1 << 235) - 1
    pool = sorted(range(len(old)), key=lambda j: -(old[j][1] or full).bit_count())
    baseline = coverage()
    pairs = [(i, j) for i in ids[15] for j in ids[13] if not baseline[i] >> j & 1]
    A, L = ctypes.c_uint * 15, ctypes.c_int * 15
    H = A(*half(15))

    def solve(pair):
        i, j = pair
        rem = full
        hits = []
        t, s = A(*trees[15][i]), A(*trees[13][j])

        def try_host(idx, budget):
            f, g, h = L(), L(), L()
            if mat.lib.three_piece(15, H, t, s, A(*old[idx][0]), f, g, h, budget):
                return idx, tuple(f), tuple(g[:13]), tuple(h[: len(old[idx][0])])

        for options, budgets in [
            ([0], [32, 256, 2048, 16000]),
            (pool[:120], [128, 2048, 20000]),
            (pool, [128, 2048, 10000]),
        ]:
            for budget in budgets:
                for idx in options:
                    bits = old[idx][1] or full
                    if rem & bits and (hit := try_host(idx, budget)):
                        hits.append(hit)
                        rem &= ~bits
                        if not rem:
                            return pair, hits, {}
        promoted = {}
        available = list(hits)
        for q in range(235):
            if not rem >> q & 1:
                continue

            def expand(idx):
                r = old[idx][0]
                opts = [h for h, (g, _) in enumerate(small) if len(g) <= len(r)]
                row = mat.batch(r, [trees[11][q]], [small[h][0] for h in opts])[0]
                todo = (1 << 47) - 1
                ans = []
                for h, w in sorted(
                    zip(opts, row),
                    key=lambda hw: -(small[hw[0]][1] or (1 << 47) - 1).bit_count(),
                ):
                    bits = small[h][1] or (1 << 47) - 1
                    if w[0] and bits & todo:
                        todo &= ~bits
                        ans.append((h, *w))
                return None if todo else ans

            for hit in available:
                proof = expand(hit[0])
                if proof:
                    promoted[q] = hit, proof
                    break
            else:
                for idx in pool:
                    proof = expand(idx)
                    if not proof:
                        continue
                    hit = try_host(idx, 256) or try_host(idx, 2000)
                    if hit:
                        promoted[q] = hit, proof
                        available.append(hit)
                        break
                else:
                    raise ValueError(("uncovered triple", i, j, q))
        return pair, hits, promoted

    with ThreadPoolExecutor(8) as workers:
        return list(workers.map(solve, pairs)), old, small


def emit(trees, ids, results, old, small):
    extras = {}
    for _, _, promoted in results:
        for q, (hit, proof) in promoted.items():
            extras.setdefault(hit[0], {})[q] = proof
    ix = {h: i for i, h in enumerate(extras)}
    data = [
        f"⟨{len(old[h][0])},{mask(old[h][0])},{sum(1 << q for q in rows)}⟩"
        for h, rows in extras.items()
    ]
    body = f"def extra11 : Hosts := ⟨{len(extras)},fun i => ({array(data)} : Array Host)[i]!⟩\n"
    parts = []
    small_graphs = [g for g, _ in small]
    for h, rows in extras.items():
        items = []
        for q, proof in sorted(rows.items()):
            moves = moves_text(trees[11][q], proof, small_graphs)
            row = (
                ".single " + moves[0]
                if len(moves) == 1
                else ".cover [" + ",".join(moves) + "]"
            )
            items.append(f"⟨{q},{row}⟩")
        tag = ix[h]
        body += f"private def promoted{tag} : List Item := [{','.join(items)}]\n"
        fn = f"extraAt{tag}"
        body += f"private theorem {fn} {{T : Family 15}} (I : Input T trees15) : Segment (fun j => Allowed (extra11.get j) (I.id 11) → Can I 11 (extra11.get j)) {tag} 1 := stateInterval I (by decide) extra11 hosts9 {tag} 1 #[promoted{tag}] (by decide +kernel) (lower9 I)\n"
        parts.append((1, f"({fn} I)"))
    body += """
def deepHosts : Hosts := ⟨hosts11.size+extra11.size,fun i =>
  if i<hosts11.size then hosts11.get i else extra11.get (i-hosts11.size)⟩
theorem deepChildren {T : Family 15} (I : Input T trees15) (j : Fin deepHosts.size) :
    Allowed (deepHosts.get j) (I.id 11) → Can I 11 (deepHosts.get j) := by
  by_cases h : j.val<hosts11.size
  · simpa [deepHosts,h] using lower11 I ⟨j.val,h⟩
  · have rows : Segment (fun j => Allowed (extra11.get j) (I.id 11) → Can I 11 (extra11.get j)) 0 extra11.size := PROOF
    have le : j.val<hosts11.size+extra11.size := j.isLt
    simpa only [Nat.zero_add,deepHosts,ite_eq_right h] using rows ⟨j.val-hosts11.size,by omega⟩

abbrev DiamCase (i : Nat) := ∀ {T : Family 15} (I : Input T trees15),
  (I.id 15).val=i → (I.id 13).val ∈ diamIds13 → PacksIntoKn T
""".replace("PROOF", join(parts)[1])
    module("DeepHosts", ["Deep15", "DiamIds13"], body)
    patches = {}
    total = 0
    for pair, hits, promoted in results:
        branches = {hit: hit[0] for hit in hits}
        additions = {(hit, len(old) + ix[hit[0]]) for hit, _ in promoted.values()}
        i, j = pair
        ws = []
        for hit, child in [*branches.items(), *sorted(additions)]:
            idx, f, g, b = hit
            rest = list(half(15))
            for x, y in edges(trees[15][i]):
                u, v = f[x], f[y]
                rest[u] ^= 1 << v
                rest[v] ^= 1 << u
            up = moves_text(trees[15][i], [(0, pack(f), pack(range(15)))], [rest])[0]
            down = moves_text(trees[13][j], [(0, pack(g), pack(b))], [old[idx][0]])[0]
            down = down.replace("⟨0,", f"⟨{child},", 1)
            ws.append(f"⟨{mask(rest)},{up},{down}⟩")
        patches[pair] = "[" + ",".join(ws) + "]"
        total += len(ws)
    modules = []
    rows = []
    for offset, i in enumerate(ids[15]):
        if offset % 4 == 0:
            body = ""
        data = array(patches.get((i, j), "[]") for j in ids[13])
        body += f"private def patch{i} (j : Nat) : List TwoMoves := ({data} : Array (List TwoMoves))[diamIds13.idxOf j]!\n"
        fn = f"diamCase{i}"
        body += f"theorem {fn} : DiamCase {i} := by\n  intro T I eq mem\n  have checked : diamIds13.all (fun j => patchTest deepHosts {i} j (patch{i} j))=true := by decide +kernel\n  apply patchSound I deepHosts (patch{i} (I.id 13)) _ (deepChildren I)\n  rw [eq]; exact List.all_eq_true.mp checked _ mem\n"
        rows.append((1, f"(oneSegment {fn})"))
        if offset % 4 == 3 or offset + 1 == len(ids[15]):
            name = f"DiamPatchAt{offset}"
            module(
                name,
                ["DeepHosts", "DeepPatch"] if len(modules) < 4 else [modules[-4]],
                body,
            )
            modules.append(name)
    body = f"""theorem diamIdsPack {{T : Family 15}} (I : Input T trees15)
    (ma : (I.id 15).val ∈ diamIds15) (mb : (I.id 13).val ∈ diamIds13) : PacksIntoKn T := by
  have rows : Segment (fun i => DiamCase diamIds15[i]!) 0 {len(ids[15])} := {join(rows)[1]}
  let idx := diamIds15.idxOf (I.id 15).val
  have bound : idx<diamIds15.length := List.idxOf_lt_length_of_mem ma
  have eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem ma)
  have lookup : (I.id 15).val=diamIds15[0+idx]! := by
    rw [Nat.zero_add,getElem!_pos diamIds15 idx bound]
    exact eq.symm
  exact rows ⟨idx,bound⟩ I lookup mb

theorem diameterFourPair {{T : Family 15}} (ht : ∀ i, (T i).IsTree)
    (a : (T 14).DiamAtMost 4) (b : (T 12).DiamAtMost 4) : PacksIntoKn T := by
  obtain ⟨I⟩ := input15 ht
  have ma := diamId (I.id 15) (I.copy 14) a (diamGate15 _)
  have mb := diamId (I.id 13) (I.copy 12) b (diamGate13 _)
  exact diamIdsPack I ma mb
"""
    module("DiameterFour15", [*modules, "DiamGate13", "DiamGate15", "Input15"], body)
    print(
        "pairs",
        len(ids[15]) * len(ids[13]),
        "patches",
        len(patches),
        "two-step witnesses",
        total,
        "additional level-11 hosts",
        len(extras),
        "promoted rows",
        sum(map(len, extras.values())),
        flush=True,
    )


if __name__ == "__main__":
    ts, _ = catalogue(15)
    ids = gates(ts)
    with TemporaryDirectory() as directory:
        emit(ts, ids, *find_patches(ts, ids, Matcher(directory, 12)))
