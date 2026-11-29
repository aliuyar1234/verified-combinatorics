"""Emit a finite graph certificate and its reduction to integer square sums."""
import itertools as it
import json
import sys
from collections import deque
from pathlib import Path
from ch_check import compile_blocks, digits, encode, flag, pairs, tuplescore

root = Path(__file__).resolve().parents[1] / 'lean/CaccettaHaggkvist'
cert = json.loads((root.parents[1]/'experiments/ind3419.json').read_text())
ns = 'CaccettaHaggkvist.FlagCertificate'
trits = ['.z','.f','.b']
vertices = 'abcde'
edges = [vertices[i]+vertices[j] for i,j in pairs(5)]
args = ' '.join(edges)
q = cert['q']
p = cert['p']


def write(name, imports, lines):
    (root/(name+'.lean')).write_text('\n'.join('import CaccettaHaggkvist.'+i for i in imports)+
        '\n\nnamespace '+ns+'\nopen Density\nset_option maxRecDepth 20000\n'+
        '\n'.join(lines)+'\nend '+ns+'\n')


def construct(v, operation):
    return '⟨'+', '.join(operation(v[i],v[j]) for i,j in pairs(5))+'⟩'


def getedge(i,j):
    if i<j: return 'g.'+vertices[i]+vertices[j]
    return '(g.'+vertices[j]+vertices[i]+').rev'


def rotate(j):
    vs = list(range(5))
    vs[j],vs[j+1]=vs[j+1],vs[j]
    return vs


def graph_interface():
    src=['''
inductive E where | z | f | b deriving DecidableEq, Repr

def E.rev : E → E | .z => .z | .f => .b | .b => .f

def rel {n} (G : OrientedGraph n) (x y : Fin n) : E :=
  if G.arc x y then .f else if G.arc y x then .b else .z

theorem rel_rev {n} (G : OrientedGraph n) (x y : Fin n) : (rel G x y).rev = rel G y x := by
  cases h : G.arc x y <;> cases k : G.arc y x <;> try rfl
  all_goals simp_all [rel, E.rev, G.asymm]

structure G5 where''', *['  '+e+' : E' for e in edges],
    'def sample {n} (G : OrientedGraph n) (a b c d e : Fin n) : G5 :=',
    '  '+construct(vertices,lambda i,j:f'rel G {i} {j}'),
    '''theorem rel_f {n} (G : OrientedGraph n) (x y : Fin n) : rel G x y = .f ↔ G.arc x y = true := by
  cases h : G.arc x y <;> cases k : G.arc y x <;> simp [rel, h, k]

def cycle3 (x y z : E) : Bool :=
  (x == .f && y == .f && z == .b) || (x == .b && y == .b && z == .f)

theorem noCycle {n} (G : OrientedGraph n) (h : ¬G.HasDirectedTriangle) (x y z : Fin n) :
    cycle3 (rel G x y) (rel G y z) (rel G x z) = false := by
  have hf : ∀ u v, rel G u v = .f → G.arc u v = true := by
    intro u v; cases h₁ : G.arc u v <;> cases h₂ : G.arc v u <;> simp [rel, h₁, h₂]
  have hb : ∀ u v, rel G u v = .b → G.arc v u = true := by
    intro u v; cases h₁ : G.arc u v <;> cases h₂ : G.arc v u <;> simp [rel, h₁, h₂]
  cases h₁ : rel G x y <;> cases h₂ : rel G y z <;> cases h₃ : rel G x z <;> try rfl
  · exact False.elim (h ⟨x,y,z,hf _ _ h₁,hf _ _ h₂,hb _ _ h₃⟩)
  · exact False.elim (h ⟨z,y,x,hb _ _ h₂,hb _ _ h₁,hf _ _ h₃⟩)
''','def bad (g : G5) : Bool :=\n  '+' ||\n  '.join(
        f'cycle3 g.{i}{j} g.{j}{k} g.{i}{k}' for i,j,k in it.combinations(vertices,3)),
    'theorem bad_sample {n} (G : OrientedGraph n) (h : ¬G.HasDirectedTriangle) (a b c d e : Fin n) :\n    bad (sample G a b c d e) = false := by simp [bad, sample, noCycle G h]']
    for j in range(4):
        initial=' '.join(vertices[i] for i in rotate(j))
        src += [f'def swap{j} (g : G5) : G5 := '+construct(rotate(j),getedge),
            f'theorem sample_swap{j} {{n}} (G : OrientedGraph n) (a b c d e : Fin n) :\n    swap{j} (sample G a b c d e) = sample G {initial} := by simp [swap{j}, sample, rel_rev]',
            f'theorem exchange{j} (l : List α) (f : Five α) :\n    total l (fun a b c d e => f {initial}) = total l f := by',
            '  unfold total']
        for i in range(j):
            src+=['  congr 1; funext '+vertices[i]]
        src+=['  apply s_comm']
    write('FlagGraphs',['BlowupDensity'],src)


# Each leaf is a total function of the edge trits in little-endian order.
# Share identical tails. Numeric identifiers avoid large pattern-match recursors.
def trie_defs(name, depth, values, typ):
    nodes={}
    src=[]
    def node(prefix, depth_left):
        if depth_left==0:
            return str(values.get(prefix,0))
        kids=tuple(node(prefix + t * 3**(depth-depth_left),depth_left-1) for t in range(3))
        key=(depth_left,kids)
        if key in nodes:
            return nodes[key]
        ident = f'{name}_{len(nodes)}'
        nodes[key]=ident
        if depth_left==1:
            bodies = ['('+x+')' for x in kids]
        else:
            bodies = list(kids)
        src.append('def '+ident+' : '+'E → '*depth_left+typ+'\n'+
                   '\n'.join('  | '+t+' => '+b for t,b in zip(trits,bodies)))
        return ident
    top=node(0,depth)
    src.append('abbrev '+name+' := '+top)
    return src


def data():
    src=[]
    positive=[]
    terms=[]
    imports=[]
    for bidx,b in enumerate(cert['blocks']):
        if b['kind']!='square': continue
        src=[]
        r=b['roots']; m=(5-r)//2; k=r+m
        index={f:i+1 for i,f in enumerate(b['labels'])}
        name=f'idx{bidx}'
        values={x:index.get(flag(x,k,r),0) for x in range(3**len(pairs(k)))}
        dim=len(index)+1
        src+=trie_defs(name,len(pairs(k)),values,f'Fin {dim}')
        rows=',\n  '.join('#[0, '+', '.join(map(str,row))+']' for row in b['rows'])
        src.append(f'def rows{bidx} : List (Array Int) := [\n  '+rows+']')
        left=vertices[:k]; right=vertices[:r]+vertices[k:k+m]
        def idx(v):
            return name+' '+' '.join('g.'+v[i]+v[j] for i,j in pairs(k))
        term=f's rows{bidx} (fun row => row[({idx(left)}).val]?.getD 0 * row[({idx(right)}).val]?.getD 0)'
        src.append(f'def gram{bidx} (g : G5) : Int := '+term)
        cols=[[0,*row] for row in b['rows']]
        mat=',\n  '.join('#['+', '.join(str(sum(t[i]*t[j] for t in cols)) for j in range(dim))+']' for i in range(dim))
        src+=[f'def mat{bidx} : Array (Array Int) := #[\n  '+mat+']',
              f'def fast{bidx} (i j : Fin {dim}) : Int := ((mat{bidx}[i.val]?.getD #[])[j.val]?).getD 0',
              f'set_option maxHeartbeats 0 in\ntheorem dot{bidx} : ∀ i j : Fin {dim}, fast{bidx} i j = s rows{bidx} (fun row => row[i.val]?.getD 0 * row[j.val]?.getD 0) := by decide',
              f'def block{bidx} (g : G5) := fast{bidx} ({idx(left)}) ({idx(right)})',
              f'theorem blockGram{bidx} (g : G5) : block{bidx} g = gram{bidx} g := dot{bidx} _ _']
        module=f'FlagBlock{bidx}'
        write(module,['FlagGraphs'],src)
        imports.append(module)
        terms.append(f'block{bidx} g')
        # Fix the shape of f explicitly (Lean cannot infer projections under s).
        indices=' '.join(f'(rel G {left[i]} {left[j]})' for i,j in pairs(k))
        positive += [f'  have h{bidx} : 0 ≤ total l (fun a b c d e => gram{bidx} (sample G a b c d e)) := by',
            f'    apply total_rows l rows{bidx}; intro row',
            f'    exact total_sq{r} l (fun {" ".join(left)} => row[({name} {indices}).val]?.getD 0)']
    src=[]
    b=next(b for b in cert['blocks'] if b['kind']=='degree')
    vals={x:b['weights'].get(str(flag(x,4,1)),0) for x in range(3**6)}
    src+=trie_defs('weight',6,vals,'Nat')
    wargs=' '.join('g.'+vertices[i]+vertices[j] for i,j in pairs(4))
    from induction_codegen import induction_terms
    ind_src, ind_terms, ind_pos = induction_terms(cert,trie_defs)
    src+=ind_src
    extra=''.join(' + '+t for t in ind_terms)
    src+=[f'def degree (g : G5) : Int := (weight {wargs} : Int) * ({q} * (if g.ae = .f then 1 else 0) + (-{p}))',
          'def raw (g : G5) : Int := '+str(q)+' * ('+' + '.join(terms)+') + degree g'+extra,
          f'theorem raw_nonneg {{n}} (G : OrientedGraph n) (h : G.MinOutDegRatio {p} {q}) (hfree : ¬G.HasDirectedTriangle)\n    (ih : ∀ k, k < n → 0 < k → ∀ H : OrientedGraph k, H.MinOutDegRatio {p} {q} → H.HasDirectedTriangle) :\n    0 ≤ total (List.finRange n) (fun a b c d e => raw (sample G a b c d e)) := by',
          '  let l := List.finRange n',*positive,
          '  have hd : 0 ≤ total l (fun a b c d e => degree (sample G a b c d e)) := by',
          f'    have hh := total_degree G {p} {q} h (fun a b c d => weight '+
              ' '.join(f'(rel G {vertices[i]} {vertices[j]})' for i,j in pairs(4))+')',
          '    apply Int.le_trans hh; apply Int.le_of_eq; congr 1; funext a b c d e',
          '    cases he : G.arc a e <;> simp [degree, sample, rel_f, he]',
          *ind_pos, '  change 0 ≤ total l _','  simp only [raw, '+', '.join(f'blockGram{i}' for i,b in enumerate(cert['blocks']) if b['kind']=="square")+', total_add, total_mul]','  omega']
    write('FlagData',['Neighborhood',*imports],src)


def flows():
    blocks=compile_blocks(cert)
    seen=set(); pot=[{} for _ in range(4)]
    for code in range(3**10):
        if code in seen: continue
        a=digits(code,5)
        if any(a[i][j]==a[j][k]==a[k][i]==1 for i,j,k in it.permutations(range(5),3)): continue
        tree=[]; sub={}; queue=deque([code]); seen.add(code)
        while queue:
            x=queue.popleft(); a=digits(x,5)
            sub[x]=tuplescore(a,cert,blocks)+1
            for j in range(4):
                y=encode(a,rotate(j))
                if y not in seen:
                    queue.append(y); seen.add(y); tree.append((x,y,j))
        for x,y,j in reversed(tree):
            pot[j][y]=-sub[y]; sub[x]+=sub[y]
        assert sub[code]<=0
    src=["def pick (e : E) (x y z : α) : α := match e with | .z => x | .f => y | .b => z",
         "def E.digit : E → Nat | .z => 0 | .f => 1 | .b => 2",
         "def unpack (width offset packed : Nat) : Int :=\n  let u := (packed >>> (width*offset)) % (2^width)\n  if u%2=0 then (u/2 : Nat) else -((u/2 : Nat) : Int) - 1"]
    for j,values in enumerate(pot):
        width=max((2*abs(v)+1).bit_length() for v in values.values())
        packed={}
        for i,v in values.items():
            low,high = i%729,i//729
            packed[low]=packed.get(low,0) + ((2*v if v>=0 else -2*v-1) << (width*high))
        def select(prefix,level,end,leaf):
            if level==end: return leaf(prefix)
            vals=[select(prefix+t*3**level,level+1,end,leaf) for t in range(3)]
            if len(set(vals))==1: return vals[0]
            return '(pick g.'+edges[level]+' '+' '.join(vals)+')'
        chunks={}
        for prefix in range(27):
            name=f'pack{j}_{prefix}'
            tree=select(prefix,3,6,lambda i: str(packed.get(i,0)))
            src.append(f'def {name} (g : G5) : Nat := '+tree)
            chunks[prefix]=f'({name} g)'
        chunks_expr=select(0,0,3,chunks.__getitem__)
        offset=' + '.join(f'{3**k}*g.{e}.digit' for k,e in enumerate(edges[6:]))
        src.append(f'def flow{j} (g : G5) := unpack {width} ({offset}) {chunks_expr}')
    src+=['def adjusted (g : G5) : Int := raw g '+' '.join(f'+ flow{j} g + -flow{j} (swap{j} g)' for j in range(4))]
    write('FlagFlow',['FlagData'],src)


def verification():
    src=['def every (f : E → Bool) := f .z && f .f && f .b',
         'theorem every_spec (f : E → Bool) (h : every f = true) (e : E) : f e = true := by\n  cases e <;> simp_all [every]']
    for k in reversed(range(5,11)):
        prefix=' '.join(edges[:k])
        expr='bad ⟨'+', '.join(edges)+'⟩ || decide (adjusted ⟨'+', '.join(edges)+'⟩ < 0)' if k==10 else f'every fun {edges[k]} => check{k+1} {prefix} {edges[k]}'
        src.append(f'def check{k} ({prefix} : E) : Bool := '+expr)
    write('FlagCheckDefs',['FlagFlow'],src)
    imports=[]
    for i,first in enumerate(it.product(trits,repeat=3)):
        src=['set_option maxHeartbeats 0']
        for j,last in enumerate(it.product(trits,repeat=2)):
            src.append(f'theorem checked{i}_{j} : check5 '+ ' '.join((*first,*last))+' = true := by rfl')
        src.append(f'theorem checked{i} (x y : E) : check5 '+' '.join(first)+' x y = true := by\n  cases x <;> cases y')
        src+=['  · exact checked'+f'{i}_{j}' for j in range(9)]
        module=f'FlagCheck{i}'
        write(module,['FlagCheckDefs'],src)
        imports.append(module)
    src=['theorem all5 ('+' '.join(edges[:5])+' : E) : check5 '+' '.join(edges[:5])+' = true := by\n  cases ab <;> cases ac <;> cases ad']
    src+=['  · apply checked'+str(i) for i in range(27)]
    src+=['theorem adjusted_lt (g : G5) (h : bad g = false) : adjusted g < 0 := by',
          '  cases g with | mk '+args+' =>',
          '    have h5 := all5 '+' '.join(edges[:5])]
    for k in range(5,10):
        src.append(f'    have h{k+1} := every_spec _ h{k} {edges[k]}')
    src+=['    simpa only [check10, h, Bool.false_or, decide_eq_true_eq] using h10']
    write('FlagCheck',imports,src)

if __name__ == '__main__':
    targets = dict(interface=graph_interface, data=data, flows=flows, verify=verification)
    for target in sys.argv[1:] or targets:
        targets[target]()
