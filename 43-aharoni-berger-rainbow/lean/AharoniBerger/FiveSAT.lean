import AharoniBerger.FiveModel
import AharoniBerger.TreeSAT

namespace AharoniBerger.FiveModel
open Lean Meta Elab Tactic

private theorem biRow {a : Rel s t} (h : Bi a) (i j k) (hn : j ≠ k) :
    a i j → a i k → False := fun x y => h.1 i j k hn ⟨x,y⟩
private theorem biCol {a : Rel s t} (h : Bi a) (i j k) (hn : j ≠ k) :
    a j i → a k i → False := fun x y => h.2 i j k hn ⟨x,y⟩
private theorem tri₀ {a : Rel s t} {b : Rel s w} {c : Rel t w} (h : Tri a b c) (i j k) :
    a i j → c j k → ¬(b i k = true) → False :=
  fun h₁ h₂ h₃ => h₃ (((h i j k).1 h₁).trans h₂)
private theorem tri₁ {a : Rel s t} {b : Rel s w} {c : Rel t w} (h : Tri a b c) (i j k) :
    a i j → b i k → ¬(c j k = true) → False :=
  fun h₁ h₂ h₃ => h₃ (((h i j k).1 h₁).symm.trans h₂)
private theorem tri₂ {a : Rel s t} {b : Rel s w} {c : Rel t w} (h : Tri a b c) (i j k) :
    c j k → b i k → ¬(a i j = true) → False :=
  fun h₁ h₂ h₃ => h₃ (((h i j k).2 h₂).trans h₁)
private theorem off {m : Rel s t} (h : Diag m) (i j) (hn : j.val ≠ i.val) :
    m i j → False := fun he => hn (h i j he)
private theorem block (u v : Inc) (h : Blocked u v) (i j k t) :
    ¬(u.ab i j = true) → ¬(u.ac i k = true) → ¬(u.ad i t = true) →
    ¬(u.bc j k = true) → ¬(u.bd j t = true) → ¬(u.cd k t = true) →
    ¬(v.ab i j = true) → ¬(v.ac i k = true) → ¬(v.ad i t = true) →
    ¬(v.bc j k = true) → ¬(v.bd j t = true) → ¬(v.cd k t = true) → False := by
  have he := h i j k t
  grind

private def components (p : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut a := #[]
  let mut q := p
  for _ in [1:n] do
    a := a.push (← mkAppM ``And.left #[q])
    q ← mkAppM ``And.right #[q]
  return a.push q

private def buildClauses (g : MVarId) (u v hu hv hs ha hb : Expr) (h₁ h₂ : Expr) : MetaM Unit := g.withContext do
  let mut vars := #[mkConst ``False]
  let mut cls : Array TreeSAT.Clause := #[]
  let widths := #[4,4,4,5]
  let pairs := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let fields := #[``Inc.ab, ``Inc.ac, ``Inc.ad, ``Inc.bc, ``Inc.bd, ``Inc.cd]
  let fins ← (#[4,5] : Array Nat).mapM fun n => (Array.range n).mapM fun i =>
    mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)) i
  let fin (c i : Nat) := fins[widths[c]!-4]![i]!
  let mut base := #[]
  let facts ← #[hu,hv].mapM (components · 10)
  let aln ← components ha 3
  let trueE := mkConst ``Bool.true
  let boolE := mkConst ``Bool
  for inc in #[u,v] do
    for p in [:6] do
      base := base.push vars.size
      let (c,d) := pairs[p]!
      for i in [:widths[c]!] do
        for j in [:widths[d]!] do
          vars := vars.push (mkApp3 (mkConst ``Eq [.succ .zero]) boolE
            (mkApp3 (mkConst fields[p]!) inc (fin c i) (fin d j)) trueE)
  let id (s p i j : Nat) : Int :=
    base[s*6+p]! + i*widths[pairs[p]!.2]!+j
  for s in [:2] do
    let inc := #[u,v][s]!
    for p in [:6] do
      let (c,d) := pairs[p]!
      for rev in [:2] do
        let x := if rev == 0 then c else d
        let y := if rev == 0 then d else c
        let thm := if rev == 0 then ``biRow else ``biCol
        let key i j := if rev == 0 then id s p i j else id s p j i
        for i in [:widths[x]!] do
          for j in [:widths[y]!] do
            for k in [j+1:widths[y]!] do
              let ne ← mkDecideProof (mkNot (← mkEq (fin y j) (fin y k)))
              let pf := mkAppN (mkConst thm) #[mkNatLit widths[c]!, mkNatLit widths[d]!,
                mkApp (mkConst fields[p]!) inc, facts[s]![p]!, fin x i, fin y j, fin y k, ne]
              cls := cls.push ⟨#[-key i j,-key i k],pf⟩
    for (p,q,r) in #[(0,1,3),(0,2,4),(1,2,5),(3,4,5)] do
      let (c,d) := pairs[p]!
      let f := pairs[r]!.2
      let ktri := if p == 3 then 3 else if p == 1 then 2 else if q == 2 then 1 else 0
      for i in [:widths[c]!] do
        for j in [:widths[d]!] do
          for k in [:widths[f]!] do
            let args := #[mkNatLit widths[c]!,mkNatLit widths[d]!,mkNatLit widths[f]!,
              mkApp (mkConst fields[p]!) inc,mkApp (mkConst fields[q]!) inc,
              mkApp (mkConst fields[r]!) inc,facts[s]![6+ktri]!, fin c i, fin d j, fin f k]
            let x := id s p i j
            let y := id s r j k
            let z := id s q i k
            cls := cls.push ⟨#[-x,-y,z],mkAppN (mkConst ``tri₀) args⟩
            cls := cls.push ⟨#[-x,-z,y],mkAppN (mkConst ``tri₁) args⟩
            cls := cls.push ⟨#[-y,-z,x],mkAppN (mkConst ``tri₂) args⟩
  for i in [:4] do
    let ix := fin 0 i
    cls := cls.push ⟨#[id 0 0 i i], ← mkAppM ``not_not_intro #[mkApp h₁ ix]⟩
    cls := cls.push ⟨#[id 0 1 i i], ← mkAppM ``not_not_intro #[mkApp h₂ ix]⟩
    cls := cls.push ⟨#[-id 1 0 i i,-id 1 1 i i], mkApp hs ix⟩
  for i in [:4] do
    for j in [:4] do
      for k in [:4] do
        for t in [:5] do
          let a := #[i,j,k,t]
          let lits := (#[0,1] : Array Nat).flatMap fun s => (Array.range 6).map fun p =>
            id s p a[pairs[p]!.1]! a[pairs[p]!.2]!
          cls := cls.push ⟨lits, mkAppN (mkConst ``block) #[u,v,hb,fin 0 i,fin 1 j,fin 2 k,fin 3 t]⟩
  for p in [:3] do
    let (c,d) := pairs[p]!
    for i in [:widths[c]!] do
      for j in [:widths[d]!] do
        if i == j then continue
        let ne ← mkDecideProof (mkNot (← mkEq (mkNatLit j) (mkNatLit i)))
        cls := cls.push ⟨#[-id 0 p i j], mkAppN (mkConst ``off) #[mkNatLit widths[c]!,
          mkNatLit widths[d]!,mkApp (mkConst fields[p]!) u,aln[p]!,fin c i,fin d j,ne]⟩
  TreeSAT.proveClauses vars cls g

elab "triple_sat " u:ident v:ident hu:ident hv:ident hs:ident ha:ident hb:ident h1:ident h2:ident : tactic => do
  let hh ← withMainContext <| #[u,v,hu,hv,hs,ha,hb,h1,h2].mapM getFVarId
  liftMetaFinishingTactic fun g => g.withContext do
    buildClauses g (mkFVar hh[0]!) (mkFVar hh[1]!) (mkFVar hh[2]!) (mkFVar hh[3]!) (mkFVar hh[4]!)
      (mkFVar hh[5]!) (mkFVar hh[6]!) (mkFVar hh[7]!) (mkFVar hh[8]!)

end AharoniBerger.FiveModel
