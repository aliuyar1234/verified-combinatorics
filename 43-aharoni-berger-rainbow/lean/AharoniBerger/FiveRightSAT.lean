import AharoniBerger.FiveObstBoards
import AharoniBerger.TreeSAT

namespace AharoniBerger.FiveTerminal

open FiveObstBoards Lean Meta Elab Tactic

private theorem row (f : Fin n → Fin R) (hf : Function.Injective f) (x : Fin R)
    (j k : Fin n) (h : j ≠ k) : x = f j → x = f k → False :=
  fun e d => h (hf (e.symm.trans d))

private theorem col (f : Fin n → Fin R) (hf : Function.Injective f) (x : Fin R)
    (j k : Fin n) (h : j ≠ k) : f j = x → f k = x → False :=
  fun e d => h (hf (e.trans d.symm))

private theorem trans₁ (x y z : Fin R) : x=y → y=z → ¬(x=z) → False :=
  fun h e n => n (h.trans e)
private theorem trans₂ (x y z : Fin R) : x=y → x=z → ¬(y=z) → False :=
  fun h e n => n (h.symm.trans e)
private theorem trans₃ (x y z : Fin R) : y=z → x=z → ¬(x=y) → False :=
  fun h e n => n (e.trans h.symm)

private abbrev Witness (s : List Nat) (a b c : Fin 4 → Fin R) (d : Fin 5 → Fin R) : Prop :=
  ∃ i j k t, Free (loc s 0 i) (loc s 1 j) (a i) (b j) ∧
    Free (loc s 0 i) (loc s 2 k) (a i) (c k) ∧ Free (loc s 0 i) (loc s 3 t) (a i) (d t) ∧
    Free (loc s 1 j) (loc s 2 k) (b j) (c k) ∧ Free (loc s 1 j) (loc s 3 t) (b j) (d t) ∧
    Free (loc s 2 k) (loc s 3 t) (c k) (d t)

private theorem blocked (s : List Nat) (a b c : Fin 4 → Fin R) (d : Fin 5 → Fin R)
    (bad : ¬ Witness s a b c d) (i j k : Fin 4) (t : Fin 5)
    (u : loc s 0 i ≠ loc s 1 j) (v : loc s 0 i ≠ loc s 2 k)
    (w : loc s 0 i ≠ loc s 3 t) (x : loc s 1 j ≠ loc s 2 k)
    (y : loc s 1 j ≠ loc s 3 t) (z : loc s 2 k ≠ loc s 3 t) :
    a i ≠ b j → a i ≠ c k → a i ≠ d t → b j ≠ c k → b j ≠ d t → c k ≠ d t → False :=
  fun h₁ h₂ h₃ h₄ h₅ h₆ =>
    bad ⟨i,j,k,t,⟨u,h₁⟩,⟨v,h₂⟩,⟨w,h₃⟩,⟨x,h₄⟩,⟨y,h₅⟩,⟨z,h₆⟩⟩

private def solve (s : List Nat) (R : Expr) (fn hf : Array Expr) (bad : Expr) (g : MVarId) :
    MetaM Unit := g.withContext do
  let widths := #[4,4,4,5]
  let pairs := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  let mut variables := #[mkConst ``False]
  let mut clauses : Array TreeSAT.Clause := #[]
  let fin ← widths.mapM fun n => (Array.range n).mapM (mkNumeral (mkApp (mkConst ``Fin) (mkNatLit n)))
  let verts := (Array.range 4).map fun c =>
    ((List.range s.length).filter fun j => s[j]!.testBit c).toArray
  let value c i := mkApp fn[c]! fin[c]![i]!
  let mut bases := #[]
  for (a,b) in pairs do
    bases := bases.push variables.size
    for i in [:widths[a]!] do
      for j in [:widths[b]!] do
        variables := variables.push (← mkEq (value a i) (value b j))
  let id (a b i j : Nat) : Int := bases[pairs.idxOf (a,b)]! + i*widths[b]!+j
  for (a,b) in pairs do
    for rev in [:2] do
      let (x,y) := if rev == 0 then (a,b) else (b,a)
      let key i j := if rev == 0 then id x y i j else id y x j i
      for i in [:widths[x]!] do
        for j in [:widths[y]!] do
          for k in [j+1:widths[y]!] do
            let ne ← mkDecideProof (mkNot (← mkEq fin[y]![j]! fin[y]![k]!))
            let pr := mkAppN (mkConst (if rev == 0 then ``row else ``col))
              #[mkNatLit widths[y]!,R,fn[y]!,hf[y]!,value x i,fin[y]![j]!,fin[y]![k]!,ne]
            clauses := clauses.push ⟨#[-key i j,-key i k],pr⟩
  for (a,b,c) in #[(0,1,2),(0,1,3),(0,2,3),(1,2,3)] do
    for i in [:widths[a]!] do
      for j in [:widths[b]!] do
        for k in [:widths[c]!] do
          let args := #[R, value a i, value b j, value c k]
          let ab := id a b i j
          let bc := id b c j k
          let ac := id a c i k
          clauses := clauses.push ⟨#[-ab,-bc,ac],mkAppN (mkConst ``trans₁) args⟩
          clauses := clauses.push ⟨#[-ab,-ac,bc],mkAppN (mkConst ``trans₂) args⟩
          clauses := clauses.push ⟨#[-bc,-ac,ab],mkAppN (mkConst ``trans₃) args⟩
  let clause := mkAppN (mkConst ``blocked) (#[R,toExpr s] ++ fn ++ #[bad])
  for i in [:4] do
    for j in [:4] do
      for k in [:4] do
        for t in [:5] do
          let pick := #[i,j,k,t]
          let left := (Array.range 4).map fun c => verts[c]![pick[c]!]!
          unless pairs.all (fun (a,b) => left[a]! != left[b]!) do continue
          let locs ← pairs.mapM fun (a,b) => do mkDecideProof (mkNot (← mkEq (mkNatLit left[a]!) (mkNatLit left[b]!)))
          let args := (Array.range 4).map fun c => fin[c]![pick[c]!]!
          let lits := pairs.map fun (a,b) => id a b pick[a]! pick[b]!
          clauses := clauses.push ⟨lits,mkAppN clause (args ++ locs)⟩
  TreeSAT.proveClauses variables clauses g

elab "terminal_sat " "[" nums:num,* "]" R:ident a:ident b:ident c:ident d:ident
    ha:ident hb:ident hc:ident hd:ident bad:ident : tactic => do
  let ns := nums.getElems.toList.map (·.getNat)
  let f ← withMainContext <| #[R,a,b,c,d,ha,hb,hc,hd,bad].mapM fun t => return mkFVar (← getFVarId t)
  liftMetaFinishingTactic (solve ns f[0]! f[1:5] f[5:9] f[9]!)

end AharoniBerger.FiveTerminal
