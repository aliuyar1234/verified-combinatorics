import Lean
import Lean.Meta.Tactic.BVDecide.LRAT.Cert
import Lean.Meta.Tactic.BVDecide.TacticContext

open Lean Meta Elab Tactic

namespace AharoniBerger.TreeSAT

private theorem and0 (a b : Prop) : (a ∧ b) → (¬ a) → False := by grind
private theorem and1 (a b : Prop) : (a ∧ b) → (¬ b) → False := by grind
private theorem and2 (a b : Prop) : (¬ (a ∧ b)) → a → b → False := by grind
private theorem or0 (a b : Prop) : (¬ (a ∨ b)) → a → False := by grind
private theorem or1 (a b : Prop) : (¬ (a ∨ b)) → b → False := by grind
private theorem or2 (a b : Prop) : (a ∨ b) → (¬ a) → (¬ b) → False := by grind
private theorem imp0 (a b : Prop) : (¬ (a → b)) → (¬ a) → False := by grind
private theorem imp1 (a b : Prop) : (¬ (a → b)) → b → False := by grind
private theorem imp2 (a b : Prop) : (a → b) → a → (¬ b) → False := by grind
private theorem iff0 (a b : Prop) : (a ↔ b) → a → (¬ b) → False := by grind
private theorem iff1 (a b : Prop) : (a ↔ b) → (¬ a) → b → False := by grind
private theorem iff2 (a b : Prop) : (¬ (a ↔ b)) → a → b → False := by grind
private theorem iff3 (a b : Prop) : (¬ (a ↔ b)) → (¬ a) → (¬ b) → False := by grind
private theorem beq0 (x y : Bool) : (x = y) → (x = true) → (¬ (y = true)) → False := by cases x <;> cases y <;> simp
private theorem beq1 (x y : Bool) : (x = y) → (¬ (x = true)) → (y = true) → False := by cases x <;> cases y <;> simp
private theorem beq2 (x y : Bool) : (¬ (x = y)) → (x = true) → (y = true) → False := by cases x <;> cases y <;> simp
private theorem beq3 (x y : Bool) : (¬ (x = y)) → (¬ (x = true)) → (¬ (y = true)) → False := by cases x <;> cases y <;> simp
private theorem neg0 (a : Prop) : (¬a) → a → False := by grind
private theorem neg1 (a : Prop) : (¬ (¬a)) → (¬ a) → False := by grind

/-- A signed clause and a proof that falsifying every literal is impossible. -/
structure Clause where
  lits : Array Int
  proof : Expr
deriving Inhabited

private structure Encoding where
  vars : Array Expr := #[mkConst ``False]
  ids : Std.HashMap Expr Int := {}
  clauses : Array Clause := #[]

private abbrev EncodeM := StateT Encoding MetaM

private def clause (ls : Array Int) (prf : Expr) : EncodeM Unit :=
  modify fun s => {s with clauses := s.clauses.push ⟨ls, prf⟩}

private def encode : Nat → Expr → EncodeM Int
  | 0, _ => throwError "propositional formula exceeds depth limit"
  | d+1, p => do
    if let some i := (← get).ids[p]? then return i
    let i : Int := (← get).vars.size
    modify fun s => {s with ids := s.ids.insert p i, vars := s.vars.push p}
    let pair (x y : Expr) (names : List (Name × Array Int)) (j k : Int) := do
      for (name, ls) in names do
        let lits := ls.map fun t =>
          let v := if t.natAbs == 1 then j else if t.natAbs == 2 then k else i
          if t < 0 then -v else v
        clause lits (mkApp2 (mkConst name) x y)
    if p.isAppOfArity ``Not 1 then
      let a := p.appArg!
      let j ← encode d a
      clause #[-i,-j] (mkApp (mkConst ``neg0) a)
      clause #[i,j] (mkApp (mkConst ``neg1) a)
    else if p.isAppOfArity ``And 2 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      pair a b [(``and0,#[-3,1]),(``and1,#[-3,2]),(``and2,#[3,-1,-2])] (← encode d a) (← encode d b)
    else if p.isAppOfArity ``Or 2 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      pair a b [(``or0,#[3,-1]),(``or1,#[3,-2]),(``or2,#[-3,1,2])] (← encode d a) (← encode d b)
    else if p.isAppOfArity ``Iff 2 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      pair a b [(``iff0,#[-3,-1,2]),(``iff1,#[-3,1,-2]),(``iff2,#[3,-1,-2]),(``iff3,#[3,1,2])] (← encode d a) (← encode d b)
    else if let .forallE _ a b _ := p then
      unless b.hasLooseBVars do
        pair a b [(``imp0,#[3,1]),(``imp1,#[3,-2]),(``imp2,#[-3,-1,2])] (← encode d a) (← encode d b)
    else if p.isAppOfArity ``Eq 3 && p.appFn!.appFn!.appArg!.isConstOf ``Bool then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      if !b.isConstOf ``Bool.true then
        let truth := mkConst ``Bool.true
        pair a b [(``beq0,#[-3,-1,2]),(``beq1,#[-3,1,-2]),(``beq2,#[3,-1,-2]),(``beq3,#[3,1,2])]
          (← encode d (← mkEq a truth)) (← encode d (← mkEq b truth))
      else if a.isConstOf ``Bool.false then
        clause #[-i] (mkConst ``Bool.false_ne_true)
      else if a.isConstOf ``Bool.true then
        clause #[i] (← mkAppM ``not_not_intro #[← mkEqRefl a])
    else if p.isConstOf ``False then
      clause #[-i] (mkLambda .anonymous .default p (mkBVar 0))
    return i

private def opposite (vars : Array Expr) (lit : Int) :=
  let p := vars[lit.natAbs]!
  if lit > 0 then mkNot p else p

private def clauseType (vars : Array Expr) (lits : Array Int) :=
  lits.foldr (fun t r => mkForall .anonymous .default (opposite vars t) r) (mkConst ``False)

private def learned (vars : Array Expr) (db : Std.HashMap Nat Clause)
    (ls : Array Int) (hints : Array Nat) : MetaM Expr := do
  let params := ls.map fun t => (Name.anonymous, opposite vars t)
  withLocalDeclsDND params fun xs => do
    let mut assigned : Std.HashMap Int Expr := {}
    for t in ls, x in xs do assigned := assigned.insert (-t) x
    let mut ctx ← getLCtx
    let insts ← getLocalInstances
    let mut lets := #[]
    for h in hints do
      let some c := db[h]? | throwError "missing input clause {h}"
      let mut args := #[]
      let mut unit : Option (Nat × Int) := none
      for t in c.lits do
        if let some x := assigned[-t]? then args := args.push x
        else
          if unit.isSome then throwError "invalid propagation at clause {h}"
          unit := some (args.size, t)
          args := args.push (mkConst ``True.intro)
      if let some (pos,t) := unit then
        let p := vars[t.natAbs]!
        let typ := if t > 0 then p else mkNot p
        let prf ← withLCtx ctx insts <| withLocalDeclD .anonymous (opposite vars t) fun x => do
          let core ← mkLambdaFVars #[x] (mkAppN c.proof (args.set! pos x))
          if t > 0 then return mkApp2 (mkConst ``Classical.byContradiction) p core
          else return core
        let fid ← mkFreshFVarId
        ctx := ctx.mkLetDecl fid .anonymous typ prf
        lets := lets.push (mkFVar fid)
        assigned := assigned.insert t (mkFVar fid)
      else
        return ← withLCtx ctx insts do
          let body ← mkLetFVars lets (mkAppN c.proof args)
          mkLambdaFVars xs body
    throwError "certificate omits conflict"

/-- Replay a propositional UNSAT certificate. Literal one names `vars[1]`;
the entry at zero is unused. Clauses take one refutation per literal. -/
def proveClauses (vars : Array Expr) (clauses : Array Clause) (g : MVarId) : MetaM Unit := g.withContext do
  let solver := (← IO.appPath).parent.get! / "cadical" |>.withExtension System.FilePath.exeExtension
  IO.FS.withTempFile fun _ lrat => do
    let mut lines := s!"p cnf {vars.size-1} {clauses.size}\n"
    for c in clauses do lines := lines ++ String.intercalate " " (c.lits.toList.map toString) ++ " 0\n"
    IO.FS.withTempFile fun handle input => do
      handle.putStr lines
      handle.flush
      let out ← IO.Process.output {cmd := solver.toString, args := #["-q","--plain","--lrat","--no-binary",input.toString,lrat.toString]}
      unless out.exitCode == 20 do throwError "formula is satisfiable or solver failed (exit {out.exitCode})"
    let trace ← Lean.Meta.Tactic.BVDecide.LratCert.load lrat true
    let mut db : Std.HashMap Nat Clause := {}
    for c in clauses, id in [1:clauses.size+1] do db := db.insert id c
    let mut ctx ← getLCtx
    let insts ← getLocalInstances
    let mut lets := #[]
    for action in trace do
      match action with
      | .addRup id ls hints =>
        let prf ← withLCtx ctx insts (learned vars db ls hints)
        let fid ← mkFreshFVarId
        ctx := ctx.mkLetDecl fid .anonymous (clauseType vars ls) prf
        lets := lets.push (mkFVar fid)
        db := db.insert id ⟨ls, mkFVar fid⟩
      | .addEmpty _ hints =>
        let prf ← withLCtx ctx insts do
          let prf ← learned vars db #[] hints
          mkLetFVars lets prf
        g.assign prf
        return
      | .del ids => for i in ids do db := db.erase i
      | _ => throwError "certificate contains unsupported RAT step"
    throwError "certificate has no final contradiction"

private def certify (g : MVarId) : MetaM Unit := g.withContext do
  let (_, e) ← (do
    for h in ← getLCtx do
      if !h.isImplementationDetail && (← isProp h.type) then
        let hn ← encode 4096 h.type
        clause #[hn] (← mkAppM ``not_not_intro #[h.toExpr])
    : EncodeM Unit).run {}
  proveClauses e.vars e.clauses g

elab "rup_kernel" : tactic => liftMetaFinishingTactic certify

macro "kernel_bv_decide" : tactic => `(tactic|
  (apply Classical.byContradiction
   intro
   simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at *
   rup_kernel))

end AharoniBerger.TreeSAT
