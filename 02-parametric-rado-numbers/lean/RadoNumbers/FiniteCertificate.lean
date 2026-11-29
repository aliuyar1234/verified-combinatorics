import Lean
import RadoNumbers.Defs

namespace RadoNumbers.Certificate

private def atom (col : Nat → Fin 3) (n k : Nat) : Prop := (col n).val = k

private theorem someColor (col : Nat → Fin 3) (n : Nat) :
    ¬ atom col n 0 → ¬ atom col n 1 → ¬ atom col n 2 → False := by
  unfold atom
  have := (col n).isLt
  omega

private def validEdge (a b c n x y z : Nat) : Prop :=
  1 ≤ x ∧ x ≤ n ∧ 1 ≤ y ∧ y ≤ n ∧ 1 ≤ z ∧ z ≤ n ∧ a*x+b*y = c*z

private instance (a b c n x y z : Nat) : Decidable (validEdge a b c n x y z) := by
  unfold validEdge
  infer_instance

private theorem forbid (a b c n x y z k : Nat) (col : Nat → Fin 3)
    (h : ¬ HasMonoSol3 a b c n col) (e : validEdge a b c n x y z) :
    atom col x k → atom col y k → atom col z k → False := by
  intro hx hy hz
  obtain ⟨hx1,hxN,hy1,hyN,hz1,hzN,eqn⟩ := e
  exact h ⟨x,y,z,hx1,hxN,hy1,hyN,hz1,hzN,eqn,
    Fin.ext (hx.trans hy.symm),Fin.ext (hy.trans hz.symm)⟩

open Lean Meta Elab Tactic

private structure Trace where
  vertices : Array Nat
  edges : Array (Array Nat)
  proof : Array Json
  deriving FromJson

private structure Clause where
  lits : Array Int
  term : Expr
  deriving Inhabited

private abbrev Units := Std.HashMap Int Expr

private def opposite (atoms : Array Expr) (lit : Int) : Expr :=
  let p := atoms[lit.natAbs-1]!
  if lit > 0 then mkApp (mkConst ``Not) p else p

private def bindOpposites (atoms : Array Expr) (ls : Array Int)
    (f : Units → MetaM Expr) : MetaM Expr :=
  withLocalDeclsD (ls.map fun l => (`h, fun _ => pure (opposite atoms l))) fun hs => do
    let mut units : Units := {}
    for l in ls, h in hs do units := units.insert (-l) h
    mkLambdaFVars hs (← f units)

private partial def propagate (atoms : Array Expr) (clauses : Array Clause)
    (units : Units) (hints : List Nat) : MetaM Expr := do
  let i :: rest := hints | throwError "RUP hints ended before a contradiction"
  let cl ← match clauses[i]? with
    | some cl => pure cl
    | none => throwError "unknown clause {i}"
  let missing := cl.lits.filter fun l => !units.contains (-l)
  let app (us : Units) := mkAppN cl.term (cl.lits.map fun l => us[(-l)]!)
  if missing.isEmpty then return app units
  unless missing.size = 1 do throwError "hint {i} has {missing.size} unassigned literals"
  let l := missing[0]!
  let unit ← withLocalDeclD `assumeOpposite (opposite atoms l) fun h => do
    let f ← mkLambdaFVars #[h] (app (units.insert (-l) h))
    return if l > 0 then mkApp2 (mkConst ``Classical.byContradiction) atoms[l.natAbs-1]! f else f
  withLetDecl `unit (opposite atoms (-l)) unit fun u => do
    let tail ← propagate atoms clauses (units.insert l u) rest
    mkLetFVars #[u] tail

private def readTrace (data : Syntax) : TacticM Trace := do
  let expr ← elabTerm data (some (mkConst ``String))
  let .lit (.strVal src) ← whnf expr | throwError "expected a certificate string"
  IO.ofExcept (Json.parse src >>= fromJson? (α := Trace))

private def replay (tr : Trace) (col : Expr)
    (makeEdge : Array Nat → MetaM (Nat → Expr)) : TacticM Unit := do
  let mut cs : Array Clause := #[default]
  let mut atoms := #[]
  let mut ids : Std.HashMap Nat Nat := {}
  for v in tr.vertices do
    let offset := atoms.size+1
    ids := ids.insert v offset
    for k in [0:3] do atoms := atoms.push (mkApp3 (mkConst ``atom) col (mkNatLit v) (mkNatLit k))
    cs := cs.push ⟨#[offset,offset+1,offset+2],mkApp2 (mkConst ``someColor) col (mkNatLit v)⟩
  for edge in tr.edges do
    unless edge.size = 3 && edge.all ids.contains do throwError "invalid edge"
    let edgeAt ← makeEdge edge
    for k in [0:3] do
      let ls := edge.map fun v => -(Int.ofNat (ids.getD v 0+k))
      let uniq := ls.toList.eraseDups.toArray
      let edgeProof := edgeAt k
      let term ← bindOpposites atoms uniq fun us => pure (mkAppN edgeProof (ls.map fun l => us[(-l)]!))
      cs := cs.push ⟨uniq,term⟩
  for step in tr.proof do
    let fields ← IO.ofExcept step.getArr?
    unless fields.size = 3 do throwError "invalid RUP step"
    let id ← IO.ofExcept (fromJson? (α := Nat) fields[0]!)
    let lits ← IO.ofExcept (fromJson? (α := Array Int) fields[1]!)
    let hints ← IO.ofExcept (fromJson? (α := List Nat) fields[2]!)
    unless id = cs.size do throwError "unexpected clause ID {id}"
    let proof ← bindOpposites atoms lits fun us => propagate atoms cs us hints
    if lits.isEmpty then
      (← getMainGoal).assign proof
      replaceMainGoal []
      return
    let ty ← lits.foldrM (fun l rest => mkArrow (opposite atoms l) rest) (mkConst ``False)
    let lemma ← mkAuxTheorem ty proof
    cs := cs.push ⟨lits,lemma⟩
  throwError "certificate has no final contradiction"

/-- Replay a concrete refutation after checking each edge at the given coefficients. -/
elab "rado_refute " h:ident " using " data:term : tactic => withMainContext do
  let tr ← readTrace data
  let hn ← elabTerm h none
  let nt ← instantiateMVars (← inferType hn)
  let args := nt.appArg!.consumeMData.getAppArgs
  unless args.size = 5 do throwError "expected the negation of HasMonoSol3"
  let col := args[4]!
  replay tr col fun edge => do
    let ns := args.extract 0 4 ++ edge.map mkNatLit
    let valid ← mkDecideProof (mkAppN (mkConst ``validEdge) ns)
    pure fun k => mkAppN (mkConst ``forbid) (ns ++ #[mkNatLit k,col,hn,valid])

private theorem forbidSame (col : Nat → Fin 3) (x y z k : Nat)
    (h : col x = col y → col y = col z → False) :
    atom col x k → atom col y k → atom col z k → False :=
  fun hx hy hz => h (Fin.ext (hx.trans hy.symm)) (Fin.ext (hy.trans hz.symm))

/-- Replay an abstract graph. The supplied exclusion theorem takes three vertex
labels, a decidable edge predicate, and the two equalities of colors. -/
elab "rado_refute_coloring " coloring:ident " with " h:ident " using " data:term : tactic =>
    withMainContext do
  let tr ← readTrace data
  let col ← elabTerm coloring none
  let hn ← elabTerm h none
  replay tr col fun edge => do
    let labels := edge.map mkNatLit
    let hyp := mkAppN hn labels
    let .forallE _ edgeType _ _ ← whnf (← inferType hyp) | throwError "expected edge predicate"
    -- Name the ground fact so every later propagation shares its kernel check.
    let valid ← mkAuxTheorem edgeType (← mkDecideProof edgeType)
    pure fun k => mkAppN (mkConst ``forbidSame) (#[col] ++ labels ++ #[mkNatLit k,mkApp hyp valid])

end RadoNumbers.Certificate
