import Lean
import ErdosGyarfas.PatternEmbedding

namespace ErdosGyarfas.PatternTree

open ForcingTree

/-- Earlier, independently proved configurations can be used by equality or by
an injective embedding. Each proof belongs to the same forbidden path length. -/
abbrev Fact (k : Nat) := {s : State // Closed k s}

inductive Rule
  | witness (leaf : Tree)
  | same (index : Nat)
  | graft (index : Nat) (vertices : List Nat)
  | split (a b : Nat) (yes no : Rule)
  | grow (u : Nat) (child : Rule)

def valid {k} (refs : List (Fact k)) (s : State) : Rule → Bool
  | .witness t => ForcingTree.check k [] s t
  | .same i => match refs[i]? with
               | some fact => decide (fact.val = s)
               | none => false
  | .graft i p => match refs[i]? with
                  | some fact => embedCheck fact.val s p
                  | none => false
  | .split a b y n => valid refs (s.set a b true) y && valid refs (s.set a b false) n
  | .grow u t => decide (u < s.size ∧ (s.candidates u).length ≤ 2) &&
      valid refs (s.extend.set u s.size true) t

theorem discharge {k s} (refs : List (Fact k)) (t : Rule)
    (ok : valid refs s t = true) : Closed k s := by
  induction t generalizing s with
  | witness leaf => exact segment [] (by simp) leaf ok
  | same i =>
    cases found : refs[i]? with
    | none => simp [valid,found] at ok
    | some fact =>
      have eq : fact.val = s := by simpa [valid,found] using ok
      subst s
      intro n G
      exact fact.property G
  | graft i p =>
    cases found : refs[i]? with
    | none => simp [valid,found] at ok
    | some fact => exact embed fact.property p (by simpa [valid,found] using ok)
  | split a b y z iy iz =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    intro n G md free f model
    cases edge : G.adj (f a) (f b) with
    | true => exact iy yes G md free f (model.set edge)
    | false => exact iz no G md free f (model.set edge)
  | grow u next ih =>
    obtain ⟨limit,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨bound,few⟩ := of_decide_eq_true limit
    intro n G md free f model
    obtain ⟨f',h⟩ := model.grow md bound few
    exact ih rest G md free f' h

open Lean Elab Term

/-- Postfix notation keeps generated source small. The result consists solely
of ordinary constructor applications and natural-number literals. -/
elab "pattern%" data:str : term => do
  let mut stack : List Expr := []
  let natList (xs : List Expr) := xs.foldr (fun x tail =>
    mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) x tail)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))
  for item in data.getString.splitOn ";" do
    let nums ← (item.splitOn " ").mapM fun s =>
      match s.toNat? with
      | some n => pure n
      | none => throwError "invalid numeral"
    match nums, stack with
    | 0 :: e :: vs, _ =>
      let leaf := mkApp2 (mkConst ``Tree.cycle) (mkRawNatLit e) (natList (vs.map mkRawNatLit))
      stack := mkApp (mkConst ``Rule.witness) leaf :: stack
    | 1 :: vs, _ =>
      let leaf := mkApp (mkConst ``Tree.path) (natList (vs.map mkRawNatLit))
      stack := mkApp (mkConst ``Rule.witness) leaf :: stack
    | [2,a,b], z::y::tail =>
      stack := mkApp4 (mkConst ``Rule.split) (mkRawNatLit a) (mkRawNatLit b) y z :: tail
    | [3,u], t::tail => stack := mkApp2 (mkConst ``Rule.grow) (mkRawNatLit u) t :: tail
    | [4,i], _ => stack := mkApp (mkConst ``Rule.same) (mkRawNatLit i) :: stack
    | 5 :: i :: vs, _ =>
      stack := mkApp2 (mkConst ``Rule.graft) (mkRawNatLit i) (natList (vs.map mkRawNatLit)) :: stack
    | _, _ => throwError "malformed pattern certificate"
  let [t] := stack | throwError "certificate must encode one proof"
  return t

end ErdosGyarfas.PatternTree
