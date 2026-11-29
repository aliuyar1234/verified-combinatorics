import AntimagicTrees.FourTreeProfiles

namespace AntimagicTrees

abbrev FourUp := Fin 4 → FourParentName
abbrev FourWidth := Fin 4 → Nat

def fourTransportGroups (up : FourUp) (width : FourWidth) : FourGroups :=
  CanonicalFourGroups ((fourChains up).map fun g => (g.2.map List.length,width g.1))

private def planInsert {α : Type} (le : α → α → Bool) (v : α) : List α → List α
  | [] => [v]
  | x::xs => if le v x then v::x::xs else x::planInsert le v xs

private def beforeLengths : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as,b::bs => if a=b then beforeLengths as bs else decide (a<b)

private def orderedSites (up : FourUp) (width : FourWidth) : List (Fin 4) :=
  let rows := (fourChains up).map fun g =>
    (g.1, g.2.foldr (planInsert (fun a b => decide (a.length≤b.length))) [])
  let sorted := rows.foldr (planInsert fun a b =>
    let x := a.2.map List.length
    let y := b.2.map List.length
    if x=y then decide (width a.1≤width b.1) else beforeLengths x y) []
  sorted.flatMap fun g => g.2.flatten

def fourRename (up : FourUp) (w : FourWidth) (i : Fin 4) := (orderedSites up w)[i.val]?.getD 0

def fourBasePlan (up : FourUp) (w : FourWidth) : List (FourParentName × FourCapacity) :=
  let base := (fourProfileCapacity (fourTransportGroups up w) 2).take (4+(fourChains up).length)
  base.map fun c =>
    let loc := match c.1 with
      | some i => Sum.inl (fourRename up w i)
      | none => up (fourRename up w (c.2.1.headD 0))
    (loc,c)

def planSize (base : List (FourParentName × FourCapacity)) :=
  (base.map fun p => p.2.2.2).sum

def fourTagWidth (up : FourUp) (w : FourWidth) (p : FourParentName × FourCapacity) : Prop :=
  match p.1 with
  | .inl _ => p.2.2.2=1
  | .inr j => up j=.inr j ∧ p.2.2.2=w j

private instance (up w p) : Decidable (fourTagWidth up w p) := by
  unfold fourTagWidth
  cases p.1 <;> infer_instance

def FourTransportOK (up : FourUp) (w : FourWidth) : Prop :=
  let idx := fourRename up w
  let base := fourBasePlan up w
  let caps := base.map Prod.snd
  let forced : List FourCapacity := List.replicate (planSize base % 2) (none,[],3)
  (∀ i j, idx i=idx j → i=j) ∧ (base.map Prod.fst).Nodup ∧ planSize base≤20 ∧
  (∀ i : Fin 4, Sum.inl i ∈ base.map Prod.fst) ∧
  (∀ p∈base,
    (∀ i, p.2.1=some i → p.1=.inl (idx i)) ∧
    (∀ i∈p.2.2.1, up (idx i)=p.1) ∧
    fourTagWidth up w p) ∧
  (∀ spare∈[2,3], fourProfileCapacity (fourTransportGroups up w) spare =
    caps ++ forced ++ [(none,[],spare),(none,[],spare)])

private instance (up w) : Decidable (FourTransportOK up w) := by
  letI : BEq FourParentName := instBEqOfDecidableEq
  unfold FourTransportOK
  dsimp only
  infer_instance

private def fromFour {α : Type} (a b c d : α) (i : Fin 4) := [a,b,c,d][i.val]'i.isLt
private def name (a : Fin 8) : FourParentName :=
  if a.val<4 then .inl (Fin.ofNat 4 a.val) else .inr (Fin.ofNat 4 (a.val-4))
private def widthChoices (up : FourUp) (i : Fin 4) : List Nat :=
  if up i=.inr i then ((List.range (fourHeadCount up i+2)).map (·+2)) else [0]

private def widthTest (up : FourUp) :=
  ∀ a∈widthChoices up 0, ∀ b∈widthChoices up 1, ∀ c∈widthChoices up 2,
  ∀ d∈widthChoices up 3, FourTransportOK up (fromFour a b c d)

private instance (up) : Decidable (widthTest up) := by unfold widthTest; infer_instance

private def test (a b c d : Fin 8) :=
  let up := fromFour (name a) (name b) (name c) (name d)
  (FourChainsMatch up (fourChains up) ∧ (∀ i j, up i=.inr j → up j=.inr j)) → widthTest up

private instance (a b c d) : Decidable (test a b c d) := by
  unfold test FourChainsMatch
  infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
private theorem eight (i : Fin 8) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
private theorem check0 (b c d : Fin 8) : test 0 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check1 (b c d : Fin 8) : test 1 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check2 (b c d : Fin 8) : test 2 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check3 (b c d : Fin 8) : test 3 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check4 (b c d : Fin 8) : test 4 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check5 (b c d : Fin 8) : test 5 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check6 (b c d : Fin 8) : test 6 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel
private theorem check7 (b c d : Fin 8) : test 7 b c d := by
  rcases eight b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

theorem four_transport_checked (up : FourUp) (w : FourWidth)
    (chains : FourChainsMatch up (fourChains up)) (self : ∀ i j, up i=.inr j → up j=.inr j)
    (bounds : ∀ i, if up i=.inr i then 2≤w i ∧ w i≤fourHeadCount up i+3 else w i=0) :
    FourTransportOK up w := by
  let encode (p : FourParentName) : Fin 8 := p.elim (fun i => ⟨i.val,by omega⟩)
    (fun i => ⟨i.val+4,by omega⟩)
  have decode p : name (encode p)=p := by
    cases p with
    | inl i => simp [encode,name,i.isLt,Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    | inr i =>
      have h : ¬ i.val+4<4 := by omega
      simp [encode,name,h,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]
  have four {α} (f : Fin 4 → α) : fromFour (f 0) (f 1) (f 2) (f 3)=f := by
    funext i
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  have table (a b c d) : test a b c d := by
    rcases eight a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | apply check0 | apply check1 | apply check2 | apply check3 |
                      apply check4 | apply check5 | apply check6 | apply check7
  have h := table (encode (up 0)) (encode (up 1)) (encode (up 2)) (encode (up 3))
  simp only [test,decode,four] at h
  have choice i : w i∈widthChoices up i := by
    have hi := bounds i
    unfold widthChoices
    split <;> rename_i eq <;> simp [eq] at hi ⊢
    · exact ⟨w i-2,by omega,by omega⟩
    · exact hi
  simpa [four] using h ⟨chains,self⟩ _ (choice 0) _ (choice 1) _ (choice 2) _ (choice 3)

end AntimagicTrees
