import AntimagicTrees.FourProfileExtraction

namespace AntimagicTrees

abbrev FourChains := List (Fin 4 × List (List (Fin 4)))

private def followChild (up : Fin 4 → FourParentName) : Nat → Fin 4 → List (Fin 4)
  | 0, _ => []
  | fuel+1, i => i :: match (List.finRange 4).find? (fun j => decide (up j=.inl i)) with
    | none => []
    | some j => followChild up fuel j

def fourChains (up : Fin 4 → FourParentName) : FourChains :=
  (List.finRange 4).filterMap fun j =>
    let heads := (List.finRange 4).filter fun i => decide (up i=.inr j)
    if heads.isEmpty then none else some (j,heads.map (followChild up 4))

private def upStep (up : Fin 4 → FourParentName) (u : FourParentName) :=
  u.elim up Sum.inr

private def noCycle (up : Fin 4 → FourParentName) (i : Fin 4) : Prop :=
  let s := upStep up
  let v := Sum.inl i
  s v≠v ∧ s (s v)≠v ∧ s (s (s v))≠v ∧ s (s (s (s v)))≠v

private instance (up i) : Decidable (noCycle up i) := by unfold noCycle; infer_instance

def chainParents (parent : FourParentName) : List (Fin 4) → List (Fin 4 × FourParentName)
  | [] => []
  | i::is => (i,parent)::chainParents (.inl i) is

def FourChainsMatch (up : Fin 4 → FourParentName) (gs : FourChains) : Prop :=
  (gs.map Prod.fst).Nodup ∧
  (gs.flatMap fun g => g.2.flatten).Perm (List.finRange 4) ∧
  ∀ g∈gs, g.2≠[] ∧ ∀ chain∈g.2, chain≠[] ∧
    ∀ p∈chainParents (.inr g.1) chain, up p.1=p.2

private instance (up gs) : Decidable (FourChainsMatch up gs) := by
  unfold FourChainsMatch
  infer_instance

private def fourUp (a b c d : FourParentName) (i : Fin 4) : FourParentName :=
  [a,b,c,d][i.val]'i.isLt

private def decode (a : Fin 8) : FourParentName :=
  if a.val<4 then .inl (Fin.ofNat 4 a.val) else .inr (Fin.ofNat 4 (a.val-4))

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def chainTest (a b c d : Fin 8) : Prop :=
  let up := fourUp (decode a) (decode b) (decode c) (decode d)
  (∀ i j k, up i=.inl k → up j=.inl k → i=j) →
  (∀ i, noCycle up i) → FourChainsMatch up (fourChains up)

private instance (a b c d) : Decidable (chainTest a b c d) := by unfold chainTest; infer_instance

private theorem eight_names (x : Fin 8) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega

private theorem chainsFirst0 (b c d : Fin 8) : chainTest 0 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst1 (b c d : Fin 8) : chainTest 1 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst2 (b c d : Fin 8) : chainTest 2 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst3 (b c d : Fin 8) : chainTest 3 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst4 (b c d : Fin 8) : chainTest 4 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst5 (b c d : Fin 8) : chainTest 5 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst6 (b c d : Fin 8) : chainTest 6 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem chainsFirst7 (b c d : Fin 8) : chainTest 7 b c d := by
  rcases eight_names b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert c d <;> decide +kernel

private theorem finite_chains (a b c d : Fin 8) : chainTest a b c d := by
  rcases eight_names a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chainsFirst0 b c d
  · exact chainsFirst1 b c d
  · exact chainsFirst2 b c d
  · exact chainsFirst3 b c d
  · exact chainsFirst4 b c d
  · exact chainsFirst5 b c d
  · exact chainsFirst6 b c d
  · exact chainsFirst7 b c d

/-- Turn the finite named parent map into whole chains grouped by their
regular parent, keeping the actual site names on every chain. -/
theorem four_chains_match (up : Fin 4 → FourParentName)
    (single : ∀ i j k, up i=.inl k → up j=.inl k → i=j)
    (D : Fin 4 → Nat) (falls : ∀ i j, up i=.inl j → D j<D i) :
    FourChainsMatch up (fourChains up) := by
  let weight : FourParentName → Nat := fun u => u.elim (fun i => D i+1) (fun _ => 0)
  have lower i : weight (upStep up (.inl i)) < weight (.inl i) := by
    change weight (up i)<D i+1
    cases h : up i with
    | inl j => exact Nat.succ_lt_succ (falls i j h)
    | inr j => exact Nat.zero_lt_succ _
  have weak u : weight (upStep up u)≤weight u := by
    cases u with
    | inl i => exact Nat.le_of_lt (lower i)
    | inr j => exact Nat.le_refl _
  have cycle i : noCycle up i := by
    let step := upStep up
    let v : FourParentName := .inl i
    have h1 : weight (step v)<weight v := lower i
    have h2 := weak (step v)
    have h3 := weak (step (step v))
    have h4 := weak (step (step (step v)))
    change step v≠v ∧ step (step v)≠v ∧ step (step (step v))≠v ∧ step (step (step (step v)))≠v
    change weight (step (step v))≤weight (step v) at h2
    change weight (step (step (step v)))≤weight (step (step v)) at h3
    change weight (step (step (step (step v))))≤weight (step (step (step v))) at h4
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> have := congrArg weight h <;> omega
  have encoded u : ∃ a, decode a=u := by
    cases u with
    | inl i => exact ⟨⟨i.val,by omega⟩,by simp [decode,i.isLt,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]⟩
    | inr i => exact ⟨⟨4+i.val,by omega⟩,by simp [decode,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]⟩
  obtain ⟨a,ha⟩ := encoded (up 0)
  obtain ⟨b,hb⟩ := encoded (up 1)
  obtain ⟨c,hc⟩ := encoded (up 2)
  obtain ⟨d,hd⟩ := encoded (up 3)
  have eq : up = fourUp (decode a) (decode b) (decode c) (decode d) := by
    rw [ha,hb,hc,hd]
    funext i
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  rw [eq] at single cycle ⊢
  exact finite_chains a b c d single cycle

end AntimagicTrees
