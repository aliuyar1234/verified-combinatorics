import GracefulTrees.Pendant

namespace GracefulTrees.Transfer

/-- Reflect both endpoints of an edge in the same midpoint. -/
theorem reflected {a b x y : Nat} (h : a+b=x+y) : absDiff a x = absDiff b y := by
  unfold absDiff
  split <;> split <;> omega

theorem interval_partner {a b L R x : Nat} (h : a+b=L+R) (lo : L≤x) (hi : x≤R) :
    ∃ y, L≤y ∧ y≤R ∧ x+y=a+b := ⟨L+R-x, by omega, by omega, by omega⟩

/-- For a nonempty interval and distinct attachment labels, reflection is
also necessary. The largest distance occurs at one of the two endpoints. -/
theorem interval_weights_iff {a b L R : Nat} (nonempty : L≤R) (different : a≠b) :
    (∀ w, (∃ x, L≤x ∧ x≤R ∧ absDiff a x=w) ↔
          (∃ x, L≤x ∧ x≤R ∧ absDiff b x=w)) ↔ a+b=L+R := by
  constructor
  · intro eq
    obtain ⟨x,xl,xr,hx⟩ := (eq _).mp ⟨L,Nat.le_refl _,nonempty,rfl⟩
    obtain ⟨y,yl,yr,hy⟩ := (eq _).mp ⟨R,nonempty,Nat.le_refl _,rfl⟩
    obtain ⟨u,ul,ur,hu⟩ := (eq _).mpr ⟨L,Nat.le_refl _,nonempty,rfl⟩
    obtain ⟨v,vl,vr,hv⟩ := (eq _).mpr ⟨R,nonempty,Nat.le_refl _,rfl⟩
    let far (c : Nat) := max (c-L) (R-c)
    have upper (c z : Nat) (lo : L≤z) (hi : z≤R) : absDiff c z≤far c := by
      unfold absDiff far; split <;> omega
    have ex (c d : Nat) (h₁ : absDiff c L≤far d) (h₂ : absDiff c R≤far d) : far c≤far d := by
      unfold far absDiff at *; split at h₁ <;> split at h₂ <;> omega
    have ab := ex a b (hx ▸ upper b x xl xr) (hy ▸ upper b y yl yr)
    have ba := ex b a (hu ▸ upper a u ul ur) (hv ▸ upper a v vl vr)
    unfold far at ab ba; omega
  · intro eq w
    constructor
    · rintro ⟨x,lo,hi,rfl⟩
      obtain ⟨y,l,r,s⟩ := interval_partner eq lo hi
      exact ⟨y,l,r,(reflected s.symm).symm⟩
    · rintro ⟨x,lo,hi,rfl⟩
      obtain ⟨y,l,r,s⟩ := interval_partner eq lo hi
      exact ⟨y,l,r,reflected (by omega)⟩

theorem two_interval_partner {a b L R U V x : Nat} (outer : a+b=L+V)
    (inner : a+b=R+U) (hx : (L≤x ∧ x≤R) ∨ (U≤x ∧ x≤V)) :
    ∃ y, ((L≤y ∧ y≤R) ∨ (U≤y ∧ y≤V)) ∧ x+y=a+b := by
  refine ⟨a+b-x, ?_, by rcases hx with h|h <;> omega⟩
  rcases hx with h|h
  · right; constructor <;> omega
  · left; constructor <;> omega

/-- Move the selected edges at their first endpoint. Edges inside the moved
components keep their indices and endpoints. -/
def reattach (P : RootedPattern) (b : Fin (P.size+1)) (move : Fin P.size → Bool) :
    RootedPattern :=
  { P with edge := fun i => if move i then (b,(P.edge i).2) else P.edge i }

/-- Closure under reflection suffices for a transfer, for intervals, pairs of
intervals, or an arbitrary union of symmetric pairs of component roots. -/
noncomputable def labeling {P : RootedPattern} (F : RootedLabeling P)
    (a b : Fin (P.size+1)) (move : Fin P.size → Bool)
    (source : ∀ i, move i = true → (P.edge i).1 = a)
    (closed : ∀ i, move i = true → ∃ j, move j = true ∧
      (F.label (P.edge i).2).val + (F.label (P.edge j).2).val =
        (F.label a).val + (F.label b).val) :
    RootedLabeling (reattach P b move) := by
  classical
  let mate (i : Fin P.size) := if h : move i then (closed i h).choose else i
  have sel (i) (h : move i = true) : move (mate i) = true ∧
      (F.label (P.edge i).2).val + (F.label (P.edge (mate i)).2).val =
        (F.label a).val + (F.label b).val := by
    simpa [mate,h] using (closed i h).choose_spec
  have perm (i) : mate (mate i) = i := by
    cases h : move i with
    | false => simp [mate,h]
    | true =>
      have m := sel i h
      have k := sel (mate i) m.1
      have same : (P.edge (mate (mate i))).2 = (P.edge i).2 :=
        F.inj _ _ (Fin.ext (by omega))
      apply F.distinct
      simp only [edgeWeight,source _ k.1, source _ h,same]
  have weight (i) : edgeWeight (fun v => (F.label v).val) ((reattach P b move).edge i) =
      edgeWeight (fun v => (F.label v).val) (P.edge (mate i)) := by
    cases h : move i with
    | false => simp [reattach,mate,h]
    | true =>
      have m := sel i h
      simp only [reattach,h,ite_true,edgeWeight,source _ m.1]
      exact reflected (by omega)
  exact ⟨F.label,F.inj,F.zero,fun i => (weight i).symm ▸ F.positive (mate i),
    fun i j eq => by
      have same := F.distinct _ _ ((weight i).symm.trans (eq.trans (weight j)))
      exact (perm i).symm.trans ((congrArg mate same).trans (perm j))⟩

theorem graceful_of_transfer {n} {T : FinTree n} {P : RootedPattern} (F : RootedLabeling P)
    (a b : Fin (P.size+1)) (move : Fin P.size → Bool)
    (source : ∀ i, move i = true → (P.edge i).1 = a)
    (closed : ∀ i, move i = true → ∃ j, move j = true ∧
      (F.label (P.edge i).2).val + (F.label (P.edge j).2).val =
        (F.label a).val + (F.label b).val)
    (realized : RealizesPattern T (reattach P b move)) : IsGraceful T :=
  graceful_of_realizesPattern (labeling F a b move source closed) realized

end GracefulTrees.Transfer
