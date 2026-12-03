import KotzigP1F.Connected
import KotzigP1F.PrimeGK

namespace KotzigP1F.Solution.GA
variable {p : Nat} [NeZero p]

abbrev V (p : Nat) := Bool × Fin p
abbrev C (p : Nat) [NeZero p] := Sum (Fin p) {d : Fin p // d≠0}

def inside (c : Fin p) (v : V p) : V p :=
  if v.2=c then (!v.1,c) else (v.1,c+c-v.2)

def cross (d : Fin p) (v : V p) : V p :=
  (!v.1, if v.1 then v.2-d else v.2+d)

def mate : C p → V p → V p
  | .inl c => inside c
  | .inr d => cross d.val

private theorem transitive (hp : IsPrime p) {d : Fin p} (hd : d≠0) {S : Fin p → Prop}
    (step : ∀ x, S x → S (x+d)) (x y) (hx : S x) : S y := by
  have hone : (1:Fin p).val=1 := Nat.mod_eq_of_lt hp.1
  have h (k : Nat) : S (x+d*Fin.ofNat p k) := by
    induction k with
    | zero => rw [show x+d*Fin.ofNat p 0=x by change x+d*0=x; grind]; exact hx
    | succ k ih =>
      have hk : Fin.ofNat p (k+1)=Fin.ofNat p k+1 := by rw [Fin.ofNat_add,hone]
      rw [hk, show x+d*(Fin.ofNat p k+1)=x+d*Fin.ofNat p k+d by grind]
      exact step _ ih
  obtain ⟨k,hk⟩ := fin_onto (fun t : Fin p => x+d*t)
    (fun eq => prime_mul_cancel hp hd (by grind)) y
  simpa [hk] using h k.val

private theorem reflections (hp : IsPrime p) (odd : p%2=1) {a b : Fin p} (ne : a≠b)
    {S : Fin p → Prop} (ha : ∀ x, S x → S (a+a-x)) (hb : ∀ x, S x → S (b+b-x)) :
    ∀ x y, S x → S y := by
  apply transitive hp (d := 2*(b-a))
  · intro h
    apply ne
    have : b-a=0 := prime_mul_cancel hp (GK.two_ne hp odd) (by grind)
    grind
  · intro x hx
    have e : x+2*(b-a)=b+b-(a+a-x) := by grind
    rw [e]; exact hb _ (ha _ hx)

private theorem reflect_closed {S : V p → Prop} {c : Fin p}
    (h : ∀ v, S v → S (inside c v)) (t x) (hx : S (t,x)) : S (t,c+c-x) := by
  by_cases e : x=c
  · simpa [e,show c+c-c=c by grind] using hx
  · simpa [inside,e] using h _ hx

private theorem inside_connected (hp : IsPrime p) (odd : p%2=1) {a b : Fin p}
    (ne : a≠b) : ConnectedPair (inside a) (inside b) := by
  rintro S ha hb ⟨s,x⟩ ⟨t,y⟩ hx
  have whole (t : Bool) := reflections hp odd ne (S := fun x => S (t,x))
    (reflect_closed ha t) (reflect_closed hb t)
  by_cases e : s=t
  · exact e ▸ whole s x y hx
  · have ha' := ha _ (whole s x a hx)
    have eq : (!s)=t := by cases s <;> cases t <;> simp_all
    exact whole t a y (by simpa [inside,eq] using ha')

private theorem mixed_connected (hp : IsPrime p) (odd : p%2=1) (c d : Fin p)
    (hd : d≠0) : ConnectedPair (inside c) (cross d) := by
  rintro S h g ⟨s,x⟩ ⟨t,y⟩ hx
  have toRight z (hz : S (false,z)) : S (true,z+d) := g _ hz
  have toLeft z (hz : S (true,z)) : S (false,z-d) := g _ hz
  have ne : c≠c-d := by grind
  have second z (hz : S (false,z)) : S (false,(c-d)+(c-d)-z) := by
    have e : (c-d)+(c-d)-z=(c+c-(z+d))-d := by grind
    rw [e]
    exact toLeft _ (reflect_closed h true _ (toRight _ hz))
  have whole := reflections hp odd ne (S := fun z => S (false,z)) (reflect_closed h false) second
  obtain ⟨z,hz⟩ : ∃ z, S (false,z) := by
    cases s
    · exact ⟨x,hx⟩
    · exact ⟨x-d,toLeft _ hx⟩
  cases t
  · exact whole z y hz
  · have e : y-d+d=y := by grind
    simpa [e] using toRight (y-d) (whole z (y-d) hz)

private theorem cross_connected (hp : IsPrime p) {d e : Fin p} (ne : d≠e) :
    ConnectedPair (cross d) (cross e) := by
  rintro S h g ⟨s,x⟩ ⟨t,y⟩ hx
  have toRight z (hz : S (false,z)) : S (true,z+d) := h _ hz
  have toLeft z (hz : S (true,z)) : S (false,z-e) := g _ hz
  have nd : d-e≠0 := by grind
  have step z (hz : S (false,z)) : S (false,z+(d-e)) := by
    rw [show z+(d-e)=z+d-e by grind]; exact toLeft _ (toRight _ hz)
  obtain ⟨z,hz⟩ : ∃ z, S (false,z) := by
    cases s
    · exact ⟨x,hx⟩
    · exact ⟨x-e,toLeft _ hx⟩
  have whole := transitive hp nd (S := fun z => S (false,z)) step z
  cases t
  · exact whole y hz
  · simpa [show y-d+d=y by grind] using toRight (y-d) (whole (y-d) hz)

theorem connected (hp : IsPrime p) (odd : p%2=1) (a b : C p) (ne : a≠b) :
    ConnectedPair (mate a) (mate b) := by
  cases a <;> cases b
  case inl.inl a b => exact inside_connected hp odd (fun h => ne (h ▸ rfl))
  case inl.inr a b => exact mixed_connected hp odd a b.val b.property
  case inr.inl a b =>
    intro S ha hb; exact mixed_connected hp odd b a.val a.property S hb ha
  case inr.inr a b => exact cross_connected hp (fun h => ne (congrArg Sum.inr (Subtype.ext h)))

end KotzigP1F.Solution.GA

namespace KotzigP1F.Solution.GA
variable {p : Nat} [NeZero p]

theorem invol (a : C p) (v : V p) : mate a (mate a v)=v := by
  obtain ⟨s,x⟩ := v
  cases a <;> cases s <;> simp [mate,inside,cross] <;> grind

theorem nofix (hp : IsPrime p) (odd : p%2=1) (a : C p) (v : V p) : mate a v≠v := by
  obtain ⟨s,x⟩ := v
  cases a with
  | inl c =>
    by_cases ne : x=c
    · cases s <;> simp [mate,inside,ne]
    cases s <;> simp [mate,inside,ne] <;> intro eq <;>
      exact ne (prime_mul_cancel hp (GK.two_ne hp odd) (show 2*x=2*c by grind))
  | inr d => cases s <;> simp [mate,cross]

private theorem separate {d : Fin p} (hd : d≠0) (c : Fin p) (v : V p) :
    inside c v ≠ cross d v := by
  obtain ⟨s,x⟩ := v
  cases s <;> simp [inside,cross] <;> grind

theorem disjoint (hp : IsPrime p) (odd : p%2=1) (a b : C p) (v : V p) :
    mate a v=mate b v → a=b := by
  cases a <;> cases b
  case inl.inl c e =>
    obtain ⟨s,x⟩ := v
    by_cases hc : x=c <;> by_cases he : x=e <;>
      cases s <;> simp_all [mate,inside] <;> intro eq <;>
      exact prime_mul_cancel hp (GK.two_ne hp odd) (show 2*c=2*e by grind)
  case inl.inr c d => exact fun eq => False.elim (separate d.property c v eq)
  case inr.inl d c => exact fun eq => False.elim (separate d.property c v eq.symm)
  case inr.inr d e =>
    obtain ⟨s,x⟩ := v
    intro h
    apply congrArg Sum.inr; apply Subtype.ext
    cases s <;> simp [mate,cross] at h <;> grind

theorem cover (hp : IsPrime p) (odd : p%2=1) (v w : V p) (ne : v≠w) : ∃ a, mate a v=w := by
  obtain ⟨s,x⟩ := v
  obtain ⟨t,y⟩ := w
  by_cases st : s=t
  · subst t
    have xy : some x≠some y := fun h => ne (congrArg (Prod.mk s) (Option.some.inj h))
    obtain ⟨c,hc⟩ := GK.cover hp odd _ _ xy
    simp [GK.mate] at hc
    exact ⟨.inl c,by simp [mate,inside,hc.1,hc.2]⟩
  have flip : (!s)=t := by cases s <;> cases t <;> simp_all
  by_cases xy : x=y
  · exact ⟨.inl x,by simp [mate,inside,flip,xy]⟩
  cases s
  · refine ⟨.inr ⟨y-x,by grind⟩, ?_⟩
    simp [mate,cross] at flip ⊢
    grind
  · refine ⟨.inr ⟨x-y,by grind⟩, ?_⟩
    simp [mate,cross] at flip ⊢
    grind

private def color (hp : 2≤p) (i : Fin (2*p-1)) : C p :=
  if h : i.val<p then .inl ⟨i.val,h⟩ else
    .inr ⟨⟨i.val+1-p,by omega⟩, fun e => by
      have z : i.val+1-p=0 := congrArg Fin.val e
      omega⟩

private def index (hp : 2≤p) : C p → Fin (2*p-1)
  | .inl c => ⟨c.val,by omega⟩
  | .inr d => ⟨p+d.val.val-1,by omega⟩

private theorem color_index (hp : 2≤p) (c : C p) : color hp (index hp c)=c := by
  cases c with
  | inl c => simp [index,color]
  | inr d =>
    have dv : d.val.val≠0 := fun h => d.property (Fin.ext h)
    simp [index,color,show ¬p+d.val.val-1<p by omega,Subtype.ext_iff,Fin.ext_iff]
    omega

private theorem index_color (hp : 2≤p) (i : Fin (2*p-1)) : index hp (color hp i)=i := by
  unfold color; split <;> apply Fin.ext <;> dsimp [index] <;> omega

private def vertex (i : Fin (2*p)) : V p :=
  if h : i.val<p then (false,⟨i.val,h⟩) else (true,⟨i.val-p,by omega⟩)

private def number (v : V p) : Fin (2*p) :=
  ⟨if v.1 then p+v.2.val else v.2.val, by split <;> omega⟩

omit [NeZero p] in
private theorem vn (v : V p) : vertex (number v)=v := by
  obtain ⟨s,x⟩ := v; cases s <;> simp [vertex,number]

omit [NeZero p] in
private theorem nv (i : Fin (2*p)) : number (vertex i)=i := by
  unfold vertex; split <;> apply Fin.ext <;> simp [number] <;> omega

theorem exists_ga (hp : IsPrime p) (odd : p%2=1) : HasP1F p := by
  let F : OneFactorization p := {
    mate := fun c x => number (mate (color hp.1 c) (vertex x))
    invol := by intros; simp [vn,invol,nv]
    no_fix := by
      intro c x h
      exact nofix hp odd _ _ (by simpa [vn] using congrArg vertex h)
    disjoint := by
      intro a b x h
      have hc := disjoint hp odd _ _ _ (by simpa [vn] using congrArg vertex h)
      simpa [index_color] using congrArg (index hp.1) hc
    cover := by
      intro x y h
      obtain ⟨c,hc⟩ := cover hp odd (vertex x) (vertex y)
        (fun e => h (by simpa [nv] using congrArg number e))
      exact ⟨index hp.1 c,by simp [color_index,hc,nv]⟩ }
  refine ⟨F, ?_⟩
  intro a b ne
  apply hamilton_of_connected F ne
  intro S ha hb x y hx
  have cn := connected hp odd (color hp.1 a) (color hp.1 b)
    (fun eq => ne (by simpa [index_color] using congrArg (index hp.1) eq))
  have transfer c (h : ∀ x, S x → S (F.mate c x)) v (hv : S (number v)) :
      S (number (mate (color hp.1 c) v)) := by simpa [F,vn] using h _ hv
  simpa [nv] using cn (fun v => S (number v)) (transfer a ha) (transfer b hb)
    (vertex x) (vertex y) (by simpa [nv] using hx)

end KotzigP1F.Solution.GA

namespace KotzigP1F.Solution
theorem p1f_ga_prime : Target_P1F_GA_Prime := by
  intro p hp odd
  letI : NeZero p := ⟨by have := hp.1; omega⟩
  exact GA.exists_ga hp odd
end KotzigP1F.Solution
