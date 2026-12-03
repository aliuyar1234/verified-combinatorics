import KotzigP1F.Model
import KotzigP1F.Targets

namespace KotzigP1F.Solution.GK
variable {p : Nat} [NeZero p]

def mate (c : Fin p) : Option (Fin p) → Option (Fin p)
  | none => some c
  | some x => if x=c then none else some (c+c-x)

theorem invol (c : Fin p) (x) : mate c (mate c x)=x := by
  cases x <;> simp [mate] <;> split <;> simp_all <;> grind

theorem two_ne (hp : IsPrime p) (odd : p%2=1) : (2 : Fin p) ≠ 0 := by
  have h := hp.1
  intro eq
  have h2 : 2%p=0 := congrArg Fin.val eq
  rw [Nat.mod_eq_of_lt (by omega)] at h2
  contradiction

theorem nofix (hp : IsPrime p) (odd : p%2=1) (c : Fin p) (x) : mate c x ≠ x := by
  cases x with
  | none => simp [mate]
  | some x =>
    simp [mate]
    intro ne eq
    exact ne (prime_mul_cancel hp (two_ne hp odd) (show 2*x=2*c by grind))

theorem disjoint (hp : IsPrime p) (odd : p%2=1) (a b : Fin p) (x) :
    mate a x=mate b x → a=b := by
  cases x with
  | none => simp [mate]
  | some x =>
    simp only [mate]
    split <;> split <;> simp_all
    intro eq
    exact prime_mul_cancel hp (two_ne hp odd) (show 2*a=2*b by grind)

theorem cover (hp : IsPrime p) (odd : p%2=1) (x y : Option (Fin p)) (ne : x ≠ y) :
    ∃ c, mate c x=y := by
  cases x <;> cases y
  case none.none => contradiction
  case none.some y => exact ⟨y,rfl⟩
  case some.none x => exact ⟨x,by simp [mate]⟩
  case some.some x y =>
    obtain ⟨c,hc⟩ := fin_onto (fun u : Fin p => 2*u)
      (fun h => prime_mul_cancel hp (two_ne hp odd) h) (x+y)
    refine ⟨c, ?_⟩
    simp [mate]
    constructor <;> grind

def label (_hp : 2≤p) (odd : p%2=1) (i : Fin (p+1)) : Option (Fin p) :=
  if _ : i.val=0 then none else
  if _ : i.val=1 then some 0 else
  if h : i.val%2=0 then some ⟨i.val, by omega⟩ else
  some ⟨p+1-i.val, by omega⟩

theorem label_onto (hp : 2≤p) (odd : p%2=1) (x) : ∃ i, label hp odd i=x := by
  cases x with
  | none => exact ⟨⟨0,by omega⟩,rfl⟩
  | some x =>
    by_cases hz : x.val=0
    · exact ⟨⟨1,by omega⟩, by simp [label, Fin.ext_iff, hz]⟩
    by_cases he : x.val%2=0
    · exact ⟨⟨x.val,by omega⟩, by simp [label,hz,he,show x.val≠1 by omega]⟩
    · refine ⟨⟨p+1-x.val,by omega⟩, ?_⟩
      simp [label, show p+1-x.val ≠ 0 by omega, show p+1-x.val ≠ 1 by omega,
        show (p+1-x.val)%2 ≠ 0 by omega, Fin.ext_iff]
      omega

private theorem reflect_eq {c x y : Fin p} (ne : x ≠ c) (sum : x+y=c+c) :
    mate c (some x)=some y := by simp [mate,ne]; grind

theorem label_step (hp : 2≤p) (odd : p%2=1) (i : Fin (p+1)) :
    (if i.val%2=0 then mate 0 (label hp odd i) else mate 1 (label hp odd i)) =
    label hp odd ⟨(i.val+1)%(p+1), Nat.mod_lt _ (by omega)⟩ := by
  have one : (1 : Fin p).val=1 := Nat.mod_eq_of_lt (show 1<p by omega)
  have two : ((1:Fin p)+1).val=2 := by rw [Fin.val_add, one, Nat.mod_eq_of_lt (by omega)]
  by_cases last : i.val=p
  · simp [label,last,odd,show p≠0 by omega,show p≠1 by omega,mate,
      Fin.ext_iff,one]
  have small : i.val+1 < p+1 := by omega
  simp only [Nat.mod_eq_of_lt small]
  by_cases zero : i.val=0
  · simp [label,zero,mate]
  by_cases first : i.val=1
  · simp [label,first,mate, Fin.ext_iff,one,Fin.val_zero,Fin.val_sub,two,
      Nat.add_comm p 2, Nat.mod_eq_of_lt (show 2<p by omega)]
  by_cases even : i.val%2=0
  · simp [label,even,zero,first,show (i.val+1)%2≠0 by omega]
    apply reflect_eq
    · intro h; have h0 : i.val=0 := congrArg Fin.val h; omega
    · apply Fin.ext
      rw [Fin.val_add]
      change (i.val+(p-i.val))%p=(0+0 : Fin p).val
      simp [show i.val+(p-i.val)=p by omega]
  · simp [label,even,zero,first,show (i.val+1)%2=0 by omega]
    apply reflect_eq
    · intro h; have := congrArg Fin.val h; simp [one] at this; omega
    · apply Fin.ext
      rw [Fin.val_add,two]
      change ((p+1-i.val)+(i.val+1))%p=2
      rw [show p+1-i.val+(i.val+1)=2+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end KotzigP1F.Solution.GK

namespace KotzigP1F.Solution.GK
variable {p : Nat} [NeZero p]

private def affine (a d x : Fin p) := a+d*x

private theorem affine_inj (hp : IsPrime p) (a : Fin p) {d : Fin p} (hd : d ≠ 0)
    {x y} (h : affine a d x = affine a d y) : x=y := by
  unfold affine at h
  exact prime_mul_cancel hp hd (by grind)

private theorem conjugate (hp : IsPrime p) (a d c : Fin p) (hd : d≠0) (x) :
    mate (affine a d c) (x.map (affine a d)) = (mate c x).map (affine a d) := by
  cases x with
  | none => rfl
  | some x =>
    by_cases h : x=c
    · simp [h,mate]
    · have ne : affine a d x ≠ affine a d c := fun eq => h (affine_inj hp a hd eq)
      simp [mate,h,ne]
      unfold affine
      grind

def decode (i : Fin (p+1)) : Option (Fin p) :=
  if h : i.val<p then some ⟨i.val,h⟩ else none

def encode : Option (Fin p) → Fin (p+1)
  | none => ⟨p,by omega⟩
  | some x => ⟨x.val,by omega⟩

omit [NeZero p] in
theorem de (x : Option (Fin p)) : decode (encode x)=x := by
  cases x <;> simp [decode,encode]

omit [NeZero p] in
theorem ed (x : Fin (p+1)) : encode (decode x)=x := by
  unfold decode
  split <;> apply Fin.ext <;> dsimp [encode] <;> omega

theorem affine_tour (hp : IsPrime p) (odd : p%2=1) (a b : Fin p) (ne : a≠b) :
    ∃ l : Fin (p+1) → Option (Fin p), (∀ x, ∃ i, l i=x) ∧ ∀ i,
    (if i.val%2=0 then mate a (l i) else mate b (l i)) =
      l ⟨(i.val+1)%(p+1),Nat.mod_lt _ (by omega)⟩ := by
  let d := b-a
  have hd : d≠0 := by dsimp [d]; grind
  refine ⟨fun i => (label hp.1 odd i).map (affine a d), ?_, ?_⟩
  · intro x
    obtain ⟨z,hz⟩ : ∃ z, Option.map (affine a d) z=x := by
      cases x with
      | none => exact ⟨none,rfl⟩
      | some x =>
        obtain ⟨u,hu⟩ := fin_onto _ (fun e => affine_inj hp a hd e) x
        exact ⟨some u,by simp [hu]⟩
    obtain ⟨i,hi⟩ := label_onto hp.1 odd z
    exact ⟨i,by simp [hi,hz]⟩
  · intro i
    have h := congrArg (Option.map (affine a d)) (label_step hp.1 odd i)
    have h0 : affine a d 0=a := by unfold affine; grind
    have h1 : affine a d 1=b := by unfold affine d; grind
    split <;> rename_i he
    · rw [← h0, show affine (affine a d 0) d = affine a d by rw [h0], conjugate hp _ _ _ hd]
      simpa [he] using h
    · rw [← h1, conjugate hp _ _ _ hd]
      simpa [he] using h

end KotzigP1F.Solution.GK

namespace KotzigP1F.Solution

theorem p1f_gk_prime : Target_P1F_GK_Prime := by
  intro p hp odd
  have hp2 := hp.1
  letI : NeZero p := ⟨by omega⟩
  let n := (p+1)/2
  have size : 2*n=p+1 := by dsimp [n]; omega
  have colors : 2*n-1=p := by omega
  apply of_labelled_tours (n := n) (C := Fin p) (V := Option (Fin p)) (by omega)
    (Fin.cast colors) (fun h => Fin.ext (congrArg (Fin.val (n := p)) h))
    (fun c => ⟨Fin.cast colors.symm c,rfl⟩)
    (fun x => GK.decode (Fin.cast size x)) (fun y => Fin.cast size.symm (GK.encode y))
    GK.de (fun x => by simp [GK.ed]) GK.mate GK.invol (GK.nofix hp odd)
    (GK.disjoint hp odd) (GK.cover hp odd)
  intro a b ne
  obtain ⟨l,onto,step⟩ := GK.affine_tour hp odd a b ne
  refine ⟨fun i => l (Fin.cast size i), ?_, ?_⟩
  · intro x
    obtain ⟨i,hi⟩ := onto x
    exact ⟨Fin.cast size.symm i,hi⟩
  · intro i
    simpa [Fin.cast, size] using step (Fin.cast size i)

end KotzigP1F.Solution
