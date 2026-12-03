import KotzigP1F.Connected
import KotzigP1F.Symmetry

namespace KotzigP1F.Solution
namespace Cyclic

/-- Coordinates for a cyclic starter: translation by t fixes infinity and
takes colour c to c+t. The missing residue in the base starter is zero. -/
structure Model (q : Nat) [NeZero q] where
  mate : Fin q → Option (Fin q) → Option (Fin q)
  invol : ∀ c x, mate c (mate c x)=x
  disjoint : ∀ a b x, mate a x=mate b x → a=b
  connected : ∀ a b, a≠b → ConnectedPair (mate a) (mate b)
  hole : mate 0 none=some 0
  shift : ∀ t c x, (mate c x).map (·+t)=mate (c+t) (x.map (·+t))

variable {q : Nat} [NeZero q]

def Multiplier (F : Model q) (u : Fin q) :=
  ∀ c x, (F.mate c x).map (u*·) = F.mate (u*c) (x.map (u*·))

private def power (u : Fin q) : Nat → Fin q
  | 0 => 1
  | k+1 => u*(power u k)

private theorem power_preserves {F : Model q} {u} (h : Multiplier F u) (k) :
    Multiplier F (power u k) := by
  induction k with
  | zero =>
    intro c x
    have e : ((1:Fin q)*·) = id := funext (fun _ => by grind)
    simp [power,e,show (1:Fin q)*c=c by grind]
  | succ k ih =>
    intro c x
    have e : (power u (k+1)*·)=(u*·) ∘ (power u k*·) := by funext z; dsimp [power]; grind
    rw [e,← Option.map_map,ih,h,Option.map_map,← e]
    rw [show power u (k+1)*c=u*(power u k*c) by dsimp [power]; grind]

private theorem fixed {F : Model q} {u z : Fin q} (h : Multiplier F u)
    (nz : z≠0) (eq : u*z=z) : u=1 := by
  let S (x : Option (Fin q)) := x.map (u*·)=x
  have closed c (hc : u*c=c) (x) (hx : S x) : S (F.mate c x) := by
    change _ = _
    exact (h c x).trans (by rw [hc,show x.map (u*·)=x from hx])
  have all := F.connected 0 z (Ne.symm nz) S (closed 0 (by grind)) (closed z eq) none (some 1) rfl
  change some (u*1)=some 1 at all
  grind

-- Negating an edge x--y in colour zero and then shifting by x+y reproduces
-- that same edge. Edge-disjointness forces x+y=0.
private theorem antipodes {F : Model q} (h : Multiplier F (-1))
    {x y : Fin q} (edge : F.mate 0 (some x)=some y) : y= -x := by
  have neg := h 0 (some x)
  rw [edge] at neg
  have z : (-1:Fin q)*0=0 := by grind
  have negEdge : F.mate 0 (some (-x))=some (-y) := by
    simpa [z,show (-1:Fin q)*x= -x by grind, show (-1:Fin q)*y= -y by grind] using neg.symm
  have trans := F.shift (x+y) 0 (some (-x))
  rw [negEdge] at trans
  have e : F.mate (x+y) (some y)=some x := by
    simpa [show (0:Fin q)+(x+y)=x+y by grind,show -x+(x+y)=y by grind,
      show -y+(x+y)=x by grind] using trans.symm
  have rev : F.mate 0 (some y)=some x := by rw [←edge,F.invol]
  have := F.disjoint _ _ _ (e.trans rev.symm)
  grind

theorem excludes_negation (F : Model q) {d : Fin q} (hd : d≠0)
    (nonunit : ∀ t, d*t≠1) : ¬Multiplier F (-1) := by
  intro neg
  let S : Option (Fin q) → Prop
    | none => True
    | some x => ∃ t, d*t=x
  have closed (c : Fin q) (hc : ∃ t, d*t=c) (v) (hv : S v) : S (F.mate c v) := by
    obtain ⟨r,hr⟩ := hc
    cases v with
    | none =>
      have e : F.mate c none=some c := by
        have sh := F.shift c 0 none
        simpa [F.hole,show (0:Fin q)+c=c by grind] using sh.symm
      rw [e]; exact ⟨r,hr⟩
    | some x =>
      obtain ⟨s,hs⟩ := hv
      have sh := F.shift c 0 (some (x-c))
      simp only [Option.map_some,show x-c+c=x by grind,show (0:Fin q)+c=c by grind] at sh
      rw [← sh]
      cases edge : F.mate 0 (some (x-c)) with
      | none => trivial
      | some y =>
        have hy := antipodes neg edge
        exact ⟨r+r-s,by grind⟩
  obtain ⟨t,ht⟩ := F.connected 0 d (Ne.symm hd) S (closed 0 ⟨0,by grind⟩)
    (closed d ⟨1,by grind⟩) none (some 1) True.intro
  exact nonunit t ht

private def obstruction (q : Nat) [NeZero q] :=
  ∃ d : Fin q, d≠0 ∧ (∀ t, d*t≠1) ∧
    ∀ u : Fin q, Nat.gcd u.val q=1 → u≠1 → ∃ k : Fin q,
      power u k.val = -1 ∨ (power u k.val ≠ 1 ∧ ∃ z : Fin q, z≠0 ∧ power u k.val*z=z)

-- A short arithmetic certificate supplies the exponent and a fixed residue.
private theorem numeric_of_check {q : Nat} [NeZero q] (big : 7 ≤ q) (d : Fin q)
    (hd : d≠0) (hnu : ∀ i, d*i≠1)
    (check : ∀ u : Fin q, Nat.gcd u.val q=1 → u≠1 → ∃ k : Fin 7,
      let w := power u k.val
      let z := Fin.ofNat q (q / Nat.gcd (w.val-1) q)
      w = -1 ∨ (w≠1 ∧ z≠0 ∧ w*z=z)) : obstruction q := by
  refine ⟨d,hd,hnu,?_⟩
  intro u hu une
  obtain ⟨k,hk⟩ := check u hu une
  refine ⟨⟨k.val,by omega⟩,?_⟩
  rcases hk with minus|⟨ne,nz,fix⟩
  · exact .inl minus
  · exact .inr ⟨ne,_,nz,fix⟩

theorem only_trivial {F : Model q} (numeric : obstruction q) {u : Fin q}
    (unit : Nat.gcd u.val q=1) (mult : Multiplier F u) : u=1 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨d,hd,nonunit,h⟩ := numeric
  obtain ⟨k,hk|⟨hn,z,hz,fix⟩⟩ := h u unit ne
  · exact excludes_negation F hd nonunit (hk ▸ power_preserves mult k.val)
  · exact hn (fixed (power_preserves mult k.val) hz fix)

private theorem numeric63 : obstruction 63 :=
  numeric_of_check (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric65 : obstruction 65 :=
  numeric_of_check (by decide) 5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric69 : obstruction 69 :=
  numeric_of_check (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric75 : obstruction 75 :=
  numeric_of_check (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric77 : obstruction 77 :=
  numeric_of_check (by decide) 7 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric87 : obstruction 87 :=
  numeric_of_check (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric95 : obstruction 95 :=
  numeric_of_check (by decide) 5 (by decide) (by decide +kernel) (by decide +kernel)

private theorem numeric99 : obstruction 99 :=
  numeric_of_check (by decide) 3 (by decide) (by decide +kernel) (by decide +kernel)

/-- No nonidentity cyclic multiplier at any of the eight remaining orders ≤ 100. -/
theorem open_order_multiplier {q : Nat} [NeZero q] (F : Model q)
    (order : q=63 ∨ q=65 ∨ q=69 ∨ q=75 ∨ q=77 ∨ q=87 ∨ q=95 ∨ q=99)
    {u : Fin q} (unit : Nat.gcd u.val q=1) (mult : Multiplier F u) : u=1 := by
  apply only_trivial _ unit mult
  rcases order with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact numeric63
  · exact numeric65
  · exact numeric69
  · exact numeric75
  · exact numeric77
  · exact numeric87
  · exact numeric95
  · exact numeric99

/-- Realize the cyclic model from a perfect frozen factorization and any
coordinate bijection witnessing its translation action. -/
def ofFactorization {n q : Nat} [NeZero q] (F : OneFactorization n) (perfect : F.IsPerfect)
    (size : q=2*n-1) (encode : Option (Fin q) → Fin (2*n))
    (decode : Fin (2*n) → Option (Fin q))
    (ed : ∀ x, encode (decode x)=x) (de : ∀ x, decode (encode x)=x)
    (hole : decode (F.mate (Fin.cast size 0) (encode none))=some 0)
    (shift : ∀ t c x, (decode (F.mate (Fin.cast size c) (encode x))).map (·+t) =
      decode (F.mate (Fin.cast size (c+t)) (encode (x.map (·+t))))) : Model q where
  mate c x := decode (F.mate (Fin.cast size c) (encode x))
  invol := by intros; simp [ed,de,F.invol]
  disjoint := by
    intro a b x h
    have eq := F.disjoint _ _ (encode x) (by simpa [ed] using congrArg encode h)
    exact Fin.ext (congrArg (Fin.val (n := 2*n-1)) eq)
  connected := by
    intro a b ne S ha hb x y hx
    have hab : Fin.cast size a ≠ Fin.cast size b :=
      fun eq => ne (Fin.ext (congrArg (Fin.val (n := 2*n-1)) eq))
    obtain ⟨k,_,hk⟩ := perfect _ _ hab (encode x) (encode y)
    have visit j : S (decode (F.altWalk (Fin.cast size a) (Fin.cast size b) (encode x) j)) := by
      induction j with
      | zero => simpa [OneFactorization.altWalk,de] using hx
      | succ j ih =>
        rw [OneFactorization.altWalk]; split
        · simpa [ed] using ha _ ih
        · simpa [ed] using hb _ ih
    simpa [hk,de] using visit k
  hole := hole
  shift := shift

end Cyclic
end KotzigP1F.Solution
