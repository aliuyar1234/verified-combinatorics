import KotzigP1F.Defs

namespace KotzigP1F.Solution

private abbrev Vertex (n : Nat) := Fin (2*n)
private abbrev Color (n : Nat) := Fin (2*n-1)
abbrev MateTable (n : Nat) := Fin (2*n-1) → Fin (2*n) → Fin (2*n)

-- Iterate over numeric indices so evaluation does not build towers of Fin.succ.
private def allIndices (n : Nat) (f : Fin n → Bool) : Bool :=
  (List.range n).all (fun i => if h : i<n then f ⟨i,h⟩ else true)

private theorem allIndices_iff {n} (f : Fin n → Bool) :
    allIndices n f = true ↔ ∀ i, f i = true := by
  simp only [allIndices, List.all_eq_true, List.mem_range]
  constructor
  · intro h i
    simpa [i.isLt] using h i.val i.isLt
  · intro h i hi
    simpa [hi] using h ⟨i,hi⟩

local instance (priority := high) {n} {P : Fin n → Prop} [DecidablePred P] :
    Decidable (∀ i, P i) :=
  decidable_of_iff (allIndices n (fun i => decide (P i)) = true)
    (by simp [allIndices_iff])

-- For a fixed vertex x, store the colour reaching each neighbour.
private def inverseColumn {n} (m : MateTable n) (x : Vertex n) : Array Nat :=
  (List.range (2*n-1)).foldl (fun r i =>
    if h : i<2*n-1 then r.setIfInBounds (m ⟨i,h⟩ x).val i else r)
    (Array.replicate (2*n) 0)

def verifyColumn {n} (hn : 0<2*n) (m : MateTable n) (x : Vertex n) : Bool :=
  let r := inverseColumn m x
  let index (y : Vertex n) : Color n :=
    ⟨(r[y.val]?.getD 0) % (2*n-1), Nat.mod_lt _ (by omega)⟩
  decide ((∀ c, m c (m c x)=x ∧ m c x≠x ∧ index (m c x)=c) ∧
    ∀ y, x≠y → m (index y) x=y)

private def pos {n} (hn : 0 < 2*n) (i : Nat) : Vertex n :=
  ⟨i % (2*n), Nat.mod_lt _ hn⟩

private def TourOK {n} (hn : 0 < 2*n) (m : MateTable n) (a b : Color n)
    (label index : Vertex n → Vertex n) :=
  (∀ x, label (index x) = x) ∧
  (∀ i, (if i.val%2=0 then m a (label i) else m b (label i)) = label (pos hn (i.val+1)))

private def scan {n} (m : MateTable n) (a b : Color n) (root : Vertex n) :
    Nat → Vertex n × Nat
  | 0 => (root, 0)
  | k+1 =>
    let (x, seen) := scan m a b root k
    (if k%2=0 then m a x else m b x, seen ||| 2^x.val)

def verifyPair {n} (hn : 0 < 2*n) (m : MateTable n) (a b : Color n) : Bool :=
  let root := pos hn 0
  let (last,seen) := scan m a b root (2*n)
  decide (last=root ∧ seen=2^(2*n)-1)

def verifyPairRow {n} (hn : 0 < 2*n) (m : MateTable n) (a : Color n) : Bool :=
  decide (∀ b, a ≠ b → verifyPair hn m a b = true)

/-- Check all matchings and one closed spanning walk per ordered pair. -/
def verifyP1F (n : Nat) (table : MateTable n) : Bool :=
  if hn : 0 < 2*n then
    decide (∀ x, verifyColumn hn table x = true) && decide (∀ a, verifyPairRow hn table a = true)
  else false

/-- A large certificate can discharge columns and colour pairs in separate
kernel reductions to limit peak memory. -/
theorem verifyP1F_of_checks {n} (hn : 0<2*n) (table : MateTable n)
    (columns : ∀ x, verifyColumn hn table x=true)
    (pairs : ∀ a, verifyPairRow hn table a=true) : verifyP1F n table=true := by
  simp [verifyP1F,hn,columns,pairs]

/-- Read a matrix with one natural number per colour, one digit per vertex,
and the mate of vertex zero in the least significant digit. -/
def packedTable (n bits : Nat) (rows : Array Nat) : MateTable n := fun c x =>
  let digit := ((rows[c.val]?.getD 0) >>> (x.val*bits)) % (2^bits)
  ⟨digit % (2*n), Nat.mod_lt _ (by have := x.isLt; omega)⟩

private theorem reach {n} (F : OneFactorization n) (hn : 0 < 2*n) (a b : Color n)
    (l r : Vertex n → Vertex n) (ok : TourOK hn F.mate a b l r)
    (x y : Vertex n) (he : (r x).val%2=0) :
    ∃ k, k < 2*n ∧ F.altWalk a b x k = y := by
  let i := (r x).val
  have walk (k : Nat) : F.altWalk a b x k = l (pos hn (i+k)) := by
    induction k with
    | zero =>
      have hp : pos hn (i+0) = r x := Fin.ext (by simp [pos, i, Nat.mod_eq_of_lt])
      exact hp ▸ (ok.1 x).symm
    | succ k ih =>
      let j := pos hn (i+k)
      have parity : j.val%2 = k%2 := by
        dsimp [j, pos, i]
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 n), Nat.add_mod, he]
        simp
      have next : pos hn (j.val+1) = pos hn (i+(k+1)) := by
        apply Fin.ext
        simp [j, pos, Nat.add_assoc]
      rw [OneFactorization.altWalk, ih]
      have step := ok.2 j
      rw [parity, next] at step
      exact step
  let j := (r y).val
  have hi : i < 2*n := (r x).isLt
  have hj : j < 2*n := (r y).isLt
  by_cases h : i ≤ j
  · refine ⟨j-i, by omega, ?_⟩
    rw [walk, Nat.add_sub_of_le h]
    have hp : pos hn j = r y := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [hp, ok.1]
  · refine ⟨2*n+j-i, by omega, ?_⟩
    rw [walk, Nat.add_sub_of_le (by omega)]
    have hp : pos hn (2*n+j) = r y := Fin.ext (by simp [pos, Nat.add_mod_left, Nat.mod_eq_of_lt hj, j])
    rw [hp, ok.1]

/-- An alternating cyclic ordering certifies reachability from every vertex. -/
theorem hamilton_of_tour {n} (F : OneFactorization n) (hn : 0 < 2*n)
    (a b : Fin (2*n-1)) (l : Fin (2*n) → Fin (2*n))
    (surj : ∀ x, ∃ i, l i = x)
    (step : ∀ i, (if i.val%2=0 then F.mate a (l i) else F.mate b (l i)) =
      l ⟨(i.val+1) % (2*n), Nat.mod_lt _ hn⟩) : F.IsHamiltonPair a b := by
  let r x := Classical.choose (surj x)
  have inv x : l (r x) = x := Classical.choose_spec (surj x)
  let rev (i : Vertex n) : Vertex n := ⟨2*n-1-i.val, by omega⟩
  have twice (i) : rev (rev i) = i := Fin.ext (by dsimp [rev]; omega)
  intro x y
  by_cases h : (r x).val%2=0
  · exact reach F hn a b l r ⟨inv,step⟩ x y h
  · refine reach F hn a b (fun i => l (rev i)) (fun z => rev (r z)) ?_ x y ?_
    · refine ⟨fun z => by simp [twice, inv], ?_⟩
      intro i
      let j := rev (pos hn (i.val+1))
      have nxt : pos hn (j.val+1) = rev i := by
        apply Fin.ext
        dsimp [rev, j, pos]
        by_cases hlast : i.val+1 = 2*n
        · simp [hlast, show 2*n-1+1=2*n by omega]
        · rw [Nat.mod_eq_of_lt (show i.val+1<2*n by omega), Nat.mod_eq_of_lt (show 2*n-1-(i.val+1)+1<2*n by omega)]
          omega
      have par : j.val%2 = i.val%2 := by
        dsimp [j, rev, pos]
        by_cases hlast : i.val+1 = 2*n
        · simp [hlast]; omega
        · rw [Nat.mod_eq_of_lt (show i.val+1<2*n by omega)]; omega
      have hs := step j
      change (if j.val%2=0 then _ else _) = l (pos hn (j.val+1)) at hs
      rw [nxt, par] at hs
      change (if i.val%2=0 then F.mate a (l (rev i)) else F.mate b (l (rev i))) = l j
      split <;> rename_i hi <;> simp [hi] at hs <;> rw [← hs, F.invol]
    · dsimp [rev]; omega

private theorem scan_spec {n} (F : OneFactorization n) (a b : Color n)
    (root : Vertex n) (k : Nat) :
    (scan F.mate a b root k).1 = F.altWalk a b root k ∧
    ∀ v : Vertex n, (scan F.mate a b root k).2.testBit v.val = true →
        ∃ j, j<k ∧ F.altWalk a b root j=v := by
  induction k with
  | zero => simp [scan, OneFactorization.altWalk]
  | succ k ih =>
    constructor
    · simp [scan, OneFactorization.altWalk, ih.1]
    · intro v h
      simp [scan, Nat.testBit_two_pow, ih.1] at h
      rcases h with prev|last
      · obtain ⟨j,hj,hv⟩ := ih.2 v prev
        exact ⟨j,by omega,hv⟩
      · exact ⟨k,by omega, Fin.ext last⟩

theorem verifyP1F_sound {n : Nat} {table : MateTable n} :
    verifyP1F n table = true → HasP1F n := by
  unfold verifyP1F
  split
  next hn =>
    intro h
    obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp h
    have rows := of_decide_eq_true hr
    let F : OneFactorization n := {
      mate := table
      invol := fun c x => ((of_decide_eq_true (rows x)).1 c).1
      no_fix := fun c x => ((of_decide_eq_true (rows x)).1 c).2.1
      disjoint := by
        intro a b x e
        have inv := (of_decide_eq_true (rows x)).1
        exact ((inv a).2.2).symm.trans (e ▸ (inv b).2.2)
      cover := fun x y ne => ⟨_, (of_decide_eq_true (rows x)).2 y ne⟩ }
    refine ⟨F, ?_⟩
    intro a b hab
    let root := pos hn 0
    have hpair := of_decide_eq_true (of_decide_eq_true hc a) b hab
    obtain ⟨last,mask⟩ := of_decide_eq_true hpair
    have spec := scan_spec F a b root (2*n)
    apply hamilton_of_tour F hn a b (fun i => F.altWalk a b root i.val)
    · intro x
      obtain ⟨j,hj,hx⟩ := spec.2 x (by
        change (scan table a b root (2*n)).2.testBit x.val=true
        rw [mask, Nat.testBit_two_pow_sub_one]; simp)
      exact ⟨⟨j,hj⟩,hx⟩
    · intro i
      change _ = F.altWalk a b root ((i.val+1)%(2*n))
      by_cases e : i.val+1=2*n
      · rw [e,Nat.mod_self]
        change _ = root
        change F.altWalk a b root (i.val+1) = root
        rw [e]; exact spec.1.symm.trans last
      · rw [Nat.mod_eq_of_lt (show i.val+1<2*n by omega), OneFactorization.altWalk]
  next => simp

end KotzigP1F.Solution
