import GrahamPebbling.FiberTransfer

namespace GrahamPebbling

private theorem pieces {n} {G : FinGraph n} {C D} (move : G.PebbleStep C D) :
    ∃ u v R, G.adj u v = true ∧ C = together (pile u 2) R ∧ D = together (pile v 1) R := by
  obtain ⟨u,v,e,k,hu,hv,oth⟩ := move
  have ne : u ≠ v := by intro eq; subst v; simp [G.loopless] at e
  let R := fun i => C i - pile u 2 i
  refine ⟨u,v,R,e,?_,?_⟩
  · funext i; by_cases q : i=u <;> simp [R,pile,together,q] <;> omega
  · funext i; by_cases a : i=u <;> by_cases b : i=v <;>
      simp_all [R,pile,together,Nat.add_comm]

private theorem splitOne {n} {G : FinGraph n} {u v : Fin n} (e : G.adj u v = true)
    {R X Y : Fin n → Nat} (eq : together (pile v 1) R = together X Y) (has : 1 ≤ X v) :
    ∃ A B, together (pile u 2) R = together A B ∧ G.PebbleReach A X ∧ G.PebbleReach B Y := by
  let Z := fun j => X j-pile v 1 j
  have xx : together (pile v 1) Z = X := by
    funext j; by_cases q : j=v <;> simp [together,Z,pile,q] <;> omega
  refine ⟨together (pile u 2) Z,Y,?_,xx ▸ liftReach (moveBatch e 1) Z,.refl _⟩
  funext j; have h := congrFun eq j; have k := congrFun xx j
  simp only [together] at *; omega

/-- Split the ancestry of two disjoint groups of final pebbles. -/
theorem splitReach {n} {G : FinGraph n} {C D} (p : G.PebbleReach C D) {X Y}
    (eq : D = together X Y) :
    ∃ A B, C = together A B ∧ G.PebbleReach A X ∧ G.PebbleReach B Y := by
  induction p generalizing X Y with
  | refl => exact ⟨X,Y,eq,.refl _,.refl _⟩
  | step m _ ih =>
    obtain ⟨X',Y',eq',p,q⟩ := ih eq
    obtain ⟨u,v,R,e,src,dst⟩ := pieces m
    have h := dst.symm.trans eq'
    by_cases has : 1 ≤ X' v
    · obtain ⟨A,B,split,a,b⟩ := splitOne e h has
      exact ⟨A,B,src.trans split,reachTrans a p,reachTrans b q⟩
    · have hv := congrFun h v; simp only [together,pile,ite_true] at hv
      have comm (A B : Fin n → Nat) : together A B = together B A := funext fun _ => Nat.add_comm ..
      obtain ⟨B,A,split,b,a⟩ := splitOne e (h.trans (comm _ _)) (by omega)
      exact ⟨A,B,(src.trans split).trans (comm _ _),reachTrans a p,reachTrans b q⟩

/-- When the other piles are bounded by an unsuccessful placement, every
delivered pebble needs its own independent payment from the chosen site. -/
theorem independentPayments {n} {G : FinGraph n} {r s : Fin n} {guard : Fin n → Nat}
    (fail : ¬G.RootSolvable guard r) (t : Nat) (C : Fin n → Nat)
    (others : ∀ v, v ≠ s → C v ≤ guard v) (h : G.RootReachableAt C r t) :
    (guard s+1)*t ≤ C s := by
  induction t generalizing C with
  | zero => simp
  | succ t ih =>
    obtain ⟨D,path,k⟩ := h
    let rest := fun v => D v-pile r 1 v
    have eq : D = together (pile r 1) rest := by
      funext v; by_cases e : v=r <;> simp [together,pile,rest,e] <;> omega
    obtain ⟨A,B,split,p,q⟩ := splitReach path eq
    have atS := congrFun split s
    have low (v) := congrFun split v
    simp only [together] at atS low
    have pay : guard s < A s := by
      apply Nat.lt_of_not_ge; intro small
      apply fail; apply rootMonotone (C := A) ⟨_,p,by simp [pile]⟩
      intro v; by_cases e : v=s
      · simpa [e] using small
      · have := others v e; have := low v; omega
    have more := ih B (fun v e => by have := others v e; have := low v; omega)
      ⟨_,q,by simp [rest,pile]; omega⟩
    rw [Nat.mul_succ]; omega

def afterMove {n} (C : Fin n → Nat) (u v j : Fin n) :=
  if j=u then C j-2 else if j=v then C j+1 else C j

def solveWithin {n} (G : FinGraph n) (r : Fin n) (C : Fin n → Nat) : Nat → Bool
  | 0 => decide (0 < C r)
  | k+1 => decide (0 < C r) || (List.finRange n).any fun u => decide (2 ≤ C u) &&
    (List.finRange n).any fun v => G.adj u v && solveWithin G r (afterMove C u v) k

theorem solveWithinComplete {n} {G : FinGraph n} {C D r} (p : G.PebbleReach C D)
    (got : 1 ≤ D r) (k) (fuel : totalPebbles C ≤ k) : solveWithin G r C k = true := by
  induction p generalizing k with
  | refl => cases k <;> simp [solveWithin] <;> first | omega | exact Or.inl got
  | @step A B _ m _ ih =>
    obtain ⟨u,v,R,e,src,dst⟩ := pieces m
    have a := congrArg totalPebbles src
    have b := congrArg totalPebbles dst
    rw [Fiber.totalAdd,Fiber.sumHit] at a b
    cases k with
    | zero => omega
    | succ k =>
      have more := ih got k (by omega)
      have ne : u≠v := by intro q; subst v; simp [G.loopless] at e
      have change : afterMove A u v = B := by
        funext j
        have aa := congrFun src j; have bb := congrFun dst j
        by_cases h : j=u <;> by_cases g : j=v <;> simp_all [afterMove,pile,together,Nat.add_comm]
      have pair : 2 ≤ A u := by rw [src]; simp [together,pile]
      apply Bool.or_eq_true_iff.mpr; right
      apply List.any_eq_true.mpr
      refine ⟨u,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨decide_eq_true pair,?_⟩⟩
      exact List.any_eq_true.mpr ⟨v,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨e,change ▸ more⟩⟩

end GrahamPebbling
