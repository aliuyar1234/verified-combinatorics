import GrahamPebbling.Defs

namespace GrahamPebbling

variable {n : Nat} {G : FinGraph n}

/-- A pile with no other pebbles. -/
def pile (v : Fin n) (k : Nat) : Fin n → Nat := fun x => if x = v then k else 0

/-- Pointwise addition of independent supplies. -/
def together (A B : Fin n → Nat) : Fin n → Nat := fun x => A x + B x

theorem reachTrans {A B D} (h : G.PebbleReach A B) (k : G.PebbleReach B D) :
    G.PebbleReach A D := by
  induction h with
  | refl => exact k
  | step h _ ih => exact .step h (ih k)

theorem liftReach {A B} (h : G.PebbleReach A B) (D) :
    G.PebbleReach (together A D) (together B D) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    apply FinGraph.PebbleReach.step _ ih
    obtain ⟨u,v,e,hu,ha,hb,hx⟩ := h
    refine ⟨u,v,e,?_,?_,?_,?_⟩
    · simp only [together]; omega
    · simp only [together, ha]; omega
    · simp only [together, hb]; omega
    · intro w hwu hwv
      simp [together, hx w hwu hwv]

private theorem togetherComm (A B : Fin n → Nat) : together A B = together B A := by
  funext x; exact Nat.add_comm _ _

private theorem combine {A B X Y} (h : G.PebbleReach A X) (k : G.PebbleReach B Y) :
    G.PebbleReach (together A B) (together X Y) := by
  apply reachTrans (liftReach h B)
  rw [togetherComm X B, togetherComm X Y]
  exact liftReach k X

private theorem splitPile (v : Fin n) (a b : Nat) :
    pile v (a+b) = together (pile v a) (pile v b) := by
  funext x; by_cases hx : x = v <;> simp [pile, together, hx]

private theorem oneMove {u v : Fin n} (e : G.adj u v = true) :
    G.PebbleReach (pile u 2) (pile v 1) := by
  have huv : u ≠ v := by intro h; subst v; simp [G.loopless] at e
  apply FinGraph.PebbleReach.step _ (.refl _)
  refine ⟨u,v,e,?_,?_,?_,?_⟩
  · simp [pile]
  · simp [pile,huv]
  · simp [pile,Ne.symm huv]
  · intro w a b; simp [pile,a,b]

theorem moveBatch {u v : Fin n} (e : G.adj u v = true) (k : Nat) :
    G.PebbleReach (pile u (2*k)) (pile v k) := by
  induction k with
  | zero =>
    have eq : pile u 0 = pile v 0 := by funext x; simp [pile]
    rw [eq]; exact .refl _
  | succ k ih =>
    rw [Nat.mul_succ,splitPile u,splitPile v]
    exact combine ih (oneMove e)

/-- A walk indexed by its number of edges. -/
inductive Route (G : FinGraph n) : Fin n → Fin n → Nat → Prop where
  | nil (v) : Route G v v 0
  | cons {u v w k} : G.adj u v = true → Route G v w k → Route G u w (k+1)

/-- The exact payment for transporting a batch along one walk. -/
theorem routeBatch {s m d} (p : Route G s m d) (k : Nat) :
    G.PebbleReach (pile s (2^d*k)) (pile m k) := by
  induction p with
  | nil => simp; exact .refl _
  | cons e _ ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^_) 2, Nat.mul_assoc]
    exact reachTrans (moveBatch e _) ih

/-- Supplement an auxiliary pile from the stack, then move the batch to the meeting vertex. -/
theorem subsidizedPacket {s u m a b} (first : Route G s u a) (second : Route G u m b)
    (stock k : Nat) (limit : stock ≤ 2^b*k) :
    G.PebbleReach (together (pile s (2^a*(2^b*k-stock))) (pile u stock)) (pile m k) := by
  apply reachTrans (liftReach (routeBatch first _) (pile u stock))
  rw [← splitPile, Nat.sub_add_cancel limit]
  exact routeBatch second k

/-- Multiple packets can share vertices and edges when their initial supplies are disjoint. -/
theorem joinPackets {A B : Fin n → Nat} {m a b}
    (h : G.PebbleReach A (pile m a)) (k : G.PebbleReach B (pile m b)) :
    G.PebbleReach (together A B) (pile m (a+b)) := by
  rw [splitPile]; exact combine h k

/-- Finish a set of packets at the root, allowing arbitrary unused pebbles. -/
theorem finishPackets {A : Fin n → Nat} {m r d} (p : Route G m r d)
    (h : G.PebbleReach A (pile m (2^d))) (rest : Fin n → Nat) :
    G.RootSolvable (together A rest) r := by
  have last := routeBatch p 1
  rw [Nat.mul_one] at last
  refine ⟨_, liftReach (reachTrans h last) rest, ?_⟩
  simp [together,pile]

theorem reachableAtMonotone {C D : Fin n → Nat} {r t} (h : G.RootReachableAt C r t)
    (le : ∀ v, C v ≤ D v) : G.RootReachableAt D r t := by
  let rest := fun v => D v - C v
  have split : D = together C rest := by
    funext v; simp only [together,rest]; have := le v; omega
  obtain ⟨B,path,k⟩ := h
  rw [split]
  exact ⟨_, liftReach path rest, by simp only [together]; omega⟩

theorem rootMonotone {C D : Fin n → Nat} {r} (h : G.RootSolvable C r)
    (le : ∀ v, C v ≤ D v) : G.RootSolvable D r := reachableAtMonotone h le

end GrahamPebbling
