import GrahamPebbling.FiberTransfer

namespace GrahamPebbling

/-- Retain the required stock already present at every site, and buy all
shortfalls from the designated source. The sites can use overlapping routes. -/
theorem supplementPacket {n} {G : FinGraph n} (s r : Fin n) (d : Fin n → Nat)
    (routes : ∀ v, Route G s v (d v)) (need C : Fin n → Nat) (win : G.RootSolvable need r)
    (pay : totalPebbles (fun v => 2^(d v)*(need v-(if v=s then 0 else C v))) ≤ C s) :
    G.RootSolvable C r := by
  let reserve := fun v => if v=s then 0 else min (C v) (need v)
  let missing := fun v => need v-reserve v
  let cost := fun v => 2^(d v)*missing v
  let input := fun v => together (pile s (cost v)) (pile v (reserve v))
  have split (v) : reserve v + missing v = need v := by simp only [reserve,missing]; split <;> omega
  have buy (v) : cost v = 2^(d v)*(need v-(if v=s then 0 else C v)) := by
    apply congrArg (fun k => 2^(d v)*k)
    simp only [missing,reserve]; by_cases eq : v=s <;> simp [eq] <;> omega
  have each (v) : Supplies G (input v) (pile v (need v)) := by
    have move := liftReach (routeBatch (routes v) (missing v)) (pile v (reserve v))
    refine ⟨_,move,?_⟩
    intro j; by_cases eq : j=v
    · simpa [eq,together,pile,Nat.add_comm] using Nat.le_of_eq (split v).symm
    · simp [eq,together,pile]
  have fits (j) : stockSum (List.finRange n) input j ≤ C j := by
    change totalPebbles (fun v => input v j) ≤ C j
    by_cases eq : j=s
    · subst j
      have same : (fun v => input v s) = cost := by
        funext v; by_cases h : v=s <;> simp [input,together,pile,reserve,h,Ne.symm]
      rw [same,funext buy]; exact pay
    · have same : (fun v => input v j) = pile j (reserve j) := by
        funext v; by_cases h : v=j <;> simp [input,together,pile,eq,h,Ne.symm]
      rw [same,Fiber.sumHit]; simpa [reserve,eq] using Nat.min_le_left (C j) (need j)
  obtain ⟨D,p,out⟩ := supplyFrom (supplySum (List.finRange n) each) fits
  have low (j) : need j ≤ D j := by
    have same : (fun v => pile v (need v) j) = pile j (need j) := by
      funext v; by_cases eq : v=j <;> simp [eq,pile,Ne.symm]
    have z := out j
    change totalPebbles (fun v => pile v (need v) j) ≤ D j at z
    simpa [same,Fiber.sumHit] using z
  obtain ⟨E,q,done⟩ := rootMonotone win low
  exact ⟨E,reachTrans p q,done⟩

/-- Several independent sites can pay for any prescribed number of pebbles
at the meeting vertex. A final route spends the collected pile at the root. -/
theorem meetPackets {n} {G : FinGraph n} (m r : Fin n) (last : Nat) (finish : Route G m r last)
    (legs units : Fin n → Nat) (ways : ∀ v, Route G v m (legs v)) (enough : 2^last ≤ totalPebbles units) :
    G.RootSolvable (fun v => 2^(legs v)*units v) r := by
  let stock := fun v => 2^(legs v)*units v
  have each (v) : Supplies G (pile v (stock v)) (pile m (units v)) :=
    ⟨_,routeBatch (ways v) _,fun _ => Nat.le_refl _⟩
  have eq : stockSum (List.finRange n) (fun v => pile v (stock v)) = stock := by
    funext j
    have same : (fun v => pile v (stock v) j) = pile j (stock j) := by
      funext v; by_cases h : v=j <;> simp [h,pile,Ne.symm]
    change totalPebbles (fun v => pile v (stock v) j) = _
    rw [same,Fiber.sumHit]
  obtain ⟨D,p,lo⟩ := supplySum (List.finRange n) each
  rw [eq] at p
  have atM := lo m
  change totalPebbles (fun v => pile m (units v) m) ≤ D m at atM
  simp only [pile,ite_true] at atM
  change totalPebbles units ≤ D m at atM
  have lastMove : G.RootSolvable (pile m (2^last)) r := ⟨_,by simpa using routeBatch finish 1,by simp [pile]⟩
  obtain ⟨E,q,done⟩ := rootMonotone lastMove (D := D) (fun v => by by_cases h : v=m <;> simp [pile,h] <;> omega)
  exact ⟨E,reachTrans p q,done⟩

end GrahamPebbling
