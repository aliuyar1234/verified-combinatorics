import ErdosGyarfas.Local

namespace ErdosGyarfas.DetourExample

open Local

/-- The first fourteen edges form the outer cycle. The other seven form a matching. -/
def ends (e : Fin 21) : Nat × Nat :=
  if e.val < 14 then (e.val, (e.val+1)%14)
  else let i := 2*(e.val-14); (i,(i+5)%14)

def incident (e : Fin 21) (x : Nat) := x = (ends e).1 ∨ x = (ends e).2

instance (e : Fin 21) (x : Nat) : Decidable (incident e x) := inferInstanceAs (Decidable (_ ∨ _))

def core : FinGraph 14 where
  adj u v := decide (u ≠ v) && (List.finRange 21).any (fun e => decide (incident e u ∧ incident e v))
  symm u v := by simp [and_comm, ne_comm]
  loopless u := by simp

def line : FinGraph 21 where
  adj e f := decide (e ≠ f ∧
    ((ends e).1 = (ends f).1 ∨ (ends e).1 = (ends f).2 ∨
     (ends e).2 = (ends f).1 ∨ (ends e).2 = (ends f).2))
  symm := by decide
  loopless e := by simp

theorem coreCubic : core.IsCubic := by
  unfold FinGraph.IsCubic
  decide

theorem coreHamiltonian : core.HasCycleOfLen 14 :=
  ⟨by decide, id, fun _ _ h => h, by decide⟩

private theorem smallIntersections :
    ∀ a b : Fin 21, a ≠ b →
    ((List.finRange 21).filter fun x => line.adj a x && line.adj b x).length ≤ 1 := by decide

theorem lineNoSquare : ¬line.HasCycleOfLen 4 := by
  rintro ⟨_,f,inj,adj⟩
  have h02 : f 0 ≠ f 2 := fun eq => (by decide : (0 : Fin 4) ≠ 2) (inj _ _ eq)
  have h13 : f 1 ≠ f 3 := fun eq => (by decide : (1 : Fin 4) ≠ 3) (inj _ _ eq)
  let ns := (List.finRange 21).filter fun x => line.adj (f 0) x && line.adj (f 2) x
  have inside {w} (e1 : Edge line (f 0) w) (e2 : Edge line (f 2) w) : w ∈ ns :=
    List.mem_filter.mpr ⟨List.mem_finRange _,by simp [e1,e2,Edge] at *⟩
  have one : f 1 ∈ ns := inside (adj 0) (reverse (show Edge line (f 1) (f 2) from adj 1))
  have three : f 3 ∈ ns := inside (reverse (show Edge line (f 3) (f 0) from adj 3)) (adj 2)
  have nd : [f 1,f 3].Nodup := by simp [List.nodup_cons,h13]
  have sub : [f 1,f 3] ⊆ ns := by
    intro x h
    simp at h
    rcases h with rfl | rfl <;> assumption
  have low : 2 ≤ ns.length := nd.length_le_of_subset sub
  exact Nat.not_le_of_gt low (smallIntersections _ _ h02)

private theorem cycleLengthLe {n L} {G : FinGraph n} (cycle : G.HasCycleOfLen L) : L ≤ n := by
  obtain ⟨_,f,inj,_⟩ := cycle
  have nd : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have he : f ⟨i,by simpa using hi⟩ = f ⟨j,by simpa using hj⟩ :=
      (List.getElem_ofFn hi).symm.trans (eq.trans (List.getElem_ofFn hj))
    exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ he))
  simpa using nd.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)

theorem lineNoTwentyEight : ¬line.HasCycleOfLen 28 :=
  fun h => (by decide : ¬28 ≤ 21) (cycleLengthLe h)

theorem lineFourRegular : ∀ v, line.deg v = 4 := by decide

private theorem share {e f : Fin 21} (edge : Edge line e f) :
    incident f (ends e).1 ∨ incident f (ends e).2 := by
  simpa [Edge,line,incident,or_assoc] using (of_decide_eq_true edge).2

private theorem adjacentAt {e f : Fin 21} (ne : e ≠ f) {v}
    (ev : incident e v) (fv : incident f v) : Edge line e f := by
  apply decide_eq_true
  refine ⟨ne,?_⟩
  unfold incident at ev fv
  grind

theorem lineClawFree : line.IsClawFree := by
  rintro ⟨u,f,inj,neighbors,apart⟩
  have conflict (i j : Fin 3) (ne : i ≠ j) {v} (h : incident (f i) v) (k : incident (f j) v) : False := by
    have e := adjacentAt (fun eq => ne (inj _ _ eq)) h k
    have hn := apart i j ne
    rw [show line.adj (f i) (f j) = true from e] at hn
    contradiction
  rcases share (neighbors 0) with h | h <;> rcases share (neighbors 1) with j | j <;>
    rcases share (neighbors 2) with k | k
  all_goals first | exact conflict 0 1 (by decide) h j | exact conflict 0 2 (by decide) h k
                  | exact conflict 1 2 (by decide) j k

end ErdosGyarfas.DetourExample
