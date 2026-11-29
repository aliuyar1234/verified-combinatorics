import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay.OrbitInvariant

/-- Equivalence of the four partitions on the six named rows. -/
structure Action (A B : Board) where
  row : Fin 6 → Fin 6
  part : Fin 4 → Fin 4
  rowPerm : ((List.finRange 6).map row).Perm (List.finRange 6)
  partPerm : ((List.finRange 4).map part).Perm (List.finRange 4)
  rowInj : ∀ a b, row a = row b → a = b
  pattern : ∀ a b p, seedEntry A (row a) (part p) = seedEntry A (row b) (part p) ↔
    seedEntry B a p = seedEntry B b p

private def total {n} (f : Fin n → Nat) := ((List.finRange n).map f).sum

private theorem reindex {f g : Fin n → Nat} (σ : Fin n → Fin n)
    (perm : ((List.finRange n).map σ).Perm (List.finRange n)) (h : ∀ a, f (σ a) = g a) :
    total f = total g := by
  have p := (perm.map f).sum_nat
  simpa [total,List.map_map,Function.comp_def,h] using p.symm

-- Keep the invariant small. Only equality of the resulting numbers is used.
private def mix (x : Nat) :=
  let a := ((x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9) % 2^64
  let b := ((a ^^^ (a >>> 27)) * 0x94d049bb133111eb) % 2^64
  b ^^^ (b >>> 31)

private def memo {n} (f : Fin n → Nat) (i : Fin n) :=
  ((Array.ofFn f)[i.val]?.getD 0)

@[simp] private theorem memo_spec {f : Fin n → Nat} (i) : memo f i = f i := by
  simp [memo,i.isLt]

private def within (A : Board) (f : Fin 6 → Nat) (a : Fin 6) (p : Fin 4) :=
  total fun b : Fin 6 => if seedEntry A a p = seedEntry A b p then f b else 0

private theorem within_eq (T : Action A B) (f g : Fin 6 → Nat) (h : ∀ a, f (T.row a) = g a)
    (a p) : within A f (T.row a) (T.part p) = within B g a p := by
  apply reindex T.row T.rowPerm
  intro b
  simp only [T.pattern a b p,h]

private def cells (f : Fin 6 → Fin 4 → Nat) (a : Fin 6) (p : Fin 4) :=
  (((Array.ofFn fun j => Array.ofFn (f j))[a.val]?.getD #[])[p.val]?.getD 0)

@[simp] private theorem cells_spec (f : Fin 6 → Fin 4 → Nat) (a p) : cells f a p = f a p := by
  simp [cells,a.isLt,p.isLt]

private def initial (A : Board) (mark : Fin 6 → Nat) :=
  let sizes := cells (within A (fun _ => 1))
  let columns := memo fun p => total fun a => 8^(sizes a p)
  memo fun a => total (fun p => mix (columns p*16 + sizes a p)) + mark a

private theorem initial_eq (T : Action A B) (f g : Fin 6 → Nat) (mark : ∀ a,f (T.row a)=g a)
    (a : Fin 6) : initial A f (T.row a) = initial B g a := by
  have size := within_eq T (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  have col (p) : total (fun a => 8^(within A (fun _ => 1) a (T.part p))) =
      total (fun a => 8^(within B (fun _ => 1) a p)) := by
    apply reindex T.row T.rowPerm
    simp [size]
  simp only [initial,memo_spec,cells_spec,mark,Nat.add_left_inj]
  apply reindex T.part T.partPerm
  simp [col,size]

private def refineColors (A : Board) (colors : Fin 6 → Nat) :=
  let groups := cells (within A (fun b => mix (colors b)))
  let columns := memo fun p => total fun a => mix (groups a p)
  memo fun a => total fun p => mix (mix (columns p) + groups a p)

private theorem refine_eq (T : Action A B) (f g : Fin 6 → Nat) (h : ∀ a,f (T.row a)=g a)
    (a : Fin 6) : refineColors A f (T.row a) = refineColors B g a := by
  have group := within_eq T (fun b => mix (f b)) (fun b => mix (g b)) (fun a => congrArg mix (h a))
  have col (p) : total (fun a => mix (within A (fun b => mix (f b)) a (T.part p))) =
      total (fun a => mix (within B (fun b => mix (g b)) a p)) := by
    apply reindex T.row T.rowPerm
    simp [group]
  simp only [refineColors,memo_spec,cells_spec]
  apply reindex T.part T.partPerm
  simp [col,group]

def signature (A : Board) (mark : Fin 6 → Nat) : Nat :=
  let colors := refineColors A (refineColors A (initial A mark))
  mix (total fun a => mix (colors a))

private theorem signature_eq (T : Action A B) (f g : Fin 6 → Nat) (h : ∀ a,f (T.row a)=g a) :
    signature A f = signature B g := by
  apply congrArg mix
  apply reindex T.row T.rowPerm
  intro a
  exact congrArg mix (refine_eq T _ _ (refine_eq T _ _ (initial_eq T _ _ h)) a)

def unmarked (A : Board) := signature A fun _ => 0

def marked (A : Board) := total (fun a : Fin 6 => signature A (fun j => if j = a then 1 else 0))

theorem signatures_eq (T : Action A B) : unmarked A = unmarked B ∧ marked A = marked B := by
  refine ⟨signature_eq T _ _ (fun _ => rfl),?_⟩
  apply reindex T.row T.rowPerm
  intro a
  apply signature_eq T
  intro b
  have e : T.row b = T.row a ↔ b=a := ⟨T.rowInj b a,congrArg T.row⟩
  simp [e]

end RyserConjecture.Replay.OrbitInvariant
