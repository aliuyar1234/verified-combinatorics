import TreePacking.Targets
import Std

namespace TreePacking.Catalog

abbrev Pattern := Nat → Nat → Bool
abbrev Edge (n : Nat) := Fin n × Fin n

def rows {n} (g : FinGraph n) (u : Fin n) :=
  ((List.finRange n).filter (fun v => decide (u.val < v.val) && g.adj u v)).map (u, ·)

def edges {n} (g : FinGraph n) := (List.finRange n).flatMap (rows g)

private theorem edgeLength {n} (g : FinGraph n) : (edges g).length = g.edgeCount := by
  unfold edges FinGraph.edgeCount
  suffices ∀ (l : List (Fin n)) (a : Nat), a + (l.flatMap (rows g)).length =
      l.foldl (fun acc u => acc +
        ((List.finRange n).filter (fun v => decide (u.val < v.val) && g.adj u v)).length) a by
    simpa using this (List.finRange n) 0
  intro l
  induction l with
  | nil => simp
  | cons u l ih => intro a; rw [List.foldl_cons, ← ih]; simp [rows, Nat.add_assoc]

private theorem edgeMem {n} (g : FinGraph n) {u v : Fin n} (h : u < v) (e : g.adj u v = true) :
    (u,v) ∈ edges g := by
  apply List.mem_flatMap.mpr
  refine ⟨u, List.mem_finRange _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange _, by change u.val < v.val at h; simp [e,h]⟩, rfl⟩

theorem cover {α : Type} [DecidableEq α] {s t : List α} (hs : s.Nodup)
    (sub : s ⊆ t) (hlen : t.length ≤ s.length) : t ⊆ s := by
  intro x hx
  apply Classical.byContradiction
  intro h
  have d := (List.nodup_cons.mpr ⟨h, hs⟩).length_le_of_subset (l₂ := t)
    (by intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact sub ha)
  simp at d
  omega

theorem crossing {n} {g : FinGraph n} (conn : g.IsConnected)
    (s : List (Fin n)) (x y : Fin n) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ u ∈ s, ∃ v ∉ s, g.adj u v = true := by
  have walk := conn x y
  induction walk with
  | refl => contradiction
  | @step a b c hab _ ih =>
    by_cases hb : b ∈ s
    · exact ih hb hy
    · exact ⟨a,hx,b,hb,hab⟩

structure Partial {n} (g : FinGraph n) (k : Nat) (p : Pattern) where
  seen : List (Fin n)
  spare : List (Edge n)
  label : Fin n → Nat
  nodup : seen.Nodup
  size : seen.length = k
  budget : spare.length + k = n
  bound : ∀ x ∈ seen, label x < k
  inj : ∀ x ∈ seen, ∀ y ∈ seen, label x = label y → x = y
  used : ∀ u v, g.adj u v = true → (u,v) ∉ spare → (v,u) ∉ spare →
    u ∈ seen ∧ v ∈ seen ∧ p (label u) (label v) = true

private def start {n} (g : FinGraph n) (tree : g.IsTree) (p : Pattern) : Partial g 1 p where
  seen := [⟨0, by have := tree.2; omega⟩]
  spare := edges g
  label := fun _ => 0
  nodup := by simp
  size := rfl
  budget := by rw [edgeLength]; exact tree.2
  bound := by simp
  inj := by simp_all
  used := by
    intro u v e h₁ h₂
    have ne : u ≠ v := by rintro rfl; rw [g.loopless] at e; contradiction
    by_cases h : u < v
    · exact False.elim (h₁ (edgeMem g h e))
    · exact False.elim (h₂ (edgeMem g (by omega) (by rwa [g.symm])))

structure Transition (k : Nat) (p : Pattern) (parent : Fin k) (q : Pattern) where
  ren : Fin (k+1) → Fin (k+1)
  inj : ∀ a b, ren a = ren b → a = b
  old : ∀ a b : Fin k, p a b = true → q (ren a.castSucc) (ren b.castSucc) = true
  newF : q (ren parent.castSucc) (ren (Fin.last k)) = true
  newR : q (ren (Fin.last k)) (ren parent.castSucc) = true

private theorem advance {n k} {g : FinGraph n} {p : Pattern}
    (s : Partial g k p) (conn : g.IsConnected) (hk : 0 < k) (hn : k < n)
    {P : Type} (catalog : P → Pattern)
    (step : ∀ a : Fin k, ∃ j, Nonempty (Transition k p a (catalog j))) :
    ∃ j, Nonempty (Partial g (k+1) (catalog j)) := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (by rw [s.size]; exact hk)
  have unseen : ∃ y, y ∉ s.seen := by
    apply Classical.byContradiction
    intro h
    have le := (List.nodup_finRange n).length_le_of_subset (l₂ := s.seen)
      (by intro a _; exact Classical.byContradiction (fun ha => h ⟨a,ha⟩))
    simp [s.size] at le
    omega
  obtain ⟨y,hy⟩ := unseen
  obtain ⟨u,hu,v,hv,e⟩ := crossing conn s.seen x y hx hy
  let a : Fin k := ⟨s.label u,s.bound u hu⟩
  obtain ⟨j,⟨tr⟩⟩ := step a
  have dis : (u,v) ∈ s.spare ∨ (v,u) ∈ s.spare := by
    by_cases h : (u,v) ∈ s.spare
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction (fun h' => hv (s.used u v e h h').2.1))
  let removed := if (u,v) ∈ s.spare then (u,v) else (v,u)
  have mem : removed ∈ s.spare := by dsimp [removed]; split <;> simp_all
  have orient : removed = (u,v) ∨ removed = (v,u) := by dsimp [removed]; split <;> simp
  let raw (w : Fin n) : Fin (k+1) :=
    if h : w ∈ s.seen then ⟨s.label w, by have := s.bound w h; omega⟩ else Fin.last k
  have rawOld (w) (hw : w ∈ s.seen) : raw w = (⟨s.label w,s.bound w hw⟩ : Fin k).castSucc := by
    simp [raw,hw,Fin.castSucc]
  have rawNew : raw v = Fin.last k := by simp [raw,hv]
  refine ⟨j,⟨{seen := v :: s.seen, spare := s.spare.erase removed, label := fun w => tr.ren (raw w),
              nodup := List.nodup_cons.mpr ⟨hv,s.nodup⟩, size := by simp [s.size],
              budget := by rw [List.length_erase_of_mem mem]; have := s.budget; omega,
              bound := fun w _ => (tr.ren (raw w)).isLt, inj := ?_, used := ?_}⟩⟩
  · intro b hb c hc eq
    have eq' := congrArg Fin.val (tr.inj _ _ (Fin.ext eq))
    rcases List.mem_cons.mp hb with eb | hbs <;> rcases List.mem_cons.mp hc with ec | hcs
    · exact eb.trans ec.symm
    · subst b; rw [rawNew,rawOld _ hcs] at eq'; have := s.bound c hcs; simp at eq'; omega
    · subst c; rw [rawNew,rawOld _ hbs] at eq'; have := s.bound b hbs; simp at eq'; omega
    · rw [rawOld _ hbs,rawOld _ hcs] at eq'
      exact s.inj _ hbs _ hcs eq'
  · intro b c bc bc₁ bc₂
    by_cases h : (b,c) = (u,v)
    · cases h; exact ⟨by simp [hu],by simp,by rw [rawOld _ hu,rawNew]; exact tr.newF⟩
    by_cases h' : (b,c) = (v,u)
    · cases h'; exact ⟨by simp,by simp [hu],by rw [rawOld _ hu,rawNew]; exact tr.newR⟩
    have ne₁ : (b,c) ≠ removed := by rcases orient with he | he <;> simp_all
    have ne₂ : (c,b) ≠ removed := by
      intro he
      rcases orient with ho | ho <;> rw [ho] at he <;> cases he <;> contradiction
    obtain ⟨hb,hc,old⟩ := s.used b c bc
      (fun hm => bc₁ ((List.mem_erase_of_ne ne₁).mpr hm))
      (fun hm => bc₂ ((List.mem_erase_of_ne ne₂).mpr hm))
    exact ⟨by simp [hb],by simp [hc],by rw [rawOld _ hb,rawOld _ hc]; exact tr.old _ _ old⟩

structure Copy {n} (g : FinGraph n) (p : Pattern) where
  label : Fin n → Fin n
  inj : ∀ u v, label u = label v → u = v
  edge : ∀ u v, g.adj u v = true → p (label u) (label v) = true

theorem classify {N} (count : Nat → Nat) (pat : (k : Nat) → Fin (count k) → Pattern)
    (one : Fin (count 1))
    (grow : ∀ k, 0 < k → k < N → ∀ (i : Fin (count k)) (a : Fin k),
      ∃ j, Nonempty (Transition k (pat k i) a (pat (k+1) j)))
    {n} (hn : n ≤ N) (g : FinGraph n) (ht : g.IsTree) :
    ∃ i, Nonempty (Copy g (pat n i)) := by
  have part : ∀ k, 0 < k → k ≤ n → ∃ i, Nonempty (Partial g k (pat k i)) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ bound
      cases k with
      | zero => exact ⟨one,⟨start g ht _⟩⟩
      | succ k =>
        obtain ⟨i,⟨s⟩⟩ := ih (by omega) (by omega)
        exact advance s ht.1 (by omega) (by omega) _ (grow _ (by omega) (by omega) i)
  obtain ⟨i,⟨s⟩⟩ := part n (by have := ht.2; omega) (by omega)
  have allSeen (v : Fin n) : v ∈ s.seen :=
    cover s.nodup (t := List.finRange n) (by intro w _; exact List.mem_finRange w)
      (by simp [s.size]) (List.mem_finRange v)
  have empty : s.spare = [] := List.length_eq_zero_iff.mp (by have := s.budget; omega)
  exact ⟨i,⟨{label := fun v => ⟨s.label v,s.bound _ (allSeen _)⟩,
              inj := fun u v h => s.inj _ (allSeen _) _ (allSeen _) (congrArg Fin.val h),
              edge := fun u v e => (s.used u v e (by simp [empty]) (by simp [empty])).2.2}⟩⟩

end TreePacking.Catalog
