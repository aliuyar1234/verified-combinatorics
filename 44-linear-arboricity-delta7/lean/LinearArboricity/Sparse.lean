import LinearArboricity.Targets

namespace LinearArboricity.Solution

noncomputable def neighbors {n} (G : SimpleGraph n) (v : Fin n) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun u => decide (G.adj v u)

@[simp] private theorem mem_nbr {n} {G : SimpleGraph n} {u v} :
    u ∈ neighbors G v ↔ G.adj v u := by classical simp [neighbors]
private theorem distinct_nbr {n} (G : SimpleGraph n) (v) : (neighbors G v).Nodup :=
  (List.nodup_finRange n).filter _

private def link {n} (a b u v : Fin n) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def insertEdge {n} (G : SimpleGraph n) {a b : Fin n} (ne : a ≠ b) : SimpleGraph n where
  adj u v := G.adj u v ∨ link a b u v
  symm := by unfold link; grind [G.symm]
  loopless := by unfold link; grind [G.loopless]

theorem cycle_indices {n k} {G : SimpleGraph n} (hk : 3 ≤ k)
    (w : Fin k → Fin n) (inj : ∀ i j, i ≠ j → w i ≠ w j)
    (adj : ∀ i : Fin k, G.adj (w i) (w ⟨(i.val+1)%k, Nat.mod_lt _ (by omega)⟩)) (i : Fin k) :
    ∃ a b, G.adj (w i) (w a) ∧ G.adj (w i) (w b) ∧ w a ≠ w b := by
  let p : Fin k := ⟨if i.val = 0 then k-1 else i.val-1, by split <;> omega⟩
  let q : Fin k := ⟨(i.val+1)%k, Nat.mod_lt _ (by omega)⟩
  have hp : (p.val+1)%k = i.val := by
    simp only [p]
    split <;> rename_i he
    · rw [show k-1+1 = k by omega, Nat.mod_self, he]
    · rw [show i.val-1+1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have h := adj p
  rw [show (⟨_, _⟩ : Fin k) = i from Fin.ext hp] at h
  refine ⟨p, q, G.symm _ _ h, adj i, inj _ _ ?_⟩
  intro e
  have h := congrArg Fin.val e
  simp only [p, q] at h
  by_cases hh : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hh] at h
    split at h <;> omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at h
    split at h <;> omega

theorem cycle_neighbours {n k} {G : SimpleGraph n} (hk : 3 ≤ k)
    (w : Fin k → Fin n) (inj : ∀ i j, i ≠ j → w i ≠ w j)
    (adj : ∀ i : Fin k, G.adj (w i) (w ⟨(i.val+1)%k, Nat.mod_lt _ (by omega)⟩)) (i : Fin k) :
    ∃ a b, G.adj (w i) a ∧ G.adj (w i) b ∧ a ≠ b := by
  obtain ⟨p,q,hp,hq,ne⟩ := cycle_indices hk w inj adj i
  exact ⟨_,_,hp,hq,ne⟩

private theorem insertLinear {n} {F : SimpleGraph n} {a b : Fin n} (ne : a ≠ b)
    (lin : IsLinearForest F) (ca : (neighbors F a).length ≤ 1) (cb : (neighbors F b).length ≤ 1)
    (leaf : (neighbors F a).length = 0 ∨ (neighbors F b).length = 0) :
    IsLinearForest (insertEdge F ne) := by
  constructor
  · intro v
    by_cases va : v = a
    · subst v
      exact ⟨b :: neighbors F a, by simp; omega, by simp [insertEdge, link, ne]; grind⟩
    by_cases vb : v = b
    · subst v
      exact ⟨a :: neighbors F b, by simp; omega, by simp [insertEdge, link, Ne.symm ne]; grind⟩
    obtain ⟨L, hl, hm⟩ := lin.1 v
    exact ⟨L, hl, by simpa [insertEdge, link, va, vb] using hm⟩
  · rintro ⟨k, hk, w, inj, adj⟩
    have exclude (x y : Fin n) (ends : (x = a ∧ y = b) ∨ (x = b ∧ y = a))
        (zero : (neighbors F x).length = 0) (i : Fin k) : w i ≠ x := by
      intro wi
      obtain ⟨s,t,hs,ht,st⟩ := cycle_neighbours (G := insertEdge F ne) hk w inj adj i
      have none (z) : ¬ F.adj x z := by
        intro hz
        have := mem_nbr.mpr hz
        rw [List.length_eq_zero_iff.mp zero] at this
        contradiction
      change F.adj (w i) s ∨ link a b (w i) s at hs
      change F.adj (w i) t ∨ link a b (w i) t at ht
      unfold link at *
      grind
    apply lin.2
    refine ⟨k, hk, w, inj, fun i => ?_⟩
    rcases adj i with h | h
    · exact h
    · rcases leaf with ha | hb
      · have := exclude a b (Or.inl ⟨rfl,rfl⟩) ha
        unfold link at h
        grind
      · have := exclude b a (Or.inr ⟨rfl,rfl⟩) hb
        unfold link at h
        grind

private theorem incidentSum {n} (F : Fin 4 → SimpleGraph n) (v : Fin n)
    (disj : ∀ c d u w, (F c).adj u w → (F d).adj u w → c = d)
    (L : List (Fin n)) (covers : ∀ c u, (F c).adj v u → u ∈ L) :
    (neighbors (F 0) v).length + (neighbors (F 1) v).length +
      (neighbors (F 2) v).length + (neighbors (F 3) v).length ≤ L.length := by
  let colors : List (Fin 4) := [0,1,2,3]
  let all := colors.flatMap (fun c => neighbors (F c) v)
  have nd : all.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun c _ => distinct_nbr _ _, ?_⟩
    have dc : colors.Nodup := by decide
    exact dc.imp (by
      intro c d ne x hx y hy he
      subst y
      exact ne (disj _ _ _ _ (mem_nbr.mp hx) (mem_nbr.mp hy)))
  have le := nd.length_le_of_subset (l₂ := L) (by
    intro x hx
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
    exact covers _ _ (mem_nbr.mp hc))
  simpa [all, colors, Nat.add_assoc] using le

private theorem chooseColor (x y : Fin 4 → Nat)
    (hx : x 0 + x 1 + x 2 + x 3 ≤ 1) (hy : y 0 + y 1 + y 2 + y 3 ≤ 6) :
    ∃ c, x c ≤ 1 ∧ y c ≤ 1 ∧ (x c = 0 ∨ y c = 0) := by
  apply Classical.byContradiction
  intro h
  have bad (c : Fin 4) : ¬ (x c ≤ 1 ∧ y c ≤ 1 ∧ (x c = 0 ∨ y c = 0)) := fun hc => h ⟨c,hc⟩
  have := bad 0
  have := bad 1
  have := bad 2
  have := bad 3
  omega

/-- An edge at a vertex with at most one old neighbor extends a decomposition
if the other endpoint has at most six old neighbors. -/
theorem extendAtLowDegree {n} (G : SimpleGraph n) (a b : Fin n) (ne : a ≠ b)
    (missing : ¬ G.adj a b) (small : (neighbors G a).length ≤ 1) (room : (neighbors G b).length ≤ 6)
    (dec : LinearArboricityAtMost G 4) : LinearArboricityAtMost (insertEdge G ne) 4 := by
  obtain ⟨F, lin, sub, disj, cover⟩ := dec
  have bound v := incidentSum F v disj (neighbors G v) (fun c u hc => mem_nbr.mpr (sub c _ _ hc))
  obtain ⟨c, ca, cb, leaf⟩ := chooseColor (fun j => (neighbors (F j) a).length)
    (fun j => (neighbors (F j) b).length) (Nat.le_trans (bound _) small) (Nat.le_trans (bound _) room)
  let R (j : Fin 4) := if j = c then insertEdge (F j) ne else F j
  have spec (j u v) : (R j).adj u v ↔ (F j).adj u v ∨ (j = c ∧ link a b u v) := by
    by_cases hj : j = c <;> simp [R, hj, insertEdge]
  have old (u v) (h : G.adj u v) : ¬ link a b u v := by
    unfold link
    grind [G.symm]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = c
    · subst j; simpa [R] using insertLinear ne (lin c) ca cb leaf
    · simpa [R, hj] using lin j
  · intro j u v h
    rcases (spec ..).mp h with hh | ⟨_, hh⟩
    · exact Or.inl (sub _ _ _ hh)
    · exact Or.inr hh
  · intro i j u v hi hj
    have := (spec ..).mp hi
    have := (spec ..).mp hj
    grind
  · intro u v h
    rcases h with h | h
    · obtain ⟨j, hj⟩ := cover _ _ h
      exact ⟨j, (spec ..).mpr (Or.inl hj)⟩
    · exact ⟨c, (spec ..).mpr (Or.inr ⟨rfl,h⟩)⟩

/-- An ordering in which each vertex has at most two earlier neighbors. -/
def TwoDegenerateOrder {n} (G : SimpleGraph n) : Prop :=
  ∀ v, ∃ L : List (Fin n), L.length ≤ 2 ∧ ∀ u, G.adj v u → u.val < v.val → u ∈ L

/-- Every 2-degenerate graph of maximum degree seven admits four linear forests,
with vertices numbered in a degeneracy order. -/
theorem lac_twoDegenerate {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7)
    (order : TwoDegenerateOrder G) : LinearArboricityAtMost G 4 := by
  classical
  suffices go : ∀ fuel (E : List (Fin n × Fin n)), E.length = fuel →
      ∀ H : SimpleGraph n, (∀ u v, H.adj u v → G.adj u v) →
      (∀ u v, H.adj u v → (u,v) ∈ E) → LinearArboricityAtMost H 4 by
    let E := (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)
    exact go _ E rfl G (fun _ _ h => h) (by intro u v _; simp [E])
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro E len H sub cover
    by_cases existsEdge : ∃ u v, H.adj u v
    · let active := (List.finRange n).filter (fun u => decide (∃ v, H.adj u v))
      have spec u : u ∈ active ↔ ∃ v, H.adj u v := by simp [active]
      obtain ⟨u,v,huv⟩ := existsEdge
      let a := active.maxOn Fin.val (List.ne_nil_of_mem ((spec u).mpr ⟨v, huv⟩))
      obtain ⟨b, hab⟩ := (spec a).mp List.maxOn_mem
      have ne : a ≠ b := by intro e; exact H.loopless a (e ▸ hab)
      have earlier (z) (hz : H.adj a z) : z.val < a.val := by
        have le : z.val ≤ a.val := List.le_apply_maxOn_of_mem (f := Fin.val) ((spec z).mpr ⟨a,H.symm _ _ hz⟩)
        have hn : z ≠ a := by rintro rfl; exact H.loopless _ hz
        omega
      let D : SimpleGraph n := {
        adj := fun x y => H.adj x y ∧ ¬ link a b x y
        symm := by unfold link; grind [H.symm]
        loopless := fun v h => H.loopless v h.1 }
      have miss : ¬ D.adj a b := fun h => h.2 (Or.inl ⟨rfl,rfl⟩)
      have memb := cover _ _ hab
      have red := ih (E.erase (a,b)).length (by rw [List.length_erase_of_mem memb]; have := List.length_pos_of_mem memb; omega)
        (E.erase (a,b)) rfl D (fun _ _ h => sub _ _ h.1) (by
          intro x y h
          apply (List.mem_erase_of_ne _).mpr (cover _ _ h.1)
          intro e
          exact h.2 (Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))
      obtain ⟨A, alen, acov⟩ := order a
      obtain ⟨B, blen, bcov⟩ := deg b
      have nda : (b :: neighbors D a).Nodup :=
        List.nodup_cons.mpr ⟨fun h => miss (mem_nbr.mp h), distinct_nbr _ _⟩
      have ndb : (a :: neighbors D b).Nodup :=
        List.nodup_cons.mpr ⟨fun h => miss (D.symm _ _ (mem_nbr.mp h)), distinct_nbr _ _⟩
      have sa := nda.length_le_of_subset (l₂ := A) (by
        intro z hz
        have adj : H.adj a z := by
          rcases List.mem_cons.mp hz with rfl | h
          · exact hab
          · exact (mem_nbr.mp h).1
        exact acov _ (sub _ _ adj) (earlier _ adj))
      have sb := ndb.length_le_of_subset (l₂ := B) (by
        intro z hz
        apply bcov
        apply sub
        rcases List.mem_cons.mp hz with rfl | h
        · exact H.symm _ _ hab
        · exact (mem_nbr.mp h).1)
      have eq : insertEdge D ne = H := by
        have extG {X Y : SimpleGraph n} (he : ∀ u v, X.adj u v ↔ Y.adj u v) : X = Y := by
          cases X; cases Y; congr; funext u v; exact propext (he u v)
        apply extG
        simp only [insertEdge, D, link]
        grind [H.symm]
      rw [← eq]
      apply extendAtLowDegree D a b ne miss _ _ red <;> simp at sa sb <;> omega
    · have no (u v) : ¬ H.adj u v := fun h => existsEdge ⟨u,v,h⟩
      refine ⟨fun _ => H, fun _ => ⟨fun v => ⟨[], by simp, by grind⟩, ?_⟩,
        fun _ _ _ h => h, by grind, fun u v h => ⟨0,h⟩⟩
      rintro ⟨k, hk, w, _, adj⟩
      exact no _ _ (adj ⟨0, by omega⟩)

end LinearArboricity.Solution
