import AntimagicTrees.Allocate
import AntimagicTrees.FullPackingSmall
import AntimagicTrees.FiniteOrders

namespace AntimagicTrees

theorem full_index_packing (q : Nat) (odd : q%2=1) : fullPacking q := by
  by_cases low : q≤25
  · exact small_full_packing q low odd
  · have hq : 27≤q := by omega
    obtain ⟨alt,ts,count,nd,good⟩ := catalog_packings hq odd .threePairs
    let first : IndexTriple := if alt then (1,3,4) else (1,2,3)
    have idx : tripleIndices first = excluded .threePairs alt := by cases alt <;> rfl
    have valid : admissible q first = true := by cases alt <;> simp [first,admissible] <;> omega
    have fresh : ∀ x ∈ tripleIndices first, ∀ y ∈ ts.flatMap tripleIndices, x ≠ y := by
      intro x hx y hy e
      obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hy
      exact (good p hp).2 y hm (e ▸ idx ▸ hx)
    refine ⟨first::ts,?_,?_,?_⟩
    · cases alt <;> simp [excluded] at count ⊢ <;> omega
    · rw [List.flatMap_cons,List.nodup_append]
      exact ⟨by cases alt <;> decide,nd,fresh⟩
    · intro p hp
      rcases List.mem_cons.mp hp with e | h
      · exact e ▸ valid
      · exact (good p h).1

theorem plain_zero_blocks {α : Type} [DecidableEq α] (vs : List α) (nd : vs.Nodup) (q : Nat)
    (odd : q%2=1) (cap : α → Nat) (room : ∀ v ∈ vs, cap v≠1)
    (size : (vs.map cap).sum=q-1) :
    ∃ B : α → List Nat, (vs.flatMap B).Perm ((List.range (q-1)).map (·+1)) ∧
      ∀ v ∈ vs, (B v).length=cap v ∧ (B v).sum%q=0 := by
  let nt := (vs.map fun v => cap v%2).sum
  let np := (vs.map fun v => pairSlots (cap v)).sum
  have total : 3*nt+2*np=q-1 := (slot_counts vs cap room).symm.trans size
  have eq : nt=2*(nt/2) := by omega
  obtain ⟨idx,ilen,ind,iv⟩ := full_index_packing q odd
  obtain ⟨ts,ps,tlen,tok,pok,perm⟩ := packets_of_indices odd [] (by decide) (by simp)
    (((q-1)/2)/3) (nt/2) (by omega) idx ilen ind (fun p hp => ⟨iv p hp,by simp⟩)
  have l := perm.length_eq
  simp [flatten_length_fixed ts 3 (fun b h => (tok b h).1),
    flatten_length_fixed ps 2 (fun b h => (pok b h).1)] at l
  have plen : ps.length=np := by omega
  obtain ⟨B,all,ok⟩ := allocate_zero_packets vs nd cap room q ts ps (tlen.trans eq.symm) plen tok pok
  exact ⟨B,all.trans (by simpa using perm),ok⟩

theorem children_total {n} (T : FinTree n) (r : Fin n) :
    ((List.finRange n).map fun v => (children T r v).length).sum=n-1 := by
  have h := (children_partition T r (children T r) (fun _ => .refl _)).length_eq
  simpa [List.length_flatMap,nonroots,List.length_erase_of_mem (List.mem_finRange r)] using h

theorem edgeGraceful_without_unary {n} (T : FinTree n) (r : Fin n) (odd : n%2=1)
    (room : ∀ v, (children T r v).length≠1) : IsEdgeGraceful T := by
  obtain ⟨B,all,ok⟩ := plain_zero_blocks (List.finRange n) (List.nodup_finRange n) n odd
    (fun v => (children T r v).length) (fun v _ => room v) (children_total T r)
  exact edgeGraceful_of_zero_blocks T r B (fun v => (ok v (List.mem_finRange v)).1.symm) all
    (fun v => (ok v (List.mem_finRange v)).2)

private theorem exists_internal {n} (T : FinTree n) (hn : 3≤n) : ∃ r, 2≤T.deg r := by
  apply Classical.byContradiction
  intro no
  have small (v) : T.deg v ≤1 := by have h : ¬2 ≤ T.deg v := fun e => no ⟨v,e⟩; omega
  let r : Fin n := ⟨0,by omega⟩
  let c := fun v => (children T r v).length
  have root : c r ≤ 1 := by have hd := degree_children T r r; simp at hd; change (children T r r).length ≤ 1; rw [← hd]; exact small r
  have rest (v) (hv : v ∈ nonroots r) : c v=0 := by
    have he := degree_children T r v
    simp [(mem_nonroots ..).1 hv] at he
    have := small v
    change (children T r v).length=0
    omega
  have perm := (List.perm_cons_erase (List.mem_finRange r)).map c
  have sums := perm.sum_nat
  have hr : (nonroots r).map c = (nonroots r).map (fun _ => 0) := List.map_congr_left rest
  change ((List.finRange n).map c).sum = (c r :: (nonroots r).map c).sum at sums
  rw [hr, List.map_const', List.sum_cons, List.sum_replicate_nat] at sums
  have ht : ((List.finRange n).map c).sum=n-1 := children_total T r
  omega

/-- The Kaplan–Lev–Roditty odd-order baseline in the original graph representation. -/
theorem odd_at_most_one {n} (T : FinTree n) (odd : n%2=1) (hcount : T.deg2Count≤1) :
    IsEdgeGraceful T := by
  by_cases single : n=1
  · subst n; exact edgeGraceful_one T
  have hn : 3≤n := by omega
  let ds := (List.finRange n).filter fun v => T.deg v == 2
  have dl : ds.length≤1 := hcount
  have mem (v) : v ∈ ds ↔ T.deg v=2 := by simp [ds]
  cases e : ds with
  | nil =>
    obtain ⟨r,hr⟩ := exists_internal T hn
    apply edgeGraceful_without_unary T r odd
    intro v one
    have hd := degree_children T r v
    by_cases eq : v=r
    · subst v; simp [one] at hd; omega
    · simp [one,eq] at hd
      have bad := (mem v).2 hd
      simp [e] at bad
  | cons r tail =>
    have nil : tail=[] := by apply List.length_eq_zero_iff.mp; rw [e] at dl; simp only [List.length_cons] at dl; omega
    subst tail
    have hr := (mem r).1 (by simp [e])
    apply edgeGraceful_without_unary T r odd
    intro v one
    have hd := degree_children T r v
    by_cases eq : v=r
    · subst v; simp [one] at hd; omega
    · simp [one,eq] at hd
      have bad := (mem v).2 hd
      simp [e,eq] at bad

end AntimagicTrees
