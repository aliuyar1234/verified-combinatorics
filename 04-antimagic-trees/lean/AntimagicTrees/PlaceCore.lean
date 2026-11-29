import AntimagicTrees.PlainTrees
import AntimagicTrees.ForceLabels

namespace AntimagicTrees

theorem collect_appends {α β : Type} (vs : List α) (F G : α → List β) :
    (vs.flatMap (fun v => F v ++ G v)).Perm (vs.flatMap F ++ vs.flatMap G) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    simp only [List.flatMap_cons]
    apply (ih.append_left (F v++G v)).trans
    have swap : (G v++vs.flatMap F).Perm (vs.flatMap F++G v) := List.perm_append_comm
    simp only [List.append_assoc]
    simpa only [List.append_assoc] using (swap.append_right (vs.flatMap G)).append_left (F v)

def putBlocks {α β : Type} [DecidableEq α] (xs : List (α × List β)) (v : α) : List β :=
  xs.flatMap fun (w,b) => if v=w then b else []

theorem putBlocks_perm {n} {β : Type} (xs : List (Fin n × List β)) :
    ((List.finRange n).flatMap (putBlocks xs)).Perm (xs.flatMap Prod.snd) := by
  induction xs with
  | nil => simp [putBlocks]
  | cons e xs ih =>
    obtain ⟨w,b⟩ := e
    let f := fun v : Fin n => if v=w then b else []
    have single : ((List.finRange n).flatMap f).Perm b := by
      have split := (List.perm_cons_erase (List.mem_finRange w)).flatMap_right f
      have empty : ((List.finRange n).erase w).flatMap f = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro u hu
        have ne : u ≠ w := fun e => (List.nodup_finRange n).not_mem_erase (e ▸ hu)
        simp [f,ne]
      simpa [f,List.flatMap_cons,show ((List.finRange n).erase w).flatMap
        (fun v => if v=w then b else []) = [] from empty] using split
    change ((List.finRange n).flatMap fun v => f v ++ putBlocks xs v).Perm (b++xs.flatMap Prod.snd)
    exact (collect_appends _ _ _).trans (single.append ih)

private theorem sum_caps {α} (vs : List α) (sizes filled : α → Nat)
    (le : ∀ v ∈ vs, filled v ≤ sizes v) :
    (vs.map sizes).sum=(vs.map filled).sum + (vs.map fun v => sizes v-filled v).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := ih (fun x hx => le x (by simp [hx]))
    have lb := le v (by simp)
    simp only [List.map_cons,List.sum_cons]; omega

/-- Fill every unoccupied slot after a symmetric core has been installed. -/
theorem fill_capacities {q n} (capacity : Fin n → Nat) (size : ((List.finRange n).map capacity).sum=q-1) (odd : q%2=1) (used : List Nat)
    (ndUsed : used.Nodup) (sym : ∀ x ∈ used, 0<x ∧ x<q ∧ q-x∈used)
    (coresEven : used.length%2=0) (ts : List IndexTriple) (nd : (ts.flatMap tripleIndices).Nodup)
    (valid : ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p, x∉used ∧ q-x∉used)
    (prefixes : Fin n → List Nat) (part : ((List.finRange n).flatMap prefixes).Perm used)
    (fit : ∀ v, (prefixes v).length ≤ capacity v)
    (room : ∀ v, capacity v-(prefixes v).length≠1)
    (count : (((List.finRange n).map fun v => (capacity v-(prefixes v).length)%2).sum)/2 ≤ ts.length) :
    ∃ fill : Fin n → List Nat, (∀ v, (fill v).sum%q=0) ∧
      (∀ v, capacity v=(prefixes v++fill v).length) ∧
      ((List.finRange n).flatMap (fun v => prefixes v++fill v)).Perm ((List.range (q-1)).map (·+1)) := by
  let vs := List.finRange n
  let cap := fun v => capacity v-(prefixes v).length
  let nt := (vs.map fun v => cap v%2).sum
  let np := (vs.map fun v => pairSlots (cap v)).sum
  have total : used.length+(vs.map cap).sum=q-1 := by
    have len := part.length_eq
    rw [List.length_flatMap] at len
    have sum := sum_caps vs (fun v => capacity v) (fun v => (prefixes v).length)
      (fun v _ => fit v)
    change (vs.map fun a => (prefixes a).length).sum=used.length at len
    change (vs.map fun v => capacity v).sum =
      (vs.map fun v => (prefixes v).length).sum + (vs.map cap).sum at sum
    rw [len,size] at sum
    exact sum.symm
  have sums : (vs.map cap).sum=3*nt+2*np := slot_counts vs cap (fun v _ => room v)
  have even : nt=2*(nt/2) := by omega
  obtain ⟨t,p,tl,tok,pok,hpart⟩ := packets_of_indices odd used ndUsed sym
    ts.length (nt/2) count ts rfl nd valid
  have lp := hpart.length_eq
  simp [flatten_length_fixed t 3 (fun x hx => (tok x hx).1),
    flatten_length_fixed p 2 (fun x hx => (pok x hx).1)] at lp
  obtain ⟨fill,filled,sz⟩ := allocate_zero_packets vs (List.nodup_finRange _) cap
    (fun v _ => room v) q t p (tl.trans even.symm) (by omega) tok pok
  let B := fun v => prefixes v++fill v
  have fv (v) := sz v (List.mem_finRange v)
  have length (v) : capacity v=(B v).length := by
    simp [B,(fv v).1,cap]; have := fit v; omega
  have perm : (vs.flatMap B).Perm ((List.range (q-1)).map (·+1)) := by
    apply (collect_appends vs prefixes fill).trans
    have all := part.append filled
    exact all.trans (by simpa [List.append_assoc] using hpart)
  exact ⟨fill,fun v => (fv v).2,length,perm⟩

theorem fill_prefixes {q} (T : FinTree q) (r : Fin q) (odd : q%2=1) (used : List Nat)
    (ndUsed : used.Nodup) (sym : ∀ x ∈ used, 0<x ∧ x<q ∧ q-x∈used)
    (coresEven : used.length%2=0) (ts : List IndexTriple) (nd : (ts.flatMap tripleIndices).Nodup)
    (valid : ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p, x∉used ∧ q-x∉used)
    (prefixes : Fin q → List Nat) (part : ((List.finRange q).flatMap prefixes).Perm used)
    (fit : ∀ v, (prefixes v).length ≤ (children T r v).length)
    (room : ∀ v, (children T r v).length-(prefixes v).length≠1)
    (count : (((List.finRange q).map fun v => ((children T r v).length-(prefixes v).length)%2).sum)/2 ≤ ts.length) :
    ∃ fill : Fin q → List Nat, (∀ v, (fill v).sum%q=0) ∧
      (∀ v, (children T r v).length=(prefixes v++fill v).length) ∧
      ((List.finRange q).flatMap (fun v => prefixes v++fill v)).Perm ((List.range (q-1)).map (·+1)) := by
  exact fill_capacities _ (children_total T r) odd used ndUsed sym coresEven ts nd valid prefixes part fit room count

/-- An installed core leaves only empty slots, pairs and triples. Fill those slots,
    realize both incoming labels, and derive the frozen edge-graceful predicate. -/
theorem gracefulAt_from_swap_core {q} (T : FinTree q) (r a b : Fin q)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b) (odd : q%2=1) (sh : GadgetShape)
    (c : SwapCore) (hc : swappedCore q sh c) (distinct : c.alpha ≠ c.beta)
    (ts : List IndexTriple) (nd : (ts.flatMap tripleIndices).Nodup)
    (valid : ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p, x∉c.used ∧ q-x∉c.used)
    (prefixes : Fin q → List Nat)
    (part : ((List.finRange q).flatMap prefixes).Perm c.used)
    (fit : ∀ v, (prefixes v).length ≤ (children T r v).length)
    (room : ∀ v, (children T r v).length-(prefixes v).length ≠ 1)
    (count : (((List.finRange q).map fun v =>
      ((children T r v).length-(prefixes v).length)%2).sum)/2 ≤ ts.length)
    (ma : c.alpha ∈ prefixes (parent T r a)) (mb : c.beta ∈ prefixes (parent T r b))
    (first : (prefixes a).sum=c.firstChild) (second : (prefixes b).sum=c.secondChild)
    (other : ∀ v, v ≠ a → v ≠ b → (prefixes v).sum%q=0) : GracefulAt T r := by
  have coresEven : c.used.length%2=0 := by
    have sizes := hc.2.2.2.2.2.2.2.2.2
    cases sh <;> change (_,_,_) = (_,_,_) at sizes <;>
      simp only [Prod.mk.injEq] at sizes <;>
      simp [SwapCore.used, sizes.1, sizes.2.1, sizes.2.2]
  obtain ⟨fill,fv,length,perm⟩ := fill_prefixes T r odd c.used hc.1 hc.2.1 coresEven ts nd valid
    prefixes part fit room count
  let B := fun v => prefixes v++fill v
  obtain ⟨g,hg,ga,gb,gv⟩ := realize_two_values T r a b ar br ab _ _ distinct B length perm
    (List.mem_append_left _ ma) (List.mem_append_left _ mb)
  apply two_unary_swap_at hg ar br ab
  · rw [gv,ga,gb]
    have he := hc.2.2.1
    change (c.alpha+((prefixes a++fill a).sum))%q=c.beta
    rw [List.sum_append_nat,←Nat.add_assoc,first,Nat.add_mod,he,fv a]
    have hb := (g b).isLt
    rw [gb] at hb
    simp [Nat.mod_eq_of_lt hb]
  · rw [gv,ga,gb]
    have he := hc.2.2.2.1
    change (c.beta+((prefixes b++fill b).sum))%q=c.alpha
    rw [List.sum_append_nat,←Nat.add_assoc,second,Nat.add_mod,he,fv b]
    have ha := (g a).isLt
    rw [ga] at ha
    simp [Nat.mod_eq_of_lt ha]
  · intro v va vb
    simp [gv,B,Nat.add_mod,other v va vb,fv v,Nat.mod_eq_of_lt (g v).isLt]

end AntimagicTrees
