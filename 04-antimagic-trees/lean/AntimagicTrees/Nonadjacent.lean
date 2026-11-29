import AntimagicTrees.SitePlan
import AntimagicTrees.ChooseRoot

namespace AntimagicTrees

private def entries {q} {T : FinTree q} {r a b sh} (L : SitePlan T r a b sh) (c : SwapCore) :=
  [(a,[c.firstChild]),(b,[c.secondChild]),(L.p,c.firstBlock),(L.s,c.secondBlock),(L.h,c.host)]

private theorem entry_perm {q} {T : FinTree q} {r a b sh} (L : SitePlan T r a b sh) (c : SwapCore) :
    ((List.finRange q).flatMap (putBlocks (entries L c))).Perm c.used := by
  simpa [entries,SwapCore.used,List.append_assoc] using putBlocks_perm (entries L c)

private theorem entry_length {q} {T : FinTree q} {r a b sh} (L : SitePlan T r a b sh) (c : SwapCore)
    (lens : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh) (v : Fin q) :
    (putBlocks (entries L c) v).length=reservedSlots a b L.p L.s L.h v sh := by
  have l1 := congrArg Prod.fst lens
  have l2 := congrArg (fun x : Nat × Nat × Nat => x.2.1) lens
  have l3 := congrArg (fun x : Nat × Nat × Nat => x.2.2) lens
  simp only [entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,reservedSlots]
  dsimp only at l1 l2 l3
  have cond (w : Fin q) (xs : List Nat) : (if v=w then xs else []).length =
      (if v=w then xs.length else 0) := by split <;> rfl
  simp only [cond,List.length_cons,List.length_nil,Nat.zero_add,l1,l2,l3]
  omega

theorem budget_len (sh : GadgetShape) (c : SwapCore)
    (h : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh) :
    c.used.length=2*pairBudget sh := by
  cases sh <;> simp [widths] at h <;> simp [SwapCore.used,h,pairBudget,excluded]

private theorem plan_fits {q} {T : FinTree q} {r a b sh} (L : SitePlan T r a b sh) :
    2*pairBudget sh+1 ≤ q := by
  let c := catalogCore q sh false
  have lens : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh := by cases sh <;> rfl
  have le (v) := Nat.le_trans (Nat.le_of_eq (entry_length L c lens v)) (L.capacity v).1
  have count := (entry_perm L c).length_eq
  rw [List.length_flatMap,budget_len sh c lens] at count
  have total := children_total T r
  have bnd (xs : List (Fin q)) :
      (xs.map (fun v => (putBlocks (entries L c) v).length)).sum ≤
      (xs.map (fun v => (children T r v).length)).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih => simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (le v) ih
  have hn := r.isLt
  have small := bnd (List.finRange q)
  change (List.map (fun v => (putBlocks (entries L c) v).length) (List.finRange q)).sum = _ at count
  omega

theorem core_distinct {q sh c} (hc : swappedCore q sh c) : c.alpha ≠ c.beta := by
  have has : c.alpha ∈ c.used := by
    simp [SwapCore.used,hc.2.2.2.2.2.2.2.1]
  have ha := (hc.2.1 c.alpha has).2.1
  have hd := hc.2.1 c.firstChild (by simp [SwapCore.used])
  have modq := hc.2.2.1
  intro eq
  rw [← eq] at modq
  by_cases low : c.alpha+c.firstChild<q
  · rw [Nat.mod_eq_of_lt low] at modq; omega
  · have e : c.alpha+c.firstChild = q+(c.alpha+c.firstChild-q) := by omega
    rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at modq
    omega

theorem install_swap_plan_at {q} (T : FinTree q) (r a b : Fin q) (sh : GadgetShape)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (odd : q%2=1) (L : SitePlan T r a b sh)
    (exception : q≠11 ∨ sh≠.twoPairs ∨
      ((List.finRange q).map fun v => ((children T r v).length-
        reservedSlots a b L.p L.s L.h v sh)%2).sum=0) : GracefulAt T r := by
  obtain ⟨c,ts,hc,tl,nd,valid⟩ := nonadjacent_core_packing odd sh (plan_fits L)
  let F := putBlocks (entries L c)
  have widthsC : (c.firstBlock.length,c.secondBlock.length,c.host.length)=widths sh := hc.2.2.2.2.2.2.2.2.2
  have lens (v) : (F v).length=reservedSlots a b L.p L.s L.h v sh := entry_length L c widthsC v
  have apart := L.apart
  obtain ⟨ap,as',ah,bp,bs,bh⟩ := apart
  apply gracefulAt_from_swap_core T r a b ar br ab odd sh c hc (core_distinct hc) ts nd valid
    F (entry_perm L c) (fun v => Nat.le_trans (Nat.le_of_eq (lens v)) (L.capacity v).1)
    (fun v => by rw [lens]; exact (L.capacity v).2)
  · let vs := List.finRange q
    let rem := fun v => (children T r v).length-(F v).length
    let nt := (vs.map fun v => rem v%2).sum
    have sumLen (xs : List (Fin q)) :
        (xs.map (fun v => (children T r v).length)).sum=(xs.map (fun v => (F v).length)).sum+
          (xs.map rem).sum := by
      induction xs with
      | nil => simp
      | cons v xs ih =>
        have fit := Nat.le_trans (Nat.le_of_eq (lens v)) (L.capacity v).1
        simp only [List.map_cons,List.sum_cons,rem] at *
        omega
    have size := (entry_perm L c).length_eq
    rw [List.length_flatMap,budget_len sh c widthsC] at size
    change (vs.map (fun v => (F v).length)).sum = _ at size
    have eq := sumLen vs
    rw [children_total,size] at eq
    have remRoom (v) : rem v≠1 := by dsimp [rem]; rw [lens]; exact (L.capacity v).2
    have slot := slot_counts vs rem (fun v _ => remRoom v)
    change _ = 3*nt + _ at slot
    change nt/2 ≤ ts.length
    by_cases ex : q=11 ∧ sh=.twoPairs
    · have hz : nt=0 := by
        rcases exception with no | no | he
        · exact False.elim (no ex.1)
        · exact False.elim (no ex.2)
        · simpa only [nt,vs,rem,lens] using he
      omega
    · simp [ex] at tl; omega
  · have mem := hc.2.2.2.2.2.2.2.1
    simp [F,putBlocks,entries,L.parentA,mem]
  · have mem := hc.2.2.2.2.2.2.2.2.1
    by_cases same : sh=.twoPairs ∨ sh=.commonOdd <;>
      simpa [F,putBlocks,entries,L.parentB,same] using
        (by first | exact Or.inr (Or.inr (Or.inl (show _ from by simpa [same] using mem))) |
          exact Or.inr (Or.inr (Or.inr (Or.inl (show _ from by simpa [same] using mem)))) : _)
  · simp [F,putBlocks,entries,ab,ap,as',ah]
  · simp [F,putBlocks,entries,Ne.symm ab,bp,bs,bh]
  · intro v va vb
    have z1 := hc.2.2.2.2.1
    have z2 := hc.2.2.2.2.2.1
    have z3 := hc.2.2.2.2.2.2.1
    have zero (w : Fin q) (xs : List Nat) (hx : xs.sum%q=0) :
        (if v=w then xs else []).sum%q=0 := by split <;> simp_all
    simp only [F,putBlocks,entries,List.flatMap_cons,List.flatMap_nil,va,vb,↓reduceIte,
      List.nil_append,List.append_nil,List.sum_append_nat,Nat.add_mod,
      zero L.p _ z1,zero L.s _ z2,zero L.h _ z3,Nat.zero_add,Nat.zero_mod]

theorem install_swap_plan {q} (T : FinTree q) (r a b : Fin q) (sh : GadgetShape)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (odd : q%2=1) (L : SitePlan T r a b sh)
    (exception : q≠11 ∨ sh≠.twoPairs ∨
      ((List.finRange q).map fun v => ((children T r v).length-
        reservedSlots a b L.p L.s L.h v sh)%2).sum=0) : IsEdgeGraceful T := by
  exact (install_swap_plan_at T r a b sh ar br ab odd L exception).edgeGraceful

theorem rooted_nonadjacent_unary {q} (T : FinTree q) (r a b : Fin q) (odd : q%2=1)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (aa : (children T r a).length=1)
    (bb : (children T r b).length=1)
    (others : ∀ v, v≠a → v≠b → (children T r v).length≠1) (na : T.adj a b=false)
    (regular : q≠11) : IsEdgeGraceful T := by
  obtain ⟨sh,plans⟩ := choose_swap_plan T r a b odd ar br ab aa bb others na
  rcases plans with ⟨L⟩ | ⟨L⟩
  · exact install_swap_plan T r a b sh ar br ab odd (Classical.choice L) (.inl regular)
  · exact install_swap_plan T r b a sh br ar (Ne.symm ab) odd (Classical.choice L) (.inl regular)

theorem odd_exactly_three_except_eleven {q} (T : FinTree q) (odd : q%2=1)
    (count : T.deg2Count=3) (regular : q≠11) : IsEdgeGraceful T := by
  obtain ⟨r,a,b,ra,rb,ab,na,_,singles⟩ := choose_three_root T count
  apply rooted_nonadjacent_unary T r a b odd (Ne.symm ra) (Ne.symm rb) ab
    ((singles a).2 (.inl rfl)) ((singles b).2 (.inr rfl)) _ na regular
  exact fun v va vb hv => (singles v).1 hv |>.elim va vb

end AntimagicTrees
