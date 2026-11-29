import MMSConjecture.PoolMixedLift
import MMSConjecture.Fours

namespace MMSConjecture.PoolBlocks
open PoolMixed PoolProfile PoolCredit

structure Plan where
  claim : PoolClaim
  groups : Nat
  take : Nat
  positiveLabels : List Nat
  negativeLabels : List Nat
  copies : Nat
  deriving DecidableEq

def mask {m : Nat} (s : List (Fin m)) := (s.map Fin.val).contains

def Plan.mark (b : Plan) (s : List (Fin b.groups)) : Mark :=
  ⟨b.positiveLabels.countP (mask s),b.negativeLabels.countP (mask s),⟨mask s,mask s,b.copies⟩⟩

def Plan.subsets (b : Plan) := sublistsOfLen b.take (List.finRange b.groups)
def Plan.marks (b : Plan) := b.subsets.map b.mark

private def grouped (r : List Row) (i : Nat) := isum r (fun z => if z.1=i then z.2 else 0)

private theorem collect (r : List Row) (keys : List Nat) (nd : keys.Nodup) :
    isum r (fun z => if keys.contains z.1 then z.2 else 0)=isum keys (grouped r) := by
  induction keys with
  | nil => simp [isum,List.map_const']
  | cons a keys ih =>
    have h := List.nodup_cons.mp nd
    change isum r _=grouped r a+isum keys (grouped r)
    rw [←ih h.2,grouped,←isum_add]; apply isum_congr; intro z _
    by_cases he : z.1=a
    · simp [he,h.1]
    · by_cases hm : z.1∈keys <;> simp [he,hm]

private theorem choice_sub {s xs : List α} {k : Nat} (h : s∈sublistsOfLen k xs) : s.Sublist xs := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      rcases List.mem_append.mp h with hl|hr
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl; exact (ih ht).cons_cons _
      · exact (ih hr).cons _

private theorem vals_nd {m : Nat} (s : List (Fin m)) (h : s.Nodup) : (s.map Fin.val).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact h.imp (fun hn he => hn (Fin.ext he))

private theorem isum_mono (l : List α) (a b : α→Int) (h : ∀ z∈l,a z≤b z) : isum l a≤isum l b := by
  induction l with
  | nil => exact Int.le_refl _
  | cons z l ih => exact Int.add_le_add (h z (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem local_bound (b : Plan) (base : MMSHolds b.groups b.take) (u v : List Row)
    (poskeys : ∀ z∈u,z.1<b.groups) (neg : ∀ z∈v,z.2≤0) (total : 0≤isum u Prod.snd+isum v Prod.snd) :
    binom (b.groups-1) (b.take-1)≤(b.marks.map Mark.edge).countP (fun e => decide (0≤edgeSum e u v)) := by
  let r := u++v
  let w := fun i : Fin b.groups => grouped r i.val
  let full := List.finRange b.groups
  have ids : full.map Fin.val=List.range b.groups := by apply List.ext_getElem <;> simp [full]
  have sumEq (s : List (Fin b.groups)) (nd : s.Nodup) :
      isum u (fun z => if mask s z.1 then z.2 else 0)+isum v (fun z => if mask s z.1 then z.2 else 0)=subsetSum w s := by
    calc
      _ = isum r (fun z => if (s.map Fin.val).contains z.1 then z.2 else 0) := by
        simp only [r,mask,isum,List.map_append,List.sum_append]
        congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro z _ <;>
          by_cases hm : z.1∈s.map Fin.val <;> simp [hm]
      _ = isum (s.map Fin.val) (grouped r) := collect r _ (vals_nd _ nd)
      _ = subsetSum w s := by
        simp only [subsetSum,isum,List.map_map,Function.comp_def]
        rfl
  have totalw : 0≤totalSum w := by
    change 0≤subsetSum w full
    rw [←sumEq full (List.nodup_finRange _)]
    have pu : isum u Prod.snd = isum u (fun z => if mask full z.1 then z.2 else 0) := by
      apply isum_congr; intro z hz; simp [mask,ids,poskeys z hz]
    have nv : isum v Prod.snd ≤ isum v (fun z => if mask full z.1 then z.2 else 0) := by
      apply isum_mono; intro z hz; split
      · exact Int.le_refl _
      · exact neg z hz
    rw [pu] at total; exact Int.le_trans total (Int.add_le_add_left nv _)
  have h := base w totalw
  unfold nonnegKSubsetCount at h; rw [←List.countP_eq_length_filter] at h
  simp only [Plan.marks,List.countP_map,Function.comp_def]
  apply Nat.le_trans h
  apply List.countP_mono_left; intro s hs good
  have nd := (choice_sub hs).nodup (List.nodup_finRange _)
  change decide (0≤isum u (fun z => if mask s z.1 then z.2 else 0)+isum v (fun z => if mask s z.1 then z.2 else 0)) = true
  rwa [sumEq s nd]

def Plan.ok (b : Plan) (p q : Nat) : Bool :=
  decide (b.positiveLabels.length=p ∧ b.negativeLabels.length=q ∧ b.claim.covered≤b.copies*binom (b.groups-1) (b.take-1)) &&
    b.positiveLabels.all (fun z => decide (z<b.groups)) &&
    b.marks.all (fun z => decide (z.pos+z.neg=8)) &&
    allLayers (fun i j => decide (((stratify b.marks i j).map PoolEvent.charge).sum≤b.claim.weight i*(binom p i*binom q j)))

private theorem kept (ls : List Mark) (i j : Nat) (e : E) (h : e∈stratify ls i j) :
    ∃ z∈ls,z.edge=e ∧ z.pos=i ∧ z.neg=j := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have hs := of_decide_eq_true (List.mem_filter.mp hz).2
  exact ⟨z,(List.mem_filter.mp hz).1,rfl,hs⟩

theorem bound (b : Plan) (base : MMSHolds b.groups b.take) (xs ys : List Int) (hp : xs.length=p) (hn : ys.length=q)
    (neg : ∀ y∈ys,y≤0) (tot : 0≤xs.sum+ys.sum) (ok : b.ok p q) : b.claim.bound xs ys := by
  simp only [Plan.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pl,nl,cover⟩,validKeys⟩,arity⟩,weights⟩ := ok
  apply PoolClaim.of_events b.claim xs ys b.positiveLabels b.negativeLabels (pl.trans hp.symm) (nl.trans hn.symm) (stratify b.marks)
  · intro i j _ e he
    obtain ⟨z,hm,rfl,pu,nu⟩ := kept _ _ _ _ he
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨pu,nu⟩
  · intro i j h; simpa only [hp,hn] using of_decide_eq_true (each_layer _ weights i j h)
  · intro u v hu hx hv hy
    rw [split_count b.marks u v (fun z hz => of_decide_eq_true (List.all_eq_true.mp arity z hz))]
    rw [copies_count _ u v b.copies (by
      intro e he; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz; rfl)]
    exact Nat.le_trans cover (Nat.mul_le_mul_left _ (local_bound b base u v
      (fun z hz => of_decide_eq_true (List.all_eq_true.mp validKeys z.1 (hu.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩))))
      (fun z hz => neg z.2 (hy ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)) (by unfold isum; rwa [hx,hy])))

end MMSConjecture.PoolBlocks
