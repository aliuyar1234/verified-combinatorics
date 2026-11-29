import AntimagicTrees.Blocks
import AntimagicTrees.Packets

namespace AntimagicTrees

def pairSlots (k : Nat) := (k-3*(k%2))/2

theorem slot_counts {α : Type} (vs : List α) (c : α → Nat) (room : ∀ v ∈ vs, c v ≠ 1) :
    (vs.map c).sum = 3*(vs.map fun v => c v%2).sum + 2*(vs.map fun v => pairSlots (c v)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := ih (fun u hu => room u (by simp [hu]))
    have one := room v (by simp)
    simp only [List.map_cons,List.sum_cons]
    unfold pairSlots at *
    omega

theorem flatten_length_fixed (X : List (List Nat)) (k : Nat) (len : ∀ x ∈ X, x.length=k) :
    X.flatten.length = k*X.length := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    have hl := len x (by simp)
    have ht := ih (fun y hy => len y (by simp [hy]))
    simp [hl,ht,Nat.mul_add,Nat.add_comm]

private theorem flatten_mod (X : List (List Nat)) (q : Nat) (hs : ∀ x ∈ X, x.sum%q=0) :
    X.flatten.sum%q=0 := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    have hh := hs x (by simp)
    have ht := ih (fun y hy => hs y (by simp [hy]))
    simp [Nat.add_mod,hh,ht]

/-- Allocate the required number of whole pairs and triples to each owner, preserving
    the multiset of labels, each requested block size, and each zero residue. -/
theorem allocate_zero_packets {α : Type} [DecidableEq α] (vs : List α) (nd : vs.Nodup)
    (c : α → Nat) (room : ∀ v ∈ vs, c v ≠ 1) (q : Nat) (ts ps : List (List Nat))
    (ct : ts.length = (vs.map fun v => c v%2).sum)
    (cp : ps.length = (vs.map fun v => pairSlots (c v)).sum)
    (tok : ∀ b ∈ ts, b.length=3 ∧ b.sum%q=0) (pok : ∀ b ∈ ps, b.length=2 ∧ b.sum%q=0) :
    ∃ B : α → List Nat, (vs.flatMap B).Perm (ts.flatten++ps.flatten) ∧
      ∀ v ∈ vs, (B v).length=c v ∧ (B v).sum%q=0 := by
  induction vs generalizing ts ps with
  | nil =>
    have tnil : ts=[] := List.length_eq_zero_iff.mp (by simpa using ct)
    have pnil : ps=[] := List.length_eq_zero_iff.mp (by simpa using cp)
    exact ⟨fun _ => [],by simp [tnil,pnil],by simp⟩
  | cons v vs ih =>
    let a := c v%2
    let b := pairSlots (c v)
    have lts : ts.length = a+(vs.map fun w => c w%2).sum := by simpa [a] using ct
    have lps : ps.length = b+(vs.map fun w => pairSlots (c w)).sum := by simpa [b] using cp
    have tmem (u) (hu : u ∈ ts.take a) := tok u ((List.take_sublist a ts).subset hu)
    have pmem (u) (hu : u ∈ ps.take b) := pok u ((List.take_sublist b ps).subset hu)
    obtain ⟨tail,ptail,btail⟩ := ih (List.nodup_cons.mp nd).2 (fun w hw => room w (by simp [hw]))
      (ts.drop a) (ps.drop b) (by simp [lts]) (by simp [lps])
      (fun w hw => tok w ((List.drop_sublist a ts).subset hw))
      (fun w hw => pok w ((List.drop_sublist b ps).subset hw))
    let t0 := (ts.take a).flatten
    let p0 := (ps.take b).flatten
    let B := fun w => if w=v then t0++p0 else tail w
    have tailEq : vs.flatMap B = vs.flatMap tail := by
      simp only [List.flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro w hw
      have ne : w ≠ v := fun e => (List.nodup_cons.mp nd).1 (e ▸ hw)
      simp [B,ne]
    refine ⟨B,?_,?_⟩
    · rw [List.flatMap_cons,tailEq,show B v=t0++p0 by simp [B]]
      have perm := ptail.append_left (t0++p0)
      apply perm.trans
      rw [←List.take_append_drop a ts,←List.take_append_drop b ps,List.flatten_append,List.flatten_append]
      dsimp [t0,p0]
      simp only [List.take_append_drop]
      have swap : (p0++(ts.drop a).flatten).Perm ((ts.drop a).flatten++p0) := List.perm_append_comm
      simp only [List.append_assoc]
      simpa only [p0,t0,List.append_assoc] using (swap.append_right (ps.drop b).flatten).append_left t0
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · have hroom := room w (by simp)
        have tl := flatten_length_fixed (ts.take a) 3 (fun u hu => (tmem u hu).1)
        have pl := flatten_length_fixed (ps.take b) 2 (fun u hu => (pmem u hu).1)
        have tm := flatten_mod (ts.take a) q (fun u hu => (tmem u hu).2)
        have pm := flatten_mod (ps.take b) q (fun u hu => (pmem u hu).2)
        simp [B,t0,p0,Nat.add_mod,tm,pm]
        simp [List.length_take,Nat.min_eq_left (show a≤ts.length by omega)] at tl
        simp [List.length_take,Nat.min_eq_left (show b≤ps.length by omega)] at pl
        dsimp [a,b,pairSlots] at *
        omega
      · have ne : w ≠ v := fun e => (List.nodup_cons.mp nd).1 (e ▸ hm)
        simpa [B,ne] using btail w hm

end AntimagicTrees
