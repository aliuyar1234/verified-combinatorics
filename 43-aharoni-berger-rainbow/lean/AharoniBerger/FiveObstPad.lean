import AharoniBerger.FiveObstBoards

namespace AharoniBerger.FiveObstBoards
open Left

private theorem cover_bit : ∀ x : Fin 16, 0 < x.val →
    x.val.testBit 0 ∨ x.val.testBit 1 ∨ x.val.testBit 2 ∨ x.val.testBit 3 := by decide

private theorem size_bound (s : List Nat) (hb : ∀ x ∈ s, 0 < x ∧ x < 16) :
    s.length ≤ s.countP (·.testBit 0) + s.countP (·.testBit 1) +
      s.countP (·.testBit 2) + s.countP (·.testBit 3) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := hb a (by simp)
    have h := cover_bit ⟨a,ha.2⟩ ha.1
    have h' := ih (fun x hx => hb x (by simp [hx]))
    simp only [List.length_cons, List.countP_cons]
    change a.testBit 0 ∨ a.testBit 1 ∨ a.testBit 2 ∨ a.testBit 3 at h
    grind

private theorem member_pad {s : List Nat} (hs : s.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ s, 0 < x ∧ x < 2^4) (hi : s.Pairwise (fun x y => x &&& y ≠ 0))
    (hd : ∀ c : Fin 4, s.countP (fun x => x.testBit c.val) = 5) : s ∈ padShapes := by
  apply enumerateShapes_complete _ _ _ _ hs (by decide) _ hi hd
  · have h := size_bound s hb
    have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
    change s.countP (·.testBit 0) = 5 at h0
    change s.countP (·.testBit 1) = 5 at h1
    change s.countP (·.testBit 2) = 5 at h2
    change s.countP (·.testBit 3) = 5 at h3
    simp
    omega
  · intro x hx
    have ⟨hp,ht⟩ := hb x hx
    exact List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩

private theorem prepend_inj {k n : Nat} (x : Fin n) (f : Fin k → Fin n)
    (hi : Function.Injective f) (hx : ∀ i, x ≠ f i) : Function.Injective (Fin.cases x f) := by
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · intro; rfl
  · exact fun eq => False.elim (hx _ eq)
  · exact fun eq => False.elim (hx _ eq.symm)
  · exact fun eq => congrArg Fin.succ (hi eq)

private theorem after_erase (c : Fin 4) (s : List Nat) (f : Fin 5 → Nat)
    (hi : Function.Injective f) (h : ∀ j, j ∈ shapeRow s c ↔ ∃ i, f i = j) :
    ((List.finRange 4).map (fun i => f i.succ)).Perm ((shapeRow s c).erase (f 0)) := by
  have nd : (shapeRow s c).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr ((List.nodup_finRange 4).imp
    (fun hn he => hn (Fin.succ_inj.mp (hi he))))) (nd.sublist (List.erase_sublist ..))).mpr
  intro j
  simp only [List.mem_map, List.mem_finRange, true_and, nd.mem_erase_iff, h]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun eq => i.succ_ne_zero (hi eq),i.succ,rfl⟩
  · rintro ⟨hne,i,rfl⟩
    revert hne
    refine Fin.cases ?_ (fun i _ => ⟨i,rfl⟩) i
    exact fun h => (h rfl).elim

/-- Pad two short rows with a fresh vertex and the other with its missing vertex.
All four rows can now be compacted together; erasing the three auxiliary slots
recovers each original row up to an ordering of its slots. -/
theorem padding {L : Nat} (a b c : Fin 4 → Fin L) (d : Fin 5 → Fin L)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (hd : Function.Injective d) (i : Fin 4) (miss : ∀ j, a i ≠ b j) :
    ∃ s ∈ padShapes, ∃ (x z : Nat) (lab : Fin L → Nat), x ≠ z ∧
      x ∈ shapeRow s (0:Fin 4) ∧ x ∈ shapeRow s (1:Fin 4) ∧
      z ∈ shapeRow s (0:Fin 4) ∧ z ∈ shapeRow s (2:Fin 4) ∧
      ((List.finRange 4).map (lab ∘ a)).Perm (resRow s x z 0) ∧
      ((List.finRange 4).map (lab ∘ b)).Perm (resRow s x z 1) ∧
      ((List.finRange 4).map (lab ∘ c)).Perm (resRow s x z 2) ∧
      ((List.finRange 5).map (lab ∘ d)).Perm (resRow s x z 3) := by
  let pad : Fin 4 → Fin 5 → Fin (L+1)
    | 0 => Fin.cases 0 (Fin.succ ∘ a)
    | 1 => Fin.cases (a i).succ (Fin.succ ∘ b)
    | 2 => Fin.cases 0 (Fin.succ ∘ c)
    | 3 => Fin.succ ∘ d
  have succInj : Function.Injective (@Fin.succ L) := fun _ _ eq => Fin.succ_inj.mp eq
  have hpad : ∀ k, Function.Injective (pad k) := fun k => by
    match k with
    | 0 => exact prepend_inj _ _ (succInj.comp ha) (fun j => Ne.symm (a j).succ_ne_zero)
    | 1 => exact prepend_inj _ _ (succInj.comp hb) (fun j he => miss j (Fin.succ_inj.mp he))
    | 2 => exact prepend_inj _ _ (succInj.comp hc) (fun j => Ne.symm (c j).succ_ne_zero)
    | 3 => exact succInj.comp hd
  obtain ⟨s,label,hs,hbounds,hinter,hcnt,hinj,hmem⟩ := compressPositions
    (by decide) (by decide) pad (fun col u v hn he => hn (hpad col he))
  let lab := label ∘ Fin.succ
  let x := lab (a i)
  let z := label 0
  have mz0 := (hmem 0 z).mpr ⟨0,rfl⟩
  have mx0 := (hmem 0 x).mpr ⟨i.succ,rfl⟩
  have mx1 := (hmem 1 x).mpr ⟨0,rfl⟩
  have mz2 := (hmem 2 z).mpr ⟨0,rfl⟩
  have xnz : x ≠ z := fun e => i.succ_ne_zero (@hinj 0 i.succ 0 e)
  refine ⟨s,member_pad hs hbounds hinter hcnt,x,z,lab,xnz,mx0,mx1,mz0,mz2,?_,?_,?_,?_⟩
  · exact after_erase 0 s _ (hinj 0) (hmem 0)
  · exact after_erase 1 s _ (hinj 1) (hmem 1)
  · exact after_erase 2 s _ (hinj 2) (hmem 2)
  · have nd : (shapeRow s (3 : Fin 4)).Nodup := List.nodup_range.filter _
    exact (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr ((List.nodup_finRange 5).imp
      (fun hn e => hn (hinj 3 e)))) nd).mpr (by intro y; simp [List.mem_map,hmem,lab,pad])

end AharoniBerger.FiveObstBoards
