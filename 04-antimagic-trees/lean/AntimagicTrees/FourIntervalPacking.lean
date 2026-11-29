import AntimagicTrees.Window
import AntimagicTrees.FourSwapTable
import AntimagicTrees.FourIntervalCertificates

namespace AntimagicTrees

/-- A hooked window may overshoot the largest index K by one. In that case
its missing position is K, and the residue K+1 represents the sign pair of K. -/
theorem interval_packing_of_langford {q e t h : Nat} (odd : q%2=1)
    (fit : e+3*t ≤ q/2) (hook : h ≤ 1) (P : LangfordMatching (e+1) t h) :
    ∃ ts : List IndexTriple, ts.length = t ∧ (ts.flatMap tripleIndices).Nodup ∧
      ∀ p ∈ ts, admissible q p = true ∧ ∀ i ∈ tripleIndices p, e < i := by
  by_cases empty : t = 0
  · exact ⟨[],by simp [empty],by simp,by simp⟩
  obtain ⟨ts,len,nd,ok⟩ := langford_window P (by omega) (by omega)
  let fold (x : Nat) := min x (q/2)
  let shrink (p : IndexTriple) : IndexTriple := (fold p.1,fold p.2.1,fold p.2.2)
  have bound {x} (hx : inWindow (e+1) t h x) :
      e < x ∧ (x ≤ q/2 ∨ (x=q/2+1 ∧ e+3*t=q/2 ∧ h=1)) := by
    unfold inWindow at hx
    omega
  have strict {x y} (hx : inWindow (e+1) t h x) (hy : inWindow (e+1) t h y) (lt : x<y) :
      fold x < fold y := by
    have := bound hx
    have := bound hy
    unfold inWindow at hx hy
    unfold fold
    omega
  have win {x} (hx : x ∈ ts.flatMap tripleIndices) : inWindow (e+1) t h x := by
    obtain ⟨p,hp,hxp⟩ := List.mem_flatMap.mp hx
    exact (ok p hp).2.2.2.2 _ hxp
  refine ⟨ts.map shrink,by simpa using len,?_,?_⟩
  · have identity (xs : List IndexTriple) :
        ((xs.map shrink).flatMap tripleIndices) = (xs.flatMap tripleIndices).map fold := by
      induction xs with
      | nil => rfl
      | cons p ps ih => simp [List.flatMap_cons,ih,tripleIndices,shrink]
    rw [identity]
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro x y hx hy ne eq
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact (Nat.ne_of_lt (strict (win hx) (win hy) lt)) eq
    · exact (Nat.ne_of_lt (strict (win hy) (win hx) gt)) eq.symm
  · intro p hp
    obtain ⟨⟨a,b,c⟩,habc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨pos,lt,lt',sum,window⟩ := ok (a,b,c) habc
    have wa := window a (by simp [tripleIndices])
    have wb := window b (by simp [tripleIndices])
    have wc := window c (by simp [tripleIndices])
    have ab := strict wa wb lt
    have bc := strict wb wc lt'
    have ha := bound wa
    have hb := bound wb
    have hc := bound wc
    dsimp at pos lt lt' sum
    simp [admissible,shrink,tripleIndices,fold] at * <;> omega

/-- All odd orders from 175 on attain the counting bound on the complement
of each initial core of size two through nine. -/
theorem langford_initial_core_packing {q e : Nat} (odd : q%2=1) (large : 175 ≤ q)
    (lo : 2 ≤ e) (hi : e ≤ 9) :
    ∃ ts : List IndexTriple, ts.length = (q/2-e)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧
      ∀ p ∈ ts, admissible q p = true ∧ ∀ i ∈ tripleIndices p, e < i := by
  let t := (q/2-e)/3
  have P := largeLangfordThroughTen (e+1) t (by omega) (by omega) (by dsimp [t]; omega)
  apply interval_packing_of_langford odd (by dsimp [t]; omega) _ P
  unfold langfordHook
  split <;> decide

/-- Beyond the last finite obstruction every initial core attains the counting bound. -/
theorem large_initial_core_packing {q e : Nat} (odd : q%2=1) (large : 57 ≤ q)
    (lo : 2 ≤ e) (hi : e ≤ 9) :
    ∃ ts : List IndexTriple, ts.length = (q/2-e)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧
      ∀ p ∈ ts, admissible q p = true ∧ ∀ i ∈ tripleIndices p, e < i := by
  by_cases tail : 175 ≤ q
  · exact langford_initial_core_packing odd tail lo hi
  · exact finite_initial_interval_packing odd (by omega) (by omega) lo hi
      (initialPackingException_below_57 large)

/-- For large odd orders the placement of an initial-segment core suffices:
the complementary packing and residual triple budget follow automatically. -/
theorem gracefulAt_of_large_initial_core {k q e} (T : FinTree q) (r : Fin q)
    (odd : q%2=1) (large : 57 ≤ q) (C : SignedCore k) (ok : C.Valid)
    (lo : 2 ≤ e) (initial : C.indices = (List.range e).map (·+1))
    (modulus : C.modulus=0 ∨ C.modulus=q)
    (site : Fin k → Fin q) (apart : ∀ i, site i≠r) (uniqueSite : ∀ i j, site i=site j → i=j)
    (data : Fin q → List Int)
    (partition : ((List.finRange q).flatMap data).Perm (C.blocks.flatMap SignedBlock.labels))
    (parents : ∀ i, ∃ b∈C.blocks, i∈b.pins ∧ data (parent T r (site i))=b.labels)
    (sites : ∀ i, ∃ b∈C.blocks, b.owner=some i ∧ data (site i)=b.labels)
    (others : ∀ v, (∀ i, site i≠v) → data v=[] ∨ ∃ b∈C.blocks, b.owner=none ∧ data v=b.labels)
    (fit : ∀ v, (data v).length≤(children T r v).length)
    (room : ∀ v, (children T r v).length-(data v).length≠1) : GracefulAt T r := by
  have hi : e ≤ 9 := by simpa [initial] using ok.1
  have limits (x) (hx : x∈C.indices) : 0 < x ∧ x ≤ e := by
    rw [initial] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    omega
  obtain ⟨ts,len,nd,fresh⟩ := large_initial_core_packing odd large lo hi
  apply gracefulAt_of_signed_core T r odd C ok (fun x hx => by have := limits x hx; omega)
    modulus site apart uniqueSite data partition parents sites others fit room ts nd
  · intro p hp
    obtain ⟨valid,above⟩ := fresh p hp
    refine ⟨valid,?_⟩
    intro x hx
    have := above x hx
    obtain ⟨a,b,c⟩ := p
    simp [admissible] at valid
    simp [tripleIndices] at hx
    constructor <;> intro mem
    · have := limits _ mem; omega
    · have := limits _ mem; omega
  · rw [len]
    have length := (partition.trans ok.2.2.1).length_eq
    have used : ((List.finRange q).map fun v => (data v).length).sum = 2*e := by
      simpa [signedIndices,initial,List.length_flatMap,List.map_const',List.sum_replicate_nat,
        Function.comp_def,Nat.mul_comm] using length
    have budget := (capacity_accounting T r _ e used fit room).2.1
    rwa [show (q-1)/2 = q/2 by omega] at budget

end AntimagicTrees
