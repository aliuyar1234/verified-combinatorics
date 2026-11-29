import AntimagicTrees.PrimaryShapes

namespace AntimagicTrees

def symmetricPair (q i : Nat) := [i,q-i]

private theorem pairs_nodup {q} {xs : List Nat} (nd : xs.Nodup)
    (bounds : ∀ i ∈ xs, 0 < i ∧ 2*i < q) : (xs.flatMap (symmetricPair q)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i hi
    have := bounds i hi
    simp [symmetricPair]
    omega
  · apply nd.imp_of_mem
    intro a b ha hb ne i hi j hj e
    have := bounds a ha
    have := bounds b hb
    simp [symmetricPair] at hi hj
    omega

private theorem expand_symmetric {q : Nat} (odd : q%2=1) (xs : List Nat) (nd : xs.Nodup)
    (bounds : ∀ x ∈ xs, 0<x ∧ x<q ∧ q-x ∈ xs) :
    ((xs.filter fun x => decide (2*x<q)).flatMap (symmetricPair q)).Perm xs := by
  let low := xs.filter fun x => decide (2*x<q)
  have hl (x) (hx : x ∈ low) : x ∈ xs ∧ 2*x<q := by simpa [low] using hx
  apply (List.perm_ext_iff_of_nodup (pairs_nodup (nd.filter _) (fun i hi =>
    ⟨(bounds i (hl i hi).1).1,(hl i hi).2⟩)) nd).2
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hx
    rcases (by simpa [symmetricPair] using hm : x=i ∨ x=q-i) with e | e
    · exact e ▸ (hl i hi).1
    · exact e ▸ (bounds i (hl i hi).1).2.2
  · intro hx
    have ⟨pos,lt,neg⟩ := bounds x hx
    by_cases small : 2*x<q
    · exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨hx,by simp [small]⟩,by simp [symmetricPair]⟩
    · refine List.mem_flatMap.mpr ⟨q-x,List.mem_filter.mpr ⟨neg,by simp; omega⟩,?_⟩
      simp [symmetricPair]
      omega

private theorem twin_pairs {q : Nat} {p : IndexTriple} (h : admissible q p=true) :
    ((twins q p).1 ++ (twins q p).2).Perm ((tripleIndices p).flatMap (symmetricPair q)) := by
  have nd := (twin_zero_sums h).2.2
  obtain ⟨i,j,k⟩ := p
  simp [admissible] at h
  apply (List.perm_ext_iff_of_nodup nd (pairs_nodup ?_ ?_)).2
  · intro x; by_cases h : i+j=k <;> simp [twins,h,tripleIndices,symmetricPair] <;> grind
  · simp [tripleIndices]; omega
  · intro x hx; simp [tripleIndices] at hx; omega

private theorem perm_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact (h x (by simp)).append (ih (fun y hy => h y (by simp [hy])))

private theorem append_complement {α : Type} [DecidableEq α] (xs ys : List α)
    (nx : xs.Nodup) (ny : ys.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    (xs ++ ys.filter (fun y => decide (y ∉ xs))).Perm ys := by
  apply (List.perm_ext_iff_of_nodup ?_ ny).2
  · intro x; simp; grind
  · rw [List.nodup_append]
    exact ⟨nx,ny.filter _,fun x hx y hy e => (of_decide_eq_true (List.mem_filter.mp hy).2) (e ▸ hx)⟩

/-- Expand disjoint index triples while leaving an arbitrary symmetric reserved set intact. -/
theorem packets_of_indices {q : Nat} (odd : q%2=1) (reserved : List Nat)
    (ndUsed : reserved.Nodup) (sym : ∀ x ∈ reserved, 0<x ∧ x<q ∧ q-x ∈ reserved)
    (m t : Nat) (ht : t ≤ m) (all : List IndexTriple) (hm : all.length=m)
    (nd : (all.flatMap tripleIndices).Nodup)
    (ok : ∀ p ∈ all, admissible q p=true ∧ ∀ x ∈ tripleIndices p, x ∉ reserved ∧ q-x ∉ reserved) :
    ∃ triples pairs : List (List Nat),
      triples.length=2*t ∧ (∀ b ∈ triples, b.length=3 ∧ b.sum%q=0) ∧
      (∀ b ∈ pairs, b.length=2 ∧ b.sum%q=0) ∧
      (reserved ++ triples.flatten ++ pairs.flatten).Perm ((List.range (q-1)).map (·+1)) := by
  let take := all.take t
  have len : take.length=t := by simp [take,hm,Nat.min_eq_left ht]
  have ndTake : (take.flatMap tripleIndices).Nodup := by
    rw [←List.take_append_drop t all,List.flatMap_append,List.nodup_append] at nd
    exact nd.1
  have okTake (p) (hp : p ∈ take) := ok p ((List.take_sublist t all).subset hp)
  let full := (List.range (q-1)).map (·+1)
  have fullMem (x) : x ∈ full ↔ 0<x ∧ x<q := by
    constructor
    · intro h; obtain ⟨i,hi,e⟩ := List.mem_map.mp h; simp at hi; omega
    · rintro ⟨lo,hi⟩; exact List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩
  have fullNd : full.Nodup := List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h e => by omega))
  let ground := full.filter fun x => decide (2*x<q)
  let low := reserved.filter fun x => decide (2*x<q)
  let selected := take.flatMap tripleIndices
  let other := ground.filter fun y => decide (y ∉ low++selected)
  let P := other.map (symmetricPair q)
  let Z := take.flatMap fun p => [(twins q p).1,(twins q p).2]
  have gm (x) : x ∈ ground ↔ 0<x ∧ x<q ∧ 2*x<q := by simp [ground,fullMem,and_assoc]
  have bounds (i) (hi : i ∈ selected) : 0<i ∧ 2*i<q ∧ i ∉ reserved := by
    obtain ⟨⟨a,b,k⟩,hp,he⟩ := List.mem_flatMap.mp hi
    have h := okTake _ hp
    have u := h.2 i he
    have ad := h.1
    simp [tripleIndices] at he; simp [admissible] at ad
    exact ⟨by omega,by omega,u.1⟩
  have both : (low++selected).Nodup := by
    rw [List.nodup_append]
    exact ⟨ndUsed.filter _,ndTake, fun x hx y hy e =>
      (bounds y hy).2.2 (e ▸ (List.mem_filter.mp hx).1)⟩
  have sub (i) (hi : i ∈ low++selected) : i ∈ ground := by
    apply (gm i).2
    rcases List.mem_append.mp hi with l | s
    · obtain ⟨mem,test⟩ := List.mem_filter.mp l
      have h := sym i mem
      exact ⟨h.1,h.2.1,of_decide_eq_true test⟩
    · have h := bounds i s; exact ⟨h.1,by omega,h.2.1⟩
  have part := append_complement (low++selected) ground both (fullNd.filter _) sub
  have fullPairs := expand_symmetric odd full fullNd (fun x hx => by
    have h := (fullMem x).1 hx; exact ⟨h.1,h.2,(fullMem _).2 ⟨by omega,by omega⟩⟩)
  have corePairs := expand_symmetric odd reserved ndUsed sym
  have twinPerm : Z.flatten.Perm (selected.flatMap (symmetricPair q)) := by
    simp only [Z,selected,List.flatten_eq_flatMap,List.flatMap_assoc]
    apply perm_flatMap_congr
    intro p hp
    simpa using twin_pairs (okTake p hp).1
  refine ⟨Z,P,?_,?_,?_,?_⟩
  · simp [Z,List.length_flatMap, List.map_const',len,Nat.mul_comm]
  · intro b hb
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hb
    have hz := twin_zero_sums (okTake p hp).1
    simp at he; rcases he with rfl | rfl
    · exact ⟨by obtain ⟨i,j,k⟩ := p; by_cases h : i+j=k <;> simp [twins,h],hz.1⟩
    · exact ⟨by obtain ⟨i,j,k⟩ := p; by_cases h : i+j=k <;> simp [twins,h],hz.2.1⟩
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    have h := (gm i).1 (List.mem_filter.mp hi).1
    simp [symmetricPair,show i+(q-i)=q by omega]
  · have allP := (part.flatMap_right (symmetricPair q)).trans fullPairs
    simp only [List.flatMap_append] at allP
    have pp : P.flatten = other.flatMap (symmetricPair q) := by simp [P,List.flatMap]
    rw [pp]
    exact ((corePairs.symm.append twinPerm).append_right _).trans allP

/-- A ready-to-allocate catalog core, together with exactly the requested number of twin pairs. -/
theorem packets_of_core {q : Nat} (odd : q%2=1) (sh : GadgetShape) (m t : Nat) (ht : t ≤ m)
    (supply : corePacking q sh m) :
    ∃ (c : SwapCore) (triples pairs : List (List Nat)), swappedCore q sh c ∧
      triples.length=2*t ∧ (∀ b ∈ triples, b.length=3 ∧ b.sum%q=0) ∧
      (∀ b ∈ pairs, b.length=2 ∧ b.sum%q=0) ∧
      (c.used ++ triples.flatten ++ pairs.flatten).Perm ((List.range (q-1)).map (·+1)) := by
  obtain ⟨c,all,hc,hm,nd,ok⟩ := supply
  obtain ⟨ts,ps,rest⟩ := packets_of_indices odd c.used hc.1 hc.2.1 m t ht all hm nd ok
  exact ⟨c,ts,ps,hc,rest⟩

end AntimagicTrees
