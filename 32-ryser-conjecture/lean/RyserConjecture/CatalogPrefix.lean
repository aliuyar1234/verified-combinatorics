import RyserConjecture.Orbit.Data
import RyserConjecture.OrbitInvariant

namespace RyserConjecture.Replay

set_option maxHeartbeats 800000

private def inFour (p : Fin 4) : Fin 6 := ⟨p.val,by omega⟩

/-- A partial state of the enumeration, on an arbitrary finite seed. -/
structure CatalogPrefix (s : SixSeed) (A : Board) where
  row : Fin 6 → Fin 6
  part : Fin 4 → Fin 4
  rowInj : ∀ a b, row a = row b → a=b
  partPerm : ((List.finRange 4).map part).Perm (List.finRange 4)
  size : A.length ≤ 6
  relation : ∀ a b : Fin 6, a.val < A.length → b.val < A.length → ∀ p,
    s (row a) (inFour (part p)) = s (row b) (inFour (part p)) ↔
      seedEntry A a p = seedEntry A b p

private theorem columnChoice {A : Board} {f : Fin 6 → Fin 6} {p : Fin 4}
    (short : A.length < 6) (bound : ∀ a ∈ A, atPart a p < A.length)
    (rel : ∀ a b : Fin 6, a.val < A.length → b.val < A.length →
      (f a = f b ↔ seedEntry A a p = seedEntry A b p)) :
    ∃ v ∈ seedOptions A p, ∀ a : Fin 6, a.val < A.length →
      (f a = f ⟨A.length,short⟩ ↔ seedEntry A a p = v) := by
  by_cases h : ∃ b : Fin 6, b.val < A.length ∧ f b = f ⟨A.length,short⟩
  · obtain ⟨b,hb,same⟩ := h
    refine ⟨seedEntry A b p,?_,?_⟩
    · have lt := bound A[b.val] (List.getElem_mem hb)
      have eq : seedEntry A b p = atPart A[b.val] p := by simp [seedEntry,hb]
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega),?_⟩
      simp only [Bool.or_eq_true,List.any_eq_true,beq_iff_eq]
      exact Or.inr ⟨_,List.getElem_mem hb,eq.symm⟩
    · intro a ha
      rw [← same]
      exact rel a b ha hb
  · refine ⟨A.length,by simp [seedOptions],?_⟩
    intro a ha
    have lt : seedEntry A a p < A.length := by simpa [seedEntry,ha] using bound A[a.val] (List.getElem_mem ha)
    exact ⟨fun eq => False.elim (h ⟨a,ha,eq⟩),fun eq => False.elim ((Nat.ne_of_lt lt) eq)⟩

private theorem prefixNext (T : CatalogPrefix s A) (hs : s.admissible) (short : A.length < 6)
    (bounded : ∀ a ∈ A, a.length = 4 ∧ ∀ p : Fin 4, atPart a p < A.length) :
    ∃ x ∈ seedNext A, Nonempty (CatalogPrefix s (A ++ [x])) := by
  classical
  let val (p : Fin 4) (a : Fin 6) := s (T.row a) (inFour (T.part p))
  have chooseCol (p : Fin 4) := columnChoice (f := val p) short
    (fun a ha => (bounded a ha).2 p) (fun a b hi hj => T.relation a b hi hj p)
  let v (p : Fin 4) := (chooseCol p).choose
  let x := (List.finRange 4).map v
  have get (p : Fin 4) : atPart x p = v p := by simp [atPart,x,p.isLt]
  have rel (a : Fin 6) (p : Fin 4) (ha : a.val < A.length) :=
    (chooseCol p).choose_spec.2 a ha
  have opts (p : Fin 4) : v p ∈ seedOptions A p := (chooseCol p).choose_spec.1
  have good : x ∈ seedNext A := by
    apply List.mem_filter.mpr
    constructor
    · have ex : x = [v 0,v 1,v 2,v 3] := by simp [x,show List.finRange 4 = [0,1,2,3] by decide]
      rw [ex]
      apply List.mem_flatMap.mpr
      exact ⟨_,opts 0,List.mem_flatMap.mpr ⟨_,opts 1,List.mem_flatMap.mpr
        ⟨_,opts 2,List.mem_map.mpr ⟨_,opts 3,rfl⟩⟩⟩⟩
    · apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
      let r : Fin 6 := ⟨j,by omega⟩
      let t : Fin 6 := ⟨A.length,short⟩
      obtain ⟨i,meet⟩ := hs.2 (T.row r) (T.row t)
      have ne : T.row r ≠ T.row t := fun h => by
        have eq := congrArg Fin.val (T.rowInj _ _ h)
        change j=A.length at eq
        omega
      have h4 : i ≠ 4 := fun e => ne ((hs.1 _).1.symm.trans ((e ▸ meet).trans (hs.1 _).1))
      have h5 : i ≠ 5 := fun e => ne ((hs.1 _).2.symm.trans ((e ▸ meet).trans (hs.1 _).2))
      let k : Fin 4 := ⟨i.val,by omega⟩
      obtain ⟨p,_,ep⟩ := List.mem_map.mp (T.partPerm.mem_iff.mpr (List.mem_finRange k))
      have hv : val p r = val p t := by simpa [val,ep,k,inFour] using meet
      have eq : atPart A[j] p = atPart x p := by
        simpa [get,seedEntry,r,hj,v] using (rel r p hj).1 hv
      have la := (bounded A[j] ha).1
      have h1 : p.val < A[j].length := by omega
      have h2 : p.val < x.length := by simp [x]
      apply decide_eq_true
      apply List.count_pos_iff.mpr
      apply List.mem_iff_getElem.mpr
      exact ⟨p.val,by simp; omega,by simpa [atPart,h1,h2] using (beq_iff_eq.mpr eq)⟩
  refine ⟨x,good,⟨{T with size := by simp; omega,relation := ?_}⟩⟩
  intro a b ha hb p
  have old (j : Fin 6) (h : j.val < A.length) :
      seedEntry (A ++ [x]) j p = seedEntry A j p := by simp [seedEntry,List.getElem?_append_left,h]
  have last (j : Fin 6) (h : j.val = A.length) :
      seedEntry (A ++ [x]) j p = v p := by simp [seedEntry,h,get]
  simp at ha hb
  by_cases h1 : a.val < A.length <;> by_cases h2 : b.val < A.length
  · simpa [old a h1,old b h2] using T.relation a b h1 h2 p
  · have e : b.val = A.length := by omega
    rw [old a h1,last b e]
    exact (by simpa [show b=⟨A.length,short⟩ from Fin.ext e,val] using rel a p h1)
  · have e : a.val = A.length := by omega
    rw [last a e,old b h2]
    apply Iff.trans eq_comm
    apply Iff.trans _ eq_comm
    simpa [show a=⟨A.length,short⟩ from Fin.ext e,val] using rel b p h2
  · have e : a=b := Fin.ext (by omega)
    subst b
    simp


private theorem fullPermutation {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ a b, f a = f b → a = b) :
    ((List.finRange n).map f).Perm (List.finRange n) := by
  have aux (xs ys : List (Fin n)) (nd : xs.Nodup) (sub : xs ⊆ ys)
      (len : xs.length = ys.length) : xs.Perm ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys <;> simp_all
    | cons a xs ih =>
      have mem : a ∈ ys := sub (by simp)
      have nd' := List.nodup_cons.mp nd
      have sub' : xs ⊆ ys.erase a := by
        intro b hb
        have ne : b ≠ a := fun e => nd'.1 (e ▸ hb)
        exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
      have eq := List.length_erase_of_mem mem
      exact ((ih _ nd'.2 sub' (by simp at len; omega)).cons a).trans (List.perm_cons_erase mem).symm
  apply aux _ _ _ (fun _ _ => List.mem_finRange _) (by simp)
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange n).imp (fun {a b} ne h => ne (hf _ _ h))

private def rowMap (code : Nat) (j : Fin 6) : Fin 6 :=
  ⟨((code >>> (3*j.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩
private def partMap (code : Nat) (j : Fin 4) : Fin 4 :=
  ⟨(code >>> (18+2*j.val)) % 4, Nat.mod_lt _ (by decide)⟩
private def partExtension (code : Nat) (p : Fin 6) : Fin 6 :=
  if h : p.val < 4 then inFour (partMap code ⟨p.val,h⟩) else p

private theorem prefixOrbit (T : CatalogPrefix s A) (h : orbitCheck A B code = true) :
    Nonempty (CatalogPrefix s B) := by
  change (B.length ≤ 6 && decide (∀ a b, rowMap code a = rowMap code b → a=b) &&
    decide (((List.finRange 6).map (partExtension code)).Perm (List.finRange 6)) &&
    (List.finRange 6).all (fun a => a.val ≥ B.length || (rowMap code a).val < A.length) &&
    (List.finRange 6).all (fun a => a.val ≥ B.length || (List.finRange 6).all fun b =>
      b.val ≥ B.length || (List.finRange 4).all fun p =>
      (seedEntry A (rowMap code a) (partMap code p) == seedEntry A (rowMap code b) (partMap code p)) ==
      (seedEntry B a p == seedEntry B b p))) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨size,ri⟩,cp⟩,bound⟩,pat⟩ := h
  let F := partExtension code
  have allNd := cp.nodup_iff.mpr (List.nodup_finRange 6)
  have injAll (a b : Fin 6) (eq : F a = F b) : a=b := by
    apply Classical.byContradiction
    intro ne
    have hpair := List.pairwise_map.mp allNd
    have get := List.pairwise_iff_getElem.mp hpair
    by_cases ord : a.val < b.val
    · exact (by simpa [F] using get a.val b.val (by simp [a.isLt]) (by simp [b.isLt]) ord : F a ≠ F b) eq
    · have order : b.val < a.val := by omega
      exact (by simpa [F] using get b.val a.val (by simp [b.isLt]) (by simp [a.isLt]) order : F b ≠ F a) eq.symm
  have ci (a b : Fin 4) (eq : partMap code a = partMap code b) : a=b := by
    have E : F (inFour a) = F (inFour b) := by simp [F,partExtension,inFour,a.isLt,b.isLt,eq]
    exact Fin.ext (congrArg (fun t : Fin 6 => t.val) (injAll _ _ E))
  refine ⟨{row := fun j => T.row (rowMap code j), part := fun p => T.part (partMap code p),
           rowInj := fun a b eq => ri a b (T.rowInj _ _ eq), size := size,
           partPerm := ?_, relation := ?_}⟩
  · exact (List.map_map .. ▸ ((fullPermutation _ ci).map T.part)).trans T.partPerm
  · intro a b ha hb p
    have ra := (bound a).resolve_left (Nat.not_le.mpr ha)
    have rb := (bound b).resolve_left (Nat.not_le.mpr hb)
    have e := (((pat a).resolve_left (Nat.not_le.mpr ha) b).resolve_left (Nat.not_le.mpr hb) p)
    apply (T.relation _ _ ra rb _).trans
    simpa using Bool.eq_iff_iff.mp e

theorem catalogStep_sound (hs : s.admissible) (T : CatalogPrefix s A)
    (ok : orbitStep A next n code = true) :
    ∃ j < n, Nonempty (CatalogPrefix s (next j)) := by
  simp only [orbitStep,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const,beq_iff_eq] at ok
  obtain ⟨x,hx,⟨U⟩⟩ := prefixNext T hs ok.1.1 ok.1.2
  have walk (xs : Board) (data : Nat) (good : orbitRoutes A next n xs data = true)
      (hit : x ∈ xs) : ∃ j < n, Nonempty (CatalogPrefix s (next j)) := by
    induction xs generalizing data with
    | nil => cases hit
    | cons y ys ih =>
      simp only [orbitRoutes,Bool.and_eq_true,decide_eq_true_eq] at good
      rcases List.mem_cons.mp hit with e | mem
      · subst y
        exact ⟨_,good.1.1,prefixOrbit U good.1.2⟩
      · exact ih _ good.2 mem
  exact walk _ code ok.2 hx

theorem catalogAction (T : CatalogPrefix s A) (size : A.length = 6) :
    Nonempty (OrbitInvariant.Action s.board A) := by
  refine ⟨⟨T.row,T.part,fullPermutation _ T.rowInj,T.partPerm,T.rowInj,?_⟩⟩
  intro a b p
  have e := T.relation a b (by rw [size];exact a.isLt) (by rw [size];exact b.isLt) p
  have cell (a : Fin 6) (p : Fin 4) : seedEntry s.board a p = (s a (inFour p)).val := by
    simp [seedEntry,SixSeed.board,atPart,a.isLt,show p.val<6 by omega,inFour]
  rw [cell,cell]
  exact (Fin.ext_iff.symm).trans e

end RyserConjecture.Replay
