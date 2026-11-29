import LinearArboricity.Transversal
import LinearArboricity.EdgeIndex
import LinearArboricity.Factors

namespace LinearArboricity.Solution
namespace GirthProof

private theorem deduplicate {α : Type} (L : List α) :
    ∃ K : List α, K.Nodup ∧ ∀ a, a ∈ K ↔ a ∈ L := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨K,nd,spec⟩ := ih
    by_cases m : a ∈ K
    · exact ⟨K,nd,by intro x; simp only [List.mem_cons,← spec]; grind⟩
    · exact ⟨a :: K,List.nodup_cons.mpr ⟨m,nd⟩,by simp [spec]⟩

/-- Select an independent set hitting each sufficiently large fiber of a map. -/
theorem hitFibers {n d} {α : Type} (H : SimpleGraph n) (deg : EdgeNeighborhoodAtMost H d)
    (positive : 0 < d) (owner : Fin n → α) (valid : Fin n → Prop) :
    ∃ S : Fin n → Prop, (∀ x, S x → valid x) ∧
    (∀ x y, S x → S y → owner x = owner y → x = y) ∧
    (∀ x y, S x → S y → ¬ H.adj x y) ∧
    ∀ a (B : List (Fin n)), B.Nodup → d ≤ B.length →
      (∀ x ∈ B, valid x ∧ owner x = a) → ∃ x, S x ∧ owner x = a := by
  classical
  let fiber a := (List.finRange n).filter fun x => decide (valid x ∧ owner x = a)
  have mem x a : x ∈ fiber a ↔ valid x ∧ owner x = a := by simp [fiber]
  obtain ⟨keys,nd,all⟩ := deduplicate ((List.finRange n).map owner)
  let K := keys.filter fun a => decide (d ≤ (fiber a).length)
  let key (i : Fin K.length) := K[i.val]
  have unique (i j) (h : key i = key j) : i = j :=
    Fin.ext ((List.nodup_iff_eq_of_getElem_eq.mp (nd.filter _ : K.Nodup)) _ _ _ _ h)
  have size i : d ≤ (fiber (key i)).length := by
    have h : key i ∈ K := List.getElem_mem ..
    simpa only [K,List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp h).2
  obtain ⟨r,hr,ind⟩ := edgeNeighborhood_transversal H deg (fun i => fiber (key i))
    (fun _ => (List.nodup_finRange n).filter _) (by
      intro i j ne x hx hy
      exact ne (unique _ _ (((mem ..).mp hx).2.symm.trans ((mem ..).mp hy).2)))
    positive (by intro i e; have h := size i; rw [e] at h; simp at h; omega) size
  have spec i := (mem ..).mp (hr i)
  refine ⟨fun x => ∃ i, r i = x, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩; exact (spec i).1
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ eq
    exact congrArg r (unique _ _ ((spec i).2.symm.trans (eq.trans (spec j).2)))
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    by_cases e : i = j
    · subst j; exact H.loopless _
    · exact ind _ _ e
  · intro a B ndB sz incl
    have le := ndB.length_le_of_subset (l₂ := fiber a) (fun x hx => (mem ..).mpr (incl _ hx))
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < B.length by omega)
    have ka : a ∈ K := List.mem_filter.mpr ⟨(all _).mpr (List.mem_map.mpr ⟨x,by simp,(incl _ hx).2⟩),
      decide_eq_true (by omega)⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ka
    let j : Fin K.length := ⟨i,hi⟩
    exact ⟨r j,⟨j,rfl⟩,(spec j).2.trans eq⟩

open EdgeIndex

def succIndex {k} (i : Fin k) : Fin k := ⟨(i.val+1)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cycleEdges {k n} (hk : 3 ≤ k) (w : Fin k → Fin n)
    (inj : ∀ i j, i ≠ j → w i ≠ w j) :
    ((List.finRange k).map (fun i => edge (w i) (w (succIndex i)))).Nodup := by
  apply (List.nodup_finRange k).map
  intro i j ne eq
  have inv a b (e : w a = w b) : a = b := Classical.byContradiction (fun h => inj _ _ h e)
  have h := congrArg ends eq
  rcases ends_cases (w i) (w (succIndex i)) with li | li <;>
    rcases ends_cases (w j) (w (succIndex j)) with lj | lj <;> rw [li,lj] at h <;> simp only [Prod.mk.injEq] at h
  all_goals first | exact ne (inv _ _ h.1) | exact ne (inv _ _ h.2) | skip
  all_goals
    have ij : i = succIndex j := inv _ _ (by first | exact h.1 | exact h.2)
    have ji : j = succIndex i := inv _ _ (by first | exact h.1.symm | exact h.2.symm)
    have a := congrArg Fin.val ij
    have b := congrArg Fin.val ji
    dsimp [succIndex] at a b
    have mod (z : Fin k) : (z.val+1)%k = if z.val+1 = k then 0 else z.val+1 := by
      split <;> rename_i e
      · simp [e]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [mod] at a b
    split at a <;> split at b <;> omega

private structure Paint {n} (G : SimpleGraph n) where
  col : Fin n → Fin n → Fin 7
  sym : ∀ u v, (col u v).val / 2 = (col v u).val / 2
  proper : ∀ u v w, G.adj u v → G.adj u w → v ≠ w → col u v ≠ col u w

namespace Paint
variable {n} {G : SimpleGraph n} (P : Paint G)

private def group (e : Edge n) := (P.col (ends e).1 (ends e).2).val / 2
private theorem group_edge (u v) : P.group (edge u v) = (P.col u v).val/2 := by
  unfold group; rcases ends_cases u v with h | h <;> simp [h,P.sym v u]
private def valid (e : Edge n) := e = edge (ends e).1 (ends e).2 ∧
  G.adj (ends e).1 (ends e).2 ∧ P.group e < 3
private theorem valid_edge (u v) (h : G.adj u v) (bound : (P.col u v).val < 6) :
    P.valid (edge u v) := by
  refine ⟨?_,?_,by rw [group_edge]; omega⟩
  · rcases ends_cases u v with e | e
    · rw [e]
    · rw [e]; exact edge_sym ..
  · rcases ends_cases u v with e | e <;> simp [e,h,G.symm _ _ h]

private def touch (e : Edge n) (u : Fin n) := u = (ends e).1 ∨ u = (ends e).2
private theorem touch_edge (u v z : Fin n) : touch (edge u v) z ↔ z = u ∨ z = v := by
  unfold touch; rcases ends_cases u v with h | h <;> rw [h] <;> grind

private def related (e f : Edge n) := P.valid e ∧ P.valid f ∧ P.group e = P.group f ∧ ∃ z, touch e z ∧ touch f z
private abbrev key (e : Edge n) := Quot.mk P.related e
private theorem key_eq (e f : Edge n) (h : P.related e f) : P.key e = P.key f := Quot.sound h
private def spare (u v : Fin n) := G.adj u v ∧ (P.col u v).val = 6
private theorem spare_sym {u v} (h : P.spare u v) : P.spare v u :=
  ⟨G.symm _ _ h.1,by have eq := P.sym u v; have a := h.2; have b := (P.col v u).isLt; omega⟩
private theorem spare_unique {u v w} (a : P.spare u v) (b : P.spare u w) : v = w := by
  apply Classical.byContradiction; intro ne
  exact P.proper _ _ _ a.1 b.1 ne (Fin.ext (a.2.trans b.2.symm))

private noncomputable def atColor (v : Fin n) (c : Fin 7) : Fin n := by
  classical
  exact if h : ∃ w, G.adj v w ∧ P.col v w = c then h.choose else v
private theorem atColor_eq (u v) (h : G.adj u v) : P.atColor u (P.col u v) = v := by
  classical
  have ex : ∃ w, G.adj u w ∧ P.col u w = P.col u v := ⟨v,h,rfl⟩
  simp only [atColor,dite_eq_left ex]
  exact Classical.byContradiction (fun ne => P.proper _ _ _ ex.choose_spec.1 h ne ex.choose_spec.2)

private theorem otherEnd (e : Edge n) (u) (hu : touch e u) :
    ∃ v, ∀ w, touch e w → w = u ∨ w = v := by
  rcases hu with rfl | rfl
  · exact ⟨_,fun _ h => h⟩
  · exact ⟨_,fun _ h => h.symm⟩

private theorem endpoint {e : Edge n} (ve : P.valid e) {v} (tv : touch e v) :
    ∃ w, G.adj v w ∧ e = edge v w := by
  rcases tv with rfl | rfl
  · exact ⟨_,ve.2.1,ve.1⟩
  · exact ⟨_,G.symm _ _ ve.2.1,ve.1.trans (edge_sym ..)⟩

private theorem pair_degree (g : Nat) (hg : g < 3) (v : Fin n) :
    ∃ L : List (Fin n), L.length ≤ 2 ∧
      ∀ w, G.adj v w → (P.col v w).val / 2 = g → w ∈ L := by
  let c : Fin 7 := ⟨2*g,by omega⟩
  let d : Fin 7 := ⟨2*g+1,by omega⟩
  refine ⟨[P.atColor v c,P.atColor v d],by simp,?_⟩
  intro w h eq
  have alt : P.col v w = c ∨ P.col v w = d := by
    by_cases e : (P.col v w).val = 2*g
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext (by dsimp [d]; omega))
  have pick := P.atColor_eq _ _ h
  rcases alt with h | h <;> rw [h] at pick <;> simp [pick]

private theorem samePair_third {v a b z : Fin n} {g : Nat} (hg : g < 3)
    (ha : G.adj v a) (hb : G.adj v b) (hz : G.adj v z)
    (ca : (P.col v a).val / 2 = g) (cb : (P.col v b).val / 2 = g)
    (cz : (P.col v z).val / 2 = g) (ne : a ≠ b) : z = a ∨ z = b := by
  obtain ⟨L,le,cover⟩ := P.pair_degree g hg v
  have ma := cover _ ha ca
  have mb := cover _ hb cb
  have mz := cover _ hz cz
  match L with
  | [] | [_] | [_,_] => simp_all <;> grind
  | _ :: _ :: _ :: _ => simp at le

private theorem hitCycle (S allow : Edge n → Prop) (need : List (Edge n) → Prop)
    (hit : ∀ a (B : List (Edge n)), B.Nodup → need B →
      (∀ e ∈ B, (P.valid e ∧ allow e) ∧ P.key e = a) → ∃ e, S e ∧ P.key e = a)
    {g k} (hg : g < 3) (hk : 3 ≤ k) (w : Fin k → Fin n)
    (inj : ∀ i j, i ≠ j → w i ≠ w j)
    (adj : ∀ i, G.adj (w i) (w (succIndex i)))
    (color : ∀ i, (P.col (w i) (w (succIndex i))).val/2 = g)
    (J : List (Fin k)) (ndJ : J.Nodup) (sz : need (J.map (fun i => edge (w i) (w (succIndex i)))))
    (ok : ∀ i ∈ J, allow (edge (w i) (w (succIndex i)))) :
    ∃ i, S (edge (w i) (w (succIndex i))) := by
  classical
  let e i := edge (w i) (w (succIndex i))
  let B := (List.finRange k).map e
  have valid i : P.valid (e i) := P.valid_edge _ _ (adj _) (by have := color i; omega)
  have group i : P.group (e i) = g := (P.group_edge ..).trans (color i)
  have next i : P.key (e i) = P.key (e (succIndex i)) := P.key_eq _ _
    ⟨valid _,valid _,(group _).trans (group _).symm,w (succIndex i),
      (touch_edge ..).mpr (.inr rfl),(touch_edge ..).mpr (.inl rfl)⟩
  let zero : Fin k := ⟨0,by omega⟩
  have chain (j : Nat) (less : j < k) : P.key (e zero) = P.key (e ⟨j,less⟩) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj : j < k := by omega
      have eq : succIndex (⟨j,hj⟩ : Fin k) = ⟨j+1,less⟩ := Fin.ext (Nat.mod_eq_of_lt less)
      exact (ih hj).trans (eq ▸ next ⟨j,hj⟩)
  have member f : f ∈ B ↔ ∃ i, e i = f := by simp [B]
  have edgeInfo u v (m : edge u v ∈ B) : G.adj u v ∧ (P.col u v).val / 2 = g := by
    obtain ⟨i,hi⟩ := (member _).mp m
    have a := (valid i).2.1
    rw [hi] at a
    refine ⟨?_,by rw [← P.group_edge,← hi,group]⟩
    rcases ends_cases u v with h | h <;> rw [h] at a
    · exact a
    · exact G.symm _ _ a
  let C : SimpleGraph n := {
    adj u v := edge u v ∈ B
    symm := fun u v h => edge_sym u v ▸ h
    loopless := fun v h => G.loopless _ (edgeInfo _ _ h).1 }
  have cadj i : C.adj (w i) (w (succIndex i)) := (member _).mpr ⟨i,rfl⟩
  have closed f z (vf : P.valid f) (vz : P.valid z) (grp : P.group f = P.group z)
      (touching : ∃ u, touch f u ∧ touch z u) (mf : f ∈ B) : z ∈ B := by
    obtain ⟨i,rfl⟩ := (member _).mp mf
    obtain ⟨u,fu,zu⟩ := touching
    have inC : ∃ j, w j = u := by
      rcases (touch_edge ..).mp fu with rfl | rfl <;> exact ⟨_,rfl⟩
    obtain ⟨j,rfl⟩ := inC
    obtain ⟨v,zv,ze⟩ := P.endpoint vz zu
    obtain ⟨a,b,ha,hb,ne⟩ := cycle_neighbours (G := C) hk w inj cadj j
    obtain ⟨ga,ca⟩ := edgeInfo _ _ ha
    obtain ⟨gb,cb⟩ := edgeInfo _ _ hb
    have cz : (P.col (w j) v).val / 2 = g := by rw [← P.group_edge,← ze,← grp,group]
    rcases P.samePair_third hg ga gb zv ca cb cz ne with rfl | rfl
    · exact ze ▸ ha
    · exact ze ▸ hb
  let inside : Quot P.related → Prop := Quot.lift (fun f => f ∈ B) (by
    rintro f z ⟨vf,vz,grp,u,fu,zu⟩
    exact propext ⟨closed _ _ vf vz grp ⟨u,fu,zu⟩,
      closed _ _ vz vf grp.symm ⟨u,zu,fu⟩⟩)
  have injective i j (ne : i ≠ j) : e i ≠ e j := by
    intro h
    have nd := List.pairwise_map.mp (cycleEdges hk w inj)
    have ordered p q (lt : p.val < q.val) : e p ≠ e q := by
      have law := (List.pairwise_iff_getElem.mp nd) p.val q.val (by simp) (by simp) lt
      simpa [e] using law
    by_cases lt : i.val < j.val
    · exact ordered _ _ lt h
    · exact ordered _ _ (by omega) h.symm
  obtain ⟨f,sf,eq⟩ := hit (P.key (e zero)) (J.map e) (ndJ.map _ injective) sz (by
    intro f hf; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact ⟨⟨valid _,ok _ hi⟩,(chain _ i.isLt).symm⟩)
  have insideZero : inside (P.key (e zero)) := (member _).mpr ⟨zero,rfl⟩
  have mf : f ∈ B := (show inside (P.key f) from eq ▸ insideZero)
  obtain ⟨i,rfl⟩ := (member _).mp mf
  exact ⟨i,sf⟩

private theorem paired_even (sym : ∀ u v, P.col u v = P.col v u) {k} (hk : 3 ≤ k) (w : Fin k → Fin n)
    (inj : ∀ i j, i ≠ j → w i ≠ w j) (adj : ∀ i, G.adj (w i) (w (succIndex i)))
    {g} (color : ∀ i, (P.col (w i) (w (succIndex i))).val / 2 = g) : k % 2 = 0 := by
  let c i := (P.col (w i) (w (succIndex i))).val % 2
  have step i : c (succIndex i) = 1 - c i := by
    have ne : i ≠ succIndex (succIndex i) := by
      intro eq
      have h := congrArg Fin.val eq
      have mod (x : Fin k) : (x.val+1)%k = if x.val+1 = k then 0 else x.val+1 := by
        split <;> rename_i he
        · simp [he]
        · exact Nat.mod_eq_of_lt (by omega)
      dsimp [succIndex] at h
      rw [mod i] at h
      split at h
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases endI : i.val+1+1 = k
        · rw [endI,Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    have paint := P.proper _ _ _ (G.symm _ _ (adj i)) (adj (succIndex i)) (inj _ _ ne)
    rw [sym (w (succIndex i)) (w i)] at paint
    have diff : (P.col (w i) (w (succIndex i))).val ≠ (P.col (w (succIndex i)) (w (succIndex (succIndex i)))).val :=
      fun eq => paint (Fin.ext eq)
    have := color i
    have := color (succIndex i)
    unfold c
    omega
  let z : Fin k := ⟨0,by omega⟩
  have walk (j : Nat) (lt : j < k) : c ⟨j,lt⟩ = if j%2 = 0 then c z else 1-c z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let i : Fin k := ⟨j,by omega⟩
      have eq : succIndex i = ⟨j+1,lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
      rw [← eq,step]
      have h := ih (by omega)
      change c i = _ at h
      rw [h]
      have cap : c z < 2 := Nat.mod_lt _ (by decide)
      split <;> split <;> omega
  let last : Fin k := ⟨k-1,by omega⟩
  have eq : succIndex last = z := Fin.ext (by dsimp [succIndex,last,z]; rw [show k-1+1=k by omega,Nat.mod_self])
  have e := step last
  rw [eq] at e
  have h : c last = _ := walk (k-1) last.isLt
  rw [h] at e
  split at e <;> omega

private def Packed (L : List (Edge n)) := ∀ a ∈ L, ∀ b ∈ L, ∀ v, touch a v → touch b v → a = b

private theorem packedIndices {n k} (w : Fin k → Fin n) (inj : ∀ i j, i ≠ j → w i ≠ w j)
    (J : List (Fin k)) (pair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      i ≠ succIndex j ∧ succIndex i ≠ j ∧ succIndex i ≠ succIndex j) :
    Packed (J.map fun i => edge (w i) (w (succIndex i))) := by
  intro a ha b hb u ta tb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  by_cases eq : i = j
  · rw [eq]
  have sep := pair i hi j hj eq
  have x := (Paint.touch_edge ..).mp ta
  have y := (Paint.touch_edge ..).mp tb
  have e₁ := inj _ _ eq
  have e₂ := inj _ _ sep.1
  have e₃ := inj _ _ sep.2.1
  have e₄ := inj _ _ sep.2.2
  grind

private theorem packedCuts (allow : Edge n → Prop) (rank : Fin n → Nat) :
    ∃ S : Edge n → Prop, (∀ e, S e → P.valid e ∧ allow e) ∧
    (∀ u v z, S (edge u v) → S (edge u z) → v = z) ∧
    (∀ u v z t, P.spare u v → S (edge u z) → S (edge v t) → rank u < rank z → rank v < rank t → False) ∧
    ∀ g k, g < 3 → 3 ≤ k → ∀ w : Fin k → Fin n, (∀ i j, i ≠ j → w i ≠ w j) →
      (∀ i, G.adj (w i) (w (succIndex i))) →
      (∀ i, (P.col (w i) (w (succIndex i))).val/2 = g) →
      ∀ J : List (Fin k), J.Nodup → 13 ≤ J.length →
      Packed (J.map fun i => edge (w i) (w (succIndex i))) →
      (∀ i ∈ J, allow (edge (w i) (w (succIndex i)))) → ∃ i, S (edge (w i) (w (succIndex i))) := by
  classical
  let pool a (L : List (Edge n)) := L.Nodup ∧ 13 ≤ L.length ∧ Packed L ∧
    ∀ e ∈ L, (P.valid e ∧ allow e) ∧ P.key e = a
  let block a := if h : ∃ L, pool a L then h.choose else []
  have spec a (ex : ∃ L, pool a L) : pool a (block a) := by simpa [block,ex] using ex.choose_spec
  let cand e := e ∈ block (P.key e)
  have valid e (m : cand e) : P.valid e ∧ allow e := by
    by_cases ex : ∃ L, pool (P.key e) L
    · exact ((spec _ ex).2.2.2 _ m).1
    · change e ∈ block (P.key e) at m
      simp only [block,dite_eq_right ex,List.not_mem_nil] at m
  have unique e f z (a : cand e) (b : cand f) (g : P.group e = P.group f) (te : touch e z) (tf : touch f z) : e = f := by
    have eq := P.key_eq _ _ ⟨(valid _ a).1,(valid _ b).1,g,z,te,tf⟩
    have m : f ∈ block (P.key e) := eq ▸ b
    by_cases ex : ∃ L, pool (P.key e) L
    · exact (spec _ ex).2.2.1 _ a _ m _ te tf
    · change e ∈ block (P.key e) at a
      simp only [block,dite_eq_right ex,List.not_mem_nil] at a
  let src (e : Edge n) := if rank (ends e).1 ≤ rank (ends e).2 then (ends e).1 else (ends e).2
  have atSrc u v (lt : rank u < rank v) : src (edge u v) = u := by
    rcases ends_cases u v with h | h <;> simp [src,h] <;> omega
  have srcEnd e : touch e (src e) := by unfold touch; dsimp [src]; split <;> simp
  let conflict e f := (∃ u, touch e u ∧ touch f u) ∨ P.spare (src e) (src f)
  let C : SimpleGraph (pairs n).length := {
    adj e f := P.key e ≠ P.key f ∧ cand e ∧ cand f ∧ conflict e f
    symm := by
      rintro e f ⟨ne,a,b,h | sp⟩
      · obtain ⟨u,eu,fu⟩ := h; exact ⟨Ne.symm ne,b,a,.inl ⟨u,fu,eu⟩⟩
      · exact ⟨Ne.symm ne,b,a,.inr (P.spare_sym sp)⟩
    loopless := fun _ h => h.1 rfl }
  let pick (fallback : Edge n) (v : Fin n) (g : Nat) := if h : ∃ f, cand f ∧ touch f v ∧ P.group f = g then h.choose else fallback
  let gs : List Nat := [0,1,2]
  let atV e v (groups : List Nat) := groups.map (pick e v)
  have atMem e v f (m : cand f) (tf : touch f v) (groups : List Nat) (g : P.group f ∈ groups) : f ∈ atV e v groups := by
    have ex : ∃ t, cand t ∧ touch t v ∧ P.group t = P.group f := ⟨f,m,tf,rfl⟩
    exact List.mem_map.mpr ⟨_,g,by simp [pick,ex,unique _ _ _ ex.choose_spec.1 m ex.choose_spec.2.2 ex.choose_spec.2.1 tf]⟩
  have inGs f (m : cand f) : P.group f ∈ gs := by have h := (valid _ m).1.2.2; simp [gs]; omega
  let mate v := P.atColor v 6
  have partner u v (sp : P.spare u v) : mate u = v := by simpa only [show P.col u v = 6 from Fin.ext sp.2] using P.atColor_eq _ _ sp.1
  let own base e u := atV base u (gs.erase (P.group e))
  let all base u := atV base u gs
  have owns base e u f (m : cand f) (t : touch f u) (ne : P.key e ≠ P.key f)
      (me : cand e) (te : touch e u) : f ∈ own base e u := by
    apply atMem _ _ _ m t
    apply (List.mem_erase_of_ne _).mpr (inGs _ m)
    intro eq; exact ne (P.key_eq _ _ ⟨(valid _ me).1,(valid _ m).1,eq.symm,u,te,t⟩)
  have locate base e z u a (ends : ∀ x, touch e x → x = u ∨ x = a) (h : C.adj e z) :
      z ∈ all base u ∨ z ∈ own base e a ∨ z ∈ all base (mate (src e)) := by
    obtain ⟨ne,me,m,⟨v,ev,zv⟩ | sp⟩ := h
    · rcases ends _ ev with rfl | rfl
      · exact .inl (atMem _ _ _ m zv _ (inGs _ m))
      · exact .inr (.inl (owns _ _ _ _ m zv ne me ev))
    · apply Or.inr; apply Or.inr; rw [partner _ _ sp]
      exact atMem _ _ _ m (srcEnd _) _ (inGs _ m)
  have bound : EdgeNeighborhoodAtMost C 13 := by
    rintro e f ⟨_,me,mf,⟨u,eu,fu⟩ | sp⟩
    · obtain ⟨a,ex⟩ := otherEnd _ _ eu
      obtain ⟨b,fx⟩ := otherEnd _ _ fu
      refine ⟨all e u ++ (own e e a ++ (own e f b ++ (all e (mate (src e)) ++ all e (mate (src f))))),?_,?_⟩
      · simp only [all,own,atV,List.length_append,List.length_map,List.length_erase_of_mem (inGs _ me),
          List.length_erase_of_mem (inGs _ mf)]; decide
      · intro z h
        simp only [List.mem_append]
        rcases h with h | h
        · rcases locate e e z _ _ ex h with h | h | h <;> grind
        · rcases locate e f z _ _ fx h with h | h | h <;> grind
    · obtain ⟨a,ex⟩ := otherEnd e _ (srcEnd _)
      obtain ⟨b,fx⟩ := otherEnd f _ (srcEnd _)
      refine ⟨all e (src e) ++ (all e (src f) ++ (own e e a ++ own e f b)),?_,?_⟩
      · simp only [all,own,atV,List.length_append,List.length_map,List.length_erase_of_mem (inGs _ me),
          List.length_erase_of_mem (inGs _ mf)]; decide
      · intro z h
        simp only [List.mem_append]
        rcases h with h | h
        · have opts := locate e e z _ _ ex h
          rw [partner _ _ sp] at opts
          grind
        · have opts := locate e f z _ _ fx h
          rw [partner _ _ (P.spare_sym sp)] at opts
          grind
  obtain ⟨S,sc,same,ind,hit⟩ := hitFibers C bound (by decide) P.key cand
  have sv e (se : S e) := valid _ (sc _ se)
  have compatible e f (se : S e) (sf : S f) (cl : conflict e f) : e = f := by
    by_cases eq : P.key e = P.key f
    · exact same _ _ se sf eq
    · exact False.elim (ind _ _ se sf ⟨eq,sc _ se,sc _ sf,cl⟩)
  refine ⟨S,sv,?_,?_,?_⟩
  · intro u v z a b
    have eq := compatible _ _ a b (.inl ⟨u,(touch_edge ..).mpr (.inl rfl),(touch_edge ..).mpr (.inl rfl)⟩)
    have en := congrArg ends eq
    rcases ends_cases u v with h | h <;> rcases ends_cases u z with t | t <;> rw [h,t] at en <;> grind
  · intro u v z t sp a b lt gt
    have eq := compatible _ _ a b (.inr (by rw [atSrc _ _ lt,atSrc _ _ gt]; exact sp))
    have touchV := (touch_edge v t v).mpr (.inl rfl)
    rw [← eq] at touchV
    rcases (touch_edge ..).mp touchV with vu | vz
    · exact G.loopless _ (vu ▸ sp.1)
    · have small := (sv _ a).1.2.2
      rw [group_edge,← vz,sp.2] at small
      contradiction
  · intro g k hg hk w inj adj col J nd sz pack ok
    apply P.hitCycle S allow (fun B => 13 ≤ B.length ∧ Packed B) _ hg hk w inj adj col J nd ⟨by simpa using sz,pack⟩ ok
    intro a L nd ⟨sz,pair⟩ h
    have ex : ∃ K, pool a K := ⟨L,nd,sz,pair,h⟩
    have good := spec _ ex
    apply hit a (block a) good.1 good.2.1
    intro e he
    have key := (good.2.2.2 _ he).2
    exact ⟨by change e ∈ block (P.key e); rw [key]; exact he,key⟩

include P in
private theorem decompose (lengths : ∀ g k, g < 3 → 3 ≤ k → ∀ w : Fin k → Fin n,
    (∀ i j, i ≠ j → w i ≠ w j) → (∀ i, G.adj (w i) (w (succIndex i))) →
    (∀ i, (P.col (w i) (w (succIndex i))).val/2 = g) → 26 ≤ k) : LinearArboricityAtMost G 4 := by
  classical
  let key u := fun v => u = v ∨ P.spare u v
  let keys := (List.finRange n).map key
  let rank u := keys.idxOf (key u)
  have rankSp u v (sp : P.spare u v) : rank u = rank v := by
    apply congrArg keys.idxOf
    funext z
    apply propext
    constructor
    · rintro (rfl | h)
      · exact .inr (P.spare_sym sp)
      · exact .inl (P.spare_unique sp h)
    · rintro (rfl | h)
      · exact .inr sp
      · exact .inl (P.spare_unique (P.spare_sym sp) h)
  obtain ⟨S,sv,matching,bridge,hit⟩ := P.packedCuts (fun _ => True) rank
  have different u v (sel : S (edge u v)) : rank u ≠ rank v := by
    intro eq
    have memKey z : key z ∈ keys := List.mem_map.mpr ⟨z,by simp,rfl⟩
    have ku := List.getElem_idxOf (List.idxOf_lt_length_of_mem (memKey u))
    have kv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (memKey v))
    have same : key u = key v := by rw [← ku,← kv]; congr 1
    have vv : key v v := .inl rfl
    rcases (show key u v from same ▸ vv) with rfl | sp
    · have h := (sv _ sel).1.2.1
      rcases ends_cases u u with e | e <;> rw [e] at h <;> exact G.loopless _ h
    · have h := (sv _ sel).1.2.2
      rw [group_edge,sp.2] at h; contradiction
  let color u v : Fin 4 := if S (edge u v) then 3 else ⟨(P.col u v).val / 2,by have := (P.col u v).isLt; omega⟩
  let F (c : Fin 4) : SimpleGraph n := {
    adj u v := G.adj u v ∧ color u v = c
    symm := fun u v h => ⟨G.symm _ _ h.1,by simpa only [color,edge_sym u v,P.sym u v] using h.2⟩
    loopless := fun v h => G.loopless _ h.1 }
  have three u v (h : (F 3).adj u v) : P.spare u v ∨ S (edge u v) := by
    by_cases m : S (edge u v)
    · exact .inr m
    · apply Or.inl
      have eq := congrArg Fin.val h.2
      simp [color,m] at eq
      exact ⟨h.1,by have := (P.col u v).isLt; omega⟩
  have small c (hc : c.val < 3) u v (h : (F c).adj u v) :
      (P.col u v).val / 2 = c.val ∧ ¬ S (edge u v) := by
    have eq := congrArg Fin.val h.2
    by_cases m : S (edge u v)
    · simp [color,m] at eq; omega
    · exact ⟨by simpa [color,m] using eq,m⟩
  refine ⟨F,?_,fun _ _ _ h => h.1,fun _ _ _ _ a b => a.2.symm.trans b.2,fun u v h => ⟨_,h,rfl⟩⟩
  intro c
  by_cases hc : c.val < 3
  · refine ⟨?_,?_⟩
    · intro v
      obtain ⟨L,le,cover⟩ := P.pair_degree _ hc v
      exact ⟨L,le,fun z h => cover _ h.1 (small _ hc _ _ h).1⟩
    · rintro ⟨k,hk,w,inj,adj⟩
      have old i := (adj i).1
      have long := lengths _ k hc hk w inj old (fun i => (small _ hc _ _ (adj i)).1)
      let pick (j : Fin 13) : Fin k := ⟨2*j.val,by have := j.isLt; omega⟩
      let J := (List.finRange 13).map pick
      have nd : J.Nodup := (List.nodup_finRange 13).map pick (by
        intro a b ne eq; have e := congrArg Fin.val eq; dsimp [pick] at e; exact ne (Fin.ext (by omega)))
      have up (j : Fin 13) : (succIndex (pick j)).val = 2*j.val+1 := Nat.mod_eq_of_lt (show 2*j.val+1 < k by have := j.isLt; omega)
      have pack := packedIndices w inj J (by
        intro i mi j mj ne
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp mi
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp mj
        have ab : a.val ≠ b.val := fun e => ne (congrArg pick (Fin.ext e))
        have x := up a; have y := up b
        exact ⟨fun e => by have h := congrArg Fin.val e; change 2*a.val = _ at h; omega,
               fun e => by have h := congrArg Fin.val e; change _ = 2*b.val at h; omega,
               fun e => by have h := congrArg Fin.val e; omega⟩)
      obtain ⟨i,hi⟩ := hit _ _ hc hk w inj old (fun i => (small _ hc _ _ (adj i)).1) J nd (by simp [J]) pack (by simp)
      exact (small _ hc _ _ (adj i)).2 hi
  · have ce : c = 3 := Fin.ext (by have := c.isLt; change c.val = 3; omega)
    subst c
    refine ⟨?_,?_⟩
    · intro u
      let z := if h : ∃ v, S (edge u v) then h.choose else u
      refine ⟨[P.atColor u 6,z],by simp,?_⟩
      intro v h
      rcases three _ _ h with sp | sel
      · have eq := P.atColor_eq _ _ sp.1
        rw [show P.col u v = 6 from Fin.ext sp.2] at eq
        simp [eq]
      · have ex : ∃ v, S (edge u v) := ⟨v,sel⟩
        simp [z,ex,matching _ _ _ ex.choose_spec sel]
    · rintro ⟨k,hk,w,inj,adj⟩
      have around i := cycle_indices (G := F 3) hk w inj adj i
      have atLeastOne (i : Fin k) : ∃ j, S (edge (w i) (w j)) := by
        obtain ⟨a,b,ha,hb,ne⟩ := around i
        rcases three _ _ ha with a' | a'
        · rcases three _ _ hb with b' | b'
          · exact False.elim (ne (P.spare_unique a' b'))
          · exact ⟨_,b'⟩
        · exact ⟨_,a'⟩
      let i := (List.finRange k).minOn (fun l => rank (w l))
        (List.ne_nil_of_mem (show (⟨0,by omega⟩ : Fin k) ∈ List.finRange k by simp))
      have low l : rank (w i) ≤ rank (w l) := List.apply_minOn_le_of_mem (f := fun l => rank (w l)) (by simp)
      obtain ⟨a,b,ha,hb,ne⟩ := around i
      obtain ⟨z,hz⟩ := atLeastOne i
      have impossible j (sp : P.spare (w i) (w j)) : False := by
        obtain ⟨t,ht⟩ := atLeastOne j
        have eq := rankSp _ _ sp
        have za := different _ _ hz
        have ta := different _ _ ht
        have := low z; have := low t
        exact bridge _ _ _ _ sp hz ht (by omega) (by omega)
      rcases three _ _ ha with sp | sa
      · exact impossible _ sp
      rcases three _ _ hb with sp | sb
      · exact impossible _ sp
      exact ne (matching _ _ _ sa sb)

end Paint
end GirthProof

private theorem factorPaint {n} (G : SimpleGraph n) (factor : Fin n → Fin n → Fin 4)
    (sym : ∀ u v, factor u v = factor v u)
    (cap : ∀ u (c : Fin 4), ∃ L : List (Fin n), L.length ≤ (if c = 3 then 1 else 2) ∧
      ∀ v, G.adj u v → factor u v = c → v ∈ L)
    : ∃ P : GirthProof.Paint G, ∀ u v, (P.col u v).val / 2 = (factor u v).val := by
  classical
  let row u c := (cap u c).choose
  have spec u c := (cap u c).choose_spec
  let label (u v : Fin n) : Fin 7 := if h : factor u v = 3 then 6 else
    ⟨2*(factor u v).val + ((row u (factor u v)).idxOf v)%2,by have b : (factor u v).val ≠ 3 := fun e => h (Fin.ext e); have := (factor u v).isLt; omega⟩
  have group u v : (label u v).val/2 = (factor u v).val := by
    dsimp [label]; split <;> rename_i h
    · rw [h]; decide
    · dsimp; omega
  let P : GirthProof.Paint G := ⟨label,fun u v => (group ..).trans ((congrArg Fin.val (sym u v)).trans (group ..).symm),by
    intro u v w hv hw ne eq
    have same : factor u v = factor u w := Fin.ext ((group ..).symm.trans ((congrArg (fun c : Fin 7 => c.val/2) eq).trans (group ..)))
    let L := row u (factor u w)
    have vm : v ∈ L := (spec ..).2 _ hv same
    have wm : w ∈ L := (spec ..).2 _ hw rfl
    have vx := List.idxOf_lt_length_of_mem vm
    have wx := List.idxOf_lt_length_of_mem wm
    have len : L.length ≤ _ := (spec u (factor u w)).1
    have h : L.idxOf v = L.idxOf w := by
      by_cases last : factor u w = 3
      · rw [ite_eq_left last] at len; omega
      · rw [ite_eq_right last] at len
        have e := congrArg Fin.val eq
        simp only [label,same,dite_eq_right last] at e
        change 2*_ + L.idxOf v % 2 = 2*_ + L.idxOf w % 2 at e
        omega
    exact ne (by rw [← List.getElem_idxOf vx,← List.getElem_idxOf wx]; congr 1)⟩
  exact ⟨P,group⟩

/-- Girth bound for three subgraphs of degree at most two and a spare matching.
The factors may contain odd cycles and the graph may be irregular. -/
theorem lac_delta7_factor_girth26 {n} (G : SimpleGraph n) (factor : Fin n → Fin n → Fin 4)
    (sym : ∀ u v, factor u v = factor v u)
    (cap : ∀ u (c : Fin 4), ∃ L : List (Fin n), L.length ≤ (if c = 3 then 1 else 2) ∧
      ∀ v, G.adj u v → factor u v = c → v ∈ L)
    (girth : GirthAtLeast G 26) : LinearArboricityAtMost G 4 := by
  obtain ⟨P,_⟩ := factorPaint G factor sym cap
  exact P.decompose (fun _ k _ hk w inj adj _ => Nat.le_of_not_gt (fun lt => girth k lt ⟨hk,w,inj,adj⟩))

open GirthProof EdgeIndex in
/-- Open the cycles of three degree-two factors, using only permitted endpoints.
When both ends of an auxiliary matching edge receive a chosen edge, at least
one of those chosen edges leads to a vertex of no higher rank. -/
theorem spaced_cycle_cuts {n} (H M : SimpleGraph n) (deg : DegreeAtMost H 6)
    (matching : DegreeAtMost M 1) (disjoint : ∀ u v, M.adj u v → ¬ H.adj u v)
    (permit : Fin n → Prop) (rank : Fin n → Nat)
    (enough : ∀ k, 3 ≤ k → ∀ w : Fin k → Fin n, (∀ i j, i ≠ j → w i ≠ w j) →
      (∀ i, H.adj (w i) (w (succIndex i))) →
      ∃ J : List (Fin k), J.Nodup ∧ 13 ≤ J.length ∧
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → i ≠ succIndex j ∧ succIndex i ≠ j ∧ succIndex i ≠ succIndex j) ∧
        ∀ i ∈ J, permit (w i) ∧ permit (w (succIndex i))) :
    ∃ (S : SimpleGraph n) (T : Fin 3 → SimpleGraph n),
      (∀ u v, S.adj u v → H.adj u v ∧ permit u ∧ permit v) ∧
      (∀ u v z, S.adj u v → S.adj u z → v = z) ∧
      (∀ u v z t, M.adj u v → S.adj u z → S.adj v t → rank u < rank z → rank v < rank t → False) ∧
      (∀ i, IsLinearForest (T i)) ∧
      (∀ i u v, (T i).adj u v → H.adj u v ∧ ¬ S.adj u v) ∧
      (∀ i j u v, (T i).adj u v → (T j).adj u v → i = j) ∧
      ∀ u v, H.adj u v → S.adj u v ∨ ∃ i, (T i).adj u v := by
  classical
  obtain ⟨c,cs,cap⟩ := degree_two_factorization H (d := 3) (by decide) deg
  let K : SimpleGraph n := {
    adj u v := H.adj u v ∨ M.adj u v
    symm := fun _ _ => Or.imp (H.symm _ _) (M.symm _ _)
    loopless := fun v h => h.elim (H.loopless _) (M.loopless _) }
  let f u v : Fin 4 := if M.adj u v then 3 else (c u v).castSucc
  have fs u v : f u v = f v u := by
    have eq : M.adj u v ↔ M.adj v u := ⟨M.symm _ _,M.symm _ _⟩
    simp only [f,eq,cs u v]
  have hm u v (h : H.adj u v) : ¬ M.adj u v := fun m => disjoint _ _ m h
  obtain ⟨P,grp⟩ := factorPaint K f fs (by
    intro u i
    by_cases last : i = 3
    · subst i
      obtain ⟨L,le,inc⟩ := matching u
      refine ⟨L,by simpa using le,?_⟩
      intro v _ eq
      apply inc
      apply Classical.byContradiction; intro no
      have h := congrArg Fin.val eq
      simp [f,no] at h; have := (c u v).isLt; omega
    · let j : Fin 3 := ⟨i.val,by have := i.isLt; have : i.val ≠ 3 := fun e => last (Fin.ext e); omega⟩
      obtain ⟨L,len,inc⟩ := cap u j
      refine ⟨L,by simpa [last] using len,?_⟩
      rintro v (h | m) eq
      · apply inc _ h
        exact Fin.ext (by simpa [f,hm _ _ h,j] using congrArg Fin.val eq)
      · exact False.elim (last (by simpa [f,m] using eq.symm)))
  let allow e := permit (ends e).1 ∧ permit (ends e).2
  have ok u v : allow (edge u v) ↔ permit u ∧ permit v := by
    rcases ends_cases u v with h | h <;> simp only [allow,h] <;> grind
  obtain ⟨sel,valid,unique,bridge,hit⟩ := P.packedCuts allow rank
  let S : SimpleGraph n := {
    adj u v := H.adj u v ∧ sel (edge u v)
    symm := fun _ _ h => ⟨H.symm _ _ h.1,edge_sym _ _ ▸ h.2⟩
    loopless := fun _ h => H.loopless _ h.1 }
  let T (i : Fin 3) : SimpleGraph n := {
    adj u v := H.adj u v ∧ ¬ sel (edge u v) ∧ c u v = i
    symm := fun u v h => ⟨H.symm _ _ h.1,edge_sym u v ▸ h.2.1,cs u v ▸ h.2.2⟩
    loopless := fun _ h => H.loopless _ h.1 }
  refine ⟨S,T,fun u v h => ⟨h.1,(ok ..).mp (valid _ h.2).2⟩,
    fun _ _ _ a b => unique _ _ _ a.2 b.2,?_,?_,fun _ _ _ h => ⟨h.1,fun e => h.2.1 e.2⟩,
    fun _ _ _ _ a b => a.2.2.symm.trans b.2.2,?_⟩
  · intro u v z t m su sv lt gt
    apply bridge _ _ _ _ ⟨.inr m,?_⟩ su.2 sv.2 lt gt
    have h := grp u v; simp [f,m] at h; have := (P.col u v).isLt; omega
  · intro j
    constructor
    · intro u; obtain ⟨L,sz,inc⟩ := cap u j
      exact ⟨L,sz,fun v h => inc _ h.1 h.2.2⟩
    · rintro ⟨k,hk,w,inj,adj⟩
      obtain ⟨J,nd,sz,pair,perm⟩ := enough k hk w inj (fun i => (adj i).1)
      obtain ⟨i,picked⟩ := hit j.val k j.isLt hk w inj (fun i => .inl (adj i).1)
        (by intro i; rw [grp]; have a : (T j).adj (w i) (w (succIndex i)) := adj i
            simp [f,hm _ _ a.1,a.2.2]) J nd sz (GirthProof.Paint.packedIndices w inj J pair)
        (fun i m => (ok ..).mpr (perm _ m))
      exact (adj i).2.1 picked
  · intro u v h
    by_cases s : sel (edge u v)
    · exact .inl ⟨h,s⟩
    · exact .inr ⟨_,h,s,rfl⟩

/-- Removing a matching that covers every vertex of degree seven leaves a
graph of maximum degree six, even when the matching is imperfect. -/
theorem lac_delta7_matching_girth26 {n} (G M : SimpleGraph n) (deg : DegreeAtMost G 7)
    (matching : DegreeAtMost M 1) (sub : ∀ u v, M.adj u v → G.adj u v)
    (covers : ∀ u, (neighbors G u).length = 7 → ∃ v, M.adj u v)
    (girth : GirthAtLeast G 26) : LinearArboricityAtMost G 4 := by
  classical
  let H : SimpleGraph n := {
    adj u v := G.adj u v ∧ ¬ M.adj u v
    symm := fun _ _ h => ⟨G.symm _ _ h.1,fun e => h.2 (M.symm _ _ e)⟩
    loopless := fun _ h => G.loopless _ h.1 }
  have mem u v : v ∈ neighbors G u ↔ G.adj u v := by simp [neighbors]
  have hdeg : DegreeAtMost H (2*3) := by
    intro u
    obtain ⟨L,le,inc⟩ := deg u
    have max := List.Nodup.length_le_of_subset (show (neighbors G u).Nodup from (List.nodup_finRange n).filter _)
      (l₂ := L) (fun v h => inc _ ((mem ..).mp h))
    by_cases full : (neighbors G u).length = 7
    · obtain ⟨v,adj⟩ := covers u full
      exact ⟨(neighbors G u).erase v,by rw [List.length_erase_of_mem ((mem ..).mpr (sub _ _ adj)),full]; decide,
        fun z h => (List.mem_erase_of_ne (fun (e : z = v) => h.2 (e.symm ▸ adj))).mpr ((mem ..).mpr h.1)⟩
    · exact ⟨neighbors G u,by omega,fun _ h => (mem ..).mpr h.1⟩
  obtain ⟨c,sym,cap⟩ := degree_two_factorization H (d := 3) (by decide) hdeg
  let f u v : Fin 4 := if M.adj u v then 3 else (c u v).castSucc
  apply lac_delta7_factor_girth26 G f _ _ girth
  · intro u v
    have iff : M.adj u v ↔ M.adj v u := ⟨M.symm _ _,M.symm _ _⟩
    simp only [f,iff,sym u v]
  · intro u i
    by_cases last : i = 3
    · subst i; obtain ⟨L,le,inc⟩ := matching u
      refine ⟨L,by simpa using le,?_⟩
      intro v _ eq
      apply inc
      apply Classical.byContradiction
      intro no
      have num := congrArg Fin.val eq
      simp [f,no] at num
      have := (c u v).isLt
      omega
    · let j : Fin 3 := ⟨i.val,by have := i.isLt; have : i.val ≠ 3 := fun e => last (Fin.ext e); omega⟩
      obtain ⟨L,le,inc⟩ := cap u j
      refine ⟨L,by simpa [last] using le,?_⟩
      intro v adj eq
      by_cases m : M.adj u v
      · exact False.elim (last (by simpa [f,m] using eq.symm))
      · apply inc _ ⟨adj,m⟩
        exact Fin.ext (by simpa [f,m,j] using congrArg Fin.val eq)

/-- Four linear forests suffice directly for a seven-edge-colored graph of girth at least twenty-five. -/
theorem lac_delta7_class1_girth25 {n} (G : SimpleGraph n) (col : EdgeColorable G 7)
    (girth : GirthAtLeast G 25) : LinearArboricityAtMost G 4 := by
  obtain ⟨c,s,p⟩ := col
  let P : GirthProof.Paint G := ⟨c,fun u v => by rw [s u v],p⟩
  apply P.decompose
  intro g k _ hk w inj adj col
  have lim : 25 ≤ k := Nat.le_of_not_gt (fun lt => girth _ lt ⟨hk,w,inj,adj⟩)
  have even := P.paired_even s hk w inj adj col
  omega

theorem lac_delta7_class1_girth39 {n} (G : SimpleGraph n) (col : EdgeColorable G 7)
    (girth : GirthAtLeast G 39) : LinearArboricityAtMost G 4 :=
  lac_delta7_class1_girth25 G col (fun k lt => girth k (by omega))

theorem lac_delta7_bipartite_girth25 {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7)
    (bip : Bipartite G) (girth : GirthAtLeast G 25) : LinearArboricityAtMost G 4 :=
  lac_delta7_class1_girth25 G (bipartite_edgeColorable G (by decide) deg bip) girth

theorem lac_delta7_class1_girth40 {n} (G : SimpleGraph n) (col : EdgeColorable G 7)
    (girth : GirthAtLeast G 40) : LinearArboricityAtMost G 4 :=
  lac_delta7_class1_girth39 G col (fun k lt => girth k (by omega))

theorem lac_delta7_bipartite_girth39 {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7)
    (bip : Bipartite G) (girth : GirthAtLeast G 39) : LinearArboricityAtMost G 4 :=
  lac_delta7_class1_girth39 G (bipartite_edgeColorable G (by decide) deg bip) girth

theorem lac_delta7_bipartite_girth40 {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7)
    (bip : Bipartite G) (girth : GirthAtLeast G 40) : LinearArboricityAtMost G 4 :=
  lac_delta7_class1_girth40 G (bipartite_edgeColorable G (by decide) deg bip) girth

end LinearArboricity.Solution
