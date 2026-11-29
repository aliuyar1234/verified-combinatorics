import LinearArboricity.Konig
import LinearArboricity.EdgeIndex

namespace LinearArboricity.Solution
namespace FactorProof

theorem colorRelation {α β : Type} [DecidableEq α] [DecidableEq β] (A : List α) (B : List β)
    (allA : ∀ a, a ∈ A) (allB : ∀ b, b ∈ B) (R : α → β → Prop) {d} (pos : 0 < d)
    (left : ∀ a, ∃ L : List β, L.length ≤ d ∧ ∀ b, R a b → b ∈ L)
    (right : ∀ b, ∃ L : List α, L.length ≤ d ∧ ∀ a, R a b → a ∈ L) :
    ∃ c : α → β → Fin d, (∀ a b z, R a b → R a z → c a b = c a z → b = z) ∧
      ∀ b a z, R a b → R z b → c a b = c z b → a = z := by
  classical
  letI : BEq (α ⊕ β) := instBEqOfDecidableEq
  let U := A.map (Sum.inl : α → α ⊕ β) ++ B.map Sum.inr
  have all (v : α ⊕ β) : v ∈ U := by cases v <;> simp [U,allA,allB]
  let enc (v : α ⊕ β) : Fin U.length := ⟨U.idxOf v,List.idxOf_lt_length_of_mem (all _)⟩
  let dec (i : Fin U.length) := U[i.val]
  have inv v : dec (enc v) = v := List.getElem_idxOf _
  let F : SimpleGraph U.length := {
    adj x y := ∃ a b, R a b ∧ ((x = enc (.inl a) ∧ y = enc (.inr b)) ∨ (y = enc (.inl a) ∧ x = enc (.inr b)))
    symm := by rintro x y ⟨a,b,h,e⟩; exact ⟨a,b,h,e.symm⟩
    loopless := by
      rintro x ⟨a,b,_,e⟩
      have eq : enc (.inl a) = enc (.inr b) := by grind
      have := congrArg dec eq
      simp only [inv] at this
      contradiction }
  have lt a b (h : R a b) : F.adj (enc (.inl a)) (enc (.inr b)) := ⟨a,b,h,.inl ⟨rfl,rfl⟩⟩
  have inj (x y) (eq : enc x = enc y) : x = y := by simpa only [inv] using congrArg dec eq
  have bound : DegreeAtMost F d := by
    intro x
    cases hx : dec x with
    | inl a =>
      obtain ⟨L,sz,spec⟩ := left a
      refine ⟨L.map (fun b => enc (.inr b)),by simpa using sz,?_⟩
      rintro y ⟨z,b,h,(⟨ex,rfl⟩ | ⟨rfl,ex⟩)⟩
      · rw [ex,inv] at hx; cases hx; exact List.mem_map.mpr ⟨b,spec _ h,rfl⟩
      · rw [ex,inv] at hx; contradiction
    | inr b =>
      obtain ⟨L,sz,spec⟩ := right b
      refine ⟨L.map (fun a => enc (.inl a)),by simpa using sz,?_⟩
      rintro y ⟨a,z,h,(⟨ex,rfl⟩ | ⟨rfl,ex⟩)⟩
      · rw [ex,inv] at hx; contradiction
      · rw [ex,inv] at hx; cases hx; exact List.mem_map.mpr ⟨a,spec _ h,rfl⟩
  obtain ⟨c,sym,proper⟩ := bipartite_edgeColorable F pos bound
    ⟨fun x => (dec x).isLeft,by rintro x y ⟨a,b,_,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp [inv]⟩
  refine ⟨fun a b => c (enc (.inl a)) (enc (.inr b)),?_,?_⟩
  · intro a b z hb hz eq
    apply Classical.byContradiction; intro ne
    exact proper _ _ _ (lt _ _ hb) (lt _ _ hz) (fun e => ne (Sum.inr.inj (inj _ _ e))) eq
  · intro b a z ha hz eq
    apply Classical.byContradiction; intro ne
    exact proper _ _ _ (F.symm _ _ (lt _ _ ha)) (F.symm _ _ (lt _ _ hz))
      (fun e => ne (Sum.inl.inj (inj _ _ e))) ((sym ..).trans (eq.trans (sym ..)))

open EdgeIndex
private theorem sameEnds {n} {a b u v : Fin n} (eq : edge a b = edge u v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have h := congrArg ends eq
  rcases ends_cases a b with e | e <;> rcases ends_cases u v with f | f <;> rw [e,f] at h <;> grind

/-- Pair incidences at every vertex. Two-color the incidence graph between
edges and pairs. Its two colors orient each edge, with at most d edges each way. -/
private theorem orient {n d} (G : SimpleGraph n) (deg : DegreeAtMost G (2*d)) (pos : 0 < d) :
    ∃ out : Fin n → Fin n → Bool, (∀ u v, G.adj u v → out u v ≠ out v u) ∧
      ∀ u t, ∃ L : List (Fin n), L.length ≤ d ∧ ∀ v, G.adj u v → out u v = t → v ∈ L := by
  classical
  let N := neighbors G
  have mem u v : v ∈ N u ↔ G.adj u v := by simp [N,neighbors]
  have size u : (N u).length ≤ 2*d := by
    obtain ⟨L,sz,spec⟩ := deg u
    exact Nat.le_trans (List.Nodup.length_le_of_subset (show (N u).Nodup from (List.nodup_finRange n).filter _)
      (l₂ := L) (fun v h => spec _ ((mem ..).mp h))) sz
  let port u v : Fin d := ⟨((N u).idxOf v / 2)%d,Nat.mod_lt _ pos⟩
  have portVal u v (h : G.adj u v) : (port u v).val = (N u).idxOf v / 2 := by
    apply Nat.mod_eq_of_lt
    have := List.idxOf_lt_length_of_mem ((mem ..).mpr h)
    have := size u
    omega
  let incidence (e : Edge n) (j : Fin n × Fin d) := ∃ w, G.adj j.1 w ∧ edge j.1 w = e ∧ port j.1 w = j.2
  let ports := (List.finRange n).flatMap fun u => (List.finRange d).map fun j => (u,j)
  obtain ⟨c,left,right⟩ := colorRelation (List.finRange (pairs n).length) ports (by simp)
    (by rintro ⟨u,j⟩; simp [ports]) incidence (d := 2) (by decide) (by
      intro e
      let a := (ends e).1
      let b := (ends e).2
      refine ⟨[(a,port a b),(b,port b a)],by simp,?_⟩
      rintro ⟨u,j⟩ ⟨w,adj,eq,pe⟩
      change port u w = j at pe
      have h := ends_cases u w
      rw [eq] at h
      rcases h with h | h <;> simp [a,b,h,←pe]) (by
      rintro ⟨u,j⟩
      let pick (i : Nat) := edge u ((N u)[i]?.getD u)
      refine ⟨[pick (2*j.val),pick (2*j.val+1)],by simp,?_⟩
      rintro e ⟨w,adj,rfl,pe⟩
      have pv := portVal _ _ adj
      change port u w = j at pe
      rw [pe] at pv
      change j.val = (N u).idxOf w / 2 at pv
      have h : (N u).idxOf w = 2*j.val ∨ (N u).idxOf w = 2*j.val+1 := by omega
      have idx := List.idxOf_lt_length_of_mem ((mem ..).mpr adj)
      have val : pick ((N u).idxOf w) = edge u w := by simp [pick,List.getElem?_eq_getElem idx,List.getElem_idxOf idx]
      rcases h with h | h <;> rw [h] at val <;> simp [val])
  let label u v := c (edge u v) (u,port u v)
  have ins u v (h : G.adj u v) : incidence (edge u v) (u,port u v) := ⟨v,h,rfl,rfl⟩
  let out u v := decide (label u v = 0)
  have labelEq u v a b (eq : out u v = out a b) : label u v = label a b := by
    have iff : (label u v = 0) ↔ (label a b = 0) := by simpa only [out,decide_eq_decide] using eq
    have law : ∀ x y : Fin 2, (x = 0 ↔ y = 0) → x = y := by decide
    exact law _ _ iff
  refine ⟨out,?_,?_⟩
  · intro u v h eq
    have e := labelEq _ _ _ _ eq
    change c (edge u v) _ = c (edge v u) _ at e
    rw [edge_sym v u] at e
    have i := ins v u (G.symm _ _ h)
    rw [edge_sym v u] at i
    have uv : u = v := congrArg Prod.fst (left _ _ _ (ins _ _ h) i e)
    exact G.loopless _ (uv ▸ h)
  · intro u t
    let eligible j w := G.adj u w ∧ port u w = j ∧ out u w = t
    let get j := if h : ∃ w, eligible j w then h.choose else u
    refine ⟨(List.finRange d).map get,by simp,?_⟩
    intro v hv eq
    let j := port u v
    have existsW : ∃ w, eligible j w := ⟨v,hv,rfl,eq⟩
    have hw := existsW.choose_spec
    have same := labelEq _ _ _ _ (hw.2.2.trans eq.symm)
    dsimp only [label] at same
    rw [hw.2.1] at same
    have iw := ins _ _ hw.1
    rw [hw.2.1] at iw
    have e := right _ _ _ iw (ins _ _ hv) same
    have wv : existsW.choose = v := by rcases sameEnds e with h | h <;> grind
    exact List.mem_map.mpr ⟨j,by simp,by simp [get,existsW,wv]⟩

end FactorProof
open FactorProof in
/-- Petersen's factorization in bounded-degree form, valid on the original
vertex set even with incomplete factors. -/
theorem degree_two_factorization {n d} (G : SimpleGraph n) (pos : 0 < d) (deg : DegreeAtMost G (2*d)) :
    ∃ c : Fin n → Fin n → Fin d, (∀ u v, c u v = c v u) ∧
      ∀ u i, ∃ L : List (Fin n), L.length ≤ 2 ∧ ∀ v, G.adj u v → c u v = i → v ∈ L := by
  classical
  obtain ⟨out,flip,bound⟩ := orient G deg pos
  let R u v := G.adj u v ∧ out u v = true
  obtain ⟨col,left,right⟩ := colorRelation (List.finRange n) (List.finRange n) (by simp) (by simp) R pos
    (by intro u; obtain ⟨L,le,cov⟩ := bound u true; exact ⟨L,le,fun v h => cov _ h.1 h.2⟩)
    (by intro u; obtain ⟨L,le,cov⟩ := bound u false; refine ⟨L,le,?_⟩; intro v h
        have f := flip _ _ h.1; have e := h.2; exact cov _ (G.symm _ _ h.1) (by cases e' : out u v <;> simp_all))
  let c u v := if G.adj u v then (if out u v then col u v else col v u) else ⟨0,pos⟩
  have forward u v (h : R u v) : c u v = col u v := by simp [c,h.1,h.2]
  have sym u v : c u v = c v u := by
    by_cases h : G.adj u v
    · have ne := flip _ _ h
      cases a : out u v <;> cases b : out v u <;> simp_all [c,G.symm _ _ h]
    · simp [c,h,show ¬ G.adj v u from fun x => h (G.symm _ _ x)]
  refine ⟨c,sym,?_⟩
  intro u i
  let take (p : Fin n → Prop) := if h : ∃ v, p v then h.choose else u
  let fw v := R u v ∧ col u v = i
  let bw v := R v u ∧ col v u = i
  refine ⟨[take fw,take bw],by simp,?_⟩
  intro v adj eq
  by_cases yes : out u v = true
  · have r : R u v := ⟨adj,yes⟩
    have e := (forward _ _ r).symm.trans eq
    have ex : ∃ v, fw v := ⟨v,r,e⟩
    have choice := left _ _ _ ex.choose_spec.1 r (ex.choose_spec.2.trans e.symm)
    simp [take,ex,choice]
  · have r : R v u := ⟨G.symm _ _ adj,by have ne := flip _ _ adj; cases e' : out v u <;> simp_all⟩
    have e := (forward _ _ r).symm.trans ((sym _ _).symm.trans eq)
    have ex : ∃ v, bw v := ⟨v,r,e⟩
    have choice := right _ _ _ ex.choose_spec.1 r (ex.choose_spec.2.trans e.symm)
    simp [take,ex,choice]

open FactorProof in
/-- An ordering with at most d neighbors on either side gives d linear forests.
Each resulting path is monotone in the given order. -/
theorem lac_ordered {n d} (G : SimpleGraph n) (pos : 0 < d)
    (earlier : ∀ u, ∃ L : List (Fin n), L.length ≤ d ∧ ∀ v, G.adj u v → v.val < u.val → v ∈ L)
    (later : ∀ u, ∃ L : List (Fin n), L.length ≤ d ∧ ∀ v, G.adj u v → u.val < v.val → v ∈ L) :
    LinearArboricityAtMost G d := by
  classical
  let R (u v : Fin n) := G.adj u v ∧ u.val < v.val
  obtain ⟨c,left,right⟩ := colorRelation (List.finRange n) (List.finRange n) (by simp) (by simp) R pos
    (by intro u; obtain ⟨L,le,inc⟩ := later u; exact ⟨L,le,fun _ h => inc _ h.1 h.2⟩)
    (by intro v; obtain ⟨L,le,inc⟩ := earlier v; exact ⟨L,le,fun _ h => inc _ (G.symm _ _ h.1) h.2⟩)
  let F (i : Fin d) : SimpleGraph n := {
    adj u v := (R u v ∧ c u v = i) ∨ (R v u ∧ c v u = i)
    symm := fun _ _ => Or.symm
    loopless := by simp [R] }
  have sub i u v (h : (F i).adj u v) : G.adj u v := h.elim (fun h => h.1.1) (fun h => G.symm _ _ h.1.1)
  refine ⟨F,?_,sub,?_,?_⟩
  · intro i
    constructor
    · intro v
      let get (P : Fin n → Prop) := if h : ∃ a, P a then h.choose else v
      let P a := R a v ∧ c a v = i
      let Q a := R v a ∧ c v a = i
      refine ⟨[get P,get Q],by simp,?_⟩
      rintro a (h | h)
      · have ex : ∃ a, Q a := ⟨a,h⟩
        simp [get,ex,left _ _ _ ex.choose_spec.1 h.1 (ex.choose_spec.2.trans h.2.symm)]
      · have ex : ∃ a, P a := ⟨a,h⟩
        simp [get,ex,right _ _ _ ex.choose_spec.1 h.1 (ex.choose_spec.2.trans h.2.symm)]
    · rintro ⟨k,hk,w,inj,adj⟩
      let j := (List.finRange k).maxOn (fun l => (w l).val)
        (List.ne_nil_of_mem (show (⟨0,by omega⟩ : Fin k) ∈ List.finRange k by simp))
      have max (l : Fin k) : (w l).val ≤ (w j).val := List.le_apply_maxOn_of_mem (f := fun l => (w l).val) (by simp)
      obtain ⟨a,b,ha,hb,ne⟩ := cycle_indices hk w inj adj j
      have back l (h : (F i).adj (w j) (w l)) : R (w l) (w j) ∧ c (w l) (w j) = i := by
        rcases h with h | h
        · exact False.elim (Nat.not_lt_of_ge (max l) h.1.2)
        · exact h
      have x := back _ ha
      have y := back _ hb
      exact ne (right _ _ _ x.1 y.1 (x.2.trans y.2.symm))
  · intro i j u v hi hj
    change (R u v ∧ _) ∨ (R v u ∧ _) at hi hj
    dsimp only [R] at hi hj
    grind
  · intro u v h
    have ne : u ≠ v := fun e => G.loopless _ (e ▸ h)
    by_cases lt : u.val < v.val
    · exact ⟨c u v,.inl ⟨⟨h,lt⟩,rfl⟩⟩
    · exact ⟨c v u,.inr ⟨⟨G.symm _ _ h,by omega⟩,rfl⟩⟩

end LinearArboricity.Solution
