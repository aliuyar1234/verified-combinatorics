import AntimagicTrees.PlainTrees
import AntimagicTrees.Complement

namespace AntimagicTrees

/-- The two zero vertices can be separated by block size or by reflecting every
    ordinary label while keeping the largest label on the one-child edge. -/
theorem even_unary_separated {q : Nat} (odd : q%2=1) (T : FinTree (q+1))
    (r b z : Fin (q+1)) (rb : r≠b) (unary : children T r b=[z])
    (others : ∀ v, v≠b → (children T r v).length≠1)
    (separate : ((children T r r).length=2 ∧ 0<(children T r z).length) ∨
      (children T r r).length≠(children T r z).length+2) : IsAntimagic T := by
  let all := List.finRange (q+1)
  let c := fun v => (children T r v).length
  let cap := fun v => if v=b then 0 else c v
  have split := List.perm_cons_erase (List.mem_finRange b)
  let rest := all.erase b
  have notb : b ∉ rest := (List.nodup_finRange _).not_mem_erase
  have same (v) (hv : v ∈ rest) : cap v=c v := by
    have ne : v ≠ b := fun e => notb (e ▸ hv)
    simp [cap,ne]
  have size : (all.map cap).sum=q-1 := by
    have h1 := (split.map cap).sum_nat
    have h2 := (split.map c).sum_nat
    change (all.map cap).sum=(cap b::rest.map cap).sum at h1
    change (all.map c).sum=(c b::rest.map c).sum at h2
    have he := List.map_congr_left same
    rw [he] at h1
    have cb : c b=1 := by simp [c,unary]
    have tot : (all.map c).sum=q := by simpa [all,c] using children_total T r
    simp only [List.sum_cons,show cap b=0 by simp [cap],Nat.zero_add] at h1
    simp only [List.sum_cons,cb] at h2
    omega
  have room (v) (_ : v ∈ all) : cap v ≠ 1 := by
    by_cases e : v=b
    · simp [cap,e]
    · simpa [cap,e,c] using others v e
  have zmem : z ∈ children T r b := by simp [unary]
  have ⟨znonroot,zp⟩ := List.mem_filter.mp zmem
  have rz := (mem_nonroots ..).1 znonroot
  have pz := of_decide_eq_true zp
  have bz : z ≠ b := by
    have h := (parent_spec T r z rz).2; rw [pz] at h; intro e; rw [e] at h; omega
  obtain ⟨initial,initialPart,initialOK⟩ := plain_zero_blocks all (List.nodup_finRange _) q odd cap room size
  obtain ⟨B0,part,valid0,chosen⟩ : ∃ B0 : Fin (q+1) → List Nat,
      (all.flatMap B0).Perm ((List.range (q-1)).map (·+1)) ∧
      (∀ v, (B0 v).length=cap v ∧ (B0 v).sum%q=0) ∧
      (c r≠c z+2 → (B0 r).sum≠q+(B0 z).sum) := by
    have ok v := initialOK v (List.mem_finRange v)
    by_cases collision : (initial r).sum=q+(initial z).sum
    · let B1 := fun v => reflectLabels q (initial v)
      have bound v x (hx : x ∈ initial v) : x≤q := by
        have h := initialPart.mem_iff.mp (List.mem_flatMap.mpr ⟨v,List.mem_finRange v,hx⟩)
        obtain ⟨i,hi,e⟩ := List.mem_map.mp h; simp at hi; omega
      refine ⟨B1,?_,?_,?_⟩
      · have perm := (initialPart.map (q-·)).trans (reflect_ground q)
        simpa [B1,reflectLabels,List.map_flatMap] using perm
      · exact fun v => ⟨by simp [B1,reflectLabels,(ok v).1],reflect_zero q _ (bound v) (ok v).2⟩
      · intro sizes eq
        have hr := reflect_sum q (initial r) (bound r)
        have hz := reflect_sum q (initial z) (bound z)
        change (B1 r).sum+(initial r).sum=_ at hr
        change (B1 z).sum+(initial z).sum=_ at hz
        rw [(ok r).1,show cap r=c r by simp [cap,rb]] at hr
        rw [(ok z).1,show cap z=c z by simp [cap,bz]] at hz
        have equal : c r*q=(c z+2)*q := by rw [Nat.add_mul]; omega
        exact sizes (Nat.eq_of_mul_eq_mul_right (show 0<q by omega) equal)
    · exact ⟨initial,initialPart,ok,fun _ => collision⟩
  have empty : B0 b=[] := List.length_eq_zero_iff.mp (by simpa [cap] using (valid0 b).1)
  let B := fun v => if v=b then [q] else B0 v
  have blen (v) : c v=(B v).length := by
    by_cases e : v=b
    · simp [B,e,c,unary]
    · simpa [B,cap,e] using (valid0 v).1.symm
  have bsum (v) : (B v).sum%q=0 := by
    by_cases e : v=b
    · simp [B,e]
    · simpa [B,e] using (valid0 v).2
  have asgn : (all.flatMap B).Perm ((List.range q).map (·+1)) := by
    have untouched : rest.flatMap B=rest.flatMap B0 := by
      simp only [List.flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro v hv
      simp [B,show v ≠ b from fun e => notb (e ▸ hv)]
    have h1 := split.flatMap_right B
    have h2 := split.flatMap_right B0
    change (all.flatMap B).Perm (B b++rest.flatMap B) at h1
    change (all.flatMap B0).Perm (B0 b++rest.flatMap B0) at h2
    simp [empty] at h2
    rw [untouched,show B b=[q] by simp [B]] at h1
    have grow : (List.range q).map (·+1) = (List.range (q-1)).map (·+1) ++ [q] := by
      cases q with
      | zero => simp at odd
      | succ k => simp [List.range_succ]
    rw [grow]
    exact h1.trans ((List.perm_append_comm).trans ((h2.symm.trans part).append_right _))
  obtain ⟨g,hg,hraw,hs⟩ := realize_blocks T r (children T r) B (fun _ => .refl _) blen
    (by simpa using asgn)
  have gz : (g z).val=q := by simp [hraw,assignedValue,rz,pz,unary,B]
  have bound (v x) (hx : x ∈ B0 v) : 0<x ∧ x<q := by
    have hm := part.mem_iff.mp (List.mem_flatMap.mpr ⟨v,List.mem_finRange v,hx⟩)
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
    simp at hi; omega
  let f := edgeLabels T r g
  have sums (v) : vertexSum T f v = (g v).val+(B v).sum := by
    rw [vertexSum_rooted T r v f]
    have mapEq : ((children T r v).map fun w => f (parentEdge T r w)) =
        ((children T r v).map fun w => (g w).val) := by
      apply List.map_congr_left
      intro w hw
      exact edgeLabels_parent T r w g ((mem_nonroots ..).1 (List.mem_filter.mp hw).1)
    rw [mapEq,← hs]
    change _ = (g v).val+_
    by_cases eq : v=r
    · simp [eq,hg.1]
    · simp [eq,f,edgeLabels_parent T r v g eq]
  have residues (v) : vertexSum T f v%q=(g v).val%q := by simp [sums,Nat.add_mod,bsum]
  apply two_zero_residues_antimagic (edgeLabels_valid T r hg) q r z
  · intro u v eq
    rw [residues,residues] at eq
    have hu := (g u).isLt
    have hv := (g v).isLt
    have iz (w) (h : (g w).val=q) := hg.2.1 w z (Fin.ext (h.trans gz.symm))
    have ir (w) (h : (g w).val=0) := hg.2.1 w r (Fin.ext (h.trans hg.1.symm))
    by_cases u0 : (g u).val=q <;> by_cases v0 : (g v).val=q
    · exact .inl ((iz u u0).trans (iz v v0).symm)
    · rw [u0,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at eq
      exact .inr (.inr ⟨iz u u0,ir v eq.symm⟩)
    · rw [v0,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at eq
      exact .inr (.inl ⟨ir u eq,iz v v0⟩)
    · rw [Nat.mod_eq_of_lt (a := (g u).val) (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      exact .inl (hg.2.1 u v (Fin.ext eq))
  · rw [sums,sums,gz,hg.1,Nat.zero_add]
    rcases separate with ⟨rootSize,internal⟩ | different
    ·
      have root : (B r).sum=q := by
        have len := (valid0 r).1
        simp [cap,rb,c,rootSize] at len
        generalize e : B0 r = xs at len
        cases xs with
        | nil => simp at len
        | cons x xs =>
          cases xs with
          | nil => simp at len
          | cons y tail =>
            have nil : tail=[] := by
              apply List.length_eq_zero_iff.mp
              simp only [List.length_cons] at len; omega
            subst tail
            have h1 := bound r x (by simp [e])
            have h2 := bound r y (by simp [e])
            have modq := (valid0 r).2
            simp [e] at modq
            simp [B,rb,e]
            have hlt : x+y < q+q := by omega
            have heq : x+y=q := by
              by_cases low : x+y < q
              · rw [Nat.mod_eq_of_lt low] at modq; omega
              · have hr : x+y=q+(x+y-q) := by omega
                have hrem : x+y-q < q := by omega
                rw [hr,Nat.add_mod_left,Nat.mod_eq_of_lt hrem] at modq; omega
            exact heq
      have bpos : 0 < (B z).sum := by
        have sz := blen z
        have bz' : B z=B0 z := by simp [B,bz]
        obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (l := B z) (by simpa [← sz,c] using internal)
        have pos := (bound z x (bz' ▸ hx)).1
        have le := (List.perm_cons_erase hx).sum_nat
        simp only [List.sum_cons] at le
        omega
      rw [root]; omega
    · simpa [B,rb,bz] using chosen different

/-- In an even-order tree with a two-child root, give the unique one-child vertex's
    outgoing edge the largest label. Its internal child separates the two zero residues. -/
theorem even_unary_antimagic {q : Nat} (odd : q%2=1) (T : FinTree (q+1))
    (r b z : Fin (q+1)) (rb : r ≠ b) (rootSize : (children T r r).length=2)
    (unary : children T r b=[z]) (internal : 0 < (children T r z).length)
    (others : ∀ v, v ≠ b → (children T r v).length ≠ 1) : IsAntimagic T := by
  exact even_unary_separated odd T r b z rb unary others (.inl ⟨rootSize,internal⟩)

end AntimagicTrees
