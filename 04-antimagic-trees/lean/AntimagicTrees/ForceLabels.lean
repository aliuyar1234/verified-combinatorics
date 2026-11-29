import AntimagicTrees.Blocks
import AntimagicTrees.Gadgets

namespace AntimagicTrees

private def swapV {n : Nat} (a b x : Fin n) := if x=a then b else if x=b then a else x

private theorem twice {n} (a b x : Fin n) : swapV a b (swapV a b x)=x := by
  by_cases h : a=b <;> by_cases ha : x=a <;> by_cases hb : x=b <;> simp_all [swapV,Ne.symm]

/-- Exchange two labels in one parent's child block. All child-block multisets persist. -/
private theorem force_one {n} (T : FinTree n) (r a : Fin n) (ar : a ≠ r)
    (g : Fin n → Fin n) (hg : RootBijection r g) (target : Nat)
    (belongs : target ∈ (children T r (parent T r a)).map (fun v => (g v).val)) :
    ∃ g' : Fin n → Fin n, RootBijection r g' ∧ (g' a).val=target ∧
      (∀ v, v ≠ a → (g v).val ≠ target → g' v=g v) ∧
      ∀ w, ((children T r w).map g').Perm ((children T r w).map g) := by
  obtain ⟨b,hb,gb⟩ := List.mem_map.mp belongs
  obtain ⟨br,pb⟩ := List.mem_filter.mp hb
  have br' := (mem_nonroots ..).1 br
  have eqpar := of_decide_eq_true pb
  let sw := swapV a b
  let g' (v) := g (sw v)
  have inv (v) : sw (sw v)=v := twice a b v
  have sinj {u v} (e : sw u=sw v) : u=v := by simpa only [inv] using congrArg sw e
  have closed (w v) (hv : v ∈ children T r w) : sw v ∈ children T r w := by
    obtain ⟨hr,hp⟩ := List.mem_filter.mp hv
    have hpar := of_decide_eq_true hp
    apply List.mem_filter.mpr
    by_cases va : v=a
    · subst v
      simp [sw,swapV,br',mem_nonroots,eqpar,hpar]
    · by_cases vb : v=b
      · subst v
        simp [sw,swapV,va,ar,mem_nonroots,← eqpar,hpar]
      · simpa [sw,swapV,va,vb] using And.intro hr hp
  refine ⟨g',⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [g',sw,swapV,Ne.symm ar,Ne.symm br'] using hg.1
  · intro u v e; exact sinj (hg.2.1 _ _ e)
  · intro y; obtain ⟨x,hx⟩ := hg.2.2 y
    exact ⟨sw x,by simpa [g',inv] using hx⟩
  · simpa [g',sw,swapV] using gb
  · intro v va ne
    have vb : v ≠ b := fun h => ne (h ▸ gb)
    simp [g',sw,swapV,va,vb]
  · intro w
    have nd : (children T r w).Nodup := ((List.nodup_finRange n).erase r).filter _
    have perm : ((children T r w).map sw).Perm (children T r w) := by
      apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr (nd.imp fun h e => h (sinj e))) nd).2
      intro v
      constructor
      · intro h; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact closed w u hu
      · intro h; exact List.mem_map.mpr ⟨sw v,closed w v h,inv v⟩
    simpa [g',Function.comp_def] using perm.map g

/-- Once the parent blocks contain the two prescribed values, they can be attached
    to the named vertices without changing the sum of any child block. -/
theorem realize_two_values {n} (T : FinTree n) (r a b : Fin n) (ar : a ≠ r) (br : b ≠ r)
    (ab : a ≠ b) (A B : Nat) (distinct : A ≠ B) (values : Fin n → List Nat)
    (len : ∀ v, (children T r v).length=(values v).length)
    (all : ((List.finRange n).flatMap values).Perm ((List.range (n-1)).map (·+1)))
    (ma : A ∈ values (parent T r a)) (mb : B ∈ values (parent T r b)) :
    ∃ g : Fin n → Fin n, RootBijection r g ∧ (g a).val=A ∧ (g b).val=B ∧
      ∀ v, rootedSum T r g v = (g v).val+(values v).sum := by
  obtain ⟨g,hg,raw,_⟩ := realize_blocks T r (children T r) values (fun _ => .refl _) len all
  have maps (w) : ((children T r w).map fun v => (g v).val)=values w := by
    simp only [raw]; exact assigned_block T r (children T r) values (fun _ => .refl _) len w
  obtain ⟨ga,ha,wa,_,pa⟩ := force_one T r a ar g hg A (by simpa [maps] using ma)
  have pa' (w) : ((children T r w).map fun v => (ga v).val).Perm (values w) := by
    simpa [Function.comp_def,maps] using (pa w).map Fin.val
  obtain ⟨gab,hab,wb,stay,pb⟩ := force_one T r b br ga ha B ((pa' _).mem_iff.mpr mb)
  refine ⟨gab,hab,?_,wb,?_⟩
  · rw [stay a ab (wa ▸ distinct),wa]
  · intro w
    have perm := ((pb w).map Fin.val).trans (by simpa [Function.comp_def] using pa' w)
    have sub := perm.sum_nat
    simp [rootedSum,Function.comp_def] at sub ⊢
    exact sub

/-- Simultaneously install any finite list of distinct prescribed child labels. -/
theorem realize_marked {n} (T : FinTree n) (r : Fin n) (values : Fin n → List Nat)
    (len : ∀ v, (children T r v).length=(values v).length)
    (all : ((List.finRange n).flatMap values).Perm ((List.range (n-1)).map (·+1)))
    (marked : List (Fin n × Nat)) (vertices : (marked.map Prod.fst).Nodup)
    (labels : (marked.map Prod.snd).Nodup)
    (belongs : ∀ p ∈ marked, p.1≠r ∧ p.2 ∈ values (parent T r p.1)) :
    ∃ g : Fin n → Fin n, RootBijection r g ∧
      (∀ p ∈ marked, (g p.1).val=p.2) ∧
      ∀ w, ((children T r w).map (fun v => (g v).val)).Perm (values w) := by
  induction marked with
  | nil =>
    obtain ⟨g,hg,raw,_⟩ := realize_blocks T r (children T r) values (fun _ => .refl _) len all
    refine ⟨g,hg,by simp,fun w => ?_⟩
    simp only [raw,assigned_block T r (children T r) values (fun _ => .refl _) len w]
    exact .refl _
  | cons p ps ih =>
    obtain ⟨g,hg,fixed,maps⟩ := ih (List.nodup_cons.mp vertices).2 (List.nodup_cons.mp labels).2
      (fun x hx => belongs x (by simp [hx]))
    have head := belongs p (by simp)
    obtain ⟨g',hb,hp,stay,same⟩ := force_one T r p.1 head.1 g hg p.2
      ((maps _).mem_iff.mpr head.2)
    refine ⟨g',hb,?_,fun w => ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e | hm
      · exact e ▸ hp
      · have hv : x.1≠p.1 := fun e => (List.nodup_cons.mp vertices).1
            (List.mem_map.mpr ⟨x,hm,e⟩)
        have hl : x.2≠p.2 := fun e => (List.nodup_cons.mp labels).1
            (List.mem_map.mpr ⟨x,hm,e⟩)
        rw [stay x.1 hv (by rwa [fixed x hm]),fixed x hm]
    · apply List.Perm.trans _ (maps w)
      simpa [Function.comp_def] using (same w).map Fin.val

end AntimagicTrees
