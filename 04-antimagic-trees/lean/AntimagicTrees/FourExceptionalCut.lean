import AntimagicTrees.FourAnyProfile
import AntimagicTrees.FourLowRows
import AntimagicTrees.FourEvenChainCut

namespace AntimagicTrees

private theorem slot_lower {q} {xs : FourSlots q} {s} (mem : s∈xs) :
    s.2.2.2≤slotLoad xs s.1 := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simp [slotLoad]
    · have := ih h; unfold slotLoad at *; simp only [List.map_cons,List.sum_cons]; omega

private theorem named_slot {q} {U : FinTree q} {w} (L : FourPhysicalLayout U w)
    (c : FourCapacity) (hc : c∈fourProfileCapacity L.groups 2) (nonempty : c.2.1≠[]) :
    ∃ v, (v,c)∈L.base := by
  rw [L.layout 2 (by simp)] at hc
  rcases List.mem_append.mp hc with h|h
  · rcases List.mem_append.mp h with hm|hf
    · obtain ⟨⟨v,k⟩,hv,rfl⟩ := List.mem_map.mp hm; exact ⟨v,hv⟩
    · have e := (List.mem_replicate.mp hf).2; simp [e] at nonempty
  · simp at h; simp [h] at nonempty

theorem exceptional_support_cut {q} (T : FinTree (q+1)) (w : Fin q) (last : LastLeafAt T w)
    (leaf : T.deg (Fin.last q)=1) (high : 3≤T.deg w.castSucc) (odd : q%2=1)
    (L : FourPhysicalLayout (deleteLastLeaf T w last) w)
    (bad : L.groups=fourSplitKey ∨ (L.groups=fourLongKey ∧ q≠11)) : IsAntimagic T := by
  let U := deleteLastLeaf T w last
  let s (i : Fin 4) := (L.site i).castSucc
  let par i := parent U w (L.site i)
  have parEdge i : T.adj (par i).castSucc (s i)=true := (parent_spec U w (L.site i) (L.away i)).1
  have si (i j : Fin 4) (ne : i≠j) : s i≠s j := fun eq => ne (L.inj _ _ (Fin.castSucc_inj.mp eq))
  have ds i : T.deg (s i)=2 := by
    have d := (L.names (L.site i) (L.away i)).2 ⟨i,rfl⟩
    simpa [s,deleteLast_degree T w last,L.away] using d
  have named v : T.deg v=2 ↔ v=s 0 ∨ v=s 1 ∨ v=s 2 ∨ v=s 3 := by
    constructor
    · intro hd
      induction v using Fin.lastCases with
      | last => omega
      | cast x =>
        have xw : x≠w := by intro eq; subst x; omega
        have dx : U.deg x=2 := by simpa [deleteLast_degree T w last,xw,U] using hd
        obtain ⟨i,hi⟩ := (L.names x xw).1 dx
        have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
        rcases h with rfl|rfl|rfl|rfl <;> simp [s,hi]
    · rintro (rfl|rfl|rfl|rfl) <;> apply ds
  have up (i j : Fin 4) (member : (some i,[j],1)∈fourProfileCapacity L.groups 2) :
      par j=L.site i := by
    obtain ⟨v,hv⟩ := named_slot L _ member (by simp)
    exact (L.pins _ hv j (by simp)).symm.trans (L.owner _ hv i rfl)
  have group (pins : List (Fin 4)) (member : (none,pins,2)∈fourProfileCapacity L.groups 2)
      (ne : pins≠[]) : ∃ z : Fin q, 3≤T.deg z.castSucc ∧ ∀ i∈pins, par i=z := by
    obtain ⟨z,hz⟩ := named_slot L _ member ne
    have bound := Nat.le_trans (slot_lower hz) (L.point z).1
    change 2≤(children U w z).length at bound
    have degrees := deleteLast_degree T w last z
    have de := degree_children U w z
    have highZ : 3≤T.deg z.castSucc := by
      by_cases zw : z=w
      · subst z; exact high
      · simp [zw] at de degrees; change T.deg z.castSucc=U.deg z at degrees; omega
    exact ⟨z,highZ,fun i hm => (L.pins _ hz i hm).symm⟩
  have down i j (h : par j=L.site i) : T.adj (s i) (s j)=true := by
    have adj := parEdge j; rwa [h] at adj
  have nonadj i j (h : par i≠L.site j) (h' : par j≠L.site i) : T.adj (s i) (s j)=false := by
    cases he : T.adj (s i) (s j) with
    | false => rfl
    | true =>
      have edge : U.adj (L.site i) (L.site j)=true := he
      rcases adjacent_orientation U w _ _ edge with x|x
      · exact False.elim (h x.1)
      · exact False.elim (h' x.1)
  rcases bad with splitKey|⟨longKey,notEleven⟩
  · obtain ⟨z,dz,parentZ⟩ := group [0,1] (by rw [splitKey]; decide +kernel) (by decide)
    have zne i : z≠L.site i := by intro eq; have h := ds i; unfold s at h; rw [eq] at dz; omega
    have p0 := parentZ 0 (by simp)
    have p1 := parentZ 1 (by simp)
    have p2 := up 1 2 (by rw [splitKey]; decide +kernel)
    have p3 := up 2 3 (by rw [splitKey]; decide +kernel)
    apply four_even_chain_cut T odd (s 2) (s 3) (s 0) (s 1) z.castSucc
      (by simp [si]) (fun v => by rw [named]; grind) dz
    · rw [T.symm (s 1) z.castSucc]; simpa [p1] using parEdge 1
    · have adj := (T.symm (s 2) (s 1)).trans (down 1 2 p2)
      rw [parent_of_root_neighbor T _ _ (si _ _ (by decide)) adj]
      exact fun eq => zne 2 (Fin.castSucc_inj.mp eq.symm)
    · exact nonadj _ _ (p3 ▸ fun eq => (by decide : (2:Fin 4)≠0) (L.inj _ _ eq)) (p0 ▸ zne 3)
    · intro _; exact nonadj _ _ (p2 ▸ fun eq => (by decide : (1:Fin 4)≠0) (L.inj _ _ eq)) (p0 ▸ zne 2)
  · obtain ⟨z,dz,parentZ⟩ := group [0] (by rw [longKey]; decide +kernel) (by decide)
    have zne i : z≠L.site i := by intro eq; have h := ds i; unfold s at h; rw [eq] at dz; omega
    have p0 := parentZ 0 (by simp)
    have p1 := up 0 1 (by rw [longKey]; decide +kernel)
    have p2 := up 1 2 (by rw [longKey]; decide +kernel)
    have p3 := up 2 3 (by rw [longKey]; decide +kernel)
    apply four_even_chain_cut T odd (s 2) (s 1) (s 3) (s 0) z.castSucc
      (by simp [si]) (fun v => by rw [named]; grind) dz
    · rw [T.symm (s 0) z.castSucc]; simpa [p0] using parEdge 0
    · have adj := (T.symm (s 2) (s 1)).trans (down 1 2 p2)
      have pa := parent_of_root_neighbor T _ _ (si _ _ (by decide)) adj
      rcases adjacent_orientation T (s 2) (s 0) (s 1) (down 0 1 p1) with h|h
      · rw [h.1]; exact fun eq => zne 1 (Fin.castSucc_inj.mp eq.symm)
      · exact False.elim (si 2 0 (by decide) (pa.symm.trans h.1))
    · exact nonadj _ _ (p1 ▸ fun eq => (by decide : (0:Fin 4)≠3) (L.inj _ _ eq))
        (p3 ▸ fun eq => (by decide : (2:Fin 4)≠1) (L.inj _ _ eq))
    · exact fun eq => False.elim (notEleven eq)

end AntimagicTrees
