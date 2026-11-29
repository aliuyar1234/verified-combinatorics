import AntimagicTrees.FourPhysicalFinish
import AntimagicTrees.FourRowInstall

namespace AntimagicTrees

structure FourRootLayout {q} (T : FinTree q) (r : Fin q) where
  groups : FourGroups
  member : groups∈fourProfileTable.map Prod.fst
  site : Fin 4 → Fin q
  away : ∀ i, site i≠r
  inj : ∀ i j, site i=site j → i=j
  names : ∀ v, v≠r → (T.deg v=2 ↔ ∃ i, site i=v)
  unary : ∀ i, (children T r (site i)).length=1
  base : FourSlots q
  point : ∀ v, slotLoad base v≤(children T r v).length ∧
    (children T r v).length-slotLoad base v≠1
  budget : (base.map fun p => p.2.2.2).sum≤20
  layout : ∀ spare∈[2,3], fourProfileCapacity groups spare =
    base.map Prod.snd ++ List.replicate ((base.map fun p => p.2.2.2).sum%2) (none,[],3) ++
    [(none,[],spare),(none,[],spare)]
  owner : ∀ s∈base, ∀ i, s.2.1=some i → s.1=site i
  pins : ∀ s∈base, ∀ i∈s.2.2.1, s.1=parent T r (site i)

def FourRootLayout.physical {q} {T : FinTree q} {r} (L : FourRootLayout T r) : FourPhysicalLayout T r :=
  ⟨L.groups,L.site,L.away,L.inj,L.names,L.unary,L.base,L.point,L.budget,L.layout,L.owner,L.pins⟩

theorem four_root_layout {q} (T : FinTree q) (odd : q%2=1) (four : T.deg2Count=4) :
    ∃ r, 3≤T.deg r ∧ Nonempty (FourRootLayout T r) := by
  obtain ⟨r,site,P,_,_,branch,si,named,chains,link,regular,width,different,catalog,_,_⟩ :=
    four_abstract_cores_separated_mem T odd four
  have dg i := (named (site i)).2 ⟨i,rfl⟩
  have away i : site i≠r := by intro eq; have := dg i; rw [eq] at this; omega
  obtain ⟨L,key⟩ := physical_layout_of_profile T r (by omega) site si dg away (fun v _ => named v)
    P chains link regular width different
  exact ⟨r,branch,⟨⟨L.groups,key ▸ catalog,L.site,L.away,L.inj,L.names,L.unary,L.base,L.point,L.budget,
    L.layout,L.owner,L.pins⟩⟩⟩

theorem odd_four_branch_zero_large {q} (T : FinTree q) (large : 57≤q)
    (odd : q%2=1) (four : T.deg2Count=4) : ∃ r, 3≤T.deg r ∧ GracefulAt T r := by
  obtain ⟨r,branch,⟨L⟩⟩ := four_root_layout T odd four
  refine ⟨r,branch,?_⟩
  apply large_at_physical_layout T r odd large L.physical
  obtain ⟨⟨k,a,b⟩,hm,eq⟩ := List.mem_map.mp L.member
  intro spare spareMem
  change ∃ C, FitsFlexibleFour L.groups spare C
  have ok := fourProfileTable_checked _ hm
  change k=L.groups at eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at spareMem
  rcases spareMem with rfl|rfl
  · exact ⟨a,eq ▸ four_flexible_of_fits ok.1⟩
  · exact ⟨b,eq ▸ four_flexible_of_fits ok.2⟩

end AntimagicTrees
