import AntimagicTrees.FourProfileCoverage

namespace AntimagicTrees

private theorem signed_prefix_outside {q e x : Nat} (big : 2*e<q)
    (low : e<x) (high : 2*x<q) :
    x∉(signedPairs e).map (signedResidue q) ∧ q-x∉(signedPairs e).map (signedResidue q) := by
  have ends y (h : y∈(signedPairs e).map (signedResidue q)) : y≤e ∨ q-e≤y := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hs
    have small := List.mem_range.mp hi
    change s∈[(↑(i+1):Int),-(↑(i+1):Int)] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    have eq1 : ((↑(i+1):Int)%(q:Int))=↑(i+1) := Int.emod_eq_of_lt (by omega) (by omega)
    have eq2 : (-(↑(i+1):Int))%(q:Int)=(q:Int)-(↑(i+1):Int) := by
      have shift : (-(↑(i+1):Int)+(q:Int))%(q:Int)=(-(↑(i+1):Int))%(q:Int) := by simp
      rw [←shift,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rcases he with rfl|rfl
    · left; unfold signedResidue; rw [eq1]; omega
    · right; unfold signedResidue; rw [eq2]; omega
  constructor <;> intro h <;> have := ends _ h <;> omega

/-- Install integer prefixes even when several virtual regular blocks
are assigned to the same vertex. The initial palette and the actual
residual widths determine the complementary packing. -/
theorem gracefulAt_of_joined_four_prefixes {q e} (T : FinTree q) (r : Fin q)
    (large : 57≤q) (odd : q%2=1) (lo : 2≤e) (hi : e≤9)
    (site : Fin 4 → Fin q) (apart : ∀ i, site i≠r) (si : ∀ i j, site i=site j → i=j)
    (incoming : Fin 4 → Int) (vi : ∀ i j, incoming i=incoming j → i=j)
    (partner : Fin 4 → Fin 4) (pi : ∀ i j, partner i=partner j → i=j)
    (data : Fin q → List Int) (all : ((List.finRange q).flatMap data).Perm (signedPairs e))
    (pins : ∀ i, incoming i∈data (parent T r (site i)))
    (siteSum : ∀ i, incoming i+(data (site i)).sum=incoming (partner i))
    (rest : ∀ v, (∀ i, site i≠v) → (data v).sum=0)
    (fit : ∀ v, (data v).length≤(children T r v).length)
    (room : ∀ v, (children T r v).length-(data v).length≠1) : GracefulAt T r := by
  let enc := signedResidue q
  let F v := (data v).map enc
  have mem i : incoming i∈signedPairs e := all.mem_iff.mp
    (List.mem_flatMap.mpr ⟨_,List.mem_finRange _,pins i⟩)
  obtain ⟨ts,len,nd,fresh⟩ := large_initial_core_packing odd large lo hi
  obtain ⟨inj,unique,symmetric,even⟩ := signed_pair_residues (q:=q) (e:=e) (by omega)
  apply gracefulAt_of_marked_prefixes T r odd site (fun i => enc (incoming i)) partner apart si
    (fun i j h => vi i j (inj _ (mem i) _ (mem j) h)) pi F _ ts unique symmetric even nd
  · intro t ht
    obtain ⟨ok,above⟩ := fresh t ht
    refine ⟨ok,?_⟩
    intro x hx
    apply signed_prefix_outside (by omega) (above x hx)
    obtain ⟨a,b,c⟩ := t
    simp [admissible] at ok
    simp [tripleIndices] at hx
    omega
  · simpa [F,List.map_flatMap] using all.map enc
  · simpa [F] using fit
  · simpa [F] using room
  · have size : ((List.finRange q).map fun v => (data v).length).sum=2*e := by
      simpa [signedPairs,List.length_flatMap,List.map_const',List.sum_replicate_nat,
        Function.comp_def,Nat.mul_comm] using all.length_eq
    have h := (capacity_accounting T r _ e size fit room).2.1
    simpa [F,len,show (q-1)/2=q/2 by omega] using h
  · intro i; exact List.mem_map.mpr ⟨_,pins i,rfl⟩
  · intro i
    change (signedResidue q (incoming i)+((data (site i)).map (signedResidue q)).sum)%q=_
    rw [signedResidue_sum (by omega),siteSum]
  · intro v hv
    have h := signedResidue_sum (q:=q) (by omega) 0 (data v)
    simpa [F,enc,signedResidue,rest v hv] using h

def joinedFourData (blocks : List (SignedBlock 4)) {q : Nat}
    (place : SignedBlock 4 → Fin q) (v : Fin q) : List Int :=
  blocks.flatMap fun b => if place b=v then b.labels else []

/-- A checked row may use extra pairs or triples from the same physical
parent. Only the sum of their widths counts against that parent's capacity. -/
theorem gracefulAt_of_placed_four_profile {q} (T : FinTree q) (r : Fin q)
    (large : 57≤q) (odd : q%2=1)
    (gs : FourGroups) (spare : Nat) (core : SignedCore 4) (ok : FitsFourProfile gs spare core)
    (site : Fin 4 → Fin q) (apart : ∀ i, site i≠r) (si : ∀ i j, site i=site j → i=j)
    (unary : ∀ i, (children T r (site i)).length=1)
    (place : SignedBlock 4 → Fin q)
    (owner : ∀ b∈core.blocks, ∀ i, b.owner=some i → place b=site i)
    (pins : ∀ b∈core.blocks, ∀ i∈b.pins, place b=parent T r (site i))
    (fit : ∀ v, (joinedFourData core.blocks place v).length≤(children T r v).length)
    (room : ∀ v, (children T r v).length-(joinedFourData core.blocks place v).length≠1) :
    GracefulAt T r := by
  obtain ⟨valid,modulus,lo,initial,_⟩ := ok
  obtain ⟨hi,_,labels,owners,heads,vi,pi,_,blocks⟩ := valid
  let e := core.indices.length
  let data := joinedFourData core.blocks place
  have collected : ((List.finRange q).flatMap data).Perm (core.blocks.flatMap SignedBlock.labels) := by
    have h := putBlocks_perm (core.blocks.map fun b => (place b,b.labels))
    have eq : data=putBlocks (core.blocks.map fun b => (place b,b.labels)) := by
      funext v
      simp [data,joinedFourData,putBlocks,List.flatMap_map,eq_comm]
    rw [eq]
    simpa [List.flatMap_map,Function.comp_def] using h
  have all : ((List.finRange q).flatMap data).Perm (signedPairs e) := by
    have init : signedIndices core.indices=signedPairs e := by
      change core.indices=(List.range e).map (·+1) at initial
      rw [initial]
      simp [signedIndices,signedPairs,List.flatMap_map]
    exact init ▸ collected.trans labels
  have member b (hb : b∈core.blocks) x (hx : x∈b.labels) : x∈data (place b) :=
    List.mem_flatMap.mpr ⟨b,hb,by simpa using hx⟩
  apply gracefulAt_of_joined_four_prefixes T r large odd lo hi site apart si
    core.incoming vi core.partner pi data all _ _ _ fit room
  · intro i
    obtain ⟨b,hb,pin⟩ := List.mem_flatMap.mp (heads.mem_iff.mpr (List.mem_finRange i))
    rw [←pins b hb i pin]
    exact member b hb _ ((blocks b hb).2.1 _ pin)
  · intro i
    obtain ⟨b,hb,hown⟩ := List.mem_filterMap.mp (owners.mem_iff.mpr (List.mem_finRange i))
    obtain ⟨width,_,atBlock⟩ := blocks b hb
    rw [hown] at atBlock
    obtain ⟨x,hx⟩ := singleton_of_length b.labels (width ▸ atBlock.1)
    have hm := member b hb x (by simp [hx])
    rw [owner b hb i hown] at hm
    have bound := fit (site i)
    rw [unary] at bound
    have pos := List.length_pos_of_mem hm
    obtain ⟨y,hy⟩ := singleton_of_length (data (site i)) (by change (data (site i)).length≤1 at bound; omega)
    have same : x=y := by simpa [hy] using hm
    simpa [hy,←same,hx,modulus] using atBlock.2
  · intro v outside
    have zero b (hb : b∈core.blocks) (atV : place b=v) : b.labels.sum=0 := by
      have h := (blocks b hb).2.2
      cases own : b.owner with
      | some i => exact False.elim (outside i ((owner b hb _ own).symm.trans atV))
      | none => simpa [own,modulus] using h
    have each (bs : List (SignedBlock 4)) (sub : ∀ b∈bs, b∈core.blocks) :
        (joinedFourData bs place v).sum=0 := by
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        have tail := ih (fun x hx => sub _ (by simp [hx]))
        by_cases atV : place b=v
        · simpa [joinedFourData,List.flatMap_cons,atV,List.sum_append_int,
            zero _ (sub _ (by simp)) atV] using tail
        · simpa [joinedFourData,List.flatMap_cons,atV] using tail
    exact each _ (fun _ h => h)

end AntimagicTrees
