import AntimagicTrees.FourEvenSmall
import AntimagicTrees.FourOdd
import AntimagicTrees.FourSmallRows.Q9
import AntimagicTrees.FourLowSmallRows
import AntimagicTrees.FourAllGroups
import AntimagicTrees.FourPhysicalFinish
import AntimagicTrees.FourExceptionalCut
import AntimagicTrees.FourTenDoubleStar

namespace AntimagicTrees

private theorem small_complete_catalog {q} (odd : q%2=1) (lo : 9≤q) (hi : q≤55) : FourSmallCover q := by
  by_cases eq : q=9
  · subst q; exact FourOrder9.cover
  by_cases eq : q=11
  · subst q; exact FourOrder11.cover
  by_cases eq : q=13
  · subst q; exact FourOrder13.cover
  by_cases eq : q=15
  · subst q; exact FourOrder15.cover
  by_cases eq : q=17
  · subst q; exact FourOrder17.cover
  by_cases eq : q=19
  · subst q; exact FourOrder19.cover
  by_cases eq : q=21
  · subst q; exact FourOrder21.cover
  by_cases eq : q=23
  · subst q; exact FourOrder23.cover
  by_cases eq : q=25
  · subst q; exact FourOrder25.cover
  by_cases eq : q=27
  · subst q; exact FourOrder27.cover
  by_cases eq : q=29
  · subst q; exact FourOrder29.cover
  by_cases eq : q=31
  · subst q; exact FourOrder31.cover
  by_cases eq : q=33
  · subst q; exact FourOrder33.cover
  by_cases eq : q=35
  · subst q; exact FourOrder35.cover
  by_cases eq : q=37
  · subst q; exact FourOrder37.cover
  by_cases eq : q=39
  · subst q; exact FourOrder39.cover
  by_cases eq : q=41
  · subst q; exact FourOrder41.cover
  by_cases eq : q=43
  · subst q; exact FourOrder43.cover
  by_cases eq : q=45
  · subst q; exact FourOrder45.cover
  by_cases eq : q=47
  · subst q; exact FourOrder47.cover
  by_cases eq : q=49
  · subst q; exact FourOrder49.cover
  by_cases eq : q=51
  · subst q; exact FourOrder51.cover
  by_cases eq : q=53
  · subst q; exact FourOrder53.cover
  by_cases eq : q=55
  · subst q; exact FourOrder55.cover
  omega

theorem even_four_supported {q} (T : FinTree (q+1)) (odd : q%2=1) (size : 9≤q)
    (count : T.deg2Count=4) (l v : Fin (q+1)) (leaf : T.deg l=1) (high : 3≤T.deg v)
    (edge : T.adj v l=true) : IsAntimagic T := by
  obtain ⟨w,back,last⟩ := lastify_leaf T l v leaf edge
  let sw := swapLast l
  let R := relabel T sw (swapLast_inv l)
  let U := deleteLastLeaf R w last
  change sw w.castSucc=v at back
  have degree i : R.deg i=T.deg (sw i) := relabel_degrees T sw (swapLast_inv l) i
  have dw : 3≤R.deg w.castSucc := by rwa [degree,back]
  have dl : R.deg (Fin.last q)=1 := by
    have eq : sw (Fin.last q)=l := by simp [sw,swapLast]
    simpa [degree,eq] using leaf
  have uw : 2≤U.deg w := by
    have h := deleteLast_degree R w last w
    change R.deg w.castSucc=U.deg w+_ at h; simp at h; omega
  obtain ⟨old,oldInj,names⟩ := four_numbered_sites T count
  let lifted (i : Fin 4) := sw (old i)
  have oldDeg i : R.deg (lifted i)=2 := by
    rw [degree]; simpa [lifted,sw,swapLast_inv] using (names (old i)).2 ⟨i,rfl⟩
  have bound i : (lifted i).val<q := by
    have ne : lifted i≠Fin.last q := by intro eq; have h := oldDeg i; rw [eq,dl] at h; contradiction
    have limit := (lifted i).isLt
    have val : (lifted i).val≠q := fun h => ne (Fin.ext h)
    omega
  let sites (i : Fin 4) : Fin q := ⟨(lifted i).val,bound i⟩
  have lift i : (sites i).castSucc=lifted i := Fin.ext rfl
  have away i : sites i≠w := by
    intro eq; have h := oldDeg i; rw [←lift,eq] at h; omega
  have degSite i : U.deg (sites i)=2 := by
    have h := oldDeg i
    rw [←lift,deleteLast_degree R w last] at h; simpa [away,U] using h
  have inj i j (h : sites i=sites j) : i=j := by
    have he : lifted i=lifted j := (lift i).symm.trans ((congrArg Fin.castSucc h).trans (lift j))
    exact oldInj _ _ (by simpa [lifted,sw,swapLast_inv] using congrArg sw he)
  have named (x : Fin q) (xw : x≠w) : U.deg x=2 ↔ ∃ i, sites i=x := by
    constructor
    · intro dx
      have h : T.deg (sw x.castSucc)=2 := by
        rw [←degree,deleteLast_degree R w last]; simpa [xw,U] using dx
      obtain ⟨i,hi⟩ := (names _).1 h
      refine ⟨i,Fin.castSucc_inj.mp ((lift i).trans ?_)⟩
      simpa [lifted,sw,swapLast_inv] using congrArg sw hi
    · rintro ⟨i,rfl⟩; exact degSite i
  obtain ⟨L,raw,key,num,total,bounds⟩ := four_geometry_profile U w uw sites inj degSite away named
  have member := four_catalog_or_low raw num total bounds
  rw [←key] at member
  apply relabel_antimagic T sw (swapLast_inv l)
  by_cases splitKey : L.groups=fourSplitKey
  · exact exceptional_support_cut R w last dl dw odd L (.inl splitKey)
  by_cases exceptional : L.groups=fourLongKey ∧ (q=13 ∨ q=19)
  · exact exceptional_support_cut R w last dl dw odd L (.inr ⟨exceptional.1,by rcases exceptional.2 with h|h <;> omega⟩)
  apply extend_at_branch_or_support R w last w _ (.inl rfl) (show 0<U.deg w by omega)
  by_cases large : 57≤q
  · apply large_at_physical_layout U w odd large L
    intro spare hs
    rcases member with hm|hm
    · obtain ⟨⟨k,a,b⟩,hrow,eq⟩ := List.mem_map.mp hm
      change k=L.groups at eq
      have ok := fourProfileTable_checked _ hrow
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · exact ⟨a,eq ▸ four_flexible_of_fits ok.1⟩
      · exact ⟨b,eq ▸ four_flexible_of_fits ok.2⟩
    · exact low_large_rows _ hm splitKey _ hs
  · apply complete_at_physical_layout U w odd L
    intro p t even account
    rcases member with hm|hm
    · exact small_complete_catalog odd size (by omega) _ hm p t even account
    · have incl : L.groups∈lowSmallKeys q := List.mem_filter.mpr ⟨hm,decide_eq_true ⟨splitKey,by
        by_cases key : L.groups=fourLongKey
        · right; constructor <;> intro bad <;> apply exceptional <;> simp [key,bad]
        · exact .inl key⟩⟩
      exact low_small_rows odd size (by omega) _ incl p t even account

theorem even_four_complete {q} (T : FinTree (q+1)) (odd : q%2=1) (size : 9≤q)
    (count : T.deg2Count=4) : IsAntimagic T := by
  by_cases branch : ∃ r,3≤T.deg r
  · obtain ⟨r,hr⟩ := branch
    rcases branch_leaf_or_ten T (by omega) count r hr with ⟨l,w,leaf,high,adj⟩|⟨ten,b,ne,db,dr,branches,tips⟩
    · exact even_four_supported T odd size count l w leaf high adj
    · have eq : q=9 := by omega
      subst q; exact ten_double_star r b ne db dr branches count tips
  · exact all_four_one_branch T (by omega) ⟨0,by omega⟩ (fun v _ => by
      have h : ¬3≤T.deg v := fun d => branch ⟨v,d⟩; omega) (by omega)

end AntimagicTrees
