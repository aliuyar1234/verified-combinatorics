import AntimagicTrees.FourCycle

namespace AntimagicTrees

private def swapSix (q i j : Nat) := [i,q-i,i+j,q-(i+j),j,q-j]

/-- Each admissible triple supplies both incoming opposite pairs and the
opposite differences on the two outgoing edges. -/
private theorem six_indices {q i j k} (ok : admissible q (i,j,k)=true) :
    (swapSix q i j).Perm ((tripleIndices (i,j,k)).flatMap (symmetricPair q)) := by
  simp [admissible] at ok
  have h : ([0,1,4,5,2,3] : List Nat).Perm [0,1,2,3,4,5] := by decide
  have h' : ([0,1,5,4,2,3] : List Nat).Perm [0,1,2,3,4,5] := by decide
  let xs := [i,q-i,j,q-j,k,q-k]
  rcases ok.2.2.2.2 with add | wrap
  · rw [show swapSix q i j=[i,q-i,k,q-k,j,q-j] by simp [swapSix,add]]
    exact h.map (fun u => xs[u]!)
  · rw [show swapSix q i j=[i,q-i,q-k,k,j,q-j] by simp [swapSix]; omega]
    exact h'.map (fun u => xs[u]!)

private theorem low_bound {q} {z : IndexTriple} (ok : admissible q z=true) :
    ∀ i∈tripleIndices z, 0<i ∧ 2*i<q := by
  obtain ⟨a,b,c⟩ := z
  simp [admissible] at ok
  simp [tripleIndices]; omega

private theorem two_swaps_supply {q} (lo : 13≤q) (odd : q%2=1) :
    ∃ (i j k l : Nat) (ts : List IndexTriple),
      0<i ∧ 0<j ∧ i+j<q ∧ 0<k ∧ 0<l ∧ k+l<q ∧
      let used := swapSix q i j++swapSix q k l
      used.Nodup ∧ (∀ x∈used, 0<x ∧ x<q ∧ q-x∈used) ∧
      (ts.flatMap tripleIndices).Nodup ∧
      (∀ z∈ts, admissible q z=true ∧ ∀ x∈tripleIndices z, x∉used ∧ q-x∉used) ∧
      ts.length=((q-1)/2-6)/3 := by
  obtain ⟨all,len,nd,valid⟩ := full_index_packing q odd
  obtain ⟨⟨i,j,s⟩,⟨k,l,t⟩,ts,rfl⟩ : ∃ a b ts, all=a::b::ts := by
    cases all with
    | nil => simp at len; omega
    | cons a tail =>
      cases tail with
      | nil => simp at len; omega
      | cons b ts => exact ⟨_,_,_,rfl⟩
  have first := valid _ (by simp : (i,j,s)∈_)
  have second := valid _ (by simp : (k,l,t)∈_)
  let ids := tripleIndices (i,j,s)++tripleIndices (k,l,t)
  let used := swapSix q i j++swapSix q k l
  have part : used.Perm (ids.flatMap (symmetricPair q)) := by
    rw [show ids.flatMap (symmetricPair q)=_ by exact List.flatMap_append]
    exact (six_indices first).append (six_indices second)
  change (tripleIndices (i,j,s)++(tripleIndices (k,l,t)++ts.flatMap tripleIndices)).Nodup at nd
  rw [←List.append_assoc,List.nodup_append] at nd
  have bounds x (hx : x∈ids) : 0<x ∧ 2*x<q := by
    rcases List.mem_append.mp hx with h | h
    · exact low_bound first x h
    · exact low_bound second x h
  have uniq : (ids.flatMap (symmetricPair q)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x hx => ?_,nd.1.imp_of_mem ?_⟩
    · have := bounds x hx; simp [symmetricPair]; omega
    · intro x y hx hy ne a ha b hb e
      have := bounds x hx; have := bounds y hy
      simp [symmetricPair] at ha hb; omega
  have mem x : x∈used ↔ ∃ y∈ids, x=y ∨ x=q-y := by
    rw [part.mem_iff]; simp [List.mem_flatMap,symmetricPair]
  have pos {a b c : Nat} (ok : admissible q (a,b,c)=true) : 0<a ∧ 0<b ∧ a+b<q := by
    simp [admissible] at ok; omega
  obtain ⟨pi,pj,sum1⟩ := pos first
  obtain ⟨pk,pl,sum2⟩ := pos second
  refine ⟨i,j,k,l,ts,pi,pj,sum1,pk,pl,sum2,part.symm.nodup uniq,?_,nd.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := (mem x).1 hx
    have := bounds y hy
    exact ⟨by omega,by omega,(mem _).2 ⟨y,hy,by omega⟩⟩
  · intro z hz
    have ok := valid z (by simp [hz])
    refine ⟨ok,?_⟩
    intro x hx
    have small := low_bound ok x hx
    have other := List.mem_flatMap.mpr ⟨z,hz,hx⟩
    have avoid (y) (hy : y∈ids) : y≠x := nd.2.2 y hy x other
    constructor <;> intro h
    all_goals obtain ⟨y,hy,eq⟩ := (mem _).1 h; have := bounds y hy; have := avoid y hy; omega
  · simp at len; omega

set_option maxHeartbeats 1100000 in
/-- Four independent unary sites. Each incoming edge takes an opposite pair
at its parent. Parent vertices may coincide if their child blocks have room. -/
theorem four_independent_pair_slots {q} (T : FinTree q) (r a b c d : Fin q) (odd : q%2=1)
    (nd : [r,a,b,c,d].Nodup)
    (room : ∀ v, let parents := [parent T r a,parent T r b,parent T r c,parent T r d]
      let width := 2*parents.count v+[a,b,c,d].count v
      width≤(children T r v).length ∧ (children T r v).length-width≠1)
    (unary : ∀ v, (children T r v).length=1 ↔ v∈[a,b,c,d]) : GracefulAt T r := by
  let p := parent T r a
  let s := parent T r b
  let h := parent T r c
  let w := parent T r d
  let res v := 2*[p,s,h,w].count v+[a,b,c,d].count v
  let entries i j k l : List (Fin q × List Nat) :=
    [(p,[i,q-i]),(s,[i+j,q-(i+j)]),(a,[j]),(b,[q-j]),
     (h,[k,q-k]),(w,[k+l,q-(k+l)]),(c,[l]),(d,[q-l])]
  let F i j k l := putBlocks (entries i j k l)
  have part i j k l : ((List.finRange q).flatMap (F i j k l)).Perm (swapSix q i j++swapSix q k l) :=
    putBlocks_perm _
  have lengths i j k l v : (F i j k l v).length=res v := by
    have cond (u : Fin q) (xs : List Nat) :
        (if v=u then xs else []).length=(if v=u then xs.length else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,cond,List.length_cons,List.length_nil,res,List.count_cons,List.count_nil,
      beq_iff_eq,Nat.reduceAdd]
    grind (splits := 12) only
  have total := (part 0 0 0 0).length_eq
  rw [List.length_flatMap] at total; simp only [lengths] at total
  change ((List.finRange q).map res).sum=2*6 at total
  have acc := capacity_accounting T r res 6 total (fun v => (room v).1) (fun v => (room v).2)
  obtain ⟨i,j,k,l,ts,pi,pj,hij,pk,pl,hkl,nu,sym,nt,good,tl⟩ := two_swaps_supply acc.1 odd
  obtain ⟨fill,fz,len,all⟩ := fill_prefixes T r odd _ nu sym (by simp [swapSix]) ts nt good
    (F i j k l) (part i j k l) (by simpa only [lengths] using fun v => (room v).1)
    (by simpa only [lengths] using fun v => (room v).2) (by simpa only [lengths,tl] using acc.2.1)
  let B v := F i j k l v++fill v
  let marks : List (Fin q × Nat) := [(a,i),(b,i+j),(c,k),(d,k+l)]
  have belongs z (hz : z∈marks) : z.1≠r ∧ z.2∈B (parent T r z.1) := by
    simp at nd; simp [marks] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [B,F,entries,putBlocks,p,s,h,w] <;> grind
  have marksNo : (marks.map Prod.snd).Nodup := by
    simp [swapSix] at nu; simp [marks]; grind
  obtain ⟨g,hg,fixed,blocks⟩ := realize_marked T r B len all marks
    (by simp [marks]; simp at nd; grind) marksNo belongs
  have ga := fixed (a,i) (by simp [marks]); have gb := fixed (b,i+j) (by simp [marks])
  have gc := fixed (c,k) (by simp [marks]); have gd := fixed (d,k+l) (by simp [marks])
  dsimp only at ga gb gc gd
  have disjoint (v) (hv : v∈[a,b,c,d]) : v≠p ∧ v≠s ∧ v≠h ∧ v≠w := by
    have small := (room v).1
    change res v≤_ at small
    rw [(unary v).2 hv] at small
    dsimp only [res] at small
    simp only [List.count_cons,List.count_nil,beq_iff_eq] at small
    grind (splits := 12) only
  let move v := if v=a then b else if v=b then a else if v=c then d else if v=d then c else v
  simp at nd
  have inj u v (eq : move u=move v) : u=v := by unfold move at eq; grind (splits := 16) only
  have H (v) : rootedSum T r g v%q=(g (move v)).val := by
    unfold rootedSum; rw [(blocks v).sum_nat]
    change ((g v).val+(F i j k l v++fill v).sum)%q=_
    rw [List.sum_append_nat,←Nat.add_assoc,Nat.add_mod,fz]; simp only [Nat.add_zero,Nat.mod_mod]
    have cond (u : Fin q) (xs : List Nat) :
        (if v=u then xs else []).sum=(if v=u then xs.sum else 0) := by split <;> rfl
    simp only [F,entries,putBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.sum_append_nat,cond,List.sum_cons,List.sum_nil,Nat.add_zero,move,
      show i+(q-i)=q by omega,show i+j+(q-(i+j))=q by omega,
      show k+(q-k)=q by omega,show k+l+(q-(k+l))=q by omega]
    by_cases va : v=a
    · subst v; simp [nd,disjoint a (by simp),ga,gb,Nat.mod_eq_of_lt hij]
    by_cases vb : v=b
    · subst v; simp [nd,Ne.symm,disjoint b (by simp),gb,ga,show i+j+(q-j)=i+q by omega,
        Nat.mod_eq_of_lt (by omega : i<q)]
    by_cases vc : v=c
    · subst v; simp [nd,Ne.symm,disjoint c (by simp),gc,gd,Nat.mod_eq_of_lt hkl]
    by_cases vd : v=d
    · subst v; simp [nd,Ne.symm,disjoint d (by simp),gd,gc,show k+l+(q-l)=k+q by omega,
        Nat.mod_eq_of_lt (by omega : k<q)]
    simp only [va,vb,vc,vd,↓reduceIte,Nat.add_zero]
    split <;> split <;> split <;> split <;> simp [←Nat.add_assoc,Nat.mod_eq_of_lt (g v).isLt]
  apply gracefulAt_of_rooted T r g hg
  · intro u v e; rw [H,H] at e; exact inj _ _ (hg.2.1 _ _ (Fin.ext e))
  · rw [H]; simp [move,nd,hg.1]

end AntimagicTrees
