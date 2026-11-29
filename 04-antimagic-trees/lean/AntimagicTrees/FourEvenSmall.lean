import AntimagicTrees.FourEvenSmallRows
import AntimagicTrees.FourSpider

namespace AntimagicTrees

private theorem even_small_rooted {n} (hn : n∈[6,8]) (T : FinTree n) (r a b c d : Fin n)
    (nd : [r,a,b,c,d].Nodup)
    (width : ∀ v, (children T r v).length=if v=r then n-5 else if v∈[a,b,c,d] then 1 else 0) :
    IsAntimagic T := by
  classical
  let addr (i : Fin 5) := [r,a,b,c,d].get i
  let site (i : Fin 4) := addr i.succ
  have inj (i j) (eq : addr i=addr j) : i=j := by
    have h := List.pairwise_iff_getElem.mp nd
    by_cases lt : i.val<j.val
    · exact False.elim (h _ _ i.isLt j.isLt lt eq)
    by_cases gt : j.val<i.val
    · exact False.elim (h _ _ j.isLt i.isLt gt eq.symm)
    exact Fin.ext (by omega)
  have si i j (e : site i=site j) := Fin.succ_inj.mp (inj _ _ e)
  have zero : addr 0=r := rfl
  have apart i : site i≠r := fun e => Fin.succ_ne_zero i (inj _ _ (e.trans zero.symm))
  have smem i : site i∈[a,b,c,d] := (List.mem_cons.mp ([r,a,b,c,d].get_mem i.succ)).resolve_left (apart i)
  have wone i : (children T r (site i)).length=1 := by simp [width,apart,smem]
  have up i : ∃ j, parent T r (site i)=addr j := by
    have pos := List.length_pos_of_mem ((member_child T r (parent T r (site i)) (site i)).2 ⟨apart i,rfl⟩)
    rw [width] at pos
    have mem : parent T r (site i)∈[r,a,b,c,d] := by split at pos <;> grind
    obtain ⟨j,hj⟩ := List.get_of_mem mem
    exact ⟨j,hj.symm⟩
  obtain ⟨i0,i1,i2,i3,raw,pattern⟩ := four_parent_profile T r addr inj zero wone up
  let p := nineParent i0 i1 i2 i3
  let row := smallEvenRow n i0 i1 i2 i3
  let top := (List.finRange 4).filter (fun i => p i.succ==0)
  have bound : top.length≤n-5 := by
    have ndTop : (top.map site).Nodup :=
      List.pairwise_map.mpr (((List.nodup_finRange 4).filter _).imp (fun ne e => ne (si _ _ e)))
    have le := length_bound (ys:=children T r r) ndTop (by
      intro v hv; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      have e : p i.succ=0 := eq_of_beq (List.mem_filter.mp hi).2
      exact (member_child ..).2 ⟨apart i,(raw i).trans ((congrArg addr e).trans zero)⟩)
    simpa [width] using le
  obtain ⟨all,vi,rootWidth,atSites,wi,separate⟩ := small_even_rows_cover n hn i0 i1 i2 i3 pattern bound
  let es := (List.finRange 5).map (fun j => (addr j,row.blocks j))
  let B := putBlocks es
  have atAddr i : B (addr i)=row.blocks i := indexed_block addr row.blocks inj i
  have away v (hv : v∉[r,a,b,c,d]) : B v=[] := List.flatMap_eq_nil_iff.mpr (by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have ne : v≠addr i := fun e => hv (e ▸ [r,a,b,c,d].get_mem i)
    simp [ne])
  have sizes v : (children T r v).length=(B v).length := by
    by_cases mem : v∈[r,a,b,c,d]
    · obtain ⟨j,rfl⟩ := List.get_of_mem mem
      rw [atAddr]
      induction j using Fin.cases with
      | zero => simpa [zero,width] using rootWidth.symm
      | succ i => exact (wone i).trans (atSites i).1.symm
    · have vr := fun e => mem (List.mem_cons.mpr (.inl e))
      have ns := fun e => mem (List.mem_cons.mpr (.inr e))
      simp [width,show v≠r from vr,show v∉[a,b,c,d] from ns,away v mem]
  have part := (putBlocks_perm es).trans (show (es.flatMap Prod.snd).Perm _ by simpa [es,List.flatMap_map] using all)
  let marks := (List.finRange 4).map (fun i => (site i,row.incoming i))
  obtain ⟨g,hg,fixed,assigned⟩ := realize_marked T r B sizes part marks
    (by change (((List.finRange 4).map _).map _).Nodup; rw [List.map_map]
        exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e => ne (si _ _ e))))
    (by change (((List.finRange 4).map _).map _).Nodup; rw [List.map_map]
        exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e => ne (vi _ _ e))))
    (by intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; refine ⟨apart i,?_⟩
        change row.incoming i∈B (parent T r (addr i.succ))
        rw [raw,atAddr]; exact (atSites i).2)
  have val i : (g (site i)).val=row.incoming i := fixed _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  let f := edgeLabels T r g
  have sum v : vertexSum T f v=(g v).val+(B v).sum := by
    rw [rootedSum_agrees T r v g f hg.1 (fun w hw => edgeLabels_parent T r w g hw)]
    exact congrArg ((g v).val+·) (assigned _).sum_nat
  have internal i : vertexSum T f (addr i)=row.weight i := by
    rw [sum,atAddr]; unfold SmallEvenRow.weight
    induction i using Fin.cases with
    | zero => simp [zero,hg.1]
    | succ j => rw [Fin.cases_succ]; exact congrArg (·+_) (val j)
  have leaf v (hv : v∉[r,a,b,c,d]) : vertexSum T f v=(g v).val := by simp [sum,away v hv]
  have different i v (hv : v∉[r,a,b,c,d]) : vertexSum T f (addr i)≠vertexSum T f v := by
    intro eq; rw [internal,leaf v hv] at eq
    rcases separate i (g v) eq with z|⟨j,h⟩
    · have vr := hg.2.1 v r (Fin.ext (z.trans hg.1.symm)); exact hv (by simp [vr])
    · have vs := hg.2.1 v (site j) (Fin.ext (h.trans (val j).symm))
      exact hv (vs ▸ [r,a,b,c,d].get_mem j.succ)
  refine ⟨f,edgeLabels_valid T r hg,?_⟩
  intro u v eq
  by_cases hu : u∈[r,a,b,c,d]
  · obtain ⟨i,rfl⟩ := List.get_of_mem hu
    by_cases hv : v∈[r,a,b,c,d]
    · obtain ⟨j,rfl⟩ := List.get_of_mem hv
      change vertexSum T f (addr i)=vertexSum T f (addr j) at eq
      rw [internal,internal] at eq
      exact congrArg addr (wi i j eq)
    · exact False.elim (different i v hv eq)
  · by_cases hv : v∈[r,a,b,c,d]
    · obtain ⟨j,rfl⟩ := List.get_of_mem hv
      exact False.elim (different j u hu eq.symm)
    · exact hg.2.1 _ _ (Fin.ext (by simpa [leaf u hu,leaf v hv] using eq))

/-- At orders six and eight, the four degree-two vertices leave at most one
branch. The named parent table checks every arrangement at that branch. -/
theorem even_four_small {n} (T : FinTree n) (hn : n=6 ∨ n=8) (count : T.deg2Count=4) : IsAntimagic T := by
  obtain ⟨a,b,c,d,nd,names⟩ := four_names T count
  let sites := [a,b,c,d]
  have name v : v∈sites ↔ T.deg v=2 := by simp [sites,names]
  obtain ⟨rest,perm⟩ := extract_names nd (fun v _ => List.mem_finRange v)
  have split : (sites++rest).Nodup := perm.nodup (List.nodup_finRange n)
  have apart v (hv : v∈rest) : v∉sites := fun hm => (List.nodup_append.mp split).2.2 v hm v hv rfl
  have pos v : 0<T.deg v := by
    by_cases e : v=a
    · subst v; rw [(names a).2 (by simp)]; decide
    · have de := degree_children T a v; simp [e] at de; omega
  have sums := (perm.map T.deg).sum_nat
  rw [degree_sum T a] at sums
  have da := (names a).2 (by simp); have db := (names b).2 (by simp)
  have dc := (names c).2 (by simp); have dd := (names d).2 (by simp)
  simp [da,db,dc,dd] at sums
  have len := perm.length_eq; simp at len
  let excess v := T.deg v-1
  have account (xs : List (Fin n)) : (xs.map T.deg).sum=xs.length+(xs.map excess).sum := by
    induction xs with
    | nil => rfl
    | cons v vs ih => have := pos v; simp [ih,excess]; omega
  rw [account rest] at sums
  have bound (v) (hv : v∈rest) : excess v≤(rest.map excess).sum := by
    have eq := ((List.perm_cons_erase hv).map excess).sum_nat
    simp only [List.map_cons,List.sum_cons] at eq; omega
  have noTwo v (hv : v∈rest) : T.deg v≠2 := fun h => apart _ hv ((name _).2 h)
  have choice : ∃ r∈rest, T.deg r=n-5 ∧ ∀ v∈rest, v≠r → T.deg v=1 := by
    by_cases big : ∃ r∈rest, 3≤T.deg r
    · obtain ⟨r,hr,high⟩ := big
      have br := bound r hr; change T.deg r-1≤(rest.map excess).sum at br
      refine ⟨r,hr,by omega,?_⟩
      intro v hv ne
      have pm := List.perm_cons_erase hr
      have mem := (List.mem_erase_of_ne ne).2 hv
      have eq := ((pm.trans ((List.perm_cons_erase mem).cons r)).map excess).sum_nat
      simp only [List.map_cons,List.sum_cons] at eq
      have := pos v
      change (rest.map excess).sum=T.deg r-1+(T.deg v-1+_) at eq; omega
    · obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos (l:=rest) (by omega)
      have ones v (hv : v∈rest) : T.deg v=1 := by
        have lo : ¬3≤T.deg v := fun h => big ⟨v,hv,h⟩
        have := noTwo v hv; have := pos v; omega
      have e : (rest.map excess).sum=0 := by
        have z v (hv : v∈rest) : excess v=0 := by simp [excess,ones v hv]
        simp [List.map_congr_left z,List.map_const',List.sum_replicate_nat]
      exact ⟨r,hr,by have := ones r hr; omega,fun v hv _ => ones v hv⟩
  obtain ⟨r,hr,dr,leaves⟩ := choice
  apply even_small_rooted (by simp [hn]) T r a b c d (List.nodup_cons.mpr ⟨apart _ hr,nd⟩)
  intro v
  have de := degree_children T r v
  by_cases vr : v=r
  · subst v; simpa [dr] using de.symm
  by_cases mem : v∈sites
  · have two := (name v).1 mem
    change (children T r v).length=if v=r then _ else if v∈sites then _ else _
    simp [vr,mem]; simp [vr,two] at de; omega
  · have hv : v∈rest := (List.mem_append.mp (perm.mem_iff.mp (List.mem_finRange v))).resolve_left mem
    have one := leaves v hv vr
    change (children T r v).length=if v=r then _ else if v∈sites then _ else _
    simp only [vr,mem,ite_false]; simp only [vr,ite_false,one] at de; omega

/-- All orders with at most one branching vertex and at most four
degree-two vertices. This includes paths and all subdivisions of a star
within the degree-two bound. -/
theorem all_four_one_branch {n} (T : FinTree n) (size : 3≤n) (r : Fin n)
    (unique : ∀ v, v≠r → T.deg v≤2) (count : T.deg2Count≤4) : IsAntimagic T := by
  by_cases few : T.deg2Count≤3
  · exact all_at_most_three n size T few
  have four : T.deg2Count=4 := by omega
  by_cases odd : n%2=1
  · apply isEdgeGraceful_implies_isAntimagic
    by_cases small : n≤9
    · exact odd_four_through_nine T odd small count
    · exact (odd_four_spider_at T r (by omega) odd four unique).edgeGraceful
  by_cases small : n≤9
  · by_cases h : n=4
    · subst n; exact antimagic_four T
    · exact even_four_small T (by omega) four
  have high : 5≤T.deg r := by
    let w v := (children T r v).length
    have estimate (xs : List (Fin n)) (non : ∀ v∈xs, v≠r) :
        (xs.map w).sum≤(xs.filter (fun v => T.deg v==2)).length := by
      induction xs with
      | nil => simp
      | cons v vs ih =>
        have vr := non v (by simp)
        have low := unique v vr
        have de := degree_children T r v
        simp only [vr,ite_false] at de
        change T.deg v=w v+1 at de
        have prev := ih (fun u hu => non u (by simp [hu]))
        by_cases eq : T.deg v=2 <;> simp [eq] <;> omega
    have list := List.perm_cons_erase (List.mem_finRange r)
    have eq := (list.map w).sum_nat
    have de := degree_children T r r
    simp at de
    change ((List.finRange n).map (fun v => (children T r v).length)).sum =
      w r+(((List.finRange n).erase r).map w).sum at eq
    rw [children_total] at eq
    have enough := estimate ((List.finRange n).erase r) (fun v hv => (mem_nonroots ..).1 hv)
    have cnt := (list.filter (fun v => T.deg v==2)).length_eq
    change T.deg2Count=_ at cnt
    change T.deg r=w r at de
    by_cases degree : T.deg r=2 <;> simp [degree] at cnt <;> omega
  cases n with
  | zero => omega
  | succ q => exact even_four_spider T r (by omega) (by omega) four high unique

end AntimagicTrees
