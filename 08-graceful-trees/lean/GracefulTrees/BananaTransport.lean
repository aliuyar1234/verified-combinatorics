import GracefulTrees.BridgeJoin
import GracefulTrees.Banana
import GracefulTrees.HeightTwo

namespace GracefulTrees.Banana

private abbrev Fan (α : Type) := List (α × List α)
private def verts {α} (r : α) (gs : Fan α) := r::(gs.map Prod.fst ++ gs.flatMap Prod.snd)
private def links {α} (r : α) (gs : Fan α) :=
  gs.map (fun g => (r,g.1)) ++ gs.flatMap (fun g => g.2.map (fun x => (g.1,x)))
private def mapped {α β} (f : α → β) (gs : Fan α) : Fan β :=
  gs.map (fun g => (f g.1,g.2.map f))

private theorem vertsMap {α β} (f : α → β) (r : α) (gs : Fan α) :
    verts (f r) (mapped f gs)=(verts r gs).map f := by
  simp [verts,mapped,List.flatMap_map,List.map_flatMap,Function.comp_def]

private theorem linksMap {α β} (f : α → β) (r : α) (gs : Fan α) :
    links (f r) (mapped f gs)=(links r gs).map (fun e => (f e.1,f e.2)) := by
  simp [links,mapped,List.flatMap_map,List.map_flatMap,Function.comp_def]

private theorem edgeWeights (r : Nat) (gs : Branches) :
    (links r gs).map (fun e => absDiff e.1 e.2)=weights r gs := by
  simp [links,weights,List.map_flatMap,Function.comp_def]

private theorem vertsPerm (r : Nat) {gs hs : Branches} (p : gs.Perm hs) :
    (vertices r gs).Perm (vertices r hs) :=
  ((p.map _).append (p.flatMap_right _)).cons _

private theorem weightsPerm (r : Nat) {gs hs : Branches} (p : gs.Perm hs) :
    (weights r gs).Perm (weights r hs) := (p.map _).append (p.flatMap_right _)

private theorem reorder (gs : Branches) (cs : List Nat) (perm : (counts gs).Perm cs) :
    ∃ hs : Branches, hs.Perm gs ∧ counts hs=cs := by
  induction cs generalizing gs with
  | nil => have h := perm.length_eq; simp [counts] at h; subst gs; exact ⟨[],.refl _,rfl⟩
  | cons k ks ih =>
    obtain ⟨g,mem,len⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_cons_self (a:=k) (l:=ks)))
    have rem := List.perm_cons_erase mem
    have step := (rem.map (fun t : Nat × List Nat => t.2.length)).symm.trans perm
    rw [List.map_cons,len] at step
    obtain ⟨hs,good,cc⟩ := ih _ step.cons_inv
    exact ⟨g::hs,(good.cons _).trans rem.symm,by simp [counts,len,←cc]⟩

private theorem zipBranches (xs ys : Branches) (eq : counts xs=counts ys) :
    ∃ zs : Fan (Nat × Nat), mapped Prod.fst zs=xs ∧ mapped Prod.snd zs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => simp [counts] at eq
  | cons x xs ih =>
    cases ys with
    | nil => simp [counts] at eq
    | cons y ys =>
      have e := List.cons.inj eq
      obtain ⟨zs,f,s⟩ := ih ys e.2
      refine ⟨((x.1,y.1),x.2.zip y.2)::zs,?_,?_⟩
      · simp [mapped,List.map_fst_zip (Nat.le_of_eq e.1)] at f ⊢; exact f
      · simp [mapped,List.map_snd_zip (Nat.le_of_eq e.1.symm)] at s ⊢; exact s

private def lookup : List (Nat × Nat) → Nat → Nat
  | [],_ => 0
  | (u,v)::xs,x => if x=u then v else lookup xs x

private theorem lookupHit {xs : List (Nat × Nat)} (nd : (xs.map Prod.fst).Nodup)
    {u v} (mem : (u,v)∈xs) : lookup xs u=v := by
  induction xs with
  | nil => simp at mem
  | cons t xs ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst t; simp [lookup]
    · have n := List.nodup_cons.mp nd
      have diff : u≠t.1 := fun e => n.1 (e ▸ List.mem_map.mpr ⟨_,h,rfl⟩)
      simpa [lookup,diff] using ih n.2 h

private theorem assign (r s : Nat) (xs ys : Branches) (eq : counts xs=counts ys)
    (nd : (vertices r xs).Nodup) :
    ∃ f : Nat → Nat, f r=s ∧ mapped f xs=ys := by
  obtain ⟨zs,p₁,p₂⟩ := zipBranches xs ys eq
  let bindings := verts (r,s) zs
  have first : bindings.map Prod.fst=vertices r xs := (vertsMap Prod.fst (r,s) zs).symm.trans
    (congrArg (verts r) p₁)
  have unique : (bindings.map Prod.fst).Nodup := first ▸ nd
  let f := lookup bindings
  refine ⟨f,lookupHit unique List.mem_cons_self,?_⟩
  rw [←p₁,←p₂]
  simp only [mapped,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro g mem
  have h₁ : g.1∈bindings := List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map.mpr ⟨_,mem,rfl⟩))
  refine Prod.ext (lookupHit unique h₁) ?_
  apply List.map_congr_left
  intro v hv
  exact lookupHit unique (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,mem,hv⟩)))

/-- Assemble a labeling from an extracted parent numbering whose first m
children are the neighbors of vertex zero. -/
theorem height_two_labeling {q m} (p : Fin q → Fin (q+1)) (mq : m≤q)
    (bounds : ∀ j, if j.val<m then (p j).val=0 else 1≤(p j).val ∧ (p j).val≤m)
    : ∃ z, ∃ F : RootedLabeling {LevelTransfer.parentPattern q p with root:=z},
      m%2=1 → F.label 0=0 := by
  let hs := List.range' 1 m
  let kids (u : Nat) := ((List.finRange q).filter (fun j => decide (m≤j.val ∧ (p j).val=u))).map
    (fun j => j.val+1)
  let gs := hs.map (fun u => (u,kids u))
  have hub (x) : x∈hs ↔ 1≤x ∧ x≤m := by
    simp only [hs,List.mem_range',Nat.one_mul]
    exact ⟨by rintro ⟨i,h,rfl⟩; omega,by rintro ⟨a,b⟩; exact ⟨x-1,by omega,by omega⟩⟩
  have kid {u x} : x∈kids u ↔ ∃ j : Fin q, m≤j.val ∧ (p j).val=u ∧ j.val+1=x := by
    simp only [kids,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨j,⟨h,e⟩,v⟩; exact ⟨j,h,e,v⟩
    · rintro ⟨j,h,e,v⟩; exact ⟨j,⟨h,e⟩,v⟩
  have vert : vertices 0 gs=0::(hs++hs.flatMap kids) := by
    simp [vertices,gs,List.flatMap_map,Function.comp_def]
  have outer {x} : x∈hs.flatMap kids ↔ m<x ∧ x≤q := by
    constructor
    · intro h; obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp h
      obtain ⟨j,lo,_,rfl⟩ := kid.mp mem; have := j.isLt; omega
    · rintro ⟨lo,hi⟩; let j : Fin q := ⟨x-1,by omega⟩
      have hj : ¬j.val<m := by dsimp [j]; omega
      have b := bounds j; simp only [hj,ite_false] at b
      exact List.mem_flatMap.mpr ⟨_,(hub _).mpr b,kid.mpr ⟨j,by omega,rfl,by dsimp [j]; omega⟩⟩
  have nd : (vertices 0 gs).Nodup := by
    rw [vert]; apply List.nodup_cons.mpr
    refine ⟨by simp [hub,outer],List.pairwise_append.mpr ⟨List.nodup_range' ..,?_,?_⟩⟩
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun u _ => List.pairwise_map.mpr (((List.nodup_finRange q).filter _).imp
        (fun ne eq => ne (Fin.ext (Nat.add_right_cancel eq)))),?_⟩
      apply (List.nodup_range' (s:=1) (n:=m) 1).imp
      intro u v ne x hx y hy eq; subst y
      obtain ⟨i,_,a,e⟩ := kid.mp hx; obtain ⟨j,_,b,h⟩ := kid.mp hy
      have ij : i=j := Fin.ext (by omega)
      exact ne (a.symm.trans (ij ▸ b))
    · intro u hu v hv eq; have := (hub _).mp hu; have := outer.mp hv; omega
  have vperm : (vertices 0 gs).Perm (List.range (q+1)) := by
    apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
    intro x; simp only [vert,List.mem_cons,List.mem_append,hub,outer,List.mem_range]; omega
  have num : (counts gs).length+(counts gs).sum=q := by
    have lim := vperm.length_eq
    simp [counts,vertices,List.length_flatMap] at lim ⊢; omega
  have degree : (counts gs).length=m := by simp [counts,gs,hs]
  have chosen : ∃ s ys, (counts ys).Perm (counts gs) ∧
      (vertices s ys).Perm (List.range (q+1)) ∧ (weights s ys).Perm (List.range' 1 q) ∧
      (m%2=1 → s=0) := by
    by_cases odd : m%2=1
    · obtain ⟨ys,c,v,w⟩ := odd_counts (counts gs) (degree ▸ odd)
      rw [num] at v w; exact ⟨0,ys,c,v,w,fun _ => rfl⟩
    · obtain ⟨s,ys,c,v,w⟩ := all_counts (counts gs)
      rw [num] at v w; exact ⟨s,ys,c,v,w,fun h => False.elim (odd h)⟩
  obtain ⟨s,ys,cp,vp,wp,center⟩ := chosen
  obtain ⟨target,perm,countsEq⟩ := reorder ys _ cp
  obtain ⟨f,fr,fg⟩ := assign 0 s gs target countsEq.symm nd
  have fv := vertsMap f 0 gs
  rw [fr,fg] at fv
  have all : ((vertices 0 gs).map f).Perm (List.range (q+1)) :=
    fv ▸ (vertsPerm s perm).trans vp
  have inject {a b} (ha : a≤q) (hb : b≤q) (e : f a=f b) : a=b := by
    have ranged := ((vperm.map f).symm.trans all).nodup_iff.mpr List.nodup_range
    have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp ranged))
    have sep (i j : Nat) (hi : i≤q) (hj : j≤q) (lt : i<j) : f i≠f j := by
      have hh := pw i j (by simp; omega) (by simp; omega) lt
      change f ((List.range (q+1))[i]'(by simp; omega)) ≠ f ((List.range (q+1))[j]'(by simp; omega)) at hh
      rw [List.getElem_range,List.getElem_range] at hh
      exact hh
    by_cases lt : a<b
    · exact False.elim (sep _ _ ha hb lt e)
    by_cases gt : b<a
    · exact False.elim (sep _ _ hb ha gt e.symm)
    omega
  have rng {a} (ha : a≤q) : f a<q+1 := List.mem_range.mp (all.subset
    (List.mem_map.mpr ⟨a,vperm.mem_iff.mpr (List.mem_range.mpr (by omega)),rfl⟩))
  let lab (x : Fin (q+1)) : Fin (q+1) := ⟨f x.val,rng (Nat.le_of_lt_succ x.isLt)⟩
  obtain ⟨z,hz,z0⟩ := List.mem_map.mp (all.mem_iff.mpr (List.mem_range.mpr (by omega : 0<q+1)))
  let root : Fin (q+1) := ⟨z,List.mem_range.mp (vperm.subset hz)⟩
  have linksEq := linksMap f 0 gs
  rw [fr,fg] at linksEq
  let w (ab : Nat × Nat) := absDiff (f ab.1) (f ab.2)
  have edgePerm : ((links 0 gs).map w).Perm (List.range' 1 q) := by
    have h := (weightsPerm s perm).trans wp
    rw [←edgeWeights,linksEq] at h
    simpa [List.map_map,Function.comp_def,w] using h
  have edgeMem (j : Fin q) : ((p j).val,j.val+1)∈links 0 gs := by
    by_cases hj : j.val<m
    · have b := bounds j; simp only [hj,ite_true] at b
      apply List.mem_append_left; apply List.mem_map.mpr
      exact ⟨_,List.mem_map.mpr ⟨j.val+1,(hub _).mpr (by constructor <;> omega),rfl⟩,by simp [b]⟩
    · have b := bounds j; simp only [hj,ite_false] at b
      apply List.mem_append_right; apply List.mem_flatMap.mpr
      exact ⟨_,List.mem_map.mpr ⟨(p j).val,(hub _).mpr b,rfl⟩,
        List.mem_map.mpr ⟨_,kid.mpr ⟨j,by omega,rfl,rfl⟩,rfl⟩⟩
  let P := LevelTransfer.parentPattern q p
  let F : RootedLabeling {P with root:=root} :=
    ⟨lab,fun u v eq => Fin.ext (inject (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
      (congrArg Fin.val eq)),Fin.ext z0,by
      intro j
      have mem := edgePerm.subset (List.mem_map.mpr ⟨_,edgeMem j,rfl⟩)
      obtain ⟨i,_,h⟩ := List.mem_range'.mp mem
      change 0<w ((p j).val,j.val+1); omega,by
      intro i j eq
      have nd := edgePerm.nodup_iff.mpr (List.nodup_range' ..)
      have pw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp nd))
      obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp (edgeMem i)
      obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp (edgeMem j)
      have same : w (links 0 gs)[a]=w (links 0 gs)[b] := by rw [ea,eb]; exact eq
      have ne (x y : Nat) (hx : x<(links 0 gs).length) (hy : y<(links 0 gs).length)
          (lt : x<y) : w (links 0 gs)[x]≠w (links 0 gs)[y] :=
        pw x y hx hy lt
      have ab : a=b := by
        by_cases lt : a<b
        · exact False.elim (ne _ _ ha hb lt same)
        by_cases gt : b<a
        · exact False.elim (ne _ _ hb ha gt same.symm)
        omega
      subst b; have e := congrArg Prod.snd (ea.symm.trans eb)
      exact Fin.ext (Nat.add_right_cancel e)⟩
  exact ⟨root,F,fun odd => Fin.ext (fr.trans (center odd))⟩

theorem graceful_height_two {n q m} {T : FinTree n} (p : Fin q → Fin (q+1)) (mq : m≤q)
    (bounds : ∀ j, if j.val<m then (p j).val=0 else 1≤(p j).val ∧ (p j).val≤m)
    (tree : RealizesPattern T (LevelTransfer.parentPattern q p)) : IsGraceful T := by
  obtain ⟨_,F,_⟩ := height_two_labeling p mq bounds
  exact graceful_of_realizesPattern F tree

theorem zero_height_two {q m} (p : Fin q → Fin (q+1)) (mq : m≤q) (odd : m%2=1)
    (bounds : ∀ j, if j.val<m then (p j).val=0 else 1≤(p j).val ∧ (p j).val≤m) :
    Nonempty (RootedLabeling (LevelTransfer.parentPattern q p)) := by
  obtain ⟨_,F,atZero⟩ := height_two_labeling p mq bounds
  exact ⟨⟨F.label,F.inj,atZero odd,F.positive,F.distinct⟩⟩

/-- Join a rooted alpha branch to a height-two tree of odd root degree,
with any connecting path length. At length one this includes two deep
branches on opposite sides of a diameter-six center. -/
theorem graceful_height_two_branch_join {n q m} {T : FinTree n}
    (p : Fin q → Fin (q+1)) (mq : m≤q) (odd : m%2=1)
    (bounds : ∀ j, if j.val<m then (p j).val=0 else 1≤(p j).val ∧ (p j).val≤m)
    (length a b : Nat) (tree : RealizesPattern T ((LevelTransfer.alphaBranch a b).joinAt
      (((LevelTransfer.parentPattern q p).addPath length).zeroFirst) 0)) : IsGraceful T := by
  obtain ⟨F⟩ := zero_height_two p mq odd bounds
  exact LevelTransfer.graceful_alpha_branch_join a b (F.addPath length).zeroFirst rfl tree

end GracefulTrees.Banana

namespace GracefulTrees.Solution

theorem diameter_four_trees (n : Nat) (hn : 1≤n) (T : FinTree n) (d : T.DiameterLe 4) :
    IsGraceful T := by
  obtain ⟨q,m,p,mq,bounds,tree⟩ := T.diameter_four_numbering hn d
  exact Banana.graceful_height_two p mq bounds tree

end GracefulTrees.Solution
