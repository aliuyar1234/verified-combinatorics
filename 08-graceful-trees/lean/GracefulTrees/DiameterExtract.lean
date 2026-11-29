import GracefulTrees.DoubleExtraction

namespace GracefulTrees
namespace FinTree

/-- An indexed walk with exactly this many edges. -/
inductive Steps {n} (T : FinTree n) : Nat → Fin n → Fin n → Prop
  | nil (x) : Steps T 0 x x
  | cons {x y z k} : T.adj x y = true → Steps T k y z → Steps T (k+1) x z

theorem Steps.append {n k l x y z} {T : FinTree n} (a : T.Steps k x y)
    (b : T.Steps l y z) : T.Steps (k+l) x z := by
  induction a with
  | nil => simpa using b
  | cons e _ ih => simpa [Nat.succ_add] using Steps.cons e (ih b)

/-- Follow a simple path toward the index j from either side. -/
private theorem segment {n q} {T : FinTree n} (P : T.Chain q) (i j : Fin (q+1)) :
    T.Steps (absDiff i.val j.val) (P.vertex i) (P.vertex j) := by
  by_cases eq : i.val=j.val
  · have := Fin.ext eq; subst j; simpa [absDiff] using Steps.nil (T:=T) (P.vertex i)
  by_cases lt : i.val<j.val
  · let s : Fin q := ⟨i.val,by have := j.isLt; omega⟩
    have next := segment P s.succ j
    have len : absDiff i.val j.val=absDiff s.succ.val j.val+1 := by
      simp only [absDiff,Fin.val_succ,s]; split <;> split <;> omega
    rw [len]; exact .cons (P.step s) next
  · let s : Fin q := ⟨i.val-1,by have := i.isLt; omega⟩
    have fromI : s.succ=i := Fin.ext (by simp [s]; omega)
    have next := segment P s.castSucc j
    have len : absDiff i.val j.val=absDiff s.castSucc.val j.val+1 := by
      simp only [absDiff,Fin.val_castSucc,s]; split <;> split <;> omega
    rw [len,←fromI]; exact .cons ((T.symm _ _).trans (P.step s)) next
termination_by absDiff i.val j.val
decreasing_by all_goals simp only [absDiff,Fin.val_succ,Fin.val_castSucc]; (repeat' split) <;> omega

private def ordered {n} (u v : Fin n) := if u.val<v.val then (u,v) else (v,u)

private theorem orderedMem {n} {T : FinTree n} {u v} (h : T.adj u v=true) :
    ordered u v ∈ T.edges := by
  have ne : u.val≠v.val := by
    intro e; obtain rfl := Fin.ext e; simp [T.loopless] at h
  unfold ordered; split <;>
    simp only [edges,edgeList,List.mem_flatMap,List.mem_map]
  · exact ⟨u,List.mem_finRange _,v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp_all⟩,rfl⟩
  · exact ⟨v,List.mem_finRange _,u,List.mem_filter.mpr ⟨List.mem_finRange _,by
      simp [show v.val<u.val by omega,T.symm v u,h]⟩,rfl⟩

private abbrev Coord (q : Nat) := Fin (q+1) × Nat

private def leftDist {q} (p : Coord q) := p.1.val + p.2
private def rightDist {q} (p : Coord q) := q-p.1.val+p.2

private def close (a b : Nat) := a≤b+1 ∧ b≤a+1
private def compatible {q} (p r : Coord q) :=
  close (leftDist p) (leftDist r) ∧ close (rightDist p) (rightDist r)

private theorem flip {q} {p r : Coord q} (h : compatible p r) : compatible r p :=
  ⟨h.1.symm,h.2.symm⟩

/-- Grow a spanning tree outwards from the chosen path. A new vertex inherits
its parent's foot on the path and increases its depth by one. At full coverage
the recorded edges exhaust the frozen tree's edge count. -/
private theorem grow {n q} {T : FinTree n} (P : T.Chain q)
    (vs : List (Fin n)) (es : List (Fin n × Fin n)) (f : Fin n → Coord q)
    (vnd : vs.Nodup) (endup : es.Nodup) (size : es.length+1=vs.length)
    (inside : es ⊆ T.edges) (ends : ∀ e∈es, e.1∈vs ∧ e.2∈vs)
    (good : ∀ e∈es, compatible (f e.1) (f e.2))
    (spine : ∀ i, P.vertex i∈vs ∧ f (P.vertex i)=(i,0))
    (access : ∀ x∈vs, T.Steps (f x).2 x (P.vertex (f x).1)) :
    ∃ g : Fin n → Coord q, (∀ i, g (P.vertex i)=(i,0)) ∧
      (∀ x, T.Steps (g x).2 x (P.vertex (g x).1)) ∧
      ∀ x y, T.adj x y=true → compatible (g x) (g y) := by
  classical
  by_cases full : ∀ x, x∈vs
  · have lower := (List.nodup_finRange n).length_le_of_subset
        (l₂:=vs) (fun x _ => full x)
    simp at lower
    have allEdges (e) (h : e∈T.edges) : e∈es := by
      apply Classical.byContradiction; intro miss
      have bound := (List.nodup_cons.mpr ⟨miss,endup⟩).length_le_of_subset (l₂:=T.edges)
        (fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ h) (fun he => inside he))
      have count : T.edges.length=n-1 := T.edgeCount_eq
      simp only [List.length_cons,count] at bound; omega
    refine ⟨f,fun i => (spine i).2,fun x => access x (full x),?_⟩
    intro x y adj
    have h := good _ (allEdges _ (orderedMem adj))
    unfold ordered at h; split at h
    · exact h
    · exact flip h
  · obtain ⟨v,hv⟩ := Classical.not_forall.mp full
    obtain ⟨a,b,ha,hb,edge⟩ := T.frontier (fun x => x∈vs) (spine 0).1 hv
    let pt : Coord q := ((f a).1,(f a).2+1)
    let g (x : Fin n) := if x=b then pt else f x
    have old {x} (mem : x∈vs) : g x=f x := by
      have diff : x≠b := fun eq => hb (eq ▸ mem)
      simp [g,diff]
    have fresh : ordered a b ∉ es := by
      intro h; have pair := ends _ h; unfold ordered at pair
      split at pair <;> simp_all
    have cg : compatible (g a) (g b) := by
      rw [old ha]; simp [g,compatible,close,leftDist,rightDist,pt] <;> omega
    have bound := (List.nodup_cons.mpr ⟨hb,vnd⟩).length_le_of_subset
        (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
    have room : vs.length+1≤n := by simpa using bound
    apply grow P (b::vs) (ordered a b::es) g (List.nodup_cons.mpr ⟨hb,vnd⟩)
      (List.nodup_cons.mpr ⟨fresh,endup⟩) (by simp [size])
    · intro e h; rcases List.mem_cons.mp h with rfl|h
      · exact orderedMem edge
      · exact inside h
    · intro e h; rcases List.mem_cons.mp h with rfl|h
      · unfold ordered; split <;> simp [ha]
      · exact ⟨List.mem_cons_of_mem _ (ends e h).1,List.mem_cons_of_mem _ (ends e h).2⟩
    · intro e h; rcases List.mem_cons.mp h with rfl|h
      · unfold ordered; split
        · exact cg
        · exact flip cg
      · rw [old (ends e h).1,old (ends e h).2]; exact good e h
    · intro i; exact ⟨List.mem_cons_of_mem _ (spine i).1,(old (spine i).1).trans (spine i).2⟩
    · intro x h; rcases List.mem_cons.mp h with rfl|h
      · simp only [g,ite_true,pt]; exact .cons ((T.symm _ _).trans edge) (access a ha)
      · rw [old h]; exact access x h
termination_by n-vs.length
decreasing_by simp_all only [List.length_cons,List.length_finRange]; omega


private theorem coordinates {n q} {T : FinTree n} (P : T.Chain q) :
    ∃ g : Fin n → Coord q, (∀ i, g (P.vertex i)=(i,0)) ∧
      (∀ x, T.Steps (g x).2 x (P.vertex (g x).1)) ∧
      ∀ x y, T.adj x y=true → compatible (g x) (g y) := by
  classical
  let vs := (List.finRange (q+1)).map P.vertex
  let edge (i : Fin q) := ordered (P.vertex i.castSucc) (P.vertex i.succ)
  let es := (List.finRange q).map edge
  let f (x : Fin n) : Coord q :=
    (if h : ∃ i, P.vertex i=x then h.choose else 0,0)
  have coord (i) : f (P.vertex i)=(i,0) := by
    have h : ∃ j, P.vertex j=P.vertex i := ⟨i,rfl⟩
    simp [f,h,P.inj _ _ h.choose_spec]
  have mem (i) : P.vertex i∈vs := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have ei (i j : Fin q) (h : edge i=edge j) : i=j := by
    simp only [edge,ordered] at h
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h
    all_goals
      have a := congrArg Fin.val (P.inj _ _ h.1)
      have b := congrArg Fin.val (P.inj _ _ h.2)
      simp only [Fin.val_succ,Fin.val_castSucc] at a b; exact Fin.ext (by omega)
  apply grow P vs es f
  · exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (P.inj _ _ eq))
  · exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (ei _ _ eq))
  · simp [vs,es]
  · intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he; exact orderedMem (P.step i)
  · intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp only [edge,ordered]; split <;> exact ⟨mem _,mem _⟩
  · intro e he; obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp only [edge,ordered]; split <;>
      simp [coord,compatible,close,leftDist,rightDist] <;> omega
  · exact fun i => ⟨mem i,coord i⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [coord]; exact .nil _

private theorem walkBound {n} {T : FinTree n} (f : Fin n → Nat)
    (lip : ∀ u v, T.adj u v=true → f v≤f u+1)
    {u v : Fin n} (xs : List (Fin n)) (last : (u::xs).getLast?=some v)
    (edges : ∀ i (hi : i+1<(u::xs).length), T.adj (u::xs)[i] (u::xs)[i+1]=true) :
    f v ≤ f u+xs.length := by
  induction xs generalizing u with
  | nil => have eq : u=v := by simpa using last
           simp [eq]
  | cons w xs ih =>
    have step := lip u w (edges 0 (by simp))
    have rest := ih (u:=w) (by simpa using last)
      (fun i hi => edges (i+1) (by simp at hi ⊢; omega))
    simp; omega

private theorem diameterBound {n D} {T : FinTree n} (hd : T.DiameterLe D) (f : Fin n → Nat)
    (lip : ∀ u v, T.adj u v=true → f v≤f u+1) (u v) : f v≤f u+D := by
  obtain ⟨p,first,last,len,es⟩ := hd u v
  cases p with
  | nil => simp at first
  | cons w xs =>
    obtain rfl : w=u := by simpa using first
    have h := walkBound f lip xs last es
    simp at len; omega

private theorem chainBound {n q D} {T : FinTree n} (hd : T.DiameterLe D) (P : T.Chain q) :
    q≤D := by
  obtain ⟨g,agree,_,good⟩ := coordinates P
  have h := diameterBound hd (fun x => leftDist (g x))
    (fun u v e => (good u v e).1.2) (P.vertex 0) (P.vertex (Fin.last q))
  simpa [agree,leftDist] using h

private theorem Steps.toList {n k u v} {T : FinTree n} (h : T.Steps k u v) :
    ∃ xs : List (Fin n), xs.head?=some u ∧ xs.getLast?=some v ∧ xs.length=k+1 ∧
      ∀ i (hi : i+1<xs.length), T.adj xs[i] xs[i+1]=true := by
  induction h with
  | nil x => exact ⟨[x],rfl,rfl,rfl,by intro i hi; simp at hi⟩
  | @cons x y z k edge _ ih =>
    obtain ⟨p,first,last,len,es⟩ := ih
    cases p with
    | nil => simp at first
    | cons w xs =>
      obtain rfl : w=y := by simpa using first
      refine ⟨x::w::xs,rfl,by simpa using last,by simp_all,?_⟩
      intro i hi; cases i with
      | zero => exact edge
      | succ i => exact es i (by simp at hi ⊢; omega)

private theorem diametral {n D} {T : FinTree n} (hn : 1≤n) (hd : T.DiameterLe D) :
    ∃ q≤D, Nonempty (T.Chain q) ∧ T.DiameterLe q := by
  induction D with
  | zero =>
    exact ⟨0,by omega,⟨⟨fun _ => ⟨0,by omega⟩,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun i => Fin.elim0 i⟩⟩,hd⟩
  | succ d ih =>
    by_cases lower : T.DiameterLe d
    · obtain ⟨q,le,P,small⟩ := ih lower
      exact ⟨q,by omega,P,small⟩
    · apply Classical.byContradiction; intro failed
      apply lower
      intro u v
      obtain ⟨m,P,start,finish⟩ := T.chain_between u v
      have bound := chainBound hd P
      have lt : m≤d := by
        by_cases eq : m=d+1
        · subst m; exact False.elim (failed ⟨_,Nat.le_refl _,⟨P⟩,hd⟩)
        · omega
      obtain ⟨xs,first,last,len,edges⟩ := (segment P 0 (Fin.last m)).toList
      exact ⟨xs,by simpa [start] using first,by simpa [finish] using last,
        by simp [absDiff] at len; omega,edges⟩

/-- The midpoint of a diametral path covers every vertex within half the
diameter, rounded up. Keeping both middle vertices rounds down instead. -/
theorem diameter_centers {n D} {T : FinTree n} (hn : 1≤n) (hd : T.DiameterLe D) :
    ∃ a b, (a=b ∨ T.adj a b=true) ∧
      (∀ x, ∃ k≤(D+1)/2, T.Steps k x a) ∧
      ∀ x, ∃ k≤D/2, T.Steps k x a ∨ T.Steps k x b := by
  obtain ⟨q,bound,⟨P⟩,small⟩ := diametral hn hd
  obtain ⟨g,agree,access,good⟩ := coordinates P
  let mid : Fin (q+1) := ⟨q/2,by omega⟩
  let mid' : Fin (q+1) := ⟨(q+1)/2,by omega⟩
  have dep (x) : (g x).1.val+(g x).2≤q ∧ q-(g x).1.val+(g x).2≤q := by
    have l := diameterBound small (fun x => leftDist (g x)) (fun u v e => (good u v e).1.2)
      (P.vertex 0) x
    have r := diameterBound small (fun x => rightDist (g x)) (fun u v e => (good u v e).2.2)
      (P.vertex (Fin.last q)) x
    exact ⟨by simpa [agree,leftDist] using l,by simpa [agree,rightDist] using r⟩
  refine ⟨P.vertex mid,P.vertex mid',?_,?_,?_⟩
  · by_cases eq : mid=mid'
    · exact Or.inl (congrArg P.vertex eq)
    · have ne : mid.val≠mid'.val := fun h => eq (Fin.ext h)
      dsimp [mid,mid'] at ne
      let i : Fin q := ⟨q/2,by omega⟩
      have next : i.succ=mid' := Fin.ext (by dsimp [i,mid']; omega)
      right; rw [←next]; exact P.step i
  · intro x; refine ⟨_,?_,(access x).append (segment P _ mid)⟩
    have := dep x; have := (g x).1.isLt
    simp only [mid,absDiff]; split <;> omega
  · intro x; have := dep x; have := (g x).1.isLt
    by_cases h : (g x).1.val≤q/2
    · refine ⟨_,?_,Or.inl ((access x).append (segment P _ mid))⟩
      simp [mid,absDiff,h]; omega
    · refine ⟨_,?_,Or.inr ((access x).append (segment P _ mid'))⟩
      simp only [mid',absDiff]; split <;> omega

private theorem nearTwo {n} {T : FinTree n} {k x y} (h : T.Steps k x y) (bound : k≤2) :
    x=y ∨ T.adj x y=true ∨ ∃ u, T.adj x u=true ∧ T.adj u y=true := by
  cases h with
  | nil => exact Or.inl rfl
  | cons e h =>
    cases h with
    | nil => exact Or.inr (Or.inl e)
    | cons f h =>
      cases h with
      | nil => exact Or.inr (Or.inr ⟨_,e,f⟩)
      | cons => omega

theorem diameter_four_center {n} {T : FinTree n} (hn : 1≤n) (d : T.DiameterLe 4) :
    ∃ r, ∀ x, x=r ∨ T.adj x r=true ∨ ∃ u, T.adj x u=true ∧ T.adj u r=true := by
  obtain ⟨r,_,_,cover,_⟩ := diameter_centers hn d
  exact ⟨r,fun x => by obtain ⟨_,le,path⟩ := cover x; exact nearTwo path le⟩

theorem diameter_five_lobster {n} {T : FinTree n} (hn : 1≤n) (d : T.DiameterLe 5) :
    T.IsLobster := by
  obtain ⟨a,b,link,_,cover⟩ := diameter_centers hn d
  rcases link with rfl|link
  · refine ⟨[a],by simp,by simp,by intro i hi; simp at hi,?_⟩
    intro x
    obtain ⟨_,le,h|h⟩ := cover x <;> exact ⟨a,by simp,nearTwo h le⟩
  · have ne : a≠b := by intro eq; subst b; simp [T.loopless] at link
    refine ⟨[a,b],by simp,by simp [ne],?_,?_⟩
    · intro i hi; have eq : i=0 := by simp at hi; omega
      subst i; exact link
    · intro x
      obtain ⟨_,le,h|h⟩ := cover x
      · exact ⟨a,by simp,nearTwo h le⟩
      · exact ⟨b,by simp,nearTwo h le⟩

end FinTree
end GracefulTrees
