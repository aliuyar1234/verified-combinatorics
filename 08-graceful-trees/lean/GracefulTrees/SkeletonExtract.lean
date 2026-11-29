import GracefulTrees.PathArithmetic
import GracefulTrees.SkeletonDegrees

namespace GracefulTrees

/-- A nonempty simple path, indexed in order by its distance from the first vertex. -/
structure FinTree.Chain {n : Nat} (T : FinTree n) (q : Nat) where
  vertex : Fin (q+1) → Fin n
  inj : ∀ i j, vertex i=vertex j → i=j
  step : ∀ i : Fin q, T.adj (vertex i.castSucc) (vertex i.succ)=true

private theorem finBound {a b : Nat} (f : Fin a → Fin b)
    (inj : ∀ i j, f i=f j → i=j) : a≤b := by
  have nd : ((List.finRange a).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h eq => h (inj _ _ eq))
  have h := nd.length_le_of_subset (l₂:=List.finRange b) (fun _ _ => List.mem_finRange _)
  simpa using h

theorem FinTree.frontier {n} (T : FinTree n) (p : Fin n → Prop)
    {u v} (hu : p u) (hv : ¬p v) : ∃ a b, p a ∧ ¬p b ∧ T.adj a b=true := by
  obtain ⟨walk,first,last,edges⟩ := T.connected u v
  cases walk with
  | nil => simp at first
  | cons x xs =>
    have eq : x=u := by simpa using first
    subst x
    clear first
    induction xs generalizing u with
    | nil => simp_all
    | cons x xs ih =>
      have edge : T.adj u x=true := edges 0 (by simp)
      by_cases h : p x
      · apply ih h _ _
        · simpa using last
        · intro i hi
          exact edges (i+1) (by simp at hi ⊢; omega)
      · exact ⟨u,x,hu,h,edge⟩

theorem FinTree.three_neighbors {n} (T : FinTree n) {v a b c : Fin n}
    (ea : T.adj v a=true) (eb : T.adj v b=true) (ec : T.adj v c=true)
    (xy : a≠b) (xz : a≠c) (yz : b≠c) : 3≤T.deg v := by
  have nd : [a,b,c].Nodup := by simp [xy,xz,yz]
  apply nd.length_le_of_subset (l₂:=(List.finRange n).filter (T.adj v))
  intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;>
    apply List.mem_filter.mpr <;> exact ⟨List.mem_finRange _,by assumption⟩

private def FinTree.Chain.snoc {n q} {T : FinTree n} (P : T.Chain q) (v : Fin n)
    (fresh : ∀ i, P.vertex i≠v) (link : T.adj (P.vertex (Fin.last q)) v=true) :
    T.Chain (q+1) := by
  let f : Fin (q+2) → Fin n := Fin.lastCases v P.vertex
  refine ⟨f,?_,?_⟩
  · intro i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] <;> intro h
    · trivial
    · exact False.elim (fresh _ h.symm)
    · exact False.elim (fresh _ h)
    · exact congrArg Fin.castSucc (P.inj _ _ h)
  · intro i; induction i using Fin.lastCases with
    | last => simpa [f] using link
    | cast i =>
      change T.adj (f i.castSucc.castSucc) (f i.castSucc.succ)=true
      rw [Fin.succ_castSucc]; simpa only [f,Fin.lastCases_castSucc] using P.step i

private def FinTree.Chain.reverse {n q} {T : FinTree n} (P : T.Chain q) : T.Chain q where
  vertex := fun i => P.vertex i.rev
  inj := fun i j h => by have e := congrArg Fin.rev (P.inj _ _ h); simpa using e
  step := fun i => by
    rw [T.symm]
    simpa [Fin.rev_succ,Fin.rev_castSucc] using P.step i.rev

private theorem growPath {n q} (T : FinTree n) (deg : T.MaxDegLe 2) (P : T.Chain q)
    (room : q+1<n) : Nonempty (T.Chain (q+1)) := by
  classical
  let covered (v : Fin n) := ∃ i, P.vertex i=v
  have missing : ∃ v, ¬covered v := by
    apply Classical.byContradiction; intro h
    have surj (v : Fin n) : ∃ i, P.vertex i=v := Classical.byContradiction (fun miss => h ⟨v,miss⟩)
    let back := fun v => Classical.choose (surj v)
    have hit (v) : P.vertex (back v)=v := Classical.choose_spec (surj v)
    have := finBound back (fun i j e => (hit i).symm.trans ((congrArg P.vertex e).trans (hit j)))
    omega
  obtain ⟨v, miss⟩ := missing
  obtain ⟨_,w,⟨j,rfl⟩,out,edge⟩ := T.frontier covered (u:=P.vertex 0) ⟨0,rfl⟩ miss
  have fresh (i) : P.vertex i≠w := fun eq => out ⟨i,eq⟩
  by_cases last : j.val=q
  · have h : j=Fin.last q := Fin.ext last
    exact ⟨P.snoc w fresh (h ▸ edge)⟩
  by_cases first : j.val=0
  · have h : j=(Fin.last q).rev := Fin.ext (by simpa using first)
    exact ⟨P.reverse.snoc w (fun i => fresh i.rev) (by change T.adj (P.vertex (Fin.last q).rev) w=true; rw [← h]; exact edge)⟩
  have hj := j.isLt
  let i : Fin q := ⟨j.val-1,by omega⟩
  let k : Fin q := ⟨j.val,by omega⟩
  have before : i.succ=j := Fin.ext (by dsimp [i]; omega)
  have after : k.castSucc=j := rfl
  have toBefore := P.step i
  rw [before,T.symm] at toBefore
  have toAfter := P.step k
  rw [after] at toAfter
  have neq : P.vertex i.castSucc ≠ P.vertex k.succ := by
    intro eq; have e := congrArg Fin.val (P.inj _ _ eq)
    change j.val-1=j.val+1 at e; omega
  have := T.three_neighbors toBefore toAfter edge neq (fresh _) (fresh _)
  have := deg (P.vertex j); omega

theorem FinTree.spanning_chain {n} (T : FinTree n) (hn : 1≤n) (deg : T.MaxDegLe 2) :
    Nonempty (T.Chain (n-1)) := by
  have build (q : Nat) (hq : q<n) : Nonempty (T.Chain q) := by
    induction q with
    | zero => exact ⟨⟨fun _ => ⟨0,by omega⟩,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
        fun i => Fin.elim0 i⟩⟩
    | succ q ih =>
      obtain ⟨P⟩ := ih (by omega)
      exact growPath T deg P hq
  exact build _ (by omega)

private def orderEdge {n} (u v : Fin n) := if u.val<v.val then (u,v) else (v,u)

private theorem ordered_mem {n} (T : FinTree n) {u v} (edge : T.adj u v=true) :
    orderEdge u v ∈ T.edges := by
  have ne : u≠v := by intro eq; subst v; simp [T.loopless] at edge
  have diff : u.val≠v.val := fun eq => ne (Fin.ext eq)
  by_cases less : u.val<v.val
  · simp only [orderEdge,less,ite_true,FinTree.edges,edgeList,List.mem_flatMap,List.mem_map]
    exact ⟨u,List.mem_finRange _,v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [less,edge]⟩,rfl⟩
  · have back : T.adj v u=true := (T.symm _ _).trans edge
    simp only [orderEdge,less,ite_false,FinTree.edges,edgeList,List.mem_flatMap,List.mem_map]
    exact ⟨v,List.mem_finRange _,u,List.mem_filter.mpr ⟨List.mem_finRange _,by
      simp [show v.val<u.val by omega,back]⟩,rfl⟩

/-- A spanning numbering with one adjacent, earlier parent per non-root vertex accounts
for all tree edges, since the tree has exactly one fewer edge than vertices. -/
theorem FinTree.realizes_of_parent_numbering {n} (T : FinTree n) (P : RootedPattern)
    (size : n=P.size+1) (v : Fin (P.size+1) → Fin n) (inj : ∀ i j, v i=v j → i=j)
    (child : ∀ i, (P.edge i).2=i.succ)
    (earlier : ∀ i, (P.edge i).1.val≤i.val)
    (linked : ∀ i, T.adj (v (P.edge i).1) (v (P.edge i).2)=true) : RealizesPattern T P := by
  classical
  let image := (List.finRange (P.size+1)).map v
  have nd : image.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h (inj _ _ e))
  have surj (x : Fin n) : ∃ i, v i=x := by
    by_cases hit : x∈image
    · obtain ⟨i,_,h⟩ := List.mem_map.mp hit; exact ⟨i,h⟩
    · have big := List.nodup_cons.mpr ⟨hit,nd⟩
      have h := big.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
      simp [image,size] at h; omega
  let idx := fun x => Classical.choose (surj x)
  have right (x) : v (idx x)=x := Classical.choose_spec (surj x)
  have left (i) : idx (v i)=i := inj _ _ (right _)
  let edge (i : Fin P.size) := orderEdge (v (P.edge i).1) (v (P.edge i).2)
  have ei (i j : Fin P.size) (eq : edge i=edge j) : i=j := by
    have x := earlier i; have y := earlier j
    unfold edge orderEdge at eq
    rw [child i,child j] at eq
    by_cases l : (v (P.edge i).1).val < (v i.succ).val <;>
      by_cases r : (v (P.edge j).1).val < (v j.succ).val <;>
      simp only [l,r,ite_true,ite_false,Prod.mk.injEq] at eq
    all_goals
      have a := congrArg Fin.val (inj _ _ eq.1)
      have b := congrArg Fin.val (inj _ _ eq.2)
      simp only [Fin.val_succ] at a b
      exact Fin.ext (by omega)
  let es := (List.finRange P.size).map edge
  have endup : es.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h (ei _ _ e))
  have subset : es ⊆ T.edges := by
    intro e h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact ordered_mem T (linked i)
  refine ⟨size,idx,fun i j e => (right i).symm.trans ((congrArg v e).trans (right j)),?_⟩
  intro e he
  have mem : e∈es := by
    apply Classical.byContradiction; intro miss
    have too := (List.nodup_cons.mpr ⟨miss,endup⟩).length_le_of_subset (l₂:=T.edges)
      (fun z h => (List.mem_cons.mp h).elim (fun eq => eq ▸ he) (fun h => subset h))
    have count : T.edges.length=n-1 := T.edgeCount_eq
    simp [es,count,size] at too; omega
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨i,?_⟩
  unfold edge orderEdge
  split <;> simp [left]

/-- Exact skeleton extraction in the branch-free case, including a singleton. -/
theorem FinTree.realizes_path {n} (T : FinTree n) (hn : 1≤n) (deg : T.MaxDegLe 2) :
    RealizesPattern T (junctionPath (n-1) 0) := by
  obtain ⟨P⟩ := T.spanning_chain hn deg
  exact T.realizes_of_parent_numbering _ (by change n=n-1+0+1; omega) P.vertex P.inj
    (fun _ => rfl) (fun _ => Nat.le_refl _) P.step

theorem graceful_max_degree_two {n} (T : FinTree n) (hn : 1≤n) (deg : T.MaxDegLe 2) :
    IsGraceful T := by
  obtain ⟨F,_,_,_⟩ := alpha_path_prescribed_zero (n-1) 0 (by omega)
  exact graceful_of_realizesPattern F (T.realizes_path hn deg)


/-- At most five arms indexed by depth. Empty slots contain only the common hub. -/
structure FinTree.StarEmbedding {n} (T : FinTree n) (hub : Fin n) where
  length : Fin 5 → Nat
  vertex : Fin 5 → Nat → Fin n
  atHub : ∀ j, vertex j 0=hub
  inj : ∀ j t k s, t≤length j → s≤length k → vertex j t=vertex k s →
    t=s ∧ (t=0 ∨ j=k)
  step : ∀ j t, t<length j → T.adj (vertex j t) (vertex j (t+1))=true

def FinTree.StarEmbedding.Covers {n} {T : FinTree n} {hub} (E : T.StarEmbedding hub)
    (x : Fin n) := ∃ j t, t≤E.length j ∧ E.vertex j t=x

def FinTree.StarEmbedding.extend {n} {T : FinTree n} {hub}
    (E : T.StarEmbedding hub) (k : Fin 5) (w : Fin n) (fresh : ¬E.Covers w)
    (link : T.adj (E.vertex k (E.length k)) w=true) : T.StarEmbedding hub := by
  let len j := E.length j + (if j=k then 1 else 0)
  let f j t := if j=k ∧ t=E.length k+1 then w else E.vertex j t
  have inOld {j t} (hi : t≤len j) (old : ¬(j=k ∧ t=E.length k+1)) : t≤E.length j := by
    by_cases eq : j=k <;> simp_all [len] <;> omega
  have neq {j t} (hi : t≤E.length j) : E.vertex j t≠w := fun h => fresh ⟨j,t,hi,h⟩
  refine ⟨len,f,fun j => by simp [f,E.atHub],?_,?_⟩
  · intro j t l s ht hs h
    by_cases x : j=k ∧ t=E.length k+1 <;> by_cases y : l=k ∧ s=E.length k+1 <;>
      simp only [f,x,y,ite_false] at h
    · exact ⟨x.2.trans y.2.symm,Or.inr (x.1.trans y.1.symm)⟩
    · exact False.elim (neq (inOld hs y) h.symm)
    · exact False.elim (neq (inOld ht x) h)
    · exact E.inj _ _ _ _ (inOld ht x) (inOld hs y) h
  · intro j t ht
    by_cases y : j=k ∧ t+1=E.length k+1
    · obtain ⟨rfl,e⟩ := y
      have h : t=E.length j := by omega
      simpa [f,h] using link
    · have b := inOld (show t+1≤len j by omega) y
      have x : ¬(j=k ∧ t=E.length k+1) := by rintro ⟨rfl,h⟩; omega
      simpa only [f,ite_eq_right x,ite_eq_right y] using E.step j t (by omega)

private theorem FinTree.StarEmbedding.grow {n} {T : FinTree n} {hub}
    (E : T.StarEmbedding hub) (away : ∀ x, x≠hub → T.deg x≤2) (cap : T.deg hub≤5)
    {v} (miss : ¬E.Covers v) :
    ∃ (F : T.StarEmbedding hub) (w : Fin n), ¬E.Covers w ∧ F.Covers w ∧
      ∀ x, E.Covers x → F.Covers x := by
  have hz : E.Covers hub := ⟨0,0,Nat.zero_le _,E.atHub 0⟩
  obtain ⟨u,w,⟨j,t,ht,eq⟩,fresh,edge⟩ := T.frontier E.Covers hz miss
  subst u
  have tip : ∃ k, T.adj (E.vertex k (E.length k)) w=true := by
    by_cases z : t=0
    · subst t; rw [E.atHub] at edge
      have room : ∃ k, E.length k=0 := by
        apply Classical.byContradiction; intro full
        have pos (k : Fin 5) : 0<E.length k := by
          by_cases h : E.length k=0
          · exact False.elim (full ⟨k,h⟩)
          · omega
        let ns := (List.finRange 5).map (fun k => E.vertex k 1)
        have nd : ns.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 5).imp (fun {k l} ne eq =>
          ne ((E.inj k 1 l 1 (pos k) (pos l) eq).2.resolve_left (by decide))))
        have out : w∉ns := by
          intro h; obtain ⟨k,_,e⟩ := List.mem_map.mp h
          exact fresh ⟨k,1,pos k,e⟩
        have bound := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
          (l₂:=(List.finRange n).filter (T.adj hub)) (by
            intro x hx; apply List.mem_filter.mpr; refine ⟨List.mem_finRange _,?_⟩
            rcases List.mem_cons.mp hx with rfl | h
            · exact edge
            · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
              simpa [E.atHub] using E.step k 0 (pos k))
        change (w::ns).length ≤ T.deg hub at bound
        simp [ns] at bound; omega
      obtain ⟨k,h⟩ := room
      exact ⟨k,by simpa [h,E.atHub] using edge⟩
    · by_cases endpt : t=E.length j
      · exact ⟨j,endpt ▸ edge⟩
      have prev := E.step j (t-1) (by omega)
      rw [show t-1+1=t by omega,T.symm] at prev
      have post := E.step j t (by omega)
      have nei {s} (hs : s≤E.length j) : E.vertex j s≠w := fun eq => fresh ⟨j,s,hs,eq⟩
      have notHub : E.vertex j t≠hub := by
        intro e; have := E.inj j t j 0 ht (Nat.zero_le _) (e.trans (E.atHub j).symm); omega
      have diff : E.vertex j (t-1)≠E.vertex j (t+1) := by
        intro e; have := E.inj j (t-1) j (t+1) (by omega) (by omega) e; omega
      have := T.three_neighbors prev post edge diff (nei (by omega)) (nei (by omega))
      have := away _ notHub; omega
  obtain ⟨k,link⟩ := tip
  let F := E.extend k w fresh link
  refine ⟨F,w,fresh,⟨k,E.length k+1,?_,?_⟩,?_⟩
  · simp [F,FinTree.StarEmbedding.extend]
  · simp [F,FinTree.StarEmbedding.extend]
  · intro x hx; obtain ⟨j,t,ht,rfl⟩ := hx
    refine ⟨j,t,?_,?_⟩
    · simp only [F,FinTree.StarEmbedding.extend]; split <;> omega
    · have ne : ¬(j=k ∧ t=E.length k+1) := by rintro ⟨rfl,e⟩; omega
      simp [F,FinTree.StarEmbedding.extend,ne]

theorem FinTree.spanning_arms {n} (T : FinTree n) (hub : Fin n)
    (away : ∀ x, x≠hub → T.deg x≤2) (cap : T.deg hub≤5) :
    ∃ E : T.StarEmbedding hub, ∀ x, E.Covers x := by
  classical
  have growAll (fuel : Nat) (E : T.StarEmbedding hub) (seen : List (Fin n))
      (nd : seen.Nodup) (covered : ∀ x∈seen, E.Covers x) (budget : n≤seen.length+fuel) :
      ∃ F : T.StarEmbedding hub, ∀ x, F.Covers x := by
    induction fuel using Nat.strongRecOn generalizing E seen with
    | ind fuel ih =>
      by_cases full : ∀ x, E.Covers x
      · exact ⟨E,full⟩
      have someMiss : ∃ x, ¬E.Covers x := Classical.not_forall.mp full
      obtain ⟨v,miss⟩ := someMiss
      obtain ⟨F,w,fresh,hit,more⟩ := E.grow away cap miss
      have nd' : (w::seen).Nodup := List.nodup_cons.mpr ⟨fun h => fresh (covered w h),nd⟩
      have cov (x) (hx : x∈w::seen) : F.Covers x :=
        (List.mem_cons.mp hx).elim (fun eq => eq ▸ hit) (fun h => more x (covered x h))
      cases fuel with
      | zero =>
        have limit := nd'.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
        simp at limit; omega
      | succ f => exact ih f (by omega) F (w::seen) nd' cov (by simp; omega)
  let E : T.StarEmbedding hub := ⟨fun _ => 0,fun _ _ => hub,fun _ => rfl,
    fun _ _ _ _ h h' _ => by omega,fun _ _ h => by omega⟩
  exact growAll n E [] (by simp) (by simp) (by simp)

/-- Every numbered spider with at most five leaves is a union of at most five
vertex-disjoint open arms attached to one hub. All lengths and vertex IDs are retained. -/
theorem FinTree.extract_spider_arms {n} (T : FinTree n) (hn : 1≤n) (spider : T.IsSpider)
    (leaves : T.leafCount≤5) : ∃ hub, ∃ E : T.StarEmbedding hub, ∀ x, E.Covers x := by
  let bs := (List.finRange n).filter (fun v => decide (3≤T.deg v))
  have big (v) : v∈bs ↔ 3≤T.deg v := by simp [bs]
  have length : bs.length≤1 := spider
  cases h : bs with
  | nil =>
    let hub : Fin n := ⟨0,by omega⟩
    have deg (v : Fin n) : T.deg v≤2 := by
      have b := big v; rw [h] at b; simp at b; omega
    exact ⟨hub,T.spanning_arms hub (fun x _ => deg x) (by have := deg hub; omega)⟩
  | cons x xs =>
    have one : xs=[] := by rw [h] at length; simp_all
    have all : bs=[x] := by simp [h,one]
    have away (y : Fin n) (ne : y≠x) : T.deg y≤2 := by
      have b := big y; rw [all] at b; simp [ne] at b; omega
    have cap : T.deg x≤5 := by
      by_cases tiny : n<2
      · have h := List.length_filter_le (T.adj x) (List.finRange n)
        change ((List.finRange n).filter (T.adj x)).length≤5; simp at h; omega
      · have ds := T.five_leaf_branch_degrees (by omega) leaves
        change bs.map T.deg ∈ _ at ds
        rw [all] at ds; simp at ds; omega
    exact ⟨x,T.spanning_arms x away cap⟩

end GracefulTrees
