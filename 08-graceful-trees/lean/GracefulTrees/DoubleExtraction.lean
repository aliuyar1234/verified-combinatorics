import GracefulTrees.SkeletonExtract
import GracefulTrees.SpiderExtraction

namespace GracefulTrees

private theorem appendWalk {n} {T : FinTree n} {u t} {q} (P : T.Chain q)
    (z : P.vertex 0=t) (tip : P.vertex (Fin.last q)=u)
    (xs : List (Fin n)) (adj : ∀ i (hi : i+1<(u::xs).length),
      T.adj (u::xs)[i] (u::xs)[i+1]=true) {v} (endAt : (u::xs).getLast?=some v) :
    ∃ m, ∃ Q : T.Chain m, Q.vertex 0=t ∧ Q.vertex (Fin.last m)=v := by
  induction xs generalizing q u with
  | nil =>
    have eq : u=v := by simpa using endAt
    exact ⟨q,P,z,tip.trans eq⟩
  | cons w xs ih =>
    have edge : T.adj u w=true := adj 0 (by simp)
    have rest : ∀ i (hi : i+1<(w::xs).length), T.adj (w::xs)[i] (w::xs)[i+1]=true :=
      fun i hi => adj (i+1) (by simp at hi ⊢; omega)
    have last : (w::xs).getLast?=some v := by simpa using endAt
    by_cases hit : ∃ i, P.vertex i=w
    · obtain ⟨i,e⟩ := hit
      let lift (j : Fin (i.val+1)) : Fin (q+1) := ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩
      let Q : T.Chain i.val := ⟨fun j => P.vertex (lift j),fun j k eq => by
        have h := congrArg Fin.val (P.inj _ _ eq); exact Fin.ext h,fun j => P.step ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩⟩
      exact ih Q z e rest last
    · let f : Fin (q+2) → Fin n := Fin.lastCases w P.vertex
      let Q : T.Chain (q+1) := by
        refine ⟨f,?_,?_⟩
        · intro i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
            simp only [f,Fin.lastCases_last,Fin.lastCases_castSucc] <;> intro h
          · trivial
          · exact False.elim (hit ⟨_,h.symm⟩)
          · exact False.elim (hit ⟨_,h⟩)
          · exact congrArg Fin.castSucc (P.inj _ _ h)
        · intro i; induction i using Fin.lastCases with
          | last => simpa [f,tip] using edge
          | cast i => change T.adj (f i.castSucc.castSucc) (f i.castSucc.succ)=true
                      rw [Fin.succ_castSucc]; simpa only [f,Fin.lastCases_castSucc] using P.step i
      apply ih Q _ _ rest last
      · change f (Fin.castSucc (0 : Fin (q+1)))=t
        simpa only [f,Fin.lastCases_castSucc] using z
      · change f (Fin.last (q+1))=w; simp [f]

theorem FinTree.chain_between {n} (T : FinTree n) (u v : Fin n) :
    ∃ m, ∃ P : T.Chain m, P.vertex 0=u ∧ P.vertex (Fin.last m)=v := by
  obtain ⟨p,first,last,edges⟩ := T.connected u v
  cases p with
  | nil => simp at first
  | cons w xs =>
    have eq : w=u := by simpa using first
    subst w
    let P : T.Chain 0 := ⟨fun _ => u,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun i => Fin.elim0 i⟩
    exact appendWalk P rfl rfl xs edges last


/-- Each point on the connecting path has its own group of outward arms.
Different groups use disjoint vertices, including their hubs. -/
structure FinTree.SpineArms {n q} {T : FinTree n} (P : T.Chain q) where
  arms : ∀ i, T.StarEmbedding (P.vertex i)
  disjoint : ∀ i j x, (arms i).Covers x → (arms j).Covers x → i=j

private theorem hubCovered {n} {T : FinTree n} {u} (E : T.StarEmbedding u) :
    E.Covers u := ⟨0,0,Nat.zero_le _,E.atHub 0⟩

private theorem extendedCovers {n} {T : FinTree n} {u} (E : T.StarEmbedding u)
    (k : Fin 5) (w x : Fin n) (fresh : ¬E.Covers w)
    (link : T.adj (E.vertex k (E.length k)) w=true) :
    (E.extend k w fresh link).Covers x ↔ E.Covers x ∨ x=w := by
  constructor
  · rintro ⟨j,t,ht,h⟩
    change t≤E.length j+(if j=k then 1 else 0) at ht
    change (if j=k ∧ t=E.length k+1 then w else E.vertex j t)=x at h
    split at h
    · exact Or.inr h.symm
    · left; refine ⟨j,t,?_,h⟩; split at ht <;> subst_vars <;> omega
  · rintro (⟨j,t,ht,h⟩ | rfl)
    · refine ⟨j,t,?_,?_⟩
      · change t≤E.length j+(if j=k then 1 else 0); omega
      · change (if j=k ∧ t=E.length k+1 then w else E.vertex j t)=x
        split
        · rename_i z; rcases z with ⟨rfl,eq⟩; omega
        · exact h
    · exact ⟨k,E.length k+1,by simp [FinTree.StarEmbedding.extend],
        by simp [FinTree.StarEmbedding.extend]⟩

private theorem localTip {n} {T : FinTree n} {u} (E : T.StarEmbedding u)
    (cap : T.deg u≤5) (away : ∀ j t, 0<t → t≤E.length j → T.deg (E.vertex j t)≤2)
    (j : Fin 5) (t : Nat) (ht : t≤E.length j) (w : Fin n)
    (fresh : ¬E.Covers w) (edge : T.adj (E.vertex j t) w=true) :
    ∃ k, T.adj (E.vertex k (E.length k)) w=true := by
  by_cases z : t=0
  · subst t; rw [E.atHub] at edge
    by_cases room : ∃ k, E.length k=0
    · obtain ⟨k,h⟩ := room; exact ⟨k,by simpa [h,E.atHub] using edge⟩
    have pos (k : Fin 5) : 0<E.length k := by
      by_cases h : E.length k=0
      · exact False.elim (room ⟨k,h⟩)
      · omega
    let ns := (List.finRange 5).map (fun k => E.vertex k 1)
    have nd : ns.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 5).imp (fun {k l} ne eq =>
      ne ((E.inj k 1 l 1 (pos k) (pos l) eq).2.resolve_left (by decide))))
    have miss : w∉ns := by
      intro h; obtain ⟨k,_,e⟩ := List.mem_map.mp h; exact fresh ⟨k,1,pos k,e⟩
    have b := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset
      (l₂:=(List.finRange n).filter (T.adj u)) (by
        intro x hx; apply List.mem_filter.mpr; refine ⟨List.mem_finRange _,?_⟩
        rcases List.mem_cons.mp hx with rfl | h
        · exact edge
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; simpa [E.atHub] using E.step k 0 (pos k))
    change (w::ns).length≤T.deg u at b; simp [ns] at b; omega
  by_cases tip : t=E.length j
  · exact ⟨j,tip ▸ edge⟩
  have prev := E.step j (t-1) (by omega)
  rw [show t-1+1=t by omega,T.symm] at prev
  have post := E.step j t (by omega)
  have nei {s} (hs : s≤E.length j) : E.vertex j s≠w := fun eq => fresh ⟨j,s,hs,eq⟩
  have diff : E.vertex j (t-1)≠E.vertex j (t+1) := by
    intro e; have := E.inj j (t-1) j (t+1) (by omega) (by omega) e; omega
  have := T.three_neighbors prev post edge diff (nei (by omega)) (nei (by omega))
  have := away j t (by omega) ht; omega

/-- Extract a spanning description whenever the chosen path contains all branch vertices. -/
theorem FinTree.spanning_spine_arms {n q} (T : FinTree n) (P : T.Chain q)
    (cap : ∀ i, T.deg (P.vertex i)≤5) (away : ∀ x, (∀ i, P.vertex i≠x) → T.deg x≤2) :
    ∃ D : FinTree.SpineArms P, ∀ x, ∃ i, (D.arms i).Covers x := by
  classical
  let Cover (D : FinTree.SpineArms P) (x : Fin n) := ∃ i, (D.arms i).Covers x
  have grow (D : FinTree.SpineArms P) {x} (miss : ¬Cover D x) :
      ∃ F w, ¬Cover D w ∧ Cover F w ∧ ∀ y, Cover D y → Cover F y := by
    obtain ⟨v,w,⟨i,j,t,ht,h⟩,out,edge⟩ := T.frontier (Cover D)
      (u:=P.vertex 0) ⟨0,hubCovered (D.arms 0)⟩ miss
    subst v
    let E := D.arms i
    have small (l : Fin 5) (s : Nat) (hs : 0<s) (h : s≤E.length l) :
        T.deg (E.vertex l s)≤2 := by
      apply away; intro p e
      have c : E.Covers (P.vertex p) := ⟨l,s,h,e.symm⟩
      have same := D.disjoint i p _ c (hubCovered _); subst p
      have := E.inj l s l 0 h (Nat.zero_le _) (e.symm.trans (E.atHub l).symm); omega
    have fresh : ¬E.Covers w := fun h => out ⟨i,h⟩
    obtain ⟨k,link⟩ := localTip E (cap i) small j t ht w fresh edge
    let row (p : Fin (q+1)) : T.StarEmbedding (P.vertex p) :=
      if e : p=i then e ▸ E.extend k w fresh link else D.arms p
    have cov (p y) : (row p).Covers y ↔ (D.arms p).Covers y ∨ p=i ∧ y=w := by
      by_cases same : p=i
      · subst p; simpa [row,E] using extendedCovers E k w y fresh link
      · simp [row,same]
    let F : FinTree.SpineArms P := ⟨row,fun p r y hp hr => by
      rcases (cov _ _).mp hp with hp | ⟨ep,ey⟩ <;> rcases (cov _ _).mp hr with hr | ⟨er,ez⟩
      · exact D.disjoint _ _ _ hp hr
      · exact False.elim (out ⟨p,ez ▸ hp⟩)
      · exact False.elim (out ⟨r,ey ▸ hr⟩)
      · exact ep.trans er.symm⟩
    refine ⟨F,w,out,⟨i,(cov _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩,?_⟩
    rintro y ⟨p,h⟩; exact ⟨p,(cov _ _).mpr (Or.inl h)⟩
  have fill (fuel : Nat) (D : FinTree.SpineArms P) (seen : List (Fin n))
      (nd : seen.Nodup) (cov : ∀ x∈seen, Cover D x) (budget : n≤seen.length+fuel) :
      ∃ F, ∀ x, Cover F x := by
    induction fuel using Nat.strongRecOn generalizing D seen with
    | ind fuel ih =>
      by_cases full : ∀ x, Cover D x
      · exact ⟨D,full⟩
      obtain ⟨x,miss⟩ := Classical.not_forall.mp full
      obtain ⟨F,w,fresh,hit,more⟩ := grow D miss
      have nd' := List.nodup_cons.mpr ⟨fun h => fresh (cov w h),nd⟩
      have covered (x) (hx : x∈w::seen) : Cover F x :=
        (List.mem_cons.mp hx).elim (fun eq => eq ▸ hit) (fun h => more _ (cov _ h))
      cases fuel with
      | zero =>
        have lim := nd'.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
        simp at lim; omega
      | succ f => exact ih f (by omega) F (w::seen) nd' covered (by simp; omega)
  let empty (i : Fin (q+1)) : T.StarEmbedding (P.vertex i) := ⟨fun _ => 0,fun _ _ => P.vertex i,
    fun _ => rfl,fun _ _ _ _ h h' _ => by omega,fun _ _ h => by omega⟩
  let D : FinTree.SpineArms P := ⟨empty,fun i j _ ⟨_,_,_,a⟩ ⟨_,_,_,b⟩ => P.inj _ _ (a.trans b.symm)⟩
  exact fill n D [] (by simp) (by simp) (by simp)


theorem FinTree.sorted_spine_arms {n q} (T : FinTree n) (P : T.Chain q)
    (cap : ∀ i, T.deg (P.vertex i)≤5) (away : ∀ x, (∀ i, P.vertex i≠x) → T.deg x≤2) :
    ∃ D : FinTree.SpineArms P, (∀ x, ∃ i, (D.arms i).Covers x) ∧
      ∀ i j k, j<k → (D.arms i).length j≤(D.arms i).length k := by
  obtain ⟨D,full⟩ := T.spanning_spine_arms P cap away
  let row i := Classical.choose (D.arms i).sorted
  have spec i := Classical.choose_spec (D.arms i).sorted
  let S : FinTree.SpineArms P := ⟨row,fun i j x hi hj => D.disjoint _ _ _
    (((spec i).1 x).mp hi) (((spec j).1 x).mp hj)⟩
  refine ⟨S,?_,fun i => (spec i).2⟩
  intro x; obtain ⟨i,h⟩ := full x; exact ⟨i,((spec i).1 x).mpr h⟩

/-- Each occupied suffix of sorted arm slots and each distinct neighboring spine
vertex account for different edges at this vertex. -/
private theorem armCount {n q} {T : FinTree n} {P : T.Chain q} (D : FinTree.SpineArms P)
    (i : Fin (q+1)) (first : Fin 5) (pos : 0<(D.arms i).length first)
    (sort : ∀ j k, j<k → (D.arms i).length j≤(D.arms i).length k)
    (near : List (Fin (q+1))) (nd : near.Nodup) (miss : i∉near)
    (links : ∀ p∈near, T.adj (P.vertex i) (P.vertex p)=true) :
    5-first.val+near.length ≤ T.deg (P.vertex i) := by
  let E := D.arms i
  let tag (t : Fin (5-first.val)) : Fin 5 := ⟨first.val+t.val,by have := t.isLt; have := first.isLt; omega⟩
  have existsArm (t) : 0<E.length (tag t) := by
    by_cases zero : t.val=0
    · have eq : tag t=first := Fin.ext (by dsimp [tag]; omega)
      simpa [eq,E] using pos
    · have b := sort first (tag t) (show first.val<first.val+t.val by omega); change 0<(D.arms i).length _
      omega
  let heads := (List.finRange (5-first.val)).map (fun t => E.vertex (tag t) 1)
  have ndH : heads.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun {k l} ne eq => by
    have same := ((E.inj _ 1 _ 1 (existsArm k) (existsArm l) eq).2.resolve_left (by decide))
    have v := congrArg Fin.val same; change first.val+k.val=first.val+l.val at v
    exact ne (Fin.ext (by omega))))
  have ndN : (near.map P.vertex).Nodup := List.pairwise_map.mpr (nd.imp fun ne eq => ne (P.inj _ _ eq))
  have all : (heads ++ near.map P.vertex).Nodup := List.pairwise_append.mpr ⟨ndH,ndN,by
    intro x hx y hy eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    have e := D.disjoint i k _ ⟨tag t,1,existsArm t,eq⟩ (hubCovered _)
    exact miss (e ▸ hk)⟩
  have bound := all.length_le_of_subset (l₂:=(List.finRange n).filter (T.adj (P.vertex i))) (by
    intro x hx; apply List.mem_filter.mpr; refine ⟨List.mem_finRange _,?_⟩
    rcases List.mem_append.mp hx with a | a
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp a
      simpa [E.atHub] using E.step (tag k) 0 (existsArm k)
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp a; exact links k hk)
  change (heads ++ near.map P.vertex).length≤T.deg (P.vertex i) at bound
  simpa [heads] using bound

theorem FinTree.SpineArms.arm_bound {n q} {T : FinTree n} {P : T.Chain q}
    (D : FinTree.SpineArms P) (hq : 0<q) (i : Fin (q+1)) (j : Fin 5)
    (pos : 0<(D.arms i).length j)
    (sort : ∀ k l, k<l → (D.arms i).length k≤(D.arms i).length l) :
    5-j.val + (if i.val=0 ∨ i.val=q then 1 else 2) ≤ T.deg (P.vertex i) := by
  have hi := i.isLt
  by_cases first : i.val=0
  · let k : Fin q := ⟨0,hq⟩
    have eq : k.castSucc=i := Fin.ext first.symm
    have e := P.step k; rw [eq] at e
    have ne : i≠k.succ := by intro h; have := congrArg Fin.val h; change i.val=1 at this; omega
    simpa [first] using armCount D i j pos sort [k.succ] (by simp) (by simp [ne]) (by simpa using e)
  let k : Fin q := ⟨i.val-1,by omega⟩
  have eq : k.succ=i := Fin.ext (by dsimp [k]; omega)
  have back := P.step k; rw [eq,T.symm] at back
  have ne : i≠k.castSucc := by intro h; have z := congrArg Fin.val h; change i.val=i.val-1 at z; omega
  by_cases last : i.val=q
  · simpa [last] using armCount D i j pos sort [k.castSucc] (by simp) (by simp [ne]) (by simpa using back)
  let l : Fin q := ⟨i.val,by omega⟩
  have front : T.adj (P.vertex i) (P.vertex l.succ)=true := P.step l
  have ne' : i≠l.succ := by intro h; have z := congrArg Fin.val h; change i.val=i.val+1 at z; omega
  have apart : k.castSucc≠l.succ := by intro h; have z := congrArg Fin.val h; change i.val-1=i.val+1 at z; omega
  simpa [first,last] using armCount D i j pos sort [k.castSucc,l.succ] (by simp [apart])
    (by simp [ne,ne']) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)

/-- The connecting path and its only possible nonempty arm slots for a double hub.
Slot bounds apply to both degree-three and degree-four endpoints. -/
theorem FinTree.double_hub_spine {n} (T : FinTree n) (u v : Fin n) (diff : u≠v)
    (hu : T.deg u≤5) (hv : T.deg v≤5) (other : ∀ x, x≠u → x≠v → T.deg x≤2) :
    ∃ q, ∃ P : T.Chain q, ∃ D : FinTree.SpineArms P, 0<q ∧
      P.vertex 0=u ∧ P.vertex (Fin.last q)=v ∧
      (∀ x, ∃ i, (D.arms i).Covers x) ∧
      (∀ i j k, j<k → (D.arms i).length j≤(D.arms i).length k) ∧
      (∀ i j, (0<i.val ∧ i.val<q) → (D.arms i).length j=0) ∧
      (∀ j, 0<(D.arms 0).length j → 5-j.val+1≤T.deg u) ∧
      (∀ j, 0<(D.arms (Fin.last q)).length j → 5-j.val+1≤T.deg v) := by
  obtain ⟨q,P,hz,hl⟩ := T.chain_between u v
  have hq : 0<q := by
    by_cases e : q=0
    · subst q; exact False.elim (diff (hz.symm.trans hl))
    · omega
  obtain ⟨D,full,sort⟩ := T.sorted_spine_arms P (by
    intro i
    by_cases a : P.vertex i=u
    · rwa [a]
    by_cases b : P.vertex i=v
    · rwa [b]
    have := other _ a b; omega) (by
    intro x miss; apply other
    · intro e; exact miss 0 (hz.trans e.symm)
    · intro e; exact miss (Fin.last q) (hl.trans e.symm))
  refine ⟨q,P,D,hq,hz,hl,full,sort,?_,?_,?_⟩
  · intro i j ⟨a,b⟩
    by_cases z : (D.arms i).length j=0
    · exact z
    have deg := D.arm_bound hq i j (by omega) (sort i)
    have nu : P.vertex i≠u := by intro e; have h := P.inj i 0 (e.trans hz.symm); subst i; simp at a
    have nv : P.vertex i≠v := by intro e; have h := congrArg Fin.val (P.inj i (Fin.last q) (e.trans hl.symm)); simp at h; omega
    have := other _ nu nv; have := j.isLt
    simp [show i.val≠0 by omega,show i.val≠q by omega] at deg; omega
  · intro j pos; simpa [hz] using D.arm_bound hq 0 j pos (sort 0)
  · intro j pos; simpa [hl] using D.arm_bound hq (Fin.last q) j pos (sort _)

end GracefulTrees
