import GracefulTrees.SkeletonExtract
import GracefulTrees.SpiderArithmetic
import GracefulTrees.Targets

namespace GracefulTrees

theorem FinTree.StarEmbedding.sorted {n} {T : FinTree n} {hub} (E : T.StarEmbedding hub)
    : ∃ S : T.StarEmbedding hub, (∀ x, S.Covers x ↔ E.Covers x) ∧ ∀ i j, i<j → S.length i≤S.length j := by
  let le (i j : Fin 5) := decide (E.length i≤E.length j)
  let ls := (List.finRange 5).mergeSort le
  have len : ls.length=5 := by simp [ls]
  let get (i : Fin 5) := ls[i.val]'(by rw [len]; exact i.isLt)
  have perm := List.mergeSort_perm (List.finRange 5) le
  have pair := List.pairwise_iff_getElem.mp
    (List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr (List.nodup_finRange 5)))
  have inj (i j : Fin 5) (h : get i=get j) : i=j := by
    by_cases lt : i.val<j.val
    · exact False.elim (pair i j (by rw [len]; exact i.isLt) (by rw [len]; exact j.isLt) lt h)
    by_cases gt : j.val<i.val
    · exact False.elim (pair j i (by rw [len]; exact j.isLt) (by rw [len]; exact i.isLt) gt h.symm)
    exact Fin.ext (by omega)
  let S : T.StarEmbedding hub := ⟨fun j => E.length (get j),fun j => E.vertex (get j),
    fun j => E.atHub _,fun j t k s a b e => by
      obtain ⟨x,y⟩ := E.inj _ _ _ _ a b e
      exact ⟨x,y.imp_right (inj _ _)⟩,fun j => E.step (get j)⟩
  refine ⟨S,?_,?_⟩
  · intro x; constructor
    · rintro ⟨j,t,h,e⟩; exact ⟨get j,t,h,e⟩
    intro hx; obtain ⟨j,t,h,e⟩ := hx
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange j))
    let k : Fin 5 := ⟨i,by change i<ls.length at hi; omega⟩
    have g : get k=j := eq
    exact ⟨k,t,by change t≤E.length (get k); rwa [g],by change E.vertex (get k) t=x; rwa [g]⟩
  · have ord := List.pairwise_mergeSort (le:=le)
      (fun a b c hab hbc => by simp [le] at *; omega)
      (fun a b => by simp [le]; omega) (List.finRange 5)
    intro i j lt
    exact of_decide_eq_true (List.pairwise_iff_getElem.mp ord i j
      (by rw [len]; exact i.isLt) (by rw [len]; exact j.isLt) lt)

private abbrev joined (a b c d e : Nat) :=
  (junctionPath d e).joinAt (threeArmSpider a b c) (junctionPath d e).root

private def route (a b d e i : Nat) : Fin 5 × Nat :=
  if i≤d then (0,d-i) else if i≤d+e then (4,i-d)
  else if i≤d+e+a then (1,i-(d+e)) else if i≤d+e+a+b then (2,i-(d+e+a))
  else (3,i-(d+e+a+b))

private def index (a b d e : Nat) (j : Fin 5) (t : Nat) :=
  if t=0 then d else if j=0 then d-t else if j=4 then d+t else
  if j=1 then d+e+t else if j=2 then d+e+a+t else d+e+a+b+t

private theorem decode (a b d e i : Nat) :
    index a b d e (route a b d e i).1 (route a b d e i).2=i := by
  unfold route; (repeat' split) <;> simp [index] <;> (repeat' split) <;> omega

set_option maxHeartbeats 1800000 in
private theorem numbered {n} {T : FinTree n} {hub} (S : T.StarEmbedding hub)
    (full : ∀ x, S.Covers x) :
    RealizesPattern T (joined (S.length 1) (S.length 2) (S.length 3) (S.length 0) (S.length 4)) := by
  let a := S.length 1
  let b := S.length 2
  let c := S.length 3
  let d := S.length 0
  let e := S.length 4
  let q := d+e+(a+b+c)
  let pos := route a b d e
  let v (i : Nat) := S.vertex (pos i).1 (pos i).2
  have bound (i : Nat) (hi : i≤q) : (pos i).2 ≤ S.length (pos i).1 := by
    dsimp [pos,route]; dsimp [q,a,b,c,d,e] at *; (repeat' split) <;> dsimp only [] <;> omega
  have inj (i j : Nat) (hi : i≤q) (hj : j≤q) (eq : v i=v j) : i=j := by
    obtain ⟨t,h⟩ := S.inj _ _ _ _ (bound _ hi) (bound _ hj) eq
    have u := decode a b d e i; have w := decode a b d e j
    change index a b d e (pos i).1 (pos i).2=i at u
    change index a b d e (pos j).1 (pos j).2=j at w
    rcases h with z | s
    · rw [← t,z] at w; rw [z] at u; simpa [index,← u] using w
    · rw [s,t] at u; omega
  have cases5 (j : Fin 5) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +revert
  have surj (x : Fin n) : ∃ i : Fin (q+1), v i.val=x := by
    obtain ⟨j,t,ht,eq⟩ := full x
    by_cases zero : t=0
    · subst t; refine ⟨⟨d,by dsimp [q]; omega⟩,?_⟩
      simpa [v,pos,route,S.atHub] using eq
    let u := index a b d e j t
    have ub : u≤q := by
      rcases cases5 j with rfl | rfl | rfl | rfl | rfl <;>
        simp [u,index,zero,q,a,b,c,d,e] <;> omega
    refine ⟨⟨u,by omega⟩,?_⟩
    change S.vertex (pos u).1 (pos u).2=x
    have hit : pos u=(j,t) := by
      rcases cases5 j with rfl | rfl | rfl | rfl | rfl <;>
        simp [pos,u,index,route,zero,a,b,d,e] <;> (repeat' split) <;> (try simp_all) <;> omega
    simpa [hit] using eq
  let vertices (i : Fin (q+1)) := v i.val
  have vertexInj (i j : Fin (q+1)) (eq : vertices i=vertices j) : i=j :=
    Fin.ext (inj _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) eq)
  have finiteBound {s t : Nat} (f : Fin s → Fin t) (h : ∀ i j, f i=f j → i=j) : s≤t := by
    have nd : ((List.finRange s).map f).Nodup :=
      List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (h _ _ eq))
    simpa using nd.length_le_of_subset (l₂:=List.finRange t) (fun _ _ => List.mem_finRange _)
  let back := fun x => Classical.choose (surj x)
  have right (x) : vertices (back x)=x := Classical.choose_spec (surj x)
  have size : n=q+1 := by
    have h := finiteBound vertices vertexInj
    have k := finiteBound back (fun i j eq => (right i).symm.trans ((congrArg vertices eq).trans (right j)))
    omega
  let P := joined a b c d e
  let par (i : Nat) := if i<d+e then i else if i=d+e ∨ i=d+e+a ∨ i=d+e+a+b then d else i
  have endpoints (i : Fin q) : (P.edge i).1.val=par i.val ∧ (P.edge i).2.val=i.val+1 := by
    by_cases outer : i.val<d+e
    · simp [P,joined,RootedPattern.joinAt,junctionPath,par,outer]
      exact ⟨rfl,rfl⟩
    · simp only [P,joined,RootedPattern.joinAt,junctionPath,threeArmSpider,outer,↓reduceDIte]
      let t := i.val-(d+e)
      let u := if t=a ∨ t=a+b then 0 else t
      have parentVal : (if t=a ∨ t=a+b then (0 : Fin (a+b+c+1)) else
          (⟨t,by dsimp [t]; have hi := i.isLt; dsimp [q] at hi; omega⟩ : Fin (a+b+c+1))).val=u := by
        unfold u; split <;> rfl
      let embed (y : Fin (a+b+c+1)) : Fin (q+1) := if y.val=0 then ⟨d,by dsimp [q]; omega⟩
        else ⟨d+e+y.val,by have h := y.isLt; dsimp [q]; omega⟩
      change (embed _).val=par i.val ∧ (embed _).val=i.val+1
      have ev (y : Fin (a+b+c+1)) : (embed y).val=(if y.val=0 then d else d+e+y.val) := by
        unfold embed; split <;> rfl
      rw [ev,ev]
      change (if (if t=a ∨ t=a+b then (0 : Fin (a+b+c+1)) else ⟨t,_⟩).val=0 then d
        else d+e+(if t=a ∨ t=a+b then (0 : Fin (a+b+c+1)) else ⟨t,_⟩).val)=par i.val ∧ _
      rw [parentVal]
      change (if u=0 then d else d+e+u)=par i.val ∧
        (if t+1=0 then d else d+e+(t+1))=i.val+1
      unfold par u t; (repeat' split) <;> omega
  apply T.realizes_of_parent_numbering P size vertices vertexInj
  · intro i; exact Fin.ext (endpoints i).2
  · intro i; rw [(endpoints i).1]; unfold par; (repeat' split) <;> omega
  · intro i; change T.adj (v _) (v _)=true
    rw [(endpoints i).1,(endpoints i).2]
    have hi : i.val<q := i.isLt
    change T.adj (S.vertex (pos (par i)).1 (pos (par i)).2)
      (S.vertex (pos (i.val+1)).1 (pos (i.val+1)).2)=true
    have forward (j : Fin 5) (t s : Nat) (step : s=t+1) (h : s≤S.length j) :
        T.adj (S.vertex j t) (S.vertex j s)=true := step ▸ S.step j t (by omega)
    have start (j k : Fin 5) (t s : Nat) (z : t=0) (one : s=1) (h : s≤S.length k) :
        T.adj (S.vertex j t) (S.vertex k s)=true := by
      subst t; subst s; rw [S.atHub]; simpa only [S.atHub] using S.step k 0 h
    dsimp [pos,route,par]
    (repeat' split) <;> dsimp only [] <;> dsimp [q] at hi <;> try omega

    all_goals first
      | apply forward <;> dsimp [a,b,c,d,e] at * <;> omega
      | rw [T.symm]; apply forward <;> dsimp [a,b,c,d,e] at * <;> omega
      | apply start <;> dsimp [a,b,c,d,e] at * <;> omega

theorem FinTree.realizes_spider_join {n} (T : FinTree n) (hn : 1≤n) (sp : T.IsSpider)
    (leaves : T.leafCount≤5) :
    ∃ a b c d e, d≤a ∧ a≤b ∧ b≤c ∧ c≤e ∧ RealizesPattern T
      ((junctionPath d e).joinAt (threeArmSpider a b c) (junctionPath d e).root) := by
  obtain ⟨hub,E,full⟩ := T.extract_spider_arms hn sp leaves
  obtain ⟨S,covers,ord⟩ := E.sorted
  exact ⟨_,_,_,_,_,ord 0 1 (by decide),ord 1 2 (by decide),ord 2 3 (by decide),
    ord 3 4 (by decide),numbered S (fun x => (covers x).mpr (full x))⟩

theorem five_leg_spiders : Target_FiveLegSpiders := by
  intro n hn T sp leaves
  obtain ⟨a,b,c,d,e,hda,hab,hbc,hce,pattern⟩ := T.realizes_spider_join hn sp leaves
  by_cases ok : d≠2 ∨ e≠2
  · obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero d e ok
    obtain ⟨G⟩ := three_arm_hub_zero_with_empty a b c hab hbc
    exact graceful_zero_alpha_join F G k C rfl pattern
  have ha : a=2 := by omega
  have hb : b=2 := by omega
  have hc : c=2 := by omega
  have hd : d=2 := by omega
  have he : e=2 := by omega
  subst a; subst b; subst c; subst d; subst e
  let f (i : Fin 11) := (#[1,10,0,8,2,7,6,4,9,3,5] : Array (Fin 11))[i.val]!
  let L : RootedLabeling (joined 2 2 2 2 2) := ⟨f,by decide,rfl,by decide,by decide⟩
  exact graceful_of_realizesPattern L pattern

end GracefulTrees
