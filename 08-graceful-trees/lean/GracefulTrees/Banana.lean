import GracefulTrees.TransferSchedule

namespace GracefulTrees.Banana

open Transfer

abbrev Branches := List (Nat × List Nat)

def vertices (r : Nat) (gs : Branches) := r :: (gs.map Prod.fst ++ gs.flatMap Prod.snd)
def weights (r : Nat) (gs : Branches) := (gs.map (fun g => absDiff r g.1)) ++
  gs.flatMap (fun g => g.2.map (absDiff g.1))
def counts (gs : Branches) := gs.map (fun g => g.2.length)

private def zig (q i : Nat) := if i%2=0 then i/2 else q-i/2

private def pairs (q i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | k::ks => (zig q i,k)::pairs q (i+1) ks

private def plan (q i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | k::ks => (k,zig q (i+1))::plan q (i+1) ks

private def req (q i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | k::ks => (k,zig q i+zig q (i+1)+1)::req q (i+1) ks

private theorem reqPlan (q i) (ks) :
    Pool.requests (zig q i) (plan q i ks)=req q i ks := by
  induction ks generalizing i <;> simp_all [plan,req,Pool.requests]

private theorem hubPlan (q i) (ks) :
    Pool.hubCounts (zig q i) (plan q i ks)=pairs q i ks := by
  induction ks generalizing i <;> simp_all [plan,pairs,Pool.hubCounts]

private theorem reqAppend (q i) (xs ys) :
    req q i (xs++ys)=req q i xs ++ req q (i+xs.length) ys := by
  induction xs generalizing i <;> simp_all [req,Nat.add_comm,Nat.add_left_comm]

private theorem reqTotal (q i ks) : Pool.total (req q i ks)=ks.sum := by
  induction ks generalizing i <;> simp_all [req,Pool.total]

private theorem reqMem (q i ks) {t} (h : t∈req q i ks) : t.1∈ks := by
  induction ks generalizing i with
  | nil => simp [req] at h
  | cons k ks ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

private theorem adjacent (q i ks) (room : i+ks.length≤q+1) :
    Pool.adjacentBalances (q+1+i%2) (req q (i+1) ks) := by
  induction ks generalizing i with
  | nil => trivial
  | cons k ks ih =>
    simp only [req,Pool.adjacentBalances]
    have balance : zig q (i+1)+zig q (i+1+1)+1=q+1+(i+1)%2 := by
      simp only [List.length_cons] at room
      unfold zig; split <;> split <;> omega
    rw [balance]
    exact ⟨by omega,ih (i+1) (by simp at room; omega)⟩

private theorem projections (q i ks) :
    (pairs q i ks).map Prod.fst=(List.range' i ks.length).map (zig q) ∧
      (pairs q i ks).map Prod.snd=ks := by
  induction ks generalizing i <;> simp_all [pairs,List.range'_succ]

private theorem hubAndReserve (q m) (odd : m%2=1) (le : m≤q) :
    (((List.range' 1 m).map (zig q))++(Pool.one ((m+1)/2) (q-m)).labels).Perm
      (List.range' 1 q) := by
  let hubs := (List.range' 1 m).map (zig q)
  let p := Pool.one ((m+1)/2) (q-m)
  have mem (x) : x∈hubs ↔ (1≤x ∧ x≤m/2) ∨ (q-m/2≤x ∧ x≤q) := by
    simp only [hubs,List.mem_map,List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨_,⟨i,lt,rfl⟩,rfl⟩; unfold zig; split <;> omega
    · rintro (⟨lo,hi⟩|⟨lo,hi⟩)
      · exact ⟨2*x,⟨2*x-1,by omega,by omega⟩,by unfold zig; split <;> omega⟩
      · exact ⟨2*(q-x)+1,⟨2*(q-x),by omega,by omega⟩,by unfold zig; split <;> omega⟩
  have pool (x) : x∈p.labels ↔ (m+1)/2≤x ∧ x<(m+1)/2+(q-m) := Pool.mem_labels p x
  have hn : hubs.Nodup := List.pairwise_map.mpr ((List.nodup_range' ..).imp_of_mem (by
    intro x y hx hy ne eq
    obtain ⟨i,ii,rfl⟩ := List.mem_range'.mp hx
    obtain ⟨j,jj,rfl⟩ := List.mem_range'.mp hy
    simp only [Nat.one_mul] at *; unfold zig at eq; split at eq <;> split at eq <;> omega))
  apply (List.perm_ext_iff_of_nodup (List.pairwise_append.mpr
    ⟨hn,p.labels_nodup,fun x hx y hy => by have := (mem x).mp hx; have := (pool y).mp hy; omega⟩)
    (List.nodup_range' ..)).mpr
  intro x
  change x∈hubs++p.labels ↔ _
  rw [List.mem_append,mem,pool,List.mem_range']; simp only [Nat.one_mul]
  constructor
  · intro h; exact ⟨x-1,by omega,by omega⟩
  · rintro ⟨i,hi,rfl⟩; omega

/-- Integer labels for a height-two tree with an odd number of branches.
Positive odd leaf counts precede positive even counts, followed by bare
branches. Both vertex labels and weights are certified as exact permutations. -/
theorem odd_hub (os es : List Nat) (z : Nat)
    (odd : ∀ k∈os, k%2=1) (even : ∀ k∈es, 0<k ∧ k%2=0)
    (degree : (os.length+es.length+z)%2=1) :
    let cs := os++es++List.replicate z 0
    let q := cs.length+cs.sum
    ∃ gs : Branches, counts gs=cs ∧ (vertices 0 gs).Perm (List.range (q+1)) ∧
      (weights 0 gs).Perm (List.range' 1 q) := by
  let ks := os++es
  let m := ks.length+z
  let q := m+ks.sum
  let p := Pool.one ((m+1)/2) ks.sum
  have hm : m%2=1 := by simpa [m,ks] using degree
  have bal : p.balance=q+1 := by dsimp [p,Pool.balance,q]; omega
  have scheduled : Pool.Schedule p (req q 1 ks) := by
    rw [show req q 1 ks=req q 1 os++req q (1+os.length) es from reqAppend ..]
    apply Pool.odd_even_schedule
    · rw [←reqAppend,reqTotal]
    · intro t ht; exact odd _ (reqMem _ _ _ ht)
    · intro t ht; exact even _ (reqMem _ _ _ ht)
    · rw [←reqAppend,bal]
      exact adjacent q 0 ks (by dsimp [q,m]; omega)
  obtain ⟨live,liveCounts,leafLabels,leafWeights⟩ := Pool.distribute p (zig q 1) (plan q 1 ks)
    (by rwa [reqPlan])
  rw [hubPlan] at liveCounts
  have names := congrArg (List.map Prod.fst) liveCounts
  have countsL := congrArg (List.map Prod.snd) liveCounts
  simp only [List.map_map,Function.comp_def] at names countsL
  have proj := projections q 1 ks
  have namesL : live.map Prod.fst=(List.range' 1 ks.length).map (zig q) := names.trans proj.1
  have lens : counts live=ks := countsL.trans proj.2
  let bare := ((List.range' (1+ks.length) z).map (fun i => (zig q i,([] : List Nat))))
  let gs := live++bare
  have hubLabels : gs.map Prod.fst=(List.range' 1 m).map (zig q) := by
    simp only [gs,List.map_append,namesL,bare,List.map_map,Function.comp_def]
    rw [←List.map_append]
    congr 1; have hh := List.range'_append (s:=1) (m:=ks.length) (n:=z) (step:=1); simp only [Nat.one_mul] at hh; exact hh
  have roots := hubAndReserve q m hm (by dsimp [q]; omega)
  have diff : q-m=ks.sum := by dsimp [q]; omega
  rw [diff] at roots
  have empty (f : Nat × List Nat → List Nat) (h : ∀ i, f (zig q i,[])=[]) : bare.flatMap f=[] := by
    simp [bare,List.flatMap_map,h]
  have leaves : (gs.flatMap Prod.snd).Perm p.labels := by simpa [gs,empty Prod.snd (fun _ => rfl)] using leafLabels
  have edges : (gs.flatMap (fun g => g.2.map (absDiff g.1))).Perm (p.labels.map (absDiff 0)) := by
    apply List.Perm.trans _ (Pool.weight_perm p 0 q (by omega))
    simpa [gs,empty (fun g => g.2.map (absDiff g.1)) (fun _ => rfl),zig] using leafWeights
  have vperm := ((List.Perm.refl _).append leaves).trans (hubLabels ▸ roots)
  have ident : absDiff 0=id := funext (by intro x; simp [absDiff])
  rw [ident,List.map_id] at edges
  have wperm := ((List.Perm.refl _).append edges).trans (hubLabels ▸ roots)
  have range : 0::List.range' 1 q=List.range (q+1) := by
    simp [List.range_succ_eq_map,List.range'_eq_map_range,Nat.add_comm]
  have qs : ((os++es++List.replicate z 0).length + (os++es++List.replicate z 0).sum)=q := by
    simp [q,m,ks,Nat.add_assoc]
  refine ⟨gs,?_,?_,?_⟩
  · have constMap (xs : List Nat) : xs.map (fun _ => 0)=List.replicate xs.length 0 := by
      induction xs <;> simp_all [List.replicate_succ]
    simp [gs,counts,constMap,Function.comp_def,show live.map (fun g => g.2.length)=ks from lens,bare,ks]
  · rw [qs,←range]; exact vperm.cons 0
  · rw [qs]; simpa [weights,absDiff] using wperm

private def shifted (k : Nat) (gs : Branches) : Branches :=
  gs.map (fun (u,vs) => (k+u,vs.map (k+·)))

private theorem shiftVerts (k r) (gs) :
    vertices (k+r) (shifted k gs) = (vertices r gs).map (k+·) := by
  simp [vertices,shifted,List.flatMap_map,List.map_flatMap,Function.comp_def]

private theorem shiftWeights (k r) (gs) :
    weights (k+r) (shifted k gs) = weights r gs := by
  have h (a b : Nat) : absDiff (k+a) (k+b)=absDiff a b := by
    unfold absDiff; split <;> split <;> omega
  simp [weights,shifted,List.flatMap_map,List.map_map,Function.comp_def,h]

private theorem reordered (r u) (xs : List Nat) (gs : Branches) :
    (vertices r ((u,xs)::gs)).Perm ((u::xs)++vertices r gs) ∧
    (weights r ((u,xs)::gs)).Perm ((absDiff r u::xs.map (absDiff u))++weights r gs) := by
  constructor <;> apply List.perm_iff_count.mpr <;> intro x <;>
    simp [vertices,weights,List.count_cons,List.count_append,Nat.add_comm,Nat.add_left_comm]

private theorem newWeights (q k) : ((List.range k).map (absDiff (q+k+1))).Perm (List.range' (q+2) k) := by
  have nd : ((List.range k).map (absDiff (q+k+1))).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp_of_mem (by
      intro x y hx hy ne eq; simp at hx hy; unfold absDiff at eq; split at eq <;> split at eq <;> omega))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range' ..)).mpr
  intro x; simp only [List.mem_map,List.mem_range,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨y,hy,rfl⟩; refine ⟨k-1-y,by omega,?_⟩
    unfold absDiff; split <;> omega
  · rintro ⟨i,hi,rfl⟩; refine ⟨k-1-i,by omega,?_⟩
    unfold absDiff; split <;> omega

private theorem addBranch {q} (gs : Branches) (k : Nat)
    (v : (vertices 0 gs).Perm (List.range (q+1))) (w : (weights 0 gs).Perm (List.range' 1 q)) :
    ∃ hs : Branches, counts hs=k::counts gs ∧
      (vertices k hs).Perm (List.range ((q+k+1)+1)) ∧
      (weights k hs).Perm (List.range' 1 (q+k+1)) := by
  let top := q+k+1
  let more := shifted k gs
  refine ⟨(top,List.range k)::more,by simp [counts,more,shifted,Function.comp_def],?_,?_⟩
  · have shift : (vertices k more).Perm (List.range' k (q+1)) := by
      simpa only [more,←shiftVerts,Nat.add_zero,←List.range'_eq_map_range] using v.map (k+·)
    have union : List.range k ++ List.range' k (q+1)=List.range top := by
      have e := List.range'_append (s:=0) (m:=k) (n:=q+1) (step:=1)
      have zeroRange (t : Nat) : List.range' 0 t=List.range t := by simp [List.range'_eq_map_range]
      simpa [zeroRange,top,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
    apply (reordered k top (List.range k) more).1.trans
    have left := ((List.Perm.refl (List.range k)).append shift).cons top
    rw [union] at left
    apply left.trans
    change (top::List.range top).Perm (List.range (top+1)); rw [List.range_succ (n:=top)]; exact List.perm_append_comm (l₁:=[top]) (l₂:=List.range top)
  · have shift : (weights k more).Perm (List.range' 1 q) := by
      simpa [more,shiftWeights] using (show (weights (k+0) (shifted k gs)).Perm _ from
        (shiftWeights k 0 gs) ▸ w)
    have nw := (newWeights q k).cons (q+1)
    have start : absDiff k top=q+1 := by unfold absDiff top; split <;> omega
    apply (reordered k top (List.range k) more).2.trans
    rw [start]
    apply (nw.append shift).trans
    apply List.perm_append_comm.trans
    have r := List.range'_append (s:=1) (m:=q) (n:=k+1) (step:=1)
    simpa [List.range'_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (List.Perm.of_eq r)

theorem odd_counts (cs : List Nat) (deg : cs.length%2=1) :
    ∃ gs : Branches, (counts gs).Perm cs ∧
      (vertices 0 gs).Perm (List.range (cs.length+cs.sum+1)) ∧
      (weights 0 gs).Perm (List.range' 1 (cs.length+cs.sum)) := by
  let os := cs.filter (fun k => decide (k%2=1))
  let rem := cs.filter (fun k => !decide (k%2=1))
  let es := rem.filter (fun k => decide (0<k))
  let zs := rem.filter (fun k => !decide (0<k))
  have perm₁ : (os++rem).Perm cs := List.filter_append_perm _ _
  have perm₂ : (es++zs).Perm rem := List.filter_append_perm _ _
  have zsEq : zs=List.replicate zs.length 0 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl,?_⟩; intro x hx; have := (List.mem_filter.mp hx).2
    simp at this; omega
  have perm : (os++es++List.replicate zs.length 0).Perm cs := by
    rw [←zsEq,List.append_assoc]; exact (perm₂.append_left os).trans perm₁
  have length := perm.length_eq
  have sum := perm.sum_nat
  obtain ⟨gs,count,v,w⟩ := odd_hub os es zs.length (by intro x hx; simpa [os] using (List.mem_filter.mp hx).2)
    (by intro x hx; have pos := (List.mem_filter.mp hx).2
        have parity := (List.mem_filter.mp (List.mem_filter.mp hx).1).2
        simp at pos parity; exact ⟨pos,by omega⟩)
    (by simp at length; omega)
  exact ⟨gs,count ▸ perm,by rwa [length,sum] at v,by rwa [length,sum] at w⟩

/-- All height-two branch-size sequences, including even center degree and
the singleton. The permutations certify every label and every edge weight. -/
theorem all_counts (cs : List Nat) :
    ∃ r gs, (counts gs).Perm cs ∧
      (vertices r gs).Perm (List.range (cs.length+cs.sum+1)) ∧
      (weights r gs).Perm (List.range' 1 (cs.length+cs.sum)) := by
  by_cases deg : cs.length%2=1
  · exact ⟨0,odd_counts cs deg⟩
  cases cs with
  | nil => exact ⟨0,[],List.Perm.refl _,List.Perm.refl _,List.Perm.refl _⟩
  | cons k ks =>
    have odd : ks.length%2=1 := by simp at deg; omega
    obtain ⟨gs,count,v,w⟩ := odd_counts ks odd
    obtain ⟨hs,num,vv,ww⟩ := addBranch gs k v w
    refine ⟨k,hs,num ▸ count.cons k,?_,?_⟩
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using vv
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ww

end GracefulTrees.Banana
