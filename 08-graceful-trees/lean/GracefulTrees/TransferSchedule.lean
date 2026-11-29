import GracefulTrees.Transfer

namespace GracefulTrees.Transfer

/-- A reserve of available leaf labels. The two intervals have equal length,
and their starts are separated by at least that length. -/
inductive Pool where
  | one (start length : Nat)
  | two (low high width : Nat) (disjoint : low+width≤high)

namespace Pool

def size : Pool → Nat
  | .one _ n => n
  | .two _ _ w _ => w+w

def contains : Pool → Nat → Prop
  | .one a n, x => a≤x ∧ x<a+n
  | .two a b w _, x => (a≤x ∧ x<a+w) ∨ (b≤x ∧ x<b+w)

def labels : Pool → List Nat
  | .one a n => (List.range n).map (a+·)
  | .two a b w _ => (List.range w).map (a+·) ++ (List.range w).map (b+·)

theorem length_labels (p : Pool) : p.labels.length=p.size := by cases p <;> simp [labels,size]

private theorem intervalMem (a n x : Nat) : x∈(List.range n).map (a+·) ↔ a≤x ∧ x<a+n := by
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩; constructor <;> omega
  · rintro ⟨_,_⟩; exact ⟨x-a,by omega,by omega⟩

theorem mem_labels (p : Pool) (x : Nat) : x∈p.labels ↔ p.contains x := by
  cases p <;> simp [labels,contains,intervalMem]

theorem labels_nodup (p : Pool) : p.labels.Nodup := by
  have nd (a n : Nat) : ((List.range n).map (a+·)).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (Nat.add_left_cancel eq)))
  cases p with
  | one a n => exact nd a n
  | two a b w d =>
    apply List.pairwise_append.mpr
    refine ⟨nd a w,nd b w,?_⟩
    intro x hx y hy; rw [intervalMem] at hx hy; omega

/-- One more than the required sum of the two attachment labels. -/
def balance : Pool → Nat
  | .one a n => a+a+n
  | .two a b w _ => a+b+w

theorem partner (p : Pool) {x} (h : p.contains x) :
    ∃ y, p.contains y ∧ x+y+1=p.balance := by
  cases p with
  | one a n =>
    change a≤x ∧ x<a+n at h
    exact ⟨a+a+n-1-x,⟨by omega,by omega⟩,by dsimp [balance]; omega⟩
  | two a b w _ =>
    change (_ ∧ _) ∨ (_ ∧ _) at h
    refine ⟨a+b+w-1-x,?_,?_⟩
    · rcases h with h|h
      · right; constructor <;> omega
      · left; constructor <;> omega
    · dsimp [balance]; rcases h with h|h <;> omega

/-- Dropping an odd number of leaves preserves an interval. -/
theorem trimOdd {a n k c : Nat} (room : k≤n) (odd : k%2=1)
    (step : c+1=(one a n).balance ∨ c=(one a n).balance+1) :
    ∃ b, (one b (n-k)).balance=c ∧ ∀ x, (one b (n-k)).contains x → (one a n).contains x := by
  simp only [balance] at step
  rcases step with h|h
  · refine ⟨a+k/2,by simp only [balance]; omega,?_⟩
    intro x hx; simp only [contains] at *; constructor <;> omega
  · refine ⟨a+k/2+1,by simp only [balance]; omega,?_⟩
    intro x hx; simp only [contains] at *; constructor <;> omega

/-- Drop the same number of labels from each half, choosing which ends to
trim to shift the required sum by one in either direction. -/
theorem trimPair {a b w k c} (d : a+w≤b) (room : k≤w) (pos : 0<k)
    (step : c+1=(two a b w d).balance ∨ c=(two a b w d).balance+1) :
    ∃ p : Pool, p.size=2*(w-k) ∧ p.balance=c ∧
      ∀ x, p.contains x → (two a b w d).contains x := by
  simp only [balance] at step
  rcases step with h|h
  · refine ⟨two (a+k-1) b (w-k) (by omega),by dsimp [size]; omega,by dsimp [balance]; omega,?_⟩
    intro x hx; rcases hx with hx|hx
    · left; constructor <;> omega
    · right; constructor <;> omega
  · refine ⟨two (a+k) (b+1) (w-k) (by omega),by dsimp [size]; omega,by dsimp [balance]; omega,?_⟩
    intro x hx; rcases hx with hx|hx
    · left; constructor <;> omega
    · right; constructor <;> omega

theorem trimEven (p : Pool) {k c} (evenSize : p.size%2=0) (even : k%2=0)
    (pos : 0<k) (room : k≤p.size) (step : c+1=p.balance ∨ c=p.balance+1) :
    ∃ r : Pool, r.size=p.size-k ∧ r.balance=c ∧ ∀ x, r.contains x → p.contains x := by
  cases p with
  | two a b w d =>
    change k≤w+w at room
    obtain ⟨r,num,bal,inc⟩ := trimPair (k:=k/2) d (by omega) (by omega) step
    exact ⟨r,by change r.size=w+w-k; omega,bal,inc⟩
  | one a n =>
    change n%2=0 at evenSize
    change k≤n at room
    let w := n/2
    have twice : n=w+w := by dsimp [w]; omega
    let pair := two a (a+w) w (Nat.le_refl _)
    have bal : pair.balance=(one a n).balance := by dsimp [pair,balance]; omega
    obtain ⟨r,num,center,inc⟩ := trimPair (k:=k/2) (Nat.le_refl (a+w)) (by omega)
      (by omega) (c:=c) (by change c+1=pair.balance ∨ c=pair.balance+1; rwa [bal])
    refine ⟨r,by change r.size=n-k; omega,center,?_⟩
    intro x hx; have h := inc x hx; rcases h with h|h <;> constructor <;> omega

/-- A request gives the number to leave at this hub and the next balance. -/
def adjacentBalances (c : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (_,d)::rest => (d+1=c ∨ d=c+1) ∧ adjacentBalances d rest

def total : List (Nat × Nat) → Nat
  | [] => 0
  | (k,_)::rest => k+total rest

/-- Each step retains a subset closed under the reflection for its new hub. -/
inductive Schedule : Pool → List (Nat × Nat) → Prop
  | done (p) (empty : p.size=0) : Schedule p []
  | move {p r : Pool} {k c rest} (count : r.size+k=p.size) (center : r.balance=c)
      (subset : ∀ x, r.contains x → p.contains x) (tail : Schedule r rest) :
      Schedule p ((k,c)::rest)

private theorem evenTotal {xs} (even : ∀ t∈xs, t.1%2=0) : total xs%2=0 := by
  induction xs with
  | nil => decide
  | cons t xs ih =>
    have a := even t (by simp)
    have b := ih (fun u h => even u (by simp [h]))
    cases t; dsimp [total] at *; omega

private theorem evenSchedule (p : Pool) (xs) (room : p.size=total xs)
    (even : ∀ t∈xs, 0<t.1 ∧ t.1%2=0) (steps : adjacentBalances p.balance xs) :
    Schedule p xs := by
  induction xs generalizing p with
  | nil => exact .done p room
  | cons t xs ih =>
    obtain ⟨k,c⟩ := t
    have hk := even (k,c) (by simp)
    have allEven := evenTotal (fun t ht => (even t ht).2)
    have remain : p.size=k+total xs := room
    obtain ⟨r,count,bal,subset⟩ := trimEven p (by omega) hk.2 hk.1 (by omega) steps.1
    exact .move (by omega) bal subset (ih r (by omega)
      (fun u hu => even u (by simp [hu])) (bal ▸ steps.2))

/-- For any branch counts, all positive odd blocks followed by all positive
even blocks can be distributed at successive alternating transfer vertices. -/
theorem odd_even_schedule (a n : Nat) (odds evens : List (Nat × Nat))
    (number : n=total (odds++evens))
    (odd : ∀ t∈odds, t.1%2=1) (even : ∀ t∈evens, 0<t.1 ∧ t.1%2=0)
    (steps : adjacentBalances (one a n).balance (odds++evens)) :
    Schedule (one a n) (odds++evens) := by
  induction odds generalizing a n with
  | nil => exact evenSchedule _ _ number even steps
  | cons t xs ih =>
    obtain ⟨k,c⟩ := t
    have hk := odd (k,c) (by simp)
    have remain : n=k+total (xs++evens) := number
    obtain ⟨b,bal,subset⟩ := trimOdd (by omega : k≤n) hk steps.1
    exact .move (by change n-k+k=n; omega) bal subset
      (ih b (n-k) (by omega) (fun u hu => odd u (by simp [hu])) (bal ▸ steps.2))

theorem weight_perm (p : Pool) (a b : Nat) (bal : a+b+1=p.balance) :
    (p.labels.map (absDiff b)).Perm (p.labels.map (absDiff a)) := by
  let reflect (x : Nat) := a+b-x
  have mirror (x) (hx : x∈p.labels) : reflect x∈p.labels ∧ x+reflect x=a+b := by
    obtain ⟨y,hy,eq⟩ := partner p ((mem_labels ..).mp hx)
    have hit : reflect x=y := by dsimp [reflect]; omega
    exact ⟨hit ▸ (mem_labels ..).mpr hy,by omega⟩
  have nd : (p.labels.map reflect).Nodup := List.pairwise_map.mpr
    (p.labels_nodup.imp_of_mem fun hx hy ne eq => by
      have := (mirror _ hx).2; have := (mirror _ hy).2; exact ne (by omega))
  have perm : (p.labels.map reflect).Perm p.labels := (List.perm_ext_iff_of_nodup nd p.labels_nodup).mpr (by
    intro x; constructor
    · intro h; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h; exact (mirror z hz).1
    · intro h; have m := mirror x h; have mm := mirror _ m.1
      exact List.mem_map.mpr ⟨_,m.1,by omega⟩)
  have same : (p.labels.map reflect).map (absDiff b)=p.labels.map (absDiff a) := by
    rw [List.map_map]; apply List.map_congr_left
    intro x hx; exact (reflected (mirror x hx).2.symm).symm
  exact (perm.map (absDiff b)).symm.trans (same ▸ List.Perm.refl _)

/-- Each pair specifies a count to leave at the current hub and the next
attachment label (irrelevant after the reserve is exhausted). -/
def requests (a : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,b)::rest => (k,a+b+1)::requests b rest

def hubCounts (a : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k,b)::rest => (a,k)::hubCounts b rest

/-- Realize an arithmetic schedule as actual batches of distinct labels.
Together the batches use precisely the original reserve, and their new
edge weights are a permutation of the old weights, including multiplicity. -/
theorem distribute (p : Pool) (a : Nat) (plan : List (Nat × Nat))
    (sched : Schedule p (requests a plan)) :
    ∃ groups : List (Nat × List Nat),
      groups.map (fun g => (g.1,g.2.length))=hubCounts a plan ∧
      (groups.flatMap Prod.snd).Perm p.labels ∧
      (groups.flatMap (fun g => g.2.map (absDiff g.1))).Perm (p.labels.map (absDiff a)) := by
  induction plan generalizing p a with
  | nil =>
    cases sched with
    | done _ empty =>
      have nil : p.labels=[] := List.length_eq_zero_iff.mp ((length_labels _).trans empty)
      exact ⟨[],rfl,by simp [nil],by simp [nil]⟩
  | cons t rest ih =>
    obtain ⟨k,b⟩ := t
    cases sched with
    | @move _ r _ _ _ count bal sub tail =>
      have inc {x} (h : x∈r.labels) : x∈p.labels :=
        (mem_labels ..).mpr (sub _ ((mem_labels ..).mp h))
      let keep := p.labels.filter (fun x => decide (x∉r.labels))
      have pieces : (keep++r.labels).Perm p.labels := by
        apply (List.perm_ext_iff_of_nodup _ p.labels_nodup).mpr
        · intro x; simp only [keep,List.mem_append,List.mem_filter,decide_eq_true_eq]
          by_cases hr : x∈r.labels <;> simp_all
        · exact List.pairwise_append.mpr ⟨p.labels_nodup.filter _,r.labels_nodup,
            fun x hx y hy eq => by subst y; simp [keep,hy] at hx⟩
      obtain ⟨gs,counts,cover,weights⟩ := ih r b tail
      have len := pieces.length_eq
      simp only [List.length_append,length_labels] at len
      refine ⟨(a,keep)::gs,by simp [hubCounts,counts,show keep.length=k by omega],
        (List.Perm.append (List.Perm.refl keep) cover).trans pieces,?_⟩
      have moved := weights.trans (weight_perm r a b bal.symm)
      exact (List.Perm.append (List.Perm.refl _) moved).trans
        (by simpa only [List.map_append] using pieces.map (absDiff a))

end Pool
end GracefulTrees.Transfer
