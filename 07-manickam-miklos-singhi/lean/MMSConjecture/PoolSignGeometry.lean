import MMSConjecture.PoolProfile

namespace MMSConjecture.PoolSignGeometry
open PoolProfile

private theorem eq_add {a b c d : Int} (h : a=b) (g : c=d) : a+c=b+d := by rw [h,g]

structure Twin (α : Type) where
  wide : α
  unit : α
  deriving DecidableEq

structure Both (α : Type) where
  pos : Twin α
  neg : Twin α
  deriving DecidableEq

abbrev Box := Both (List Nat)
abbrev Weights := Both (List Int)
abbrev Shape := Both Nat

structure Kind where
  shape : Shape
  charge : Nat
  deriving DecidableEq

structure Design where
  sizes : Shape
  positiveWidth : Nat
  negativeWidth : Nat
  scale : Nat
  target : Nat
  kinds : List Kind

def dim (w : Twin (List Int)) : Twin Nat := ⟨w.wide.length,w.unit.length⟩
def selectedTwin (w : Twin (List Int)) (e : Twin (List Nat)) :=
  selected w.wide e.wide+selected w.unit e.unit
def total (w : Twin (List Int)) := w.wide.sum+w.unit.sum
def edgeValue (w : Weights) (e : Box) := selectedTwin w.pos e.pos-selectedTwin w.neg e.neg

abbrev Atom := Bool × Nat
abbrev Vertex := Atom × Atom

def directions (dims : Twin Nat) : List Atom :=
  (slots dims.wide).map (fun j => (false,j)) ++ (slots dims.unit).map (fun j => (true,j))

def twinDelta (w : Twin (List Int)) (a : Atom) :=
  delta (if a.1 then w.unit else w.wide) a.2

def frequency (e : Twin (List Nat)) (a : Atom) :=
  below (if a.1 then e.unit else e.wide) a.2

theorem total_slots (w : Twin (List Int)) :
    isum (directions (dim w)) (fun a => (a.2:Int)*twinDelta w a) = total w := by
  simp only [directions,dim,isum,List.map_append,List.sum_append,List.map_map,Function.comp_def,twinDelta,
    Bool.false_eq_true,ite_false,ite_true]
  exact eq_add (total_eq _) (total_eq _)

theorem selected_slots (w : Twin (List Int)) (e : Twin (List Nat)) :
    isum (directions (dim w)) (fun a => (frequency e a:Int)*twinDelta w a) = selectedTwin w e := by
  simp only [directions,dim,isum,List.map_append,List.sum_append,List.map_map,Function.comp_def,twinDelta,frequency,
    Bool.false_eq_true,ite_false,ite_true]
  exact eq_add (selected_eq _ _) (selected_eq _ _)

def pairs (x : List α) (y : List β) : List (α × β) := x.flatMap (fun a => y.map (fun b => (a,b)))

theorem pair_sum (x : List α) (y : List β) (f : α → Int) (g : β → Int) :
    isum (pairs x y) (fun e => f e.1*g e.2)=isum x f * isum y g := by
  induction x with
  | nil => simp [isum,pairs]
  | cons a x ih =>
    simp only [pairs,List.flatMap_cons,isum,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.map_cons,List.sum_cons,Int.add_mul] at *
    exact eq_add (isum_scale y (f a) g) ih

def vars (d : Shape) := pairs (directions d.pos) (directions d.neg)

def row (e : Box) (v : Vertex) : Int :=
  (frequency e.pos v.1:Int)*v.2.2 - (frequency e.neg v.2:Int)*v.1.2

def params (w : Weights) (v : Vertex) := twinDelta w.pos v.1*twinDelta w.neg v.2

theorem row_dot (w : Weights) (e : Box) :
    PoolCone.dot (vars ⟨dim w.pos,dim w.neg⟩) (row e) (params w) =
      selectedTwin w.pos e.pos*total w.neg-total w.pos*selectedTwin w.neg e.neg := by
  change isum _ (fun v => row e v*params w v)=_
  calc
    _ = isum (vars ⟨dim w.pos,dim w.neg⟩) (fun v =>
      ((frequency e.pos v.1:Int)*twinDelta w.pos v.1)*((v.2.2:Int)*twinDelta w.neg v.2) -
      ((v.1.2:Int)*twinDelta w.pos v.1)*((frequency e.neg v.2:Int)*twinDelta w.neg v.2)) := by
        apply isum_congr; intro v _; simp only [row,params,Int.sub_mul]; congr 1 <;> ac_rfl
    _ = _ := by
      rw [isum_sub]
      unfold vars
      rw [pair_sum (directions (dim w.pos)) (directions (dim w.neg))
        (fun a => (frequency e.pos a:Int)*twinDelta w.pos a) (fun a => (a.2:Int)*twinDelta w.neg a),
        pair_sum (directions (dim w.pos)) (directions (dim w.neg))
        (fun a => (a.2:Int)*twinDelta w.pos a) (fun a => (frequency e.neg a:Int)*twinDelta w.neg a),
        selected_slots,selected_slots,total_slots,total_slots]

def ordered (w : Twin (List Int)) := w.wide.Pairwise (·≥·) ∧ w.unit.Pairwise (·≥·)
def nonnegative (w : Twin (List Int)) := (∀ x∈w.wide,0≤x) ∧ (∀ x∈w.unit,0≤x)

theorem twinDelta_nonneg (w : Twin (List Int)) (order : ordered w) (nh : nonnegative w) (a : Atom) (h : a∈directions (dim w)) :
    0≤twinDelta w a := by
  rcases List.mem_append.mp h with wide | unit
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp wide
    exact delta_nonneg _ nh.1 order.1 _ hj
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp unit
    exact delta_nonneg _ nh.2 order.2 _ hj

theorem params_nonneg (w : Weights) (po : ordered w.pos) (no : ordered w.neg)
    (pp : nonnegative w.pos) (np : nonnegative w.neg) (v : Vertex) (hv : v∈vars ⟨dim w.pos,dim w.neg⟩) : 0≤params w v := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp hb
  exact Int.mul_nonneg (twinDelta_nonneg _ po pp _ ha) (twinDelta_nonneg _ no np _ hmem)

private theorem isum_nonneg (xs : List α) (f : α→Int) (h : ∀ v∈xs,0≤f v) : 0≤isum xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.add_nonneg (h a (by simp)) (ih (fun v hv => h v (by simp [hv])))

private theorem lookup_nonneg (xs : List Int) (h : ∀ v∈xs,0≤v) (i : Nat) : 0≤atIndex xs i := by
  by_cases hi : i<xs.length
  · simpa [atIndex,hi] using h xs[i] (List.getElem_mem hi)
  · simp [atIndex,show xs[i]?=none from List.getElem?_eq_none (by omega)]

private theorem all_zero (xs : List Int) (h : ∀ a∈xs,0≤a) (sum : xs.sum=0) : ∀ a∈xs,a=0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have rest := fun z (hz:z∈xs) => h z (by simp [hz])
    have hn : 0≤xs.sum := by simpa [isum] using isum_nonneg xs id rest
    simp only [List.sum_cons] at sum
    intro b hb; rcases List.mem_cons.mp hb with rfl|hb
    · omega
    · exact ih rest (by omega) b hb

private theorem zero_selected (xs : List Int) (h : ∀ a∈xs,a=0) (e : List Nat) : selected xs e=0 := by
  have hz (i : Nat) : atIndex xs i=0 := by
    by_cases hi : i<xs.length
    · simpa [atIndex,hi] using h xs[i] (List.getElem_mem hi)
    · simp [atIndex,show xs[i]?=none from List.getElem?_eq_none (by omega)]
  have eq : atIndex xs = fun _ => 0 := funext hz
  simp [selected,isum,eq,List.map_const']

theorem implies_raw (w : Weights) (e : Box) (pp : nonnegative w.pos) (np : nonnegative w.neg)
    (ht : total w.neg≤total w.pos) (good : 0≤PoolCone.dot (vars ⟨dim w.pos,dim w.neg⟩) (row e) (params w)) : 0≤edgeValue w e := by
  have sel (b : Twin (List Int)) (hs : nonnegative b) (t : Twin (List Nat)) : 0≤selectedTwin b t :=
    Int.add_nonneg (isum_nonneg _ _ (fun i _ => lookup_nonneg _ hs.1 i)) (isum_nonneg _ _ (fun i _ => lookup_nonneg _ hs.2 i))
  have hwide : 0≤w.neg.wide.sum := by simpa [isum] using isum_nonneg w.neg.wide id np.1
  have hunit : 0≤w.neg.unit.sum := by simpa [isum] using isum_nonneg w.neg.unit id np.2
  by_cases hq : 0<total w.neg
  · rw [row_dot] at good
    have hn := Int.mul_le_mul_of_nonneg_right ht (sel w.neg np e.neg)
    have cmp : total w.neg*selectedTwin w.neg e.neg≤total w.neg*selectedTwin w.pos e.pos := by
      rw [Int.mul_comm (total w.neg) (selectedTwin w.pos e.pos)]
      omega
    exact Int.sub_nonneg_of_le (Int.le_of_mul_le_mul_left cmp hq)
  · unfold total at hq
    have hw := zero_selected _ (all_zero _ np.1 (by omega)) e.neg.wide
    have hu := zero_selected _ (all_zero _ np.2 (by omega)) e.neg.unit
    have h := sel w.pos pp e.pos
    simp only [edgeValue,selectedTwin,hw,hu,Int.add_zero,Int.sub_zero]
    exact h

def choose (n j : Nat) := sublistsOfLen j (List.range n)
def choicesTwin (n k : Twin Nat) :=
  (choose n.wide k.wide).flatMap (fun a => (choose n.unit k.unit).map fun b => Twin.mk a b)
def choices (n k : Shape) : List Box :=
  (choicesTwin n.pos k.pos).flatMap (fun a => (choicesTwin n.neg k.neg).map fun b => Both.mk a b)
def items (d : Design) : List (Nat × Box) := d.kinds.flatMap fun k => (choices d.sizes k.shape).map (fun e => (k.charge,e))
def model (d : Design) : PoolCone.Model Box Vertex :=
  ⟨vars d.sizes,row,items d,(fun a b => (vars d.sizes).all fun j => decide (row b j≤row a j)),d.target⟩

theorem valid (d : Design) : PoolCone.Valid (model d) := by
  intro a b h; exact fun j hj => of_decide_eq_true (List.all_eq_true.mp h j hj)

theorem local_sorted (d : Design) (root : PoolCone.Excludes (model d) [] []) (w : Weights)
    (shape : d.sizes=⟨dim w.pos,dim w.neg⟩) (po : ordered w.pos) (no : ordered w.neg)
    (pp : nonnegative w.pos) (np : nonnegative w.neg) (ht : total w.neg≤total w.pos) :
    d.target≤PoolCone.score (model d) (fun e => decide (0≤edgeValue w e)) := by
  have bound := PoolCone.of_root (model d) root (params w) (by
    intro j hj; apply params_nonneg _ po no pp np j
    change j∈vars d.sizes at hj; rwa [shape] at hj)
  apply Nat.le_trans bound
  unfold PoolCone.score
  induction (model d).items with
  | nil => exact Nat.le_refl _
  | cons e xs ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    by_cases hg : 0≤PoolCone.dot (model d).vars ((model d).cost e.2) (params w)
    · change 0≤PoolCone.dot (vars d.sizes) (row e.2) (params w) at hg
      rw [shape] at hg
      have h := implies_raw w e.2 pp np ht hg
      simp [model,shape,h,hg]
    · simp [hg]

end MMSConjecture.PoolSignGeometry
