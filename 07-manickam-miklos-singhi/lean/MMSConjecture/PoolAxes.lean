import MMSConjecture.PoolRectangle

namespace MMSConjecture.PoolRectangle
open PoolSignGeometry

def small (n : Twin Nat) := n.wide≤64 ∧ n.unit≤64

private theorem frequency_bound (n k : Twin Nat) (e : Twin (List Nat)) (mem : e∈choicesTwin n k) (a : Atom) (sm : small n) :
    frequency e a≤64 := by
  have ok := choice_contained n k e mem
  have hwide := ok.1.length_le; have hunit := ok.2.length_le
  simp only [List.length_range] at hwide hunit
  cases ha : a.1
  · change (List.countP _ (if a.1 then e.unit else e.wide))≤64
    rw [ha]; exact Nat.le_trans List.countP_le_length (Nat.le_trans hwide sm.1)
  · change (List.countP _ (if a.1 then e.unit else e.wide))≤64
    rw [ha]; exact Nat.le_trans List.countP_le_length (Nat.le_trans hunit sm.2)

private theorem atom_bound (n : Twin Nat) (a : Atom) (h : a∈directions n) (sm : small n) :
    a.2≤64 := by
  rcases List.mem_append.mp h with hw|hu
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw; exact Nat.le_trans (PoolProfile.slot_bounds hj).2 sm.1
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu; exact Nat.le_trans (PoolProfile.slot_bounds hj).2 sm.2

private theorem row_range (n k : Shape) (ps : small n.pos) (ns : small n.neg) (v : Vertex) (hv : v∈vars n)
    (e : Box) (he : e∈choices n k) : -16384≤row e v ∧ row e v<16384 := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp he
  obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hy
  have pos := Nat.mul_le_mul (frequency_bound _ _ x hx a ps) (atom_bound _ b hb' ns)
  have neg := Nat.mul_le_mul (frequency_bound _ _ y hy' b ns) (atom_bound _ a ha ps)
  change -16384≤(frequency x a:Int)*b.2-(frequency y b:Int)*a.2 ∧ (frequency x a:Int)*b.2-(frequency y b:Int)*a.2<16384
  rw [←Int.natCast_mul,←Int.natCast_mul]; omega

private theorem column_image (d : Design) (k : Kind) (v : Vertex) :
    (choices d.sizes k.shape).map (fun e => row e v) =
    ((choicesTwin d.sizes.pos k.shape.pos).map (fun e => frequency e v.1)).flatMap (fun a : Nat =>
      ((choicesTwin d.sizes.neg k.shape.neg).map (fun e => frequency e v.2)).map
        (fun b : Nat => (a:Int)*v.2.2-(b:Int)*v.1.2)) := by
  unfold choices row
  generalize choicesTwin d.sizes.pos k.shape.pos = xs
  generalize choicesTwin d.sizes.neg k.shape.neg = ys
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_cons,List.map_append,List.map_map,Function.comp_def,ih]

private theorem length_choices (n k : Shape) :
    (choices n k).length=(choicesTwin n.pos k.pos).length*(choicesTwin n.neg k.neg).length := by
  unfold choices
  generalize choicesTwin n.pos k.pos = xs
  generalize choicesTwin n.neg k.neg = ys
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]

structure AxisBlock where
  positiveStripe : Nat
  negativeStripe : Nat
  stripe : Nat
  positiveAxes : List Nat
  negativeAxes : List Nat

private def posAxis (p : List (Twin (List Nat))) (negN : Nat) (v : Atom) := spaced (16*negN) (p.map (fun e => frequency e v))
private def negAxis (q : List (Twin (List Nat))) (v : Atom) := spaced 16 (q.map (fun e => frequency e v))

private def axisOK (d : Design) (k : Kind) (b : AxisBlock) :=
  let p := choicesTwin d.sizes.pos k.shape.pos
  let q := choicesTwin d.sizes.neg k.shape.neg
  decide (b.positiveStripe=ones (16*q.length) p.length) &&
  decide (b.negativeStripe=ones 16 q.length) &&
  decide (b.stripe=PoolDigits.stripe (p.length*q.length)) &&
  decide (b.positiveAxes=(directions d.sizes.pos).map (posAxis p q.length)) &&
  decide (b.negativeAxes=(directions d.sizes.neg).map (negAxis q))

def validAxes (d : Design) : List Kind → List AxisBlock → Bool
  | [],[] => true
  | k::ks,b::bs => axisOK d k b && validAxes d ks bs
  | _,_ => false

private def makeBlock (d : Design) (b : AxisBlock) : Wide.Block :=
  ⟨b.stripe,
   ((directions d.sizes.pos).zip b.positiveAxes).flatMap (fun x =>
     ((directions d.sizes.neg).zip b.negativeAxes).map (fun y =>
       (16384*b.negativeStripe-x.1.2*y.2)*b.positiveStripe+y.1.2*x.2*b.negativeStripe))⟩

private theorem zip_values (l : List α) (f : α → β) : l.zip (l.map f)=l.map (fun x => (x,f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem cart_eq {x : List α} {y : List β} {f g : α → β → γ} (h : ∀ a∈x, ∀ b∈y,f a b=g a b) :
    x.flatMap (fun a => y.map (f a))=x.flatMap (fun a => y.map (g a)) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.flatMap_cons,ih (fun e he => h e (by simp [he]))]
    rw [List.map_congr_left (h a (by simp))]

private theorem full_block (d : Design) (k : Kind) (b : AxisBlock) (ok : axisOK d k b)
    (ps : small d.sizes.pos) (ns : small d.sizes.neg) :
    Wide.bankOK d [k] [makeBlock d b] := by
  let p := choicesTwin d.sizes.pos k.shape.pos
  let q := choicesTwin d.sizes.neg k.shape.neg
  simp only [axisOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨pp,nn⟩,ss⟩,pv⟩,nv⟩ := ok
  change (((decide (b.stripe=PoolDigits.stripe (choices d.sizes k.shape).length) &&
    decide ((makeBlock d b).columns=(vars d.sizes).map (fun v => PoolDigits.encoded ((choices d.sizes k.shape).map (fun e => row e v))))) &&
    (vars d.sizes).all (fun v => PoolDigits.valid ((choices d.sizes k.shape).map (fun e => row e v)))) && true)=true
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq_self,and_true,List.all_eq_true]
  refine ⟨⟨by rw [length_choices]; exact ss,?_⟩,?_⟩
  · simp only [makeBlock,pv,nv,zip_values,vars,pairs,List.flatMap_map,List.map_map,List.map_flatMap,Function.comp_def]
    apply cart_eq
    intro a ha v hv
    rw [column_image]
    have hb (x : Nat) (hx : x∈q.map (fun e => frequency e v)) : a.2*x≤16384 := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have h1 := atom_bound _ a ha ps
      have h2 := frequency_bound _ _ y hy v ns
      exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by decide)
    have eq := encoded_rows (p.map (fun e => frequency e a)) (q.map (fun e => frequency e v)) a.2 v.2 hb
    simp only [List.length_map] at eq
    simpa only [pp,nn,posAxis,negAxis,p,q] using eq.symm
  · intro v hv
    apply List.all_eq_true.mpr
    intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (row_range _ _ ps ns v hv e he)

def build (d : Design) (blocks : List AxisBlock) := blocks.map (makeBlock d)

theorem sound (d : Design) (ks : List Kind) (bs : List AxisBlock) (ok : validAxes d ks bs)
    (ps : small d.sizes.pos) (ns : small d.sizes.neg) :
    Wide.bankOK d ks (build d bs) := by
  induction ks generalizing bs with
  | nil => cases bs <;> simp_all [build,validAxes,Wide.bankOK]
  | cons k ks ih =>
    cases bs with
    | nil => simp [validAxes] at ok
    | cons b bs =>
      simp only [validAxes,Bool.and_eq_true] at ok
      have h := full_block d k b ok.1 ps ns
      simp only [Wide.bankOK,Bool.and_true] at h
      change (_ && Wide.bankOK d ks (build d bs))=true
      simp only [Bool.and_eq_true]; exact ⟨h,ih _ ok.2⟩

end MMSConjecture.PoolRectangle
