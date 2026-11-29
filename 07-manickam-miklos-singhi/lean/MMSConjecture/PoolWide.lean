import MMSConjecture.PoolSignGeometry
import MMSConjecture.PoolDigitsBase

namespace MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolSignGeometry
open PoolCone

def blockMask (d : Design) (k : Kind) (p : List Box) :=
  Packed.digits 16 ((choices d.sizes k.shape).map (fun e => p.any ((model d).covers e)))

def masks (d : Design) (pos : List Box) := d.kinds.map (fun k => blockMask d k pos)

private theorem bits_or (l : List α) (f g : α→Bool) :
    Packed.digits 16 (l.map f) ||| Packed.digits 16 (l.map g) = Packed.digits 16 (l.map (fun x => f x || g x)) := by
  induction l with
  | nil => simp [Packed.digits]
  | cons x l ih =>
    simp only [List.map_cons,Packed.digits]
    rw [←ih,Nat.shiftLeft_or_distrib]
    have small : (f x || g x).toNat=(f x).toNat ||| (g x).toNat := by cases f x <;> cases g x <;> decide
    rw [small]; ac_rfl

private theorem mask_empty {α : Type} (l : List α) : Packed.digits 16 (l.map (fun _ => false))=0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,Packed.digits,ih]; rfl

def mergeMask (x y : List Nat) := List.zipWith (fun a b => a ||| b) x y

theorem masks_cons (d : Design) (e : Box) (p : List Box) :
    mergeMask (masks d [e]) (masks d p) = masks d (e::p) := by
  unfold masks mergeMask
  induction d.kinds with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,ih]
    congr 1
    simp only [blockMask,List.any_cons,List.any_nil,Bool.or_false]
    exact bits_or _ _ _

def countBound (d : Design) (ms : List Nat) :=
  (List.zipWith (fun (k : Kind) m => k.charge*(m%65535)) d.kinds ms).sum

theorem countBound_le (d : Design) (p : List Box) : countBound d (masks d p)≤closure (model d) p := by
  unfold countBound masks closure score model items
  induction d.kinds with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [List.map_cons,List.zipWith_cons_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    apply Nat.add_le_add _ ih
    let es := choices d.sizes k.shape
    let f := fun a => p.any ((model d).covers a)
    have eq : ((es.map (fun e => (k.charge,e))).map (fun e => if f e.2 then e.1 else 0)).sum=k.charge*es.countP f := by
      induction es with
      | nil => simp
      | cons a es ih' =>
        cases h : f a <;> simp only [List.map_cons,List.sum_cons,h,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add,
          List.countP_cons,Nat.add_zero,Nat.mul_add,Nat.mul_one,ih'] <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ (PoolDigits.count_le es f)) (Nat.le_of_eq eq.symm)

structure Entry (d : Design) where
  edge : Box
  value : List Nat
  correct : value=masks d [edge]

def lookup (d : Design) (e : Box) : List (Entry d) → List Nat
  | [] => masks d [e]
  | a::xs => if a.edge=e then a.value else lookup d e xs

theorem lookup_eq (d : Design) (e : Box) (xs : List (Entry d)) : lookup d e xs=masks d [e] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : a.edge=e
                    · simp only [lookup,h,ite_true]; exact a.correct.trans (by rw [h])
                    · simp [lookup,h,ih]

def add (d : Design) (table : List (Entry d)) (e : Box) (state : List Nat) := mergeMask (lookup d e table) state

theorem update (d : Design) (ts : List (Entry d)) (e : Box) (p : List Box) :
    add d ts e (masks d p)=masks d (e::p) := by rw [add,lookup_eq,masks_cons]

def check (d : Design) (ts : List (Entry d)) (saved : List (List Box × List Box)) (state : List Nat) (p q : List Box) : Tree Box → Bool
  | .stored => saved.contains (p,q)
  | .split e l r => check d ts saved (add d ts e state) (e::p) q l && check d ts saved state p (e::q) r
  | .leaf ns ps =>
    ns.all (fun r => q.contains r.2 || decide (d.target≤countBound d (add d ts r.2 state))) &&
      ps.all (fun r => p.contains r.2) && dual (vars d.sizes) row ns ps

theorem verify_packed (d : Design) (ts : List (Entry d)) (saved : List (List Box × List Box))
    (hs : ∀ z∈saved,Excludes (model d) z.1 z.2) (p q : List Box) (t : Tree Box)
    (ok : check d ts saved (masks d p) p q t) : Excludes (model d) p q := by
  apply verify (model d) (valid d) saved hs p q t
  induction t generalizing p q with
  | stored => exact ok
  | split e l r il ir =>
    simp only [check,Bool.and_eq_true,update] at ok
    simp only [Tree.check,Bool.and_eq_true]; exact ⟨il (e::p) q ok.1,ir p (e::q) ok.2⟩
  | leaf ns ps =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,update] at ok
    simp only [Tree.check,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨?_,ok.1.2⟩,ok.2⟩
    intro r hr; have h := ok.1.1 r hr
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h ⊢
    exact h.imp_right (fun le => Nat.le_trans le (countBound_le d _))

def initial (d : Design) (ts : List (Entry d)) : List Box → List Nat
  | [] => List.replicate d.kinds.length 0
  | e::p => add d ts e (initial d ts p)

theorem initial_eq (d : Design) (ts : List (Entry d)) (p : List Box) : initial d ts p=masks d p := by
  induction p with
  | nil =>
    unfold initial masks
    have hz (k : Kind) : blockMask d k []=0 := by simp only [blockMask,List.any_nil]; exact mask_empty _
    induction d.kinds with
    | nil => rfl
    | cons k ks ih => simp only [List.length_cons,List.replicate_succ,List.map_cons,hz,ih]
  | cons e p ih => rw [initial,ih,update]

theorem verify_initial (d : Design) (ts : List (Entry d)) (saved : List (List Box × List Box))
    (hs : ∀ z∈saved,Excludes (model d) z.1 z.2) (p q : List Box) (t : Tree Box)
    (ok : check d ts saved (initial d ts p) p q t) : Excludes (model d) p q := by
  rw [initial_eq] at ok; exact verify_packed d ts saved hs p q t ok

structure Block where
  stripe : Nat
  columns : List Nat

private def column (es : List Box) (v : Vertex) := es.map (fun e => row e v)

private def blockOK (d : Design) (k : Kind) (b : Block) :=
  let es := choices d.sizes k.shape
  let vs := vars d.sizes
  decide (b.stripe=PoolDigits.stripe es.length) &&
  decide (b.columns=vs.map (fun v => PoolDigits.encoded (column es v))) &&
  vs.all (fun v => PoolDigits.valid (column es v))

def bankOK (d : Design) : List Kind → List Block → Bool
  | [],[] => true
  | k::ks,b::bs => blockOK d k b && bankOK d ks bs
  | _,_ => false

private def combine (stripe : Nat) : List Nat → List Int → Nat
  | c::cs,h::hs => PoolDigits.mask c stripe h &&& combine stripe cs hs
  | _,_ => stripe

private theorem combine_correct (rows : List Box) (vs : List Vertex) (e : Box)
    (ok : ∀ v∈vs,PoolDigits.valid (column rows v)) :
    combine (PoolDigits.stripe rows.length) (vs.map (fun v => PoolDigits.encoded (column rows v))) (vs.map (row e)) =
      Packed.digits 16 (rows.map (fun r => vs.all (fun j => decide (row e j≤row r j)))) := by
  induction vs with
  | nil =>
    simp only [List.map_nil,combine,List.all_nil,List.map_const']
    rw [←PoolDigits.packed_bools]
    simp [PoolDigits.stripe,PoolDigits.ones]
  | cons v vs ih =>
    simp only [List.map_cons,combine]
    have h := PoolDigits.mask_eq (column rows v) (ok _ (by simp)) (row e v)
    simp only [column,List.length_map,List.map_map,Function.comp_def] at h
    change PoolDigits.mask (PoolDigits.encoded (column rows v)) (PoolDigits.stripe rows.length) (row e v)=_ at h
    rw [h,ih (fun j hj => ok j (by simp [hj])),PoolDigits.bits_and]
    rfl

private def compiled (d : Design) (e : Box) : List Kind → List Block → List Nat
  | _::ks,b::bs => combine b.stripe b.columns ((vars d.sizes).map (row e)) :: compiled d e ks bs
  | _,_ => []

private theorem compiled_correct (d : Design) (e : Box) (ks : List Kind) (bs : List Block)
    (ok : bankOK d ks bs) : compiled d e ks bs=ks.map (fun k => blockMask d k [e]) := by
  induction ks generalizing bs with
  | nil => cases bs <;> simp_all [bankOK,compiled]
  | cons k ks ih =>
    cases bs with
    | nil => simp [bankOK] at ok
    | cons b bs =>
      simp only [bankOK,blockOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      simp only [compiled,List.map_cons,ih _ ok.2,ok.1.1.1,ok.1.1.2]
      congr 1
      simpa only [blockMask,model,List.any_cons,List.any_nil,Bool.or_false] using
        combine_correct (choices d.sizes k.shape) (vars d.sizes) e ok.1.2

def entry (d : Design) (bank : List Block) (ok : bankOK d d.kinds bank) (e : Box) : Entry d :=
  ⟨e,compiled d e d.kinds bank,compiled_correct d e _ _ ok⟩

end MMSConjecture.PoolSignGeometry.Wide
