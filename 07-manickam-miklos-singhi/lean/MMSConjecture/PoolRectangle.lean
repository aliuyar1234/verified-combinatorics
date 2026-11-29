import MMSConjecture.PoolWide
import MMSConjecture.PoolAssignment

namespace MMSConjecture.PoolRectangle
open PoolSignGeometry

def spaced (d : Nat) : List Nat → Nat
  | [] => 0
  | a::xs => spaced d xs <<< d + a

theorem at16 (xs : List Nat) : spaced 16 xs=PoolDigits.pack xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [spaced,PoolDigits.pack,ih]

def ones (d n : Nat) := spaced d (List.replicate n 1)

private theorem spaced_add (d : Nat) (xs : List α) (f g : α→Nat) :
    spaced d (xs.map (fun x => f x+g x))=spaced d (xs.map f)+spaced d (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,spaced,Nat.shiftLeft_eq,ih,Nat.add_mul]; ac_rfl

private theorem spaced_scale (d c : Nat) (xs : List Nat) :
    spaced d (xs.map (fun x => c*x))=c*spaced d xs := by
  induction xs with
  | nil => simp [spaced]
  | cons x xs ih => simp only [List.map_cons,spaced,Nat.shiftLeft_eq,ih,Nat.mul_add]; ac_rfl

theorem replicate_value (d n v : Nat) : spaced d (List.replicate n v)=v*ones d n := by
  induction n with
  | zero => simp [spaced,ones]
  | succ n ih =>
    simp only [List.replicate_succ,spaced,Nat.shiftLeft_eq,ones,Nat.mul_add,Nat.mul_one] at *
    rw [ih]; ac_rfl

theorem packed_append (d : Nat) (xs ys : List Nat) :
    spaced d (xs++ys)=spaced d ys * 2^(d*xs.length) + spaced d xs := by
  induction xs with
  | nil => simp [spaced]
  | cons x xs ih =>
    simp only [List.cons_append,spaced,Nat.shiftLeft_eq,ih,Nat.add_mul,List.length_cons,Nat.mul_succ,Nat.pow_add]
    ac_rfl

theorem cartesian (d : Nat) (xs ys : List Nat) :
    spaced d (xs.flatMap (fun x => ys.map fun y => x+y))=
      spaced d ys * ones (d*ys.length) xs.length + spaced (d*ys.length) xs * ones d ys.length := by
  induction xs with
  | nil => simp [spaced,ones]
  | cons x xs ih =>
    rw [List.flatMap_cons,packed_append,ih]
    have h := spaced_add d ys (fun _ => x) id
    simp only [List.map_const',List.map_id,replicate_value,id_eq] at h
    rw [h]
    simp only [spaced,Nat.shiftLeft_eq,List.length_map,List.length_cons,ones,List.replicate_succ,
      Nat.mul_add,Nat.mul_one,Nat.add_mul]
    ac_rfl

theorem complement (d cap i : Nat) (xs : List Nat) (h : ∀ x∈xs,i*x≤cap) :
    spaced d (xs.map (fun x => cap-i*x)) = cap*ones d xs.length-i*spaced d xs := by
  have eq : xs.map (fun x => (cap-i*x)+i*x) = List.replicate xs.length cap := by
    rw [←List.map_const']; apply List.map_congr_left; intro x hx; exact Nat.sub_add_cancel (h x hx)
  rw [←replicate_value,←eq,spaced_add,spaced_scale]; omega

/-- Build an entire packed column from the two marginal lists of prefix counts. -/
theorem encoded_rows (p q : List Nat) (i j : Nat) (bound : ∀ b∈q,i*b≤16384) :
    PoolDigits.encoded (p.flatMap (fun a : Nat => q.map (fun b : Nat => (a:Int)*j-(b:Int)*i))) =
      (16384*ones 16 q.length-i*spaced 16 q)*ones (16*q.length) p.length+
        j*spaced (16*q.length) p*ones 16 q.length := by
  have lift (a b : Nat) (hb : b∈q) : ((a:Int)*j-(b:Int)*i+16384).toNat=j*a+(16384-i*b) := by
    have h := bound b hb
    rw [Int.mul_comm (a:Int),Int.mul_comm (b:Int)]
    have c : ((j*a : Nat):Int)=(j:Int)*a := Int.natCast_mul _ _
    have e : ((i*b : Nat):Int)=(i:Int)*b := Int.natCast_mul _ _
    rw [←c,←e]; omega
  have eq : ((p.flatMap (fun a : Nat => q.map (fun b : Nat => (a:Int)*j-(b:Int)*i))).map (fun x => (x+16384).toNat))=
      (p.map (fun a => j*a)).flatMap (fun a => (q.map (fun b => 16384-i*b)).map (fun b => a+b)) := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      simp only [List.flatMap_cons,List.map_cons,List.map_append,List.map_map,Function.comp_def,ih]
      congr 1; apply List.map_congr_left; intro b hb; exact lift _ _ hb
  rw [PoolDigits.encoded,eq,←at16,cartesian]
  simp only [List.length_map,complement 16 16384 i q bound,spaced_scale]

end MMSConjecture.PoolRectangle
