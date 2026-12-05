import Folkman.OrbitCertificate

namespace Folkman.Solution.OrbitMatrix
open Gram Triangular

structure Tag where
  edge : Nat
  rot : Shift
  deriving Inhabited, DecidableEq
structure Tri where
  corner : Fin 3 → Tag
  weight : Int

def corners := List.finRange 3
def slotTri (a : Nat) := a/3
def slotPos (a : Nat) : Fin 3 := ⟨a%3,Nat.mod_lt _ (by decide)⟩

def localTerms (t : Tri) (p : Fin 3) : List Term :=
  let a := t.corner p
  ⟨a.edge,0,-t.weight⟩ :: corners.map fun k =>
    let b := t.corner k
    ⟨b.edge,difference a.rot b.rot,3*t.weight⟩

def energyRows (tri : Nat → Tri) (slots : Nat → List Nat) (adj : Nat → Int) : Rows := fun i =>
  ⟨i,0,adj i⟩ :: (slots i).flatMap (fun a => localTerms (tri (slotTri a)) (slotPos a))

def edgeValue (x : Nat → Int) (a : Tag) (r : Shift) := x (index a.edge (plus r a.rot))
def triangleEnergy (x : Nat → Int) (t : Tri) (r : Shift) :=
  let z := fun k => edgeValue x (t.corner k) r
  t.weight*(3*(total corners z)^2 - total corners (fun k => (z k)^2))

theorem total_flat (s : List α) (g : α → List β) (f : β → Int) :
    total (s.flatMap g) f = total s (fun k => total (g k) f) := by
  induction s with
  | nil => rfl
  | cons a s ih => change total (g a ++ s.flatMap g) f = total (g a) f + total s _
                   unfold total at *; simp [ih]

private theorem sum_as (s : List α) (f h : α → Int) (eq : f=h) : total s f = total s h := by rw [eq]

private theorem sum_points (t : List Term) (r : Shift) (y : Nat → Int) (n : Nat)
    (small : ∀ a ∈ t, a.target < n) :
    total (List.range n) (fun k => total shifts (fun s => coeff t k (difference r s)*y (index k s))) =
    total t (fun a => a.weight*y (index a.target (plus r a.offset))) := by
  let v : Values := fun d k _ => y (index k (difference d 0))
  have negneg (s : Shift) : difference (difference s 0) 0 = s := by decide +kernel +revert
  have add (a : Shift) : difference (difference a (difference r 0)) 0 = plus r a := by decide +kernel +revert
  have eq := sparse_apply n t v r 0 0 small
  simpa only [v,negneg,add] using eq

/-- The physical quadratic form can be evaluated by visiting the listed
neighbors of each orbit representative. -/
theorem form_rows (n : Nat) (r : Rows) (cls : Nat → Nat) (c : Int) (x : Nat → Int)
    (small : ∀ i<n, ∀ t∈r i, t.target<n) :
    form (List.range (13*n)) (matrix r cls c) x =
    total (List.range n) (fun i => total shifts (fun a => x (index i a)*
      total (r i) (fun t => t.weight*x (index t.target (plus a t.offset))))) +
    c*total (List.range n) (fun i => total shifts (fun a => x (index i a)*
      total (List.range n) (fun j => if cls i=cls j then total shifts (fun b => x (index j b)) else 0))) := by
  unfold form; rw [sum_indices,← sum_mul,← sum_add]; apply total_congr; intro i hi
  rw [← sum_mul,← sum_add]; apply total_congr; intro a _
  rw [sum_indices]
  have point (k : Nat) (s : Shift) : x (index i a) * matrix r cls c (index i a) (index k s) * x (index k s) =
      x (index i a)*(coeff (r i) k (difference a s)*x (index k s)) +
      (c*x (index i a))*(if cls i=cls k then x (index k s) else 0) := by
    simp only [matrix,orbit_index,phase_index]; split <;> grind
  simp only [point,sum_add,sum_mul,sum_points (r i) a x n (small i (List.mem_range.mp hi))]
  congr 1; rw [← Int.mul_assoc]; congr 1; apply total_congr; intro k _
  by_cases eq : cls i=cls k <;> simp [eq,sum_const]

private theorem plus0 (s : Shift) : plus s 0 = s := by decide +kernel +revert
private theorem triangle_corner (x : Nat → Int) (t : Tri) (p : Fin 3) :
    total shifts (fun a => x (index (t.corner p).edge a)*total (localTerms t p) (fun u => u.weight*x (index u.target (plus a u.offset)))) =
    total shifts (fun r => let z := fun k => edgeValue x (t.corner k) r
      t.weight*(3*z p*total corners z - (z p)^2)) := by
  rw [← sum_rot (t.corner p).rot]; apply total_congr; intro s _
  have comm (a b : Shift) : plus a b = plus b a := by decide +kernel +revert
  have law (a b c : Shift) : plus (plus a b) (difference b c) = plus a c := by decide +kernel +revert
  have cons {α : Type} (a : α) (xs : List α) (f : α → Int) : total (a::xs) f = f a+total xs f := rfl
  simp only [localTerms,cons,total_map]; rw [comm (t.corner p).rot s]
  simp only [plus0,law,sum_mul,edgeValue]; grind

private theorem sum_corners (t : Tri) (x : Nat → Int) (s : Shift) :
    total corners (fun p => let z := fun k => edgeValue x (t.corner k) s
      t.weight*(3*z p*total corners z - (z p)^2)) = triangleEnergy x t s := by
  let z := fun k => edgeValue x (t.corner k) s
  have eq (p : Fin 3) : t.weight*(3*z p*total corners z-(z p)^2) =
      (t.weight*3*total corners z)*z p+(-t.weight)*(z p)^2 := by grind
  change total corners (fun p => t.weight*(3*z p*total corners z-(z p)^2)) = _
  simp only [eq,sum_add,sum_mul,triangleEnergy]; dsimp [z]; grind

theorem form_energy (n nt : Nat) (tri : Nat → Tri) (slots : Nat → List Nat) (adj : Nat → Int)
    (cls : Nat → Nat) (c : Int) (x : Nat → Int)
    (small : ∀ i<n, ∀ t∈energyRows tri slots adj i, t.target<n)
    (owner : ∀ i<n, ∀ a∈slots i, ((tri (slotTri a)).corner (slotPos a)).edge=i)
    (perm : ((List.range n).flatMap slots).Perm ((List.range nt).flatMap fun t => corners.map (fun p => 3*t+p.val))) :
    form (List.range (13*n)) (matrix (energyRows tri slots adj) cls c) x =
    total (List.range nt) (fun t => total shifts (triangleEnergy x (tri t))) +
    total (List.range n) (fun i => total shifts (fun a => adj i*(x (index i a))^2)) +
    c*total (List.range n) (fun i => total shifts (fun a => x (index i a)*
      total (List.range n) (fun j => if cls i=cls j then total shifts (fun b => x (index j b)) else 0))) := by
  rw [form_rows _ _ _ _ _ small]; congr 1
  let term (i : Nat) (a : Shift) (s : Nat) := x (index i a)*
    total (localTerms (tri (slotTri s)) (slotPos s)) (fun t => t.weight*x (index t.target (plus a t.offset)))
  have row i a : x (index i a)*total (energyRows tri slots adj i) (fun t => t.weight*x (index t.target (plus a t.offset))) =
      total (slots i) (term i a)+adj i*(x (index i a))^2 := by
    change x (index i a)*(adj i*x (index i (plus a 0)) + total ((slots i).flatMap _) _) = _
    rw [total_flat,plus0]; dsimp [term]; rw [sum_mul]; grind
  simp only [row,sum_add]; congr 1
  let g (s : Nat) := total shifts (fun a => term ((tri (slotTri s)).corner (slotPos s)).edge a s)
  have one (i : Nat) (hi : i ∈ List.range n) : total shifts (fun a => total (slots i) (term i a)) = total (slots i) g := by
    rw [sum_swap]; apply total_congr; intro s hs; simp only [g,owner i (List.mem_range.mp hi) s hs]
  rw [total_congr _ one,← total_flat,total_perm perm,total_flat]; apply total_congr; intro t ht
  rw [total_map]
  have eval (p : Fin 3) : g (3*t+p.val) = total shifts (fun a => let z := fun k => edgeValue x ((tri t).corner k) a
      (tri t).weight*(3*z p*total corners z - (z p)^2)) := by
    have fst : slotTri (3*t+p.val)=t := by dsimp [slotTri]; have := p.isLt; omega
    have snd : slotPos (3*t+p.val)=p := by apply Fin.ext; dsimp [slotPos]; have := p.isLt; omega
    simp only [g,term,fst,snd]; exact triangle_corner x _ p
  simp only [eval]; rw [sum_swap]; exact total_congr _ (fun s _ => sum_corners _ _ s)

end Folkman.Solution.OrbitMatrix
