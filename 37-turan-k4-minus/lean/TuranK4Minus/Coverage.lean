import TuranK4Minus.Canon7
import TuranK4Minus.FlagBound

namespace TuranK4Minus.Canon7
open Orbit OrbitClosure

def slot (i : Nat) : Fin 7 := ⟨i%7, Nat.mod_lt _ (by decide)⟩
def index (u v w : Fin 7) := indexOf ((1 <<< u.val) ||| (1 <<< v.val) ||| (1 <<< w.val))
def literal (H : Hypergraph3 7) (i : Nat) := H.edge (slot (a i)) (slot (b i)) (slot (c i))

private def SameTriple (a b c x y z : Fin 7) : Prop :=
  (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=y ∧ b=x ∧ c=z) ∨
  (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x)
private instance (a b c x y z : Fin 7) : Decidable (SameTriple a b c x y z) := by
  unfold SameTriple; infer_instance

private theorem lookupTriple : ∀ x y z : Fin 7, index x y z < 35 →
    SameTriple (slot (a (index x y z))) (slot (b (index x y z))) (slot (c (index x y z))) x y z := by
  decide +kernel

theorem literal_at (H : Hypergraph3 7) (x y z : Fin 7) (hi : index x y z < 35) :
    literal H (index x y z) = H.edge x y z := by
  have h := lookupTriple x y z hi
  unfold literal
  rcases h with h|h|h|h|h|h <;> rcases h with ⟨h₁,h₂,h₃⟩ <;> rw [h₁,h₂,h₃] <;>
    grind only [H.symm12,H.symm23]

private theorem endpoints : ∀ i : Fin 35, a i < 7 ∧ b i < 7 ∧ c i < 7 := by decide +kernel

def vertex (p : Fin 5040) (v : Fin 7) := slot (atVertex p v)

theorem smallVertex (p : Fin 5040) (n : Nat) (hn : n < 7) : atVertex p n < 7 := by
  have h := checkVertices_ok p p.isLt
  simp only [checkVertices,Bool.and_eq_true,decide_eq_true_eq] at h
  apply List.mem_range.mp
  exact h.1.mem_iff.mp (List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩)

theorem literal_move (H : Hypergraph3 7) (p : Fin 5040) (i : Nat) (hi : i<35) :
    literal H (move p i) = literal (H.pullback (vertex p)) i := by
  have he := endpoints ⟨i,hi⟩
  change a i<7 ∧ b i<7 ∧ c i<7 at he
  have hh := List.all_eq_true.mp (checkBasis_ok p p.isLt) i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  have ei : index (vertex p (slot (a i))) (vertex p (slot (b i))) (vertex p (slot (c i))) = move p i := by
    simp only [vertex,slot,index,move,targetEdge,Nat.mod_eq_of_lt he.1,
      Nat.mod_eq_of_lt he.2.1,Nat.mod_eq_of_lt he.2.2,
      Nat.mod_eq_of_lt (smallVertex p _ he.1),Nat.mod_eq_of_lt (smallVertex p _ he.2.1),
      Nat.mod_eq_of_lt (smallVertex p _ he.2.2)]
  rw [← ei]
  apply literal_at
  rw [ei]
  exact hh.1.1

private def witness (i : Fin 140) (j : Nat) : Fin 7 := slot ((0x72e73552e53532e33512e1357745743741744ee4f52ee2f50ee0f59735733731732ae2b50ae0b597277237217206e0759717715711719707705703704e64f42e62f40e60f45333331332a62b40a60b473233213206607473153113173053033029e2b309e0b32f20f205e0734f10f14f02f00560720b12b04e54ec2e52ec0e50ec52b32b12b2a52ac0a50ac72a32a12a06506c72952912972852832829d2ab09d0ab2ea0ea05d06b4e90e94e82e805506a0a92a829c2a309c0a32e20e205c0634e10e14e02e00540620a12a005305a099298 >>> (12*i.val+3*j)) &&& 7)

private theorem forbiddenShape : ∀ i : Fin 140,
    index (witness i 0) (witness i 1) (witness i 2) ∈ bad i ∧
    index (witness i 0) (witness i 1) (witness i 3) ∈ bad i ∧
    index (witness i 0) (witness i 2) (witness i 3) ∈ bad i := by decide +kernel

private theorem excludes {es} (h : Forbidden bad move es) (H : Hypergraph3 7)
    (hf : H.K4MinusFree) (present : ∀ j ∈ es, j < 35 → literal H j = true) : False := by
  induction h generalizing H with
  | contains i sub =>
    have edge (x y z) (he : index x y z ∈ bad i) : H.edge x y z = true := by
      have hi := List.mem_range.mp (List.mem_filter.mp he).1
      rw [← literal_at H x y z hi]
      exact present _ (sub he) hi
    have m := forbiddenShape i
    exact hf _ _ _ _ ⟨edge _ _ _ m.1,edge _ _ _ m.2.1,edge _ _ _ m.2.2⟩
  | rename p _ ih =>
    apply ih (H.pullback (vertex p)) (H.free_pullback hf _)
    intro i hi hlt
    rw [← literal_move H p i hlt]
    have h := List.all_eq_true.mp (checkBasis_ok p p.isLt) i (List.mem_range.mpr hlt)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact present _ (List.mem_map.mpr ⟨i,hi,rfl⟩) h.1.1
  | enlarge sub _ ih => exact ih H hf (fun j hj => present j (sub hj))

/-- The edge set of every seven-vertex free hypergraph is obtained from the
8157 tabulated masks using vertex permutations and membership equalities. -/
theorem covers_free (H : Hypergraph3 7) (hf : H.K4MinusFree) :
    Covered rep move ((List.range 35).filter (literal H)) := by
  rcases classify ((List.range 35).filter (literal H))
    (fun _ hx => List.mem_range.mp (List.mem_filter.mp hx).1) with h|h
  · exact h
  · exact False.elim (excludes h H hf (fun _ hx _ => (List.mem_filter.mp hx).2))


def graph (mask : Nat) : Hypergraph3 7 where
  edge u v w := if u=v ∨ v=w ∨ u=w then false else mask.testBit (index u v w)
  irrefl _ _ _ h := by simp [h]
  symm12 u v w := by
    have eq : index u v w = index v u w := by unfold index; congr 1; ac_rfl
    rw [eq]
    congr 1 <;> first | rfl | (apply propext; grind)
  symm23 u v w := by
    have eq : index u v w = index u w v := by unfold index; congr 1; ac_rfl
    rw [eq]
    congr 1 <;> first | rfl | (apply propext; grind)

private theorem inRange : ∀ u v w : Fin 7, ¬(u=v ∨ v=w ∨ u=w) → index u v w < 35 := by
  decide +kernel

private theorem edgeExt (X Y : Hypergraph3 n) (h : X.edge = Y.edge) : X = Y := by
  cases X; cases Y; congr

private theorem nodes_valid {xs} (hx : Covered rep move xs) : ∀ k ∈ xs, k < 35 := by
  induction hx with
  | seed _ => exact fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  | congr he _ ih => exact fun j hj => ih j ((he j).mpr hj)
  | rename p _ ih =>
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have h := List.all_eq_true.mp (checkBasis_ok p p.isLt) k (List.mem_range.mpr (ih k hk))
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact h.1.1

theorem inject_on (xs : List α) (f : α → β) (nd : (xs.map f).Nodup)
    (a b : α) (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with k | k
    · exact h.trans k.symm
    · subst a; exact False.elim (hn (List.mem_map.mpr ⟨_,k,eq.symm⟩))
    · subst b; exact False.elim (hn (List.mem_map.mpr ⟨_,h,eq⟩))
    · exact ih ht h k

/-- Any graph property preserved on undoing a vertex renaming can be proved
on all free hosts by proving it on the 8157 concrete representatives. -/
theorem of_representatives (P : Hypergraph3 7 → Prop)
    (base : ∀ i : Fin 8157, P (graph (host i)))
    (inv : ∀ (p : Fin 5040) (G : Hypergraph3 7), P (G.pullback (vertex p)) → P G)
    (H : Hypergraph3 7) (hf : H.K4MinusFree) : P H := by
  let represents (G : Hypergraph3 7) (xs : List Nat) :=
    ∀ j, j < 35 → (literal G j = true ↔ j ∈ xs)
  have use {xs} (h : Covered rep move xs) (G : Hypergraph3 7) (eq : represents G xs) : P G := by
    induction h generalizing G with
    | seed i =>
      have same : G = graph (host i) := by
        apply edgeExt
        funext u v w
        change G.edge u v w = (if u=v ∨ v=w ∨ u=w then false else (host i).testBit (index u v w))
        by_cases dup : u=v ∨ v=w ∨ u=w
        · rw [ite_eq_left dup, G.irrefl u v w dup]
        · have ok := inRange u v w dup
          have e := eq _ ok
          rw [literal_at G u v w ok] at e
          simp only [rep,edgeIndices,List.mem_filter,List.mem_range,ok,true_and] at e
          rw [ite_eq_right dup]; exact Bool.eq_iff_iff.mpr e
      exact same ▸ base i
    | congr he _ ih => exact ih G (fun j hj => (eq j hj).trans (he j).symm)
    | rename p hprev ih =>
      apply inv p G
      apply ih
      intro j hj
      have hh := List.all_eq_true.mp (checkBasis_ok p p.isLt) j (List.mem_range.mpr hj)
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
      rw [← literal_move G p j hj,eq _ hh.1.1]
      constructor
      · intro hm
        obtain ⟨k,hk,eq'⟩ := List.mem_map.mp hm
        have hp := checkVertices_ok p p.isLt
        simp only [checkVertices,Bool.and_eq_true,decide_eq_true_eq] at hp
        have small := nodes_valid hprev k hk
        have same := inject_on (List.range 35) (move p) (hp.2.nodup_iff.mpr List.nodup_range)
          k j (List.mem_range.mpr small) (List.mem_range.mpr hj) eq'
        simpa [same] using hk
      · exact fun hm => List.mem_map.mpr ⟨j,hm,rfl⟩
  apply use (covers_free H hf) H
  intro j hj; simp [List.mem_filter,hj]

end TuranK4Minus.Canon7
