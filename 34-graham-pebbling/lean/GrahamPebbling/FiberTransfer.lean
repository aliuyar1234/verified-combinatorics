import GrahamPebbling.Supply
import GrahamPebbling.FactorBound

namespace GrahamPebbling
namespace Fiber

theorem totalAdd {n} (A B : Fin n → Nat) :
    totalPebbles (together A B) = totalPebbles A + totalPebbles B := by
  unfold totalPebbles; induction List.finRange n with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,together] at *; omega

theorem sumHit {n} (j : Fin n) (k : Nat) :
    totalPebbles (pile j k) = k := by
  have hit (xs : List (Fin n)) (hn : xs.Nodup) :
      (xs.map (pile j k)).sum = if j ∈ xs then k else 0 := by
    induction xs with
    | nil => simp
    | cons u us ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
      by_cases e : u=j <;> by_cases mem : j ∈ us <;> simp_all [pile,Ne.symm]
  simpa [totalPebbles] using hit (List.finRange n) (List.nodup_finRange _)

/-- Either axis of a square; the root belongs to its specified row and column. -/
structure Frame (G : FinGraph 64) where
  cell : Fin 8 → Fin 8 → Fin 64
  row : Fin 64 → Fin 8
  col : Fin 64 → Fin 8
  getRow : ∀ i j, row (cell i j) = i
  getCol : ∀ i j, col (cell i j) = j
  rowEdge : ∀ i j k, lemke.adj j k = true → G.adj (cell i j) (cell i k) = true
  colEdge : ∀ j i k, lemke.adj i k = true → G.adj (cell i j) (cell k j) = true

def reserved {G} (F : Frame G) (C : Fin 64 → Nat) (s : Fin 64) (i : Fin 8) :=
  fun v => if F.row v = i ∧ v ≠ s then C v else 0

def credit {G} (F : Frame G) (C : Fin 64 → Nat) (s : Fin 64) (y i : Fin 8) :=
  let A := fun j => reserved F C s i (F.cell i j)
  totalPebbles A + 7*A y

/-- The initial supplies of different rows may contain pebbles from any
number of sources. Their sum must fit the placement. -/
theorem collapseDeliveries {G} (F : Frame G) (x y : Fin 8) (b : Fin 8 → Nat)
    (input : Fin 8 → Fin 64 → Nat) (C : Fin 64 → Nat)
    (win : lemke.RootSolvable b x)
    (rows : ∀ i, Supplies G (input i) (pile (F.cell i y) (b i)))
    (fit : ∀ v, stockSum (List.finRange 8) input v ≤ C v) :
    G.RootSolvable C (F.cell x y) := by
  let output := fun i => pile (F.cell i y) (b i)
  obtain ⟨E,first,enough⟩ := supplyFrom (supplySum (List.finRange 8) rows) fit
  have inj : ∀ i j, F.cell i y = F.cell j y → i=j := by
    intro i j eq; simpa only [F.getRow] using congrArg F.row eq
  have haveB (i) : b i ≤ E (F.cell i y) := by
    have eq : (fun k => output k (F.cell i y)) = pile i (b i) := by
      funext k; by_cases h : k=i
      · simp [output,pile,h]
      · have ne : F.cell i y ≠ F.cell k y := fun z => h (inj _ _ z).symm
        simp [output,pile,h,ne]
    have low := enough (F.cell i y)
    change totalPebbles (fun k => output k (F.cell i y)) ≤ _ at low
    rwa [eq,sumHit] at low
  obtain ⟨D,last,done⟩ := copyDelivery _ inj (F.colEdge y) win haveB
  exact ⟨D,reachTrans first last,done⟩

/-- Reserve the main stack, pay for the missing part of each row, and collect
a solvable vector on the target column. -/
theorem transfer {G} (F : Frame G) (x y : Fin 8) (s : Fin 64) (b d : Fin 8 → Nat)
    (paths : ∀ i, Route G s (F.cell i (F.col s)) (d i))
    (win : lemke.RootSolvable b x) (C : Fin 64 → Nat)
    (pay : totalPebbles (fun i => 2^(d i) * (8*b i - credit F C s y i)) ≤ C s) :
    G.RootSolvable C (F.cell x y) := by
  let q := fun i => 8*b i - credit F C s y i
  let cost := fun i => 2^(d i)*q i
  let A := reserved F C s
  let input := fun i => together (pile s (cost i)) (A i)
  let output := fun i => pile (F.cell i y) (b i)
  have rowSup (i) : Supplies G (input i) (output i) := by
    let R := fun j => A i (F.cell i j)
    let B := together R (pile (F.col s) (q i))
    have stock : 8*b i ≤ totalPebbles B + (8-1)*B y := by
      have eq := totalAdd R (pile (F.col s) (q i))
      rw [sumHit] at eq
      have part : B y ≥ R y := Nat.le_add_right ..
      change 8*b i ≤ totalPebbles B + 7*B y
      change totalPebbles B = totalPebbles R + q i at eq
      have need : 8*b i ≤ totalPebbles R+7*R y+q i := by
        change 8*b i ≤ credit F C s y i + (8*b i-credit F C s y i); omega
      omega
    have del := groupedDelivery (G := lemke) (r := y) (h := 8)
      (fun D size => lemke1_pebbling_le_8 D y size) (b i) B stock (by decide)
    let D := together (pile (F.cell i (F.col s)) (q i)) (A i)
    have e : ∀ j k, F.cell i j = F.cell i k → j=k := by
      intro j k h; simpa only [F.getCol] using congrArg F.col h
    have low (j) : B j ≤ D (F.cell i j) := by
      by_cases h : j=F.col s
      · simp [h,B,D,together,R,pile,Nat.add_comm]
      · have ne : F.cell i j ≠ F.cell i (F.col s) := fun t => h (e _ _ t)
        simp [B,D,together,R,pile,h,ne]
    have prod := copyDelivery _ e (F.rowEdge i) del low
    obtain ⟨E,p,l⟩ := deliverPile prod
    exact ⟨E,reachTrans (liftReach (routeBatch (paths i) (q i)) (A i)) p,l⟩
  have fit (v) : stockSum (List.finRange 8) input v ≤ C v := by
    by_cases h : v=s
    · subst v
      simpa [stockSum,input,together,A,reserved,pile,cost,q,totalPebbles] using pay
    · have eq : (fun i => input i v) = pile (F.row v) (C v) := by
        funext i; by_cases z : F.row v = i <;> simp [input,together,A,reserved,pile,h,z,Ne.symm]
      change totalPebbles (fun i => input i v) ≤ C v
      simp [eq,sumHit]
  exact collapseDeliveries F x y b input C win rowSup fit

/-- An oriented path with stock at each successive vertex. The Nat index is
the number of starting pebbles needed to buy one pebble at its endpoint. -/
inductive StockPath {n} (G : FinGraph n) : Fin n → Nat → Type where
  | start (v) (k : Nat) : StockPath G v 1
  | extend {u v d} (p : StockPath G u d) (e : G.adj u v = true) (k : Nat) :
      StockPath G v (d*2)

def StockPath.input {n G} {v : Fin n} {d} : StockPath G v d → Fin n → Nat
  | .start u k => pile u k
  | .extend p _ k => together p.input (pile v k)

def StockPath.value {n G} {v : Fin n} {d} : StockPath G v d → Nat
  | .start _ k => k
  | .extend p _ k => p.value + d*k

/-- Later path vertices get twice the weight of the preceding vertex. All
rounding is paid at the starting endpoint. -/
theorem StockPath.deliver {n G} {v : Fin n} {d} (p : StockPath G v d) (t)
    (h : d*t ≤ p.value) : Supplies G p.input (pile v t) := by
  induction p generalizing t with
  | start u k =>
    simp only [StockPath.value,Nat.one_mul] at h
    exact ⟨_,.refl _,fun j => by by_cases q : j=u <;> simp [StockPath.input,pile,q,h]⟩
  | @extend u v d p edge k ih =>
    simp only [StockPath.value] at h
    have req : d*(2*(t-k)) ≤ p.value := by
      rw [← Nat.mul_assoc,Nat.mul_sub]; omega
    have prev := ih (2*(t-k)) req
    have hop : Supplies G (pile u (2*(t-k))) (pile v (t-k)) :=
      ⟨_,moveBatch edge _,fun _ => Nat.le_refl _⟩
    have keep : Supplies G (pile v k) (pile v k) := ⟨_,.refl _,fun _ => Nat.le_refl _⟩
    obtain ⟨D,path,ok⟩ := supplyAdd (supplyTrans prev hop) keep
    refine ⟨D,path,?_⟩
    intro j; by_cases e : j=v
    · subst j; have := ok v; simp [together,pile] at this ⊢; omega
    · simp [pile,e]

end Fiber
end GrahamPebbling
