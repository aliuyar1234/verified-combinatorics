import GrahamPebbling.Rule

namespace GrahamPebbling
open Fiber
abbrev LSquare := lemke.cartesianProd lemke

def normalFrame : Frame LSquare where
  cell i j := ⟨8*i.val+j.val,by omega⟩
  row v := ⟨v.val/8,by omega⟩
  col v := ⟨v.val%8,by omega⟩
  getRow := by decide
  getCol := by decide
  rowEdge := by set_option maxRecDepth 4096 in decide
  colEdge := by set_option maxRecDepth 4096 in decide

def reverseFrame : Frame LSquare where
  cell i j := normalFrame.cell j i
  row := normalFrame.col
  col := normalFrame.row
  getRow i j := normalFrame.getCol j i
  getCol i j := normalFrame.getRow j i
  rowEdge i j k := normalFrame.colEdge i j k
  colEdge j i k := normalFrame.rowEdge j i k

theorem scoreSpikes {n} (vs : List (Fin n × Nat)) (C : Fin n → Nat) :
    score (atoms vs) C = (vs.map fun p => p.2*C p.1).sum := by
  induction vs with
  | nil => simp [atoms,score,totalPebbles,List.map_const']
  | cons p ps ih =>
    have sp : (fun v => pile p.1 p.2 v * C v) = pile p.1 (p.2*C p.1) := by
      funext v; by_cases e : v=p.1 <;> simp [pile,e]
    have add := totalAdd (fun v => pile p.1 p.2 v*C v) (fun v => atoms ps v*C v)
    simp only [score] at ih ⊢
    simp only [List.map_cons,List.sum_cons,atoms,together,Nat.add_mul]
    exact add.trans (by rw [sp,sumHit,ih])

def rowWeights {G} (F : Frame G) (s : Fin 64) (y i : Fin 8) :=
  atoms ((List.finRange 8).map fun j =>
    (F.cell i j, if F.cell i j=s then 0 else if j=y then 8 else 1))

theorem rowScore {G} (F : Frame G) (s : Fin 64) (y i : Fin 8) (C) :
    score (rowWeights F s y i) C = credit F C s y i := by
  let A := fun j => reserved F C s i (F.cell i j)
  rw [rowWeights,scoreSpikes,List.map_map]
  have eq (j : Fin 8) :
      (if F.cell i j=s then 0 else if j=y then 8 else 1)*C (F.cell i j) =
      together A (pile y (7*A y)) j := by
    by_cases e : j=y <;> by_cases q : F.cell i j=s <;>
      simp_all [together,pile,A,reserved,F.getRow] <;> omega
  change totalPebbles (fun j => (if F.cell i j=s then 0 else if j=y then 8 else 1)*C (F.cell i j)) = _
  rw [funext eq,totalAdd,sumHit]; rfl

structure Feature (G : FinGraph 64) (r : Fin 64) where
  w : Fin 64 → Nat
  cap : Nat
  bounded : ∀ C, ¬ G.RootSolvable C r → score w C ≤ cap

theorem unitScore {n} (u : Fin n) (C : Fin n → Nat) :
    score (pile u 1) C = C u := by
  have eq : (fun v => pile u 1 v * C v) = pile u (C u) := by
    funext v; by_cases e : v=u <;> simp [pile,e]
  simp [score,eq,sumHit]

def unitFeature {G : FinGraph 64} {r u d} (path : Route G u r d) : Feature G r where
  w := pile u 1
  cap := 2^d-1
  bounded C fail := by
    rw [unitScore]; apply Nat.le_of_not_gt; intro h
    have req : 2^d ≤ C u := by omega
    have route := routeBatch path 1
    rw [Nat.mul_one] at route
    exact fail (rootMonotone ⟨_,route,by simp [pile]⟩
      (fun v => by by_cases e : v=u <;> simp [pile,e,req]))

def rowFeature {G} (F : Frame G) (s : Fin 64) (y i : Fin 8) {r d}
    (path : Route G (F.cell i y) r d) : Feature G r where
  w := rowWeights F s y i
  cap := 8*2^d-1
  bounded C fail := by
    rw [rowScore]; apply Nat.le_of_not_gt; intro h
    let A := fun j => reserved F C s i (F.cell i j)
    have mass : 8*(2^d) ≤ totalPebbles A + (8-1)*A y := by
      change 8*2^d ≤ credit F C s y i; omega
    have w := groupedDelivery (h := 8) (r := y) (fun B size => lemke1_pebbling_le_8 B y size)
      _ A mass (by decide)
    have inj : ∀ j k, F.cell i j = F.cell i k → j=k := by
      intro j k e; simpa only [F.getCol] using congrArg F.col e
    have low (j) : A j ≤ C (F.cell i j) := by
      simp only [A,reserved]; split <;> omega
    obtain ⟨D,p,high⟩ := copyDelivery _ inj (F.rowEdge i) w low
    have q := routeBatch path 1
    rw [Nat.mul_one] at q
    obtain ⟨E,m,k⟩ := rootMonotone (G := G) (r := r) ⟨_,q,by simp [pile]⟩
      (D := D) (fun v => by by_cases e : v=F.cell i y <;> simp [pile,e,high])
    exact fail ⟨E,reachTrans p m,k⟩

end GrahamPebbling
