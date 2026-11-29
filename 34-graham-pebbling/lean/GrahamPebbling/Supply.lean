import GrahamPebbling.Embedding

namespace GrahamPebbling

variable {n : Nat} {G : FinGraph n}

/-- A batch can leave arbitrary unused stock at any vertex. -/
def Supplies (G : FinGraph n) (A B : Fin n → Nat) :=
  ∃ D, G.PebbleReach A D ∧ ∀ v, B v ≤ D v

theorem deliverPile {A r k} (p : G.RootReachableAt A r k) : Supplies G A (pile r k) := by
  obtain ⟨D,h,kd⟩ := p
  exact ⟨D,h,fun v => by by_cases e : v=r <;> simp [pile,e,kd]⟩

theorem supplyFrom {A B D} (h : Supplies G A B) (lo : ∀ v, A v ≤ D v) :
    Supplies G D B := by
  obtain ⟨E,p,l⟩ := h
  let R := fun v => D v-A v
  have eq : together A R = D := by funext v; simp only [together,R]; have := lo v; omega
  refine ⟨together E R,eq ▸ liftReach p R,?_⟩
  intro v; exact Nat.le_trans (l v) (Nat.le_add_right ..)

theorem supplyTrans {A B D} (p : Supplies G A B) (q : Supplies G B D) : Supplies G A D := by
  obtain ⟨E,h,low⟩ := p
  obtain ⟨F,k,done⟩ := supplyFrom q low
  exact ⟨F,reachTrans h k,done⟩

theorem supplyAdd {A B C D} (p : Supplies G A B) (q : Supplies G C D) :
    Supplies G (together A C) (together B D) := by
  obtain ⟨E,h,le⟩ := p
  obtain ⟨F,k,ge⟩ := q
  have comm (X Y : Fin n → Nat) : together X Y = together Y X := funext fun _ => Nat.add_comm ..
  have second := liftReach k E
  rw [comm C E,comm F E] at second
  exact ⟨_, reachTrans (liftReach h C) second,fun v => Nat.add_le_add (le v) (ge v)⟩

def stockSum {ι} (xs : List ι) (a : ι → Fin n → Nat) : Fin n → Nat :=
  fun v => (xs.map (fun i => a i v)).sum

theorem supplySum {ι} (xs : List ι) {a b : ι → Fin n → Nat}
    (h : ∀ i, Supplies G (a i) (b i)) : Supplies G (stockSum xs a) (stockSum xs b) := by
  induction xs with
  | nil => exact ⟨_,.refl _,by simp [stockSum]⟩
  | cons i xs ih => exact supplyAdd (h i) ih

private theorem choosePart (A : Fin n → Nat) (k) (enough : k ≤ totalPebbles A) :
    ∃ P : Fin n → Nat, (∀ v, P v ≤ A v) ∧ totalPebbles P = k := by
  have aux (xs : List (Fin n)) (nd : xs.Nodup) (t : Nat) :
      ∃ P : Fin n → Nat, (∀ v, P v ≤ A v) ∧ (xs.map P).sum = min t (xs.map A).sum := by
    induction xs generalizing t with
    | nil => exact ⟨fun _ => 0,by simp,by simp⟩
    | cons v vs ih =>
      have no := (List.nodup_cons.mp nd).1
      obtain ⟨P,l,sz⟩ := ih (List.nodup_cons.mp nd).2 (t-A v)
      let Q := fun u => if u=v then min t (A v) else P u
      have same : vs.map Q = vs.map P := List.map_congr_left (fun x hx => by
        have ne : x ≠ v := fun eq => no (eq ▸ hx)
        simp [Q,ne])
      refine ⟨Q,fun u => by by_cases e : u=v <;> simp [Q,e,l] <;> omega,?_⟩
      simp only [List.map_cons,List.sum_cons,same]; simp only [Q,ite_true]; omega
  obtain ⟨P,l,sz⟩ := aux (List.finRange n) (List.nodup_finRange n) k
  exact ⟨P,l,sz.trans (Nat.min_eq_left enough)⟩

/-- Count existing target pebbles at full packet price. Each remaining
delivery uses a disjoint block of h ordinary pebbles. -/
theorem groupedDelivery {r : Fin n} {h : Nat}
    (one : ∀ A, h ≤ totalPebbles A → G.RootSolvable A r) (t : Nat) (A : Fin n → Nat)
    (mass : h*t ≤ totalPebbles A + (h-1)*A r) (pos : 0<h) : G.RootReachableAt A r t := by
  have addTotal (B D : Fin n → Nat) :
      totalPebbles (together B D) = totalPebbles B + totalPebbles D := by
    unfold totalPebbles; induction List.finRange n with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,together] at *; omega
  have pileOne : totalPebbles (pile r 1) = 1 := by
    have aux (xs : List (Fin n)) (nd : xs.Nodup) :
        (xs.map (pile r 1)).sum = if r ∈ xs then 1 else 0 := by
      induction xs with
      | nil => simp
      | cons v vs ih =>
        obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
        by_cases e : v=r <;> by_cases mem : r ∈ vs <;> simp_all [pile,Ne.symm]
    simpa [totalPebbles] using aux (List.finRange n) (List.nodup_finRange n)
  induction t generalizing A with
  | zero => exact ⟨_,.refl _,Nat.zero_le _⟩
  | succ t ih =>
    rw [Nat.mul_succ] at mass
    have choose : ∃ P, (∀ v, P v ≤ A v) ∧ G.RootSolvable P r ∧
        totalPebbles P + (h-1)*P r ≤ h := by
      by_cases has : 1 ≤ A r
      · refine ⟨pile r 1,fun v => by by_cases e : v=r <;> simp [pile,e,has],⟨_,.refl _,by simp [pile]⟩,?_⟩
        simp [pileOne,pile]; omega
      · have z : A r = 0 := by omega
        obtain ⟨P,low,sz⟩ := choosePart A h (by simpa [z] using Nat.le_trans (Nat.le_add_left h (h*t)) mass)
        have zero : P r = 0 := by have := low r; omega
        exact ⟨_,low,one _ (Nat.le_of_eq sz.symm),by simp [sz,zero]⟩
    obtain ⟨P,low,win,cost⟩ := choose
    let R := fun v => A v - P v
    have eq : together P R = A := by funext v; simp only [together,R]; have := low v; omega
    have sz := addTotal P R
    rw [eq] at sz
    have parts : A r = P r + R r := (congrFun eq r).symm
    rw [parts,Nat.mul_add] at mass
    obtain ⟨D,p,d⟩ := supplyAdd (deliverPile win) (deliverPile (ih R (by omega)))
    exact ⟨_,eq ▸ p,by have := d r; simp [together,pile] at this; omega⟩

end GrahamPebbling
