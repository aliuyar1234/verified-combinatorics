import GrahamPebbling.Features

namespace GrahamPebbling.FiberBox
open Linear Fiber

structure Raw (m : Nat) where
  feature : Fin m
  price : Nat
  demand : Nat
  deriving DecidableEq

def Raw.short {n m} (fs : Fin m → Fin n → Nat) (C : Fin n → Nat) (t : Raw m) :=
  t.price*(t.demand - score (fs t.feature) C)

structure Rule {m} {G : FinGraph 64} (r : Fin 64) (fs : Fin m → Fin 64 → Nat) where
  source : Fin 64
  raw : List (Raw m)
  valid : ∀ C, ¬G.RootSolvable C r → C source < (raw.map (Raw.short fs C)).sum

def makeRule {m G} (F : Frame G) (s : Fin 64) (x y : Fin 8) (b d : Fin 8 → Nat)
    (paths : ∀ i, Route G s (F.cell i (F.col s)) (d i))
    (win : lemke.RootSolvable b x) (fs : Fin m → Fin 64 → Nat) (ids : Fin 8 → Fin m)
    (eq : ∀ i, fs (ids i) = rowWeights F s y i) : Rule (G := G) (F.cell x y) fs where
  source := s
  raw := ((List.finRange 8).map (fun i => (⟨ids i,2^(d i),8*b i⟩ : Raw m))).filter (fun t => t.demand != 0)
  valid C fail := by
    have nz (ls : List (Raw m)) :
        ((ls.filter fun t => t.demand != 0).map (Raw.short fs C)).sum = (ls.map (Raw.short fs C)).sum := by
      induction ls with
      | nil => rfl
      | cons t ls ih => by_cases e : t.demand=0 <;> simp [e,ih,Raw.short] at *
    rw [nz,List.map_map]
    change C s < totalPebbles (fun i => 2^(d i)*(8*b i-score (fs (ids i)) C))
    simp only [eq,rowScore]
    exact Nat.lt_of_not_ge (fun pay => fail (transfer F x y s b d paths win C pay))

structure Model (G : FinGraph 64) (r : Fin 64) (m : Nat) where
  feats : Fin m → Feature G r
  weights : Nat → BoxProof.Row G r
  rules : Nat → Rule (G := G) r (fun i => (feats i).w)
  cap : Fin 64 → Nat
  capOK : ∀ C, ¬ G.RootSolvable C r → ∀ v, C v ≤ cap v

inductive Tag (m : Nat) where
  | weight (j : Nat)
  | low (j : Fin m)
  | high (j : Fin m)
  | fiber (j den : Nat) (terms : List (Term m))

def rawOf {m} (t : Term m) : Raw m := ⟨t.feature,t.price,t.demand⟩

def line {m G r} (p : Model G r m) (lo hi : Fin m → Nat) : Tag m → Line 64
  | .weight j => ⟨fun v => ((p.weights j).w v : Int),totalPebbles (p.weights j).w⟩
  | .low j => ⟨fun v => -((p.feats j).w v : Int), -(lo j : Int)⟩
  | .high j => ⟨fun v => ((p.feats j).w v : Int), hi j⟩
  | .fiber j d ts => costLine (fun i => (p.feats i).w) (p.rules j).source d ts

def okTag {m G r} (p : Model G r m) (lo hi : Fin m → Nat) : Tag m → Bool
  | .fiber j d ts => decide (ts.map rawOf = (p.rules j).raw) && ts.all (validEnds lo hi d)
  | _ => true

theorem lineOK {m G r} (p : Model G r m) (C : Fin 64 → Nat) (fail : ¬ G.RootSolvable C r)
    {lo hi : Fin m → Nat} (l : ∀ i, lo i ≤ score (p.feats i).w C)
    (h : ∀ i, score (p.feats i).w C ≤ hi i) (t : Tag m) (ok : okTag p lo hi t = true) :
    Holds (line p lo hi t) C := by
  cases t with
  | weight j =>
    simp only [Holds,line]
    rw [dotNat]; exact Int.ofNat_le.mpr ((p.weights j).valid C fail)
  | low j =>
    have eq := dotScale (-1) (fun v => ((p.feats j).w v : Int)) C
    simp only [Int.neg_one_mul,dotNat] at eq
    simp only [Holds,line]; rw [eq]; exact Int.neg_le_neg (Int.ofNat_le.mpr (l j))
  | high j => simp only [Holds,line]; rw [dotNat]; exact Int.ofNat_le.mpr (h j)
  | fiber j d ts =>
    obtain ⟨same,ends⟩ := Bool.and_eq_true_iff.mp ok
    have game := (p.rules j).valid C fail
    rw [← of_decide_eq_true same,List.map_map] at game
    exact costValid _ C _ d ts lo hi l h ends game

def Reject {m G r} (p : Model G r m) (k : Nat) (lo hi : Fin m → Nat) :=
  ∀ C, ¬G.RootSolvable C r → k ≤ totalPebbles C →
    (∀ i, lo i ≤ score (p.feats i).w C) → (∀ i, score (p.feats i).w C ≤ hi i) → False

def upd {m} (l : Fin m → Nat) (i : Fin m) (k : Nat) := fun j => if j=i then k else l j

theorem split {m G r} {p : Model G r m} {k lo hi} (i : Fin m) (v : Nat)
    (a : Reject p k lo (upd hi i v)) (b : Reject p k (upd lo i (v+1)) hi) : Reject p k lo hi := by
  intro C f mass l h; by_cases e : score (p.feats i).w C ≤ v
  · apply a C f mass l; intro j; by_cases q : j=i <;> simp [upd,q,h,e]
  · apply b C f mass _ h; intro j; by_cases q : j=i
    · subst j; simp only [upd,ite_true]; omega
    · simp [upd,q,l]

def check {m G r} (p : Model G r m) (k : Nat) (lo hi : Fin m → Nat)
    (d : Nat) (ts : List (Nat × Tag m)) : Bool :=
  ts.all (fun t => okTag p lo hi t.2) &&
    decide (budget (combine (ts.map fun t => (t.1,line p lo hi t.2))) d p.cap < (d:Int)*k)

theorem leaf {m G r} (p : Model G r m) {k lo hi} (d : Nat) (ts : List (Nat × Tag m))
    (ok : check p k lo hi d ts = true) : Reject p k lo hi := by
  intro C f mass l h
  obtain ⟨tags,cert⟩ := Bool.and_eq_true_iff.mp ok
  apply exclude _ d k C p.cap _ (p.capOK C f) mass (of_decide_eq_true cert)
  apply combineHolds
  intro entry mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact lineOK p C f l h a.2 (List.all_eq_true.mp tags _ ha)

theorem finish {m G r} (p : Model G r m) (k : Nat)
    (proof : Reject p k (fun _ => 0) (fun i => (p.feats i).cap)) :
    ∀ C, k ≤ totalPebbles C → G.RootSolvable C r := by
  intro C h; apply Classical.byContradiction; intro fail
  exact proof C fail h (fun _ => Nat.zero_le _) (fun i => (p.feats i).bounded C fail)

end GrahamPebbling.FiberBox
