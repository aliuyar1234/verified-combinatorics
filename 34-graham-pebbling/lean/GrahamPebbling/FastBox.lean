import GrahamPebbling.Packed

namespace GrahamPebbling.FastBox
open Linear FiberBox Packed

/-- Keep the lowest 16 bits in each lane. During expansion a block of
`q` consecutive lanes is moved as a unit. -/
private def laneMask (q : Nat) :=
  (2^(16*q)-1) * ((2^8192-1) / (2^(128*q)-1))

private def expand (bits q : Nat) :=
  (bits ||| (bits <<< (112*q))) &&& laneMask q

/-- Spread 64 unsigned 16-bit entries into 128-bit positional digits.
The proof attached to each cached signature checks the resulting integer. -/
def spread (bits : Nat) :=
  expand (expand (expand (expand (expand (expand bits 32) 16) 8) 4) 2) 1

def weighted {G r} (w : BoxProof.Row (n := 64) G r) : Line 64 :=
  ⟨fun v => (w.w v : Int),totalPebbles w.w⟩

structure Weight (G : FinGraph 64) (r : Fin 64) where
  row : BoxProof.Row G r
  sig : Sig
  ok : Describes sig (weighted row)

def coord {G r} (f : Feature G r) : Line 64 := ⟨fun v => (f.w v : Int),0⟩

structure Book {G r m} (p : Model G r m) where
  weights : Nat → Weight G r
  features : Fin m → Sig
  featureOK : ∀ i, Describes (features i) (coord (p.feats i))

def switch {G r m} {p : Model G r m} (b : Book p) : Model G r m :=
  {p with weights := fun j => (b.weights j).row}

def spikeSig (v : Fin 64) : Sig := ⟨radix ^ v.val,1,0⟩
private theorem spikeOK : ∀ v : Fin 64, Describes (spikeSig v) (⟨spike v,0⟩ : Line 64) := by
  unfold Describes; decide +kernel

def combinedCost {G r m} {p : Model G r m} (b : Book p) (s : Fin 64) (d : Nat) :
    List (Term m) → Sig
  | [] => { (spikeSig s).times d with rhs := -(d:Int) }
  | t::ts => ({ (b.features t.feature).times (t.price*t.slope) with rhs := (t.price*t.intercept : Nat) } : Sig).plus
      (combinedCost b s d ts)

private theorem costOK {G r m} {p : Model G r m} (b : Book p) (s : Fin 64) (d : Nat)
    (ts : List (Term m)) :
    Describes (combinedCost b s d ts) (costLine (fun i => (p.feats i).w) s d ts) := by
  induction ts with
  | nil =>
    have h := timesOK d (spikeOK s)
    exact ⟨h.1,h.2.1,rfl⟩
  | cons t ts ih =>
    apply plusOK _ ih
    have h := timesOK (t.price*t.slope) (b.featureOK t.feature)
    have eq : (termLine (fun i => (p.feats i).w) t).w =
        (scale (t.price*t.slope) (coord (p.feats t.feature))).w := by
      funext v; simp [termLine,scale,coord]
    refine ⟨?_,?_,rfl⟩
    · rw [eq]; exact h.1
    · rw [eq]; exact h.2.1

def code {m G r} {p : Model G r m} (b : Book p) (lo hi : Fin m → Nat) : Tag m → Sig
  | .weight j => (b.weights j).sig
  | .high i => {b.features i with rhs := hi i}
  | .low i => ⟨-(b.features i).value,(b.features i).norm,-(lo i:Int)⟩
  | .fiber j d ts => combinedCost b (p.rules j).source d ts

private theorem codeOK {m G r} {p : Model G r m} (b : Book p) (lo hi : Fin m → Nat) (t : Tag m) :
    Describes (code b lo hi t) (line (switch b) lo hi t) := by
  cases t with
  | weight j => exact (b.weights j).ok
  | high i => exact ⟨(b.featureOK i).1,(b.featureOK i).2.1,rfl⟩
  | low i =>
    obtain ⟨e,h,_⟩ := b.featureOK i
    refine ⟨?_,?_,rfl⟩
    · have sc := digitsScale (-1) (coord (p.feats i)).w (List.finRange 64)
      simpa [code,e,enc,line,switch,coord,Int.neg_one_mul] using sc.symm
    · intro v; have hh := h v
      change -((b.features i).norm:Int) ≤ -((p.feats i).w v:Int) ∧ _ ≤ _
      change -((b.features i).norm:Int) ≤ ((p.feats i).w v:Int) ∧ _ ≤ _ at hh
      simp only [line,code,switch,coord] at *; omega
  | fiber j d ts => exact costOK b _ d ts

def aggregate {m G r} {p : Model G r m} (b : Book p) (lo hi : Fin m → Nat) :
    List (Nat × Tag m) → Sig
  | [] => ⟨0,0,0⟩
  | (k,t)::ts => ((code b lo hi t).times k).plus (aggregate b lo hi ts)

private theorem aggOK {m G r} {p : Model G r m} (b : Book p) (lo hi : Fin m → Nat)
    (ts : List (Nat × Tag m)) : Describes (aggregate b lo hi ts)
      (combine (ts.map fun t => (t.1,line (switch b) lo hi t.2))) := by
  induction ts with
  | nil =>
    have e := digitsScale 0 (fun _ : Fin 64 => (0:Int)) (List.finRange 64)
    simp only [Int.zero_mul] at e
    exact ⟨e.symm,by simp [aggregate,zero,combine],rfl⟩
  | cons t ts ih => exact plusOK (timesOK t.1 (codeOK b lo hi t.2)) ih

def fast {m G r} {p : Model G r m} (b : Book p) (k : Nat) (lo hi : Fin m → Nat)
    (d : Nat) (ts : List (Nat × Tag m)) : Bool :=
  let sig := aggregate b lo hi ts
  ts.all (fun t => okTag p lo hi t.2) && decide
    (2*(sig.norm:Int) < radix ∧ fastBudget d sig p.cap (enc (fun _ : Fin 64 => 1)) < (d:Int)*k)

theorem leaf {m G r} {p : Model G r m} (b : Book p) {k lo hi} (d : Nat) (ts : List (Nat × Tag m))
    (ok : fast b k lo hi d ts = true) : Reject p k lo hi := by
  apply FiberBox.leaf (switch b) d ts
  obtain ⟨tags,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,cert⟩ := of_decide_eq_true h
  apply Bool.and_eq_true_iff.mpr; refine ⟨tags,decide_eq_true ?_⟩
  rw [budgetOK d (aggOK b lo hi ts) p.cap small rfl] at cert
  exact cert

end GrahamPebbling.FastBox
