import TreePacking.Catalog

namespace TreePacking.Catalog

/-- An undirected adjacency mask with one sixteen-bit row per vertex. -/
def bitEdge (mask a b : Nat) : Bool := mask.testBit (16 * min a b + max a b)

private theorem bitSymm (m a b) : bitEdge m a b = bitEdge m b a := by
  simp [bitEdge, Nat.min_comm a b, Nat.max_comm a b]

def digit (code i : Nat) := (code >>> (4*i)) % 16

abbrev Family (N : Nat) := (i : Fin N) → FinGraph (i.val+1)

structure Layout {N} (T : Family N) (sizes : List Nat) (m mask : Nat) where
  f : (i : Fin N) → Fin (i.val+1) → Nat
  bound : ∀ i, i.val+1 ∈ sizes → ∀ u, f i u < m
  inj : ∀ i, i.val+1 ∈ sizes → ∀ u v, f i u = f i v → u = v
  edge : ∀ i, i.val+1 ∈ sizes → ∀ u v, (T i).adj u v = true → bitEdge mask (f i u) (f i v) = true
  sep : ∀ i j, i.val+1 ∈ sizes → j.val+1 ∈ sizes → i ≠ j →
    ∀ u v x y, (T i).adj u v = true → (T j).adj x y = true →
    f i u = f j x → f i v ≠ f j y

def empty {N} (T : Family N) (m mask) : Layout T [] m mask where
  f := fun _ _ => 0
  bound := by simp
  inj := by simp
  edge := by simp
  sep := by simp

abbrev GoodMap (k m : Nat) (f : Nat → Nat) :=
  (∀ x : Fin k, f x < m) ∧ (∀ x y : Fin k, f x = f y → x = y)

abbrev InColor (k src dest color : Nat) (value : Bool) (f : Nat → Nat) :=
  ∀ x y : Fin k, bitEdge src x y = true →
    bitEdge dest (f x) (f y) = true ∧ bitEdge color (f x) (f y) = value

theorem singletonLayout {N k mask m} {T : Family N} {p : Nat}
    (copy : ∀ (i : Fin N) (_ : i.val+1 = k), Nonempty (Copy (T i) (bitEdge p)))
    (f : Nat → Nat) (hf : GoodMap k m f)
    (edges : ∀ u v : Fin k, bitEdge p u v = true → bitEdge mask (f u) (f v) = true) :
    Nonempty (Layout T [k] m mask) := by
  classical
  let label (i : Fin N) (u : Fin (i.val+1)) : Nat :=
    if hi : i.val+1 = k then ((Classical.choice (copy i hi)).label u).val else 0
  have lab (i : Fin N) (hi : i.val+1 = k) (u) : label i u = ((Classical.choice (copy i hi)).label u).val := by
    simp [label,hi]
  refine ⟨{ f := fun i u => f (label i u), bound := ?_, inj := ?_, edge := ?_, sep := ?_ }⟩
  · intro i h u; simp at h; rw [lab i h u]; exact hf.1 ((Classical.choice (copy i h)).label u |>.cast h)
  · intro i h u v he; simp at h; simp only [lab i h] at he
    have eq := hf.2 (((Classical.choice (copy i h)).label u).cast h) (((Classical.choice (copy i h)).label v).cast h) he
    exact (Classical.choice (copy i h)).inj _ _ (Fin.ext (congrArg (fun a : Fin k => a.val) eq))
  · intro i h u v he; simp at h; simp only [lab i h]
    exact edges (((Classical.choice (copy i h)).label u).cast h) (((Classical.choice (copy i h)).label v).cast h)
      ((Classical.choice (copy i h)).edge _ _ he)
  · intro i j hi hj ne; simp at hi hj; exact False.elim (ne (Fin.ext (by omega)))

theorem combine {N a b ma mb ha hb m h color} {T : Family N}
    (A : Layout T a ma ha) (B : Layout T b mb hb)
    (f g : Nat → Nat) (hf : GoodMap ma m f) (hg : GoodMap mb m g)
    (red : InColor ma ha h color true f) (blue : InColor mb hb h color false g) :
    Nonempty (Layout T (a ++ b) m h) := by
  classical
  let takeA (i : Fin N) := i.val+1 ∈ a
  let label (i : Fin N) (u : Fin (i.val+1)) := if takeA i then f (A.f i u) else g (B.f i u)
  have right (i : Fin N) (hi : i.val+1 ∈ a ++ b) (hn : ¬takeA i) : i.val+1 ∈ b :=
    (List.mem_append.mp hi).resolve_left hn
  let leftV i (hi : takeA i) u : Fin ma := ⟨A.f i u,A.bound i hi u⟩
  let rightV i (hi : i.val+1 ∈ b) u : Fin mb := ⟨B.f i u,B.bound i hi u⟩
  refine ⟨{f := label, bound := ?_, inj := ?_, edge := ?_, sep := ?_}⟩
  · intro i hi u; by_cases ha' : takeA i
    · simp only [label,ha',ite_true]; exact hf.1 (leftV i ha' u)
    · simp only [label,ha',ite_false]; exact hg.1 (rightV i (right i hi ha') u)
  · intro i hi u v eq; by_cases ha' : takeA i
    · simp only [label,ha',ite_true] at eq
      exact A.inj i ha' _ _ (congrArg Fin.val (hf.2 (leftV i ha' u) (leftV i ha' v) eq))
    · simp only [label,ha',ite_false] at eq
      have hb' := right i hi ha'
      exact B.inj i hb' _ _ (congrArg Fin.val (hg.2 (rightV i hb' u) (rightV i hb' v) eq))
  · intro i hi u v e; by_cases ha' : takeA i
    · simp only [label,ha',ite_true]; exact (red (leftV i ha' u) (leftV i ha' v) (A.edge _ ha' _ _ e)).1
    · simp only [label,ha',ite_false]; have hb' := right i hi ha'
      exact (blue (rightV i hb' u) (rightV i hb' v) (B.edge _ hb' _ _ e)).1
  · intro i j hi hj ne u v x y e d ex ey
    by_cases ai : takeA i <;> by_cases aj : takeA j <;> simp only [label,ai,aj,ite_true,ite_false] at ex ey
    · exact A.sep i j ai aj ne u v x y e d
        (congrArg Fin.val (hf.2 (leftV i ai u) (leftV j aj x) ex))
        (congrArg Fin.val (hf.2 (leftV i ai v) (leftV j aj y) ey))
    · have bj := right j hj aj
      have r := (red (leftV i ai u) (leftV i ai v) (A.edge i ai u v e)).2
      have s := (blue (rightV j bj x) (rightV j bj y) (B.edge j bj x y d)).2
      change bitEdge color (f (A.f i u)) (f (A.f i v)) = true at r
      rw [ex,ey,s] at r; contradiction
    · have bi := right i hi ai
      have r := (red (leftV j aj x) (leftV j aj y) (A.edge j aj x y d)).2
      have s := (blue (rightV i bi u) (rightV i bi v) (B.edge i bi u v e)).2
      change bitEdge color (g (B.f i u)) (g (B.f i v)) = false at s
      rw [ex,ey,r] at s; contradiction
    · have bi := right i hi ai
      have bj := right j hj aj
      exact B.sep i j bi bj ne u v x y e d
        (congrArg Fin.val (hg.2 (rightV i bi u) (rightV j bj x) ex))
        (congrArg Fin.val (hg.2 (rightV i bi v) (rightV j bj y) ey))

theorem finish {n mask sizes} {T : Family n} (L : Layout T sizes n mask)
    (all : ∀ i : Fin n, i.val+1 ∈ sizes) : PacksIntoKn T := by
  refine ⟨fun i u => ⟨L.f i u,L.bound i (all i) u⟩, fun i u v eq => L.inj i (all i) u v (congrArg Fin.val eq), ?_⟩
  intro i j u v x y ne e d collision
  rcases collision with ⟨ex,ey⟩ | ⟨ex,ey⟩
  · exact L.sep i j (all i) (all j) ne u v x y e d (congrArg Fin.val ex) (congrArg Fin.val ey)
  · exact L.sep i j (all i) (all j) ne u v y x e (by rwa [(T j).symm]) (congrArg Fin.val ex) (congrArg Fin.val ey)

end TreePacking.Catalog
