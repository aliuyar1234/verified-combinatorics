import GracefulTrees.Pendant
import GracefulTrees.CoreWitnesses

namespace GracefulTrees

/-- Four arms of lengths `a+1,b+1,c+1,d+1`. The first two meet at vertex zero,
the last two at vertex `bridge`. The hubs coincide precisely when `bridge = 0`. -/
structure FourLeafCore where
  bridge : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def FourLeafCore.size (C : FourLeafCore) : Nat := C.bridge + C.a + C.b + C.c + C.d + 4

/-- Number vertices along the bridge, then outwards along each arm in turn. -/
def FourLeafCore.pattern (C : FourLeafCore) (r : Fin (C.size + 1)) : RootedPattern where
  size := C.size
  root := r
  edge := fun i =>
    let firstEnd := C.bridge + C.a + 1
    let secondEnd := firstEnd + C.b + 1
    let thirdEnd := secondEnd + C.c + 1
    let hub : Fin (C.size + 1) := ⟨C.bridge, by simp [size]; omega⟩
    let parent := if i.val = C.bridge ∨ i.val = firstEnd then 0
      else if i.val = secondEnd ∨ i.val = thirdEnd then hub else i.castSucc
    (parent, i.succ)

/-- All vertices except the four outer endpoints. -/
def FourLeafCore.internal (C : FourLeafCore) (r : Fin (C.size + 1)) : Bool :=
  let firstEnd := C.bridge + C.a + 1
  let secondEnd := firstEnd + C.b + 1
  let thirdEnd := secondEnd + C.c + 1
  !(r.val == firstEnd || r.val == secondEnd || r.val == thirdEnd || r.val == C.size)

private def rowIndex (C : FourLeafCore) :=
  (C.b * 3 + C.c) * 3 + C.d

private def coreLabel (C : FourLeafCore) (r v : Fin (C.size + 1)) : Fin (C.size + 1) :=
  let code := (fourLeafWitnessRows C.bridge C.a)[rowIndex C]![r.val]!
  Fin.ofNat (C.size + 1) ((code >>> (4 * v.val)) &&& 15)

private def Valid (C : FourLeafCore) (r : Fin (C.size + 1)) : Prop :=
  let f := coreLabel C r
  let w := fun i => edgeWeight (fun v => (f v).val) ((C.pattern r).edge i)
  ((List.finRange (C.size+1)).map f).Nodup ∧ f r = 0 ∧
    (∀ i, 0 < w i) ∧ ((List.finRange C.size).map w).Nodup

private instance (C : FourLeafCore) (r : Fin (C.size + 1)) : Decidable (Valid C r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem injective_of_nodup {n : Nat} {α : Type} {f : Fin n → α}
    (h : ((List.finRange n).map f).Nodup) (u v : Fin n) (eq : f u = f v) : u = v := by
  have p := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp h)
  have separate (a b : Fin n) (lt : a.val < b.val) : f a ≠ f b := by
    simpa using p a.val b.val (by simp) (by simp) lt
  by_cases same : u.val = v.val
  · exact Fin.ext same
  · by_cases lt : u.val < v.val
    · exact False.elim (separate u v lt eq)
    · exact False.elim (separate v u (by omega) eq.symm)

private def Slice (m : Fin 4) (a b : Fin 3) : Prop :=
  ∀ c d : Fin 3,
    let C : FourLeafCore := ⟨m.val, a.val, b.val, c.val, d.val⟩
    ∀ r, C.internal r = true → Valid C r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ (m : Fin 4) (a b : Fin 3), Slice m a b := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' apply And.intro
  all_goals unfold Slice
  all_goals as_aux_lemma => decide +kernel

/-- For one hub or two hubs joined by at most three edges, with four arms of
one to three edges, attach a path of any length at any internal vertex. -/
theorem graceful_four_leaf_core_extension {n : Nat} {T : FinTree n}
    (C : FourLeafCore) (hm : C.bridge < 4) (ha : C.a < 3) (hb : C.b < 3)
    (hc : C.c < 3) (hd : C.d < 3) (r : Fin (C.size + 1)) (hr : C.internal r = true)
    (k : Nat) (hT : RealizesPattern T ((C.pattern r).addPath k)) : IsGraceful T := by
  have h := table ⟨_, hm⟩ ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩ r hr
  exact graceful_pendant_extension (P := C.pattern r)
    ⟨coreLabel C r, injective_of_nodup h.1, h.2.1, h.2.2.1, injective_of_nodup h.2.2.2⟩ k hT

end GracefulTrees
