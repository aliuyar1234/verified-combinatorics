import GrahamPebbling.Features
import GrahamPebbling.Prism

namespace GrahamPebbling

variable {n : Nat} {G : FinGraph n}

/-- Keep a reserve that needs just one extra pebble at y. A second, disjoint
part of the placement can supply that pebble by any legal moves. -/
theorem finishReserve {r y : Fin n} {P R : Fin n → Nat}
    (finish : G.RootSolvable (together P (pile y 1)) r)
    (get : G.RootSolvable R y) : G.RootSolvable (together P R) r := by
  have keep : Supplies G P P := ⟨_,.refl _,fun _ => Nat.le_refl _⟩
  obtain ⟨D, moves, stock⟩ := supplyTrans (supplyAdd keep (deliverPile get)) (deliverPile finish)
  exact ⟨D,moves,by simpa [pile] using stock r⟩

/-- Every valid weight for the intermediate root applies to the stock outside
the reserve when the final root cannot be reached. -/
theorem reserveWeight {r y : Fin n} {P R : Fin n → Nat} {w : Fin n → Nat}
    (finish : G.RootSolvable (together P (pile y 1)) r) (weight : ValidWeight G y w)
    (fail : ¬ G.RootSolvable (together P R) r) : score w R ≤ totalPebbles w :=
  weight R (fun get => fail (finishReserve finish get))

/-- A rooted bound at y makes the same reserve decisive on any configuration
large enough to pay for it and still have b pebbles left. -/
theorem reserveBound {r y : Fin n} {P C : Fin n → Nat} {b : Nat}
    (finish : G.RootSolvable (together P (pile y 1)) r)
    (bound : ∀ A, b ≤ totalPebbles A → G.RootSolvable A y)
    (stock : ∀ v, P v ≤ C v) (mass : totalPebbles P + b ≤ totalPebbles C) :
    G.RootSolvable C r := by
  let R := fun v => C v-P v
  have eq : together P R = C := by
    funext v; simp only [together,R]; have := stock v; omega
  have size := Fiber.totalAdd P R
  rw [eq] at size
  exact eq ▸ finishReserve finish (bound R (by omega))

end GrahamPebbling
