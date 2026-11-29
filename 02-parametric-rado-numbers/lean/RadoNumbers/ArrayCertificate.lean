import RadoNumbers.FiniteCertificate

namespace RadoNumbers.Certificate

/-- Apply a forcing graph to an arbitrary array of vertex values. The abstract
refutation can be replayed once by `rado_refute_coloring`. The array and the
three arithmetic hypotheses can vary with parameters. Distinct labels may
evaluate to the same natural number. -/
theorem upper_of_array_certificate {a b c n : Nat} (vals : Array Nat)
    (edge : Nat → Nat → Nat → Prop)
    (forces : ∀ color : Nat → Fin 3,
      ∃ i j k, edge i j k ∧ color i = color j ∧ color j = color k)
    (indices : ∀ i j k, edge i j k → i < vals.size ∧ j < vals.size ∧ k < vals.size)
    (range : ∀ i : Fin vals.size, 1 ≤ vals[i] ∧ vals[i] ≤ n)
    (equation : ∀ i j k : Fin vals.size,
      edge i j k → a*vals[i]+b*vals[j] = c*vals[k]) : RadoUpperBound3 a b c n := by
  intro col
  let get (i : Nat) := vals[i]?.getD 0
  obtain ⟨i,j,k,he,hxy,hyz⟩ := forces (fun i => col (get i))
  obtain ⟨hi,hj,hk⟩ := indices i j k he
  have bounds (x : Nat) (hx : x < vals.size) : 1 ≤ get x ∧ get x ≤ n := by
    simpa [get,hx] using range ⟨x,hx⟩
  have ident : a*get i+b*get j = c*get k := by
    simpa [get,hi,hj,hk] using equation ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ he
  exact ⟨_,_,_,(bounds i hi).1,(bounds i hi).2,(bounds j hj).1,(bounds j hj).2,
    (bounds k hk).1,(bounds k hk).2,ident,hxy,hyz⟩

end RadoNumbers.Certificate
