import MMSConjecture.QuadraticCharge

namespace MMSConjecture.QuadraticCharge

private def marks (p v : List Int) (k d : Nat) : Int :=
  sum (choices p v k) (fun s=>(binom s.inside.length d:Int))

private theorem marks_zero (p v : List Int) (k : Nat) :
    marks p v k 0 = (binom (p.length+v.length) k:Int) := by
  have hl := congrArg List.length (choices_weights p v k)
  simp only [List.length_map,sublistsOfLen_length,List.length_append] at hl
  simp only [marks,binom,Int.natCast_one]
  rw [sum_const',hl,Int.mul_one]

private theorem marks_over (p v : List Int) {k d : Nat} (hk : k<d) : marks p v k d=0 := by
  have zero : sum (choices p v k) (fun _=>(0:Int))=0 := by rw [sum_const',Int.mul_zero]
  rw [← zero]; apply congrArg List.sum; apply List.map_congr_left
  intro s hs
  have hl := (choice_info hs).2.1
  rw [binom_gt _ _ (by omega : s.inside.length<d)]; rfl

private theorem marks_step (a : Int) (p v : List Int) (k d : Nat) :
    marks (a::p) v (k+1) (d+1) =
    marks p v k d + marks p v k (d+1) + marks p v (k+1) (d+1) := by
  unfold marks
  simp only [choices,sum,List.map_append,List.map_map,List.sum_append,Function.comp_def,
    Choice.hit,Choice.omit,List.length_cons,binom,Int.natCast_add]
  exact congrArg (fun z=>z+_) (sum_add' (choices p v k) (fun s=>(binom s.inside.length d:Int)) (fun s=>(binom s.inside.length (d+1):Int)))

private theorem marks_formula (p v : List Int) (k d : Nat) :
    marks p v k d = if d≤k then (binom p.length d:Int)*binom (p.length+v.length-d) (k-d) else 0 := by
  induction p generalizing k d with
  | nil =>
    cases d with
    | zero => simp [marks_zero,binom]
    | succ d =>
      have zero : marks [] v k (d+1)=0 := by
        simp only [marks,choices,sum,List.map_map,Function.comp_def,List.length_nil,binom,Int.natCast_zero]
        simpa using sum_const' (sublistsOfLen k v) 0
      simp [zero,binom]
  | cons a p ih =>
    cases d with
    | zero => simp [marks_zero,binom]
    | succ d =>
      cases k with
      | zero => simp [marks_over (a::p) v (show 0<d+1 by omega)]
      | succ k =>
        rw [marks_step,ih,ih,ih]
        simp only [List.length_cons,binom,Int.natCast_add]
        by_cases hd : d≤k
        · rw [ite_eq_left hd,ite_eq_left (show d+1≤k+1 by omega)]
          by_cases he : d=k
          · subst d
            simp [binom,show ¬k+1≤k by omega]
          · have hdk : d+1≤k := by omega
            rw [ite_eq_left hdk]
            have hn : p.length+1+v.length-(d+1)=p.length+v.length-d := by omega
            rw [hn,show k+1-(d+1)=k-d by omega]
            by_cases hl : d<p.length+v.length
            · let N := p.length+v.length-(d+1)
              let K := k-(d+1)
              have hn' : p.length+v.length-d=N+1 := by dsimp [N]; omega
              have hk' : k-d=K+1 := by dsimp [K]; omega
              rw [hn',hk',binom]
              dsimp [N,K]; push_cast; grind only
            · rw [binom_gt _ _ (show p.length<d+1 by omega)]
              simp [hd]
        · simp [hd,show ¬ d+1≤k by omega,show ¬d+1≤k+1 by omega]

/-- Count marked triples in the prefix by first choosing the triple, then the remaining entries. -/
theorem marked_triples (p v : List Int) {k : Nat} (hk : 3≤k) :
    sum (choices p v k) (fun s=>(binom s.inside.length 3:Int)) =
      (binom p.length 3:Int)*binom (p.length+v.length-3) (k-3) := by
  simpa only [marks,ite_eq_left hk] using marks_formula p v k 3

theorem triple_covers_excess (j : Nat) : (j:Int)-2 ≤ (binom j 3:Int) := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : 2≤j
    · have hp := binom_pos j 2 h
      change ((j:Int)+1)-2 ≤ ((binom j 2 + binom j 3:Nat):Int)
      push_cast; omega
    · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide

end MMSConjecture.QuadraticCharge
