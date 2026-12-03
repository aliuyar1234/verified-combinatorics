import Tihany.CliqueExchange

namespace Tihany.Solution

variable {n s k : Nat} {G : FinGraph n}

/-- A finite walk inside the set P, with specified ends. -/
inductive InsideWalk (G : FinGraph n) (P : Fin n → Prop) (x : Fin n) : Fin n → Prop
  | start : P x → InsideWalk G P x x
  | step {y z} : InsideWalk G P x y → G.adj y z = true → P z → InsideWalk G P x z

/-- Some two common neighbors of any two prescribed colors are joined by
    a bichromatic walk outside the deleted set, even without uniqueness. -/
theorem kempe_common_neighbors (f : Fin s → Fin n) (hchi : G.ChromaticAtLeast (s+k+1))
    (c : Fin n → Fin (k+1))
    (proper : ∀ x y, ¬InImage f x → ¬InImage f y → G.adj x y = true → c x ≠ c y)
    (a b : Fin (k+1)) (ab : a≠b) :
    ∃ x y, (∀ i, G.adj x (f i) = true) ∧ (∀ i, G.adj y (f i) = true) ∧
      c x=a ∧ c y=b ∧ InsideWalk G (fun z => ¬InImage f z ∧ (c z=a ∨ c z=b)) x y := by
  classical
  let common (z : Fin n) := ∀ i, G.adj z (f i) = true
  let P (z : Fin n) := ¬InImage f z ∧ (c z=a ∨ c z=b)
  let R (z : Fin n) := ∃ x, common x ∧ c x=a ∧ InsideWalk G P x z
  have outside (z) (hz : common z) : ¬InImage f z := by
    rintro ⟨i,eq⟩
    have e := hz i
    simp [eq,G.loopless] at e
  have advance (x y) (hx : R x) (e : G.adj x y = true) (hy : P y) : R y := by
    obtain ⟨r,hr,cr,w⟩ := hx
    exact ⟨r,hr,cr,w.step e hy⟩
  let swap (v : Fin (k+1)) := if v=a then b else if v=b then a else v
  have inverse (v) : swap (swap v) = v := by
    by_cases va : v=a <;> by_cases vb : v=b <;> simp_all [swap,Ne.symm ab]
  let newCol (z) := if R z then swap (c z) else c z
  have across (x y) (ox : ¬InImage f x) (oy : ¬InImage f y) (e : G.adj x y = true)
      (rx : R x) (ry : ¬R y) : swap (c x) ≠ c y := by
    have ne := proper x y ox oy e
    intro eq
    by_cases ca : c x=a
    · exact ry (advance x y rx e ⟨oy,Or.inr (by simpa [swap,ca] using eq.symm)⟩)
    by_cases cb : c x=b
    · exact ry (advance x y rx e ⟨oy,Or.inl (by simpa [swap,cb,Ne.symm ab] using eq.symm)⟩)
    exact ne (by simpa [swap,ca,cb] using eq)
  have valid (x y) (ox : ¬InImage f x) (oy : ¬InImage f y) (e : G.adj x y = true) :
      newCol x ≠ newCol y := by
    by_cases rx : R x <;> by_cases ry : R y <;> simp only [newCol,rx,ry,ite_true,ite_false]
    · intro eq
      exact proper x y ox oy e ((inverse _).symm.trans ((congrArg swap eq).trans (inverse _)))
    · exact across x y ox oy e rx ry
    · exact Ne.symm (across y x oy ox (G.symm _ _ ▸ e) ry rx)
    · exact proper x y ox oy e
  obtain ⟨y,col,hy⟩ := common_neighbor_each_color f hchi newCol valid a
  by_cases reach : R y
  · obtain ⟨x,hx,cx,w⟩ := reach
    have eq : swap (c y)=a := by simpa [newCol,show R y from ⟨x,hx,cx,w⟩] using col
    have cy : c y=b := (inverse _).symm.trans ((congrArg swap eq).trans (by simp [swap]))
    exact ⟨x,y,hx,hy,cx,cy,w⟩
  · have cy : c y=a := by simpa [newCol,reach] using col
    exact False.elim (reach ⟨y,hy,cy,.start ⟨outside y hy,Or.inl cy⟩⟩)

end Tihany.Solution
