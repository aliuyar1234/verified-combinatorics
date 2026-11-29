import GrahamPebbling.Obstruction

namespace GrahamPebbling

private theorem mapReach {n} {G : FinGraph n} (f : Fin n → Fin n)
    (inv : ∀ u, f (f u) = u) (edge : ∀ u v, G.adj u v = true → G.adj (f u) (f v) = true)
    {C D} (p : G.PebbleReach C D) :
    G.PebbleReach (fun v => C (f v)) (fun v => D (f v)) := by
  induction p with
  | refl => exact .refl _
  | step h _ ih =>
    apply FinGraph.PebbleReach.step _ ih
    obtain ⟨u,v,e,ku,du,dv,other⟩ := h
    refine ⟨f u,f v,edge _ _ e,?_,?_,?_,?_⟩
    · simpa [inv] using ku
    · simpa [inv] using du
    · simpa [inv] using dv
    · intro w a b; apply other
      · intro h; exact a (by rw [← h,inv])
      · intro h; exact b (by rw [← h,inv])

def swapSquare (x : Fin 64) : Fin 64 := ⟨8*(x.val%8)+x.val/8,by omega⟩

private theorem invSwap : ∀ x, swapSquare (swapSquare x) = x := by decide

private theorem swapEdges : ∀ u v, (lemke.cartesianProd lemke).adj u v = true →
    (lemke.cartesianProd lemke).adj (swapSquare u) (swapSquare v) = true := by
  set_option maxRecDepth 4096 in decide

abbrev SquareBoundAt (r : Fin 64) (k : Nat) :=
  ∀ C, k ≤ totalPebbles C → (lemke.cartesianProd lemke).RootSolvable C r

private theorem relabel {r : Fin 64} {k : Nat} (f : Fin 64 → Fin 64)
    (inv : ∀ u, f (f u) = u)
    (edge : ∀ u v, (lemke.cartesianProd lemke).adj u v = true →
      (lemke.cartesianProd lemke).adj (f u) (f v) = true)
    (perm : ((List.finRange 64).map f).Perm (List.finRange 64))
    (bound : SquareBoundAt r k) : SquareBoundAt (f r) k := by
  intro C mass
  have size : totalPebbles (fun v => C (f v)) = totalPebbles C := by
    simpa [totalPebbles,List.map_map,Function.comp_def] using (perm.map C).sum_nat
  obtain ⟨D,path,h⟩ := bound (fun v => C (f v)) (size.symm ▸ mass : k ≤ totalPebbles (fun v => C (f v)))
  have move := mapReach f inv edge path
  simp only [inv] at move
  exact ⟨_,move,by simpa only [inv] using h⟩

theorem transposeRootBound {r : Fin 64} {k : Nat}
    (bound : SquareBoundAt r k) : SquareBoundAt (swapSquare r) k :=
  relabel swapSquare invSwap swapEdges (by set_option maxRecDepth 4096 in decide) bound

/-- Exchange one of the two other twins with published vertex 4 in the column coordinate. -/
def swapTwinCol (last : Bool) (v : Fin 64) : Fin 64 :=
  let j := v.val % 8
  let t := if last then 7 else 5
  ⟨(8*(v.val/8) + (if j=3 then t else if j=t then 3 else j)) % 64, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem twinColRootBound (t : Bool) {r k} (b : SquareBoundAt r k) :
    SquareBoundAt (swapTwinCol t r) k := by
  apply relabel _ _ _ _ b
  · cases t <;> decide
  · cases t <;> decide
  · cases t <;> decide

def orbitRepresentatives : List (Fin 64) :=
  [0,1,2,3,4,6,9,10,11,12,14,18,19,20,22,27,28,30,36,38,54]

private def twin (j : Nat) (r : Fin 64) :=
  if j=5 then swapTwinCol false r else if j=7 then swapTwinCol true r else r

private theorem twinBound (j : Nat) {r k} (b : SquareBoundAt r k) :
    SquareBoundAt (twin j r) k := by
  unfold twin; split
  · exact twinColRootBound _ b
  · split
    · exact twinColRootBound _ b
    · exact b

private def canonical (r : Fin 64) :=
  let c := swapSquare (twin (r.val%8) r)
  let d := twin (c.val%8) c
  if d.val/8 ≤ d.val%8 then d else swapSquare d

/-- Bounds on the 21 representatives suffice for all 64 labelled roots. -/
theorem squareBoundOfRepresentatives {k}
    (h : ∀ r ∈ orbitRepresentatives, SquareBoundAt r k) :
    (lemke.cartesianProd lemke).PebblingLe k := by
  intro C r mass
  let c := swapSquare (twin (r.val%8) r)
  let d := twin (c.val%8) c
  have mem : ∀ v, canonical v ∈ orbitRepresentatives := by decide
  have b := h _ (mem r)
  have bd : SquareBoundAt d k := by
    change SquareBoundAt (if d.val/8 ≤ d.val%8 then d else swapSquare d) k at b
    split at b
    · exact b
    · simpa only [invSwap] using transposeRootBound b
  have tinv : ∀ (i : Fin 8) (v : Fin 64), twin i.val (twin i.val v) = v := by
    set_option maxRecDepth 4096 in decide
  have bc := twinBound (c.val%8) bd
  change SquareBoundAt (twin (c.val%8) (twin (c.val%8) c)) k at bc
  rw [tinv (⟨c.val%8,by omega⟩ : Fin 8)] at bc
  have ba := transposeRootBound bc
  change SquareBoundAt (swapSquare (swapSquare (twin (r.val%8) r))) k at ba
  rw [invSwap] at ba
  have br := twinBound (r.val%8) ba
  rw [tinv (⟨r.val%8,by omega⟩ : Fin 8)] at br
  exact br C mass

end GrahamPebbling
