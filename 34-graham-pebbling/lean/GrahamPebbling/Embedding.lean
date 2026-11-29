import GrahamPebbling.WeightFunction

namespace GrahamPebbling

/-- Replay a factor solution in an injective copy with arbitrary extra stock. -/
theorem liftCopy {n m} {G : FinGraph n} {H : FinGraph m} (f : Fin n → Fin m)
    (inj : ∀ u v, f u = f v → u=v)
    (edges : ∀ u v, G.adj u v = true → H.adj (f u) (f v) = true)
    {A B} (h : G.PebbleReach A B) {C} (low : ∀ v, A v ≤ C (f v)) :
    ∃ D, H.PebbleReach C D ∧ ∀ v, B v ≤ D (f v) := by
  induction h generalizing C with
  | refl => exact ⟨_,.refl _,low⟩
  | @step A B _ act _ ih =>
    obtain ⟨u,v,e,k,hu,hv,oth⟩ := act
    have ne : u ≠ v := by intro q; subst v; simp [G.loopless] at e
    have fn : f u ≠ f v := fun q => ne (inj _ _ q)
    let E := fun w => if w=f u then C w-2 else if w=f v then C w+1 else C w
    have move : H.PebbleStep C E := by
      refine ⟨_,_,edges _ _ e,Nat.le_trans k (low u),by simp [E],by simp [E,Ne.symm fn],?_⟩
      intro w a b; simp [E,a,b]
    have enough (w) : B w ≤ E (f w) := by
      by_cases a : w=u
      · subst w; have h := low u; simp only [E,ite_true,hu]; omega
      · have af : f w ≠ f u := fun q => a (inj _ _ q)
        by_cases b : w=v
        · subst w; simp [E,hv,af,low]
        · have bf : f w ≠ f v := fun q => b (inj _ _ q)
          simpa [E,af,bf,oth _ a b] using low w
    obtain ⟨D,path,done⟩ := ih enough
    exact ⟨D,.step move path,done⟩

theorem copyDelivery {n m} {G : FinGraph n} {H : FinGraph m} (f : Fin n → Fin m)
    (inj : ∀ u v, f u = f v → u=v)
    (edges : ∀ u v, G.adj u v = true → H.adj (f u) (f v) = true)
    {A C r k} (h : G.RootReachableAt A r k) (low : ∀ v, A v ≤ C (f v)) :
    H.RootReachableAt C (f r) k := by
  obtain ⟨_,p,hk⟩ := h
  obtain ⟨_,q,done⟩ := liftCopy f inj edges p low
  exact ⟨_,q,Nat.le_trans hk (done _)⟩

/-- A batch move with pointwise accounting for the unused pebbles. -/
theorem batchAt {m} {H : FinGraph m} {u v : Fin m} (e : H.adj u v = true)
    (C : Fin m → Nat) (k) (h : 2*k ≤ C u) :
    H.PebbleReach C (fun w => if w=u then C w-2*k else if w=v then C w+k else C w) := by
  let R := fun w => C w - pile u (2*k) w
  have a : together (pile u (2*k)) R = C := by
    funext w; by_cases q : w=u <;> simp [together,pile,R,q] <;> omega
  have ne : u ≠ v := by intro q; subst v; simp [H.loopless] at e
  have b : together (pile v k) R = (fun w => if w=u then C w-2*k else if w=v then C w+k else C w) := by
    funext w; by_cases p : w=u <;> by_cases q : w=v <;> simp_all [together,pile,R,Nat.add_comm]
  simpa only [a,b] using liftReach (moveBatch e k) R

/-- Transfer all available pairs across a matching between two layers. -/
theorem collapseMatching {m n} {H : FinGraph m} (f g : Fin n → Fin m)
    (fi : ∀ a b, f a = f b → a=b) (gi : ∀ a b, g a = g b → a=b)
    (dis : ∀ a b, f a ≠ g b) (edges : ∀ i, H.adj (g i) (f i) = true) (C : Fin m → Nat) :
    ∃ D, H.PebbleReach C D ∧ ∀ i, D (f i) = C (f i) + C (g i)/2 := by
  have aux (xs : List (Fin n)) (nd : xs.Nodup) (A : Fin m → Nat) :
      ∃ D, H.PebbleReach A D ∧ ∀ i, D (f i) = A (f i) + (if i ∈ xs then A (g i)/2 else 0) := by
    induction xs generalizing A with
    | nil => exact ⟨_,.refl _,by simp⟩
    | cons j js ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      let E := fun w => if w=g j then A w-2*(A (g j)/2) else if w=f j then A w+A (g j)/2 else A w
      have p : H.PebbleReach A E := batchAt (edges j) A _ (by omega)
      obtain ⟨D,q,hd⟩ := ih tail E
      refine ⟨D,reachTrans p q,?_⟩
      intro i; rw [hd]; by_cases e : i=j
      · subst i; simp [E,fresh,dis]
      · have nf : f i ≠ f j := fun h => e (fi _ _ h)
        have ng : g i ≠ g j := fun h => e (gi _ _ h)
        simp [E,dis,nf,ng,Ne.symm (dis j i),e]
  obtain ⟨D,p,ok⟩ := aux (List.finRange n) (List.nodup_finRange n) C
  exact ⟨D,p,by simpa using ok⟩

/-- A rooted copy of a Class-0 graph gives a uniform core inequality. -/
theorem copyCore {n m} {G : FinGraph n} {H : FinGraph m} (f : Fin n → Fin m)
    (inj : ∀ u v, f u = f v → u=v)
    (edges : ∀ u v, G.adj u v = true → H.adj (f u) (f v) = true)
    (r : Fin n) (vs : List (Fin m))
    (perm : ((List.finRange n).map f).Perm (f r :: vs))
    (bound : ∀ A, vs.length+1 ≤ totalPebbles A → G.RootSolvable A r) :
    ValidWeight H (f r) (flatCore vs) := by
  intro C fail
  rw [flatScore,flatTotal]
  apply Nat.le_of_not_gt; intro big
  have size := (perm.map C).sum_nat
  simp only [List.map_map,List.map_cons,List.sum_cons,Function.comp_def] at size
  have mass : vs.length+1 ≤ totalPebbles (fun u => C (f u)) := by
    unfold totalPebbles; omega
  exact fail (copyDelivery f inj edges (bound _ mass) (fun _ => Nat.le_refl _))

end GrahamPebbling
