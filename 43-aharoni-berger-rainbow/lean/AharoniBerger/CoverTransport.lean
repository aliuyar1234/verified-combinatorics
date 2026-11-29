import AharoniBerger.CoverAnchors

namespace AharoniBerger.CoverAnchors
open CoverCert CoverNormalize CoverOrbit

def initialRows (k m : Nat) (pat : Profile) :=
  (List.ofFn (fun c : Fin k => [(digit pat.1 c,digit pat.2 c)])) ++
  [(List.range m).reverse.map (fun j => (j,j))]

def Proper (k m : Nat) (pat : Profile) (nx ny : Nat) :=
  m ≤ nx ∧ m ≤ ny ∧ (∀ c : Fin k, digit pat.1 c < nx ∧ digit pat.2 c < ny) ∧
  ∀ i j : Fin k, i ≠ j → digit pat.1 i ≠ digit pat.1 j ∧ digit pat.2 i ≠ digit pat.2 j

instance (k m pat nx ny) : Decidable (Proper k m pat nx ny) := by unfold Proper; infer_instance

def Solved (k m w : Nat) (b : Bool) (cat : List Profile) :=
  ∀ pat ∈ cat, ∃ nx ny, Proper k m pat nx ny ∧ Handles (k+1) w b (initialRows k m pat) nx ny

private theorem extendCode {I : Type} (u v : I → Nat) (B : Nat) (bd : ∀ i, v i < B)
    (agree : ∀ i j, u i = u j ↔ v i = v j) :
    ∃ f : Nat → Nat, Function.Injective f ∧ ∀ i, f (u i) = v i := by
  classical
  let f x := if h : ∃ i, u i = x then v h.choose else B+x
  have on i : f (u i) = v i := by
    dsimp [f]
    split
    next h => exact (agree _ _).mp h.choose_spec
    next no => exact False.elim (no ⟨i,rfl⟩)
  refine ⟨f,?_,on⟩
  intro x y eq
  dsimp only [f] at eq
  split at eq <;> split at eq
  next hx hy => exact hx.choose_spec.symm.trans (((agree _ _).mpr eq).trans hy.choose_spec)
  next hx _ => have := bd hx.choose; omega
  next _ hy => have := bd hy.choose; omega
  next => omega

private theorem shore (a : Fin k → Nat) (d : Fin m → Nat) (s : Fin k → Nat)
    (ai : Function.Injective a) (di : Function.Injective d) (si : Function.Injective s)
    (cross : ∀ i j, a i = d j ↔ s i = j.val) (bound : m ≤ B) (sb : ∀ i, s i < B) :
    ∃ f : Nat → Nat, Function.Injective f ∧ (∀ i, f (a i) = s i) ∧ ∀ j, f (d j) = j.val := by
  obtain ⟨f,fi,hf⟩ := extendCode (Sum.elim a d) (Sum.elim s Fin.val) B
    (fun i => by cases i with
                 | inl i => exact sb i
                 | inr j => exact Nat.lt_of_lt_of_le j.isLt bound)
    (fun i j => by
      cases i with
      | inl i =>
        cases j with
        | inl j => exact ⟨fun h => congrArg s (ai h),fun h => congrArg a (si h)⟩
        | inr j => exact cross i j
      | inr i =>
        cases j with
        | inl j => exact ⟨fun h => ((cross j i).mp h.symm).symm,fun h => ((cross j i).mpr h.symm).symm⟩
        | inr j => exact ⟨fun h => congrArg Fin.val (di h),fun h => congrArg d (Fin.ext h)⟩)
  exact ⟨f,fi,fun i => hf (.inl i),fun j => hf (.inr j)⟩

private theorem renamed_eq {g : Fin m → Fin m} (gi : Function.Injective g) (j : Fin m) :
    renamed g x = (g j).val ↔ x = j.val := by
  unfold renamed
  split
  next h => exact ⟨fun eq => congrArg Fin.val (gi (Fin.ext eq)),fun eq => congrArg (fun z => (g z).val) (Fin.ext eq)⟩
  next h =>
    have := (g j).isLt
    have := j.isLt
    omega

private def lift (p : Fin k → Fin k) (c : Nat) := if h : c < k then (p ⟨c,h⟩).val else c

private theorem lift_inj (hi : Function.Injective p) : Function.Injective (lift p) := by
  intro i j eq
  unfold lift at eq
  split at eq <;> split at eq
  next a b => exact congrArg Fin.val (hi (Fin.ext eq))
  next a b => have := (p ⟨i,a⟩).isLt; omega
  next a b => have := (p ⟨j,b⟩).isLt; omega
  next => exact eq

private theorem lift_lt (p : Fin k → Fin k) (h : c < k+1) : lift p c < k+1 := by
  unfold lift
  split
  next h => have := (p ⟨c,h⟩).isLt; omega
  next => exact h

private def recolor (M : Model (k+1) w b) (p : Fin k → Fin k) (hi : Function.Injective p) :
    Model (k+1) w b where
  has c := M.has (lift p c)
  away _ h := M.away _ (lift_lt p h)
  left _ := M.left _
  right _ := M.right _
  disjoint hb c d e ne := M.disjoint hb _ _ e (fun eq => ne (lift_inj hi eq))

private theorem restore (M : Model (k+1) w b) (p : Fin k → Fin k) (hi : Function.Injective p)
    (h : Win (recolor M p hi)) : Win M := by
  have sur (i : Nat) : ∃ j, lift p j = i ∧ (i < k+1 → j < k+1) := by
    by_cases lt : i < k
    · obtain ⟨j,hj⟩ := SixBoard.onto p hi ⟨i,lt⟩
      exact ⟨j,by simp [lift,j.isLt,hj],fun _ => Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
    · exact ⟨i,by simp [lift,lt],id⟩
  obtain ⟨f,hf,hd⟩ := h
  refine ⟨fun i => f (sur i).choose,fun i h => ?_,fun i j hi hj ne => ?_⟩
  · have fact := hf _ ((sur i).choose_spec.2 h)
    change M.has (lift p _) _ at fact
    rwa [(sur i).choose_spec.1] at fact
  · exact hd _ _ ((sur i).choose_spec.2 hi) ((sur j).choose_spec.2 hj)
      (fun eq => ne ((sur i).choose_spec.1.symm.trans ((congrArg (lift p) eq).trans (sur j).choose_spec.1)))

private theorem realize (M : Model (k+1) w b) (A : Anchor k m)
    (ha : ∀ i, M.has i.val (A.a i)) (hd : ∀ j, M.has k (A.d j))
    {g : Fin m → Fin m} (desc : Description A v q) (qi : Function.Injective q) (pi : Function.Injective p)
    (gi : Function.Injective g) (match' : Matches v pat p g) (good : Proper k m pat nx ny) :
    Nonempty (Real (recolor M p pi) (fromRows (initialRows k m pat)) nx ny) := by
  let sh (s : Edge → Nat) (u : Nat → Nat) (xs : List Nat)
      (ai : Function.Injective (fun i => s (A.a i))) (di : Function.Injective (fun j => s (A.d j)))
      (eq : ∀ i j, s (A.a i) = s (A.d (q j)) ↔ digit v (u i.val) = j.val)
      (matched : ∀ i : Fin k, digit v (u (p i).val) = renamed g (digit xs i))
      (si : Function.Injective (fun i : Fin k => digit xs i))
      (B : Nat) (mb : m ≤ B) (bound : ∀ i : Fin k, digit xs i < B) :=
    shore (fun i => s (A.a (p i))) (fun j => s (A.d (q (g j)))) (fun i => digit xs i)
      (ai.comp pi) (di.comp (qi.comp gi)) si (fun i j => by rw [eq,matched,renamed_eq gi]) mb bound
  obtain ⟨l,li,la,ld⟩ := sh Prod.fst id pat.1 A.al A.dl desc.left (fun i => (match' i).1)
    (fun {_ _} eq => Classical.byContradiction fun ne => (good.2.2.2 _ _ ne).1 eq) nx good.1
    (fun i => (good.2.2.1 i).1)
  obtain ⟨r,ri,ra,rd⟩ := sh Prod.snd (k+·) pat.2 A.ar A.dr desc.right (fun i => (match' i).2)
    (fun {_ _} eq => Classical.byContradiction fun ne => (good.2.2.2 _ _ ne).2 eq) ny good.2.1
    (fun i => (good.2.2.1 i).2)
  refine ⟨l,r,li,ri,?_⟩
  intro c e he
  by_cases hc : c < k
  · simp [fromRows,initialRows,List.getElem?_append_left,hc] at he
    subst e
    let i : Fin k := ⟨c,hc⟩
    exact ⟨(good.2.2.1 i).1,(good.2.2.1 i).2,A.a (p i),
      by simpa [recolor,lift,hc,i] using ha (p i),la i,ra i⟩
  · by_cases same : c = k
    · subst c
      simp [fromRows,initialRows] at he
      obtain ⟨j,hj,rfl⟩ := he
      let t : Fin m := ⟨j,hj⟩
      exact ⟨by have := good.1; omega,by have := good.2.1; omega,A.d (q (g t)),
        by simpa [recolor,lift] using hd (q (g t)),ld t,rd t⟩
    · have above : (initialRows k m pat).length ≤ c := by simp [initialRows]; omega
      simp [fromRows,List.getElem?_eq_none above] at he

theorem anchored (M : Model (k+1) w b) (A : Anchor k m)
    (ha : ∀ i, M.has i.val (A.a i)) (hd : ∀ j, M.has k (A.d j))
    (hm : Mode b A) (cl : Classifies cat k m b) (solved : Solved k m w b cat) : Win M := by
  classical
  by_cases h : Strikes A
  · obtain ⟨v,q,qi,desc,pat,hpat,p,g,pi,gi,hm'⟩ := classify A h hm cl
    obtain ⟨nx,ny,good,win⟩ := solved pat hpat
    exact restore M p pi (win _ (Classical.choice (realize M A ha hd desc qi pi gi hm' good)))
  · simp only [Strikes,Classical.not_forall] at h
    obtain ⟨j,hj⟩ := h
    have hj' i : (A.a i).1 ≠ (A.d j).1 ∧ (A.a i).2 ≠ (A.d j).2 :=
      ⟨fun eq => hj ⟨i,Or.inl eq⟩,fun eq => hj ⟨i,Or.inr eq⟩⟩
    refine ⟨fun i => if hi : i < k then A.a ⟨i,hi⟩ else A.d j,?_,?_⟩
    · intro i hi
      dsimp only
      split
      next h => exact ha ⟨i,h⟩
      next h =>
        have eq : i = k := by omega
        simpa only [eq] using hd j
    · intro i t hi ht ne
      dsimp only
      split <;> split
      next a b => exact ⟨fun eq => ne (congrArg Fin.val (A.al eq)),fun eq => ne (congrArg Fin.val (A.ar eq))⟩
      next a _ => exact hj' ⟨i,a⟩
      next _ b => exact ⟨(hj' ⟨t,b⟩).1.symm,(hj' ⟨t,b⟩).2.symm⟩
      next => omega

end AharoniBerger.CoverAnchors
