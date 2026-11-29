import LinearArboricity.Girth

namespace LinearArboricity.Solution
namespace ReserveProof

private def iter {α} (p : α → α) : Nat → α → α
  | 0, v => v
  | t+1, v => p (iter p t v)

private theorem slide {α} (p : α → α) (v) (t) : iter p t (p v) = iter p (t+1) v := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg p ih

private theorem repeatPoint {n} (a : Nat → Fin n) : ∃ s k, 0 < k ∧ a (s+k) = a s := by
  classical
  apply Classical.byContradiction; intro no
  have inj i j (eq : a i = a j) : i = j := by
    by_cases ij : i < j
    · exact False.elim (no ⟨i,j-i,by omega,by simpa [show i+(j-i)=j by omega] using eq.symm⟩)
    by_cases ji : j < i
    · exact False.elim (no ⟨j,i-j,by omega,by simpa [show j+(i-j)=i by omega] using eq⟩)
    omega
  have nd : ((List.finRange (n+1)).map (fun i => a i.val)).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange (n+1)).imp (fun {x y} ne (e : a x.val = a y.val) => ne (Fin.ext (inj _ _ e))))
  have le := List.Nodup.length_le_of_subset nd (l₂ := List.finRange n) (by intro x _; simp)
  simp at le
  omega

private def square {n} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := u ≠ v ∧ (G.adj u v ∨ ∃ w, G.adj u w ∧ G.adj w v)
  symm := by
    rintro u v ⟨ne,h | ⟨w,a,b⟩⟩
    · exact ⟨Ne.symm ne,.inl (G.symm _ _ h)⟩
    · exact ⟨Ne.symm ne,.inr ⟨w,G.symm _ _ b,G.symm _ _ a⟩⟩
  loopless := fun _ h => h.1 rfl

private theorem partialCover {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7) :
    ∃ D : Fin n → Fin n → Prop, (∀ u v, D u v → G.adj u v) ∧
      (∀ u v w, D u v → D u w → v = w) ∧ (∀ u v w, D v u → D w u → v = w) ∧
      ∀ u, (neighbors G u).length = 7 → (∃ v, D u v) ∧ ∃ v, D v u := by
  classical
  obtain ⟨c,left,right⟩ := FactorProof.colorRelation (List.finRange n) (List.finRange n)
    (by simp) (by simp) G.adj (d := 7) (by decide) deg
    (fun u => by obtain ⟨L,le,s⟩ := deg u; exact ⟨L,le,fun v h => s _ (G.symm _ _ h)⟩)
  let D u v := G.adj u v ∧ c u v = 0
  have sat u (l : Fin n → Fin 7) (len : (neighbors G u).length = 7)
      (uniq : ∀ a b, G.adj u a → G.adj u b → l a = l b → a = b) : ∃ v, G.adj u v ∧ l v = 0 := by
    let N := neighbors G u
    have mem v : v ∈ N ↔ G.adj u v := by simp [N,neighbors]
    have nd : N.Nodup := (List.nodup_finRange n).filter _
    have order : (N.map l).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
      intro a b ha hb ne eq; exact ne (uniq _ _ ((mem ..).mp ha) ((mem ..).mp hb) eq)))
    apply Classical.byContradiction; intro no
    have nd' : (0 :: N.map l).Nodup := List.nodup_cons.mpr ⟨by
      intro m; obtain ⟨v,h,e⟩ := List.mem_map.mp m; exact no ⟨v,(mem ..).mp h,e⟩,order⟩
    have := nd'.length_le_of_subset (l₂ := List.finRange 7) (by intro x _; simp)
    simp [N,len] at this
  refine ⟨D,fun _ _ h => h.1,fun u v w h i => left _ _ _ h.1 i.1 (h.2.trans i.2.symm),
    fun u v w h i => right _ _ _ h.1 i.1 (h.2.trans i.2.symm),?_⟩
  intro u len
  obtain ⟨v,adj,col⟩ := sat u (fun v => c v u) len (fun a b ha hb => right _ _ _ (G.symm _ _ ha) (G.symm _ _ hb))
  exact ⟨sat _ _ len (left u),v,G.symm _ _ adj,col⟩

/-- A reserve graph with one or two edges at each covered vertex.
Its possible path centers are pairwise at distance at least three. -/
theorem reserve {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7) (girth : GirthAtLeast G 50) :
    ∃ (F : SimpleGraph n) (root : Fin n → Prop),
      (∀ u v, F.adj u v → G.adj u v) ∧ DegreeAtMost F 2 ∧
      (∀ u, ¬ root u → ∀ v w, F.adj u v → F.adj u w → v = w) ∧
      (∀ u v, root u → root v → u ≠ v → ¬ G.adj u v ∧ ¬ ∃ z, (G.adj u z ∧ ¬ F.adj u z) ∧ (G.adj z v ∧ ¬ F.adj z v)) ∧
      ∀ u, (neighbors G u).length = 7 → ∃ v, F.adj u v := by
  classical
  obtain ⟨D,sub,outOne,inOne,sat⟩ := partialCover G deg
  let key (u : Fin n) := Quot.mk D u
  let Q u v := D u v ∨ D v u
  let A : SimpleGraph n := {
    adj u v := G.adj u v ∧ ¬ Q u v
    symm := fun _ _ h => ⟨G.symm _ _ h.1,fun q => h.2 q.symm⟩
    loopless := fun _ h => G.loopless _ h.1 }
  let active u := ∃ a b, D a u ∧ D u b ∧ a ≠ b
  have mem (K : SimpleGraph n) u v : v ∈ neighbors K u ↔ K.adj u v := by simp [neighbors]
  have nd (K : SimpleGraph n) u : (neighbors K u).Nodup := (List.nodup_finRange n).filter _
  have degree u := (deg u).choose_spec
  have acap : DegreeAtMost A 6 := by
    intro u
    have le := (nd G u).length_le_of_subset (l₂ := (deg u).choose) (fun _ h => (degree u).2 _ ((mem ..).mp h))
    have sz := (degree u).1
    by_cases full : (neighbors G u).length = 7
    · obtain ⟨v,dv⟩ := (sat _ full).1
      exact ⟨(neighbors G u).erase v,by rw [List.length_erase_of_mem ((mem ..).mpr (sub _ _ dv)),full]; decide,
        fun w h => (List.mem_erase_of_ne (fun (e : w = v) => h.2 (.inl (e.symm ▸ dv)))).mpr ((mem ..).mpr h.1)⟩
    · exact ⟨neighbors G u,by omega,fun _ h => (mem ..).mpr h.1⟩
  have five u (au : active u) : (neighbors A u).length ≤ 5 := by
    obtain ⟨a,b,da,db,ne⟩ := au
    have nd' : (a :: b :: neighbors A u).Nodup := List.nodup_cons.mpr
      ⟨by simp [ne,show a ∉ neighbors A u from fun m => ((mem ..).mp m).2 (.inr da)],
       List.nodup_cons.mpr ⟨fun m => ((mem ..).mp m).2 (.inl db),nd _ _⟩⟩
    have le := nd'.length_le_of_subset (l₂ := (deg u).choose) (by
      intro z hz; apply (degree u).2
      rcases List.mem_cons.mp hz with rfl | hz
      · exact G.symm _ _ (sub _ _ da)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact sub _ _ db
      · exact ((mem ..).mp hz).1)
    have := (degree u).1; simp only [List.length_cons] at le; omega
  let conflict : SimpleGraph n := {
    adj u v := active u ∧ active v ∧ (square A).adj u v
    symm := fun _ _ h => ⟨h.2.1,h.1,(square A).symm _ _ h.2.2⟩
    loopless := fun _ h => h.2.2.1 rfl }
  have cap : DegreeAtMost conflict 25 := by
    intro u
    by_cases au : active u
    · let N := neighbors A
      let shell z := if active z then z :: (N z).erase u else (N z).erase u
      have size z (h : A.adj u z) : (shell z).length ≤ 5 := by
        have m : u ∈ N z := (mem ..).mpr (A.symm _ _ h)
        dsimp only [shell]; split <;> rename_i az
        · have hs : (N z).length ≤ 5 := five z az
          rw [List.length_cons,List.length_erase_of_mem m]; omega
        · obtain ⟨L,sz,cov⟩ := acap z
          have le := (nd A z).length_le_of_subset (l₂ := L) (fun _ m => cov _ ((mem ..).mp m))
          rw [List.length_erase_of_mem m]; dsimp only [N]; omega
      have sum (L : List (Fin n)) (sub : ∀ z ∈ L, A.adj u z) : (L.flatMap shell).length ≤ 5*L.length := by
        induction L with
        | nil => simp
        | cons z L ih =>
          have := ih (fun x m => sub _ (by simp [m]))
          have := size z (sub _ (by simp))
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]; omega
      refine ⟨(N u).flatMap shell,?_,?_⟩
      · have := sum (N u) (fun _ h => (mem ..).mp h)
        have lim : (N u).length ≤ 5 := five u au
        omega
      · rintro v ⟨_,av,ne,h | ⟨z,uz,zv⟩⟩
        · exact List.mem_flatMap.mpr ⟨v,(mem ..).mpr h,by simp [shell,av]⟩
        · have m : v ∈ (N z).erase u := (List.mem_erase_of_ne (Ne.symm ne)).mpr ((mem ..).mpr zv)
          exact List.mem_flatMap.mpr ⟨z,(mem ..).mpr uz,by dsimp only [shell]; split <;> simp [m]⟩
    · exact ⟨[],by simp,fun v h => False.elim (au h.1)⟩
  have cap2 : EdgeNeighborhoodAtMost conflict 50 := by
    intro a b _
    obtain ⟨L,sa,ca⟩ := cap a
    obtain ⟨B,sb,cb⟩ := cap b
    exact ⟨L ++ B,by simp; omega,fun v h => List.mem_append.mpr (h.imp (ca v) (cb v))⟩
  obtain ⟨root,live,same,apart,hit⟩ := GirthProof.hitFibers conflict cap2 (by decide) key active
  let stop u := root u ∨ ¬ ∃ v, D v u ∧ ¬ D u v
  let prev u := if ex : ∃ v, D v u ∧ ¬ D u v then ex.choose else u
  have step u (h : ¬ stop u) : D (prev u) u ∧ ¬ D u (prev u) := by
    have ex : ∃ v, D v u ∧ ¬ D u v := Classical.byContradiction (fun no => h (.inr no))
    simpa [prev,ex] using ex.choose_spec
  have terminates u : ∃ t, stop (iter prev t u) := by
    apply Classical.byContradiction; intro never
    let a t := iter prev t u
    have walk t := step (a t) (fun z => never ⟨t,z⟩)
    obtain ⟨s,k,hk,eq⟩ := repeatPoint a
    obtain ⟨k,⟨s,hk,eq⟩,minimal⟩ := minimumWitness id
      (P := fun k => ∃ s, 0 < k ∧ a (s+k) = a s) ⟨k,s,hk,eq⟩
    let w (j : Fin k) := a (s+j.val)
    let nxt (j : Fin k) : Fin k := ⟨(j.val+1)%k,Nat.mod_lt _ hk⟩
    have wd j : D (w (nxt j)) (w j) ∧ ¬ D (w j) (w (nxt j)) := by
      have h : w (nxt j) = a (s+j.val+1) := by
        dsimp [w,nxt]
        by_cases lt : j.val+1 < k
        · rw [Nat.mod_eq_of_lt lt,Nat.add_assoc]
        · rw [show j.val+1=k by omega,Nat.mod_self,Nat.add_zero,show s+j.val+1=s+k by omega,eq]
      rw [h]; exact walk _
    have inj i j (ne : i ≠ j) (e : w i = w j) : False := by
      have order (p q : Fin k) (lt : p.val < q.val) (e : w p = w q) : False := by
        have m := minimal (q.val-p.val) ⟨s+p.val,by omega,by simpa [show s+p.val+(q.val-p.val)=s+q.val by omega] using e.symm⟩
        dsimp at m; omega
      by_cases lt : i.val < j.val
      · exact order _ _ lt e
      · exact order _ _ (by omega) e.symm
    have long : 3 ≤ k := by
      by_cases small : k ≤ 2
      · have e : k = 1 ∨ k = 2 := by omega
        rcases e with rfl | rfl
        · have h := wd 0; exact False.elim (h.2 h.1)
        · have h := wd 0; exact False.elim (h.2 (wd 1).1)
      · omega
    have lower : 50 ≤ k := Nat.le_of_not_gt (fun lt => girth _ lt
      ⟨long,w,inj,fun j => G.symm _ _ (sub _ _ (wd j).1)⟩)
    let zero : Fin k := ⟨0,hk⟩
    have keys (j : Nat) (lt : j < k) : key (w ⟨j,lt⟩) = key (w zero) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        let p : Fin k := ⟨j,by omega⟩
        have e : nxt p = ⟨j+1,lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
        rw [← e]
        exact (Quot.sound (wd p).1).trans (ih p.isLt)
    let on (v : Fin n) := ∃ j, w j = v
    have stable x y (arc : D x y) : on x = on y := by
      apply propext; constructor
      · rintro ⟨j,rfl⟩
        let p : Fin k := ⟨if j.val = 0 then k-1 else j.val-1,by split <;> omega⟩
        have pj : nxt p = j := by
          apply Fin.ext; dsimp [p,nxt]; split <;> rename_i z
          · rw [show k-1+1=k by omega,Nat.mod_self,z]
          · rw [show j.val-1+1=j.val by omega,Nat.mod_eq_of_lt j.isLt]
        exact ⟨p,outOne _ _ _ (pj ▸ (wd p).1) arc⟩
      · rintro ⟨j,rfl⟩
        exact ⟨nxt j,inOne _ _ _ (wd j).1 arc⟩
    let inside : Quot D → Prop := Quot.lift on stable
    obtain ⟨v,rv,kv⟩ := hit (key (w zero)) ((List.finRange k).map w)
      ((List.nodup_finRange k).map _ inj) (by simp; omega) (by
        intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        let p : Fin k := ⟨if j.val = 0 then k-1 else j.val-1,by split <;> omega⟩
        have pj : nxt p = j := by
          apply Fin.ext; dsimp [p,nxt]; split <;> rename_i h
          · rw [show k-1+1=k by omega,Nat.mod_self,h]
          · rw [show j.val-1+1=j.val by omega,Nat.mod_eq_of_lt j.isLt]
        have outgoing : D (w j) (w p) := pj ▸ (wd p).1
        exact ⟨⟨_,_,(wd j).1,outgoing,fun eq => (wd j).2 (eq.symm ▸ outgoing)⟩,keys _ j.isLt⟩)
    have initial : inside (key (w zero)) := ⟨zero,rfl⟩
    obtain ⟨j,rfl⟩ : on v := (show inside (key v) from kv ▸ initial)
    exact never ⟨s+j.val,.inl rv⟩
  let dist u := (minimumWitness id (terminates u)).choose
  have ds u := (minimumWitness id (terminates u)).choose_spec
  have distance u (ns : ¬ stop u) : dist u = dist (prev u) + 1 := by
    have spec : stop (iter prev (dist u) u) := (ds u).1
    have nonzero : dist u ≠ 0 := by intro h; rw [h] at spec; exact ns spec
    have eq : dist u - 1 + 1 = dist u := by omega
    have s₁ : stop (iter prev (dist u-1) (prev u)) := by rw [slide,eq]; exact spec
    have s₂ : stop (iter prev (dist (prev u)+1) u) := by rw [← slide]; exact (ds _).1
    have a : dist (prev u) ≤ dist u-1 := (ds _).2 _ s₁
    have b : dist u ≤ dist (prev u)+1 := (ds _).2 _ s₂
    omega
  let chosen u v := D u v ∧ (D v u ∨ dist u % 2 = 0)
  let F : SimpleGraph n := {
    adj u v := chosen u v ∨ chosen v u
    symm := fun _ _ => Or.symm
    loopless := by intro v h; rcases h with h | h <;> exact G.loopless _ (sub _ _ h.1) }
  have prior u v (arc : D v u) (nonmut : ¬ D u v) (nr : ¬ root u) : dist u = dist v + 1 := by
    have ns : ¬ stop u := by rintro (h | h); exact nr h; exact h ⟨v,arc,nonmut⟩
    have eq := inOne _ _ _ (step _ ns).1 arc
    simpa [eq] using distance _ ns
  have thin : ∀ u, ¬ root u → ∀ v w, F.adj u v → F.adj u w → v = w := by
    intro u nr v w hv hw
    have cross v w (a : chosen u v) (b : chosen w u) : v = w := by
      rcases a.2 with x | x
      · exact inOne _ _ _ x b.1
      rcases b.2 with y | y
      · exact outOne _ _ _ a.1 y
      by_cases reciprocal : D u w
      · exact outOne _ _ _ a.1 reciprocal
      have := prior _ _ b.1 reciprocal nr
      omega
    rcases hv with a | a <;> rcases hw with b | b
    · exact outOne _ _ _ a.1 b.1
    · exact cross _ _ a b
    · exact (cross _ _ b a).symm
    · exact inOne _ _ _ a.1 b.1
  let center u := ∃ v w, F.adj u v ∧ F.adj u w ∧ v ≠ w
  have rooted u (h : center u) : root u := Classical.byContradiction (by
    intro no; obtain ⟨v,w,av,aw,ne⟩ := h; exact ne (thin _ no _ _ av aw))
  refine ⟨F,center,fun u v a => Or.elim a (fun h => sub _ _ h.1) (fun h => G.symm _ _ (sub _ _ h.1)),?_,?_,?_,?_⟩
  · intro u
    let pick (p : Fin n → Prop) := if h : ∃ z, p z then h.choose else u
    refine ⟨[pick (D u),pick (fun z => D z u)],by simp,?_⟩
    rintro v (h | h)
    · have ex : ∃ z, D u z := ⟨_,h.1⟩; simp [pick,ex,outOne _ _ _ ex.choose_spec h.1]
    · have ex : ∃ z, D z u := ⟨_,h.1⟩; simp [pick,ex,inOne _ _ _ ex.choose_spec h.1]
  · intro u no v w av aw
    exact Classical.byContradiction (fun ne => no ⟨v,w,av,aw,ne⟩)
  · intro u v a b ne
    have ru := rooted _ a
    have rv := rooted _ b
    have noQ : ¬ Q u v := by
      rintro (h | h)
      · exact ne (same _ _ ru rv (Quot.sound h))
      · exact ne (same _ _ ru rv (Quot.sound h).symm)
    have cleared p (cp : center p) z (gz : G.adj p z) (nf : ¬ F.adj p z) : A.adj p z := by
      obtain ⟨x,y,hx,hy,xy⟩ := cp
      have restrict w (h : F.adj p w) : Q p w := h.imp And.left And.left
      refine ⟨gz,?_⟩
      intro q
      have find (az : Q p z) (ax : Q p x) (ay : Q p y) : z = x ∨ z = y := by
        rcases az with h | h <;> rcases ax with i | i <;> rcases ay with j | j <;> grind
      rcases find q (restrict _ hx) (restrict _ hy) with rfl | rfl
      · exact nf hx
      · exact nf hy
    refine ⟨fun h => apart _ _ ru rv ⟨live _ ru,live _ rv,ne,.inl ⟨h,noQ⟩⟩,?_⟩
    rintro ⟨z,uz,zv⟩
    exact apart _ _ ru rv ⟨live _ ru,live _ rv,ne,.inr ⟨z,cleared _ a _ uz.1 uz.2,
      A.symm _ _ (cleared _ b _ (G.symm _ _ zv.1) (fun f => zv.2 (F.symm _ _ f)))⟩⟩
  · intro u full
    obtain ⟨⟨v,av⟩,w,wa⟩ := sat _ full
    by_cases even : dist u % 2 = 0
    · exact ⟨v,.inl ⟨av,.inr even⟩⟩
    by_cases reciprocal : D u w
    · exact ⟨w,.inl ⟨reciprocal,.inl wa⟩⟩
    by_cases rooted : root u
    · have z : dist u ≤ 0 := (ds _).2 0 (Or.inl rooted)
      omega
    have := prior _ _ wa reciprocal rooted
    exact ⟨w,.inr ⟨wa,.inr (by omega)⟩⟩

end ReserveProof
end LinearArboricity.Solution
