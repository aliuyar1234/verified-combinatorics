import LinearArboricity.Reserve

namespace LinearArboricity.Solution
open GirthProof

private theorem noTriangle {n} {G : SimpleGraph n} (girth : GirthAtLeast G 50) {u v z}
    (a : G.adj u v) (b : G.adj v z) (c : G.adj z u) : False := by
  let w : Fin 3 → Fin n | 0 => u | 1 => v | 2 => z
  have uv : u ≠ v := fun e => G.loopless _ (e ▸ a)
  have vz : v ≠ z := fun e => G.loopless _ (e ▸ b)
  have zu : z ≠ u := fun e => G.loopless _ (e ▸ c)
  apply girth 3 (by decide)
  refine ⟨by decide,w,?_,?_⟩
  · intro i j ne
    match i,j with
    | 0,0 | 1,1 | 2,2 => exact False.elim (ne rfl)
    | 0,1 => exact uv
    | 1,2 => exact vz
    | 2,0 => exact zu
    | 1,0 => exact Ne.symm uv
    | 2,1 => exact Ne.symm vz
    | 0,2 => exact Ne.symm zu
  · intro i
    match i with | 0 => exact a | 1 => exact b | 2 => exact c

private theorem cleanEdges {n k} {G : SimpleGraph n} (root : Fin n → Prop)
    (apart : ∀ u v, root u → root v → u ≠ v → ¬ G.adj u v ∧ ¬ ∃ z, G.adj u z ∧ G.adj z v)
    (long : 50 ≤ k) (w : Fin k → Fin n) (inj : ∀ i j, i ≠ j → w i ≠ w j)
    (adj : ∀ i, G.adj (w i) (w (succIndex i))) :
    ∃ J : List (Fin k), J.Nodup ∧ 13 ≤ J.length ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → i ≠ succIndex j ∧ succIndex i ≠ j ∧ succIndex i ≠ succIndex j) ∧
      ∀ i ∈ J, ¬ root (w i) ∧ ¬ root (w (succIndex i)) := by
  classical
  have chunk (start : Nat) (fit : start+3 < k) : ∃ i, start ≤ i.val ∧ i.val < start+3 ∧
      ¬ root (w i) ∧ ¬ root (w (succIndex i)) := by
    let ix (a : Fin 4) : Fin k := ⟨start+a.val,by have := a.isLt; omega⟩
    have ed (a b : Fin 4) (ab : a.val+1 = b.val) : succIndex (ix a) = ix b := by
      apply Fin.ext
      have eq : (ix a).val+1 = (ix b).val := by dsimp [ix]; omega
      simp only [succIndex,eq,Nat.mod_eq_of_lt (ix b).isLt]
    have near (a b : Fin 4) (ab : a.val+1 = b.val) : G.adj (w (ix a)) (w (ix b)) := ed a b ab ▸ adj (ix a)
    have ne (a b : Fin 4) (ab : a ≠ b) : w (ix a) ≠ w (ix b) := inj _ _ (fun eq => ab
      (Fin.ext (by have h := congrArg Fin.val eq; dsimp [ix] at h; omega)))
    have pick (a b : Fin 4) (ab : a.val+1 = b.val) (na : ¬ root (w (ix a))) (nb : ¬ root (w (ix b))) :=
      And.intro na (show ¬ root (w (succIndex (ix a))) by rw [ed a b ab]; exact nb)
    by_cases r : root (w (ix 1))
    · have h₂ : ¬ root (w (ix 2)) := fun h => (apart _ _ r h (ne _ _ (by decide))).1 (near 1 2 (by decide))
      have h₃ : ¬ root (w (ix 3)) := fun h => (apart _ _ r h (ne _ _ (by decide))).2
        ⟨_,near 1 2 (by decide),near 2 3 (by decide)⟩
      exact ⟨ix 2,by dsimp [ix]; omega,by dsimp [ix]; omega,pick 2 3 (by decide) h₂ h₃⟩
    by_cases r₂ : root (w (ix 2))
    · have h₀ : ¬ root (w (ix 0)) := fun h => (apart _ _ h r₂ (ne _ _ (by decide))).2
        ⟨_,near 0 1 (by decide),near 1 2 (by decide)⟩
      exact ⟨ix 0,by dsimp [ix]; omega,by dsimp [ix]; omega,pick 0 1 (by decide) h₀ r⟩
    · exact ⟨ix 1,by dsimp [ix]; omega,by dsimp [ix]; omega,pick 1 2 (by decide) r r₂⟩
  let last : Fin k := ⟨k-1,by omega⟩
  let pen : Fin k := ⟨k-2,by omega⟩
  let first : Fin k := ⟨0,by omega⟩
  let second : Fin k := ⟨1,by omega⟩
  have pl : succIndex pen = last := Fin.ext (by dsimp [succIndex,pen,last]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have lf : succIndex last = first := Fin.ext (by dsimp [succIndex,last,first]; rw [show k-1+1=k by omega,Nat.mod_self])
  have fs : succIndex first = second := Fin.ext (Nat.mod_eq_of_lt (show 1 < k by omega))
  obtain ⟨extra,start,bound,good,clear⟩ : ∃ extra : Fin k, ∃ start : Nat,
      start+48 ≤ k ∧ (¬ root (w extra) ∧ ¬ root (w (succIndex extra))) ∧
      ∀ t : Fin k, start ≤ t.val → t.val < start+48 → t ≠ extra ∧ t ≠ succIndex extra := by
    by_cases r : root (w last)
    · have a : ¬ root (w first) := fun h => (apart _ _ r h (inj _ _ (by intro e; have := congrArg Fin.val e; dsimp [last,first] at this; omega))).1 (lf ▸ adj last)
      have b : ¬ root (w second) := fun h => (apart _ _ r h (inj _ _ (by intro e; have := congrArg Fin.val e; dsimp [last,second] at this; omega))).2
        ⟨_,lf ▸ adj last,fs ▸ adj first⟩
      refine ⟨first,2,by omega,⟨a,fs ▸ b⟩,?_⟩
      intro t lo hi; rw [fs]; dsimp [first,second]; constructor <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega
    by_cases r' : root (w first)
    · have a : ¬ root (w pen) := fun h => (apart _ _ h r' (inj _ _ (by intro e; have := congrArg Fin.val e; dsimp [pen,first] at this; omega))).2
        ⟨_,pl ▸ adj pen,lf ▸ adj last⟩
      refine ⟨pen,0,by omega,⟨a,pl ▸ r⟩,?_⟩
      intro t lo hi; rw [pl]; dsimp [pen,last]; constructor <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega
    · refine ⟨last,1,by omega,⟨r,lf ▸ r'⟩,?_⟩
      intro t lo hi; rw [lf]; dsimp [last,first]; constructor <;> intro e <;> have := congrArg Fin.val e <;> simp at this <;> omega
  let choice (j : Fin 12) := chunk (start+4*j.val) (by have := j.isLt; omega)
  let f j := (choice j).choose
  have ranges (j : Fin 12) : start+4*j.val ≤ (f j).val ∧ (f j).val < start+4*j.val+3 :=
    ⟨(choice j).choose_spec.1,(choice j).choose_spec.2.1⟩
  have up j : (succIndex (f j)).val = (f j).val + 1 := by
    have := ranges j; have := j.isLt; exact Nat.mod_eq_of_lt (by omega)
  have away j : (f j ≠ extra ∧ f j ≠ succIndex extra) ∧
      (succIndex (f j) ≠ extra ∧ succIndex (f j) ≠ succIndex extra) := by
    have := ranges j; have := j.isLt; have := up j
    exact ⟨clear _ (by omega) (by omega),clear _ (by omega) (by omega)⟩
  let L := (List.finRange 12).map f
  have nd : L.Nodup := (List.nodup_finRange 12).map f (by
    intro a b ne eq
    have := ranges a; have := ranges b; have := congrArg Fin.val eq; exact ne (Fin.ext (by omega)))
  have ex : extra ∉ L := by intro m; obtain ⟨j,_,e⟩ := List.mem_map.mp m; exact (away j).1.1 e
  refine ⟨extra :: L,List.nodup_cons.mpr ⟨ex,nd⟩,by simp [L],?_,?_⟩
  · intro i hi t ht ne
    rcases List.mem_cons.mp hi with ei | mi <;> rcases List.mem_cons.mp ht with et | mt
    · exact False.elim (ne (ei.trans et.symm))
    · subst i; obtain ⟨b,_,rfl⟩ := List.mem_map.mp mt
      exact ⟨Ne.symm (away b).2.1,Ne.symm (away b).1.2,Ne.symm (away b).2.2⟩
    · subst t; obtain ⟨a,_,rfl⟩ := List.mem_map.mp mi
      exact ⟨(away a).1.2,(away a).2.1,(away a).2.2⟩
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mi
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mt
      have va := ranges a; have vb := ranges b
      have ab : a.val ≠ b.val := fun e => ne (congrArg f (Fin.ext e))
      have x := up a; have y := up b
      exact ⟨fun e => by have h := congrArg Fin.val e; omega,
             fun e => by have h := congrArg Fin.val e; omega,
             fun e => by have h := congrArg Fin.val e; omega⟩
  · intro i m; rcases List.mem_cons.mp m with rfl | m
    · exact good
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp m; exact (choice j).choose_spec.2.2

/-- Every finite simple graph of maximum degree seven and girth at least 50
admits a partition into four linear forests. -/
theorem lac_delta7_girth_record {n} (G : SimpleGraph n) (deg : DegreeAtMost G 7)
    (girth : GirthAtLeast G 50) : LinearArboricityAtMost G 4 := by
  classical
  obtain ⟨F,root,sub,fcap,leaf,apart,sat⟩ := ReserveProof.reserve G deg girth
  let H : SimpleGraph n := {
    adj u v := G.adj u v ∧ ¬ F.adj u v
    symm := fun _ _ h => ⟨G.symm _ _ h.1,fun e => h.2 (F.symm _ _ e)⟩
    loopless := fun _ h => G.loopless _ h.1 }
  have mem u v : v ∈ neighbors G u ↔ G.adj u v := by simp [neighbors]
  have hcap : DegreeAtMost H 6 := by
    intro u
    obtain ⟨L,sz,inc⟩ := deg u
    have bound := List.Nodup.length_le_of_subset (show (neighbors G u).Nodup from (List.nodup_finRange n).filter _)
      (l₂ := L) (fun _ m => inc _ ((mem ..).mp m))
    by_cases full : (neighbors G u).length = 7
    · obtain ⟨v,hv⟩ := sat _ full
      exact ⟨(neighbors G u).erase v,by rw [List.length_erase_of_mem ((mem ..).mpr (sub _ _ hv)),full]; decide,
        fun w h => (List.mem_erase_of_ne (fun (e : w = v) => h.2 (e.symm ▸ hv))).mpr ((mem ..).mpr h.1)⟩
    · exact ⟨neighbors G u,by omega,fun _ h => (mem ..).mpr h.1⟩
  let M : SimpleGraph n := {
    adj u v := ¬ root u ∧ ¬ root v ∧ u ≠ v ∧ (F.adj u v ∨ ∃ z, root z ∧ F.adj u z ∧ F.adj z v)
    symm := by
      rintro u v ⟨a,b,ne,h | ⟨z,rz,h,t⟩⟩
      · exact ⟨b,a,Ne.symm ne,.inl (F.symm _ _ h)⟩
      · exact ⟨b,a,Ne.symm ne,.inr ⟨z,rz,F.symm _ _ t,F.symm _ _ h⟩⟩
    loopless := fun _ h => h.2.2.1 rfl }
  have single u v w (hv : M.adj u v) (hw : M.adj u w) : v = w := by
    obtain ⟨nr,nv,uv,hv⟩ := hv
    obtain ⟨_,nw,uw,hw⟩ := hw
    rcases hv with direct | ⟨a,ra,ua,av⟩ <;> rcases hw with other | ⟨b,rb,ub,bw⟩
    · exact leaf _ nr _ _ direct other
    · exact False.elim (nv (leaf _ nr _ _ ub direct ▸ rb))
    · exact False.elim (nw (leaf _ nr _ _ ua other ▸ ra))
    · have eq := leaf _ nr _ _ ua ub
      subst b
      obtain ⟨L,le,cov⟩ := fcap a
      have mu := cov _ (F.symm _ _ ua)
      have mv := cov _ av
      have mw := cov _ bw
      match L with
      | [] | [_] | [_,_] => simp_all <;> grind
      | _ :: _ :: _ :: _ => simp at le
  have mcap : DegreeAtMost M 1 := by
    intro u
    by_cases ex : ∃ v, M.adj u v
    · exact ⟨[ex.choose],by simp,fun w h => by simp [single _ _ _ h ex.choose_spec]⟩
    · exact ⟨[],by simp,fun v h => False.elim (ex ⟨v,h⟩)⟩
  have dis u v (m : M.adj u v) (h : H.adj u v) : False := by
    rcases m.2.2.2 with f | ⟨z,_,uz,zv⟩
    · exact h.2 f
    · exact noTriangle girth (sub _ _ uz) (sub _ _ zv) (G.symm _ _ h.1)
  let key (u : Fin n) := Quot.mk F.adj u
  let keys := (List.finRange n).map key
  let rank u := keys.idxOf (key u)
  have sameRank u v (h : F.adj u v) : rank u = rank v := congrArg keys.idxOf (Quot.sound h)
  have different u v (hu : ¬ root u) (hv : ¬ root v) (h : H.adj u v) : rank u ≠ rank v := by
    intro eq
    have memKey w : key w ∈ keys := List.mem_map.mpr ⟨w,by simp,rfl⟩
    have kval : key u = key v := by
      have xu := List.getElem_idxOf (List.idxOf_lt_length_of_mem (memKey u))
      have xv := List.getElem_idxOf (List.idxOf_lt_length_of_mem (memKey v))
      change keys.idxOf (key u) = keys.idxOf (key v) at eq
      rw [← xu,← xv]; congr 1
    let seen z := z = u ∨ F.adj u z ∨ ∃ t, root t ∧ F.adj u t ∧ F.adj t z
    have stable z y (f : F.adj z y) (hit : seen z) : seen y := by
      rcases hit with rfl | one | ⟨t,rt,ut,tz⟩
      · exact .inr (.inl f)
      · by_cases rz : root z
        · exact .inr (.inr ⟨_,rz,one,f⟩)
        · exact .inl (leaf _ rz _ _ f (F.symm _ _ one))
      · have nz : ¬ root z := fun rz => (apart _ _ rt rz (fun e => F.loopless _ (e ▸ tz))).1 (sub _ _ tz)
        exact .inr (.inl (leaf _ nz _ _ (F.symm _ _ tz) f ▸ ut))
    let inside : Quot F.adj → Prop := Quot.lift seen (fun z y f => propext ⟨stable _ _ f,stable _ _ (F.symm _ _ f)⟩)
    have start : inside (key u) := .inl rfl
    have endV : seen v := (show inside (key v) from kval ▸ start)
    have ne : u ≠ v := fun e => H.loopless _ (e ▸ h)
    rcases endV with e | one | via
    · exact ne e.symm
    · exact h.2 one
    · exact dis _ _ ⟨hu,hv,ne,.inr via⟩ h
  obtain ⟨S,T,allowed,unique,bridge,lin,old,exclusive,cover⟩ := spaced_cycle_cuts H M hcap mcap dis (fun u => ¬ root u) rank
    (fun k hk w inj adj => cleanEdges (G := H) root (fun u v ru rv ne =>
      ⟨fun h => (apart _ _ ru rv ne).1 h.1,(apart _ _ ru rv ne).2⟩) (Nat.le_of_not_gt
      (fun lt => girth _ lt ⟨hk,w,inj,fun i => (adj i).1⟩)) w inj adj)
  let U : SimpleGraph n := {
    adj u v := F.adj u v ∨ S.adj u v
    symm := fun _ _ => Or.imp (F.symm _ _) (S.symm _ _)
    loopless := fun v h => h.elim (F.loopless _) (S.loopless _) }
  have ulin : IsLinearForest U := by
    constructor
    · intro u
      by_cases r : root u
      · obtain ⟨L,sz,inc⟩ := fcap u
        exact ⟨L,sz,fun v h => h.elim (inc _) (fun s => False.elim ((allowed _ _ s).2.1 r))⟩
      · let pick (p : Fin n → Prop) := if h : ∃ w, p w then h.choose else u
        refine ⟨[pick (F.adj u),pick (S.adj u)],by simp,?_⟩
        rintro v (f | s)
        · have ex : ∃ v, F.adj u v := ⟨_,f⟩; simp [pick,ex,leaf _ r _ _ ex.choose_spec f]
        · have ex : ∃ v, S.adj u v := ⟨_,s⟩; simp [pick,ex,unique _ _ _ ex.choose_spec s]
    · rintro ⟨k,hk,w,inj,adj⟩
      have around i := cycle_indices (G := U) hk w inj adj i
      have sel i (nr : ¬ root (w i)) : ∃ j, S.adj (w i) (w j) := by
        obtain ⟨a,b,ha,hb,ne⟩ := around i
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact False.elim (ne (leaf _ nr _ _ ha hb))
          · exact ⟨_,hb⟩
        · exact ⟨_,ha⟩
      let i := (List.finRange k).minOn (fun l => rank (w l))
        (List.ne_nil_of_mem (show (⟨0,by omega⟩ : Fin k) ∈ List.finRange k by simp))
      have low (l : Fin k) : rank (w i) ≤ rank (w l) := List.apply_minOn_le_of_mem (f := fun l => rank (w l)) (by simp)
      have impossible a b (m : M.adj (w a) (w b)) (ea : rank (w a) = rank (w i)) (eb : rank (w b) = rank (w i)) : False := by
        obtain ⟨v,av⟩ := sel _ m.1
        obtain ⟨z,bz⟩ := sel _ m.2.1
        have strict p q (e : rank (w p) = rank (w i)) (s : S.adj (w p) (w q)) : rank (w p) < rank (w q) := by
          have info := allowed _ _ s
          have := different _ _ info.2.1 info.2.2 info.1
          have := low q; omega
        exact bridge _ _ _ _ m av bz (strict _ _ ea av) (strict _ _ eb bz)
      have atRoot j (rj : root (w j)) (ej : rank (w j) = rank (w i)) : False := by
        obtain ⟨a,b,ha,hb,ne⟩ := around j
        have strip l (h : U.adj (w j) (w l)) : F.adj (w j) (w l) := h.resolve_right (fun s => (allowed _ _ s).2.1 rj)
        have free l (h : F.adj (w j) (w l)) : ¬ root (w l) := fun r => (apart _ _ rj r
          (fun e => F.loopless _ (e ▸ h))).1 (sub _ _ h)
        exact impossible a b ⟨free _ (strip _ ha),free _ (strip _ hb),ne,
          .inr ⟨_,rj,F.symm _ _ (strip _ ha),strip _ hb⟩⟩
          ((sameRank _ _ (strip _ ha)).symm.trans ej) ((sameRank _ _ (strip _ hb)).symm.trans ej)
      by_cases ri : root (w i)
      · exact atRoot _ ri rfl
      obtain ⟨a,b,ha,hb,ne⟩ := around i
      have direct j (f : F.adj (w i) (w j)) : False := by
        have eq := (sameRank _ _ f).symm
        by_cases rj : root (w j)
        · exact atRoot _ rj eq
        · exact impossible _ _ ⟨ri,rj,fun e => F.loopless _ (e ▸ f),.inl f⟩ rfl eq
      exact ne (unique _ _ _ (ha.resolve_left (direct _)) (hb.resolve_left (direct _)))
  let J (c : Fin 4) := if h : c.val < 3 then T ⟨c.val,h⟩ else U
  have disj i u v (h : (T i).adj u v) : ¬ U.adj u v := by
    have hh := old _ _ _ h
    exact fun e => e.elim hh.1.2 hh.2
  refine ⟨J,?_,?_,?_,?_⟩
  · intro c; dsimp [J]; split <;> first | exact lin _ | exact ulin
  · intro c u v h; dsimp [J] at h; split at h
    · exact (old _ _ _ h).1.1
    · exact h.elim (sub _ _) (fun s => (allowed _ _ s).1.1)
  · intro a b u v ha hb
    dsimp [J] at ha hb
    split at ha <;> split at hb
    · exact Fin.ext (congrArg (fun x : Fin 3 => x.val) (exclusive _ _ _ _ ha hb))
    · exact False.elim (disj _ _ _ ha hb)
    · exact False.elim (disj _ _ _ hb ha)
    · exact Fin.ext (by omega)
  · intro u v h
    by_cases f : F.adj u v
    · exact ⟨3,.inl f⟩
    rcases cover _ _ ⟨h,f⟩ with s | ⟨i,hi⟩
    · exact ⟨3,.inr s⟩
    · exact ⟨i.castSucc,by simpa [J,i.isLt] using hi⟩

end LinearArboricity.Solution
