import LinearArboricity.Cubic
import LinearArboricity.EdgeIndex
import LinearArboricity.Segments

namespace LinearArboricity.Solution
namespace FiveProof
open EdgeIndex

private def Respects {n} (S : Segments n) (p : Fin n → Bool) :=
  ∀ a b, S.edge a b → p a ≠ p b

/-- Pair enough incident edge slots to leave at most k of either parity.
When all slots must be paired, at most one may already be used. -/
private theorem pairSlots {n} (k : Nat) (S : Segments n) (L : List (Fin n)) (nd : L.Nodup)
    (size : L.length ≤ 2*k) (free : ∀ v ∈ L, S.used v ≤ 1)
    (single : L.length = 2*k → ∀ x ∈ L, ∀ y ∈ L, S.used x ≠ 0 → S.used y ≠ 0 → x = y) :
    ∃ T : Segments n, (∀ a b, S.edge a b → T.edge a b) ∧
      (∀ u, T.used u ≤ S.used u + (if u ∈ L then 1 else 0)) ∧
      ∀ p, Respects T p → (L.filter p).length ≤ k := by
  classical
  induction k generalizing S L with
  | zero =>
    have e : L = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨S,fun _ _ h => h,by simp [e],by simp [e]⟩
  | succ k ih =>
    by_cases short : L.length ≤ k+1
    · exact ⟨S,fun _ _ h => h,by intro u; split <;> omega,fun p _ => Nat.le_trans (List.length_filter_le _ _) short⟩
    obtain ⟨x,y,hx,hy,diff⟩ : ∃ x y, x ∈ L ∧ y ∈ L ∧ S.row x ≠ S.row y := by
      match L with
      | [] | [_] => simp at short
      | [x,y] =>
        have ks : k = 0 := by simp at short; omega
        have xy : x ≠ y := by simpa using nd
        have m := single (by simp [ks]) x (by simp) y (by simp)
        refine ⟨x,y,by simp,by simp,?_⟩
        intro eq
        by_cases h : S.used x = 0
        · exact xy (S.alone _ _ h eq.symm).symm
        by_cases h' : S.used y = 0
        · exact xy (S.alone _ _ h' eq)
        exact xy (m h h')
      | x :: y :: z :: rest =>
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        by_cases eq : S.row x = S.row y
        · exact ⟨x,z,by simp,by simp,fun e => nd.2.1.1 (S.endpointPair nd.1.1 nd.1.2.1
            eq.symm e.symm (free _ (by simp)) (free _ (by simp)) (free _ (by simp)))⟩
        · exact ⟨x,y,by simp,by simp,eq⟩
    have xy : x ≠ y := fun h => diff (h ▸ rfl)
    let K := (L.erase x).erase y
    have memY := (List.mem_erase_of_ne (Ne.symm xy)).mpr hy
    have perm : L.Perm (x :: y :: K) := (List.perm_cons_erase hx).trans ((List.perm_cons_erase memY).cons x)
    have dn := List.nodup_cons.mp (perm.nodup nd)
    have dn' := List.nodup_cons.mp dn.2
    have included u (m : u ∈ K) : u ∈ L := perm.mem_iff.mpr (by simp [m])
    have sz := perm.length_eq
    simp only [List.length_cons] at sz
    obtain ⟨U,keep,paired,used,_⟩ := S.join x y diff (free _ hx) (free _ hy)
    have outside u (m : u ∈ K) : U.used u = S.used u := by
      have a : u ≠ x := fun e => dn.1 (by simp [← e,m])
      have b : u ≠ y := fun e => dn'.1 (e ▸ m)
      simp [used,a,b]
    obtain ⟨T,keep',lim,balanced⟩ := ih U K dn'.2 (by omega)
      (fun u m => by rw [outside _ m]; exact free _ (included _ m))
      (by intro full a ha b hb; rw [outside _ ha,outside _ hb]; exact single (by omega) _ (included _ ha) _ (included _ hb))
    refine ⟨T,fun a b h => keep' _ _ (keep _ _ h),?_,?_⟩
    · intro u
      have h := lim u
      by_cases m : u ∈ K
      · rw [outside _ m] at h
        simpa [m,included _ m] using h
      · rw [used] at h
        have lx := perm.mem_iff (a := u)
        simp only [List.mem_cons,m,or_false] at lx
        simpa only [ite_eq_right m,Nat.add_zero,lx] using h
    · intro p hp
      have opposite := hp _ _ (keep' _ _ paired)
      have len := (perm.filter p).length_eq
      have lim := balanced p hp
      cases a : p x <;> cases b : p y <;> simp_all

private theorem ends_inj {n} {a b u v : Fin n} (eq : edge a b = edge u v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have h := congrArg ends eq
  rcases ends_cases a b with e | e <;> rcases ends_cases u v with f | f <;> rw [e,f] at h <;> grind

private noncomputable def slots {n} (H : SimpleGraph n) (v) := (neighbors H v).map (edge v)

private structure Assigned {n} (H : SimpleGraph n) (A : List (Fin n)) (S : Segments (pairs n).length) : Prop where
  cap : ∀ u v, H.adj u v → S.used (edge u v) ≤ (if u ∈ A then 1 else 0) + (if v ∈ A then 1 else 0)
  good : ∀ u ∈ A, ∀ p, Respects S p → ((slots H u).filter p).length ≤ 3

theorem splitSix {n} (H : SimpleGraph n) (deg : DegreeAtMost H 6)
    (isolated : ∀ u v w, (neighbors H u).length = 6 → (neighbors H v).length = 6 →
        (neighbors H w).length = 6 → H.adj u v → H.adj u w → v = w) :
    ∃ R B : SimpleGraph n, DegreeAtMost R 3 ∧ DegreeAtMost B 3 ∧
      (∀ u v, H.adj u v ↔ R.adj u v ∨ B.adj u v) ∧ (∀ u v, R.adj u v → ¬ B.adj u v) := by
  classical
  let high v := (neighbors H v).length = 6
  have mem v z : z ∈ neighbors H v ↔ H.adj v z := by simp [neighbors]
  have nd v : (neighbors H v).Nodup := (List.nodup_finRange n).filter _
  have inSlots e v : e ∈ slots H v ↔ ∃ w, H.adj v w ∧ edge v w = e := by simp [slots,List.mem_map,mem]
  have advance A S (ok : Assigned H A S) v (fr : v ∉ A) (first : high v → ∀ w ∈ A, high w) :
      ∃ T, Assigned H (v :: A) T := by
    obtain ⟨L,sz,cov⟩ := deg v
    have len := (nd v).length_le_of_subset (l₂ := L) (fun w h => cov _ ((mem ..).mp h))
    have nd' : (slots H v).Nodup := (nd v).map _ (by intro a b ne eq; rcases ends_inj eq with h | h <;> grind)
    obtain ⟨T,keep,lim,good⟩ := pairSlots 3 S (slots H v) nd' (by simp [slots]; omega) (by
      intro e he; obtain ⟨w,adj,rfl⟩ := (inSlots ..).mp he
      have h := ok.cap _ _ adj; simp only [ite_eq_right fr,Nat.zero_add] at h
      split at h <;> omega) (by
      intro len a ha b hb pa pb
      obtain ⟨x,ax,rfl⟩ := (inSlots ..).mp ha
      obtain ⟨y,ay,rfl⟩ := (inSlots ..).mp hb
      have hv : high v := by simpa [high,slots] using len
      have old z (az : H.adj v z) (pos : S.used (edge v z) ≠ 0) : z ∈ A := by
        apply Classical.byContradiction; intro no
        have h := ok.cap _ _ az
        simp [fr,no] at h
        contradiction
      exact congrArg (edge v) (isolated _ _ _ hv (first hv _ (old _ ax pa)) (first hv _ (old _ ay pb)) ax ay))
    refine ⟨T,?_,?_⟩
    · intro x y adj
      have cap := ok.cap _ _ adj
      have lim' := lim (edge x y)
      have bound : (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) +
          (if edge x y ∈ slots H v then 1 else 0) ≤
          (if x ∈ v :: A then 1 else 0) + (if y ∈ v :: A then 1 else 0) := by
        by_cases contains : edge x y ∈ slots H v
        · obtain ⟨z,_,eq⟩ := (inSlots ..).mp contains
          rcases ends_inj eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            by_cases m : z ∈ A <;> by_cases zv : z = v <;> simp_all
        · by_cases mx : x ∈ A <;> by_cases my : y ∈ A <;> simp [contains,mx,my] <;> split <;> omega
      omega
    · intro x m p hp
      rcases List.mem_cons.mp m with rfl | m
      · exact good _ hp
      · exact ok.good _ m _ (fun a b h => hp _ _ (keep _ _ h))
  have process (A : List (Fin n)) (S) (ok : Assigned H A S) (K : List (Fin n)) (ndK : K.Nodup)
      (disj : ∀ v ∈ K, v ∉ A) (stage : ∀ v ∈ K, high v → ∀ w ∈ K ++ A, high w) :
      ∃ T, Assigned H (K ++ A) T := by
    induction K with
    | nil => exact ⟨S,ok⟩
    | cons v K ih =>
      obtain ⟨T,old⟩ := ih (List.nodup_cons.mp ndK).2 (fun w hw => disj _ (by simp [hw]))
        (by intro x hx h w hw; exact stage _ (by simp [hx]) h _ (by simpa using Or.inr hw))
      exact advance _ _ old v (by
        simp only [List.mem_append,not_or]; exact ⟨(List.nodup_cons.mp ndK).1,disj _ (by simp)⟩)
        (fun h w hw => stage _ (by simp) h _ (List.mem_cons_of_mem _ hw))
  let hi := (List.finRange n).filter fun v => decide (high v)
  let lo := (List.finRange n).filter fun v => decide (¬ high v)
  obtain ⟨S,ok⟩ := process [] (Segments.singletons _) (by constructor <;> simp [Segments.singletons,Segments.used]) hi
    ((List.nodup_finRange n).filter _) (by simp) (by simp [hi])
  obtain ⟨T,done⟩ := process _ _ ok lo ((List.nodup_finRange n).filter _) (by simp [hi,lo]) (by simp [lo]; grind)
  let bit (e : Edge n) := decide (T.pos e % 2 = 0)
  have diff : Respects T bit := by
    intro a b h
    have step := h.2
    simp only [bit,ne_eq,decide_eq_decide]; omega
  let F (t : Bool) : SimpleGraph n := {
    adj u v := H.adj u v ∧ bit (edge u v) = t
    symm := fun u v h => ⟨H.symm _ _ h.1,edge_sym u v ▸ h.2⟩
    loopless := fun _ h => H.loopless _ h.1 }
  have bound t : DegreeAtMost (F t) 3 := by
    intro v
    let p e := bit e == t
    refine ⟨(neighbors H v).filter (fun z => p (edge v z)),?_,fun z h =>
      List.mem_filter.mpr ⟨(mem ..).mpr h.1,by simp [p,h.2]⟩⟩
    have h := done.good v (by simp [hi,lo]; grind) p (by
      intro a b ed; exact (by decide : ∀ x y t : Bool, x ≠ y → (x == t) ≠ (y == t)) _ _ _ (diff _ _ ed))
    simpa [slots,List.filter_map,Function.comp_def] using h
  exact ⟨F true,F false,bound _,bound _,by
    intro u v; change _ ↔ (_ ∧ bit _ = true) ∨ (_ ∧ bit _ = false); cases bit (edge u v) <;> simp,
    fun _ _ hr hb => Bool.noConfusion (hr.2.symm.trans hb.2)⟩

end FiveProof
/-- One spanning linear forest and two subcubic subgraphs suffice after
regular completion. Each subcubic subgraph supplies two linear forests. -/
theorem lac_delta7_five : Target_LAC_Delta7_Five := by
  apply (regularReduction 7 5).mpr
  intro n G reg
  obtain ⟨F,H,lin,deg,cov,dis,high⟩ := CubicProof.peel (d := 6) G reg
  obtain ⟨R,B,dr,db,cb,sep⟩ := FiveProof.splitSix H deg high
  obtain ⟨X,lx,sx,dx,cx⟩ := lac_delta3 _ R dr
  obtain ⟨Y,ly,sy,dy,cy⟩ := lac_delta3 _ B db
  let forests : Fin 5 → SimpleGraph n
    | 0 => F
    | 1 => X 0
    | 2 => X 1
    | 3 => Y 0
    | 4 => Y 1
  have noX u v (h : F.adj u v) i (x : (X i).adj u v) : False :=
    dis _ _ h ((cb ..).mpr (.inl (sx _ _ _ x)))
  have noY u v (h : F.adj u v) i (y : (Y i).adj u v) : False :=
    dis _ _ h ((cb ..).mpr (.inr (sy _ _ _ y)))
  have noXY u v i j (x : (X i).adj u v) (y : (Y j).adj u v) : False := sep _ _ (sx _ _ _ x) (sy _ _ _ y)
  refine ⟨forests,?_,?_,?_,?_⟩
  · intro c; match c with
    | 0 => exact lin
    | 1 | 2 => exact lx _
    | 3 | 4 => exact ly _
  · intro c u v h; apply (cov ..).mpr
    match c with
    | 0 => exact .inl h
    | 1 | 2 => exact .inr ((cb ..).mpr (.inl (sx _ _ _ h)))
    | 3 | 4 => exact .inr ((cb ..).mpr (.inr (sy _ _ _ h)))
  · intro a b u v ha hb
    match a with
    | 0 | 1 | 2 | 3 | 4 =>
      match b with
      | 0 | 1 | 2 | 3 | 4 =>
        dsimp only [forests] at ha hb
        first | rfl | exact False.elim (noX _ _ ha _ hb) | exact False.elim (noX _ _ hb _ ha)
              | exact False.elim (noY _ _ ha _ hb) | exact False.elim (noY _ _ hb _ ha)
              | exact False.elim (noXY _ _ _ _ ha hb) | exact False.elim (noXY _ _ _ _ hb ha)
              | have h := dx _ _ _ _ ha hb; contradiction
              | have h := dy _ _ _ _ ha hb; contradiction
  · intro u v h
    rcases (cov ..).mp h with f | z
    · exact ⟨0,f⟩
    rcases (cb ..).mp z with r | b
    · obtain ⟨i,hi⟩ := cx _ _ r
      match i with
      | 0 => exact ⟨1,hi⟩
      | 1 => exact ⟨2,hi⟩
    · obtain ⟨i,hi⟩ := cy _ _ b
      match i with
      | 0 => exact ⟨3,hi⟩
      | 1 => exact ⟨4,hi⟩

end LinearArboricity.Solution
