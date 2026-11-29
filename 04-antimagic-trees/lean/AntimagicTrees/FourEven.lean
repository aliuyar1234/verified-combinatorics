import AntimagicTrees.EvenForest
import AntimagicTrees.FourAtCenter

namespace AntimagicTrees

/-- One degree-two site lies between two branches. The three other sites
    need no restriction on their mutual positions. -/
theorem even_four_between_branches {q} (T : FinTree (q+1)) (odd : q%2=1)
    (count : T.deg2Count=4) (c : Fin (q+1)) (dc : T.deg c=2)
    (branches : ∀ w, T.adj c w=true → 3≤T.deg w) : IsAntimagic T := by
  obtain ⟨w,x,y,z,nd,ns⟩ := four_names T count
  have names : ∃ i j k, [i,j,k,c].Nodup ∧ ∀ v, T.deg v=2 ↔ v=i ∨ v=j ∨ v=k ∨ v=c := by
    have hc := (ns c).1 dc
    simp at nd
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨x,y,z,by simp; grind,fun v => by rw [ns]; grind⟩
    · exact ⟨w,y,z,by simp; grind,fun v => by rw [ns]; grind⟩
    · exact ⟨w,x,z,by simp; grind,fun v => by rw [ns]; grind⟩
    · exact ⟨w,x,y,by simpa using nd,ns⟩
  obtain ⟨i,j,k,nodup,sites⟩ := names
  have solve (r a b : Fin (q+1)) (nr : [r,a,b,c].Nodup)
      (named : ∀ v, T.deg v=2 ↔ v=r ∨ v=a ∨ v=b ∨ v=c) (na : T.adj a b=false) :
      IsAntimagic T := by
    have dr := (named r).2 (by simp)
    have nr' := nr; simp at nr'
    have arity (v) : (children T r v).length=1 ↔ v=a ∨ v=b ∨ v=c := by
      have de := degree_children T r v
      by_cases vr : v=r
      · subst v; simp at de; grind
      · simp [vr] at de; have := named v; omega
    obtain ⟨t,ct⟩ := singleton_of_length _ ((arity c).2 (by simp))
    have mem := (member_child T r c t).1 (by simp [ct])
    have adj := (parent_spec T r t mem.1).1; rw [mem.2] at adj
    have dt := branches t adj
    have da := (named a).2 (by simp); have db := (named b).2 (by simp)
    have cr := degree_children T r r; simp [dr] at cr
    by_cases exceptional : q=11 ∧ parent T r a=r ∧ parent T r b=r
    · obtain ⟨eleven,pa,pb⟩ := exceptional
      have ar : a≠r := by grind
      have br : b≠r := by grind
      obtain ⟨x,ax⟩ := singleton_of_length _ ((arity a).2 (by simp))
      obtain ⟨y,by'⟩ := singleton_of_length _ ((arity b).2 (by simp))
      have xp := (member_child T r a x).1 (by simp [ax])
      have yp := (member_child T r b y).1 (by simp [by'])
      have nonleaf : T.deg x≠1 ∨ T.deg y≠1 := by
        by_cases dx : T.deg x=1
        · right; intro dy
          have ex := (parent_spec T r x xp.1).1; rw [xp.2] at ex
          have ey := (parent_spec T r y yp.1).1; rw [yp.2] at ey
          have bound := two_terminal_arms T r a b ar br (by grind) pa pb cr.symm
            ((arity a).2 (by simp)) ((arity b).2 (by simp)) ⟨x,dx,ex⟩ ⟨y,dy,ey⟩
          omega
        · exact .inl dx
      have pc : parent T r c≠r := by
        intro eq
        have adjC := (parent_spec T r c (by grind)).1
        rw [eq, T.symm] at adjC; have := branches r adjC; omega
      have nc (u : Fin (q+1)) (du : T.deg u=2) : T.adj u c=false := by
        cases eq : T.adj u c with
        | false => rfl
        | true => have := branches u ((T.symm c u).trans eq); omega
      rcases nonleaf with dx | dy
      · have ex := (parent_spec T r x xp.1).1; rw [xp.2] at ex
        have xc : x≠c := by intro e; subst x; rw [nc a da] at ex; contradiction
        exact even_cut_and_swap T odd r b c a x (by simp; grind) (fun v => by rw [arity]; grind)
          ax (by grind) xc (nc b db) (by omega) (by intro _ eq; grind)
      · have ey := (parent_spec T r y yp.1).1; rw [yp.2] at ey
        have yc : y≠c := by intro e; subst y; rw [nc b db] at ey; contradiction
        exact even_cut_and_swap T odd r a c b y (by simp; grind) (fun v => by rw [arity]; grind)
          by' (by grind) yc (nc a da) (by omega) (by intro _ eq; grind)
    · apply even_cut_and_swap T odd r a b c t nr arity ct (by grind) (by grind) na (by omega)
      intro eq same _; exact .inr ⟨cr.symm,by grind⟩
  simp at nodup
  rcases no_triangle T (a:=i) (b:=j) (c:=k) (by grind) (by grind) (by grind) with e | e | e
  · exact solve k i j (by simp; grind) (fun v => by rw [sites]; grind) e
  · exact solve j i k (by simp; grind) (fun v => by rw [sites]; grind) e
  · exact solve i j k (by simp; grind) sites e

end AntimagicTrees
