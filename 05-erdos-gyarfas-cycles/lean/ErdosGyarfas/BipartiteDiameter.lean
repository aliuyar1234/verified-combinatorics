import ErdosGyarfas.Claw

namespace ErdosGyarfas.BipartiteDiameter

open Local
variable {n : Nat} {G : FinGraph n}

def Bipartite (G : FinGraph n) :=
  ∃ color : Fin n → Bool, ∀ a b, Edge G a b → color a ≠ color b

private theorem evenColor : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
private theorem oddColor : ∀ a b c d : Bool, a ≠ b → b ≠ c → c ≠ d → a ≠ d := by decide

private theorem common {color : Fin n → Bool} (paint : ∀ a b, Edge G a b → color a ≠ color b)
    (diam : G.HasDiamAtMost3) {a b : Fin n} (different : a ≠ b) (same : color a = color b) :
    ∃ w, Edge G a w ∧ Edge G b w := by
  rcases diam a b with eq | adj | ⟨w,aw,wb⟩ | ⟨x,y,ax,xy,yb⟩
  · exact False.elim (different eq)
  · exact False.elim (paint _ _ adj same)
  · exact ⟨w,aw,reverse wb⟩
  · exact False.elim (oddColor _ _ _ _ (paint _ _ ax) (paint _ _ xy) (paint _ _ yb) same)

theorem fourOrEight (positive : 0 < n) (G : FinGraph n) (bi : Bipartite G)
    (diam : G.HasDiamAtMost3) (md : G.MinDegAtLeast 3) : G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 := by
  by_cases hc : G.HasCycleOfLen 4
  · exact Or.inl hc
  obtain ⟨color,paint⟩ := bi
  let v : Fin n := ⟨0,positive⟩
  obtain ⟨l,vl,_⟩ := neighborOutside (G := G) v [] (Nat.lt_of_lt_of_le (by simp) (md v))
  obtain ⟨m,vm,hm⟩ := neighborOutside (G := G) v [l] (Nat.lt_of_lt_of_le (by simp) (md v))
  obtain ⟨t,vt,ht⟩ := neighborOutside (G := G) v [l,m] (Nat.lt_of_lt_of_le (by simp) (md v))
  obtain ⟨a,la,ha⟩ := neighborOutside (G := G) l [v] (Nat.lt_of_lt_of_le (by simp) (md l))
  obtain ⟨b,mb,hb⟩ := neighborOutside (G := G) m [v] (Nat.lt_of_lt_of_le (by simp) (md m))
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha hb hm ht
  have branches {x y s u : Fin n} (vs : Edge G v s) (vu : Edge G v u) (sx : Edge G s x)
      (uy : Edge G u y) (xv : x ≠ v) (su : s ≠ u) : x ≠ y := by
    rintro rfl
    exact su (Claw.commonUnique hc (Ne.symm xv) vs (reverse sx) vu (reverse uy))
  have ab := branches vl vm la mb ha (Ne.symm hm)
  have colorA := evenColor _ _ _ (paint _ _ vl) (paint _ _ la)
  have colorB := evenColor _ _ _ (paint _ _ vm) (paint _ _ mb)
  obtain ⟨w,aw,bw⟩ := common paint diam ab (colorA.symm.trans colorB)
  have wt : w ≠ t := by
    rintro rfl
    exact ht.1 (Claw.commonUnique hc (Ne.symm ha) vt aw vl (reverse la))
  obtain ⟨c₁,tc₁,h₁⟩ := neighborOutside (G := G) t [v] (Nat.lt_of_lt_of_le (by simp) (md t))
  obtain ⟨c₂,tc₂,h₂⟩ := neighborOutside (G := G) t [v,c₁] (Nat.lt_of_lt_of_le (by simp) (md t))
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h₁ h₂
  have choice : ∃ c, Edge G t c ∧ c ≠ v ∧ ¬Edge G w c := by
    by_cases e : Edge G w c₁
    · exact ⟨c₂,tc₂,h₂.1,fun e' => wt (Claw.commonUnique hc h₂.2 (reverse e') (reverse e)
        (reverse tc₂) (reverse tc₁))⟩
    · exact ⟨c₁,tc₁,h₁,e⟩
  obtain ⟨c,tc,cv,wc⟩ := choice
  have ac := branches vl vt la tc ha (Ne.symm ht.1)
  have bc := branches vm vt mb tc hb (Ne.symm ht.2)
  have colorC := evenColor _ _ _ (paint _ _ vt) (paint _ _ tc)
  obtain ⟨p,ap,cp⟩ := common paint diam ac (colorA.symm.trans colorC)
  obtain ⟨q,bq,cq⟩ := common paint diam bc (colorB.symm.trans colorC)
  have off {i j : Fin n} (ci : Edge G c i) (vj : Edge G v j) (tj : t ≠ j) : i ≠ j := by
    rintro rfl
    exact tj (Claw.commonUnique hc (Ne.symm cv) vt (reverse tc) vj ci)
  have pl := off cp vl ht.1
  have pm := off cp vm ht.2
  have ql := off cq vl ht.1
  have qm := off cq vm ht.2
  have pq : p ≠ q := by
    rintro rfl
    have eq := Claw.commonUnique hc ab ap bq aw bw
    exact wc (eq ▸ reverse cp)
  have colL := paint _ _ vl
  have colM := paint _ _ vm
  have colP : color v ≠ color p := colorA ▸ paint _ _ ap
  have colQ : color v ≠ color q := colorB ▸ paint _ _ bq
  apply Or.inr
  apply cycle8 v l a p c q b m
  all_goals first | assumption | (apply reverse; assumption) | grind

end ErdosGyarfas.BipartiteDiameter
