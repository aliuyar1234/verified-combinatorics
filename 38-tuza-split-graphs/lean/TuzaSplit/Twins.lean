import TuzaSplit.DegreeThree

namespace TuzaSplit

/-- Isolate a vertex, retaining the original labels for all vertices. -/
def FinGraph.isolate (G : FinGraph n) (x : Fin n) : FinGraph n where
  adj u v := G.adj u v && (u != x && v != x)
  loopless u := by simp [G.loopless]
  symm u v := by rw [G.symm]; simp [Bool.and_comm]

/-- Isolating a further copy of a neighborhood already represented by at
least as many independent vertices as it has bases preserves cover bounds. -/
theorem twin_cover_lift (G : FinGraph n) (cl : Fin n → Bool)
    (complete : ∀ u v, u ≠ v → cl u = true → cl v = true → G.adj u v = true)
    (hind : ∀ u v, cl u = false → cl v = false → G.adj u v = false)
    (x : Fin n) (T S : List (Fin n)) (cx : cl x = false) (absent : x ∉ T)
    (ct : ∀ y ∈ T, cl y = false) (cs : ∀ a ∈ S, cl a = true)
    (nd : T.Nodup) (enough : chooseTwo S.length ≤ T.length)
    (neighbors : ∀ y, y = x ∨ y ∈ T → ∀ a, G.adj y a = true ↔ a ∈ S)
    (hc : (G.isolate x).HasTriCoverAtMost c) : G.HasTriCoverAtMost c := by
  classical
  obtain ⟨C,len,oldadj,hit⟩ := hc
  have adjacent e (he : e ∈ C) : G.adj e.1 e.2 = true :=
    (Bool.and_eq_true_iff.mp (oldadj _ he)).1
  have unaffected (t : Triangle n) (ht : G.IsTri t) (a : t.1 ≠ x)
      (b : t.2.1 ≠ x) (d : t.2.2 ≠ x) : ∃ e ∈ C, HitsTri e t := by
    apply hit
    simpa [FinGraph.IsTri,FinGraph.isolate,a,b,d] using ht
  by_cases bought : ∀ a ∈ S, ∀ b ∈ S, a < b → ContainsEdge C a b
  · refine ⟨C,len,adjacent,fun t ht => ?_⟩
    rcases tri_classify G cl hind t ht with ⟨a,b,d⟩|⟨y,e,rfl,cy,ca,cb,lt,ya,yb⟩
    · exact unaffected _ ht (by grind) (by grind) (by grind)
    have base := ((EGP.triple_spec (v := y) lt (by grind) (by grind)).2.2 e).mpr (.inl rfl)
    by_cases eq : y = x
    · obtain ⟨a,b⟩ := e
      rcases bought a ((neighbors _ (.inl eq) _).mp ya) b ((neighbors _ (.inl eq) _).mp yb) lt with h|h
      · exact ⟨_,h,.inl base⟩
      · exact ⟨_,h,.inr base⟩
    · apply unaffected _ ht <;> unfold EGP.triple <;> split <;> (try split) <;> grind
  · obtain ⟨a,ha,b,hb,lt,miss⟩ : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ¬ContainsEdge C a b := by
      apply Classical.byContradiction
      intro h
      exact bought (fun a ha b hb lt => Classical.byContradiction (fun hn => h ⟨a,ha,b,hb,lt,hn⟩))
    let touches (f : Edge n) := T.contains f.1 || T.contains f.2
    let paid := C.filter touches
    let rest := C.filter (fun f => !touches f)
    have ca := cs _ ha; have cb := cs _ hb
    have hpaid (y : Fin n) (hy : y ∈ T) :
        ∃ f ∈ paid, (f.1 = y ∧ cl f.2 = true) ∨ (f.2 = y ∧ cl f.1 = true) := by
      have cy := ct _ hy
      have ya := (neighbors y (.inr hy) a).mpr ha
      have yb := (neighbors y (.inr hy) b).mpr hb
      have ab := complete a b (Fin.ne_of_lt lt) ca cb
      have hspec := EGP.triple_spec (v := y) (e := (a,b)) lt (by grind) (by grind)
      let t := EGP.triple y (a,b)
      have et (f) (hf : f ∈ triEdges t) :
          f = (a,b) ∨ f = (y,a) ∨ f = (a,y) ∨ f = (y,b) ∨ f = (b,y) := by
        have := (hspec.2.2 f).mp hf
        rcases EGP.key_cases y a with h|h <;> rcases EGP.key_cases y b with h'|h' <;> grind
      have ht : G.IsTri t := ⟨hspec.1,hspec.2.1,by
        rcases et _ (show (t.1,t.2.1) ∈ triEdges t by simp [triEdges]) with h|h|h|h|h <;> grind [G.symm],
        by rcases et _ (show (t.2.1,t.2.2) ∈ triEdges t by simp [triEdges]) with h|h|h|h|h <;> grind [G.symm],
        by rcases et _ (show (t.1,t.2.2) ∈ triEdges t by simp [triEdges]) with h|h|h|h|h <;> grind [G.symm]⟩
      have yx : y ≠ x := by grind
      obtain ⟨f,hf,fh⟩ := unaffected t ht (by dsimp [t,EGP.triple]; split <;> (try split) <;> grind)
        (by dsimp [t,EGP.triple]; split <;> (try split) <;> grind)
        (by dsimp [t,EGP.triple]; split <;> (try split) <;> grind)
      have options : (f.1 = y ∧ cl f.2 = true) ∨ (f.2 = y ∧ cl f.1 = true) := by
        rcases fh with h|h
        · rcases et _ h with e|e|e|e|e <;> grind [ContainsEdge]
        · rcases et _ h with e|e|e|e|e <;> grind [ContainsEdge]
      refine ⟨f,List.mem_filter.mpr ⟨hf,?_⟩,options⟩
      rcases options with ⟨eq,_⟩|⟨eq,_⟩ <;> simp [touches,eq,hy]
    let owner (f : Edge n) := if cl f.1 then f.2 else f.1
    have sub : T ⊆ paid.map owner := by
      intro y hy
      obtain ⟨f,hf,opt⟩ := hpaid _ hy
      refine List.mem_map.mpr ⟨f,hf,?_⟩
      rcases opt with ⟨eq,_⟩|⟨eq,col⟩
      · simp [owner,eq,ct _ hy]
      · simp [owner,col,eq]
    obtain ⟨bases,bsize,badj,allbases⟩ := internal_edges G S []
    have cost := nd.length_le_of_subset sub
    have accounting := (List.filter_append_perm touches C).length_eq
    change (paid ++ rest).length = C.length at accounting
    simp only [List.length_append,List.length_map] at accounting cost
    simp only [List.length_nil,chooseTwo,Nat.add_zero] at bsize
    refine ⟨rest ++ bases,by simp only [List.length_append]; omega,fun e he =>
      (List.mem_append.mp he).elim (fun h => adjacent _ (List.mem_filter.mp h).1) (badj _),?_⟩
    intro t ht
    have retain (no : ∀ f ∈ triEdges t, f.1 ∉ T ∧ f.2 ∉ T)
        (avoids : ∃ e ∈ C, HitsTri e t) : ∃ e ∈ rest ++ bases, HitsTri e t := by
      obtain ⟨e,he,hh⟩ := avoids
      refine ⟨e,List.mem_append_left _ (List.mem_filter.mpr ⟨he,?_⟩),hh⟩
      rcases hh with h|h <;> have pair := no _ h <;> simp [touches,pair.1,pair.2]
    rcases tri_classify G cl hind t ht with ⟨c₁,c₂,c₃⟩|⟨y,e,rfl,cy,cu,cv,uv,yu,yv⟩
    · apply retain _ (unaffected _ ht (by grind) (by grind) (by grind))
      intro f hf
      simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl <;> grind
    · by_cases part : y = x ∨ y ∈ T
      · have h := allbases (complete _ _ (Fin.ne_of_lt uv) cu cv) (.inl
          ⟨(neighbors _ part _).mp yu,(neighbors _ part _).mp yv⟩)
        have base := ((EGP.triple_spec (v := y) uv (by grind) (by grind)).2.2 e).mpr (.inl rfl)
        rcases h with h|h
        · exact ⟨_,List.mem_append_right _ h,.inl base⟩
        · exact ⟨_,List.mem_append_right _ h,.inr base⟩
      · apply retain
        · intro f hf
          simp only [EGP.triple] at hf
          split at hf <;> (try split at hf) <;>
            simp only [triEdges,List.mem_cons,List.not_mem_nil,or_false] at hf <;>
            rcases hf with rfl|rfl|rfl <;> grind
        · apply unaffected _ ht <;> unfold EGP.triple <;> split <;> (try split) <;> grind

end TuzaSplit
