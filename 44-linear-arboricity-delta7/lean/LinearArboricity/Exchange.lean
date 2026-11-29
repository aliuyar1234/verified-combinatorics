import LinearArboricity.Paths

namespace LinearArboricity.Solution

def cliqueEight : SimpleGraph 8 where
  adj u v := u ≠ v
  symm _ _ := Ne.symm
  loopless _ h := h rfl

theorem cliqueEight_lac : LinearArboricityAtMost cliqueEight 4 :=
  lac_square_eight_colorable _ id (fun _ _ h => h) (fun _ _ _ _ _ h => h)

-- Translation by any of the seven nonzero vectors of the binary 3-cube is a matching.
private def difference (u v : Fin 8) := u.val ^^^ v.val
private def bucket (u v : Fin 8) := (difference u v - 1) / 2
private def spare (u : Fin 8) : Fin 8 := ⟨7-u.val, by omega⟩

theorem cliqueEight_class1 : EdgeColorable cliqueEight 7 := by
  let col (u v : Fin 8) : Fin 7 := ⟨(difference u v - 1) % 7, Nat.mod_lt _ (by decide)⟩
  exact ⟨col, by decide, by dsimp [cliqueEight]; decide⟩

private def square (c : Fin 5) (i : Fin 4) : Fin 8 :=
  (#[#[0,1,3,2], #[4,5,7,6], #[0,3,7,4], #[1,2,6,5], #[0,5,3,6]] :
    Array (Array (Fin 8)))[c.val]![i.val]!
private def group (c : Fin 5) : Fin 4 := ⟨c.val / 2, by omega⟩
private def succ4 (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4, by omega⟩
private def edgeEnd (c : Fin 5) (i : Fin 4) (b : Bool) :=
  square c (if b then succ4 i else i)

private theorem square_simple : ∀ c i j, i ≠ j → square c i ≠ square c j := by decide
private theorem edgeFacts : ∀ c i, ∀ b : Bool,
    edgeEnd c i b ≠ edgeEnd c i (!b) ∧
    spare (edgeEnd c i b) ≠ edgeEnd c i (!b) ∧
    bucket (edgeEnd c i b) (edgeEnd c i (!b)) = (group c).val := by decide
private theorem distinctEdges : ∀ c d, c ≠ d → ∀ i j b t,
    edgeEnd c i b = edgeEnd d j t → edgeEnd c i (!b) ≠ edgeEnd d j (!t) := by decide

private theorem noThree {n} {G : SimpleGraph n} (deg : DegreeAtMost G 2)
    {v a b c} (ha : G.adj v a) (hb : G.adj v b) (hc : G.adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨S, hl, hs⟩ := deg v
  have nd : [a,b,c].Nodup := by simp [hab, hac, hbc]
  have le := nd.length_le_of_subset (l₂ := S) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hs _ ha
    · exact hs _ hb
    · exact hs _ hc)
  simp at le
  omega

/-- No partition of K8 can keep each edge in its assigned pair of XOR matchings
or send it to the fourth forest. All edges of matching seven must stay there. -/
theorem no_fixed_pair_repair :
    ¬ ∃ F : Fin 4 → SimpleGraph 8, (∀ c, IsLinearForest (F c)) ∧
      ∀ u v : Fin 8, u ≠ v → ∃ c, (F c).adj u v ∧ (c.val = bucket u v ∨ c = 3) := by
  classical
  rintro ⟨F, lin, cover⟩
  have existsBreak (c : Fin 5) : ∃ i, ¬ (F (group c)).adj (square c i) (square c (succ4 i)) := by
    apply Classical.byContradiction
    intro h
    exact (lin _).2 ⟨4, by decide, square c, square_simple c, fun i => Classical.byContradiction
      (fun hn => h ⟨i, hn⟩)⟩
  let cut (c : Fin 5) := (existsBreak c).choose
  have moved (c : Fin 5) (b : Bool) :
      (F 3).adj (edgeEnd c (cut c) b) (edgeEnd c (cut c) (!b)) := by
    suffices f : (F 3).adj (square c (cut c)) (square c (succ4 (cut c))) by
      cases b
      · exact f
      · exact (F 3).symm _ _ f
    obtain ⟨d, hd, he | he⟩ := cover _ _ (edgeFacts c (cut c) false).1
    · have eq : d = group c := Fin.ext (he.trans (edgeFacts c (cut c) false).2.2)
      cases eq
      exact False.elim ((existsBreak c).choose_spec hd)
    · exact he ▸ hd
  have fixed (v : Fin 8) : (F 3).adj v (spare v) := by
    have facts : ∀ u : Fin 8, u ≠ spare u ∧ bucket u (spare u) = 3 := by decide
    obtain ⟨d, hd, he | he⟩ := cover v (spare v) (facts v).1
    · have eq : d = 3 := Fin.ext (he.trans (facts v).2)
      exact eq ▸ hd
    · exact he ▸ hd
  let part (i : Fin 10) : Fin 5 := ⟨i.val/2, by omega⟩
  let bit (i : Fin 10) := decide (i.val%2 = 1)
  let point (i : Fin 10) := edgeEnd (part i) (cut (part i)) (bit i)
  have inject (i j) (eq : point i = point j) : i = j := by
    by_cases same : part i = part j
    · have bits : bit i = bit j := by
        apply Classical.byContradiction
        intro hb
        have comp : bit j = !bit i := by cases a : bit i <;> cases b : bit j <;> simp_all
        change edgeEnd _ _ _ = edgeEnd _ _ _ at eq
        rw [← same, comp] at eq
        exact (edgeFacts _ _ _).1 eq
      apply Fin.ext
      have := congrArg Fin.val same
      simp [part] at this
      simp [bit] at bits
      omega
    · have adjI := moved (part i) (bit i)
      have adjJ := moved (part j) (bit j)
      change (F 3).adj (point j) _ at adjJ
      rw [← eq] at adjJ
      exact False.elim (noThree (lin 3).1 (fixed (point i)) adjI adjJ
        (edgeFacts _ _ _).2.1
        (by rw [eq]; exact (edgeFacts _ _ _).2.1)
        (distinctEdges _ _ same _ _ _ _ eq))
  have nd : ((List.finRange 10).map point).Nodup :=
    (List.nodup_finRange 10).map point (fun _ _ ne eq => ne (inject _ _ eq))
  have le := nd.length_le_of_subset (l₂ := List.finRange 8) (by intro x _; simp)
  simp at le

end LinearArboricity.Solution
