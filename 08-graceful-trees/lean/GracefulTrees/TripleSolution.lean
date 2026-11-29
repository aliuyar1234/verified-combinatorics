import GracefulTrees.TripleJoining
import GracefulTrees.TripleTwoEnds

namespace GracefulTrees

open TripleLayout

private theorem fromLayout {n T P} (S : @TripleHubSpine n T)
    (G : Layout (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4) P)
    {z} (L : RootedLabeling {P with root := z}) : IsGraceful T := by
  obtain ⟨M,full⟩ := G.placement S
  exact graceful_of_realizesPattern L (M.realizes full L)

private theorem regularEnd {n T} (S : @TripleHubSpine n T) (pos : ∀ i, 0<S.length i)
    (ok : S.length 3≠2 ∨ S.length 4≠2)
    (rooted : Nonempty (RootedLabeling (internalThreeSpider (S.length 0) (S.length 1) S.m (S.length 2)))) :
    IsGraceful T := by
  obtain ⟨F,k,C,_⟩ := alpha_path_prescribed_zero _ _ ok
  obtain ⟨R⟩ := rooted
  obtain ⟨_,⟨L⟩⟩ := zero_alpha_join_labeling F (R.addPath S.l).zeroFirst k C rfl
  exact fromLayout S (joinedLayout (d:=S.length 3) (pos 0) (pos 1) S.hm (pos 2) S.hl (pos 4)) L

private theorem twoEnds {n T} (S : @TripleHubSpine n T) (ord : S.m≤S.l)
    (a : S.length 0=2) (b : S.length 1=2) (d : S.length 3=2) (e : S.length 4=2)
    (c : 0<S.length 2) : IsGraceful T := by
  obtain ⟨R⟩ := two_ends_middle_zero S.m S.l S.hm ord
  let Q := (two_ends_bridge S.m S.l).addPath (S.length 2)
  have G : Layout (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4) Q := by
    rw [a,b,d,e]; exact twoEndLayout _ _ _ S.hm S.hl c
  exact fromLayout S G (z:=Q.root) (R.addPath _)

private def exceptionalPattern (a b m c l d e : Nat) : RootedPattern :=
  {joinedTriple a b m c l d e with root := 0}

private theorem exceptional : Nonempty (RootedLabeling (exceptionalPattern 1 1 1 2 1 1 1)) := by
  let f (i : Fin 9) := (#[0,8,2,4,7,1,6,3,5] : Array (Fin 9))[i.val]!
  let Q := exceptionalPattern 1 1 1 2 1 1 1
  refine ⟨⟨f,?_,rfl,?_,?_⟩⟩
  · change ∀ i j : Fin 9, f i=f j → i=j; decide
  · change ∀ i : Fin 8, 0<edgeWeight (fun v => (f v).val) (Q.edge i); decide
  · change ∀ i j : Fin 8, edgeWeight (fun v => (f v).val) (Q.edge i)=
        edgeWeight (fun v => (f v).val) (Q.edge j) → i=j; decide

/-- The two orientations of the spine allow either exterior pair to be the
alpha path. The double two-edge pair and the obstructed unit pair use their
own complete labelings. -/
theorem three_hubs_of_internal_zero
    (core : ∀ a b m c : Nat, 0<a → 0<b → 0<m → 0<c →
      ¬(a=1 ∧ b=1 ∧ m=1 ∧ c=2) → Nonempty (RootedLabeling (internalThreeSpider a b m c))) :
    ∀ n (T : FinTree n), T.branchDegrees=[3,3,3] → IsGraceful T := by
  intro n T degrees
  obtain ⟨S⟩ := T.triple_hub_spine degrees
  have count : T.branchDegrees.length≤n := by
    simpa [FinTree.branchDegrees] using List.length_filter_le (fun v => decide (3≤T.deg v)) (List.finRange n)
  simp [degrees] at count
  have leaf := T.leaves_eq_excess (by omega); simp [degrees] at leaf
  have pos := S.lengths_positive (by omega)
  let V := S.reverse
  have vp := V.lengths_positive (by omega)
  obtain ⟨va,vb,vc,vd,ve⟩ := S.reverseLengths
  change V.length 0=S.length 3 at va
  change V.length 1=S.length 4 at vb
  change V.length 2=S.length 2 at vc
  change V.length 3=S.length 0 at vd
  change V.length 4=S.length 1 at ve
  have vm : V.m=S.l := rfl
  have vl : V.l=S.m := rfl
  by_cases both : S.length 0=2 ∧ S.length 1=2 ∧ S.length 3=2 ∧ S.length 4=2
  · by_cases ord : S.m≤S.l
    · exact twoEnds S ord both.1 both.2.1 both.2.2.1 both.2.2.2 (pos 2)
    · apply twoEnds V (by omega) (by omega) (by omega) (by omega) (by omega) (vp 2)
  by_cases left : S.length 0=1 ∧ S.length 1=1 ∧ S.m=1 ∧ S.length 2=2
  · by_cases right : S.length 3=1 ∧ S.length 4=1 ∧ S.l=1
    · have G := joinedLayout (d:=S.length 3) (pos 0) (pos 1) S.hm (pos 2) S.hl (pos 4)
      obtain ⟨F⟩ := exceptional
      apply fromLayout S G (z:=0)
      change RootedLabeling (exceptionalPattern (S.length 0) (S.length 1) S.m (S.length 2) S.l (S.length 3) (S.length 4))
      rw [left.1,left.2.1,left.2.2.1,left.2.2.2,right.1,right.2.1,right.2.2]
      exact F
    · apply regularEnd V vp (by omega)
      exact core _ _ _ _ (vp 0) (vp 1) V.hm (vp 2) (by omega)
  by_cases ok : S.length 3≠2 ∨ S.length 4≠2
  · exact regularEnd S pos ok (core _ _ _ _ (pos 0) (pos 1) S.hm (pos 2) left)
  · apply regularEnd V vp (by omega)
    exact core _ _ _ _ (vp 0) (vp 1) V.hm (vp 2) (by omega)

end GracefulTrees
