import AharoniBerger.SixBoardTransport
import AharoniBerger.SixBoard01256
import AharoniBerger.SixBoard01356
import AharoniBerger.SixBoard02156
import AharoniBerger.SixBoard02356
import AharoniBerger.SixBoard02546
import AharoniBerger.SixBoard10356
import AharoniBerger.SixBoard12056
import AharoniBerger.SixBoard12356
import AharoniBerger.SixBoard12546
import AharoniBerger.SixBoardOrbit0
import AharoniBerger.SixBoardOrbit1
import AharoniBerger.SixBoardOrbit2
import AharoniBerger.SixBoardOrbit3
import AharoniBerger.SixBoardOrbit4
import AharoniBerger.SixBoardOrbit5
import AharoniBerger.SixBoardOrbit6

namespace AharoniBerger.SixBoard

private theorem cases_checked : ∀ v ∈ patternList, Handles (anchors v) := by
  intro v h
  simp only [patternList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case01256
  · exact case01356
  · exact case02156
  · exact case02356
  · exact case02546
  · exact case10356
  · exact case12056
  · exact case12356
  · exact case12546

private theorem classified (p : Fin 5 → Fin 7) (hp : Function.Injective p) : Classified p := by
  have all : ∀ a b c d e, Function.Injective (tuple a b c d e) → Classified (tuple a b c d e) := by
    apply forall7
    · exact fun b c d e => matches_sound (orbit0 b c d e)
    · exact fun b c d e => matches_sound (orbit1 b c d e)
    · exact fun b c d e => matches_sound (orbit2 b c d e)
    · exact fun b c d e => matches_sound (orbit3 b c d e)
    · exact fun b c d e => matches_sound (orbit4 b c d e)
    · exact fun b c d e => matches_sound (orbit5 b c d e)
    · exact fun b c d e => matches_sound (orbit6 b c d e)
  have eq : tuple (p 0) (p 1) (p 2) (p 3) (p 4) = p := by
    funext i
    revert i
    simp +decide [Fin.forall_fin_succ,tuple]
  exact eq ▸ all (p 0) (p 1) (p 2) (p 3) (p 4) (eq.symm ▸ hp)

end AharoniBerger.SixBoard

namespace AharoniBerger.Solution

/-- Six perfect matchings on a common seven-by-seven board have a rainbow,
including when several colors use the same edge. -/
theorem rainbow_six_on_square (F : MatchingFamily 6 7 7 7) : F.HasRainbowMatching :=
  SixBoard.square_of_cases SixBoard.cases_checked SixBoard.classified F

end AharoniBerger.Solution
