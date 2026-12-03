import InducibilityP4.SevenBookPSD
import InducibilityP4.SevenPSD
import InducibilityP4.SevenActionChecksInterface

namespace InducibilityP4.Seven

private theorem dimensions : ∀ i : Fin 21,
    (Data.squares[i.val]?).map SquareData.flags = some (Data.blockDim i.val) := by decide +kernel

/-- Every tag read from a sampled flag selects an actual column of the matching Gram matrix. -/
theorem reachable {t r width : Nat}
    (law : Actions.Laws Data.book t r width (ActionChecks.tables t)) (G : FinGraph n)
    (R L : List (Fin n)) (hr : R.length=t) (hl : L.length=r) :
    PSD.ValidTag Data.squares (Data.book.tag t (flagCode G.adj (R ++ L))) := by
  let i := Data.book.tag t (flagCode G.adj (R ++ L))
  have allowed : ActionChecks.Allowed t (Actions.rootBits G.adj R) i := law.allowed_flag G R L hr hl
  have equal := dimensions ⟨i/128,allowed.2.1⟩
  obtain ⟨s,hs,hw⟩ := Option.map_eq_some_iff.mp equal
  refine ⟨s,hs,?_⟩
  change i%128 < s.flags
  rw [hw]
  exact allowed.2.2

end InducibilityP4.Seven
