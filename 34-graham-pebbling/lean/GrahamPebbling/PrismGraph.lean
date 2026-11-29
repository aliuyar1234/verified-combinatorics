import GrahamPebbling.FactorCheck

namespace GrahamPebbling

def edgeGraph : FinGraph 2 where
  adj u v := decide (u ≠ v)
  symm u v := by by_cases e : u=v <;> simp [e, Ne.symm]
  loopless _ := by simp
abbrev lemkePrism := edgeGraph.cartesianProd lemke
def inner (u : Fin 8) : Fin 16 := ⟨u.val,by omega⟩
def outer (u : Fin 8) : Fin 16 := ⟨8+u.val,by omega⟩

end GrahamPebbling
