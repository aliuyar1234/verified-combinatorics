import CaccettaHaggkvist.FlagFlow

namespace CaccettaHaggkvist.FlagCertificate
open Density
set_option maxRecDepth 20000
def every (f : E → Bool) := f .z && f .f && f .b
theorem every_spec (f : E → Bool) (h : every f = true) (e : E) : f e = true := by
  cases e <;> simp_all [every]
def check10 (ab ac ad ae bc bd be cd ce de : E) : Bool := bad ⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩ || decide (adjusted ⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩ < 0)
def check9 (ab ac ad ae bc bd be cd ce : E) : Bool := every fun de => check10 ab ac ad ae bc bd be cd ce de
def check8 (ab ac ad ae bc bd be cd : E) : Bool := every fun ce => check9 ab ac ad ae bc bd be cd ce
def check7 (ab ac ad ae bc bd be : E) : Bool := every fun cd => check8 ab ac ad ae bc bd be cd
def check6 (ab ac ad ae bc bd : E) : Bool := every fun be => check7 ab ac ad ae bc bd be
def check5 (ab ac ad ae bc : E) : Bool := every fun bd => check6 ab ac ad ae bc bd
end CaccettaHaggkvist.FlagCertificate
