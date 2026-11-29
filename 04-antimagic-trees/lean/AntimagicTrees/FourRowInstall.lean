import AntimagicTrees.FourFlexible

namespace AntimagicTrees

theorem gracefulAt_of_addressed_row {q} (T : FinTree q) (r : Fin q) (large : 57≤q)
    (odd : q%2=1) (gs : FourGroups) (spare : Nat) (C : SignedCore 4)
    (ok : FitsFourProfile gs spare C) (site : Fin 4 → Fin q) (apart : ∀ i, site i≠r)
    (si : ∀ i j, site i=site j → i=j) (unary : ∀ i, (children T r (site i)).length=1)
    (slots : FourSlots q) (layout : slots.map Prod.snd=fourProfileCapacity gs spare)
    (owner : ∀ s∈slots, ∀ i, s.2.1=some i → s.1=site i)
    (pin : ∀ s∈slots, ∀ i∈s.2.2.1, s.1=parent T r (site i))
    (capacity : ∀ v, slotLoad slots v≤(children T r v).length ∧
      (children T r v).length-slotLoad slots v≠1) : GracefulAt T r :=
  gracefulAt_of_flexible_row T r large odd gs spare C (four_flexible_of_fits ok) site apart si unary
    slots layout owner pin capacity

end AntimagicTrees
