import AntimagicTrees.FourGeometryCommon
import AntimagicTrees.FourCompleteRows
import AntimagicTrees.FourFlexible

namespace AntimagicTrees

theorem complete_at_physical_layout {q} (T : FinTree q) (r : Fin q) (odd : q%2=1)
    (L : FourPhysicalLayout T r)
    (cover : ∀ p t, t%2=0 → fourFixedSize L.groups+2*p+3*t=q-1 →
      ∃ R : FourCompleteRow, R.Valid q (fourFullCaps L.groups p t)) : GracefulAt T r := by
  obtain ⟨p,t,extra,even,extras,filled⟩ := four_full_slots T r odd L.base L.point
  let f := (L.base.map fun s => s.2.2.2).sum%2
  have fixed : fourFixedCaps L.groups=L.base.map Prod.snd++List.replicate f (none,[],3) := by
    unfold fourFixedCaps
    rw [L.layout 2 (by simp)]
    let B := L.base.map Prod.snd++List.replicate f (none,[],3)
    change ((B++[(none,[],2),(none,[],2)]).dropLast).dropLast=B
    rw [show B++[(none,[],2),(none,[],2)]=(B++[(none,[],2)])++[(none,[],2)] by simp]
    simp
  let slots := L.base++extra
  have layout : slots.map Prod.snd=fourFullCaps L.groups p t := by
    simp [slots,fourFullCaps,fixed,extras,f,List.append_assoc]
  have account : fourFixedSize L.groups+2*p+3*t=q-1 := by
    have total := slotLoad_sum slots
    have he : slotLoad slots=(fun v => (children T r v).length) := funext filled
    rw [he,children_total] at total
    have mapped := congrArg (fun caps : List FourCapacity => (caps.map fun c => c.2.2).sum) layout
    simp [List.map_map,Function.comp_def,fourFullCaps,List.sum_append,List.map_replicate,
      List.sum_replicate_nat] at mapped
    unfold fourFixedSize
    omega
  obtain ⟨R,valid⟩ := cover p t even account
  have aux s (hs : s∈extra) : s.2.1=none ∧ s.2.2.1=[] := by
    have hm : s.2∈extra.map Prod.snd := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [extras] at hm
    rcases List.mem_append.mp hm with h|h
    · rcases List.mem_append.mp h with h|h <;> rw [(List.mem_replicate.mp h).2] <;> decide
    · rw [(List.mem_replicate.mp h).2]; decide
  refine gracefulAt_of_complete_row T r L.site L.away L.inj L.unary slots ?_ ?_
    filled R (layout ▸ valid)
  · intro s hs i own
    rcases List.mem_append.mp hs with h|h
    · exact L.owner _ h _ own
    · rw [(aux s h).1] at own; contradiction
  · intro s hs i pin
    rcases List.mem_append.mp hs with h|h
    · exact L.pins _ h _ pin
    · simp [(aux s h).2] at pin

theorem large_at_physical_layout {q} (T : FinTree q) (r : Fin q) (odd : q%2=1) (large : 57≤q)
    (L : FourPhysicalLayout T r)
    (cover : ∀ s∈[2,3], ∃ C, FitsFlexibleFour L.groups s C) : GracefulAt T r := by
  obtain ⟨spare,spareMem,extra,extraCaps,capacity⟩ := four_extend_slots T r odd large L.base
    (fun v => (L.point v).1) (fun v => (L.point v).2) L.budget
  obtain ⟨C,ok⟩ := cover spare spareMem
  apply gracefulAt_of_flexible_row T r large odd _ spare C ok L.site L.away L.inj L.unary (L.base++extra)
  · rw [L.layout spare spareMem,List.map_append,extraCaps,List.append_assoc]
  · intro s hs i own
    rcases List.mem_append.mp hs with h|h
    · exact L.owner s h i own
    · have hm : s.2∈extra.map Prod.snd := List.mem_map.mpr ⟨s,h,rfl⟩
      rw [extraCaps] at hm
      rcases List.mem_append.mp hm with first|later
      · have he := (List.mem_replicate.mp first).2; rw [he] at own; contradiction
      · simp at later; simp [later] at own
  · intro s hs i pin
    rcases List.mem_append.mp hs with h|h
    · exact L.pins s h i pin
    · have hm : s.2∈extra.map Prod.snd := List.mem_map.mpr ⟨s,h,rfl⟩
      rw [extraCaps] at hm
      rcases List.mem_append.mp hm with first|later
      · have he := (List.mem_replicate.mp first).2; simp [he] at pin
      · simp at later; simp [later] at pin
  · exact capacity

end AntimagicTrees
