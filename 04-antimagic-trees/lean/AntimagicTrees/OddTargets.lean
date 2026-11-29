import AntimagicTrees.ChainTrees
import AntimagicTrees.Targets

namespace AntimagicTrees

theorem protected_plan_at {q} (T : FinTree q) (r a b : Fin q) (odd : q%2=1)
    (ar : a≠r) (br : b≠r) (ab : a≠b) (sh : GadgetShape) (L : SitePlan T r a b sh)
    (protect : parent T r a = parent T r b → parent T r a=r ∧ 3≤(children T r r).length) :
    GracefulAt T r := by
  apply install_swap_plan_at T r a b sh ar br ab odd L
  by_cases n : q=11
  · subst q
    by_cases narrow : sh=.twoPairs
    · subst sh
      have pb : parent T r b=L.p := by simpa using L.parentB
      have ⟨atRoot,big⟩ := protect (L.parentA.trans pb.symm)
      have pr := L.parentA.symm.trans atRoot
      let res v := reservedSlots a b L.p L.s L.h v .twoPairs
      have spec (v) : res v=(if v=a then 1 else 0)+(if v=b then 1 else 0)+(if v=r then 2 else 0) := by
        simp [res,reservedSlots,widths,pr]
      let F := putBlocks [(a,[1]),(b,[1]),(r,[1,1])]
      have same v : (F v).length=res v := by rw [spec]; simp [F,putBlocks]; grind
      have size := (putBlocks_perm [(a,[1]),(b,[1]),(r,[1,1])]).length_eq
      change ((List.finRange 11).flatMap F).length=4 at size
      rw [List.length_flatMap] at size
      simp only [same] at size
      have account := capacity_accounting T r res 2 size (fun v => (L.capacity v).1) (fun v => (L.capacity v).2)
      have pos : 0<pairSlots ((children T r r).length-res r) := by
        have e := L.twoEven rfl; rw [pr] at e
        simp [spec,Ne.symm ar,Ne.symm br,pairSlots]; omega
      exact .inr (.inr (account.2.2 rfl rfl ⟨r,pos⟩))
    · exact .inr (.inl narrow)
  · exact .inl n

theorem two_children_data {q} (T : FinTree q) (a b : Fin q) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b) (r : Fin q) (hr : 3≤T.deg r) :
    a≠r ∧ b≠r ∧ 3≤(children T r r).length ∧
    (children T r a).length=1 ∧ (children T r b).length=1 ∧
    ∀ v, v≠a → v≠b → (children T r v).length≠1 := by
  have da := (ds a).2 (.inl rfl); have db := (ds b).2 (.inr rfl)
  have ar : a≠r := fun e => by rw [e] at da; omega
  have br : b≠r := fun e => by rw [e] at db; omega
  have aa := degree_children T r a; have bb := degree_children T r b; have rr := degree_children T r r
  simp [ar] at aa; simp [br] at bb; simp at rr
  refine ⟨ar,br,by omega,by omega,by omega,?_⟩
  intro v va vb hc
  have d := ds v
  have f := degree_children T r v
  by_cases vr : v=r
  · subst v; omega
  · simp [hc,vr] at f; omega

theorem branch_zero_two {q} (T : FinTree q) (odd : q%2=1) (large : 5≤q) (a b : Fin q)
    (ab : a≠b) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b) (na : T.adj a b=false) :
    ∃ r, 3≤T.deg r ∧ GracefulAt T r := by
  have rootChoice : ∃ r, 3≤T.deg r ∧
      (parent T r a=parent T r b → parent T r a=r) := by
    by_cases existsC : ∃ w, T.adj w a=true ∧ T.adj w b=true
    · obtain ⟨w,wa,wb⟩ := existsC
      have wa' : w≠a := by intro e; subst w; simp [T.loopless] at wa
      have wb' : w≠b := by intro e; subst w; simp [T.loopless] at wb
      have pwa := parent_of_root_neighbor T w a wa' wa
      have pwb := parent_of_root_neighbor T w b wb' wb
      have ch : [a,b].length≤(children T w w).length := by
        have ma := (member_child T w w a).2 ⟨Ne.symm wa',pwa⟩
        have mb := (member_child T w w b).2 ⟨Ne.symm wb',pwb⟩
        have e := (List.perm_cons_erase ma).length_eq
        have pos := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm ab)).2 mb)
        simp at e ⊢; omega
      have size := degree_children T w w; simp at ch size
      have d := ds w
      exact ⟨w,by omega,fun _ => pwa⟩
    · obtain ⟨r,hr⟩ := branch_for_two T large a b ab ds
      have z := two_children_data T a b ds r hr
      refine ⟨r,hr,fun eq => False.elim (existsC ⟨parent T r a,(parent_spec T r a z.1).1,?_⟩)⟩
      rw [eq]; exact (parent_spec T r b z.2.1).1
  obtain ⟨r,high,protect⟩ := rootChoice
  obtain ⟨ar,br,root,aa,bb,regular⟩ := two_children_data T a b ds r high
  obtain ⟨sh,hp⟩ := choose_swap_plan T r a b odd ar br ab aa bb regular na
  rcases hp with p | p
  · exact ⟨r,high,protected_plan_at T r a b odd ar br ab sh (Classical.choice p) (fun e => ⟨protect e,root⟩)⟩
  · exact ⟨r,high,protected_plan_at T r b a odd br ar (Ne.symm ab) sh (Classical.choice p)
      (fun e => ⟨e.trans (protect e.symm),root⟩)⟩


theorem odd_exactly_two {q} (T : FinTree q) (odd : q%2=1) (count : T.deg2Count=2) : IsEdgeGraceful T := by
  by_cases small : q≤3
  · by_cases n : q=1
    · subst q; exact edgeGraceful_one T
    · have n : q=3 := by omega
      subst q; exact edgeGraceful_three T
  have large : 5≤q := by omega
  obtain ⟨a,b,ab,ds⟩ := named_two T count
  by_cases adj : T.adj a b=true
  · obtain ⟨r,hr,side⟩ := outer_branch T large a b ab ds adj
    obtain ⟨ar,br,root,aa,bb,regular⟩ := two_children_data T a b ds r hr
    rcases side with ha | hb
    · have pa := parent_of_root_neighbor T r a (Ne.symm ar) ha
      have pb : parent T r b=a := by rcases adjacent_orientation T r a b adj with h | h <;> grind
      exact edgeGraceful_adjacent_at_root T r a b odd ar br ab pa pb root aa bb regular
    · have pb := parent_of_root_neighbor T r b (Ne.symm br) hb
      have pa : parent T r a=b := by rcases adjacent_orientation T r a b adj with h | h <;> grind
      exact edgeGraceful_adjacent_at_root T r b a odd br ar (Ne.symm ab) pb pa root bb aa
        (fun v vb va => regular v va vb)
  · have na : T.adj a b=false := by cases e : T.adj a b <;> simp_all
    obtain ⟨_,_,zero⟩ := branch_zero_two T odd large a b ab ds na
    exact zero.edgeGraceful

theorem meng_odd_at_most_two : Target_Meng2026_OddAtMostTwoDeg2 := by
  intro q _ odd T bound
  by_cases ct : T.deg2Count=2
  · exact odd_exactly_two T odd ct
  · exact odd_at_most_one T odd (by omega)

theorem odd_at_most_three : Target_OddTrees_AtMostThreeDeg2 := by
  intro q hq odd T bound
  by_cases ct : T.deg2Count=3
  · by_cases eleven : q=11
    · subst q; exact eleven_exactly_three T ct
    · exact odd_exactly_three_except_eleven T odd ct eleven
  · exact meng_odd_at_most_two q hq odd T (by omega)

end AntimagicTrees
