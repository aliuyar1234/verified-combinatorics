import AntimagicTrees.EvenForest
import AntimagicTrees.EvenChain

namespace AntimagicTrees

private theorem minimum_branch {n} (T : FinTree n) (large : 6≤n) (count : T.deg2Count=3) :
    ∃ r, 3≤T.deg r ∧ ∀ v, 3≤T.deg v → T.deg r≤T.deg v := by
  have ex : ∃ r, 3≤T.deg r := by
    apply Classical.byContradiction; intro no
    have le (v) : T.deg v≤2 := by have h : ¬3≤T.deg v := fun hv => no ⟨v,hv⟩; omega
    have cap (xs : List (Fin n)) : (xs.map T.deg).sum≤xs.length+(xs.filter fun v => T.deg v==2).length := by
      induction xs with
      | nil => simp
      | cons v xs ih => have := le v; by_cases e : T.deg v=2 <;> simp [e] <;> omega
    have sum := cap (List.finRange n)
    rw [degree_sum T ⟨0,by omega⟩,List.length_finRange] at sum
    change 2*(n-1)≤n+T.deg2Count at sum; omega
  let P := fun k => ∃ v, 3≤T.deg v ∧ T.deg v=k
  obtain ⟨x,hx⟩ := ex
  have least (k) (hk : P k) : ∃ m, P m ∧ ∀ j, P j → m≤j := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases lower : ∃ j, j<k ∧ P j
      · obtain ⟨j,hj,h⟩ := lower; exact ih j hj h
      · exact ⟨k,hk,fun j hp => Nat.le_of_not_lt (fun lt => lower ⟨j,lt,hp⟩)⟩
  obtain ⟨m,⟨r,hr,eq⟩,min⟩ := least _ ⟨x,hx,rfl⟩
  exact ⟨r,hr,fun v hv => eq ▸ min _ ⟨v,hv,rfl⟩⟩

private theorem sorted_three {n} (T : FinTree n) (r : Fin n) (count : T.deg2Count=3) :
    ∃ a b c, [a,b,c].Nodup ∧ depth T r a≤depth T r b ∧ depth T r b≤depth T r c ∧
      ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c := by
  obtain ⟨x,y,z,xy,xz,yz,_,root,ones⟩ := choose_three_root T count
  have ns v : T.deg v=2 ↔ v=x ∨ v=y ∨ v=z := by
    have d := degree_children T x v
    by_cases e : v=x
    · subst v; simp [root] at d; simp [d]
    · simp [e] at d; have := ones v; grind
  have order (a b c : Fin n) (nd : [a,b,c].Nodup) (dab : depth T r a≤depth T r b)
      (dbc : depth T r b≤depth T r c) (ds : ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c) :
      ∃ a b c, [a,b,c].Nodup ∧ depth T r a≤depth T r b ∧ depth T r b≤depth T r c ∧
        ∀ v, T.deg v=2 ↔ v=a ∨ v=b ∨ v=c := ⟨a,b,c,nd,dab,dbc,ds⟩
  by_cases h1 : depth T r x≤depth T r y <;> by_cases h2 : depth T r x≤depth T r z <;>
    by_cases h3 : depth T r y≤depth T r z
  all_goals first
    | omega
    | (apply order x y z <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))
    | (apply order x z y <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))
    | (apply order y x z <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))
    | (apply order y z x <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))
    | (apply order z x y <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))
    | (apply order z y x <;> first | omega | (intro v; rw [ns]; grind) | (simp; grind))

theorem even_exactly_three {q} (T : FinTree (q+1)) (odd : q%2=1) (size : 5≤q)
    (count : T.deg2Count=3) : IsAntimagic T := by
  obtain ⟨r,high,min⟩ := minimum_branch T (by omega) count
  obtain ⟨a,b,c,nd,dab,dbc,ns⟩ := sorted_three T r count
  have nd' := nd; simp at nd'
  have dr := ns r
  have one (v) (dv : T.deg v=2) : ∃ w, children T r v=[w] := by
    have vr : v≠r := by grind
    have d := degree_children T r v; simp [vr] at d
    exact singleton_of_length _ (by omega)
  have da := (ns a).2 (.inl rfl)
  have db := (ns b).2 (.inr (.inl rfl))
  have dc := (ns c).2 (.inr (.inr rfl))
  obtain ⟨x,ax⟩ := one a da
  obtain ⟨y,by'⟩ := one b db
  obtain ⟨z,cz⟩ := one c dc
  have deeper v w (cw : children T r v=[w]) : depth T r v<depth T r w := by
    have h := (member_child T r v w).1 (by simp [cw])
    have lt := (parent_spec T r w h.1).2; rwa [h.2] at lt
  have childrenEq (v w k : Fin (q+1)) (dv : depth T r v≤depth T r w)
      (cw : children T r v=[k]) (adj : T.adj v w=true) : k=w := by
    rcases adjacent_orientation T r v w adj with e | ⟨pw,lt⟩
    · omega
    · have wr : w≠r := by intro eq; subst w; simp [parent] at pw; rw [←pw] at lt; omega
      have mem := (member_child T r v w).2 ⟨wr,pw⟩; rw [cw] at mem; exact (List.mem_singleton.mp mem).symm
  have diff (w) (notTwo : T.deg w≠2) : T.deg r≠T.deg w+1 := by
    by_cases hw : 3≤T.deg w
    · have := min w hw; omega
    · omega
  by_cases adjAB : T.adj a b=true
  · have xb := childrenEq a b x dab ax adjAB
    by_cases adjBC : T.adj b c=true
    · have yc := childrenEq b c y dbc by' adjBC
      exact even_chain_three T odd r a b c nd ns high (xb ▸ ax) (yc ▸ by')
    · have noAC : T.adj a c=false := by
        cases eq : T.adj a c with
        | false => rfl
        | true => have xc := childrenEq a c x (Nat.le_trans dab dbc) ax eq; grind
      have lt := deeper b y by'
      have hmem := (member_child T r b y).1 (by simp [by'])
      have dy : T.deg y≠2 := by
        intro eq; have e := (ns y).1 eq
        have h := (parent_spec T r y hmem.1).1; rw [hmem.2] at h
        grind
      apply even_forest T odd r a c b y (by simp; grind) (fun v => by rw [ns]; grind) high by' dy noAC (diff y dy)
  · have lt := deeper c z cz
    have dz : T.deg z≠2 := by intro e; have h := (ns z).1 e; grind
    exact even_forest T odd r a b c z nd ns high cz dz (by cases e : T.adj a b <;> grind) (diff z dz)

theorem all_at_most_three : Target_AllTrees_AtMostThreeDeg2 := by
  intro n size T count
  by_cases parity : n%2=1
  · exact isEdgeGraceful_implies_isAntimagic (odd_at_most_three n (by omega) parity T count)
  by_cases two : T.deg2Count≤2
  · exact even_at_most_two n (by omega) (by omega) T two
  by_cases four : n=4
  · subst n; exact antimagic_four T
  cases n with
  | zero => omega
  | succ q => exact even_exactly_three T (by omega) (by omega) (by omega)

end AntimagicTrees
