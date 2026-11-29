import LinearArboricity.Factors

namespace LinearArboricity.Solution

/-- The subgraph induced by vertices with more than d neighbors. -/
def highCore {n} (G : SimpleGraph n) (d : Nat) : SimpleGraph n where
  adj u v := G.adj u v ∧ d < (neighbors G u).length ∧ d < (neighbors G v).length
  symm := fun _ _ h => ⟨G.symm _ _ h.1,h.2.2,h.2.1⟩
  loopless := fun _ h => G.loopless _ h.1

/-- In a bipartite graph of maximum degree 2d, every monochromatic cycle can
be confined to the high-degree core. An acyclic core therefore gives d forests. -/
theorem lac_bipartite_acyclic_core {n d} (G : SimpleGraph n) (pos : 0 < d)
    (deg : DegreeAtMost G (2*d)) (bip : Bipartite G) (core : ¬ HasCycle (highCore G d)) :
    LinearArboricityAtMost G d := by
  classical
  obtain ⟨side,op⟩ := bip
  let N := neighbors G
  have mem u v : v ∈ N u ↔ G.adj u v := by simp [N,neighbors]
  have size u : (N u).length ≤ 2*d := by
    obtain ⟨L,sz,inc⟩ := deg u
    exact Nat.le_trans (List.Nodup.length_le_of_subset (show (N u).Nodup from (List.nodup_finRange n).filter _)
      (l₂ := L) (fun _ h => inc _ ((mem ..).mp h))) sz
  let port u v := ((N u).idxOf v ≥ d : Bool)
  let R (a b : Fin n × Bool) := side a.1 = false ∧ side b.1 = true ∧ G.adj a.1 b.1 ∧
    port a.1 b.1 = a.2 ∧ port b.1 a.1 = b.2
  let labels := (List.finRange n).flatMap fun u => [(u,false),(u,true)]
  have all (p : Fin n × Bool) : p ∈ labels := by obtain ⟨u,b⟩ := p; cases b <;> simp [labels]
  let slots (a : Fin n × Bool) := (if a.2 then (N a.1).drop d else (N a.1).take d).map fun v => (v,port v a.1)
  have len a : (slots a).length ≤ d := by
    simp only [slots,List.length_map]; split <;> simp <;> have := size a.1 <;> omega
  have includes a u (h : G.adj a.1 u) (p : port a.1 u = a.2) : (u,port u a.1) ∈ slots a := by
    apply List.mem_map.mpr
    refine ⟨u,?_,rfl⟩
    let j := (N a.1).idxOf u
    have bound : j < (N a.1).length := List.idxOf_lt_length_of_mem ((mem ..).mpr h)
    have atJ : (N a.1)[j] = u := List.getElem_idxOf bound
    split <;> rename_i tag
    · have lo : d ≤ j := by simpa [←p,port,j] using tag
      have index : j-d < ((N a.1).drop d).length := by simp; omega
      exact List.mem_iff_getElem.mpr ⟨j-d,index,by simp [show d+(j-d) = j by omega,atJ]⟩
    · have lo : j < d := by dsimp only [port] at p; dsimp only [j]; grind
      have index : j < ((N a.1).take d).length := by simp; omega
      exact List.mem_iff_getElem.mpr ⟨j,index,by simp [atJ]⟩
  obtain ⟨c,left,right⟩ := FactorProof.colorRelation labels labels all all R pos
    (fun a => ⟨slots a,len _,by rintro ⟨v,b⟩ h; have e : port v a.1 = b := h.2.2.2.2; rw [← e]; exact includes a v h.2.2.1 h.2.2.2.1⟩)
    (fun b => ⟨slots b,len _,by rintro ⟨u,a⟩ h; have e : port u b.1 = a := h.2.2.2.1; rw [← e]; exact includes b u (G.symm _ _ h.2.2.1) h.2.2.2.2⟩)
  let paint u v := if side u then c (v,port v u) (u,port u v) else c (u,port u v) (v,port v u)
  have sym u v (h : G.adj u v) : paint u v = paint v u := by
    have ne := op _ _ h; cases a : side u <;> cases b : side v <;> simp only [paint,a,b,Bool.false_eq_true,ite_false,ite_true] <;> grind
  have unique u v w (hv : G.adj u v) (hw : G.adj u w) (same : port u v = port u w)
      (eq : paint u v = paint u w) : v = w := by
    have nv := op _ _ hv
    have nw := op _ _ hw
    cases su : side u
    · have bv : side v = true := by cases e : side v <;> grind
      have bw : side w = true := by cases e : side w <;> grind
      exact congrArg Prod.fst (left (u,port u w) (v,port v u) (w,port w u)
        ⟨su,bv,hv,same,rfl⟩ ⟨su,bw,hw,rfl,rfl⟩ (by simpa [paint,su,same] using eq))
    · have bv : side v = false := by cases e : side v <;> grind
      have bw : side w = false := by cases e : side w <;> grind
      exact congrArg Prod.fst (right (u,port u w) (v,port v u) (w,port w u)
        ⟨bv,su,G.symm _ _ hv,rfl,same⟩ ⟨bw,su,G.symm _ _ hw,rfl,rfl⟩ (by simpa [paint,su,same] using eq))
  let F (i : Fin d) : SimpleGraph n := {
    adj u v := G.adj u v ∧ paint u v = i
    symm := fun _ _ h => ⟨G.symm _ _ h.1,(sym _ _ h.1).symm.trans h.2⟩
    loopless := fun _ h => G.loopless _ h.1 }
  refine ⟨F,?_,fun _ _ _ h => h.1,fun _ _ _ _ a b => a.2.symm.trans b.2,fun _ _ h => ⟨_,h,rfl⟩⟩
  intro i; constructor
  · intro u
    let eligible b v := (F i).adj u v ∧ port u v = b
    let get b := if h : ∃ v, eligible b v then h.choose else u
    refine ⟨[get false,get true],by simp,?_⟩
    intro v h
    have ex : ∃ w, eligible (port u v) w := ⟨v,h,rfl⟩
    have choice := unique u _ _ ex.choose_spec.1.1 h.1 ex.choose_spec.2 (ex.choose_spec.1.2.trans h.2.symm)
    have eq : get (port u v) = v := by simp [get,ex,choice]
    cases e : port u v <;> rw [e] at eq <;> simp [eq]
  · rintro ⟨k,hk,w,inj,adj⟩
    have high j : d < (N (w j)).length := by
      apply Nat.lt_of_not_ge; intro small
      obtain ⟨a,b,ha,hb,ne⟩ := cycle_indices hk w inj adj j
      have low z (h : G.adj (w j) z) : port (w j) z = false := by
        have lt := List.idxOf_lt_length_of_mem ((mem ..).mpr h)
        simp [port]; omega
      exact ne (unique _ _ _ ha.1 hb.1 ((low _ ha.1).trans (low _ hb.1).symm) (ha.2.trans hb.2.symm))
    exact core ⟨k,hk,w,inj,fun j => ⟨(adj j).1,high _,high _⟩⟩

end LinearArboricity.Solution
