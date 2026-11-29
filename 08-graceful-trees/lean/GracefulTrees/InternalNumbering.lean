import GracefulTrees.InternalCertificates
import GracefulTrees.ShiftedInnerBlock

namespace GracefulTrees

private def reindex {P Q : RootedPattern} (F : RootedLabeling Q) (size : P.size=Q.size)
    (v : Fin (P.size+1) → Fin (Q.size+1)) (e : Fin P.size → Fin Q.size)
    (vinj : ∀ i j, v i=v j → i=j) (einj : ∀ i j, e i=e j → i=j)
    (root : v P.root=Q.root)
    (edges : ∀ i, let p := P.edge i; let q := Q.edge (e i)
      (v p.1=q.1 ∧ v p.2=q.2) ∨ (v p.1=q.2 ∧ v p.2=q.1)) :
    RootedLabeling P := by
  let f (i) : Fin (P.size+1) := Fin.cast (by omega) (F.label (v i))
  have weight (i) : edgeWeight (fun x => (f x).val) (P.edge i) =
      edgeWeight (fun x => (F.label x).val) (Q.edge (e i)) := by
    obtain h | h := edges i <;> simp only [edgeWeight,f,Fin.val_cast,h.1,h.2]
    unfold absDiff; split <;> split <;> omega
  exact ⟨f,fun i j eq => vinj _ _ (F.inj _ _ (Fin.ext (congrArg (fun z : Fin (P.size+1) => z.val) eq))),
    Fin.ext (by change (F.label (v P.root)).val=0; rw [root,F.zero]; rfl),
    fun i => (weight i).symm ▸ F.positive _,fun i j eq =>
      einj _ _ (F.distinct _ _ ((weight i).symm.trans (eq.trans (weight j))))⟩

private theorem bridge_indices (d e p : Nat) (u : Fin (d+e+1)) :
    let Q := (junctionPath d e).bridge (junctionPath p 0) u 0
    ∀ i : Fin Q.size,
      (Q.edge i).1.val = (if i.val=d+e then u.val else i.val) ∧ (Q.edge i).2.val=i.val+1 := by
  intro Q i
  induction i using (Fin.addCases (m:=d+e+1) (n:=p)) with
  | left i =>
    induction i using Fin.lastCases with
    | last => simp [Q,RootedPattern.bridge]
    | cast i =>
      have h : i.val≠d+e := by have := i.isLt; omega
      simp [Q,RootedPattern.bridge,h]
  | right i =>
    have h : d+e+1+i.val≠d+e := by omega
    simp [Q,RootedPattern.bridge,h]; omega

/-- Reorder a main path with a bridged exterior arm into hub-first spider order.
The main path can be numbered starting at either of its ends. -/
theorem internal_zero_of_exterior_path (a p m c : Nat) (hm : 0<m) (flip : Bool) :
    let d := if flip then a+m else c
    let e := if flip then c else a+m
    let u : Fin (d+e+1) := ⟨if flip then a else c+m,by cases flip <;> simp [d,e] <;> omega⟩
    Nonempty (RootedLabeling ((junctionPath d e).bridge (junctionPath p 0) u 0)) →
    Nonempty (RootedLabeling (internalThreeSpider a (p+1) m c)) := by
  intro d e u ⟨F⟩
  let P := internalThreeSpider a (p+1) m c
  let Q := (junctionPath d e).bridge (junctionPath p 0) u 0
  let idx (i : Nat) := if i≤a then (if flip then a-i else c+m+i)
    else if i≤a+(p+1) then c+m+a+(i-a)
    else if flip then a+(i-(a+(p+1))) else c+m-(i-(a+(p+1)))
  let edgeIdx (i : Nat) := if i<a then (if flip then a-1-i else c+m+i)
    else if i<a+(p+1) then c+m+a+(i-a)
    else if flip then a+(i-(a+(p+1))) else c+m-1-(i-(a+(p+1)))
  let v (i : Fin (P.size+1)) : Fin (Q.size+1) := ⟨idx i.val,by
    have h : i.val<a+(p+1)+(m+c)+1 := i.isLt
    change idx _<d+e+1+p+0+1
    cases flip <;> simp [idx,d,e] <;> (repeat' split) <;> omega⟩
  let k (i : Fin P.size) : Fin Q.size := ⟨edgeIdx i.val,by
    have h : i.val<a+(p+1)+(m+c) := i.isLt
    change edgeIdx _<d+e+1+p+0
    cases flip <;> simp [edgeIdx,d,e] <;> (repeat' split) <;> omega⟩
  refine ⟨reindex F (P:=P) (Q:=Q) (by cases flip <;> simp [P,Q,d,e] <;> omega) v k ?_ ?_ ?_ ?_⟩
  · intro i j h
    have hi : i.val<a+(p+1)+(m+c)+1 := i.isLt
    have hj : j.val<a+(p+1)+(m+c)+1 := j.isLt
    have eq : idx i.val=idx j.val := congrArg Fin.val h
    apply Fin.ext; cases flip <;> simp [idx] at eq <;> (repeat' split at eq) <;> omega
  · intro i j h
    have hi : i.val<a+(p+1)+(m+c) := i.isLt
    have hj : j.val<a+(p+1)+(m+c) := j.isLt
    have eq : edgeIdx i.val=edgeIdx j.val := congrArg Fin.val h
    apply Fin.ext; cases flip <;> simp [edgeIdx] at eq <;> (repeat' split at eq) <;> omega
  · apply Fin.ext
    change idx (a+(p+1)+m)=d
    cases flip <;> simp [idx,d] <;> (repeat' split) <;> omega
  · intro i
    have hi : i.val<a+(p+1)+(m+c) := i.isLt
    obtain ⟨src,dst⟩ := bridge_indices d e p u (k i)
    change (Q.edge (k i)).1.val = (if edgeIdx i.val=d+e then u.val else edgeIdx i.val) at src
    change (Q.edge (k i)).2.val = edgeIdx i.val+1 at dst
    have first : (v (P.edge i).1).val = idx (if i.val=a ∨ i.val=a+(p+1) then 0 else i.val) := by
      by_cases h : i.val=a ∨ i.val=a+(p+1) <;> simp [P,internalThreeSpider,threeArmSpider,h,v]
    simp only [←Fin.val_inj,src,dst,first]
    change ((idx (if i.val=a ∨ i.val=a+(p+1) then 0 else i.val) =
      (if edgeIdx i.val=d+e then u.val else edgeIdx i.val) ∧ idx (i.val+1)=edgeIdx i.val+1) ∨
      (idx (if i.val=a ∨ i.val=a+(p+1) then 0 else i.val)=edgeIdx i.val+1 ∧
      idx (i.val+1)=(if edgeIdx i.val=d+e then u.val else edgeIdx i.val)))
    clear src dst first
    cases flip <;> dsimp only [idx,edgeIdx,d,e,u] <;> grind

/-- Swapping the exterior arms preserves the designated internal zero. -/
theorem internalThreeSpider_swap {a b m c : Nat} (ha : 0<a) (hb : 0<b) (hm : 0<m)
    (w : Nonempty (RootedLabeling (internalThreeSpider a b m c))) :
    Nonempty (RootedLabeling (internalThreeSpider b a m c)) := by
  obtain ⟨F⟩ := w
  let P := internalThreeSpider b a m c
  let Q := internalThreeSpider a b m c
  let ix (i : Nat) := if i=0 then 0 else if i≤b then a+i else if i≤a+b then i-b else i
  let ex (i : Nat) := if i<b then a+i else if i<a+b then i-b else i
  let v (i : Fin (P.size+1)) : Fin (Q.size+1) := ⟨ix i,by
    have h : i.val<b+a+(m+c)+1 := i.isLt
    change ix i < a+b+(m+c)+1; unfold ix; (repeat' split) <;> omega⟩
  let k (i : Fin P.size) : Fin Q.size := ⟨ex i,by
    have h : i.val<b+a+(m+c) := i.isLt
    change ex i < a+b+(m+c); unfold ex; (repeat' split) <;> omega⟩
  refine ⟨reindex F (P:=P) (Q:=Q) (by change b+a+(m+c)=a+b+(m+c); omega) v k ?_ ?_ ?_ ?_⟩
  · intro i j h; apply Fin.ext
    have ij : ix i=ix j := congrArg Fin.val h
    unfold ix at ij; (repeat' split at ij) <;> omega
  · intro i j h; apply Fin.ext
    have ij : ex i=ex j := congrArg Fin.val h
    unfold ex at ij; (repeat' split at ij) <;> omega
  · apply Fin.ext; change ix (b+a+m)=a+b+m
    unfold ix; (repeat' split) <;> omega
  · intro i; left; constructor
    · apply Fin.ext
      by_cases h : i.val=b ∨ i.val=b+a <;>
        by_cases g : ex i.val=a ∨ ex i.val=a+b <;>
        simp only [P,Q,internalThreeSpider,threeArmSpider,v,k,h,g,ite_true,ite_false,Fin.val_zero,Fin.val_castSucc]
      all_goals unfold ix ex at *; (repeat' first | split at g | split at *) <;> omega
    · apply Fin.ext; change ix (i.val+1)=ex i.val+1
      unfold ix ex; (repeat' split) <;> omega

/-- Canonical hub-first version of the shifted inner-block criterion. -/
theorem internal_zero_shifted {a b m c s r : Nat} (ha : 0<a) (hb : 0<b) (hc : 2≤c)
    (hs : s<m) (endFits : endpointFits c s r) (start : startFits (a+m-s) r)
    (room : a+m-s≤2*b) : Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  obtain ⟨low,ok⟩ := start
  have F := shifted_inner_block_spider (a:=a) (m:=m) (p:=b-1) (endpointBlock_of_fits hc endFits)
    hs (by omega) (by omega) ok (by omega)
  have G := internal_zero_of_exterior_path a (b-1) m c (by omega) false F
  simpa only [show b-1+1=b by omega] using G

theorem internal_zero_exterior_prefix {a b m c : Nat} (hb : 0<b) (hm : 0<m) (hc : 2≤c)
    (start : startFits c ((a+m)/2))
    (room : (if m%2=0 then (a+m)/2+c/2-m/2
      else a+m-m/2+c-((a+m)/2+c/2)-1) < b) :
    Nonempty (RootedLabeling (internalThreeSpider a b m c)) := by
  obtain ⟨low,ok⟩ := start
  have F := exterior_prefix_spider (a:=a) (m:=m) (p:=b-1) hc (by omega) ok (by
    unfold bandDistance PathArithmetic.lift PathArithmetic.zig
    (repeat' split) <;> split at room <;> omega)
  have G := internal_zero_of_exterior_path a (b-1) m c hm true F
  simpa only [show b-1+1=b by omega] using G

/-- The evenly matched arms missed by the original inner block have an internal zero at every scale. -/
theorem internal_zero_even_family (k : Nat) (hk : 0<k) :
    Nonempty (RootedLabeling (internalThreeSpider (2*k) (2*k) (2*k+1) (2*k))) := by
  have B := endpointBlock_one (2*k)
  have H := shifted_inner_block_spider (a:=2*k) (m:=2*k+1) (p:=2*k-1) B
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have L := internal_zero_of_exterior_path (2*k) (2*k-1) (2*k+1) (2*k) (by omega) false H
  simpa only [show 2*k-1+1=2*k by omega] using L

end GracefulTrees
