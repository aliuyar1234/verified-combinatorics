import MMSConjecture.QuadraticWeights
import MMSConjecture.SparseSupport

namespace MMSConjecture

open QuadraticCharge

private theorem sparse_list (ws : List Int) {k : Nat} (hk : 0<k) (hkn : k≤ws.length)
    (ht : 0≤ws.sum) (hc : ws.countP (fun a=>decide (0<a))*k≤ws.length) :
    binom (ws.length-1) (k-1)≤countAt k ws 0 := by
  have h := mms_sparse_positive ws.get hk hkn (by simpa [totalSum,list_weights] using ht) (by
    have hp := congrArg (List.countP (fun a : Int=>decide (0<a))) (list_weights ws)
    simp only [List.countP_map,Function.comp_def] at hp
    rw [hp]; exact hc)
  rwa [← count_weights,list_weights] at h

private theorem head_max {v : List Int} (hv : v.Pairwise (·≥·)) (hn : v≠[]) :
    ∀ a∈v, a≤v.head hn := by
  cases v with
  | nil => contradiction
  | cons b v =>
    intro a ha; rcases List.mem_cons.mp ha with rfl|h
    · simp
    · exact (List.pairwise_cons.mp hv).1 _ h

private theorem sum_caps (p v : List Int) (k : Nat) (x g : Int) (hx : 0≤x)
    (hc : ∀ s∈choices p v k, s.weights.sum≤p.sum ∧
      s.weights.sum+omitted x s+g≤p.sum+(binom s.inside.length 3:Int)*x) (hk : 3≤k) :
    let G : Int := countAt k (p++v) 0
    let M := positiveScore k (p++v) 0
    let A := sum (choices p v k) (fun s=>if s.good 0 then omitted x s else 0)
    let Q : Int := (binom p.length 3:Int)*binom (p.length+v.length-3) (k-3)
    M≤G*p.sum ∧ M+A+G*g≤G*p.sum+Q*x := by
  let cs := choices p v k
  let good := Choice.good 0
  let value := fun s : Choice=>if good s then s.weights.sum else 0
  let missing := fun s : Choice=>if good s then omitted x s else 0
  let fixed := fun (b : Int) (s : Choice)=>if good s then b else 0
  let triples := fun s : Choice=>(binom s.inside.length 3:Int)*x
  have eq (b) : sum cs (fixed b)=(countAt k (p++v) 0:Int)*b := by
    dsimp [fixed,good,cs]
    rw [sum_if',good_count]
  have hm : sum cs value=positiveScore k (p++v) 0 := choice_mass p v k
  have ht : sum cs triples=(binom p.length 3:Int)*binom (p.length+v.length-3) (k-3)*x := by
    dsimp only [cs,triples]; rw [sum_scale',marked_triples p v hk]
  have lone : sum cs value≤sum cs (fixed p.sum) := by
    apply sum_le'; intro s hs; dsimp [value,fixed]
    split
    · exact (hc _ hs).1
    · omega
  have two : sum cs (fun s=>value s+missing s+fixed g s) ≤ sum cs (fun s=>fixed p.sum s+triples s) := by
    apply sum_le'; intro s hs
    have hb := Int.mul_nonneg (show 0≤(binom s.inside.length 3:Int) by omega) hx
    cases hg : good s
    · simp [value,missing,fixed,triples,hg,hb]
    · simpa [value,missing,fixed,triples,hg] using (hc _ hs).2
  rw [hm,eq] at lone
  rw [sum_add',sum_add',sum_add',hm,eq,eq,ht] at two
  exact ⟨lone,two⟩

private theorem endpoint_arithmetic (k T D H Q B x Y G M A : Int)
    (hB : 0<B) (hx : 0≤x) (hkx : k*x≤B) (hY : 0≤Y)
    (hg : 0≤(k-2)*x-Y) (hH : 0≤H) (hMH : H*(B+Y)≤M)
    (hMG : M≤G*B) (hA : D*(B-k*x)≤A)
    (hc : M+A+G*((k-2)*x-Y)≤G*B+Q*x)
    (h₀ : T≤D+H) (h₁ : k*T+Q≤(2*k-2)*H) : T≤G := by
  have hHG : H≤G := by
    have := Int.mul_nonneg hH hY
    apply Int.le_of_mul_le_mul_right (a:=B) _ hB
    grind only
  have charge := Int.mul_le_mul_of_nonneg_right hHG hg
  have a₀ := Int.mul_le_mul_of_nonneg_right h₀ (show 0≤B-k*x by omega)
  have a₁ := Int.mul_le_mul_of_nonneg_right h₁ hx
  apply Int.le_of_mul_le_mul_right (a:=B) _ hB
  grind only

/-- Omission counts and the marked triple budget prove the quadratic bound for all k ≥ 9. -/
theorem mms_quadratic_three_of_nine_le {n k : Nat} (hk : 9≤k) (hn : 3*k*k≤n) : MMSHolds n k := by
  have hmany := Nat.mul_le_mul_left (3*k) hk
  have hlarge : 3*k≤n := by omega
  have numbers := quadratic_omission_budgets hk hn
  apply mms_of_sorted
  intro ws hl hsort htot
  by_cases finished : binom (n-1) (k-1)≤countAt k ws 0
  · exact finished
  have hfail : countAt k ws 0<binom (n-1) (k-1) := by omega
  let p := ws.take k
  let v := ws.drop k
  let u := p++v.take (k-2)
  let z := v.drop (k-2)
  have hpv : p++v=ws := List.take_append_drop _ _
  have huz : u++z=ws := by dsimp [u,z]; rw [List.append_assoc,List.take_append_drop,hpv]
  have hp : p.length=k := by simp [p,hl,show k≤n by omega]
  have hv : v.length=n-k := by simp [v,hl]
  have hsub : (v.take (k-2)).length=k-2 := by simp [hv,show k-2≤n-k by omega]
  have hu : u.length=k+(k-2) := by simp [u,hp,hsub]
  have hz : z.length=n-(2*k-2) := by simp only [z,List.length_drop,hv]; omega
  have hsorted : (u++z).Pairwise (·≥·) := huz ▸ hsort
  by_cases pos : ∀ w∈u, 0<w
  · have vne : v≠[] := by intro h; rw [h] at hv; simp at hv; omega
    let x := v.head vne
    have hxmem : x∈v := List.head_mem vne
    have maxv : ∀ w∈v, w≤x := head_max hsort.drop vne
    have minp : ∀ w∈p, x≤w := by
      have h : (p++v).Pairwise (·≥·) := hpv ▸ hsort
      intro w hw; exact (List.pairwise_append.mp h).2.2 w hw x hxmem
    have pp : ∀ w∈p, 0<w := fun w hw=>pos w (List.mem_append_left _ hw)
    have vp : ∀ w∈v.take (k-2), 0≤w := fun w hw=>Int.le_of_lt (pos w (List.mem_append_right _ hw))
    let B := p.sum
    let Y := (v.take (k-2)).sum
    let T := binom (n-1) (k-1)
    let D := binom (n-2*k) (k-1)
    let H := binom (n-2*k+1) (k-1)
    let Q : Int := (binom k 3:Int)*binom (n-3) (k-3)
    let G := countAt k (p++v) 0
    let M := positiveScore k (p++v) 0
    let A := sum (choices p v k) (fun s=>if s.good 0 then omitted x s else 0)
    have hB : 0<B := by
      have hh := list_sum_floor (l:=p) (x:=1) (fun w hw=>by have := pp w hw; omega)
      rw [hp] at hh; dsimp [B]; omega
    have hY : 0≤Y := list_nonnegative vp
    have hg : 0≤((k:Int)-2)*x-Y := by
      have hh := list_sum_cap (l:=v.take (k-2)) (fun w hw=>maxv w (List.mem_of_mem_take hw))
      rw [hsub,show ((k-2:Nat):Int)=(k:Int)-2 by omega] at hh
      dsimp [Y]; omega
    have hx : 0≤x := by
      apply Classical.byContradiction
      intro hneg
      have h : x<0 := by omega
      have hh := Int.mul_neg_of_pos_of_neg (by omega : 0<(k:Int)-2) h
      omega
    have hkx : (k:Int)*x≤B := by simpa only [hp,B] using list_sum_floor minp
    have hA : (D:Int)*(B-(k:Int)*x)≤A := by
      have holes_low (q : Int × List Int) (hq : q∈holes p) : D≤countAt k (q.2++v) 0 := by
        have perm := (hole_perm hq).append_right v
        rw [hpv] at perm
        have he : ws.Perm (q.1::(q.2++v)) := perm
        apply nonnegative_avoiding (by omega : 0<k) hlarge
        · exact he.length_eq.symm.trans hl
        · rw [← int_sum_perm he]; exact htot
        · rw [← countAt_perm he]; exact hfail
      simpa only [B,A,hp] using omission_lower p v k x D minp holes_low
    have hMH : (H:Int)*(B+Y)≤M := by
      have hh := score_cut u z k 0
      rw [huz,score_eq,score_eq,hl,hz] at hh
      have ft : frequency n k=T := by
        rw [show n=(n-1)+1 by omega,show k=(k-1)+1 by omega]
        rfl
      have fh : frequency (n-(2*k-2)) k=H := by
        have hfreq (i j : Nat) : frequency (i+1) (j+1)=binom i j := rfl
        simpa only [show n-2*k+1+1=n-(2*k-2) by omega,show k-1+1=k by omega,H] using hfreq (n-2*k+1) (k-1)
      rw [ft,fh] at hh
      have hs : B+Y+z.sum=ws.sum := by rw [← huz]; simp [u,B,Y,List.sum_append,Int.add_assoc]
      have hle := binom_mono (show n-2*k+1≤n-1 by omega) (k-1)
      have hdiff : 0≤(T:Int)-H := by dsimp [T,H]; omega
      have hh' := Int.mul_nonneg hdiff htot
      calc
        _ ≤ (T:Int)*ws.sum-H*z.sum := by
          rw [← hs] at hh' ⊢
          grind only
        _ ≤ M := by simpa only [Int.mul_zero,Int.zero_add,M,hpv] using hh
    have caps := sum_caps p v k x (((k:Int)-2)*x-Y) hx
      (by
        intro s hs
        obtain ⟨a,b⟩ := weight_caps (by omega) hp hsort.drop hx maxv minp vp hs
        refine ⟨a,?_⟩
        change s.weights.sum+omitted x s+((k:Int)-2)*x-Y≤p.sum+(binom s.inside.length 3:Int)*x at b
        omega) (by omega)
    dsimp only at caps
    rw [hp,show k+v.length=n by omega] at caps
    obtain ⟨mg,cap⟩ := caps
    have result := endpoint_arithmetic (k:Int) T D H Q B x Y G M A hB hx hkx hY hg
      (by dsimp [H]; omega) hMH mg hA cap numbers.1 numbers.2
    dsimp [T,G] at result; rw [hpv] at result
    exact_mod_cast result
  · have bad : ∃ a, a∈u ∧ a≤0 := by
      apply Classical.byContradiction
      intro no
      exact pos (fun w hw=>by
        apply Classical.byContradiction
        intro h
        exact no ⟨w,hw,by omega⟩)
    obtain ⟨a,ha,hneg⟩ := bad
    have nonpos : ∀ b∈z, b≤0 := by
      intro b hb; have := (List.pairwise_append.mp hsorted).2.2 a ha b hb; omega
    have zero : z.countP (fun w=>decide (0<w))=0 := by
      apply List.countP_eq_zero.mpr
      intro w hw; have := nonpos w hw; simp; omega
    have smaller : ws.countP (fun w=>decide (0<w))≤2*k := by
      rw [← huz,List.countP_append,zero,Nat.add_zero]
      have hh := List.countP_le_length (l:=u) (p:=fun w=>decide (0<w)); omega
    have hcap := Nat.mul_le_mul_right k smaller
    have hkk : 2*k*k≤3*k*k := Nat.mul_le_mul_right k (by omega)
    simpa only [hl] using sparse_list ws (by omega) (by omega) htot (by omega)

end MMSConjecture
