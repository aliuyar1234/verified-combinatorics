import MMSConjecture.Quadratic
import MMSConjecture.QuadraticTriples

namespace MMSConjecture.QuadraticCharge

theorem list_nonnegative {l : List Int} (h : ∀ w∈l, 0≤w) : 0≤l.sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hw := h w (by simp)
    have hh := ih (fun a ha=>h a (by simp [ha]))
    simp; omega

theorem list_sum_cap {l : List Int} {x : Int} (h : ∀ w∈l, w≤x) :
    l.sum ≤ (l.length:Int)*x := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hw := h w (by simp)
    have hh := ih (fun a ha=>h a (by simp [ha]))
    simp; grind only

theorem list_sum_floor {l : List Int} {x : Int} (h : ∀ w∈l, x≤w) :
    (l.length:Int)*x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hw := h w (by simp)
    have hh := ih (fun a ha=>h a (by simp [ha]))
    simp; grind only

def positiveScore (k : Nat) (l : List Int) (t : Int) :=
  sum (sublistsOfLen k l) (fun s=>if 0≤t+s.sum then t+s.sum else 0)

private theorem upper_score (k : Nat) (l : List Int) (t : Int) : score k l t ≤ positiveScore k l t := by
  apply sum_le'
  intro s _; split <;> omega

private theorem positive_step (k : Nat) (l : List Int) (a t : Int) :
    positiveScore (k+1) (a::l) t = positiveScore k l (t+a) + positiveScore (k+1) l t := by
  simp [positiveScore,sum,sublistsOfLen,List.map_map,Function.comp_def,Int.add_assoc] <;> rfl

private theorem signed_step (k : Nat) (l : List Int) (a t : Int) :
    score (k+1) (a::l) t = score k l (t+a) + score (k+1) l t := by
  simp [score,sublistsOfLen,List.map_map,Function.comp_def,Int.add_assoc]

theorem score_cut (u z : List Int) (k : Nat) (t : Int) :
    score k (u++z) t-score k z t ≤ positiveScore k (u++z) t := by
  induction u generalizing k t with
  | nil =>
    simp only [List.nil_append,Int.sub_self]
    have h : sum (sublistsOfLen k z) (fun _=>(0:Int))≤positiveScore k z t := by
      apply sum_le'; intro s _; split <;> omega
    rw [sum_const',Int.mul_zero] at h; exact h
  | cons a u ih =>
    cases k with
    | zero => simp [score,positiveScore,sum,sublistsOfLen]; split <;> omega
    | succ k =>
      rw [List.cons_append,signed_step,positive_step]
      have h := upper_score k (u++z) (t+a)
      have hh := ih (k+1) t
      omega

theorem choice_mass (p v : List Int) (k : Nat) :
    sum (choices p v k) (fun s=>if s.good 0 then s.weights.sum else 0) =
      positiveScore k (p++v) 0 := by
  unfold positiveScore
  rw [← choices_weights]; simp [sum,Choice.good,List.map_map,Function.comp_def]

/-- Each entry of a counterexample is omitted by at least the divisible residual count. -/
theorem nonnegative_avoiding {n k : Nat} (hk : 0<k) (hn : 3*k≤n) (a : Int) (l : List Int)
    (hl : (a::l).length=n) (ht : 0≤(a::l).sum)
    (hg : countAt k (a::l) 0<binom (n-1) (k-1)) :
    binom (n-2*k) (k-1) ≤ countAt k l 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  let k := j+1
  have hlen : l.length=n-1 := by simp at hl; omega
  have hb : countAt j l a < binom l.length j := by
    simp only [count_step,Int.zero_add,Nat.add_sub_cancel] at hg
    rw [hlen]; omega
  obtain ⟨bad,r,hr,hlenbad,hneg⟩ := bad_split j l a hb
  let m := k*(n/k-1)
  have hmod : n%k<k := Nat.mod_lt n hk
  have hquot : 2≤n/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hm : m+k+n%k=n := by
    have he : (n/k-1).succ=n/k := by omega
    dsimp [m]; rw [← Nat.mul_succ,he,Nat.add_comm]; exact Nat.mod_add_div n k
  have hmpos : 0<m := Nat.mul_pos hk (by omega)
  have hrlen := hr.length_eq
  simp only [List.length_append,hlenbad,hlen] at hrlen
  have hsum := int_sum_perm hr
  rw [List.sum_append] at hsum
  simp only [List.sum_cons] at ht
  obtain ⟨b,t,hp,htlen,htsum⟩ := trim r (by omega) m (by dsimp [k] at hm; omega)
  have hc := mms_list_iff.mp (mms_of_dvd hmpos hk (show k ∣ m from ⟨_,rfl⟩)) t htlen htsum
  have he : countAt k t 0≤countAt k l 0 := by
    rw [countAt_perm hr]
    apply Nat.le_trans _ (count_le_prepend _ _ _ _)
    rw [countAt_perm hp]; exact count_le_prepend _ _ _ _
  exact Nat.le_trans (binom_mono (show n-2*k≤m-1 by omega) (k-1)) (Nat.le_trans hc he)

private theorem take_mono_nonneg (v : List Int) {r m : Nat}
    (hr : r≤m) (hpos : ∀ w∈v.take m, 0≤w) : (v.take r).sum≤(v.take m).sum := by
  have he : v.take m = v.take r ++ (v.drop r).take (m-r) := by
    simpa [show r+(m-r)=m by omega] using (List.take_add (l:=v) (i:=r) (j:=m-r))
  have ht := list_nonnegative (l:=(v.drop r).take (m-r)) (by
    intro w hw; apply hpos; rw [he]; exact List.mem_append_right _ hw)
  rw [he,List.sum_append]; omega

private theorem take_extra_cap (v : List Int) {m r : Nat} (hr : m≤r) {x : Int}
    (hx : 0≤x) (hc : ∀ w∈v, w≤x) :
    (v.take r).sum≤(v.take m).sum+((r:Int)-m)*x := by
  have he : v.take r=v.take m++(v.drop m).take (r-m) := by
    simpa [show m+(r-m)=r by omega] using (List.take_add (l:=v) (i:=m) (j:=r-m))
  have h := list_sum_cap (l:=(v.drop m).take (r-m)) (x:=x) (fun w hw=>hc w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hh : (((v.drop m).take (r-m)).length:Int)≤(r:Int)-m := by
    simp only [List.length_take]; omega
  have := Int.mul_le_mul_of_nonneg_right hh hx
  rw [he,List.sum_append]; omega

/-- A subset with more than two prefix entries pays at most one tail bound for each marked triple. -/
theorem weight_caps {p v : List Int} {k : Nat} {x : Int} (hk : 2≤k) (hp : p.length=k)
    (hv : v.Pairwise (·≥·)) (hx : 0≤x) (upper : ∀ w∈v, w≤x) (lower : ∀ w∈p, x≤w)
    (pos : ∀ w∈v.take (k-2), 0≤w) {s : Choice} (hs : s∈choices p v k) :
    s.weights.sum ≤ p.sum ∧
    s.weights.sum+omitted x s+((k:Int)-2)*x-(v.take (k-2)).sum ≤
      p.sum+(binom s.inside.length 3:Int)*x := by
  obtain ⟨hsout,hsize,hmissing,hsum,hmem⟩ := choice_info hs
  rw [hp] at hmissing
  have es : s.outside.length=s.missing.length := by omega
  have hout := list_sum_cap (l:=s.outside) (x:=x)
    (fun w hw=>upper w ((sublist_spec hsout).1.subset hw))
  have hmiss := list_sum_floor (l:=s.missing) (x:=x) (fun w hw=>lower w (hmem w hw))
  have htop := (sorted_subset_sum_le_take hv hsout).2
  simp only [Choice.weights,List.sum_append]
  constructor
  · rw [es] at hout; omega
  · have htail : s.outside.sum ≤ (v.take (k-2)).sum+
        (2-(s.inside.length:Int)+(binom s.inside.length 3:Int))*x := by
      by_cases h : k-2≤s.outside.length
      · have hh := take_extra_cap v h hx upper
        have hcoeff : (s.outside.length:Int)-((k-2:Nat):Int)=2-(s.inside.length:Int) := by omega
        rw [hcoeff] at hh
        have hb := Int.mul_nonneg (show 0≤(binom s.inside.length 3:Int) by omega) hx
        grind only
      · have hh := take_mono_nonneg v (by omega : s.outside.length≤k-2) pos
        have hf := triple_covers_excess s.inside.length
        have hb := Int.mul_nonneg (show 0≤2-(s.inside.length:Int)+(binom s.inside.length 3:Int) by omega) hx
        omega
    have hlen : (s.inside.length:Int)+(s.missing.length:Int)=k := by exact_mod_cast hmissing
    have hc := congrArg (fun z : Int=>z*x) hlen
    simp only [omitted]
    grind only

end MMSConjecture.QuadraticCharge
