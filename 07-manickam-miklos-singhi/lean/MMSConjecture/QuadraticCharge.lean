import MMSConjecture.Extension

namespace MMSConjecture.QuadraticCharge

abbrev sum (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem sum_add' (xs : List α) (f g : α → Int) :
    sum xs (fun a => f a + g a) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => simp only [sum,List.map_cons,List.sum_cons] at *; omega

theorem sum_le' (xs : List α) {f g : α → Int} (h : ∀ a ∈ xs, f a ≤ g a) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    have hh := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [sum,List.map_cons,List.sum_cons] at *; omega

theorem sum_const' (xs : List α) (b : Int) : sum xs (fun _ => b) = (xs.length:Int)*b := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => simp [sum] at *; grind only

theorem sum_if' (xs : List α) (p : α → Bool) (b : Int) :
    sum xs (fun a => if p a then b else 0) = ((xs.filter p).length:Int)*b := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    cases he : p a <;> simp [sum,he] at * <;> grind only

theorem sum_scale' (xs : List α) (f : α → Int) (b : Int) :
    sum xs (fun a=>f a*b)=sum xs f*b := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => simp only [sum,List.map_cons,List.sum_cons] at *; grind only

structure Choice where
  inside : List Int
  outside : List Int
  missing : List Int

def Choice.weights (s : Choice) := s.inside++s.outside
def Choice.hit (a : Int) (s : Choice) : Choice := ⟨a::s.inside,s.outside,s.missing⟩
def Choice.omit (a : Int) (s : Choice) : Choice := ⟨s.inside,s.outside,a::s.missing⟩
def Choice.good (t : Int) (s : Choice) : Bool := decide (0 ≤ t+s.weights.sum)

/-- Record the chosen tail and the omitted prefix positions, with multiplicity. -/
def choices : List Int → List Int → Nat → List Choice
  | [], v, k => (sublistsOfLen k v).map (fun t => ⟨[],t,[]⟩)
  | a::p, v, 0 => (choices p v 0).map (Choice.omit a)
  | a::p, v, k+1 => (choices p v k).map (Choice.hit a) ++ (choices p v (k+1)).map (Choice.omit a)

theorem choices_weights (p v : List Int) (k : Nat) :
    (choices p v k).map Choice.weights = sublistsOfLen k (p++v) := by
  induction p generalizing k with
  | nil => simp [choices,Choice.weights,List.map_map,Function.comp_def]
  | cons a p ih =>
    cases k with
    | zero => simpa [choices,Choice.omit,Choice.weights,List.map_map,Function.comp_def,sublistsOfLen] using ih 0
    | succ k =>
      rw [choices,List.map_append,List.map_map,List.map_map]
      change ((choices p v k).map (fun s=>a::s.weights)) ++
        ((choices p v (k+1)).map Choice.weights) = _
      simp only [List.cons_append,sublistsOfLen,← ih,List.map_map,Function.comp_def]

theorem good_count (p v : List Int) (k : Nat) (t : Int) :
    ((choices p v k).filter (Choice.good t)).length=countAt k (p++v) t := by
  unfold countAt
  rw [← choices_weights,List.filter_map,List.length_map]; rfl

theorem sublist_spec {xs s : List α} {k : Nat} (h : s∈sublistsOfLen k xs) : s.Sublist xs ∧ s.length=k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [sublistsOfLen]
  | cons a xs ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst s; simp
    | succ k =>
      simp only [sublistsOfLen,List.mem_append,List.mem_map] at h
      rcases h with ⟨t,ht,rfl⟩|ht
      · obtain ⟨hs,hl⟩ := ih ht; exact ⟨hs.cons_cons a,by simp [hl]⟩
      · obtain ⟨hs,hl⟩ := ih ht; exact ⟨hs.cons a,hl⟩

theorem choice_info {p v : List Int} {k : Nat} {s : Choice} (hs : s∈choices p v k) :
    s.outside ∈ sublistsOfLen s.outside.length v ∧ s.inside.length+s.outside.length=k ∧
    s.inside.length+s.missing.length=p.length ∧ s.inside.sum+s.missing.sum=p.sum ∧
    ∀ a∈s.missing, a∈p := by
  induction p generalizing k s with
  | nil =>
    simp only [choices,List.mem_map] at hs
    obtain ⟨l,hm,rfl⟩ := hs
    have hl := (sublist_spec hm).2
    simp [hl,hm]
  | cons a p ih =>
    cases k with
    | zero =>
      simp only [choices,List.mem_map] at hs
      obtain ⟨u,hu,rfl⟩ := hs
      obtain ⟨ho,hk,hm,hh,he⟩ := ih hu
      refine ⟨ho,hk,?_,?_,?_⟩
      · simp [Choice.omit]; omega
      · simp [Choice.omit]; omega
      · intro w hw; simp [Choice.omit] at hw; rcases hw with rfl|hw <;> simp_all
    | succ k =>
      simp only [choices,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;>
        obtain ⟨ho,hk,hm,hh,he⟩ := ih hu <;>
        simp [Choice.hit,Choice.omit,ho] <;> grind

def holes : List Int → List (Int × List Int)
  | [] => []
  | a::p => (a,p)::(holes p).map (fun z=>(z.1,a::z.2))

theorem hole_perm {p : List Int} {z : Int × List Int} (hz : z∈holes p) :
    p.Perm (z.1::z.2) := by
  induction p generalizing z with
  | nil => simp [holes] at hz
  | cons a p ih =>
    simp only [holes,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | ⟨⟨b,r⟩,h,rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons a (ih h)).trans (List.Perm.swap _ _ _)

theorem hole_weights (p : List Int) (x : Int) :
    sum (holes p) (fun z=>z.1-x)=p.sum-(p.length:Int)*x := by
  induction p with
  | nil => simp [holes,sum]
  | cons a p ih =>
    simp only [holes,sum,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,List.length_cons,Int.natCast_succ] at *
    grind only

def omitted (x : Int) (s : Choice) := s.missing.sum-(s.missing.length:Int)*x

private def charged (p v : List Int) (k : Nat) (t x : Int) :=
  sum (choices p v k) (fun s => if s.good t then omitted x s else 0)

private theorem charged_omit (a t x : Int) (ss : List Choice) :
    sum ss (fun s => if (s.omit a).good t then omitted x (s.omit a) else 0) =
    sum ss (fun s => if s.good t then omitted x s else 0) +
      ((ss.filter (Choice.good t)).length:Int)*(a-x) := by
  rw [← sum_if' ss (Choice.good t) (a-x),← sum_add']
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  change (if s.good t then _ else _) = _
  cases he : s.good t <;> simp [omitted,Choice.omit] <;> grind only

private theorem charged_identity (p v : List Int) (k : Nat) (t x : Int) :
    charged p v k t x = sum (holes p) (fun z=>(z.1-x)*(countAt k (z.2++v) t:Int)) := by
  induction p generalizing k t with
  | nil =>
    simp [charged,choices,holes,sum,List.map_map,Function.comp_def,omitted,Choice.good,Choice.weights]
    simpa using sum_const' (sublistsOfLen k v) 0
  | cons a p ih =>
    cases k with
    | zero =>
      have hc : ∀ l : List Int, countAt 0 l t=countAt 0 [] t := by intro l; simp [countAt,sublistsOfLen]
      simp only [charged,choices,sum,List.map_map,Function.comp_def,holes,List.map_cons,List.sum_cons] at ⊢
      have h := charged_omit a t x (choices p v 0)
      rw [good_count] at h
      change _ = charged p v 0 t x + _ at h
      rw [ih] at h
      unfold sum at h
      rw [h]
      simp only [hc]; grind only
    | succ k =>
      simp only [charged,choices,sum,List.map_append,List.map_map,List.sum_append,Function.comp_def,holes,List.map_cons,List.sum_cons] at ⊢
      have hit (s : Choice) : (s.hit a).good t=s.good (t+a) := by simp [Choice.good,Choice.hit,Choice.weights,Int.add_assoc]
      simp only [hit,show ∀ s : Choice, omitted x (s.hit a)=omitted x s from fun _=>rfl]
      have ho := charged_omit a t x (choices p v (k+1))
      rw [good_count] at ho
      change _ = charged p v (k+1) t x + _ at ho
      unfold sum at ho
      rw [ho]
      change charged p v k (t+a) x + (charged p v (k+1) t x + _) = _
      rw [ih,ih]
      have split : sum (holes p) (fun z=>(z.1-x)*(countAt (k+1) ((a::z.2)++v) t:Int)) =
          sum (holes p) (fun z=>(z.1-x)*(countAt k (z.2++v) (t+a):Int)) +
          sum (holes p) (fun z=>(z.1-x)*(countAt (k+1) (z.2++v) t:Int)) := by
        rw [← sum_add']; apply congrArg List.sum; apply List.map_congr_left
        intro z _; simp [count_step,Int.mul_add]
      change _ = _ + sum (holes p) _
      rw [split]; grind only

/-- Charge each missed prefix entry once for every nonnegative subset omitting its position. -/
theorem omission_lower (p v : List Int) (k : Nat) (x : Int) (D : Nat)
    (hx : ∀ w ∈ p, x ≤ w)
    (hd : ∀ z∈holes p, D ≤ countAt k (z.2++v) 0) :
    (D:Int)*(p.sum-(p.length:Int)*x) ≤
      sum (choices p v k) (fun s=>if s.good 0 then omitted x s else 0) := by
  change _ ≤ charged p v k 0 x
  rw [charged_identity,← hole_weights,Int.mul_comm,← sum_scale']
  apply sum_le'; intro z hz
  have hw := hx z.1 ((hole_perm hz).mem_iff.mpr (by simp))
  exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hd z hz) (by omega)

end MMSConjecture.QuadraticCharge
