import MMSConjecture.Divisibility
import MMSConjecture.Order

namespace MMSConjecture

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n <;> simp_all [binom,Nat.add_comm]

private theorem one_count (l : List Int) (a : Int) :
    countAt 1 l a = (l.filter (fun x => decide (0 ≤ a+x))).length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [count_step,ih]
    by_cases h : 0 ≤ a+b <;> simp [countAt,sublistsOfLen,h,Nat.add_comm]

private theorem sum_nonpos (l : List Int) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp; omega

private theorem sum_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp; omega

theorem removable (l : List Int) (hne : l ≠ []) (hs : 0 ≤ l.sum) :
    ∃ a r, l.Perm (a::r) ∧ 0 ≤ r.sum := by
  by_cases hex : ∃ a ∈ l, a ≤ 0
  · obtain ⟨a,ha,hneg⟩ := hex
    have hp := List.perm_cons_erase ha
    have he := int_sum_perm hp
    exact ⟨a,_,hp,by simp at he; omega⟩
  · cases l with
    | nil => contradiction
    | cons a r =>
      refine ⟨a,r,.refl _,?_⟩
      apply sum_nonneg
      intro x hx
      have hh : ¬ x ≤ 0 := fun hh => hex ⟨x,by simp [hx],hh⟩
      omega

private theorem three_partners {a b c d e f : Int} {r : List Int}
    (hs : (a::b::c::d::e::f::r).Pairwise (· ≥ ·))
    (hw : 0 ≤ (a::b::c::d::e::f::r).sum) :
    3 ≤ countAt 1 (b::c::d::e::f::r) a := by
  simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at hs
  obtain ⟨⟨hab,hac,had,_,_,_⟩,⟨_,hbd,_,_,_⟩,⟨hcd,_,_,_⟩,⟨hde,hdf,hdr⟩,_⟩ := hs
  have h : 0 ≤ a+d := by
    by_cases h : 0 ≤ a+d
    · exact h
    · have ht := sum_nonpos r (fun x hx => by have := hdr x hx; omega)
      simp at hw; omega
  rw [one_count]
  simp [show 0 ≤ a+b by omega,show 0 ≤ a+c by omega,h]

/-- MMS holds for pairs for every n ≥ 6. -/
theorem mms_pairs {n : Nat} (hn : 6 ≤ n) : MMSHolds n 2 := by
  by_cases heven : 2 ∣ n
  · exact mms_of_dvd (by omega) (by decide) heven
  apply mms_of_sorted
  intro ws hl hs hw
  match ws with
  | a::b::c::d::e::f::rest =>
    let l := b::c::d::e::f::rest
    have hp : 3 ≤ countAt 1 l a := three_partners hs hw
    rw [count_step,binom_one]
    by_cases hex : ∃ v ∈ l, a+v < 0
    · obtain ⟨v,hv,hbad⟩ := hex
      let r := l.erase v
      have hperm : l.Perm (v::r) := List.perm_cons_erase hv
      have hsum := int_sum_perm hperm
      have hlen := hperm.length_eq
      have hrl : r.length+2 = n := by simp [l,r] at hlen hl ⊢; omega
      have hgood : 0 ≤ r.sum := by change 0 ≤ a+l.sum at hw; simp at hsum; omega
      obtain ⟨u,t,hpt,ht⟩ := removable r (by intro h; simp [h] at hrl; omega) hgood
      have htl := hpt.length_eq
      have hdiv : 2 ∣ t.length := by simp at htl; omega
      have hm := mms_list_iff.mp (mms_of_dvd (n := t.length) (k := 2) (by simp at htl; omega)
        (by decide) hdiv) t rfl ht
      rw [binom_one] at hm
      change n-1 ≤ countAt 1 l (0+a) + countAt 2 l 0
      rw [Int.zero_add,countAt_perm hperm 2 0,count_step v r 1 0,countAt_perm hpt 2 0,count_step u t 1 0]
      simp only [List.length_cons] at htl
      change n-1 ≤ countAt 1 l a + (countAt 1 r (0+v) + (countAt 1 t (0+u) + countAt 2 t 0))
      omega
    · have hgood : ∀ v ∈ l, decide (0 ≤ a+v) = true := by
        intro v hv
        exact decide_eq_true (by have h : ¬ a+v < 0 := fun h => hex ⟨v,hv,h⟩; omega)
      change n-1 ≤ countAt 1 l (0+a) + countAt 2 l 0
      rw [Int.zero_add,one_count,List.filter_eq_self.mpr hgood]
      have hlen : l.length+1 = n := hl
      omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at hl; omega

end MMSConjecture
