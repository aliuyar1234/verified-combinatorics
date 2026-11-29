import AharoniBerger.Defs
import Std

namespace AharoniBerger.MixedCatalog

abbrev Edge := Nat × Nat
abbrev Family := List (List Edge)

/-- Pick an edge from each row, avoiding the vertices already used. -/
def Rainbow (l r : List Nat) : Family → Prop
  | [] => True
  | row :: rows => ∃ e ∈ row, e.1 ∉ l ∧ e.2 ∉ r ∧ Rainbow (e.1::l) (e.2::r) rows

def search (l r : List Nat) : Family → Bool
  | [] => true
  | row :: rows => row.any fun e =>
    !l.contains e.1 && !r.contains e.2 && search (e.1::l) (e.2::r) rows

theorem search_iff (rows : Family) (l r : List Nat) : search l r rows = true ↔ Rainbow l r rows := by
  induction rows generalizing l r with
  | nil => simp [search,Rainbow]
  | cons a as ih => simp [search,Rainbow, List.any_eq_true,ih,and_assoc]

def Admissible (row : List Edge) (x y : Nat) := ∀ e ∈ row, e.1 ≠ x ∧ e.2 ≠ y

def MaximalRow (rows : Family) (c : Nat) := ∀ x y, Admissible rows[c]! x y →
  Rainbow [x] [y] (rows.eraseIdx c)

private def bounded (rows : Family) := rows.all fun row => row.all fun e => e.1 < 7 && e.2 < 7

private def clip (a : Nat) := min a 7

private theorem clip_free {row : List Edge} (hrow : ∀ e ∈ row, e.1 < 7 ∧ e.2 < 7)
    (h : Admissible row x y) : Admissible row (clip x) (clip y) := by
  intro e he
  obtain ⟨hl,hr⟩ := hrow e he
  obtain ⟨hx,hy⟩ := h e he
  simp [clip]
  omega

private theorem lift_clip (rows : Family) (l r : List Nat)
    (bounded' : ∀ row ∈ rows, ∀ e ∈ row, e.1 < 7 ∧ e.2 < 7)
    (h : Rainbow (l.map clip) (r.map clip) rows) : Rainbow l r rows := by
  induction rows generalizing l r with
  | nil => trivial
  | cons row rows ih =>
    obtain ⟨e,he,hl,hr,tail⟩ := h
    obtain ⟨hx,hy⟩ := bounded' row (.head _) e he
    have ex : clip e.1 = e.1 := Nat.min_eq_left (by omega)
    have ey : clip e.2 = e.2 := Nat.min_eq_left (by omega)
    refine ⟨e,he,fun m => hl (ex ▸ List.mem_map_of_mem m),fun m => hr (ey ▸ List.mem_map_of_mem m),?_⟩
    apply ih _ _ (fun s hs => bounded' s (.tail _ hs))
    simpa [ex,ey] using tail

def checkRow (rows : Family) (c : Nat) := (List.range 8).all fun x =>
  (List.range 8).all fun y => !(rows[c]!.all fun e => e.1 != x && e.2 != y) ||
    search [x] [y] (rows.eraseIdx c)

theorem row_sound {rows : Family} {c : Nat} (hc : c < rows.length)
    (hb : bounded rows = true) (ok : checkRow rows c = true) : MaximalRow rows c := by
  intro x y ha
  have bd : ∀ row ∈ rows, ∀ e ∈ row, e.1 < 7 ∧ e.2 < 7 := by
    simpa [bounded,List.all_eq_true] using hb
  have hm : rows[c]! ∈ rows := by rw [getElem!_pos rows c hc]; exact List.getElem_mem _
  have cl := clip_free (bd _ hm) ha
  have bx : clip x ∈ List.range 8 := by simp [clip]; omega
  have by' : clip y ∈ List.range 8 := by simp [clip]; omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ok _ bx) _ by'
  have yes : (rows[c]!.all fun e => e.1 != clip x && e.2 != clip y) = true := by
    simpa [List.all_eq_true,Admissible] using cl
  simp only [yes,Bool.not_true,Bool.false_or] at hh
  apply lift_clip _ _ _ (fun row h => bd row (List.mem_of_mem_eraseIdx h))
  simpa using (search_iff _ _ _).mp hh

def checked (rows : Family) (k : Nat) := bounded rows && decide (k ≤ rows.length) &&
  (List.range k).all (checkRow rows)

theorem checked_rows {rows : Family} {k : Nat} (h : checked rows k = true) (c : Nat)
    (hc : c < k) : MaximalRow rows c := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact row_sound (Nat.lt_of_lt_of_le hc h.1.2) h.1.1 (h.2 c (List.mem_range.mpr hc))

end AharoniBerger.MixedCatalog
