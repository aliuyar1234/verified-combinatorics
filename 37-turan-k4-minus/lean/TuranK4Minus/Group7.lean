import TuranK4Minus.Group7Partition
namespace TuranK4Minus.Group7
open FlagBound Orders Layout7

def walk (F : Layout → Int) (p : Parts) :=
  s (perms p.root) fun r => s (perms p.left) fun a => s (perms p.right) fun b =>
    F (r++a++b) + F (r++b++a)

theorem walk_eq (F : Layout → Int) (p : Parts) : s (expansions p) F = walk F p := by
  simp only [expansions,walk,Layout7.sum_flat]
  simp only [s,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]

def Equivalent (a b : Parts) : Prop := a.root.Perm b.root ∧
  (a.left.Perm b.left ∧ a.right.Perm b.right ∨ a.left.Perm b.right ∧ a.right.Perm b.left)

instance (a b : Parts) : Decidable (Equivalent a b) := by unfold Equivalent; infer_instance

private theorem perm_perms {a b : Layout} (h : a.Perm b) : (perms a).Perm (perms b) := by
  simp only [perms,h.length_eq]; exact perm_arrangements _ h

theorem walk_invariant (F : Layout → Int) (a b : Parts) (eq : Equivalent a b) : walk F a = walk F b := by
  unfold walk
  rw [GramRecord.sum_perm (perm_perms eq.1)]
  apply congrArg List.sum; apply List.map_congr_left; intro r _
  obtain ⟨hl,hr⟩ | ⟨hl,hr⟩ := eq.2
  · rw [GramRecord.sum_perm (perm_perms hl)]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    exact GramRecord.sum_perm (perm_perms hr) _
  · rw [GramRecord.sum_perm (perm_perms hl),s_comm]
    rw [GramRecord.sum_perm (perm_perms hr)]
    congr 1; funext v; congr 1; funext w
    omega

theorem partition_sum (k : Kind) (F : Layout → Int) :
    s layouts F = s (bases k) (fun l => walk F (parts k l)) := by
  rw [← GramRecord.sum_perm (partitions k),Layout7.sum_flat]
  congr 1; funext l; apply walk_eq

private theorem perms_map (f : Fin 7 → Fin 7) (inj : ∀ a b, f a=f b → a=b) (l : Layout) :
    perms (l.map f) = (perms l).map (List.map f) := by
  simp only [perms,List.length_map,arrangements_map f inj]

theorem walk_map (k : Kind) (F : Layout → Int) (f : Fin 7 → Fin 7) (inj : ∀ a b, f a=f b → a=b) (xs : Layout) :
    walk F (parts k (xs.map f)) = walk (fun l => F (l.map f)) (parts k xs) := by
  simp only [parts,walk,← List.map_take,← List.map_drop,perms_map f inj,s,List.map_map,
    Function.comp_def,List.map_append]

end TuranK4Minus.Group7
