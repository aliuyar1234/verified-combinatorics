import AntimagicTrees.Packing

namespace AntimagicTrees

def siblingUsed (q a c : Nat) :=
  [a,q-a,c,q-c,q-2*a,a+c,q-(c-a),2*a,q-(a+c),c-a]

def siblingPacking (q a c : Nat) (ts : List IndexTriple) : Prop :=
  0<a ∧ a<c ∧ 2*(a+c)<q ∧ (siblingUsed q a c).Nodup ∧
  ts.length=(q/2-6)/3 ∧ (ts.flatMap tripleIndices).Nodup ∧
  ∀ p ∈ ts, admissible q p=true ∧ ∀ x ∈ tripleIndices p,
    x∉siblingUsed q a c ∧ q-x∉siblingUsed q a c

set_option maxRecDepth 10000 in
theorem sibling_small {q : Nat} (lo : 13≤q) (hi : q<133) (odd : q%2=1) :
    ∃ a c ts, siblingPacking q a c ts := by
  by_cases e : q=13
  · subst q; exact ⟨1,4,[],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=15
  · subst q; exact ⟨1,4,[],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=17
  · subst q; exact ⟨1,4,[],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=19
  · subst q; exact ⟨1,5,[(3,7,9)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=21
  · subst q; exact ⟨1,4,[(6,7,8)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=23
  · subst q; exact ⟨1,4,[(6,7,10)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=25
  · subst q; exact ⟨1,5,[(3,9,12),(7,8,10)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=27
  · subst q; exact ⟨1,4,[(6,10,11),(7,8,12)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=29
  · subst q; exact ⟨1,4,[(6,11,12),(7,8,14)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=31
  · subst q; exact ⟨1,4,[(6,11,14),(9,10,12),(7,8,15)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=33
  · subst q; exact ⟨1,4,[(6,12,15),(9,11,13),(7,10,16)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=35
  · subst q; exact ⟨1,4,[(6,11,17),(9,10,16),(8,12,15)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=37
  · subst q; exact ⟨1,4,[(6,11,17),(9,12,16),(7,8,15),(10,13,14)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=39
  · subst q; exact ⟨1,4,[(6,11,17),(7,8,15),(9,12,18),(10,13,16)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=41
  · subst q; exact ⟨1,4,[(6,11,17),(7,14,20),(8,10,18),(9,13,19)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=43
  · subst q; exact ⟨1,4,[(6,11,17),(9,16,18),(7,12,19),(10,13,20),(8,14,21)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=45
  · subst q; exact ⟨1,4,[(6,11,17),(7,18,20),(9,12,21),(10,13,22),(14,15,16)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=47
  · subst q; exact ⟨1,4,[(6,11,17),(7,13,20),(9,10,19),(12,14,21),(8,15,23)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=49
  · subst q; exact ⟨1,4,[(6,11,17),(7,18,24),(8,15,23),(13,14,22),(12,16,21),(9,10,19)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=51
  · subst q; exact ⟨1,4,[(6,11,17),(7,18,25),(8,16,24),(14,15,22),(10,13,23),(9,12,21)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=53
  · subst q; exact ⟨1,4,[(6,11,17),(7,13,20),(8,21,24),(9,14,23),(10,18,25),(15,16,22)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=55
  · subst q; exact ⟨1,4,[(6,11,17),(8,16,24),(7,18,25),(12,15,27),(14,20,21),(10,19,26),(9,13,22)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=57
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,26),(8,15,23),(13,14,27),(10,18,28),(16,19,22),(9,12,21)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=59
  · subst q; exact ⟨1,4,[(6,11,17),(7,19,26),(8,10,18),(9,23,27),(14,20,25),(12,16,28),(13,22,24)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=61
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,30),(9,16,25),(8,15,23),(10,18,28),(13,19,29),(14,21,26),(12,22,27)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=63
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,19,27),(10,18,28),(14,15,29),(13,20,30),(16,22,25),(9,12,21)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=65
  · subst q; exact ⟨1,4,[(6,11,17),(7,18,25),(8,26,31),(12,16,28),(9,21,30),(14,15,29),(19,22,24),(13,20,32)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=67
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,15,23),(9,18,27),(10,20,30),(12,21,33),(14,25,28),(19,22,26),(13,16,29)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=69
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,15,23),(9,27,33),(10,20,30),(12,14,26),(16,25,28),(18,19,32),(13,21,34)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=71
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,15,23),(9,12,21),(10,27,34),(14,18,32),(13,28,30),(16,19,35),(20,22,29)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=73
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,15,23),(10,30,33),(9,12,21),(14,22,36),(20,26,27),(16,18,34),(13,28,32),(19,25,29)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=75
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,15,23),(10,32,33),(9,19,28),(12,29,34),(16,20,36),(14,21,35),(13,25,37),(18,27,30)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=77
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,37),(9,18,27),(12,21,33),(10,20,30),(14,29,34),(13,25,38),(15,26,36),(16,19,35)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=79
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,39),(9,18,27),(10,19,29),(12,21,33),(13,25,38),(16,26,37),(15,28,36),(14,30,35),(22,23,34)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=81
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,28,36),(10,15,25),(9,35,37),(16,23,39),(12,14,26),(13,21,34),(22,27,32),(19,29,33),(18,20,38)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=83
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,18,27),(10,20,30),(12,25,37),(15,23,38),(13,26,39),(16,19,35),(21,29,33),(14,22,36)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=85
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,18,27),(10,19,29),(12,21,33),(13,30,42),(15,23,38),(20,26,39),(16,25,41),(22,28,35),(14,34,37)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=87
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,25,33),(9,38,40),(10,19,29),(12,14,26),(13,28,41),(16,32,39),(18,27,42),(23,30,34),(15,20,35),(21,22,43)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=89
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,10,19),(12,25,37),(15,23,38),(14,30,44),(16,20,36),(18,21,39),(13,33,43),(22,26,41),(27,28,34)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=91
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,44),(9,18,27),(10,19,29),(12,20,32),(13,33,45),(21,30,40),(14,36,41),(22,34,35),(15,28,43),(23,26,42),(16,37,38)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=93
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,46),(9,12,21),(10,22,32),(13,35,45),(14,28,42),(15,25,40),(18,19,37),(26,29,38),(16,33,44),(23,34,36),(20,30,43)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=95
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,35,43),(10,15,25),(9,29,38),(12,32,44),(14,16,30),(13,37,45),(18,23,41),(19,36,40),(22,34,39),(20,33,42),(21,26,47)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=97
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,12,21),(10,27,37),(13,19,32),(14,35,48),(15,25,40),(16,26,42),(20,33,44),(18,36,43),(23,28,46),(29,30,38),(22,34,41)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=99
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,18,27),(12,25,37),(10,30,40),(13,33,46),(16,32,48),(15,23,38),(19,26,45),(14,41,44),(22,34,43),(20,29,49),(21,36,42)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=101
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,41,50),(12,21,33),(13,22,35),(14,23,37),(10,42,49),(15,19,34),(16,39,46),(18,36,47),(20,38,43),(25,28,48),(26,30,45)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=103
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,12,21),(10,27,37),(13,40,50),(14,28,42),(16,30,46),(15,20,35),(22,38,43),(23,32,48),(25,29,49),(19,26,45),(33,34,36),(18,41,44)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=105
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,12,21),(10,30,40),(13,33,46),(14,18,32),(15,28,43),(16,34,50),(20,36,49),(25,27,52),(23,37,45),(19,38,48),(26,35,44),(22,29,51)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=107
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,26,35),(10,48,49),(13,19,32),(12,34,46),(15,18,33),(14,40,53),(16,22,38),(20,25,45),(23,29,52),(30,36,41),(21,42,44),(27,37,43)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=109
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,41,50),(12,21,33),(10,36,46),(13,42,54),(18,26,44),(14,16,30),(22,35,52),(19,29,48),(15,38,53),(28,34,47),(23,37,49),(20,25,45),(27,39,43)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=111
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,42,51),(10,19,29),(12,32,44),(14,26,40),(13,36,49),(16,38,54),(18,34,52),(21,27,48),(15,22,37),(20,41,50),(23,43,45),(25,33,53),(30,35,46)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=113
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,43,52),(10,19,29),(12,13,25),(14,26,40),(16,30,46),(15,45,53),(18,32,50),(21,33,54),(20,38,55),(28,36,49),(35,37,41),(22,34,56),(23,42,48)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=115
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,26,35),(10,41,51),(13,19,32),(12,34,46),(14,48,53),(15,25,40),(16,38,54),(18,27,45),(22,33,55),(20,43,52),(23,36,56),(28,30,57),(29,37,49),(21,44,50)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=117
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,32,40),(9,43,52),(10,27,37),(12,39,51),(15,18,33),(13,46,58),(14,16,30),(19,36,55),(20,41,56),(22,42,53),(23,25,48),(28,35,54),(26,44,47),(21,29,50),(34,38,45)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=119
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,43,52),(10,27,37),(12,41,53),(14,18,32),(13,50,56),(15,19,34),(20,40,59),(16,46,57),(21,23,44),(25,45,49),(28,30,58),(29,36,54),(33,35,51),(26,38,55)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=121
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,40,49),(12,21,33),(10,43,53),(13,46,59),(14,27,41),(15,30,45),(18,38,56),(20,37,57),(16,36,52),(26,34,60),(22,44,55),(19,32,51),(28,35,58),(23,25,48),(29,42,50)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=123
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,48,57),(12,21,33),(10,34,44),(13,49,61),(16,19,35),(14,32,46),(18,36,54),(22,37,59),(15,45,60),(20,30,50),(23,28,51),(29,42,52),(27,38,58),(25,43,55),(26,41,56)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=125
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,40,49),(12,21,33),(10,43,53),(14,42,56),(18,27,45),(15,19,34),(13,37,50),(16,44,60),(22,41,62),(20,26,46),(23,28,51),(25,48,52),(35,36,54),(32,38,55),(29,30,59)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=127
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,50,59),(12,21,33),(10,27,37),(13,52,62),(14,22,36),(15,41,56),(18,40,58),(20,23,43),(26,46,55),(19,30,49),(29,45,53),(32,34,61),(28,42,57),(35,44,48),(25,38,63),(16,51,60)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=129
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,48,57),(12,21,33),(10,43,53),(13,45,58),(15,25,40),(16,46,62),(14,35,49),(20,30,50),(18,26,44),(22,52,55),(19,54,56),(36,42,51),(23,37,60),(28,38,63),(27,34,61),(29,41,59)],by unfold siblingPacking; decide +kernel⟩
  by_cases e : q=131
  · subst q; exact ⟨1,4,[(6,11,17),(7,24,31),(8,39,47),(9,50,59),(12,21,33),(13,36,49),(10,44,54),(15,43,58),(16,52,63),(18,35,53),(25,30,55),(14,26,40),(19,45,64),(20,22,42),(28,41,62),(23,34,57),(32,48,51),(29,46,56),(27,38,65)],by unfold siblingPacking; decide +kernel⟩
  omega

end AntimagicTrees
