import AntimagicTrees.SwapCatalog

namespace AntimagicTrees

def pairBudget (sh : GadgetShape) := (excluded sh false).length

def corePacking (q : Nat) (sh : GadgetShape) (need : Nat) : Prop :=
  ∃ (c : SwapCore) (ts : List IndexTriple), swappedCore q sh c ∧ ts.length = need ∧ (ts.flatMap tripleIndices).Nodup ∧
    ∀ p ∈ ts, admissible q p = true ∧ ∀ x ∈ tripleIndices p, x ∉ c.used ∧ q-x ∉ c.used

private theorem cert5twoPairs : corePacking 5 .twoPairs 0 :=
  ⟨⟨1,4,3,2,[1,4],[],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert7twoPairs : corePacking 7 .twoPairs 0 :=
  ⟨⟨1,6,5,2,[1,6],[],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert7threePairs : corePacking 7 .threePairs 0 :=
  ⟨⟨1,3,2,5,[1,6],[3,4],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert9twoPairs : corePacking 9 .twoPairs 0 :=
  ⟨⟨1,8,7,2,[1,8],[],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert9threePairs : corePacking 9 .threePairs 0 :=
  ⟨⟨1,3,2,7,[1,8],[3,6],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert9oppositeTriples : corePacking 9 .oppositeTriples 0 :=
  ⟨⟨1,8,7,2,[1,3,5],[8,6,4],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert9commonOdd : corePacking 9 .commonOdd 0 :=
  ⟨⟨1,3,2,7,[1,3,5],[],[8,6,4]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert11twoPairs : corePacking 11 .twoPairs 0 :=
  ⟨⟨1,10,9,2,[1,10],[],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert11threePairs : corePacking 11 .threePairs 0 :=
  ⟨⟨1,3,2,9,[1,10],[3,8],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert11oppositeTriples : corePacking 11 .oppositeTriples 0 :=
  ⟨⟨1,10,9,2,[1,3,7],[10,8,4],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert11commonOdd : corePacking 11 .commonOdd 0 :=
  ⟨⟨1,3,2,9,[1,3,7],[],[10,8,4]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert11mixed : corePacking 11 .mixed 0 :=
  ⟨⟨1,4,3,8,[1,10],[4,2,5],[7,9,6]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert13twoPairs : corePacking 13 .twoPairs 1 :=
  ⟨⟨1,12,11,2,[1,12],[],[]⟩,[(3,4,6)],by decide,by decide,by decide,by decide⟩

private theorem cert13threePairs : corePacking 13 .threePairs 1 :=
  ⟨⟨1,4,3,10,[1,12],[4,9],[]⟩,[(2,5,6)],by decide,by decide,by decide,by decide⟩

private theorem cert13oppositeTriples : corePacking 13 .oppositeTriples 0 :=
  ⟨⟨1,12,11,2,[1,3,9],[12,10,4],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert13commonOdd : corePacking 13 .commonOdd 0 :=
  ⟨⟨1,3,2,11,[1,3,9],[],[12,10,4]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert13mixed : corePacking 13 .mixed 0 :=
  ⟨⟨1,3,2,11,[1,12],[3,4,6],[10,9,7]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert15twoPairs : corePacking 15 .twoPairs 1 :=
  ⟨⟨1,14,13,2,[1,14],[],[]⟩,[(3,4,7)],by decide,by decide,by decide,by decide⟩

private theorem cert15threePairs : corePacking 15 .threePairs 1 :=
  ⟨⟨1,3,2,13,[1,14],[3,12],[]⟩,[(4,5,6)],by decide,by decide,by decide,by decide⟩

private theorem cert15oppositeTriples : corePacking 15 .oppositeTriples 1 :=
  ⟨⟨1,14,13,2,[1,5,9],[14,10,6],[]⟩,[(3,4,7)],by decide,by decide,by decide,by decide⟩

private theorem cert15commonOdd : corePacking 15 .commonOdd 1 :=
  ⟨⟨1,4,3,12,[1,4,10],[],[14,11,5]⟩,[(2,6,7)],by decide,by decide,by decide,by decide⟩

private theorem cert15mixed : corePacking 15 .mixed 0 :=
  ⟨⟨1,3,2,13,[1,14],[3,4,8],[12,11,7]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem cert17twoPairs : corePacking 17 .twoPairs 2 :=
  ⟨⟨1,16,15,2,[1,16],[],[]⟩,[(3,5,8),(4,6,7)],by decide,by decide,by decide,by decide⟩

private theorem cert17threePairs : corePacking 17 .threePairs 1 :=
  ⟨⟨1,3,2,15,[1,16],[3,14],[]⟩,[(4,5,8)],by decide,by decide,by decide,by decide⟩

private theorem cert17oppositeTriples : corePacking 17 .oppositeTriples 1 :=
  ⟨⟨1,16,15,2,[1,4,12],[16,13,5],[]⟩,[(3,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert17commonOdd : corePacking 17 .commonOdd 1 :=
  ⟨⟨1,4,3,14,[1,4,12],[],[16,13,5]⟩,[(2,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert17mixed : corePacking 17 .mixed 1 :=
  ⟨⟨1,3,2,15,[1,16],[3,5,9],[14,12,8]⟩,[(4,6,7)],by decide,by decide,by decide,by decide⟩

private theorem cert19twoPairs : corePacking 19 .twoPairs 2 :=
  ⟨⟨1,18,17,2,[1,18],[],[]⟩,[(3,4,7),(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert19threePairs : corePacking 19 .threePairs 2 :=
  ⟨⟨1,4,3,16,[1,18],[4,15],[]⟩,[(2,7,9),(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert19oppositeTriples : corePacking 19 .oppositeTriples 1 :=
  ⟨⟨1,18,17,2,[1,3,15],[18,16,4],[]⟩,[(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert19commonOdd : corePacking 19 .commonOdd 1 :=
  ⟨⟨1,3,2,17,[1,3,15],[],[18,16,4]⟩,[(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert19mixed : corePacking 19 .mixed 1 :=
  ⟨⟨1,3,2,17,[1,18],[3,4,12],[16,15,7]⟩,[(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem cert21twoPairs : corePacking 21 .twoPairs 2 :=
  ⟨⟨1,20,19,2,[1,20],[],[]⟩,[(3,4,7),(5,6,10)],by decide,by decide,by decide,by decide⟩

private theorem cert21threePairs : corePacking 21 .threePairs 2 :=
  ⟨⟨1,3,2,19,[1,20],[3,18],[]⟩,[(4,5,9),(6,7,8)],by decide,by decide,by decide,by decide⟩

private theorem cert21oppositeTriples : corePacking 21 .oppositeTriples 2 :=
  ⟨⟨1,20,19,2,[1,5,15],[20,16,6],[]⟩,[(3,7,10),(4,8,9)],by decide,by decide,by decide,by decide⟩

private theorem cert21commonOdd : corePacking 21 .commonOdd 2 :=
  ⟨⟨1,4,3,18,[1,4,16],[],[20,17,5]⟩,[(2,9,10),(6,7,8)],by decide,by decide,by decide,by decide⟩

private theorem cert21mixed : corePacking 21 .mixed 1 :=
  ⟨⟨1,3,2,19,[1,20],[3,4,14],[18,17,7]⟩,[(5,6,10)],by decide,by decide,by decide,by decide⟩

private theorem cert23twoPairs : corePacking 23 .twoPairs 3 :=
  ⟨⟨1,22,21,2,[1,22],[],[]⟩,[(3,6,9),(4,7,11),(5,8,10)],by decide,by decide,by decide,by decide⟩

private theorem cert23threePairs : corePacking 23 .threePairs 2 :=
  ⟨⟨1,3,2,21,[1,22],[3,20],[]⟩,[(4,5,9),(6,7,10)],by decide,by decide,by decide,by decide⟩

private theorem cert23oppositeTriples : corePacking 23 .oppositeTriples 2 :=
  ⟨⟨1,22,21,2,[1,3,19],[22,20,4],[]⟩,[(5,7,11),(6,8,9)],by decide,by decide,by decide,by decide⟩

private theorem cert23commonOdd : corePacking 23 .commonOdd 2 :=
  ⟨⟨1,3,2,21,[1,3,19],[],[22,20,4]⟩,[(5,7,11),(6,8,9)],by decide,by decide,by decide,by decide⟩

private theorem cert23mixed : corePacking 23 .mixed 2 :=
  ⟨⟨1,3,2,21,[1,22],[3,6,14],[20,17,9]⟩,[(4,7,11),(5,8,10)],by decide,by decide,by decide,by decide⟩

private theorem cert25twoPairs : corePacking 25 .twoPairs 3 :=
  ⟨⟨1,24,23,2,[1,24],[],[]⟩,[(3,4,7),(5,8,12),(6,9,10)],by decide,by decide,by decide,by decide⟩

private theorem cert25threePairs : corePacking 25 .threePairs 3 :=
  ⟨⟨1,3,2,23,[1,24],[3,22],[]⟩,[(4,7,11),(5,8,12),(6,9,10)],by decide,by decide,by decide,by decide⟩

private theorem cert25oppositeTriples : corePacking 25 .oppositeTriples 2 :=
  ⟨⟨1,24,23,2,[1,3,21],[24,22,4],[]⟩,[(5,6,11),(7,8,10)],by decide,by decide,by decide,by decide⟩

private theorem cert25commonOdd : corePacking 25 .commonOdd 2 :=
  ⟨⟨1,3,2,23,[1,3,21],[],[24,22,4]⟩,[(5,6,11),(7,8,10)],by decide,by decide,by decide,by decide⟩

private theorem cert25mixed : corePacking 25 .mixed 2 :=
  ⟨⟨1,3,2,23,[1,24],[3,4,18],[22,21,7]⟩,[(5,8,12),(6,9,10)],by decide,by decide,by decide,by decide⟩

/-- Small-order catalog. One twin-triple slot is unavailable for the two-child
    common-parent row at order eleven. Every other feasible row reaches capacity. -/
theorem small_core_packing (q : Nat) (odd : q%2=1) (upper : q ≤ 25) (sh : GadgetShape)
    (fits : 2*pairBudget sh+1 ≤ q) :
    corePacking q sh (if q=11 ∧ sh=.twoPairs then 0 else ((q-1)/2-pairBudget sh)/3) := by
  cases sh
  · change 2*2+1 ≤ q at fits
    by_cases e : q=5
    · subst q; exact cert5twoPairs
    by_cases e : q=7
    · subst q; exact cert7twoPairs
    by_cases e : q=9
    · subst q; exact cert9twoPairs
    by_cases e : q=11
    · subst q; exact cert11twoPairs
    by_cases e : q=13
    · subst q; exact cert13twoPairs
    by_cases e : q=15
    · subst q; exact cert15twoPairs
    by_cases e : q=17
    · subst q; exact cert17twoPairs
    by_cases e : q=19
    · subst q; exact cert19twoPairs
    by_cases e : q=21
    · subst q; exact cert21twoPairs
    by_cases e : q=23
    · subst q; exact cert23twoPairs
    by_cases e : q=25
    · subst q; exact cert25twoPairs
    omega
  · change 2*3+1 ≤ q at fits
    by_cases e : q=7
    · subst q; exact cert7threePairs
    by_cases e : q=9
    · subst q; exact cert9threePairs
    by_cases e : q=11
    · subst q; exact cert11threePairs
    by_cases e : q=13
    · subst q; exact cert13threePairs
    by_cases e : q=15
    · subst q; exact cert15threePairs
    by_cases e : q=17
    · subst q; exact cert17threePairs
    by_cases e : q=19
    · subst q; exact cert19threePairs
    by_cases e : q=21
    · subst q; exact cert21threePairs
    by_cases e : q=23
    · subst q; exact cert23threePairs
    by_cases e : q=25
    · subst q; exact cert25threePairs
    omega
  · change 2*4+1 ≤ q at fits
    by_cases e : q=9
    · subst q; exact cert9oppositeTriples
    by_cases e : q=11
    · subst q; exact cert11oppositeTriples
    by_cases e : q=13
    · subst q; exact cert13oppositeTriples
    by_cases e : q=15
    · subst q; exact cert15oppositeTriples
    by_cases e : q=17
    · subst q; exact cert17oppositeTriples
    by_cases e : q=19
    · subst q; exact cert19oppositeTriples
    by_cases e : q=21
    · subst q; exact cert21oppositeTriples
    by_cases e : q=23
    · subst q; exact cert23oppositeTriples
    by_cases e : q=25
    · subst q; exact cert25oppositeTriples
    omega
  · change 2*4+1 ≤ q at fits
    by_cases e : q=9
    · subst q; exact cert9commonOdd
    by_cases e : q=11
    · subst q; exact cert11commonOdd
    by_cases e : q=13
    · subst q; exact cert13commonOdd
    by_cases e : q=15
    · subst q; exact cert15commonOdd
    by_cases e : q=17
    · subst q; exact cert17commonOdd
    by_cases e : q=19
    · subst q; exact cert19commonOdd
    by_cases e : q=21
    · subst q; exact cert21commonOdd
    by_cases e : q=23
    · subst q; exact cert23commonOdd
    by_cases e : q=25
    · subst q; exact cert25commonOdd
    omega
  · change 2*5+1 ≤ q at fits
    by_cases e : q=11
    · subst q; exact cert11mixed
    by_cases e : q=13
    · subst q; exact cert13mixed
    by_cases e : q=15
    · subst q; exact cert15mixed
    by_cases e : q=17
    · subst q; exact cert17mixed
    by_cases e : q=19
    · subst q; exact cert19mixed
    by_cases e : q=21
    · subst q; exact cert21mixed
    by_cases e : q=23
    · subst q; exact cert23mixed
    by_cases e : q=25
    · subst q; exact cert25mixed
    omega

end AntimagicTrees
