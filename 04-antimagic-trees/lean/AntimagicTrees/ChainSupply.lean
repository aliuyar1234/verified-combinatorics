import AntimagicTrees.AdjacentCores

namespace AntimagicTrees

private theorem chain5_0 : chainSupply 5 false :=
  ⟨⟨1,4,2,[1, 3],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain7_0 : chainSupply 7 false :=
  ⟨⟨1,6,2,[1, 5],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain9_0 : chainSupply 9 false :=
  ⟨⟨1,8,2,[1, 7],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain9_1 : chainSupply 9 true :=
  ⟨⟨1,8,2,[1, 4, 3],[5, 6, 7]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain11_0 : chainSupply 11 false :=
  ⟨⟨1,10,2,[1, 9],[]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain11_1 : chainSupply 11 true :=
  ⟨⟨1,10,2,[1, 6, 3],[5, 8, 9]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain13_0 : chainSupply 13 false :=
  ⟨⟨1,12,2,[1, 11],[]⟩,[(3,4,6)],by decide,by decide,by decide,by decide⟩

private theorem chain13_1 : chainSupply 13 true :=
  ⟨⟨1,12,2,[1, 8, 3],[5, 10, 11]⟩,[],by decide,by decide,by decide,by decide⟩

private theorem chain15_0 : chainSupply 15 false :=
  ⟨⟨1,14,2,[1, 13],[]⟩,[(3,4,7)],by decide,by decide,by decide,by decide⟩

private theorem chain15_1 : chainSupply 15 true :=
  ⟨⟨1,14,2,[1, 9, 4],[6, 11, 13]⟩,[(3,5,7)],by decide,by decide,by decide,by decide⟩

private theorem chain17_0 : chainSupply 17 false :=
  ⟨⟨1,16,2,[1, 15],[]⟩,[(3,5,8),(4,6,7)],by decide,by decide,by decide,by decide⟩

private theorem chain17_1 : chainSupply 17 true :=
  ⟨⟨1,16,2,[1, 12, 3],[5, 14, 15]⟩,[(4,6,7)],by decide,by decide,by decide,by decide⟩

private theorem chain19_0 : chainSupply 19 false :=
  ⟨⟨1,18,2,[1, 17],[]⟩,[(3,4,7),(5,6,8)],by decide,by decide,by decide,by decide⟩

private theorem chain19_1 : chainSupply 19 true :=
  ⟨⟨1,18,2,[1, 14, 3],[5, 16, 17]⟩,[(4,6,9)],by decide,by decide,by decide,by decide⟩

private theorem chain21_0 : chainSupply 21 false :=
  ⟨⟨1,20,2,[1, 19],[]⟩,[(3,4,7),(5,6,10)],by decide,by decide,by decide,by decide⟩

private theorem chain21_1 : chainSupply 21 true :=
  ⟨⟨1,20,2,[1, 15, 4],[6, 17, 19]⟩,[(3,8,10),(5,7,9)],by decide,by decide,by decide,by decide⟩

private theorem chain23_0 : chainSupply 23 false :=
  ⟨⟨1,22,2,[1, 21],[]⟩,[(3,6,9),(4,7,11),(5,8,10)],by decide,by decide,by decide,by decide⟩

private theorem chain23_1 : chainSupply 23 true :=
  ⟨⟨1,22,2,[1, 18, 3],[5, 20, 21]⟩,[(4,7,11),(6,8,9)],by decide,by decide,by decide,by decide⟩

private theorem chain25_0 : chainSupply 25 false :=
  ⟨⟨1,24,2,[1, 23],[]⟩,[(3,4,7),(5,8,12),(6,9,10)],by decide,by decide,by decide,by decide⟩

private theorem chain25_1 : chainSupply 25 true :=
  ⟨⟨1,24,2,[1, 20, 3],[5, 22, 23]⟩,[(4,7,11),(6,9,10)],by decide,by decide,by decide,by decide⟩

theorem chain_supply (q : Nat) (odd : q%2=1) (b : Bool)
    (fits : 2*pairBudget (chainShape b)+1≤q) : chainSupply q b := by
  by_cases hi : q≤25
  · cases b
    · change 5 ≤ q at fits
      by_cases e : q=5
      · subst q; exact chain5_0
      by_cases e : q=7
      · subst q; exact chain7_0
      by_cases e : q=9
      · subst q; exact chain9_0
      by_cases e : q=11
      · subst q; exact chain11_0
      by_cases e : q=13
      · subst q; exact chain13_0
      by_cases e : q=15
      · subst q; exact chain15_0
      by_cases e : q=17
      · subst q; exact chain17_0
      by_cases e : q=19
      · subst q; exact chain19_0
      by_cases e : q=21
      · subst q; exact chain21_0
      by_cases e : q=23
      · subst q; exact chain23_0
      by_cases e : q=25
      · subst q; exact chain25_0
      omega
    · change 9 ≤ q at fits
      by_cases e : q=9
      · subst q; exact chain9_1
      by_cases e : q=11
      · subst q; exact chain11_1
      by_cases e : q=13
      · subst q; exact chain13_1
      by_cases e : q=15
      · subst q; exact chain15_1
      by_cases e : q=17
      · subst q; exact chain17_1
      by_cases e : q=19
      · subst q; exact chain19_1
      by_cases e : q=21
      · subst q; exact chain21_1
      by_cases e : q=23
      · subst q; exact chain23_1
      by_cases e : q=25
      · subst q; exact chain25_1
      omega
  · exact large_chain_supply (by omega) odd b

end AntimagicTrees
