import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

private def actualSeed (i : Nat) : SixSeed := fun a p =>
  if p.val < 4 then ⟨seedEntry (orbitBoard6 i) a p % 6,Nat.mod_lt _ (by decide)⟩ else a

private def memberCheck (i : Nat) : Bool :=
  let A := orbitBoard6 i
  (List.finRange 6).all (fun a => (List.finRange 4).all fun p => seedEntry A a p < 6) &&
  (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    (List.finRange 4).any fun p => seedEntry A a p == seedEntry A b p

private theorem actualSeed_valid (i : Nat) (h : memberCheck i = true) :
    (actualSeed i).admissible ∧ (actualSeed i).board = finishedBoard (orbitBoard6 i) := by
  simp only [memberCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
    forall_const,true_and,decide_eq_true_eq,beq_iff_eq] at h
  constructor
  · refine ⟨fun a => ⟨rfl,rfl⟩,?_⟩
    intro a b
    obtain ⟨p,eq⟩ := h.2 a b
    let j : Fin 6 := ⟨p.val,by omega⟩
    exact ⟨j,by simp [actualSeed,j,p.isLt,eq]⟩
  · apply List.map_congr_left
    intro a _
    apply List.map_congr_left
    intro p _
    by_cases hp : p.val < 4
    · exact (by simp [actualSeed,seedValues,hp,Nat.mod_eq_of_lt (h.1 a ⟨p.val,hp⟩)])
    · simp [actualSeed,seedValues,hp]

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem memberBlock0 : ((List.range 96).all fun t => memberCheck (0+t)) = true := by decide +kernel

private theorem memberBlock96 : ((List.range 96).all fun t => memberCheck (96+t)) = true := by decide +kernel

private theorem memberBlock192 : ((List.range 96).all fun t => memberCheck (192+t)) = true := by decide +kernel

private theorem memberBlock288 : ((List.range 96).all fun t => memberCheck (288+t)) = true := by decide +kernel

private theorem memberBlock384 : ((List.range 96).all fun t => memberCheck (384+t)) = true := by decide +kernel

private theorem memberBlock480 : ((List.range 96).all fun t => memberCheck (480+t)) = true := by decide +kernel

private theorem memberBlock576 : ((List.range 96).all fun t => memberCheck (576+t)) = true := by decide +kernel

private theorem memberBlock672 : ((List.range 96).all fun t => memberCheck (672+t)) = true := by decide +kernel

private theorem memberBlock768 : ((List.range 96).all fun t => memberCheck (768+t)) = true := by decide +kernel

private theorem memberBlock864 : ((List.range 96).all fun t => memberCheck (864+t)) = true := by decide +kernel

private theorem memberBlock960 : ((List.range 96).all fun t => memberCheck (960+t)) = true := by decide +kernel

private theorem memberBlock1056 : ((List.range 96).all fun t => memberCheck (1056+t)) = true := by decide +kernel

private theorem memberBlock1152 : ((List.range 96).all fun t => memberCheck (1152+t)) = true := by decide +kernel

private theorem memberBlock1248 : ((List.range 96).all fun t => memberCheck (1248+t)) = true := by decide +kernel

private theorem memberBlock1344 : ((List.range 96).all fun t => memberCheck (1344+t)) = true := by decide +kernel

private theorem memberBlock1440 : ((List.range 96).all fun t => memberCheck (1440+t)) = true := by decide +kernel

private theorem memberBlock1536 : ((List.range 96).all fun t => memberCheck (1536+t)) = true := by decide +kernel

private theorem memberBlock1632 : ((List.range 96).all fun t => memberCheck (1632+t)) = true := by decide +kernel

private theorem memberBlock1728 : ((List.range 96).all fun t => memberCheck (1728+t)) = true := by decide +kernel

private theorem memberBlock1824 : ((List.range 96).all fun t => memberCheck (1824+t)) = true := by decide +kernel

private theorem memberBlock1920 : ((List.range 96).all fun t => memberCheck (1920+t)) = true := by decide +kernel

private theorem memberBlock2016 : ((List.range 96).all fun t => memberCheck (2016+t)) = true := by decide +kernel

private theorem memberBlock2112 : ((List.range 96).all fun t => memberCheck (2112+t)) = true := by decide +kernel

private theorem memberBlock2208 : ((List.range 96).all fun t => memberCheck (2208+t)) = true := by decide +kernel

private theorem memberBlock2304 : ((List.range 96).all fun t => memberCheck (2304+t)) = true := by decide +kernel

private theorem memberBlock2400 : ((List.range 96).all fun t => memberCheck (2400+t)) = true := by decide +kernel

private theorem memberBlock2496 : ((List.range 96).all fun t => memberCheck (2496+t)) = true := by decide +kernel

private theorem memberBlock2592 : ((List.range 96).all fun t => memberCheck (2592+t)) = true := by decide +kernel

private theorem memberBlock2688 : ((List.range 96).all fun t => memberCheck (2688+t)) = true := by decide +kernel

private theorem memberBlock2784 : ((List.range 96).all fun t => memberCheck (2784+t)) = true := by decide +kernel

private theorem memberBlock2880 : ((List.range 96).all fun t => memberCheck (2880+t)) = true := by decide +kernel

private theorem memberBlock2976 : ((List.range 96).all fun t => memberCheck (2976+t)) = true := by decide +kernel

private theorem memberBlock3072 : ((List.range 96).all fun t => memberCheck (3072+t)) = true := by decide +kernel

private theorem memberBlock3168 : ((List.range 96).all fun t => memberCheck (3168+t)) = true := by decide +kernel

private theorem memberBlock3264 : ((List.range 96).all fun t => memberCheck (3264+t)) = true := by decide +kernel

private theorem memberBlock3360 : ((List.range 96).all fun t => memberCheck (3360+t)) = true := by decide +kernel

private theorem memberBlock3456 : ((List.range 96).all fun t => memberCheck (3456+t)) = true := by decide +kernel

private theorem memberBlock3552 : ((List.range 96).all fun t => memberCheck (3552+t)) = true := by decide +kernel

private theorem memberBlock3648 : ((List.range 96).all fun t => memberCheck (3648+t)) = true := by decide +kernel

private theorem memberBlock3744 : ((List.range 96).all fun t => memberCheck (3744+t)) = true := by decide +kernel

private theorem memberBlock3840 : ((List.range 96).all fun t => memberCheck (3840+t)) = true := by decide +kernel

private theorem memberBlock3936 : ((List.range 96).all fun t => memberCheck (3936+t)) = true := by decide +kernel

private theorem memberBlock4032 : ((List.range 96).all fun t => memberCheck (4032+t)) = true := by decide +kernel

private theorem memberBlock4128 : ((List.range 96).all fun t => memberCheck (4128+t)) = true := by decide +kernel

private theorem memberBlock4224 : ((List.range 96).all fun t => memberCheck (4224+t)) = true := by decide +kernel

private theorem memberBlock4320 : ((List.range 96).all fun t => memberCheck (4320+t)) = true := by decide +kernel

private theorem memberBlock4416 : ((List.range 96).all fun t => memberCheck (4416+t)) = true := by decide +kernel

private theorem memberBlock4512 : ((List.range 96).all fun t => memberCheck (4512+t)) = true := by decide +kernel

private theorem memberBlock4608 : ((List.range 96).all fun t => memberCheck (4608+t)) = true := by decide +kernel

private theorem memberBlock4704 : ((List.range 96).all fun t => memberCheck (4704+t)) = true := by decide +kernel

private theorem memberBlock4800 : ((List.range 96).all fun t => memberCheck (4800+t)) = true := by decide +kernel

private theorem memberBlock4896 : ((List.range 96).all fun t => memberCheck (4896+t)) = true := by decide +kernel

private theorem memberBlock4992 : ((List.range 96).all fun t => memberCheck (4992+t)) = true := by decide +kernel

private theorem memberBlock5088 : ((List.range 96).all fun t => memberCheck (5088+t)) = true := by decide +kernel

private theorem memberBlock5184 : ((List.range 96).all fun t => memberCheck (5184+t)) = true := by decide +kernel

private theorem memberBlock5280 : ((List.range 96).all fun t => memberCheck (5280+t)) = true := by decide +kernel

private theorem memberBlock5376 : ((List.range 96).all fun t => memberCheck (5376+t)) = true := by decide +kernel

private theorem memberBlock5472 : ((List.range 96).all fun t => memberCheck (5472+t)) = true := by decide +kernel

private theorem memberBlock5568 : ((List.range 96).all fun t => memberCheck (5568+t)) = true := by decide +kernel

private theorem memberBlock5664 : ((List.range 96).all fun t => memberCheck (5664+t)) = true := by decide +kernel

private theorem memberBlock5760 : ((List.range 96).all fun t => memberCheck (5760+t)) = true := by decide +kernel

private theorem memberBlock5856 : ((List.range 63).all fun t => memberCheck (5856+t)) = true := by decide +kernel

/-- Every listed representative is itself an admissible finite seed. -/
theorem catalogMember (i : Nat) (hi : i < 5919) :
    ∃ s : SixSeed, s.admissible ∧ s.board = finishedBoard (orbitBoard6 i) := by
  refine ⟨actualSeed i,actualSeed_valid _ ?_⟩
  by_cases h31 : i < 2976
  ·
    by_cases h15 : i < 1440
    ·
      by_cases h7 : i < 672
      ·
        by_cases h3 : i < 288
        ·
          by_cases h1 : i < 96
          ·
            exact orbitInterval memberBlock0 (by omega) (by omega)
          ·
            by_cases h2 : i < 192
            ·
              exact orbitInterval memberBlock96 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock192 (by omega) (by omega)
        ·
          by_cases h5 : i < 480
          ·
            by_cases h4 : i < 384
            ·
              exact orbitInterval memberBlock288 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock384 (by omega) (by omega)
          ·
            by_cases h6 : i < 576
            ·
              exact orbitInterval memberBlock480 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock576 (by omega) (by omega)
      ·
        by_cases h11 : i < 1056
        ·
          by_cases h9 : i < 864
          ·
            by_cases h8 : i < 768
            ·
              exact orbitInterval memberBlock672 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock768 (by omega) (by omega)
          ·
            by_cases h10 : i < 960
            ·
              exact orbitInterval memberBlock864 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock960 (by omega) (by omega)
        ·
          by_cases h13 : i < 1248
          ·
            by_cases h12 : i < 1152
            ·
              exact orbitInterval memberBlock1056 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock1152 (by omega) (by omega)
          ·
            by_cases h14 : i < 1344
            ·
              exact orbitInterval memberBlock1248 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock1344 (by omega) (by omega)
    ·
      by_cases h23 : i < 2208
      ·
        by_cases h19 : i < 1824
        ·
          by_cases h17 : i < 1632
          ·
            by_cases h16 : i < 1536
            ·
              exact orbitInterval memberBlock1440 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock1536 (by omega) (by omega)
          ·
            by_cases h18 : i < 1728
            ·
              exact orbitInterval memberBlock1632 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock1728 (by omega) (by omega)
        ·
          by_cases h21 : i < 2016
          ·
            by_cases h20 : i < 1920
            ·
              exact orbitInterval memberBlock1824 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock1920 (by omega) (by omega)
          ·
            by_cases h22 : i < 2112
            ·
              exact orbitInterval memberBlock2016 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock2112 (by omega) (by omega)
      ·
        by_cases h27 : i < 2592
        ·
          by_cases h25 : i < 2400
          ·
            by_cases h24 : i < 2304
            ·
              exact orbitInterval memberBlock2208 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock2304 (by omega) (by omega)
          ·
            by_cases h26 : i < 2496
            ·
              exact orbitInterval memberBlock2400 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock2496 (by omega) (by omega)
        ·
          by_cases h29 : i < 2784
          ·
            by_cases h28 : i < 2688
            ·
              exact orbitInterval memberBlock2592 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock2688 (by omega) (by omega)
          ·
            by_cases h30 : i < 2880
            ·
              exact orbitInterval memberBlock2784 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock2880 (by omega) (by omega)
  ·
    by_cases h46 : i < 4416
    ·
      by_cases h38 : i < 3648
      ·
        by_cases h34 : i < 3264
        ·
          by_cases h32 : i < 3072
          ·
            exact orbitInterval memberBlock2976 (by omega) (by omega)
          ·
            by_cases h33 : i < 3168
            ·
              exact orbitInterval memberBlock3072 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock3168 (by omega) (by omega)
        ·
          by_cases h36 : i < 3456
          ·
            by_cases h35 : i < 3360
            ·
              exact orbitInterval memberBlock3264 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock3360 (by omega) (by omega)
          ·
            by_cases h37 : i < 3552
            ·
              exact orbitInterval memberBlock3456 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock3552 (by omega) (by omega)
      ·
        by_cases h42 : i < 4032
        ·
          by_cases h40 : i < 3840
          ·
            by_cases h39 : i < 3744
            ·
              exact orbitInterval memberBlock3648 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock3744 (by omega) (by omega)
          ·
            by_cases h41 : i < 3936
            ·
              exact orbitInterval memberBlock3840 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock3936 (by omega) (by omega)
        ·
          by_cases h44 : i < 4224
          ·
            by_cases h43 : i < 4128
            ·
              exact orbitInterval memberBlock4032 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock4128 (by omega) (by omega)
          ·
            by_cases h45 : i < 4320
            ·
              exact orbitInterval memberBlock4224 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock4320 (by omega) (by omega)
    ·
      by_cases h54 : i < 5184
      ·
        by_cases h50 : i < 4800
        ·
          by_cases h48 : i < 4608
          ·
            by_cases h47 : i < 4512
            ·
              exact orbitInterval memberBlock4416 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock4512 (by omega) (by omega)
          ·
            by_cases h49 : i < 4704
            ·
              exact orbitInterval memberBlock4608 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock4704 (by omega) (by omega)
        ·
          by_cases h52 : i < 4992
          ·
            by_cases h51 : i < 4896
            ·
              exact orbitInterval memberBlock4800 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock4896 (by omega) (by omega)
          ·
            by_cases h53 : i < 5088
            ·
              exact orbitInterval memberBlock4992 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock5088 (by omega) (by omega)
      ·
        by_cases h58 : i < 5568
        ·
          by_cases h56 : i < 5376
          ·
            by_cases h55 : i < 5280
            ·
              exact orbitInterval memberBlock5184 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock5280 (by omega) (by omega)
          ·
            by_cases h57 : i < 5472
            ·
              exact orbitInterval memberBlock5376 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock5472 (by omega) (by omega)
        ·
          by_cases h60 : i < 5760
          ·
            by_cases h59 : i < 5664
            ·
              exact orbitInterval memberBlock5568 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock5664 (by omega) (by omega)
          ·
            by_cases h61 : i < 5856
            ·
              exact orbitInterval memberBlock5760 (by omega) (by omega)
            ·
              exact orbitInterval memberBlock5856 (by omega) (by omega)

end RyserConjecture.Replay
