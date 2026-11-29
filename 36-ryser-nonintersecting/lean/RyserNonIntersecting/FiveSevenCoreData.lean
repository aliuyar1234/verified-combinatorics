import RyserNonIntersecting.FiveSevenCheck

namespace RyserNonIntersecting.FiveSevenData
open FiveSeven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem node7S0C0C0 : Model [256,273,4130,4147,65604,85,102,69989,66098] false → False :=
  forceStep _ false [(3,0),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69989,66098] false [(3,0),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S0C0C1 : Model [256,273,4130,4147,65604,85,102,69989,66083] false → False :=
  forceStep _ false [(3,0),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69989,66083] false [(3,0),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S0C0 : Model [256,273,4130,4147,65604,85,102,69989] false → False :=
  forceStep _ false [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69989] false [(2,0),(2,1),(4,0)] = [66098,66083] by decide +kernel]
    exact (consCases node7S0C0C0 (consCases node7S0C0C1 nilCases)))

private theorem node7S0C1C0 : Model [256,273,4130,4147,65604,85,102,69974,66098] false → False :=
  forceStep _ false [(3,0),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69974,66098] false [(3,0),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S0C1C1 : Model [256,273,4130,4147,65604,85,102,69974,66083] false → False :=
  forceStep _ false [(3,0),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69974,66083] false [(3,0),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S0C1 : Model [256,273,4130,4147,65604,85,102,69974] false → False :=
  forceStep _ false [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102,69974] false [(2,0),(2,1),(4,0)] = [66098,66083] by decide +kernel]
    exact (consCases node7S0C1C0 (consCases node7S0C1C1 nilCases)))

private theorem node7S0 : Model [256,273,4130,4147,65604,85,102] true → False :=
  forceStep _ true [(2,0),(3,0),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,102] false [(2,0),(3,0),(4,0)] = [69989,69974] by decide +kernel]
    exact (consCases node7S0C0 (consCases node7S0C1 nilCases)))

private theorem node7S1C0 : Model [256,273,4130,4147,65604,85,65638,4708] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,4708] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C1C0 : Model [256,273,4130,4147,65604,85,65638,8804,69972] false → False :=
  forceStep _ false [(0,4),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8804,69972] false [(0,4),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C1C1 : Model [256,273,4130,4147,65604,85,65638,8804,69989] false → False :=
  forceStep _ false [(1,6),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8804,69989] false [(1,6),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C1 : Model [256,273,4130,4147,65604,85,65638,8804] false → False :=
  forceStep _ false [(2,0),(2,2),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8804] false [(2,0),(2,2),(4,0)] = [69972,69989] by decide +kernel]
    exact (consCases node7S1C1C0 (consCases node7S1C1C1 nilCases)))

private theorem node7S1C2 : Model [256,273,4130,4147,65604,85,65638,4678] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,4678] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C3C0 : Model [256,273,4130,4147,65604,85,65638,8774,69957] false → False :=
  forceStep _ false [(1,4),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8774,69957] false [(1,4),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C3C1 : Model [256,273,4130,4147,65604,85,65638,8774,69974] false → False :=
  forceStep _ false [(0,6),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8774,69974] false [(0,6),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S1C3 : Model [256,273,4130,4147,65604,85,65638,8774] false → False :=
  forceStep _ false [(2,0),(2,2),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638,8774] false [(2,0),(2,2),(4,0)] = [69957,69974] by decide +kernel]
    exact (consCases node7S1C3C0 (consCases node7S1C3C1 nilCases)))

private theorem node7S1 : Model [256,273,4130,4147,65604,85,65638] true → False :=
  forceStep _ true [(2,0),(2,1),(3,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,65638] false [(2,0),(2,1),(3,0)] = [4708,8804,4678,8774] by decide +kernel]
    exact (consCases node7S1C0 (consCases node7S1C1 (consCases node7S1C2 (consCases node7S1C3 nilCases)))))

private theorem node7S2C0 : Model [256,273,4130,4147,65604,85,131174,4708] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,4708] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C1C0C0 : Model [256,273,4130,4147,65604,85,131174,8804,135508,69989] false → False :=
  forceStep _ false [(0,4),(1,6),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8804,135508,69989] false [(0,4),(1,6),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C1C0 : Model [256,273,4130,4147,65604,85,131174,8804,135508] false → False :=
  forceStep _ false [(0,4),(4,0),(4,2)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8804,135508] false [(0,4),(4,0),(4,2)] = [69989] by decide +kernel]
    exact (consCases node7S2C1C0C0 nilCases))

private theorem node7S2C1C1C0 : Model [256,273,4130,4147,65604,85,131174,8804,69989,135508] false → False :=
  forceStep _ false [(0,4),(1,6),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8804,69989,135508] false [(0,4),(1,6),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C1C1 : Model [256,273,4130,4147,65604,85,131174,8804,69989] false → False :=
  forceStep _ false [(1,6),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8804,69989] false [(1,6),(4,0),(4,1)] = [135508] by decide +kernel]
    exact (consCases node7S2C1C1C0 nilCases))

private theorem node7S2C1 : Model [256,273,4130,4147,65604,85,131174,8804] false → False :=
  forceStep _ false [(2,0),(2,2),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8804] false [(2,0),(2,2),(4,0)] = [135508,69989] by decide +kernel]
    exact (consCases node7S2C1C0 (consCases node7S2C1C1 nilCases)))

private theorem node7S2C2 : Model [256,273,4130,4147,65604,85,131174,4678] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,4678] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C3C0C0 : Model [256,273,4130,4147,65604,85,131174,8774,135493,69974] false → False :=
  forceStep _ false [(0,6),(1,4),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8774,135493,69974] false [(0,6),(1,4),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C3C0 : Model [256,273,4130,4147,65604,85,131174,8774,135493] false → False :=
  forceStep _ false [(1,4),(4,0),(4,2)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8774,135493] false [(1,4),(4,0),(4,2)] = [69974] by decide +kernel]
    exact (consCases node7S2C3C0C0 nilCases))

private theorem node7S2C3C1C0 : Model [256,273,4130,4147,65604,85,131174,8774,69974,135493] false → False :=
  forceStep _ false [(0,6),(1,4),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8774,69974,135493] false [(0,6),(1,4),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S2C3C1 : Model [256,273,4130,4147,65604,85,131174,8774,69974] false → False :=
  forceStep _ false [(0,6),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8774,69974] false [(0,6),(4,0),(4,1)] = [135493] by decide +kernel]
    exact (consCases node7S2C3C1C0 nilCases))

private theorem node7S2C3 : Model [256,273,4130,4147,65604,85,131174,8774] false → False :=
  forceStep _ false [(2,0),(2,2),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174,8774] false [(2,0),(2,2),(4,0)] = [135493,69974] by decide +kernel]
    exact (consCases node7S2C3C0 (consCases node7S2C3C1 nilCases)))

private theorem node7S2 : Model [256,273,4130,4147,65604,85,131174] true → False :=
  forceStep _ true [(2,0),(2,1),(3,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,131174] false [(2,0),(2,1),(3,0)] = [4708,8804,4678,8774] by decide +kernel]
    exact (consCases node7S2C0 (consCases node7S2C1 (consCases node7S2C2 (consCases node7S2C3 nilCases)))))

private theorem node7S3 : Model [256,273,4130,4147,65604,85,4198] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,4198] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S4 : Model [256,273,4130,4147,65604,85,8294] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85,8294] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S5 : Model [256,273,4130,4147,65604,65621,65638] true → False :=
  forceStep _ true [(2,0),(3,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,65638] false [(2,0),(3,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S6 : Model [256,273,4130,4147,65604,65621,131174] true → False :=
  forceStep _ true [(2,0),(2,1),(3,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,131174] false [(2,0),(2,1),(3,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C0C0 : Model [256,273,4130,4147,65604,65621,69990,70160,74034] false → False :=
  forceStep _ false [(2,1),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70160,74034] false [(2,1),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C0C1 : Model [256,273,4130,4147,65604,65621,69990,70160,74019] false → False :=
  forceStep _ false [(2,1),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70160,74019] false [(2,1),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C0 : Model [256,273,4130,4147,65604,65621,69990,70160] false → False :=
  forceStep _ false [(2,0),(3,0),(3,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70160] false [(2,0),(3,0),(3,1)] = [74034,74019] by decide +kernel]
    exact (consCases node7S7C0C0 (consCases node7S7C0C1 nilCases)))

private theorem node7S7C1C0 : Model [256,273,4130,4147,65604,65621,69990,70145,74034] false → False :=
  forceStep _ false [(2,1),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70145,74034] false [(2,1),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C1C1 : Model [256,273,4130,4147,65604,65621,69990,70145,74019] false → False :=
  forceStep _ false [(2,1),(4,0),(4,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70145,74019] false [(2,1),(4,0),(4,1)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C1 : Model [256,273,4130,4147,65604,65621,69990,70145] false → False :=
  forceStep _ false [(2,0),(3,0),(3,1)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,70145] false [(2,0),(3,0),(3,1)] = [74034,74019] by decide +kernel]
    exact (consCases node7S7C1C0 (consCases node7S7C1C1 nilCases)))

private theorem node7S7C2 : Model [256,273,4130,4147,65604,65621,69990,4692] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,4692] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7C3 : Model [256,273,4130,4147,65604,65621,69990,4677] false → False :=
  forceStep _ false [(3,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990,4677] false [(3,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S7 : Model [256,273,4130,4147,65604,65621,69990] true → False :=
  forceStep _ true [(2,0),(2,1),(3,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621,69990] false [(2,0),(2,1),(3,0)] = [70160,70145,4692,4677] by decide +kernel]
    exact (consCases node7S7C0 (consCases node7S7C1 (consCases node7S7C2 (consCases node7S7C3 nilCases)))))

private theorem node7S8 : Model [256,273,4130,4147,65604,131157,196710] true → False :=
  forceStep _ true [(2,0),(2,1),(3,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,131157,196710] false [(2,0),(2,1),(3,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S9 : Model [256,273,4130,4147,65604,131157,4198] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,131157,4198] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S10 : Model [256,273,4130,4147,65604,131157,8294] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,131157,8294] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S11 : Model [256,273,4130,4147,65604,4181,4198] true → False :=
  forceStep _ true [(2,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181,4198] false [(2,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S12 : Model [256,273,4130,4147,65604,4181,8294] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181,8294] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S13 : Model [256,273,4130,4147,65604,4181,358] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181,358] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S14 : Model [256,273,4130,4147,65604,4181,69990] true → False :=
  forceStep _ true [(2,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181,69990] false [(2,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S15 : Model [256,273,4130,4147,65604,4181,614] true → False :=
  forceStep _ true [(2,0),(3,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181,614] false [(2,0),(3,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S16 : Model [256,273,4130,4147,65604,8277,8294] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,8277,8294] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S17 : Model [256,273,4130,4147,65604,8277,12390] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,8277,12390] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node7S18 : Model [256,273,4130,4147,65604,8277,614] true → False :=
  forceStep _ true [(2,0),(2,1),(4,0)] (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,8277,614] false [(2,0),(2,1),(4,0)] = [] by decide +kernel]
    exact nilCases)

private theorem node6S0 : Model [256,273,4130,4147,65604,85] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,85] true [] = [102,65638,131174,4198,8294,358,614] by decide +kernel]
    exact (consCases node7S0 (consCases node7S1 (consCases node7S2 (consCases node7S3 (consCases node7S4 (consCases (embed _ _ true [2,3,0,1,4,5,6] [0,1,3,2,4] (by decide +kernel) node7S3) (consCases (embed _ _ true [2,3,0,1,4,5,6] [0,1,3,2,4] (by decide +kernel) node7S4) nilCases))))))))

private theorem node6S1 : Model [256,273,4130,4147,65604,65621] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,65621] true [] = [102,65638,131174,4198,8294,358,69990,614] by decide +kernel]
    exact (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S1) (consCases node7S5 (consCases node7S6 (consCases (embed _ _ true [0,1,4,5,2,3,6] [0,1,2,4,3] (by decide +kernel) node7S5) (consCases (embed _ _ true [0,1,4,5,2,3,6] [0,1,2,4,3] (by decide +kernel) node7S6) (consCases (embed _ _ true [2,3,4,5,0,1,6] [0,1,3,4,2] (by decide +kernel) node7S5) (consCases node7S7 (consCases (embed _ _ true [2,3,4,5,0,1,6] [0,1,3,4,2] (by decide +kernel) node7S6) nilCases)))))))))

private theorem node6S2 : Model [256,273,4130,4147,65604,131157] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,131157] true [] = [102,65638,131174,196710,4198,8294,358,614] by decide +kernel]
    exact (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S2) (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S6) (consCases (embed _ _ true [0,1,2,3,5,6,4] [0,1,2,3,4] (by decide +kernel) node7S6) (consCases node7S8 (consCases node7S9 (consCases node7S10 (consCases (embed _ _ true [2,3,0,1,4,5,6] [0,1,3,2,4] (by decide +kernel) node7S9) (consCases (embed _ _ true [2,3,0,1,4,5,6] [0,1,3,2,4] (by decide +kernel) node7S10) nilCases)))))))))

private theorem node6S3 : Model [256,273,4130,4147,65604,4181] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,4181] true [] = [102,65638,131174,4198,8294,358,69990,614] by decide +kernel]
    exact (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S3) (consCases (embed _ _ true [0,1,4,6,2,3,5] [0,1,2,4,3] (by decide +kernel) node7S5) (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S9) (consCases node7S11 (consCases node7S12 (consCases node7S13 (consCases node7S14 (consCases node7S15 nilCases)))))))))

private theorem node6S4 : Model [256,273,4130,4147,65604,8277] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,8277] true [] = [102,65638,131174,4198,8294,12390,358,614] by decide +kernel]
    exact (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S4) (consCases (embed _ _ true [0,1,4,6,2,3,5] [0,1,2,4,3] (by decide +kernel) node7S6) (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S10) (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S12) (consCases node7S16 (consCases node7S17 (consCases (embed _ _ true [2,3,0,1,4,6,5] [0,1,3,2,4] (by decide +kernel) node7S15) (consCases node7S18 nilCases)))))))))

private theorem node6S5 : Model [256,273,4130,4147,65604,69973] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604,69973] true [] = [65638,4198,358,69990] by decide +kernel]
    exact (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S7) (consCases (embed _ _ true [0,1,2,3,4,6,5] [0,1,2,3,4] (by decide +kernel) node7S14) (consCases (embed _ _ true [2,3,0,1,4,6,5] [0,1,3,2,4] (by decide +kernel) node7S14) (consCases (embed _ _ true [0,1,2,3,5,6,4] [0,1,3,2,4] (by decide +kernel) node7S7) nilCases)))))

theorem closeAABBC : Model [256,273,4130,4147,65604] true → False :=
  projectStep _ (by decide +kernel) (by
    rw [show candidates [256,273,4130,4147,65604] true [] = [85,65621,131157,4181,8277,341,69973,597] by decide +kernel]
    exact (consCases node6S0 (consCases node6S1 (consCases node6S2 (consCases node6S3 (consCases node6S4 (consCases (embed _ _ true [2,3,0,1,4,5] [0,1,3,2,4] (by decide +kernel) node6S3) (consCases node6S5 (consCases (embed _ _ true [2,3,0,1,4,5] [0,1,3,2,4] (by decide +kernel) node6S4) nilCases)))))))))

end RyserNonIntersecting.FiveSevenData
