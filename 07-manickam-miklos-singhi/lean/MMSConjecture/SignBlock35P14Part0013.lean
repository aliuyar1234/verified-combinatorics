import MMSConjecture.SignBlock35P14Part0009
import MMSConjecture.SignBlock35P14Part0012
namespace MMSConjecture.SignBlockN35P14
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e96 (.split e243 (.split e635 (.split e623 (.split e566 (.split e276 (.split e249 (.split e543 (.leaf [⟨1,e13⟩,⟨1,e19⟩,⟨1,e130⟩,⟨1,e284⟩,⟨1,e335⟩,⟨1,e354⟩,⟨1,e453⟩,⟨2,e626⟩] []) (.leaf [⟨1,e14⟩,⟨1,e22⟩,⟨1,e171⟩,⟨1,e338⟩,⟨1,e357⟩,⟨1,e403⟩,⟨1,e420⟩,⟨2,e543⟩] [])) (.leaf [⟨1,e20⟩,⟨1,e249⟩,⟨1,e355⟩,⟨1,e650⟩] [])) (.leaf [⟨1,e23⟩,⟨1,e276⟩,⟨1,e340⟩,⟨1,e627⟩] [])) (.leaf [⟨1,e23⟩,⟨1,e304⟩,⟨2,e566⟩] [])) (.leaf [⟨1,e92⟩,⟨1,e147⟩,⟨1,e623⟩,⟨1,e640⟩] [])) (.leaf [⟨1,e92⟩,⟨1,e147⟩,⟨1,e628⟩,⟨1,e635⟩] [])) (.leaf [⟨1,e26⟩,⟨2,e243⟩,⟨1,e650⟩] [])) (.split e591 (.split e243 .stored (.leaf [⟨1,e26⟩,⟨2,e243⟩,⟨1,e650⟩] [])) (.split e90 (.split e635 (.split e22 (.split e623 (.split e507 (.split e273 (.split e565 (.split e246 (.split e264 (.split e5 (.split e648 (.leaf [⟨1,e25⟩,⟨1,e300⟩,⟨1,e452⟩,⟨1,e591⟩,⟨1,e614⟩] []) (.leaf [⟨1,e26⟩,⟨1,e301⟩,⟨1,e402⟩,⟨1,e591⟩,⟨1,e648⟩] [])) (.leaf [⟨1,e5⟩,⟨1,e304⟩,⟨1,e453⟩,⟨1,e591⟩,⟨1,e616⟩] [])) (.leaf [⟨1,e26⟩,⟨1,e264⟩,⟨1,e403⟩,⟨1,e591⟩] [])) (.leaf [⟨1,e26⟩,⟨1,e246⟩,⟨1,e439⟩,⟨1,e591⟩] [])) (.leaf [⟨1,e38⟩,⟨1,e304⟩,⟨2,e565⟩] [])) (.leaf [⟨1,e35⟩,⟨1,e273⟩,⟨1,e391⟩,⟨1,e591⟩] [])) (.leaf [⟨1,e35⟩,⟨1,e472⟩,⟨2,e507⟩] [])) (.leaf [⟨1,e92⟩,⟨1,e147⟩,⟨1,e623⟩,⟨1,e640⟩] [])) (.split e260 (.split e243 (.split e276 (.split e129 (.split e267 (.split e647 (.split e251 (.split e612 (.leaf [⟨2,e8⟩,⟨3,e13⟩,⟨2,e91⟩,⟨1,e134⟩,⟨1,e138⟩,⟨1,e305⟩,⟨1,e366⟩,⟨2,e387⟩,⟨4,e580⟩,⟨3,e626⟩,⟨1,e638⟩,⟨2,e649⟩] []) (.leaf [⟨2,e22⟩,⟨1,e33⟩,⟨2,e92⟩,⟨1,e137⟩,⟨3,e591⟩,⟨1,e605⟩,⟨4,e612⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e251⟩,⟨1,e438⟩,⟨1,e591⟩] [])) (.leaf [⟨1,e92⟩,⟨1,e186⟩,⟨1,e591⟩,⟨1,e616⟩,⟨1,e647⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e267⟩,⟨1,e404⟩,⟨1,e591⟩] [])) (.split e659 (.split e600 (.split e231 (.split e721 (.split e649 (.split e16 (.leaf [⟨1,e11⟩,⟨1,e351⟩,⟨1,e418⟩,⟨1,e545⟩,⟨1,e650⟩] []) (.leaf [⟨1,e16⟩,⟨1,e287⟩,⟨1,e390⟩,⟨1,e591⟩] [])) (.split e614 (.split e5 (.split e283 (.leaf [⟨1,e16⟩,⟨1,e285⟩,⟨1,e398⟩,⟨1,e568⟩,⟨1,e615⟩] []) (.leaf [⟨1,e14⟩,⟨1,e283⟩,⟨1,e420⟩,⟨1,e591⟩,⟨1,e649⟩] [])) (.leaf [⟨1,e5⟩,⟨1,e304⟩,⟨1,e408⟩,⟨1,e591⟩,⟨1,e649⟩] [])) (.split e269 (.split e339 (.leaf [⟨1,e16⟩,⟨1,e434⟩,⟨1,e545⟩,⟨2,e590⟩] []) (.leaf [⟨1,e14⟩,⟨1,e22⟩,⟨1,e92⟩,⟨1,e129⟩,⟨1,e339⟩,⟨1,e591⟩,⟨2,e614⟩,⟨1,e649⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e269⟩,⟨1,e591⟩,⟨1,e614⟩] [])))) (.leaf [⟨1,e22⟩,⟨1,e129⟩,⟨1,e591⟩,⟨1,e650⟩,⟨1,e721⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e231⟩,⟨1,e407⟩,⟨1,e650⟩] [])) (.leaf [⟨2,e22⟩,⟨1,e92⟩,⟨1,e129⟩,⟨2,e591⟩,⟨2,e600⟩,⟨1,e641⟩] [])) (.leaf [⟨1,e96⟩,⟨1,e129⟩,⟨1,e591⟩,⟨1,e650⟩,⟨1,e659⟩] []))) (.leaf [⟨1,e22⟩,⟨1,e276⟩,⟨1,e395⟩,⟨1,e591⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e243⟩,⟨1,e358⟩,⟨1,e650⟩] [])) (.leaf [⟨1,e22⟩,⟨1,e260⟩,⟨1,e411⟩,⟨1,e591⟩] []))) (.leaf [⟨1,e92⟩,⟨1,e159⟩,⟨1,e591⟩,⟨1,e635⟩] [])) (.split e659 .stored (.leaf [⟨1,e90⟩,⟨1,e163⟩,⟨1,e591⟩,⟨1,e650⟩,⟨1,e659⟩] [])))))
private def table : List (Entry scheme) := [m5,m8,m9,m11,m13,m14,m16,m19,m20,m22,m23,m25,m26,m33,m35,m38,m90,m91,m92,m96,m129,m130,m134,m137,m138,m147,m159,m163,m171,m186,m231,m243,m246,m249,m251,m260,m264,m267,m269,m273,m276,m283,m284,m285,m287,m300,m301,m304,m305,m335,m338,m339,m340,m351,m354,m355,m357,m358,m366,m387,m390,m391,m395,m398,m402,m403,m404,m407,m408,m411,m418,m420,m434,m438,m439,m452,m453,m472,m507,m517,m525,m543,m545,m565,m566,m568,m574,m575,m580,m590,m591,m600,m605,m612,m614,m615,m616,m623,m626,m627,m628,m635,m638,m640,m641,m647,m648,m649,m650,m659,m721]
theorem region13 : Excludes (model scheme) [e575,e9,e517,e574,e525] [e92,e650] := by
  refine verify_initial scheme table [⟨[e659,e575,e9,e517,e574,e525],[e90,e591,e96,e92,e650]⟩,⟨[e243,e591,e575,e9,e517,e574,e525],[e96,e92,e650]⟩] ?_ [e575,e9,e517,e574,e525] [e92,e650] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact region9
    · exact region12
  · decide +kernel

end MMSConjecture.SignBlockN35P14
