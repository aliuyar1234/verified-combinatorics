import MMSConjecture.SignBlock35P16Part0001
import MMSConjecture.SignBlock35P16Part0003
namespace MMSConjecture.SignBlockN35P16
open MMSConjecture.PoolSignGeometry
open MMSConjecture.PoolSignGeometry.Wide
open MMSConjecture.PoolCone
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def tree : Tree Box := (.split e32 (.split e193 (.split e1 (.split e17 (.leaf [⟨1,e29⟩,⟨1,e34⟩,⟨3,e214⟩,⟨1,e1198⟩] []) (.leaf [⟨4,e7⟩,⟨4,e17⟩,⟨2,e229⟩,⟨2,e327⟩,⟨3,e477⟩,⟨1,e535⟩,⟨1,e619⟩,⟨1,e641⟩] [])) (.split e224 (.split e350 (.split e210 (.leaf [⟨2,e28⟩,⟨2,e31⟩,⟨1,e524⟩,⟨1,e557⟩,⟨2,e658⟩,⟨1,e724⟩,⟨2,e748⟩] []) (.leaf [⟨1,e29⟩,⟨1,e36⟩,⟨1,e210⟩,⟨1,e543⟩] [])) (.leaf [⟨2,e1⟩,⟨2,e29⟩,⟨1,e35⟩,⟨1,e38⟩,⟨3,e350⟩,⟨2,e502⟩,⟨1,e543⟩,⟨1,e629⟩,⟨1,e663⟩] [])) (.leaf [⟨2,e1⟩,⟨2,e21⟩,⟨3,e224⟩,⟨1,e525⟩,⟨1,e649⟩] []))) (.leaf [⟨2,e8⟩,⟨2,e18⟩,⟨5,e193⟩] [])) (.split e29 .stored (.split e270 (.split e346 (.split e31 (.split e355 (.leaf [⟨2,e29⟩,⟨2,e32⟩,⟨2,e358⟩,⟨2,e493⟩,⟨2,e655⟩,⟨1,e659⟩] []) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e355⟩,⟨1,e686⟩,⟨1,e725⟩] [])) (.split e535 (.split e166 (.split e498 (.split e661 .stored (.split e355 (.split e274 (.split e28 (.leaf [⟨2,e29⟩,⟨2,e30⟩,⟨2,e532⟩,⟨2,e613⟩,⟨3,e737⟩] []) (.split e565 (.split e568 (.leaf [⟨2,e31⟩,⟨2,e32⟩,⟨3,e611⟩,⟨6,e1251⟩,⟨2,e1261⟩] []) (.leaf [⟨1,e28⟩,⟨1,e30⟩,⟨1,e568⟩,⟨1,e661⟩,⟨1,e748⟩] [])) (.leaf [⟨1,e28⟩,⟨1,e31⟩,⟨1,e565⟩,⟨1,e661⟩,⟨1,e750⟩] []))) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e274⟩,⟨1,e661⟩] [])) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e355⟩,⟨2,e661⟩] []))) (.split e315 (.split e353 (.split e28 (.leaf [⟨1,e29⟩,⟨1,e30⟩,⟨1,e498⟩,⟨1,e689⟩,⟨1,e742⟩] []) (.split e773 (.leaf [⟨1,e28⟩,⟨1,e31⟩,⟨1,e498⟩,⟨1,e651⟩] []) (.leaf [⟨2,e28⟩,⟨2,e31⟩,⟨2,e498⟩,⟨2,e670⟩,⟨1,e773⟩] []))) (.leaf [⟨2,e29⟩,⟨2,e34⟩,⟨2,e353⟩,⟨3,e498⟩] [])) (.leaf [⟨1,e29⟩,⟨1,e34⟩,⟨1,e315⟩,⟨1,e498⟩] []))) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e166⟩,⟨1,e776⟩] [])) (.split e28 (.split e30 (.split e748 (.leaf [⟨2,e0⟩,⟨1,e29⟩,⟨1,e32⟩,⟨2,e332⟩,⟨2,e385⟩,⟨2,e535⟩] []) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e357⟩,⟨1,e535⟩,⟨1,e748⟩] [])) (.leaf [⟨1,e29⟩,⟨1,e30⟩,⟨1,e535⟩,⟨1,e690⟩,⟨1,e747⟩] [])) (.leaf [⟨1,e28⟩,⟨1,e31⟩,⟨2,e535⟩,⟨1,e691⟩] [])))) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨2,e346⟩,⟨1,e733⟩] [])) (.leaf [⟨1,e29⟩,⟨1,e32⟩,⟨1,e270⟩,⟨1,e672⟩] []))))
private def table : List (Entry scheme) := [m0,m1,m7,m8,m17,m18,m21,m28,m29,m30,m31,m32,m34,m35,m36,m38,m166,m193,m210,m214,m224,m229,m270,m274,m315,m327,m332,m346,m350,m353,m355,m357,m358,m385,m477,m493,m498,m502,m524,m525,m532,m535,m543,m557,m565,m568,m611,m613,m619,m629,m641,m649,m651,m655,m658,m659,m661,m663,m670,m672,m686,m689,m690,m691,m724,m725,m733,m737,m742,m747,m748,m750,m773,m776,m1198,m1251,m1261]
theorem region4 : Excludes (model scheme) [] [] := by
  refine verify_initial scheme table [⟨[e661,e498,e166,e535,e346,e270],[e31,e29,e32]⟩,⟨[e29],[e32]⟩] ?_ [] [] tree ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact region1
    · exact region3
  · decide +kernel

end MMSConjecture.SignBlockN35P16
