import RyserNonIntersecting.WhiteTrees.Roots
import RyserNonIntersecting.WhiteClasses.First
import RyserNonIntersecting.WhiteClasses.Second0
import RyserNonIntersecting.WhiteClasses.Second1
import RyserNonIntersecting.WhiteClasses.Second2
import RyserNonIntersecting.WhiteClasses.Second3
import RyserNonIntersecting.WhiteClasses.Second4
import RyserNonIntersecting.WhiteClasses.Second5
import RyserNonIntersecting.WhiteClasses.Second6
import RyserNonIntersecting.WhiteClasses.Second7
import RyserNonIntersecting.WhiteClasses.Second8
import RyserNonIntersecting.WhiteClasses.Second9
import RyserNonIntersecting.WhiteClasses.Second10
import RyserNonIntersecting.WhiteClasses.Second11
import RyserNonIntersecting.WhiteClasses.Second12
import RyserNonIntersecting.WhiteClasses.Second13
import RyserNonIntersecting.WhiteClasses.Second14

namespace RyserNonIntersecting.WhiteSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem whiteSeven {H : PartiteHypergraph 4 m} (hm : H.MatchingAtMost 2)
    (f : Fin 7 → Fin m) (hf : H.ProjectedMatching 0 1 f) : H.HasTransversalAtMost 5 := by
  apply Classical.byContradiction
  intro no
  apply catalog_sound firstShapes catalog first_checked _ _ H hm no f hf
  · exact (list_cons_all checked0 (list_cons_all checked1 (list_cons_all checked2 (list_cons_all checked3 (list_cons_all checked4 (list_cons_all checked5 (list_cons_all checked6 (list_cons_all checked7 (list_cons_all checked8 (list_cons_all checked9 (list_cons_all checked10 (list_cons_all checked11 (list_cons_all checked12 (list_cons_all checked13 (list_cons_all checked14 (by simp))))))))))))))))
  · exact (list_cons_all seed1 (list_cons_all seed2 (list_cons_all seed3 (list_cons_all seed4 (list_cons_all seed5 (list_cons_all seed6 (list_cons_all seed7 (list_cons_all seed8 (list_cons_all seed9 (list_cons_all seed10 (list_cons_all seed11 (list_cons_all seed12 (list_cons_all seed13 (list_cons_all seed14 (list_cons_all seed15 (list_cons_all seed16 (list_cons_all seed17 (list_cons_all seed18 (list_cons_all seed19 (list_cons_all seed20 (list_cons_all seed21 (list_cons_all seed22 (list_cons_all seed23 (list_cons_all seed24 (list_cons_all seed25 (list_cons_all seed26 (list_cons_all seed27 (list_cons_all seed28 (list_cons_all seed29 (list_cons_all seed30 (list_cons_all seed31 (list_cons_all seed32 (list_cons_all seed33 (list_cons_all seed34 (list_cons_all seed35 (list_cons_all seed36 (list_cons_all seed37 (list_cons_all seed38 (list_cons_all seed39 (list_cons_all seed40 (list_cons_all seed41 (list_cons_all seed42 (list_cons_all seed43 (list_cons_all seed44 (list_cons_all seed45 (list_cons_all seed46 (list_cons_all seed47 (list_cons_all seed48 (list_cons_all seed49 (list_cons_all seed50 (list_cons_all seed51 (list_cons_all seed52 (list_cons_all seed53 (list_cons_all seed54 (list_cons_all seed55 (list_cons_all seed56 (list_cons_all seed57 (list_cons_all seed58 (list_cons_all seed59 (list_cons_all seed60 (list_cons_all seed61 (list_cons_all seed62 (list_cons_all seed63 (list_cons_all seed64 (list_cons_all seed65 (list_cons_all seed66 (list_cons_all seed67 (list_cons_all seed68 (list_cons_all seed69 (list_cons_all seed70 (list_cons_all seed71 (list_cons_all seed72 (list_cons_all seed73 (list_cons_all seed74 (list_cons_all seed75 (list_cons_all seed76 (list_cons_all seed77 (list_cons_all seed78 (list_cons_all seed79 (list_cons_all seed80 (list_cons_all seed81 (list_cons_all seed82 (list_cons_all seed83 (list_cons_all seed84 (list_cons_all seed85 (list_cons_all seed86 (list_cons_all seed87 (list_cons_all seed88 (list_cons_all seed89 (list_cons_all seed90 (list_cons_all seed91 (list_cons_all seed92 (list_cons_all seed93 (list_cons_all seed94 (list_cons_all seed95 (list_cons_all seed96 (list_cons_all seed97 (list_cons_all seed98 (list_cons_all seed99 (list_cons_all seed100 (list_cons_all seed101 (list_cons_all seed102 (list_cons_all seed103 (list_cons_all seed104 (list_cons_all seed105 (list_cons_all seed106 (list_cons_all seed107 (list_cons_all seed108 (list_cons_all seed109 (list_cons_all seed110 (list_cons_all seed111 (list_cons_all seed112 (list_cons_all seed113 (list_cons_all seed114 (list_cons_all seed115 (list_cons_all seed116 (list_cons_all seed117 (list_cons_all seed118 (list_cons_all seed119 (list_cons_all seed120 (list_cons_all seed121 (list_cons_all seed122 (list_cons_all seed123 (list_cons_all seed124 (list_cons_all seed125 (list_cons_all seed126 (list_cons_all seed127 (list_cons_all seed128 (list_cons_all seed129 (list_cons_all seed130 (list_cons_all seed131 (list_cons_all seed132 (list_cons_all seed133 (list_cons_all seed134 (list_cons_all seed135 (list_cons_all seed136 (list_cons_all seed137 (list_cons_all seed138 (list_cons_all seed139 (list_cons_all seed140 (list_cons_all seed141 (list_cons_all seed142 (list_cons_all seed143 (list_cons_all seed144 (list_cons_all seed145 (list_cons_all seed146 (list_cons_all seed147 (list_cons_all seed148 (list_cons_all seed149 (list_cons_all seed150 (list_cons_all seed151 (list_cons_all seed152 (list_cons_all seed153 (list_cons_all seed154 (list_cons_all seed155 (list_cons_all seed156 (list_cons_all seed157 (list_cons_all seed158 (list_cons_all seed159 (list_cons_all seed160 (list_cons_all seed161 (list_cons_all seed162 (list_cons_all seed163 (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end RyserNonIntersecting.WhiteSearch
