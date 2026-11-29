import ErdosGyarfas.Rows.K15Data93
import ErdosGyarfas.Rows.K15Proof92

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f20053 : RowForcing.Closed 15 s20053 :=
  checked [⟨s20040,f20040⟩,⟨s20052,f20052⟩] seg20053 valid20053

theorem f20054 : RowForcing.Closed 15 s20054 :=
  checked [⟨s20053,f20053⟩] seg20054 valid20054

theorem f20055 : RowForcing.Closed 15 s20055 :=
  checked [⟨s19555,f19555⟩] seg20055 valid20055

theorem f20056 : RowForcing.Closed 15 s20056 :=
  checked [⟨s20055,f20055⟩,⟨s19555,f19555⟩] seg20056 valid20056

theorem f20057 : RowForcing.Closed 15 s20057 :=
  checked [⟨s20054,f20054⟩,⟨s20056,f20056⟩] seg20057 valid20057

theorem f20058 : RowForcing.Closed 15 s20058 :=
  checked [⟨s19555,f19555⟩] seg20058 valid20058

theorem f20059 : RowForcing.Closed 15 s20059 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s20058,f20058⟩,⟨s19555,f19555⟩] seg20059 valid20059

theorem f20060 : RowForcing.Closed 15 s20060 :=
  checked [⟨s19538,f19538⟩,⟨s20057,f20057⟩,⟨s20059,f20059⟩] seg20060 valid20060

theorem f20061 : RowForcing.Closed 15 s20061 :=
  checked [⟨s19555,f19555⟩] seg20061 valid20061

theorem f20062 : RowForcing.Closed 15 s20062 :=
  checked [⟨s19555,f19555⟩,⟨s20061,f20061⟩] seg20062 valid20062

theorem f20063 : RowForcing.Closed 15 s20063 :=
  checked [⟨s20060,f20060⟩,⟨s19538,f19538⟩,⟨s20062,f20062⟩] seg20063 valid20063

theorem f20064 : RowForcing.Closed 15 s20064 :=
  checked [⟨s19555,f19555⟩] seg20064 valid20064

theorem f20065 : RowForcing.Closed 15 s20065 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s20064,f20064⟩,⟨s19555,f19555⟩] seg20065 valid20065

theorem f20066 : RowForcing.Closed 15 s20066 :=
  checked [⟨s20063,f20063⟩,⟨s20065,f20065⟩] seg20066 valid20066

theorem f20067 : RowForcing.Closed 15 s20067 :=
  checked [⟨s20024,f20024⟩,⟨s19538,f19538⟩,⟨s20066,f20066⟩] seg20067 valid20067

theorem f20068 : RowForcing.Closed 15 s20068 :=
  checked [⟨s20067,f20067⟩,⟨s19555,f19555⟩] seg20068 valid20068

theorem f20069 : RowForcing.Closed 15 s20069 :=
  checked [⟨s19538,f19538⟩,⟨s20068,f20068⟩,⟨s19555,f19555⟩] seg20069 valid20069

theorem f20070 : RowForcing.Closed 15 s20070 :=
  checked [⟨s20069,f20069⟩,⟨s19555,f19555⟩] seg20070 valid20070

theorem f20071 : RowForcing.Closed 15 s20071 :=
  checked [⟨s19538,f19538⟩,⟨s19536,f19536⟩,⟨s20069,f20069⟩,⟨s20070,f20070⟩,⟨s19555,f19555⟩] seg20071 valid20071

theorem f20072 : RowForcing.Closed 15 s20072 :=
  checked [⟨s20060,f20060⟩,⟨s19538,f19538⟩,⟨s20063,f20063⟩,⟨s20071,f20071⟩] seg20072 valid20072

theorem f20073 : RowForcing.Closed 15 s20073 :=
  checked [⟨s20005,f20005⟩,⟨s20008,f20008⟩,⟨s20024,f20024⟩,⟨s20072,f20072⟩] seg20073 valid20073

theorem f20074 : RowForcing.Closed 15 s20074 :=
  checked [⟨s20073,f20073⟩] seg20074 valid20074

theorem f20075 : RowForcing.Closed 15 s20075 :=
  checked [⟨s19538,f19538⟩] seg20075 valid20075

theorem f20076 : RowForcing.Closed 15 s20076 :=
  checked [⟨s20075,f20075⟩,⟨s19538,f19538⟩] seg20076 valid20076

theorem f20077 : RowForcing.Closed 15 s20077 :=
  checked [⟨s20076,f20076⟩] seg20077 valid20077

theorem f20078 : RowForcing.Closed 15 s20078 :=
  checked [⟨s19538,f19538⟩] seg20078 valid20078

theorem f20079 : RowForcing.Closed 15 s20079 :=
  checked [⟨s20078,f20078⟩,⟨s19538,f19538⟩] seg20079 valid20079

theorem f20080 : RowForcing.Closed 15 s20080 :=
  checked [⟨s20077,f20077⟩,⟨s20079,f20079⟩] seg20080 valid20080

theorem f20081 : RowForcing.Closed 15 s20081 :=
  checked [⟨s20080,f20080⟩] seg20081 valid20081

theorem f20082 : RowForcing.Closed 15 s20082 :=
  checked [⟨s19555,f19555⟩] seg20082 valid20082

theorem f20083 : RowForcing.Closed 15 s20083 :=
  checked [⟨s20082,f20082⟩,⟨s19555,f19555⟩] seg20083 valid20083

theorem f20084 : RowForcing.Closed 15 s20084 :=
  checked [⟨s20083,f20083⟩] seg20084 valid20084

theorem f20085 : RowForcing.Closed 15 s20085 :=
  checked [⟨s19555,f19555⟩] seg20085 valid20085

theorem f20086 : RowForcing.Closed 15 s20086 :=
  checked [⟨s20085,f20085⟩,⟨s19555,f19555⟩] seg20086 valid20086

theorem f20087 : RowForcing.Closed 15 s20087 :=
  checked [⟨s20081,f20081⟩,⟨s20084,f20084⟩,⟨s20086,f20086⟩] seg20087 valid20087

theorem f20088 : RowForcing.Closed 15 s20088 :=
  checked [⟨s20087,f20087⟩] seg20088 valid20088

theorem f20089 : RowForcing.Closed 15 s20089 :=
  checked [⟨s19555,f19555⟩] seg20089 valid20089

theorem f20090 : RowForcing.Closed 15 s20090 :=
  checked [⟨s20089,f20089⟩,⟨s19555,f19555⟩] seg20090 valid20090

theorem f20091 : RowForcing.Closed 15 s20091 :=
  checked [⟨s20090,f20090⟩] seg20091 valid20091

theorem f20092 : RowForcing.Closed 15 s20092 :=
  checked [⟨s19555,f19555⟩] seg20092 valid20092

theorem f20093 : RowForcing.Closed 15 s20093 :=
  checked [⟨s20092,f20092⟩,⟨s19555,f19555⟩] seg20093 valid20093

theorem f20094 : RowForcing.Closed 15 s20094 :=
  checked [⟨s20091,f20091⟩,⟨s20093,f20093⟩] seg20094 valid20094

theorem f20095 : RowForcing.Closed 15 s20095 :=
  checked [⟨s20094,f20094⟩] seg20095 valid20095

theorem f20096 : RowForcing.Closed 15 s20096 :=
  checked [⟨s19555,f19555⟩] seg20096 valid20096

theorem f20097 : RowForcing.Closed 15 s20097 :=
  checked [⟨s20096,f20096⟩,⟨s19555,f19555⟩] seg20097 valid20097

theorem f20098 : RowForcing.Closed 15 s20098 :=
  checked [⟨s20095,f20095⟩,⟨s20097,f20097⟩] seg20098 valid20098

theorem f20099 : RowForcing.Closed 15 s20099 :=
  checked [⟨s19538,f19538⟩] seg20099 valid20099

theorem f20100 : RowForcing.Closed 15 s20100 :=
  checked [⟨s20099,f20099⟩,⟨s19538,f19538⟩] seg20100 valid20100

theorem f20101 : RowForcing.Closed 15 s20101 :=
  checked [⟨s20100,f20100⟩] seg20101 valid20101

theorem f20102 : RowForcing.Closed 15 s20102 :=
  checked [⟨s19555,f19555⟩] seg20102 valid20102

theorem f20103 : RowForcing.Closed 15 s20103 :=
  checked [⟨s20102,f20102⟩,⟨s19555,f19555⟩] seg20103 valid20103

theorem f20104 : RowForcing.Closed 15 s20104 :=
  checked [⟨s20103,f20103⟩] seg20104 valid20104

theorem f20105 : RowForcing.Closed 15 s20105 :=
  checked [⟨s19555,f19555⟩] seg20105 valid20105

theorem f20106 : RowForcing.Closed 15 s20106 :=
  checked [⟨s20105,f20105⟩,⟨s19555,f19555⟩] seg20106 valid20106

theorem f20107 : RowForcing.Closed 15 s20107 :=
  checked [⟨s20106,f20106⟩] seg20107 valid20107

theorem f20108 : RowForcing.Closed 15 s20108 :=
  checked [⟨s19555,f19555⟩] seg20108 valid20108

theorem f20109 : RowForcing.Closed 15 s20109 :=
  checked [⟨s20108,f20108⟩,⟨s19555,f19555⟩] seg20109 valid20109

theorem f20110 : RowForcing.Closed 15 s20110 :=
  checked [⟨s20104,f20104⟩,⟨s20107,f20107⟩,⟨s20109,f20109⟩] seg20110 valid20110

theorem f20111 : RowForcing.Closed 15 s20111 :=
  checked [⟨s20098,f20098⟩,⟨s20101,f20101⟩,⟨s20110,f20110⟩] seg20111 valid20111

theorem f20112 : RowForcing.Closed 15 s20112 :=
  checked [⟨s19555,f19555⟩] seg20112 valid20112

theorem f20113 : RowForcing.Closed 15 s20113 :=
  checked [⟨s20112,f20112⟩,⟨s19555,f19555⟩] seg20113 valid20113

theorem f20114 : RowForcing.Closed 15 s20114 :=
  checked [⟨s20113,f20113⟩] seg20114 valid20114

theorem f20115 : RowForcing.Closed 15 s20115 :=
  checked [⟨s19538,f19538⟩] seg20115 valid20115

theorem f20116 : RowForcing.Closed 15 s20116 :=
  checked [⟨s19538,f19538⟩,⟨s20115,f20115⟩] seg20116 valid20116

theorem f20117 : RowForcing.Closed 15 s20117 :=
  checked [⟨s20116,f20116⟩] seg20117 valid20117

theorem f20118 : RowForcing.Closed 15 s20118 :=
  checked [⟨s19538,f19538⟩] seg20118 valid20118

theorem f20119 : RowForcing.Closed 15 s20119 :=
  checked [⟨s20118,f20118⟩,⟨s19538,f19538⟩] seg20119 valid20119

theorem f20120 : RowForcing.Closed 15 s20120 :=
  checked [⟨s20119,f20119⟩] seg20120 valid20120

theorem f20121 : RowForcing.Closed 15 s20121 :=
  checked [⟨s19538,f19538⟩] seg20121 valid20121

theorem f20122 : RowForcing.Closed 15 s20122 :=
  checked [⟨s20121,f20121⟩,⟨s19538,f19538⟩] seg20122 valid20122

theorem f20123 : RowForcing.Closed 15 s20123 :=
  checked [⟨s20120,f20120⟩,⟨s20122,f20122⟩] seg20123 valid20123

theorem f20124 : RowForcing.Closed 15 s20124 :=
  checked [⟨s20123,f20123⟩] seg20124 valid20124

theorem f20125 : RowForcing.Closed 15 s20125 :=
  checked [⟨s20124,f20124⟩,⟨s19538,f19538⟩] seg20125 valid20125

theorem f20126 : RowForcing.Closed 15 s20126 :=
  checked [⟨s19538,f19538⟩,⟨s20125,f20125⟩] seg20126 valid20126

theorem f20127 : RowForcing.Closed 15 s20127 :=
  checked [⟨s20126,f20126⟩,⟨s19538,f19538⟩] seg20127 valid20127

theorem f20128 : RowForcing.Closed 15 s20128 :=
  checked [⟨s20126,f20126⟩,⟨s19538,f19538⟩,⟨s20127,f20127⟩] seg20128 valid20128

theorem f20129 : RowForcing.Closed 15 s20129 :=
  checked [⟨s20117,f20117⟩,⟨s20128,f20128⟩] seg20129 valid20129

theorem f20130 : RowForcing.Closed 15 s20130 :=
  checked [⟨s20111,f20111⟩,⟨s20129,f20129⟩] seg20130 valid20130

theorem f20131 : RowForcing.Closed 15 s20131 :=
  checked [⟨s19555,f19555⟩] seg20131 valid20131

theorem f20132 : RowForcing.Closed 15 s20132 :=
  checked [⟨s19538,f19538⟩,⟨s20131,f20131⟩,⟨s19555,f19555⟩] seg20132 valid20132

theorem f20133 : RowForcing.Closed 15 s20133 :=
  checked [⟨s20111,f20111⟩,⟨s20132,f20132⟩] seg20133 valid20133

theorem f20134 : RowForcing.Closed 15 s20134 :=
  checked [⟨s19538,f19538⟩] seg20134 valid20134

theorem f20135 : RowForcing.Closed 15 s20135 :=
  checked [⟨s19538,f19538⟩,⟨s20134,f20134⟩] seg20135 valid20135

theorem f20136 : RowForcing.Closed 15 s20136 :=
  checked [⟨s20135,f20135⟩] seg20136 valid20136

theorem f20137 : RowForcing.Closed 15 s20137 :=
  checked [⟨s19538,f19538⟩] seg20137 valid20137

theorem f20138 : RowForcing.Closed 15 s20138 :=
  checked [⟨s20137,f20137⟩,⟨s19538,f19538⟩] seg20138 valid20138

theorem f20139 : RowForcing.Closed 15 s20139 :=
  checked [⟨s20136,f20136⟩,⟨s20138,f20138⟩] seg20139 valid20139

theorem f20140 : RowForcing.Closed 15 s20140 :=
  checked [⟨s20130,f20130⟩,⟨s19538,f19538⟩,⟨s20139,f20139⟩] seg20140 valid20140

theorem f20141 : RowForcing.Closed 15 s20141 :=
  checked [⟨s20140,f20140⟩,⟨s19538,f19538⟩] seg20141 valid20141

theorem f20142 : RowForcing.Closed 15 s20142 :=
  checked [⟨s20141,f20141⟩,⟨s19538,f19538⟩] seg20142 valid20142

theorem f20143 : RowForcing.Closed 15 s20143 :=
  checked [⟨s20142,f20142⟩,⟨s19538,f19538⟩] seg20143 valid20143

theorem f20144 : RowForcing.Closed 15 s20144 :=
  checked [⟨s20142,f20142⟩,⟨s20143,f20143⟩,⟨s19538,f19538⟩] seg20144 valid20144

theorem f20145 : RowForcing.Closed 15 s20145 :=
  checked [⟨s20111,f20111⟩,⟨s20133,f20133⟩,⟨s20136,f20136⟩,⟨s20144,f20144⟩] seg20145 valid20145

theorem f20146 : RowForcing.Closed 15 s20146 :=
  checked [⟨s20074,f20074⟩,⟨s20111,f20111⟩,⟨s20114,f20114⟩,⟨s20130,f20130⟩,⟨s20145,f20145⟩] seg20146 valid20146

theorem f20147 : RowForcing.Closed 15 s20147 :=
  checked [⟨s19961,f19961⟩,⟨s20088,f20088⟩,⟨s20098,f20098⟩,⟨s20146,f20146⟩] seg20147 valid20147

theorem f20148 : RowForcing.Closed 15 s20148 :=
  checked [⟨s19555,f19555⟩] seg20148 valid20148

theorem f20149 : RowForcing.Closed 15 s20149 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s20148,f20148⟩] seg20149 valid20149

theorem f20150 : RowForcing.Closed 15 s20150 :=
  checked [⟨s20149,f20149⟩] seg20150 valid20150

theorem f20151 : RowForcing.Closed 15 s20151 :=
  checked [⟨s19555,f19555⟩] seg20151 valid20151

theorem f20152 : RowForcing.Closed 15 s20152 :=
  checked [⟨s20151,f20151⟩,⟨s19555,f19555⟩] seg20152 valid20152

theorem f20153 : RowForcing.Closed 15 s20153 :=
  checked [⟨s20152,f20152⟩] seg20153 valid20153

theorem f20154 : RowForcing.Closed 15 s20154 :=
  checked [⟨s19555,f19555⟩] seg20154 valid20154

theorem f20155 : RowForcing.Closed 15 s20155 :=
  checked [⟨s20154,f20154⟩,⟨s19555,f19555⟩] seg20155 valid20155

theorem f20156 : RowForcing.Closed 15 s20156 :=
  checked [⟨s20153,f20153⟩,⟨s20155,f20155⟩] seg20156 valid20156

theorem f20157 : RowForcing.Closed 15 s20157 :=
  checked [⟨s20156,f20156⟩] seg20157 valid20157

theorem f20158 : RowForcing.Closed 15 s20158 :=
  checked [⟨s20157,f20157⟩,⟨s19555,f19555⟩] seg20158 valid20158

theorem f20159 : RowForcing.Closed 15 s20159 :=
  checked [⟨s19538,f19538⟩,⟨s20158,f20158⟩,⟨s19555,f19555⟩] seg20159 valid20159

theorem f20160 : RowForcing.Closed 15 s20160 :=
  checked [⟨s20159,f20159⟩,⟨s19555,f19555⟩] seg20160 valid20160

theorem f20161 : RowForcing.Closed 15 s20161 :=
  checked [⟨s20159,f20159⟩,⟨s19538,f19538⟩,⟨s20160,f20160⟩,⟨s19555,f19555⟩] seg20161 valid20161

theorem f20162 : RowForcing.Closed 15 s20162 :=
  checked [⟨s20150,f20150⟩,⟨s20161,f20161⟩] seg20162 valid20162

theorem f20163 : RowForcing.Closed 15 s20163 :=
  checked [⟨s20162,f20162⟩] seg20163 valid20163

theorem f20164 : RowForcing.Closed 15 s20164 :=
  checked [⟨s19555,f19555⟩] seg20164 valid20164

theorem f20165 : RowForcing.Closed 15 s20165 :=
  checked [⟨s19555,f19555⟩,⟨s20164,f20164⟩] seg20165 valid20165

theorem f20166 : RowForcing.Closed 15 s20166 :=
  checked [⟨s20165,f20165⟩] seg20166 valid20166

theorem f20167 : RowForcing.Closed 15 s20167 :=
  checked [⟨s19555,f19555⟩] seg20167 valid20167

theorem f20168 : RowForcing.Closed 15 s20168 :=
  checked [⟨s20167,f20167⟩,⟨s19555,f19555⟩] seg20168 valid20168

theorem f20169 : RowForcing.Closed 15 s20169 :=
  checked [⟨s20166,f20166⟩,⟨s20168,f20168⟩] seg20169 valid20169

theorem f20170 : RowForcing.Closed 15 s20170 :=
  checked [⟨s20163,f20163⟩,⟨s19538,f19538⟩,⟨s20169,f20169⟩] seg20170 valid20170

theorem f20171 : RowForcing.Closed 15 s20171 :=
  checked [⟨s20170,f20170⟩,⟨s19555,f19555⟩] seg20171 valid20171

theorem f20172 : RowForcing.Closed 15 s20172 :=
  checked [⟨s20171,f20171⟩,⟨s19555,f19555⟩] seg20172 valid20172

theorem f20173 : RowForcing.Closed 15 s20173 :=
  checked [⟨s20172,f20172⟩,⟨s19555,f19555⟩] seg20173 valid20173

theorem f20174 : RowForcing.Closed 15 s20174 :=
  checked [⟨s20172,f20172⟩,⟨s20173,f20173⟩,⟨s19555,f19555⟩] seg20174 valid20174

theorem f20175 : RowForcing.Closed 15 s20175 :=
  checked [⟨s20166,f20166⟩,⟨s20174,f20174⟩] seg20175 valid20175

theorem f20176 : RowForcing.Closed 15 s20176 :=
  checked [⟨s20163,f20163⟩,⟨s20175,f20175⟩] seg20176 valid20176

theorem f20177 : RowForcing.Closed 15 s20177 :=
  checked [⟨s20176,f20176⟩] seg20177 valid20177

theorem f20178 : RowForcing.Closed 15 s20178 :=
  checked [⟨s19555,f19555⟩] seg20178 valid20178

theorem f20179 : RowForcing.Closed 15 s20179 :=
  checked [⟨s20178,f20178⟩,⟨s19555,f19555⟩] seg20179 valid20179

theorem f20180 : RowForcing.Closed 15 s20180 :=
  checked [⟨s20177,f20177⟩,⟨s20179,f20179⟩] seg20180 valid20180

theorem f20181 : RowForcing.Closed 15 s20181 :=
  checked [⟨s19555,f19555⟩] seg20181 valid20181

theorem f20182 : RowForcing.Closed 15 s20182 :=
  checked [⟨s19536,f19536⟩,⟨s19541,f19541⟩,⟨s19538,f19538⟩,⟨s20181,f20181⟩,⟨s19555,f19555⟩] seg20182 valid20182

theorem f20183 : RowForcing.Closed 15 s20183 :=
  checked [⟨s19538,f19538⟩,⟨s20180,f20180⟩,⟨s20182,f20182⟩] seg20183 valid20183

theorem f20184 : RowForcing.Closed 15 s20184 :=
  checked [⟨s19555,f19555⟩] seg20184 valid20184

theorem f20185 : RowForcing.Closed 15 s20185 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s20184,f20184⟩] seg20185 valid20185

theorem f20186 : RowForcing.Closed 15 s20186 :=
  checked [⟨s19538,f19538⟩,⟨s20185,f20185⟩] seg20186 valid20186

theorem f20187 : RowForcing.Closed 15 s20187 :=
  checked [⟨s19555,f19555⟩] seg20187 valid20187

theorem f20188 : RowForcing.Closed 15 s20188 :=
  checked [⟨s19538,f19538⟩,⟨s20187,f20187⟩,⟨s19555,f19555⟩] seg20188 valid20188

theorem f20189 : RowForcing.Closed 15 s20189 :=
  checked [⟨s20188,f20188⟩] seg20189 valid20189

theorem f20190 : RowForcing.Closed 15 s20190 :=
  checked [⟨s19555,f19555⟩] seg20190 valid20190

theorem f20191 : RowForcing.Closed 15 s20191 :=
  checked [⟨s19538,f19538⟩,⟨s20190,f20190⟩,⟨s19555,f19555⟩] seg20191 valid20191

theorem f20192 : RowForcing.Closed 15 s20192 :=
  checked [⟨s20189,f20189⟩,⟨s20191,f20191⟩] seg20192 valid20192

theorem f20193 : RowForcing.Closed 15 s20193 :=
  checked [⟨s20192,f20192⟩] seg20193 valid20193

theorem f20194 : RowForcing.Closed 15 s20194 :=
  checked [⟨s20193,f20193⟩,⟨s19555,f19555⟩] seg20194 valid20194

theorem f20195 : RowForcing.Closed 15 s20195 :=
  checked [⟨s19538,f19538⟩,⟨s20194,f20194⟩,⟨s19555,f19555⟩] seg20195 valid20195

theorem f20196 : RowForcing.Closed 15 s20196 :=
  checked [⟨s20195,f20195⟩,⟨s19555,f19555⟩] seg20196 valid20196

theorem f20197 : RowForcing.Closed 15 s20197 :=
  checked [⟨s19538,f19538⟩,⟨s20195,f20195⟩,⟨s20196,f20196⟩,⟨s19555,f19555⟩] seg20197 valid20197

theorem f20198 : RowForcing.Closed 15 s20198 :=
  checked [⟨s19538,f19538⟩,⟨s20186,f20186⟩,⟨s20197,f20197⟩] seg20198 valid20198

theorem f20199 : RowForcing.Closed 15 s20199 :=
  checked [⟨s20147,f20147⟩,⟨s19538,f19538⟩,⟨s20198,f20198⟩] seg20199 valid20199

theorem f20200 : RowForcing.Closed 15 s20200 :=
  checked [⟨s19555,f19555⟩] seg20200 valid20200

theorem f20201 : RowForcing.Closed 15 s20201 :=
  checked [⟨s19538,f19538⟩,⟨s20200,f20200⟩,⟨s19555,f19555⟩] seg20201 valid20201

theorem f20202 : RowForcing.Closed 15 s20202 :=
  checked [⟨s20147,f20147⟩,⟨s20201,f20201⟩] seg20202 valid20202

theorem f20203 : RowForcing.Closed 15 s20203 :=
  checked [⟨s19555,f19555⟩] seg20203 valid20203

theorem f20204 : RowForcing.Closed 15 s20204 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20203,f20203⟩] seg20204 valid20204

theorem f20205 : RowForcing.Closed 15 s20205 :=
  checked [⟨s20204,f20204⟩] seg20205 valid20205

theorem f20206 : RowForcing.Closed 15 s20206 :=
  checked [⟨s19555,f19555⟩] seg20206 valid20206

theorem f20207 : RowForcing.Closed 15 s20207 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20206,f20206⟩] seg20207 valid20207

theorem f20208 : RowForcing.Closed 15 s20208 :=
  checked [⟨s20205,f20205⟩,⟨s20207,f20207⟩] seg20208 valid20208

theorem f20209 : RowForcing.Closed 15 s20209 :=
  checked [⟨s20199,f20199⟩,⟨s19538,f19538⟩,⟨s20208,f20208⟩] seg20209 valid20209

theorem f20210 : RowForcing.Closed 15 s20210 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20209,f20209⟩] seg20210 valid20210

theorem f20211 : RowForcing.Closed 15 s20211 :=
  checked [⟨s20210,f20210⟩,⟨s19555,f19555⟩] seg20211 valid20211

theorem f20212 : RowForcing.Closed 15 s20212 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20211,f20211⟩] seg20212 valid20212

theorem f20213 : RowForcing.Closed 15 s20213 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20211,f20211⟩,⟨s20212,f20212⟩] seg20213 valid20213

theorem f20214 : RowForcing.Closed 15 s20214 :=
  checked [⟨s20205,f20205⟩,⟨s20213,f20213⟩] seg20214 valid20214

theorem f20215 : RowForcing.Closed 15 s20215 :=
  checked [⟨s20199,f20199⟩,⟨s20214,f20214⟩] seg20215 valid20215

theorem f20216 : RowForcing.Closed 15 s20216 :=
  checked [⟨s20074,f20074⟩,⟨s19538,f19538⟩,⟨s20215,f20215⟩] seg20216 valid20216

theorem f20217 : RowForcing.Closed 15 s20217 :=
  checked [⟨s19555,f19555⟩] seg20217 valid20217

theorem f20218 : RowForcing.Closed 15 s20218 :=
  checked [⟨s19538,f19538⟩,⟨s20217,f20217⟩,⟨s19555,f19555⟩] seg20218 valid20218

theorem f20219 : RowForcing.Closed 15 s20219 :=
  checked [⟨s20216,f20216⟩,⟨s20218,f20218⟩] seg20219 valid20219

theorem f20220 : RowForcing.Closed 15 s20220 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩] seg20220 valid20220

theorem f20221 : RowForcing.Closed 15 s20221 :=
  checked [⟨s19538,f19538⟩,⟨s20220,f20220⟩,⟨s19555,f19555⟩] seg20221 valid20221

theorem f20222 : RowForcing.Closed 15 s20222 :=
  checked [⟨s20147,f20147⟩,⟨s20183,f20183⟩,⟨s20219,f20219⟩,⟨s19538,f19538⟩,⟨s20221,f20221⟩] seg20222 valid20222

theorem f20223 : RowForcing.Closed 15 s20223 :=
  checked [⟨s19555,f19555⟩] seg20223 valid20223

theorem f20224 : RowForcing.Closed 15 s20224 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s20223,f20223⟩] seg20224 valid20224

theorem f20225 : RowForcing.Closed 15 s20225 :=
  checked [⟨s20222,f20222⟩,⟨s20224,f20224⟩] seg20225 valid20225

theorem f20226 : RowForcing.Closed 15 s20226 :=
  checked [⟨s19555,f19555⟩] seg20226 valid20226

theorem f20227 : RowForcing.Closed 15 s20227 :=
  checked [⟨s19538,f19538⟩,⟨s20226,f20226⟩,⟨s19555,f19555⟩] seg20227 valid20227

theorem f20228 : RowForcing.Closed 15 s20228 :=
  checked [⟨s20225,f20225⟩,⟨s20227,f20227⟩] seg20228 valid20228

theorem f20229 : RowForcing.Closed 15 s20229 :=
  checked [⟨s20199,f20199⟩,⟨s19538,f19538⟩,⟨s20228,f20228⟩] seg20229 valid20229

theorem f20230 : RowForcing.Closed 15 s20230 :=
  checked [⟨s19538,f19538⟩,⟨s20229,f20229⟩,⟨s19555,f19555⟩] seg20230 valid20230

theorem f20231 : RowForcing.Closed 15 s20231 :=
  checked [⟨s19538,f19538⟩,⟨s20230,f20230⟩,⟨s19555,f19555⟩] seg20231 valid20231

theorem f20232 : RowForcing.Closed 15 s20232 :=
  checked [⟨s19538,f19538⟩,⟨s20231,f20231⟩,⟨s19555,f19555⟩] seg20232 valid20232

theorem f20233 : RowForcing.Closed 15 s20233 :=
  checked [⟨s19538,f19538⟩,⟨s20231,f20231⟩,⟨s20232,f20232⟩,⟨s19555,f19555⟩] seg20233 valid20233

theorem f20234 : RowForcing.Closed 15 s20234 :=
  checked [⟨s20147,f20147⟩,⟨s20202,f20202⟩,⟨s19541,f19541⟩,⟨s20222,f20222⟩,⟨s20183,f20183⟩,⟨s19538,f19538⟩,⟨s20225,f20225⟩,⟨s20233,f20233⟩] seg20234 valid20234

theorem f20235 : RowForcing.Closed 15 s20235 :=
  checked [⟨s20147,f20147⟩,⟨s20183,f20183⟩,⟨s20199,f20199⟩,⟨s20234,f20234⟩] seg20235 valid20235

theorem f20236 : RowForcing.Closed 15 s20236 :=
  checked [⟨s20074,f20074⟩,⟨s20235,f20235⟩] seg20236 valid20236

theorem f20237 : RowForcing.Closed 15 s20237 :=
  checked [⟨s20236,f20236⟩] seg20237 valid20237

theorem f20238 : RowForcing.Closed 15 s20238 :=
  checked [⟨s19555,f19555⟩] seg20238 valid20238

theorem f20239 : RowForcing.Closed 15 s20239 :=
  checked [⟨s20238,f20238⟩,⟨s19555,f19555⟩] seg20239 valid20239

theorem f20240 : RowForcing.Closed 15 s20240 :=
  checked [⟨s20239,f20239⟩] seg20240 valid20240

theorem f20241 : RowForcing.Closed 15 s20241 :=
  checked [⟨s19555,f19555⟩] seg20241 valid20241

theorem f20242 : RowForcing.Closed 15 s20242 :=
  checked [⟨s19538,f19538⟩,⟨s20241,f20241⟩,⟨s19555,f19555⟩] seg20242 valid20242

theorem f20243 : RowForcing.Closed 15 s20243 :=
  checked [⟨s20242,f20242⟩] seg20243 valid20243

theorem f20244 : RowForcing.Closed 15 s20244 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩] seg20244 valid20244

theorem f20245 : RowForcing.Closed 15 s20245 :=
  checked [⟨s19538,f19538⟩,⟨s20244,f20244⟩,⟨s19555,f19555⟩] seg20245 valid20245

theorem f20246 : RowForcing.Closed 15 s20246 :=
  checked [⟨s20243,f20243⟩,⟨s20245,f20245⟩] seg20246 valid20246

theorem f20247 : RowForcing.Closed 15 s20247 :=
  checked [⟨s20240,f20240⟩,⟨s20246,f20246⟩] seg20247 valid20247

theorem f20248 : RowForcing.Closed 15 s20248 :=
  checked [⟨s19555,f19555⟩] seg20248 valid20248

theorem f20249 : RowForcing.Closed 15 s20249 :=
  checked [⟨s20248,f20248⟩,⟨s19555,f19555⟩] seg20249 valid20249

theorem f20250 : RowForcing.Closed 15 s20250 :=
  checked [⟨s20249,f20249⟩] seg20250 valid20250

theorem f20251 : RowForcing.Closed 15 s20251 :=
  checked [⟨s19555,f19555⟩] seg20251 valid20251

theorem f20252 : RowForcing.Closed 15 s20252 :=
  checked [⟨s20251,f20251⟩,⟨s19555,f19555⟩] seg20252 valid20252

theorem f20253 : RowForcing.Closed 15 s20253 :=
  checked [⟨s20250,f20250⟩,⟨s20252,f20252⟩] seg20253 valid20253

theorem f20254 : RowForcing.Closed 15 s20254 :=
  checked [⟨s20253,f20253⟩] seg20254 valid20254

theorem f20255 : RowForcing.Closed 15 s20255 :=
  checked [⟨s19555,f19555⟩] seg20255 valid20255

theorem f20256 : RowForcing.Closed 15 s20256 :=
  checked [⟨s20255,f20255⟩,⟨s19555,f19555⟩] seg20256 valid20256

theorem f20257 : RowForcing.Closed 15 s20257 :=
  checked [⟨s20254,f20254⟩,⟨s20256,f20256⟩] seg20257 valid20257

theorem f20258 : RowForcing.Closed 15 s20258 :=
  checked [⟨s19555,f19555⟩] seg20258 valid20258

theorem f20259 : RowForcing.Closed 15 s20259 :=
  checked [⟨s20258,f20258⟩,⟨s19555,f19555⟩] seg20259 valid20259

theorem f20260 : RowForcing.Closed 15 s20260 :=
  checked [⟨s20259,f20259⟩] seg20260 valid20260

theorem f20261 : RowForcing.Closed 15 s20261 :=
  checked [⟨s19555,f19555⟩] seg20261 valid20261

theorem f20262 : RowForcing.Closed 15 s20262 :=
  checked [⟨s20261,f20261⟩,⟨s19555,f19555⟩] seg20262 valid20262

theorem f20263 : RowForcing.Closed 15 s20263 :=
  checked [⟨s20260,f20260⟩,⟨s20262,f20262⟩] seg20263 valid20263

theorem f20264 : RowForcing.Closed 15 s20264 :=
  checked [⟨s19555,f19555⟩] seg20264 valid20264

theorem f20265 : RowForcing.Closed 15 s20265 :=
  checked [⟨s19538,f19538⟩,⟨s20264,f20264⟩,⟨s19555,f19555⟩] seg20265 valid20265

theorem f20266 : RowForcing.Closed 15 s20266 :=
  checked [⟨s20263,f20263⟩,⟨s19538,f19538⟩,⟨s20265,f20265⟩] seg20266 valid20266

theorem f20267 : RowForcing.Closed 15 s20267 :=
  checked [⟨s19555,f19555⟩] seg20267 valid20267

end ErdosGyarfas.Rows.K15
