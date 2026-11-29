import ErdosGyarfas.Rows.K15Data103
import ErdosGyarfas.Rows.K15Proof102

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f22112 : RowForcing.Closed 15 s22112 :=
  checked [⟨s19538,f19538⟩] seg22112 valid22112

theorem f22113 : RowForcing.Closed 15 s22113 :=
  checked [⟨s22112,f22112⟩,⟨s19538,f19538⟩] seg22113 valid22113

theorem f22114 : RowForcing.Closed 15 s22114 :=
  checked [⟨s22111,f22111⟩,⟨s22113,f22113⟩] seg22114 valid22114

theorem f22115 : RowForcing.Closed 15 s22115 :=
  checked [⟨s22114,f22114⟩] seg22115 valid22115

theorem f22116 : RowForcing.Closed 15 s22116 :=
  checked [⟨s22115,f22115⟩,⟨s19538,f19538⟩] seg22116 valid22116

theorem f22117 : RowForcing.Closed 15 s22117 :=
  checked [⟨s19538,f19538⟩,⟨s22116,f22116⟩] seg22117 valid22117

theorem f22118 : RowForcing.Closed 15 s22118 :=
  checked [⟨s22117,f22117⟩,⟨s19538,f19538⟩] seg22118 valid22118

theorem f22119 : RowForcing.Closed 15 s22119 :=
  checked [⟨s19536,f19536⟩,⟨s19555,f19555⟩,⟨s22117,f22117⟩,⟨s19538,f19538⟩,⟨s22118,f22118⟩] seg22119 valid22119

theorem f22120 : RowForcing.Closed 15 s22120 :=
  checked [⟨s22108,f22108⟩,⟨s22119,f22119⟩] seg22120 valid22120

theorem f22121 : RowForcing.Closed 15 s22121 :=
  checked [⟨s22102,f22102⟩,⟨s22120,f22120⟩] seg22121 valid22121

theorem f22122 : RowForcing.Closed 15 s22122 :=
  checked [⟨s19555,f19555⟩] seg22122 valid22122

theorem f22123 : RowForcing.Closed 15 s22123 :=
  checked [⟨s19538,f19538⟩,⟨s22122,f22122⟩,⟨s19555,f19555⟩] seg22123 valid22123

theorem f22124 : RowForcing.Closed 15 s22124 :=
  checked [⟨s22102,f22102⟩,⟨s19538,f19538⟩,⟨s22123,f22123⟩] seg22124 valid22124

theorem f22125 : RowForcing.Closed 15 s22125 :=
  checked [⟨s19538,f19538⟩] seg22125 valid22125

theorem f22126 : RowForcing.Closed 15 s22126 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22125,f22125⟩] seg22126 valid22126

theorem f22127 : RowForcing.Closed 15 s22127 :=
  checked [⟨s22126,f22126⟩] seg22127 valid22127

theorem f22128 : RowForcing.Closed 15 s22128 :=
  checked [⟨s19538,f19538⟩] seg22128 valid22128

theorem f22129 : RowForcing.Closed 15 s22129 :=
  checked [⟨s22128,f22128⟩,⟨s19538,f19538⟩] seg22129 valid22129

theorem f22130 : RowForcing.Closed 15 s22130 :=
  checked [⟨s19555,f19555⟩,⟨s22127,f22127⟩,⟨s22129,f22129⟩] seg22130 valid22130

theorem f22131 : RowForcing.Closed 15 s22131 :=
  checked [⟨s22121,f22121⟩,⟨s19538,f19538⟩,⟨s22130,f22130⟩] seg22131 valid22131

theorem f22132 : RowForcing.Closed 15 s22132 :=
  checked [⟨s21781,f21781⟩,⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22131,f22131⟩] seg22132 valid22132

theorem f22133 : RowForcing.Closed 15 s22133 :=
  checked [⟨s22132,f22132⟩,⟨s19538,f19538⟩] seg22133 valid22133

theorem f22134 : RowForcing.Closed 15 s22134 :=
  checked [⟨s21781,f21781⟩,⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22133,f22133⟩] seg22134 valid22134

theorem f22135 : RowForcing.Closed 15 s22135 :=
  checked [⟨s21781,f21781⟩,⟨s19538,f19538⟩,⟨s19545,f19545⟩,⟨s19555,f19555⟩,⟨s22133,f22133⟩,⟨s22134,f22134⟩] seg22135 valid22135

theorem f22136 : RowForcing.Closed 15 s22136 :=
  checked [⟨s19555,f19555⟩,⟨s22102,f22102⟩,⟨s22124,f22124⟩,⟨s22127,f22127⟩,⟨s22135,f22135⟩] seg22136 valid22136

theorem f22137 : RowForcing.Closed 15 s22137 :=
  checked [⟨s19555,f19555⟩,⟨s22065,f22065⟩,⟨s22102,f22102⟩,⟨s22105,f22105⟩,⟨s22121,f22121⟩,⟨s22136,f22136⟩] seg22137 valid22137

theorem f22138 : RowForcing.Closed 15 s22138 :=
  checked [⟨s21781,f21781⟩,⟨s22079,f22079⟩,⟨s22089,f22089⟩,⟨s22137,f22137⟩] seg22138 valid22138

theorem f22139 : RowForcing.Closed 15 s22139 :=
  checked [⟨s19555,f19555⟩] seg22139 valid22139

theorem f22140 : RowForcing.Closed 15 s22140 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22139,f22139⟩] seg22140 valid22140

theorem f22141 : RowForcing.Closed 15 s22141 :=
  checked [⟨s22140,f22140⟩] seg22141 valid22141

theorem f22142 : RowForcing.Closed 15 s22142 :=
  checked [⟨s19555,f19555⟩] seg22142 valid22142

theorem f22143 : RowForcing.Closed 15 s22143 :=
  checked [⟨s22142,f22142⟩,⟨s19555,f19555⟩] seg22143 valid22143

theorem f22144 : RowForcing.Closed 15 s22144 :=
  checked [⟨s22143,f22143⟩] seg22144 valid22144

theorem f22145 : RowForcing.Closed 15 s22145 :=
  checked [⟨s19555,f19555⟩] seg22145 valid22145

theorem f22146 : RowForcing.Closed 15 s22146 :=
  checked [⟨s22145,f22145⟩,⟨s19555,f19555⟩] seg22146 valid22146

theorem f22147 : RowForcing.Closed 15 s22147 :=
  checked [⟨s22144,f22144⟩,⟨s22146,f22146⟩] seg22147 valid22147

theorem f22148 : RowForcing.Closed 15 s22148 :=
  checked [⟨s22147,f22147⟩] seg22148 valid22148

theorem f22149 : RowForcing.Closed 15 s22149 :=
  checked [⟨s22148,f22148⟩,⟨s19555,f19555⟩] seg22149 valid22149

theorem f22150 : RowForcing.Closed 15 s22150 :=
  checked [⟨s19538,f19538⟩,⟨s22149,f22149⟩,⟨s19555,f19555⟩] seg22150 valid22150

theorem f22151 : RowForcing.Closed 15 s22151 :=
  checked [⟨s22150,f22150⟩,⟨s19555,f19555⟩] seg22151 valid22151

theorem f22152 : RowForcing.Closed 15 s22152 :=
  checked [⟨s22150,f22150⟩,⟨s19538,f19538⟩,⟨s22151,f22151⟩,⟨s19555,f19555⟩] seg22152 valid22152

theorem f22153 : RowForcing.Closed 15 s22153 :=
  checked [⟨s22141,f22141⟩,⟨s22152,f22152⟩] seg22153 valid22153

theorem f22154 : RowForcing.Closed 15 s22154 :=
  checked [⟨s22153,f22153⟩] seg22154 valid22154

theorem f22155 : RowForcing.Closed 15 s22155 :=
  checked [⟨s19555,f19555⟩] seg22155 valid22155

theorem f22156 : RowForcing.Closed 15 s22156 :=
  checked [⟨s19555,f19555⟩,⟨s22155,f22155⟩] seg22156 valid22156

theorem f22157 : RowForcing.Closed 15 s22157 :=
  checked [⟨s22156,f22156⟩] seg22157 valid22157

theorem f22158 : RowForcing.Closed 15 s22158 :=
  checked [⟨s19555,f19555⟩] seg22158 valid22158

theorem f22159 : RowForcing.Closed 15 s22159 :=
  checked [⟨s22158,f22158⟩,⟨s19555,f19555⟩] seg22159 valid22159

theorem f22160 : RowForcing.Closed 15 s22160 :=
  checked [⟨s22157,f22157⟩,⟨s22159,f22159⟩] seg22160 valid22160

theorem f22161 : RowForcing.Closed 15 s22161 :=
  checked [⟨s22154,f22154⟩,⟨s19538,f19538⟩,⟨s22160,f22160⟩] seg22161 valid22161

theorem f22162 : RowForcing.Closed 15 s22162 :=
  checked [⟨s22161,f22161⟩,⟨s19555,f19555⟩] seg22162 valid22162

theorem f22163 : RowForcing.Closed 15 s22163 :=
  checked [⟨s22162,f22162⟩,⟨s19555,f19555⟩] seg22163 valid22163

theorem f22164 : RowForcing.Closed 15 s22164 :=
  checked [⟨s22163,f22163⟩,⟨s19555,f19555⟩] seg22164 valid22164

theorem f22165 : RowForcing.Closed 15 s22165 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22163,f22163⟩,⟨s22164,f22164⟩] seg22165 valid22165

theorem f22166 : RowForcing.Closed 15 s22166 :=
  checked [⟨s22157,f22157⟩,⟨s22165,f22165⟩] seg22166 valid22166

theorem f22167 : RowForcing.Closed 15 s22167 :=
  checked [⟨s22154,f22154⟩,⟨s22166,f22166⟩] seg22167 valid22167

theorem f22168 : RowForcing.Closed 15 s22168 :=
  checked [⟨s22167,f22167⟩] seg22168 valid22168

theorem f22169 : RowForcing.Closed 15 s22169 :=
  checked [⟨s19555,f19555⟩] seg22169 valid22169

theorem f22170 : RowForcing.Closed 15 s22170 :=
  checked [⟨s22169,f22169⟩,⟨s19555,f19555⟩] seg22170 valid22170

theorem f22171 : RowForcing.Closed 15 s22171 :=
  checked [⟨s22168,f22168⟩,⟨s22170,f22170⟩] seg22171 valid22171

theorem f22172 : RowForcing.Closed 15 s22172 :=
  checked [⟨s19555,f19555⟩] seg22172 valid22172

theorem f22173 : RowForcing.Closed 15 s22173 :=
  checked [⟨s19536,f19536⟩,⟨s19541,f19541⟩,⟨s19538,f19538⟩,⟨s22172,f22172⟩,⟨s19555,f19555⟩] seg22173 valid22173

theorem f22174 : RowForcing.Closed 15 s22174 :=
  checked [⟨s19538,f19538⟩,⟨s22171,f22171⟩,⟨s22173,f22173⟩] seg22174 valid22174

theorem f22175 : RowForcing.Closed 15 s22175 :=
  checked [⟨s19555,f19555⟩] seg22175 valid22175

theorem f22176 : RowForcing.Closed 15 s22176 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22175,f22175⟩] seg22176 valid22176

theorem f22177 : RowForcing.Closed 15 s22177 :=
  checked [⟨s19538,f19538⟩,⟨s22176,f22176⟩] seg22177 valid22177

theorem f22178 : RowForcing.Closed 15 s22178 :=
  checked [⟨s19555,f19555⟩] seg22178 valid22178

theorem f22179 : RowForcing.Closed 15 s22179 :=
  checked [⟨s19538,f19538⟩,⟨s22178,f22178⟩,⟨s19555,f19555⟩] seg22179 valid22179

theorem f22180 : RowForcing.Closed 15 s22180 :=
  checked [⟨s22179,f22179⟩] seg22180 valid22180

theorem f22181 : RowForcing.Closed 15 s22181 :=
  checked [⟨s19555,f19555⟩] seg22181 valid22181

theorem f22182 : RowForcing.Closed 15 s22182 :=
  checked [⟨s19538,f19538⟩,⟨s22181,f22181⟩,⟨s19555,f19555⟩] seg22182 valid22182

theorem f22183 : RowForcing.Closed 15 s22183 :=
  checked [⟨s22180,f22180⟩,⟨s22182,f22182⟩] seg22183 valid22183

theorem f22184 : RowForcing.Closed 15 s22184 :=
  checked [⟨s22183,f22183⟩] seg22184 valid22184

theorem f22185 : RowForcing.Closed 15 s22185 :=
  checked [⟨s22184,f22184⟩,⟨s19555,f19555⟩] seg22185 valid22185

theorem f22186 : RowForcing.Closed 15 s22186 :=
  checked [⟨s19538,f19538⟩,⟨s22185,f22185⟩,⟨s19555,f19555⟩] seg22186 valid22186

theorem f22187 : RowForcing.Closed 15 s22187 :=
  checked [⟨s22186,f22186⟩,⟨s19555,f19555⟩] seg22187 valid22187

theorem f22188 : RowForcing.Closed 15 s22188 :=
  checked [⟨s19538,f19538⟩,⟨s22186,f22186⟩,⟨s22187,f22187⟩,⟨s19555,f19555⟩] seg22188 valid22188

theorem f22189 : RowForcing.Closed 15 s22189 :=
  checked [⟨s19538,f19538⟩,⟨s22177,f22177⟩,⟨s22188,f22188⟩] seg22189 valid22189

theorem f22190 : RowForcing.Closed 15 s22190 :=
  checked [⟨s22138,f22138⟩,⟨s19538,f19538⟩,⟨s22189,f22189⟩] seg22190 valid22190

theorem f22191 : RowForcing.Closed 15 s22191 :=
  checked [⟨s19555,f19555⟩] seg22191 valid22191

theorem f22192 : RowForcing.Closed 15 s22192 :=
  checked [⟨s19538,f19538⟩,⟨s22191,f22191⟩,⟨s19555,f19555⟩] seg22192 valid22192

theorem f22193 : RowForcing.Closed 15 s22193 :=
  checked [⟨s22138,f22138⟩,⟨s22192,f22192⟩] seg22193 valid22193

theorem f22194 : RowForcing.Closed 15 s22194 :=
  checked [⟨s19555,f19555⟩] seg22194 valid22194

theorem f22195 : RowForcing.Closed 15 s22195 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22194,f22194⟩] seg22195 valid22195

theorem f22196 : RowForcing.Closed 15 s22196 :=
  checked [⟨s22195,f22195⟩] seg22196 valid22196

theorem f22197 : RowForcing.Closed 15 s22197 :=
  checked [⟨s19555,f19555⟩] seg22197 valid22197

theorem f22198 : RowForcing.Closed 15 s22198 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22197,f22197⟩] seg22198 valid22198

theorem f22199 : RowForcing.Closed 15 s22199 :=
  checked [⟨s22196,f22196⟩,⟨s22198,f22198⟩] seg22199 valid22199

theorem f22200 : RowForcing.Closed 15 s22200 :=
  checked [⟨s22190,f22190⟩,⟨s19538,f19538⟩,⟨s22199,f22199⟩] seg22200 valid22200

theorem f22201 : RowForcing.Closed 15 s22201 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22200,f22200⟩] seg22201 valid22201

theorem f22202 : RowForcing.Closed 15 s22202 :=
  checked [⟨s22201,f22201⟩,⟨s19555,f19555⟩] seg22202 valid22202

theorem f22203 : RowForcing.Closed 15 s22203 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22202,f22202⟩] seg22203 valid22203

theorem f22204 : RowForcing.Closed 15 s22204 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22202,f22202⟩,⟨s22203,f22203⟩] seg22204 valid22204

theorem f22205 : RowForcing.Closed 15 s22205 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22196,f22196⟩,⟨s22204,f22204⟩] seg22205 valid22205

theorem f22206 : RowForcing.Closed 15 s22206 :=
  checked [⟨s22190,f22190⟩,⟨s22205,f22205⟩] seg22206 valid22206

theorem f22207 : RowForcing.Closed 15 s22207 :=
  checked [⟨s22065,f22065⟩,⟨s19538,f19538⟩,⟨s22206,f22206⟩] seg22207 valid22207

theorem f22208 : RowForcing.Closed 15 s22208 :=
  checked [⟨s19555,f19555⟩] seg22208 valid22208

theorem f22209 : RowForcing.Closed 15 s22209 :=
  checked [⟨s19538,f19538⟩,⟨s22208,f22208⟩,⟨s19555,f19555⟩] seg22209 valid22209

theorem f22210 : RowForcing.Closed 15 s22210 :=
  checked [⟨s22207,f22207⟩,⟨s22209,f22209⟩] seg22210 valid22210

theorem f22211 : RowForcing.Closed 15 s22211 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩] seg22211 valid22211

theorem f22212 : RowForcing.Closed 15 s22212 :=
  checked [⟨s19538,f19538⟩,⟨s22211,f22211⟩,⟨s19555,f19555⟩] seg22212 valid22212

theorem f22213 : RowForcing.Closed 15 s22213 :=
  checked [⟨s22138,f22138⟩,⟨s22174,f22174⟩,⟨s22210,f22210⟩,⟨s19538,f19538⟩,⟨s22212,f22212⟩] seg22213 valid22213

theorem f22214 : RowForcing.Closed 15 s22214 :=
  checked [⟨s19555,f19555⟩] seg22214 valid22214

theorem f22215 : RowForcing.Closed 15 s22215 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩,⟨s22214,f22214⟩] seg22215 valid22215

theorem f22216 : RowForcing.Closed 15 s22216 :=
  checked [⟨s22213,f22213⟩,⟨s22215,f22215⟩] seg22216 valid22216

theorem f22217 : RowForcing.Closed 15 s22217 :=
  checked [⟨s19555,f19555⟩] seg22217 valid22217

theorem f22218 : RowForcing.Closed 15 s22218 :=
  checked [⟨s19538,f19538⟩,⟨s22217,f22217⟩,⟨s19555,f19555⟩] seg22218 valid22218

theorem f22219 : RowForcing.Closed 15 s22219 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22216,f22216⟩,⟨s22218,f22218⟩] seg22219 valid22219

theorem f22220 : RowForcing.Closed 15 s22220 :=
  checked [⟨s22190,f22190⟩,⟨s19538,f19538⟩,⟨s22219,f22219⟩] seg22220 valid22220

theorem f22221 : RowForcing.Closed 15 s22221 :=
  checked [⟨s19538,f19538⟩,⟨s22220,f22220⟩,⟨s19555,f19555⟩] seg22221 valid22221

theorem f22222 : RowForcing.Closed 15 s22222 :=
  checked [⟨s19538,f19538⟩,⟨s22221,f22221⟩,⟨s19555,f19555⟩] seg22222 valid22222

theorem f22223 : RowForcing.Closed 15 s22223 :=
  checked [⟨s19538,f19538⟩,⟨s22222,f22222⟩,⟨s19555,f19555⟩] seg22223 valid22223

theorem f22224 : RowForcing.Closed 15 s22224 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22222,f22222⟩,⟨s22223,f22223⟩] seg22224 valid22224

theorem f22225 : RowForcing.Closed 15 s22225 :=
  checked [⟨s21429,f21429⟩,⟨s22138,f22138⟩,⟨s22193,f22193⟩,⟨s19541,f19541⟩,⟨s22213,f22213⟩,⟨s22174,f22174⟩,⟨s19538,f19538⟩,⟨s22216,f22216⟩,⟨s22224,f22224⟩] seg22225 valid22225

theorem f22226 : RowForcing.Closed 15 s22226 :=
  checked [⟨s22138,f22138⟩,⟨s22174,f22174⟩,⟨s22190,f22190⟩,⟨s22225,f22225⟩] seg22226 valid22226

theorem f22227 : RowForcing.Closed 15 s22227 :=
  checked [⟨s21952,f21952⟩,⟨s22065,f22065⟩,⟨s22226,f22226⟩] seg22227 valid22227

theorem f22228 : RowForcing.Closed 15 s22228 :=
  checked [⟨s22227,f22227⟩] seg22228 valid22228

theorem f22229 : RowForcing.Closed 15 s22229 :=
  checked [⟨s19555,f19555⟩] seg22229 valid22229

theorem f22230 : RowForcing.Closed 15 s22230 :=
  checked [⟨s22229,f22229⟩,⟨s19555,f19555⟩] seg22230 valid22230

theorem f22231 : RowForcing.Closed 15 s22231 :=
  checked [⟨s22230,f22230⟩] seg22231 valid22231

theorem f22232 : RowForcing.Closed 15 s22232 :=
  checked [⟨s19555,f19555⟩] seg22232 valid22232

theorem f22233 : RowForcing.Closed 15 s22233 :=
  checked [⟨s22232,f22232⟩,⟨s19555,f19555⟩] seg22233 valid22233

theorem f22234 : RowForcing.Closed 15 s22234 :=
  checked [⟨s22231,f22231⟩,⟨s22233,f22233⟩] seg22234 valid22234

theorem f22235 : RowForcing.Closed 15 s22235 :=
  checked [⟨s22234,f22234⟩] seg22235 valid22235

theorem f22236 : RowForcing.Closed 15 s22236 :=
  checked [⟨s19555,f19555⟩] seg22236 valid22236

theorem f22237 : RowForcing.Closed 15 s22237 :=
  checked [⟨s19549,f19549⟩,⟨s22236,f22236⟩,⟨s19555,f19555⟩] seg22237 valid22237

theorem f22238 : RowForcing.Closed 15 s22238 :=
  checked [⟨s22235,f22235⟩,⟨s19555,f19555⟩,⟨s22237,f22237⟩] seg22238 valid22238

theorem f22239 : RowForcing.Closed 15 s22239 :=
  checked [⟨s19538,f19538⟩] seg22239 valid22239

theorem f22240 : RowForcing.Closed 15 s22240 :=
  checked [⟨s19538,f19538⟩,⟨s22239,f22239⟩] seg22240 valid22240

theorem f22241 : RowForcing.Closed 15 s22241 :=
  checked [⟨s22240,f22240⟩] seg22241 valid22241

theorem f22242 : RowForcing.Closed 15 s22242 :=
  checked [⟨s19538,f19538⟩] seg22242 valid22242

theorem f22243 : RowForcing.Closed 15 s22243 :=
  checked [⟨s22242,f22242⟩,⟨s19538,f19538⟩] seg22243 valid22243

theorem f22244 : RowForcing.Closed 15 s22244 :=
  checked [⟨s22243,f22243⟩] seg22244 valid22244

theorem f22245 : RowForcing.Closed 15 s22245 :=
  checked [⟨s19538,f19538⟩] seg22245 valid22245

theorem f22246 : RowForcing.Closed 15 s22246 :=
  checked [⟨s22245,f22245⟩,⟨s19538,f19538⟩] seg22246 valid22246

theorem f22247 : RowForcing.Closed 15 s22247 :=
  checked [⟨s22244,f22244⟩,⟨s22246,f22246⟩] seg22247 valid22247

theorem f22248 : RowForcing.Closed 15 s22248 :=
  checked [⟨s22247,f22247⟩] seg22248 valid22248

theorem f22249 : RowForcing.Closed 15 s22249 :=
  checked [⟨s22248,f22248⟩,⟨s19538,f19538⟩] seg22249 valid22249

theorem f22250 : RowForcing.Closed 15 s22250 :=
  checked [⟨s19538,f19538⟩,⟨s22249,f22249⟩] seg22250 valid22250

theorem f22251 : RowForcing.Closed 15 s22251 :=
  checked [⟨s22250,f22250⟩,⟨s19538,f19538⟩] seg22251 valid22251

theorem f22252 : RowForcing.Closed 15 s22252 :=
  checked [⟨s22250,f22250⟩,⟨s19538,f19538⟩,⟨s22251,f22251⟩] seg22252 valid22252

theorem f22253 : RowForcing.Closed 15 s22253 :=
  checked [⟨s22241,f22241⟩,⟨s22252,f22252⟩] seg22253 valid22253

theorem f22254 : RowForcing.Closed 15 s22254 :=
  checked [⟨s22253,f22253⟩] seg22254 valid22254

theorem f22255 : RowForcing.Closed 15 s22255 :=
  checked [⟨s19538,f19538⟩] seg22255 valid22255

theorem f22256 : RowForcing.Closed 15 s22256 :=
  checked [⟨s19538,f19538⟩,⟨s22255,f22255⟩] seg22256 valid22256

theorem f22257 : RowForcing.Closed 15 s22257 :=
  checked [⟨s22256,f22256⟩] seg22257 valid22257

theorem f22258 : RowForcing.Closed 15 s22258 :=
  checked [⟨s19538,f19538⟩] seg22258 valid22258

theorem f22259 : RowForcing.Closed 15 s22259 :=
  checked [⟨s22258,f22258⟩,⟨s19538,f19538⟩] seg22259 valid22259

theorem f22260 : RowForcing.Closed 15 s22260 :=
  checked [⟨s22257,f22257⟩,⟨s22259,f22259⟩] seg22260 valid22260

theorem f22261 : RowForcing.Closed 15 s22261 :=
  checked [⟨s22254,f22254⟩,⟨s19538,f19538⟩,⟨s22260,f22260⟩] seg22261 valid22261

theorem f22262 : RowForcing.Closed 15 s22262 :=
  checked [⟨s22261,f22261⟩,⟨s19538,f19538⟩] seg22262 valid22262

theorem f22263 : RowForcing.Closed 15 s22263 :=
  checked [⟨s22262,f22262⟩,⟨s19538,f19538⟩] seg22263 valid22263

theorem f22264 : RowForcing.Closed 15 s22264 :=
  checked [⟨s22263,f22263⟩,⟨s19538,f19538⟩] seg22264 valid22264

theorem f22265 : RowForcing.Closed 15 s22265 :=
  checked [⟨s19538,f19538⟩,⟨s22263,f22263⟩,⟨s22264,f22264⟩] seg22265 valid22265

theorem f22266 : RowForcing.Closed 15 s22266 :=
  checked [⟨s22257,f22257⟩,⟨s22265,f22265⟩] seg22266 valid22266

theorem f22267 : RowForcing.Closed 15 s22267 :=
  checked [⟨s22254,f22254⟩,⟨s22266,f22266⟩] seg22267 valid22267

theorem f22268 : RowForcing.Closed 15 s22268 :=
  checked [⟨s22267,f22267⟩] seg22268 valid22268

theorem f22269 : RowForcing.Closed 15 s22269 :=
  checked [⟨s19555,f19555⟩] seg22269 valid22269

theorem f22270 : RowForcing.Closed 15 s22270 :=
  checked [⟨s19538,f19538⟩,⟨s22269,f22269⟩,⟨s19555,f19555⟩] seg22270 valid22270

theorem f22271 : RowForcing.Closed 15 s22271 :=
  checked [⟨s22270,f22270⟩] seg22271 valid22271

theorem f22272 : RowForcing.Closed 15 s22272 :=
  checked [⟨s19538,f19538⟩,⟨s19555,f19555⟩] seg22272 valid22272

theorem f22273 : RowForcing.Closed 15 s22273 :=
  checked [⟨s19538,f19538⟩,⟨s22272,f22272⟩,⟨s19555,f19555⟩] seg22273 valid22273

theorem f22274 : RowForcing.Closed 15 s22274 :=
  checked [⟨s22271,f22271⟩,⟨s22273,f22273⟩] seg22274 valid22274

theorem f22275 : RowForcing.Closed 15 s22275 :=
  checked [⟨s22268,f22268⟩,⟨s22274,f22274⟩] seg22275 valid22275

theorem f22276 : RowForcing.Closed 15 s22276 :=
  checked [⟨s19555,f19555⟩] seg22276 valid22276

theorem f22277 : RowForcing.Closed 15 s22277 :=
  checked [⟨s22276,f22276⟩,⟨s19555,f19555⟩] seg22277 valid22277

theorem f22278 : RowForcing.Closed 15 s22278 :=
  checked [⟨s22277,f22277⟩] seg22278 valid22278

theorem f22279 : RowForcing.Closed 15 s22279 :=
  checked [⟨s19555,f19555⟩] seg22279 valid22279

theorem f22280 : RowForcing.Closed 15 s22280 :=
  checked [⟨s22279,f22279⟩,⟨s19555,f19555⟩] seg22280 valid22280

theorem f22281 : RowForcing.Closed 15 s22281 :=
  checked [⟨s22280,f22280⟩] seg22281 valid22281

theorem f22282 : RowForcing.Closed 15 s22282 :=
  checked [⟨s19555,f19555⟩] seg22282 valid22282

theorem f22283 : RowForcing.Closed 15 s22283 :=
  checked [⟨s22282,f22282⟩,⟨s19555,f19555⟩] seg22283 valid22283

theorem f22284 : RowForcing.Closed 15 s22284 :=
  checked [⟨s22283,f22283⟩] seg22284 valid22284

theorem f22285 : RowForcing.Closed 15 s22285 :=
  checked [⟨s19555,f19555⟩] seg22285 valid22285

theorem f22286 : RowForcing.Closed 15 s22286 :=
  checked [⟨s19549,f19549⟩,⟨s22285,f22285⟩,⟨s19555,f19555⟩] seg22286 valid22286

theorem f22287 : RowForcing.Closed 15 s22287 :=
  checked [⟨s19555,f19555⟩,⟨s22278,f22278⟩,⟨s22281,f22281⟩,⟨s22284,f22284⟩,⟨s22286,f22286⟩] seg22287 valid22287

theorem f22288 : RowForcing.Closed 15 s22288 :=
  checked [⟨s19555,f19555⟩,⟨s22238,f22238⟩,⟨s22275,f22275⟩,⟨s22287,f22287⟩] seg22288 valid22288

theorem f22289 : RowForcing.Closed 15 s22289 :=
  checked [⟨s19538,f19538⟩] seg22289 valid22289

theorem f22290 : RowForcing.Closed 15 s22290 :=
  checked [⟨s22289,f22289⟩,⟨s19538,f19538⟩] seg22290 valid22290

theorem f22291 : RowForcing.Closed 15 s22291 :=
  checked [⟨s22290,f22290⟩] seg22291 valid22291

theorem f22292 : RowForcing.Closed 15 s22292 :=
  checked [⟨s19538,f19538⟩] seg22292 valid22292

theorem f22293 : RowForcing.Closed 15 s22293 :=
  checked [⟨s22292,f22292⟩,⟨s19538,f19538⟩] seg22293 valid22293

theorem f22294 : RowForcing.Closed 15 s22294 :=
  checked [⟨s22291,f22291⟩,⟨s22293,f22293⟩] seg22294 valid22294

theorem f22295 : RowForcing.Closed 15 s22295 :=
  checked [⟨s22294,f22294⟩] seg22295 valid22295

theorem f22296 : RowForcing.Closed 15 s22296 :=
  checked [⟨s19556,f19556⟩] seg22296 valid22296

theorem f22297 : RowForcing.Closed 15 s22297 :=
  checked [⟨s22296,f22296⟩,⟨s19556,f19556⟩] seg22297 valid22297

theorem f22298 : RowForcing.Closed 15 s22298 :=
  checked [⟨s22295,f22295⟩,⟨s22297,f22297⟩] seg22298 valid22298

theorem f22299 : RowForcing.Closed 15 s22299 :=
  checked [⟨s19555,f19555⟩] seg22299 valid22299

theorem f22300 : RowForcing.Closed 15 s22300 :=
  checked [⟨s19555,f19555⟩,⟨s19538,f19538⟩,⟨s22299,f22299⟩] seg22300 valid22300

theorem f22301 : RowForcing.Closed 15 s22301 :=
  checked [⟨s22300,f22300⟩] seg22301 valid22301

theorem f22302 : RowForcing.Closed 15 s22302 :=
  checked [⟨s19555,f19555⟩] seg22302 valid22302

theorem f22303 : RowForcing.Closed 15 s22303 :=
  checked [⟨s22302,f22302⟩,⟨s19555,f19555⟩] seg22303 valid22303

theorem f22304 : RowForcing.Closed 15 s22304 :=
  checked [⟨s22303,f22303⟩] seg22304 valid22304

theorem f22305 : RowForcing.Closed 15 s22305 :=
  checked [⟨s19555,f19555⟩] seg22305 valid22305

theorem f22306 : RowForcing.Closed 15 s22306 :=
  checked [⟨s22305,f22305⟩,⟨s19555,f19555⟩] seg22306 valid22306

theorem f22307 : RowForcing.Closed 15 s22307 :=
  checked [⟨s22304,f22304⟩,⟨s22306,f22306⟩] seg22307 valid22307

theorem f22308 : RowForcing.Closed 15 s22308 :=
  checked [⟨s22307,f22307⟩] seg22308 valid22308

theorem f22309 : RowForcing.Closed 15 s22309 :=
  checked [⟨s22308,f22308⟩,⟨s19555,f19555⟩] seg22309 valid22309

theorem f22310 : RowForcing.Closed 15 s22310 :=
  checked [⟨s19538,f19538⟩,⟨s22309,f22309⟩,⟨s19555,f19555⟩] seg22310 valid22310

theorem f22311 : RowForcing.Closed 15 s22311 :=
  checked [⟨s22310,f22310⟩,⟨s19555,f19555⟩] seg22311 valid22311

theorem f22312 : RowForcing.Closed 15 s22312 :=
  checked [⟨s22310,f22310⟩,⟨s19538,f19538⟩,⟨s22311,f22311⟩,⟨s19555,f19555⟩] seg22312 valid22312

theorem f22313 : RowForcing.Closed 15 s22313 :=
  checked [⟨s22301,f22301⟩,⟨s22312,f22312⟩] seg22313 valid22313

theorem f22314 : RowForcing.Closed 15 s22314 :=
  checked [⟨s22313,f22313⟩] seg22314 valid22314

theorem f22315 : RowForcing.Closed 15 s22315 :=
  checked [⟨s19555,f19555⟩] seg22315 valid22315

theorem f22316 : RowForcing.Closed 15 s22316 :=
  checked [⟨s19555,f19555⟩,⟨s22315,f22315⟩] seg22316 valid22316

theorem f22317 : RowForcing.Closed 15 s22317 :=
  checked [⟨s22316,f22316⟩] seg22317 valid22317

theorem f22318 : RowForcing.Closed 15 s22318 :=
  checked [⟨s19555,f19555⟩] seg22318 valid22318

theorem f22319 : RowForcing.Closed 15 s22319 :=
  checked [⟨s22318,f22318⟩,⟨s19555,f19555⟩] seg22319 valid22319

theorem f22320 : RowForcing.Closed 15 s22320 :=
  checked [⟨s22317,f22317⟩,⟨s22319,f22319⟩] seg22320 valid22320

theorem f22321 : RowForcing.Closed 15 s22321 :=
  checked [⟨s22314,f22314⟩,⟨s19538,f19538⟩,⟨s22320,f22320⟩] seg22321 valid22321

theorem f22322 : RowForcing.Closed 15 s22322 :=
  checked [⟨s22321,f22321⟩,⟨s19555,f19555⟩] seg22322 valid22322

theorem f22323 : RowForcing.Closed 15 s22323 :=
  checked [⟨s22322,f22322⟩,⟨s19555,f19555⟩] seg22323 valid22323

theorem f22324 : RowForcing.Closed 15 s22324 :=
  checked [⟨s22323,f22323⟩,⟨s19555,f19555⟩] seg22324 valid22324

theorem f22325 : RowForcing.Closed 15 s22325 :=
  checked [⟨s19538,f19538⟩,⟨s22323,f22323⟩,⟨s22324,f22324⟩,⟨s19555,f19555⟩] seg22325 valid22325

end ErdosGyarfas.Rows.K15
