import ErdosGyarfas.Rows.K16Data4
import ErdosGyarfas.Rows.K16Proof3

namespace ErdosGyarfas.Rows.K16
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1112 : PackedForcing.Closed 16 s1112 :=
  checked [] seg1112 valid1112

theorem f1113 : PackedForcing.Closed 16 s1113 :=
  checked [⟨s1112,f1112⟩] seg1113 valid1113

theorem f1114 : PackedForcing.Closed 16 s1114 :=
  checked [⟨s1113,f1113⟩] seg1114 valid1114

theorem f1115 : PackedForcing.Closed 16 s1115 :=
  checked [] seg1115 valid1115

theorem f1116 : PackedForcing.Closed 16 s1116 :=
  checked [⟨s1115,f1115⟩] seg1116 valid1116

theorem f1117 : PackedForcing.Closed 16 s1117 :=
  checked [⟨s1114,f1114⟩,⟨s1116,f1116⟩] seg1117 valid1117

theorem f1118 : PackedForcing.Closed 16 s1118 :=
  checked [⟨s1117,f1117⟩] seg1118 valid1118

theorem f1119 : PackedForcing.Closed 16 s1119 :=
  checked [⟨s1118,f1118⟩] seg1119 valid1119

theorem f1120 : PackedForcing.Closed 16 s1120 :=
  checked [⟨s1119,f1119⟩] seg1120 valid1120

theorem f1121 : PackedForcing.Closed 16 s1121 :=
  checked [] seg1121 valid1121

theorem f1122 : PackedForcing.Closed 16 s1122 :=
  checked [⟨s214,f214⟩,⟨s1121,f1121⟩] seg1122 valid1122

theorem f1123 : PackedForcing.Closed 16 s1123 :=
  checked [⟨s1122,f1122⟩] seg1123 valid1123

theorem f1124 : PackedForcing.Closed 16 s1124 :=
  checked [⟨s1123,f1123⟩] seg1124 valid1124

theorem f1125 : PackedForcing.Closed 16 s1125 :=
  checked [⟨s1124,f1124⟩] seg1125 valid1125

theorem f1126 : PackedForcing.Closed 16 s1126 :=
  checked [⟨s1120,f1120⟩,⟨s61,f61⟩,⟨s1125,f1125⟩] seg1126 valid1126

theorem f1127 : PackedForcing.Closed 16 s1127 :=
  checked [⟨s1126,f1126⟩] seg1127 valid1127

theorem f1128 : PackedForcing.Closed 16 s1128 :=
  checked [] seg1128 valid1128

theorem f1129 : PackedForcing.Closed 16 s1129 :=
  checked [⟨s1128,f1128⟩] seg1129 valid1129

theorem f1130 : PackedForcing.Closed 16 s1130 :=
  checked [⟨s1129,f1129⟩] seg1130 valid1130

theorem f1131 : PackedForcing.Closed 16 s1131 :=
  checked [] seg1131 valid1131

theorem f1132 : PackedForcing.Closed 16 s1132 :=
  checked [⟨s1131,f1131⟩] seg1132 valid1132

theorem f1133 : PackedForcing.Closed 16 s1133 :=
  checked [⟨s1130,f1130⟩,⟨s1132,f1132⟩] seg1133 valid1133

theorem f1134 : PackedForcing.Closed 16 s1134 :=
  checked [⟨s1133,f1133⟩] seg1134 valid1134

theorem f1135 : PackedForcing.Closed 16 s1135 :=
  checked [⟨s1134,f1134⟩] seg1135 valid1135

theorem f1136 : PackedForcing.Closed 16 s1136 :=
  checked [⟨s1135,f1135⟩,⟨s1127,f1127⟩] seg1136 valid1136

theorem f1137 : PackedForcing.Closed 16 s1137 :=
  checked [] seg1137 valid1137

theorem f1138 : PackedForcing.Closed 16 s1138 :=
  checked [⟨s1137,f1137⟩] seg1138 valid1138

theorem f1139 : PackedForcing.Closed 16 s1139 :=
  checked [⟨s1138,f1138⟩] seg1139 valid1139

theorem f1140 : PackedForcing.Closed 16 s1140 :=
  checked [] seg1140 valid1140

theorem f1141 : PackedForcing.Closed 16 s1141 :=
  checked [⟨s1140,f1140⟩] seg1141 valid1141

theorem f1142 : PackedForcing.Closed 16 s1142 :=
  checked [⟨s1139,f1139⟩,⟨s1141,f1141⟩] seg1142 valid1142

theorem f1143 : PackedForcing.Closed 16 s1143 :=
  checked [⟨s1142,f1142⟩] seg1143 valid1143

theorem f1144 : PackedForcing.Closed 16 s1144 :=
  checked [⟨s1143,f1143⟩] seg1144 valid1144

theorem f1145 : PackedForcing.Closed 16 s1145 :=
  checked [⟨s1144,f1144⟩] seg1145 valid1145

theorem f1146 : PackedForcing.Closed 16 s1146 :=
  checked [⟨s1145,f1145⟩] seg1146 valid1146

theorem f1147 : PackedForcing.Closed 16 s1147 :=
  checked [⟨s1146,f1146⟩] seg1147 valid1147

theorem f1148 : PackedForcing.Closed 16 s1148 :=
  checked [⟨s1147,f1147⟩] seg1148 valid1148

theorem f1149 : PackedForcing.Closed 16 s1149 :=
  checked [] seg1149 valid1149

theorem f1150 : PackedForcing.Closed 16 s1150 :=
  checked [⟨s1149,f1149⟩] seg1150 valid1150

theorem f1151 : PackedForcing.Closed 16 s1151 :=
  checked [⟨s1150,f1150⟩] seg1151 valid1151

theorem f1152 : PackedForcing.Closed 16 s1152 :=
  checked [] seg1152 valid1152

theorem f1153 : PackedForcing.Closed 16 s1153 :=
  checked [⟨s1152,f1152⟩] seg1153 valid1153

theorem f1154 : PackedForcing.Closed 16 s1154 :=
  checked [⟨s1151,f1151⟩,⟨s1153,f1153⟩] seg1154 valid1154

theorem f1155 : PackedForcing.Closed 16 s1155 :=
  checked [⟨s1151,f1151⟩,⟨s1154,f1154⟩] seg1155 valid1155

theorem f1156 : PackedForcing.Closed 16 s1156 :=
  checked [⟨s1155,f1155⟩] seg1156 valid1156

theorem f1157 : PackedForcing.Closed 16 s1157 :=
  checked [⟨s1156,f1156⟩] seg1157 valid1157

theorem f1158 : PackedForcing.Closed 16 s1158 :=
  checked [] seg1158 valid1158

theorem f1159 : PackedForcing.Closed 16 s1159 :=
  checked [⟨s1158,f1158⟩] seg1159 valid1159

theorem f1160 : PackedForcing.Closed 16 s1160 :=
  checked [⟨s1159,f1159⟩] seg1160 valid1160

theorem f1161 : PackedForcing.Closed 16 s1161 :=
  checked [⟨s1157,f1157⟩,⟨s1160,f1160⟩] seg1161 valid1161

theorem f1162 : PackedForcing.Closed 16 s1162 :=
  checked [⟨s1157,f1157⟩,⟨s1161,f1161⟩] seg1162 valid1162

theorem f1163 : PackedForcing.Closed 16 s1163 :=
  checked [⟨s1162,f1162⟩] seg1163 valid1163

theorem f1164 : PackedForcing.Closed 16 s1164 :=
  checked [] seg1164 valid1164

theorem f1165 : PackedForcing.Closed 16 s1165 :=
  checked [] seg1165 valid1165

theorem f1166 : PackedForcing.Closed 16 s1166 :=
  checked [] seg1166 valid1166

theorem f1167 : PackedForcing.Closed 16 s1167 :=
  checked [⟨s1166,f1166⟩] seg1167 valid1167

theorem f1168 : PackedForcing.Closed 16 s1168 :=
  checked [⟨s1166,f1166⟩,⟨s1167,f1167⟩] seg1168 valid1168

theorem f1169 : PackedForcing.Closed 16 s1169 :=
  checked [⟨s1165,f1165⟩,⟨s1168,f1168⟩] seg1169 valid1169

theorem f1170 : PackedForcing.Closed 16 s1170 :=
  checked [⟨s1164,f1164⟩,⟨s1169,f1169⟩] seg1170 valid1170

theorem f1171 : PackedForcing.Closed 16 s1171 :=
  checked [] seg1171 valid1171

theorem f1172 : PackedForcing.Closed 16 s1172 :=
  checked [⟨s1171,f1171⟩] seg1172 valid1172

theorem f1173 : PackedForcing.Closed 16 s1173 :=
  checked [⟨s1172,f1172⟩] seg1173 valid1173

theorem f1174 : PackedForcing.Closed 16 s1174 :=
  checked [⟨s1172,f1172⟩,⟨s1173,f1173⟩] seg1174 valid1174

theorem f1175 : PackedForcing.Closed 16 s1175 :=
  checked [⟨s1170,f1170⟩,⟨s1174,f1174⟩] seg1175 valid1175

theorem f1176 : PackedForcing.Closed 16 s1176 :=
  checked [] seg1176 valid1176

theorem f1177 : PackedForcing.Closed 16 s1177 :=
  checked [⟨s1176,f1176⟩] seg1177 valid1177

theorem f1178 : PackedForcing.Closed 16 s1178 :=
  checked [] seg1178 valid1178

theorem f1179 : PackedForcing.Closed 16 s1179 :=
  checked [⟨s1178,f1178⟩] seg1179 valid1179

theorem f1180 : PackedForcing.Closed 16 s1180 :=
  checked [] seg1180 valid1180

theorem f1181 : PackedForcing.Closed 16 s1181 :=
  checked [⟨s1180,f1180⟩] seg1181 valid1181

theorem f1182 : PackedForcing.Closed 16 s1182 :=
  checked [⟨s1181,f1181⟩] seg1182 valid1182

theorem f1183 : PackedForcing.Closed 16 s1183 :=
  checked [⟨s1182,f1182⟩] seg1183 valid1183

theorem f1184 : PackedForcing.Closed 16 s1184 :=
  checked [⟨s1182,f1182⟩,⟨s1183,f1183⟩] seg1184 valid1184

theorem f1185 : PackedForcing.Closed 16 s1185 :=
  checked [⟨s1179,f1179⟩,⟨s1184,f1184⟩] seg1185 valid1185

theorem f1186 : PackedForcing.Closed 16 s1186 :=
  checked [⟨s1177,f1177⟩,⟨s1185,f1185⟩] seg1186 valid1186

theorem f1187 : PackedForcing.Closed 16 s1187 :=
  checked [] seg1187 valid1187

theorem f1188 : PackedForcing.Closed 16 s1188 :=
  checked [⟨s1187,f1187⟩] seg1188 valid1188

theorem f1189 : PackedForcing.Closed 16 s1189 :=
  checked [] seg1189 valid1189

theorem f1190 : PackedForcing.Closed 16 s1190 :=
  checked [⟨s1189,f1189⟩] seg1190 valid1190

theorem f1191 : PackedForcing.Closed 16 s1191 :=
  checked [⟨s1190,f1190⟩] seg1191 valid1191

theorem f1192 : PackedForcing.Closed 16 s1192 :=
  checked [⟨s1191,f1191⟩] seg1192 valid1192

theorem f1193 : PackedForcing.Closed 16 s1193 :=
  checked [] seg1193 valid1193

theorem f1194 : PackedForcing.Closed 16 s1194 :=
  checked [] seg1194 valid1194

theorem f1195 : PackedForcing.Closed 16 s1195 :=
  checked [⟨s1193,f1193⟩,⟨s1194,f1194⟩] seg1195 valid1195

theorem f1196 : PackedForcing.Closed 16 s1196 :=
  checked [⟨s1192,f1192⟩,⟨s1195,f1195⟩] seg1196 valid1196

theorem f1197 : PackedForcing.Closed 16 s1197 :=
  checked [⟨s1192,f1192⟩,⟨s1196,f1196⟩] seg1197 valid1197

theorem f1198 : PackedForcing.Closed 16 s1198 :=
  checked [⟨s1188,f1188⟩,⟨s1197,f1197⟩] seg1198 valid1198

theorem f1199 : PackedForcing.Closed 16 s1199 :=
  checked [⟨s1198,f1198⟩] seg1199 valid1199

theorem f1200 : PackedForcing.Closed 16 s1200 :=
  checked [⟨s1199,f1199⟩] seg1200 valid1200

theorem f1201 : PackedForcing.Closed 16 s1201 :=
  checked [] seg1201 valid1201

theorem f1202 : PackedForcing.Closed 16 s1202 :=
  checked [⟨s1201,f1201⟩] seg1202 valid1202

theorem f1203 : PackedForcing.Closed 16 s1203 :=
  checked [⟨s1202,f1202⟩] seg1203 valid1203

theorem f1204 : PackedForcing.Closed 16 s1204 :=
  checked [⟨s1203,f1203⟩] seg1204 valid1204

theorem f1205 : PackedForcing.Closed 16 s1205 :=
  checked [] seg1205 valid1205

theorem f1206 : PackedForcing.Closed 16 s1206 :=
  checked [] seg1206 valid1206

theorem f1207 : PackedForcing.Closed 16 s1207 :=
  checked [⟨s1206,f1206⟩] seg1207 valid1207

theorem f1208 : PackedForcing.Closed 16 s1208 :=
  checked [⟨s1204,f1204⟩,⟨s1207,f1207⟩] seg1208 valid1208

theorem f1209 : PackedForcing.Closed 16 s1209 :=
  checked [⟨s1204,f1204⟩,⟨s1208,f1208⟩] seg1209 valid1209

theorem f1210 : PackedForcing.Closed 16 s1210 :=
  checked [⟨s1200,f1200⟩,⟨s1209,f1209⟩] seg1210 valid1210

theorem f1211 : PackedForcing.Closed 16 s1211 :=
  checked [⟨s1210,f1210⟩] seg1211 valid1211

theorem f1212 : PackedForcing.Closed 16 s1212 :=
  checked [⟨s1200,f1200⟩,⟨s1211,f1211⟩] seg1212 valid1212

theorem f1213 : PackedForcing.Closed 16 s1213 :=
  checked [⟨s1205,f1205⟩,⟨s1212,f1212⟩] seg1213 valid1213

theorem f1214 : PackedForcing.Closed 16 s1214 :=
  checked [⟨s1213,f1213⟩] seg1214 valid1214

theorem f1215 : PackedForcing.Closed 16 s1215 :=
  checked [⟨s1204,f1204⟩,⟨s1213,f1213⟩,⟨s1214,f1214⟩] seg1215 valid1215

theorem f1216 : PackedForcing.Closed 16 s1216 :=
  checked [⟨s1204,f1204⟩,⟨s1215,f1215⟩] seg1216 valid1216

theorem f1217 : PackedForcing.Closed 16 s1217 :=
  checked [⟨s1200,f1200⟩,⟨s1204,f1204⟩,⟨s1216,f1216⟩] seg1217 valid1217

theorem f1218 : PackedForcing.Closed 16 s1218 :=
  checked [⟨s1204,f1204⟩,⟨s1217,f1217⟩] seg1218 valid1218

theorem f1219 : PackedForcing.Closed 16 s1219 :=
  checked [⟨s1200,f1200⟩,⟨s1218,f1218⟩] seg1219 valid1219

theorem f1220 : PackedForcing.Closed 16 s1220 :=
  checked [⟨s1219,f1219⟩] seg1220 valid1220

theorem f1221 : PackedForcing.Closed 16 s1221 :=
  checked [⟨s1220,f1220⟩] seg1221 valid1221

theorem f1222 : PackedForcing.Closed 16 s1222 :=
  checked [] seg1222 valid1222

theorem f1223 : PackedForcing.Closed 16 s1223 :=
  checked [⟨s1222,f1222⟩] seg1223 valid1223

theorem f1224 : PackedForcing.Closed 16 s1224 :=
  checked [⟨s1223,f1223⟩] seg1224 valid1224

theorem f1225 : PackedForcing.Closed 16 s1225 :=
  checked [⟨s1224,f1224⟩] seg1225 valid1225

theorem f1226 : PackedForcing.Closed 16 s1226 :=
  checked [] seg1226 valid1226

theorem f1227 : PackedForcing.Closed 16 s1227 :=
  checked [] seg1227 valid1227

theorem f1228 : PackedForcing.Closed 16 s1228 :=
  checked [⟨s1227,f1227⟩] seg1228 valid1228

theorem f1229 : PackedForcing.Closed 16 s1229 :=
  checked [⟨s1225,f1225⟩,⟨s1228,f1228⟩] seg1229 valid1229

theorem f1230 : PackedForcing.Closed 16 s1230 :=
  checked [⟨s1225,f1225⟩,⟨s1229,f1229⟩] seg1230 valid1230

theorem f1231 : PackedForcing.Closed 16 s1231 :=
  checked [⟨s1221,f1221⟩,⟨s1230,f1230⟩] seg1231 valid1231

theorem f1232 : PackedForcing.Closed 16 s1232 :=
  checked [⟨s1231,f1231⟩] seg1232 valid1232

theorem f1233 : PackedForcing.Closed 16 s1233 :=
  checked [⟨s1221,f1221⟩,⟨s1232,f1232⟩] seg1233 valid1233

theorem f1234 : PackedForcing.Closed 16 s1234 :=
  checked [⟨s1226,f1226⟩,⟨s1233,f1233⟩] seg1234 valid1234

theorem f1235 : PackedForcing.Closed 16 s1235 :=
  checked [⟨s1234,f1234⟩] seg1235 valid1235

theorem f1236 : PackedForcing.Closed 16 s1236 :=
  checked [⟨s1225,f1225⟩,⟨s1234,f1234⟩,⟨s1235,f1235⟩] seg1236 valid1236

theorem f1237 : PackedForcing.Closed 16 s1237 :=
  checked [⟨s1225,f1225⟩,⟨s1236,f1236⟩] seg1237 valid1237

theorem f1238 : PackedForcing.Closed 16 s1238 :=
  checked [⟨s1221,f1221⟩,⟨s1225,f1225⟩,⟨s1237,f1237⟩] seg1238 valid1238

theorem f1239 : PackedForcing.Closed 16 s1239 :=
  checked [⟨s1225,f1225⟩,⟨s1238,f1238⟩] seg1239 valid1239

theorem f1240 : PackedForcing.Closed 16 s1240 :=
  checked [⟨s1221,f1221⟩,⟨s1239,f1239⟩] seg1240 valid1240

theorem f1241 : PackedForcing.Closed 16 s1241 :=
  checked [⟨s1240,f1240⟩] seg1241 valid1241

theorem f1242 : PackedForcing.Closed 16 s1242 :=
  checked [⟨s1241,f1241⟩] seg1242 valid1242

theorem f1243 : PackedForcing.Closed 16 s1243 :=
  checked [] seg1243 valid1243

theorem f1244 : PackedForcing.Closed 16 s1244 :=
  checked [⟨s1243,f1243⟩] seg1244 valid1244

theorem f1245 : PackedForcing.Closed 16 s1245 :=
  checked [⟨s1244,f1244⟩] seg1245 valid1245

theorem f1246 : PackedForcing.Closed 16 s1246 :=
  checked [⟨s1245,f1245⟩] seg1246 valid1246

theorem f1247 : PackedForcing.Closed 16 s1247 :=
  checked [⟨s1186,f1186⟩,⟨s1246,f1246⟩] seg1247 valid1247

theorem f1248 : PackedForcing.Closed 16 s1248 :=
  checked [] seg1248 valid1248

theorem f1249 : PackedForcing.Closed 16 s1249 :=
  checked [⟨s1248,f1248⟩,⟨s1186,f1186⟩] seg1249 valid1249

theorem f1250 : PackedForcing.Closed 16 s1250 :=
  checked [⟨s1249,f1249⟩] seg1250 valid1250

theorem f1251 : PackedForcing.Closed 16 s1251 :=
  checked [] seg1251 valid1251

theorem f1252 : PackedForcing.Closed 16 s1252 :=
  checked [⟨s1251,f1251⟩] seg1252 valid1252

theorem f1253 : PackedForcing.Closed 16 s1253 :=
  checked [] seg1253 valid1253

theorem f1254 : PackedForcing.Closed 16 s1254 :=
  checked [] seg1254 valid1254

theorem f1255 : PackedForcing.Closed 16 s1255 :=
  checked [⟨s1253,f1253⟩,⟨s1254,f1254⟩] seg1255 valid1255

theorem f1256 : PackedForcing.Closed 16 s1256 :=
  checked [⟨s1253,f1253⟩,⟨s1255,f1255⟩] seg1256 valid1256

theorem f1257 : PackedForcing.Closed 16 s1257 :=
  checked [⟨s1186,f1186⟩] seg1257 valid1257

theorem f1258 : PackedForcing.Closed 16 s1258 :=
  checked [] seg1258 valid1258

theorem f1259 : PackedForcing.Closed 16 s1259 :=
  checked [] seg1259 valid1259

theorem f1260 : PackedForcing.Closed 16 s1260 :=
  checked [⟨s1258,f1258⟩,⟨s1259,f1259⟩] seg1260 valid1260

theorem f1261 : PackedForcing.Closed 16 s1261 :=
  checked [⟨s1256,f1256⟩,⟨s1257,f1257⟩,⟨s1260,f1260⟩] seg1261 valid1261

theorem f1262 : PackedForcing.Closed 16 s1262 :=
  checked [⟨s1186,f1186⟩,⟨s1252,f1252⟩,⟨s1250,f1250⟩,⟨s1261,f1261⟩] seg1262 valid1262

theorem f1263 : PackedForcing.Closed 16 s1263 :=
  checked [⟨s1247,f1247⟩,⟨s1250,f1250⟩,⟨s1262,f1262⟩] seg1263 valid1263

theorem f1264 : PackedForcing.Closed 16 s1264 :=
  checked [⟨s1242,f1242⟩,⟨s1263,f1263⟩] seg1264 valid1264

theorem f1265 : PackedForcing.Closed 16 s1265 :=
  checked [] seg1265 valid1265

theorem f1266 : PackedForcing.Closed 16 s1266 :=
  checked [⟨s1265,f1265⟩] seg1266 valid1266

theorem f1267 : PackedForcing.Closed 16 s1267 :=
  checked [⟨s1265,f1265⟩,⟨s1266,f1266⟩] seg1267 valid1267

theorem f1268 : PackedForcing.Closed 16 s1268 :=
  checked [] seg1268 valid1268

theorem f1269 : PackedForcing.Closed 16 s1269 :=
  checked [] seg1269 valid1269

theorem f1270 : PackedForcing.Closed 16 s1270 :=
  checked [⟨s1268,f1268⟩,⟨s1269,f1269⟩] seg1270 valid1270

theorem f1271 : PackedForcing.Closed 16 s1271 :=
  checked [⟨s1270,f1270⟩] seg1271 valid1271

theorem f1272 : PackedForcing.Closed 16 s1272 :=
  checked [⟨s1271,f1271⟩] seg1272 valid1272

theorem f1273 : PackedForcing.Closed 16 s1273 :=
  checked [] seg1273 valid1273

theorem f1274 : PackedForcing.Closed 16 s1274 :=
  checked [⟨s1273,f1273⟩] seg1274 valid1274

theorem f1275 : PackedForcing.Closed 16 s1275 :=
  checked [⟨s1274,f1274⟩] seg1275 valid1275

theorem f1276 : PackedForcing.Closed 16 s1276 :=
  checked [⟨s1275,f1275⟩] seg1276 valid1276

theorem f1277 : PackedForcing.Closed 16 s1277 :=
  checked [⟨s1276,f1276⟩] seg1277 valid1277

theorem f1278 : PackedForcing.Closed 16 s1278 :=
  checked [⟨s1277,f1277⟩] seg1278 valid1278

theorem f1279 : PackedForcing.Closed 16 s1279 :=
  checked [⟨s1278,f1278⟩] seg1279 valid1279

theorem f1280 : PackedForcing.Closed 16 s1280 :=
  checked [⟨s1278,f1278⟩,⟨s1279,f1279⟩] seg1280 valid1280

theorem f1281 : PackedForcing.Closed 16 s1281 :=
  checked [] seg1281 valid1281

theorem f1282 : PackedForcing.Closed 16 s1282 :=
  checked [⟨s1281,f1281⟩] seg1282 valid1282

theorem f1283 : PackedForcing.Closed 16 s1283 :=
  checked [] seg1283 valid1283

theorem f1284 : PackedForcing.Closed 16 s1284 :=
  checked [] seg1284 valid1284

theorem f1285 : PackedForcing.Closed 16 s1285 :=
  checked [⟨s1284,f1284⟩] seg1285 valid1285

theorem f1286 : PackedForcing.Closed 16 s1286 :=
  checked [⟨s1283,f1283⟩,⟨s1285,f1285⟩] seg1286 valid1286

theorem f1287 : PackedForcing.Closed 16 s1287 :=
  checked [⟨s1282,f1282⟩,⟨s1286,f1286⟩] seg1287 valid1287

theorem f1288 : PackedForcing.Closed 16 s1288 :=
  checked [⟨s1287,f1287⟩] seg1288 valid1288

theorem f1289 : PackedForcing.Closed 16 s1289 :=
  checked [⟨s1288,f1288⟩] seg1289 valid1289

theorem f1290 : PackedForcing.Closed 16 s1290 :=
  checked [] seg1290 valid1290

theorem f1291 : PackedForcing.Closed 16 s1291 :=
  checked [⟨s1290,f1290⟩] seg1291 valid1291

theorem f1292 : PackedForcing.Closed 16 s1292 :=
  checked [⟨s1291,f1291⟩] seg1292 valid1292

theorem f1293 : PackedForcing.Closed 16 s1293 :=
  checked [⟨s1292,f1292⟩] seg1293 valid1293

theorem f1294 : PackedForcing.Closed 16 s1294 :=
  checked [⟨s1293,f1293⟩] seg1294 valid1294

theorem f1295 : PackedForcing.Closed 16 s1295 :=
  checked [] seg1295 valid1295

theorem f1296 : PackedForcing.Closed 16 s1296 :=
  checked [⟨s1295,f1295⟩] seg1296 valid1296

theorem f1297 : PackedForcing.Closed 16 s1297 :=
  checked [⟨s1294,f1294⟩] seg1297 valid1297

theorem f1298 : PackedForcing.Closed 16 s1298 :=
  checked [] seg1298 valid1298

theorem f1299 : PackedForcing.Closed 16 s1299 :=
  checked [⟨s1298,f1298⟩] seg1299 valid1299

theorem f1300 : PackedForcing.Closed 16 s1300 :=
  checked [⟨s1297,f1297⟩,⟨s1299,f1299⟩] seg1300 valid1300

theorem f1301 : PackedForcing.Closed 16 s1301 :=
  checked [⟨s1296,f1296⟩,⟨s1300,f1300⟩] seg1301 valid1301

theorem f1302 : PackedForcing.Closed 16 s1302 :=
  checked [⟨s1289,f1289⟩,⟨s1294,f1294⟩,⟨s1301,f1301⟩] seg1302 valid1302

theorem f1303 : PackedForcing.Closed 16 s1303 :=
  checked [⟨s1289,f1289⟩,⟨s1302,f1302⟩] seg1303 valid1303

theorem f1304 : PackedForcing.Closed 16 s1304 :=
  checked [⟨s1303,f1303⟩] seg1304 valid1304

theorem f1305 : PackedForcing.Closed 16 s1305 :=
  checked [⟨s1304,f1304⟩] seg1305 valid1305

theorem f1306 : PackedForcing.Closed 16 s1306 :=
  checked [] seg1306 valid1306

theorem f1307 : PackedForcing.Closed 16 s1307 :=
  checked [⟨s1306,f1306⟩] seg1307 valid1307

theorem f1308 : PackedForcing.Closed 16 s1308 :=
  checked [⟨s1307,f1307⟩] seg1308 valid1308

theorem f1309 : PackedForcing.Closed 16 s1309 :=
  checked [⟨s1308,f1308⟩] seg1309 valid1309

theorem f1310 : PackedForcing.Closed 16 s1310 :=
  checked [⟨s1309,f1309⟩] seg1310 valid1310

theorem f1311 : PackedForcing.Closed 16 s1311 :=
  checked [] seg1311 valid1311

theorem f1312 : PackedForcing.Closed 16 s1312 :=
  checked [⟨s1311,f1311⟩] seg1312 valid1312

theorem f1313 : PackedForcing.Closed 16 s1313 :=
  checked [⟨s1310,f1310⟩] seg1313 valid1313

theorem f1314 : PackedForcing.Closed 16 s1314 :=
  checked [] seg1314 valid1314

theorem f1315 : PackedForcing.Closed 16 s1315 :=
  checked [⟨s1314,f1314⟩] seg1315 valid1315

theorem f1316 : PackedForcing.Closed 16 s1316 :=
  checked [⟨s1313,f1313⟩,⟨s1315,f1315⟩] seg1316 valid1316

theorem f1317 : PackedForcing.Closed 16 s1317 :=
  checked [⟨s1312,f1312⟩,⟨s1316,f1316⟩] seg1317 valid1317

theorem f1318 : PackedForcing.Closed 16 s1318 :=
  checked [⟨s1305,f1305⟩,⟨s1310,f1310⟩,⟨s1317,f1317⟩] seg1318 valid1318

theorem f1319 : PackedForcing.Closed 16 s1319 :=
  checked [⟨s1305,f1305⟩,⟨s1310,f1310⟩,⟨s1318,f1318⟩] seg1319 valid1319

theorem f1320 : PackedForcing.Closed 16 s1320 :=
  checked [⟨s1305,f1305⟩,⟨s1319,f1319⟩] seg1320 valid1320

theorem f1321 : PackedForcing.Closed 16 s1321 :=
  checked [⟨s1305,f1305⟩,⟨s1320,f1320⟩] seg1321 valid1321

theorem f1322 : PackedForcing.Closed 16 s1322 :=
  checked [⟨s1321,f1321⟩] seg1322 valid1322

theorem f1323 : PackedForcing.Closed 16 s1323 :=
  checked [⟨s1322,f1322⟩] seg1323 valid1323

theorem f1324 : PackedForcing.Closed 16 s1324 :=
  checked [⟨s1323,f1323⟩,⟨s1272,f1272⟩] seg1324 valid1324

theorem f1325 : PackedForcing.Closed 16 s1325 :=
  checked [] seg1325 valid1325

theorem f1326 : PackedForcing.Closed 16 s1326 :=
  checked [⟨s1325,f1325⟩] seg1326 valid1326

theorem f1327 : PackedForcing.Closed 16 s1327 :=
  checked [] seg1327 valid1327

theorem f1328 : PackedForcing.Closed 16 s1328 :=
  checked [⟨s1327,f1327⟩] seg1328 valid1328

theorem f1329 : PackedForcing.Closed 16 s1329 :=
  checked [] seg1329 valid1329

theorem f1330 : PackedForcing.Closed 16 s1330 :=
  checked [] seg1330 valid1330

theorem f1331 : PackedForcing.Closed 16 s1331 :=
  checked [⟨s1330,f1330⟩] seg1331 valid1331

theorem f1332 : PackedForcing.Closed 16 s1332 :=
  checked [⟨s1331,f1331⟩] seg1332 valid1332

theorem f1333 : PackedForcing.Closed 16 s1333 :=
  checked [] seg1333 valid1333

theorem f1334 : PackedForcing.Closed 16 s1334 :=
  checked [⟨s1333,f1333⟩] seg1334 valid1334

theorem f1335 : PackedForcing.Closed 16 s1335 :=
  checked [⟨s1334,f1334⟩] seg1335 valid1335

theorem f1336 : PackedForcing.Closed 16 s1336 :=
  checked [⟨s1335,f1335⟩] seg1336 valid1336

theorem f1337 : PackedForcing.Closed 16 s1337 :=
  checked [] seg1337 valid1337

theorem f1338 : PackedForcing.Closed 16 s1338 :=
  checked [] seg1338 valid1338

theorem f1339 : PackedForcing.Closed 16 s1339 :=
  checked [⟨s1337,f1337⟩,⟨s1338,f1338⟩] seg1339 valid1339

theorem f1340 : PackedForcing.Closed 16 s1340 :=
  checked [⟨s1336,f1336⟩,⟨s1339,f1339⟩] seg1340 valid1340

theorem f1341 : PackedForcing.Closed 16 s1341 :=
  checked [⟨s1336,f1336⟩,⟨s1340,f1340⟩] seg1341 valid1341

theorem f1342 : PackedForcing.Closed 16 s1342 :=
  checked [⟨s1341,f1341⟩] seg1342 valid1342

theorem f1343 : PackedForcing.Closed 16 s1343 :=
  checked [⟨s1342,f1342⟩] seg1343 valid1343

theorem f1344 : PackedForcing.Closed 16 s1344 :=
  checked [] seg1344 valid1344

theorem f1345 : PackedForcing.Closed 16 s1345 :=
  checked [⟨s1344,f1344⟩] seg1345 valid1345

theorem f1346 : PackedForcing.Closed 16 s1346 :=
  checked [⟨s1345,f1345⟩] seg1346 valid1346

theorem f1347 : PackedForcing.Closed 16 s1347 :=
  checked [⟨s1346,f1346⟩] seg1347 valid1347

theorem f1348 : PackedForcing.Closed 16 s1348 :=
  checked [] seg1348 valid1348

theorem f1349 : PackedForcing.Closed 16 s1349 :=
  checked [] seg1349 valid1349

theorem f1350 : PackedForcing.Closed 16 s1350 :=
  checked [⟨s1349,f1349⟩] seg1350 valid1350

theorem f1351 : PackedForcing.Closed 16 s1351 :=
  checked [⟨s1347,f1347⟩,⟨s1350,f1350⟩] seg1351 valid1351

theorem f1352 : PackedForcing.Closed 16 s1352 :=
  checked [⟨s1343,f1343⟩,⟨s1351,f1351⟩] seg1352 valid1352

theorem f1353 : PackedForcing.Closed 16 s1353 :=
  checked [⟨s1352,f1352⟩] seg1353 valid1353

theorem f1354 : PackedForcing.Closed 16 s1354 :=
  checked [⟨s1343,f1343⟩,⟨s1353,f1353⟩] seg1354 valid1354

theorem f1355 : PackedForcing.Closed 16 s1355 :=
  checked [⟨s1348,f1348⟩,⟨s1354,f1354⟩] seg1355 valid1355

theorem f1356 : PackedForcing.Closed 16 s1356 :=
  checked [⟨s1355,f1355⟩] seg1356 valid1356

theorem f1357 : PackedForcing.Closed 16 s1357 :=
  checked [⟨s1347,f1347⟩,⟨s1355,f1355⟩,⟨s1356,f1356⟩] seg1357 valid1357

theorem f1358 : PackedForcing.Closed 16 s1358 :=
  checked [⟨s1347,f1347⟩,⟨s1357,f1357⟩] seg1358 valid1358

theorem f1359 : PackedForcing.Closed 16 s1359 :=
  checked [⟨s1343,f1343⟩,⟨s1347,f1347⟩,⟨s1358,f1358⟩] seg1359 valid1359

theorem f1360 : PackedForcing.Closed 16 s1360 :=
  checked [⟨s1347,f1347⟩,⟨s1359,f1359⟩] seg1360 valid1360

theorem f1361 : PackedForcing.Closed 16 s1361 :=
  checked [⟨s1329,f1329⟩,⟨s1343,f1343⟩,⟨s1360,f1360⟩] seg1361 valid1361

theorem f1362 : PackedForcing.Closed 16 s1362 :=
  checked [⟨s1332,f1332⟩,⟨s1361,f1361⟩] seg1362 valid1362

theorem f1363 : PackedForcing.Closed 16 s1363 :=
  checked [⟨s1329,f1329⟩,⟨s1362,f1362⟩] seg1363 valid1363

theorem f1364 : PackedForcing.Closed 16 s1364 :=
  checked [⟨s1363,f1363⟩] seg1364 valid1364

theorem f1365 : PackedForcing.Closed 16 s1365 :=
  checked [] seg1365 valid1365

theorem f1366 : PackedForcing.Closed 16 s1366 :=
  checked [⟨s1365,f1365⟩] seg1366 valid1366

theorem f1367 : PackedForcing.Closed 16 s1367 :=
  checked [⟨s1366,f1366⟩] seg1367 valid1367

theorem f1368 : PackedForcing.Closed 16 s1368 :=
  checked [⟨s1367,f1367⟩] seg1368 valid1368

theorem f1369 : PackedForcing.Closed 16 s1369 :=
  checked [] seg1369 valid1369

theorem f1370 : PackedForcing.Closed 16 s1370 :=
  checked [⟨s1369,f1369⟩] seg1370 valid1370

theorem f1371 : PackedForcing.Closed 16 s1371 :=
  checked [] seg1371 valid1371

theorem f1372 : PackedForcing.Closed 16 s1372 :=
  checked [⟨s1371,f1371⟩] seg1372 valid1372

theorem f1373 : PackedForcing.Closed 16 s1373 :=
  checked [⟨s1372,f1372⟩] seg1373 valid1373

theorem f1374 : PackedForcing.Closed 16 s1374 :=
  checked [] seg1374 valid1374

theorem f1375 : PackedForcing.Closed 16 s1375 :=
  checked [⟨s1374,f1374⟩] seg1375 valid1375

theorem f1376 : PackedForcing.Closed 16 s1376 :=
  checked [] seg1376 valid1376

theorem f1377 : PackedForcing.Closed 16 s1377 :=
  checked [⟨s1376,f1376⟩] seg1377 valid1377

theorem f1378 : PackedForcing.Closed 16 s1378 :=
  checked [] seg1378 valid1378

theorem f1379 : PackedForcing.Closed 16 s1379 :=
  checked [] seg1379 valid1379

theorem f1380 : PackedForcing.Closed 16 s1380 :=
  checked [] seg1380 valid1380

theorem f1381 : PackedForcing.Closed 16 s1381 :=
  checked [⟨s1380,f1380⟩] seg1381 valid1381

theorem f1382 : PackedForcing.Closed 16 s1382 :=
  checked [⟨s1378,f1378⟩,⟨s1379,f1379⟩,⟨s1381,f1381⟩] seg1382 valid1382

theorem f1383 : PackedForcing.Closed 16 s1383 :=
  checked [⟨s1377,f1377⟩,⟨s1382,f1382⟩] seg1383 valid1383

theorem f1384 : PackedForcing.Closed 16 s1384 :=
  checked [⟨s1377,f1377⟩,⟨s1383,f1383⟩] seg1384 valid1384

theorem f1385 : PackedForcing.Closed 16 s1385 :=
  checked [] seg1385 valid1385

theorem f1386 : PackedForcing.Closed 16 s1386 :=
  checked [⟨s1385,f1385⟩] seg1386 valid1386

theorem f1387 : PackedForcing.Closed 16 s1387 :=
  checked [] seg1387 valid1387

theorem f1388 : PackedForcing.Closed 16 s1388 :=
  checked [] seg1388 valid1388

theorem f1389 : PackedForcing.Closed 16 s1389 :=
  checked [⟨s1388,f1388⟩] seg1389 valid1389

theorem f1390 : PackedForcing.Closed 16 s1390 :=
  checked [⟨s1389,f1389⟩] seg1390 valid1390

theorem f1391 : PackedForcing.Closed 16 s1391 :=
  checked [] seg1391 valid1391

theorem f1392 : PackedForcing.Closed 16 s1392 :=
  checked [⟨s1391,f1391⟩] seg1392 valid1392

theorem f1393 : PackedForcing.Closed 16 s1393 :=
  checked [⟨s1387,f1387⟩,⟨s1390,f1390⟩,⟨s1392,f1392⟩] seg1393 valid1393

theorem f1394 : PackedForcing.Closed 16 s1394 :=
  checked [] seg1394 valid1394

theorem f1395 : PackedForcing.Closed 16 s1395 :=
  checked [] seg1395 valid1395

theorem f1396 : PackedForcing.Closed 16 s1396 :=
  checked [⟨s1386,f1386⟩,⟨s1393,f1393⟩] seg1396 valid1396

theorem f1397 : PackedForcing.Closed 16 s1397 :=
  checked [⟨s1394,f1394⟩,⟨s1395,f1395⟩,⟨s1396,f1396⟩] seg1397 valid1397

theorem f1398 : PackedForcing.Closed 16 s1398 :=
  checked [⟨s1384,f1384⟩,⟨s1370,f1370⟩,⟨s1386,f1386⟩,⟨s1393,f1393⟩,⟨s1397,f1397⟩] seg1398 valid1398

theorem f1399 : PackedForcing.Closed 16 s1399 :=
  checked [⟨s1384,f1384⟩,⟨s1370,f1370⟩,⟨s1386,f1386⟩,⟨s1398,f1398⟩] seg1399 valid1399

theorem f1400 : PackedForcing.Closed 16 s1400 :=
  checked [⟨s1373,f1373⟩,⟨s1375,f1375⟩,⟨s1399,f1399⟩] seg1400 valid1400

theorem f1401 : PackedForcing.Closed 16 s1401 :=
  checked [⟨s1368,f1368⟩,⟨s1370,f1370⟩,⟨s1400,f1400⟩] seg1401 valid1401

theorem f1402 : PackedForcing.Closed 16 s1402 :=
  checked [⟨s1364,f1364⟩,⟨s1401,f1401⟩] seg1402 valid1402

theorem f1403 : PackedForcing.Closed 16 s1403 :=
  checked [⟨s1328,f1328⟩,⟨s1402,f1402⟩] seg1403 valid1403

theorem f1404 : PackedForcing.Closed 16 s1404 :=
  checked [⟨s1403,f1403⟩] seg1404 valid1404

theorem f1405 : PackedForcing.Closed 16 s1405 :=
  checked [] seg1405 valid1405

theorem f1406 : PackedForcing.Closed 16 s1406 :=
  checked [⟨s1405,f1405⟩] seg1406 valid1406

theorem f1407 : PackedForcing.Closed 16 s1407 :=
  checked [⟨s1406,f1406⟩] seg1407 valid1407

theorem f1408 : PackedForcing.Closed 16 s1408 :=
  checked [⟨s1407,f1407⟩] seg1408 valid1408

theorem f1409 : PackedForcing.Closed 16 s1409 :=
  checked [] seg1409 valid1409

theorem f1410 : PackedForcing.Closed 16 s1410 :=
  checked [⟨s1409,f1409⟩] seg1410 valid1410

theorem f1411 : PackedForcing.Closed 16 s1411 :=
  checked [⟨s1410,f1410⟩] seg1411 valid1411

theorem f1412 : PackedForcing.Closed 16 s1412 :=
  checked [] seg1412 valid1412

theorem f1413 : PackedForcing.Closed 16 s1413 :=
  checked [⟨s1412,f1412⟩] seg1413 valid1413

theorem f1414 : PackedForcing.Closed 16 s1414 :=
  checked [⟨s1413,f1413⟩] seg1414 valid1414

theorem f1415 : PackedForcing.Closed 16 s1415 :=
  checked [⟨s1414,f1414⟩] seg1415 valid1415

theorem f1416 : PackedForcing.Closed 16 s1416 :=
  checked [] seg1416 valid1416

theorem f1417 : PackedForcing.Closed 16 s1417 :=
  checked [⟨s1416,f1416⟩] seg1417 valid1417

theorem f1418 : PackedForcing.Closed 16 s1418 :=
  checked [⟨s1404,f1404⟩,⟨s1417,f1417⟩] seg1418 valid1418

theorem f1419 : PackedForcing.Closed 16 s1419 :=
  checked [⟨s1418,f1418⟩] seg1419 valid1419

theorem f1420 : PackedForcing.Closed 16 s1420 :=
  checked [⟨s1419,f1419⟩] seg1420 valid1420

theorem f1421 : PackedForcing.Closed 16 s1421 :=
  checked [] seg1421 valid1421

theorem f1422 : PackedForcing.Closed 16 s1422 :=
  checked [⟨s1421,f1421⟩] seg1422 valid1422

theorem f1423 : PackedForcing.Closed 16 s1423 :=
  checked [⟨s1404,f1404⟩,⟨s1422,f1422⟩] seg1423 valid1423

theorem f1424 : PackedForcing.Closed 16 s1424 :=
  checked [⟨s1420,f1420⟩,⟨s1423,f1423⟩] seg1424 valid1424

theorem f1425 : PackedForcing.Closed 16 s1425 :=
  checked [⟨s1420,f1420⟩,⟨s1424,f1424⟩] seg1425 valid1425

theorem f1426 : PackedForcing.Closed 16 s1426 :=
  checked [⟨s1415,f1415⟩,⟨s1425,f1425⟩] seg1426 valid1426

theorem f1427 : PackedForcing.Closed 16 s1427 :=
  checked [⟨s1415,f1415⟩,⟨s1426,f1426⟩] seg1427 valid1427

theorem f1428 : PackedForcing.Closed 16 s1428 :=
  checked [⟨s1427,f1427⟩] seg1428 valid1428

theorem f1429 : PackedForcing.Closed 16 s1429 :=
  checked [⟨s1428,f1428⟩] seg1429 valid1429

theorem f1430 : PackedForcing.Closed 16 s1430 :=
  checked [] seg1430 valid1430

theorem f1431 : PackedForcing.Closed 16 s1431 :=
  checked [⟨s1430,f1430⟩] seg1431 valid1431

theorem f1432 : PackedForcing.Closed 16 s1432 :=
  checked [⟨s1404,f1404⟩,⟨s1431,f1431⟩] seg1432 valid1432

theorem f1433 : PackedForcing.Closed 16 s1433 :=
  checked [⟨s1432,f1432⟩] seg1433 valid1433

theorem f1434 : PackedForcing.Closed 16 s1434 :=
  checked [⟨s1433,f1433⟩] seg1434 valid1434

theorem f1435 : PackedForcing.Closed 16 s1435 :=
  checked [] seg1435 valid1435

theorem f1436 : PackedForcing.Closed 16 s1436 :=
  checked [⟨s1435,f1435⟩] seg1436 valid1436

theorem f1437 : PackedForcing.Closed 16 s1437 :=
  checked [⟨s1404,f1404⟩,⟨s1436,f1436⟩] seg1437 valid1437

theorem f1438 : PackedForcing.Closed 16 s1438 :=
  checked [⟨s1434,f1434⟩,⟨s1437,f1437⟩] seg1438 valid1438

theorem f1439 : PackedForcing.Closed 16 s1439 :=
  checked [⟨s1434,f1434⟩,⟨s1438,f1438⟩] seg1439 valid1439

theorem f1440 : PackedForcing.Closed 16 s1440 :=
  checked [⟨s1439,f1439⟩] seg1440 valid1440

theorem f1441 : PackedForcing.Closed 16 s1441 :=
  checked [⟨s1440,f1440⟩] seg1441 valid1441

theorem f1442 : PackedForcing.Closed 16 s1442 :=
  checked [] seg1442 valid1442

theorem f1443 : PackedForcing.Closed 16 s1443 :=
  checked [⟨s1442,f1442⟩] seg1443 valid1443

theorem f1444 : PackedForcing.Closed 16 s1444 :=
  checked [⟨s1404,f1404⟩,⟨s1443,f1443⟩] seg1444 valid1444

theorem f1445 : PackedForcing.Closed 16 s1445 :=
  checked [⟨s1444,f1444⟩] seg1445 valid1445

theorem f1446 : PackedForcing.Closed 16 s1446 :=
  checked [⟨s1445,f1445⟩] seg1446 valid1446

theorem f1447 : PackedForcing.Closed 16 s1447 :=
  checked [] seg1447 valid1447

theorem f1448 : PackedForcing.Closed 16 s1448 :=
  checked [⟨s1447,f1447⟩] seg1448 valid1448

theorem f1449 : PackedForcing.Closed 16 s1449 :=
  checked [⟨s1404,f1404⟩,⟨s1448,f1448⟩] seg1449 valid1449

theorem f1450 : PackedForcing.Closed 16 s1450 :=
  checked [⟨s1446,f1446⟩,⟨s1449,f1449⟩] seg1450 valid1450

theorem f1451 : PackedForcing.Closed 16 s1451 :=
  checked [⟨s1446,f1446⟩,⟨s1450,f1450⟩] seg1451 valid1451

theorem f1452 : PackedForcing.Closed 16 s1452 :=
  checked [⟨s1451,f1451⟩] seg1452 valid1452

theorem f1453 : PackedForcing.Closed 16 s1453 :=
  checked [⟨s1441,f1441⟩,⟨s1451,f1451⟩,⟨s1452,f1452⟩] seg1453 valid1453

theorem f1454 : PackedForcing.Closed 16 s1454 :=
  checked [⟨s1441,f1441⟩,⟨s1453,f1453⟩] seg1454 valid1454

theorem f1455 : PackedForcing.Closed 16 s1455 :=
  checked [⟨s1429,f1429⟩,⟨s1441,f1441⟩,⟨s1454,f1454⟩] seg1455 valid1455

theorem f1456 : PackedForcing.Closed 16 s1456 :=
  checked [⟨s1441,f1441⟩,⟨s1455,f1455⟩] seg1456 valid1456

theorem f1457 : PackedForcing.Closed 16 s1457 :=
  checked [⟨s1429,f1429⟩,⟨s1456,f1456⟩] seg1457 valid1457

theorem f1458 : PackedForcing.Closed 16 s1458 :=
  checked [⟨s1457,f1457⟩] seg1458 valid1458

theorem f1459 : PackedForcing.Closed 16 s1459 :=
  checked [⟨s1458,f1458⟩] seg1459 valid1459

theorem f1460 : PackedForcing.Closed 16 s1460 :=
  checked [] seg1460 valid1460

theorem f1461 : PackedForcing.Closed 16 s1461 :=
  checked [⟨s1460,f1460⟩] seg1461 valid1461

theorem f1462 : PackedForcing.Closed 16 s1462 :=
  checked [⟨s1404,f1404⟩,⟨s1461,f1461⟩] seg1462 valid1462

theorem f1463 : PackedForcing.Closed 16 s1463 :=
  checked [⟨s1462,f1462⟩] seg1463 valid1463

theorem f1464 : PackedForcing.Closed 16 s1464 :=
  checked [⟨s1463,f1463⟩] seg1464 valid1464

theorem f1465 : PackedForcing.Closed 16 s1465 :=
  checked [] seg1465 valid1465

theorem f1466 : PackedForcing.Closed 16 s1466 :=
  checked [⟨s1465,f1465⟩] seg1466 valid1466

theorem f1467 : PackedForcing.Closed 16 s1467 :=
  checked [⟨s1404,f1404⟩,⟨s1466,f1466⟩] seg1467 valid1467

theorem f1468 : PackedForcing.Closed 16 s1468 :=
  checked [⟨s1464,f1464⟩,⟨s1467,f1467⟩] seg1468 valid1468

theorem f1469 : PackedForcing.Closed 16 s1469 :=
  checked [⟨s1459,f1459⟩,⟨s1464,f1464⟩,⟨s1468,f1468⟩] seg1469 valid1469

theorem f1470 : PackedForcing.Closed 16 s1470 :=
  checked [⟨s1464,f1464⟩,⟨s1469,f1469⟩] seg1470 valid1470

theorem f1471 : PackedForcing.Closed 16 s1471 :=
  checked [⟨s1459,f1459⟩,⟨s1470,f1470⟩] seg1471 valid1471

theorem f1472 : PackedForcing.Closed 16 s1472 :=
  checked [⟨s1471,f1471⟩] seg1472 valid1472

theorem f1473 : PackedForcing.Closed 16 s1473 :=
  checked [⟨s1472,f1472⟩] seg1473 valid1473

theorem f1474 : PackedForcing.Closed 16 s1474 :=
  checked [] seg1474 valid1474

theorem f1475 : PackedForcing.Closed 16 s1475 :=
  checked [⟨s1474,f1474⟩] seg1475 valid1475

theorem f1476 : PackedForcing.Closed 16 s1476 :=
  checked [⟨s1475,f1475⟩] seg1476 valid1476

theorem f1477 : PackedForcing.Closed 16 s1477 :=
  checked [] seg1477 valid1477

theorem f1478 : PackedForcing.Closed 16 s1478 :=
  checked [⟨s1477,f1477⟩] seg1478 valid1478

theorem f1479 : PackedForcing.Closed 16 s1479 :=
  checked [] seg1479 valid1479

theorem f1480 : PackedForcing.Closed 16 s1480 :=
  checked [⟨s1479,f1479⟩] seg1480 valid1480

theorem f1481 : PackedForcing.Closed 16 s1481 :=
  checked [⟨s1480,f1480⟩] seg1481 valid1481

theorem f1482 : PackedForcing.Closed 16 s1482 :=
  checked [] seg1482 valid1482

theorem f1483 : PackedForcing.Closed 16 s1483 :=
  checked [⟨s1482,f1482⟩] seg1483 valid1483

theorem f1484 : PackedForcing.Closed 16 s1484 :=
  checked [⟨s1483,f1483⟩] seg1484 valid1484

theorem f1485 : PackedForcing.Closed 16 s1485 :=
  checked [] seg1485 valid1485

theorem f1486 : PackedForcing.Closed 16 s1486 :=
  checked [⟨s1485,f1485⟩] seg1486 valid1486

theorem f1487 : PackedForcing.Closed 16 s1487 :=
  checked [⟨s1484,f1484⟩,⟨s1481,f1481⟩,⟨s1486,f1486⟩] seg1487 valid1487

theorem f1488 : PackedForcing.Closed 16 s1488 :=
  checked [⟨s1481,f1481⟩,⟨s1487,f1487⟩] seg1488 valid1488

theorem f1489 : PackedForcing.Closed 16 s1489 :=
  checked [⟨s1481,f1481⟩,⟨s1488,f1488⟩] seg1489 valid1489

theorem f1490 : PackedForcing.Closed 16 s1490 :=
  checked [] seg1490 valid1490

theorem f1491 : PackedForcing.Closed 16 s1491 :=
  checked [⟨s1490,f1490⟩] seg1491 valid1491

theorem f1492 : PackedForcing.Closed 16 s1492 :=
  checked [] seg1492 valid1492

theorem f1493 : PackedForcing.Closed 16 s1493 :=
  checked [⟨s1489,f1489⟩,⟨s1491,f1491⟩,⟨s1492,f1492⟩,⟨s1404,f1404⟩] seg1493 valid1493

theorem f1494 : PackedForcing.Closed 16 s1494 :=
  checked [⟨s1476,f1476⟩,⟨s1478,f1478⟩,⟨s1493,f1493⟩] seg1494 valid1494

theorem f1495 : PackedForcing.Closed 16 s1495 :=
  checked [⟨s1411,f1411⟩,⟨s1473,f1473⟩,⟨s1494,f1494⟩] seg1495 valid1495

theorem f1496 : PackedForcing.Closed 16 s1496 :=
  checked [⟨s1408,f1408⟩,⟨s1495,f1495⟩] seg1496 valid1496

theorem f1497 : PackedForcing.Closed 16 s1497 :=
  checked [] seg1497 valid1497

theorem f1498 : PackedForcing.Closed 16 s1498 :=
  checked [⟨s1497,f1497⟩] seg1498 valid1498

theorem f1499 : PackedForcing.Closed 16 s1499 :=
  checked [⟨s1498,f1498⟩] seg1499 valid1499

theorem f1500 : PackedForcing.Closed 16 s1500 :=
  checked [⟨s1499,f1499⟩] seg1500 valid1500

theorem f1501 : PackedForcing.Closed 16 s1501 :=
  checked [] seg1501 valid1501

theorem f1502 : PackedForcing.Closed 16 s1502 :=
  checked [] seg1502 valid1502

theorem f1503 : PackedForcing.Closed 16 s1503 :=
  checked [⟨s1501,f1501⟩,⟨s1502,f1502⟩] seg1503 valid1503

theorem f1504 : PackedForcing.Closed 16 s1504 :=
  checked [] seg1504 valid1504

theorem f1505 : PackedForcing.Closed 16 s1505 :=
  checked [⟨s1504,f1504⟩] seg1505 valid1505

theorem f1506 : PackedForcing.Closed 16 s1506 :=
  checked [⟨s1505,f1505⟩] seg1506 valid1506

theorem f1507 : PackedForcing.Closed 16 s1507 :=
  checked [] seg1507 valid1507

theorem f1508 : PackedForcing.Closed 16 s1508 :=
  checked [⟨s1507,f1507⟩] seg1508 valid1508

theorem f1509 : PackedForcing.Closed 16 s1509 :=
  checked [⟨s1506,f1506⟩,⟨s1508,f1508⟩] seg1509 valid1509

theorem f1510 : PackedForcing.Closed 16 s1510 :=
  checked [⟨s1509,f1509⟩] seg1510 valid1510

theorem f1511 : PackedForcing.Closed 16 s1511 :=
  checked [⟨s1510,f1510⟩] seg1511 valid1511

theorem f1512 : PackedForcing.Closed 16 s1512 :=
  checked [] seg1512 valid1512

theorem f1513 : PackedForcing.Closed 16 s1513 :=
  checked [⟨s1512,f1512⟩] seg1513 valid1513

theorem f1514 : PackedForcing.Closed 16 s1514 :=
  checked [⟨s1513,f1513⟩] seg1514 valid1514

theorem f1515 : PackedForcing.Closed 16 s1515 :=
  checked [⟨s1514,f1514⟩] seg1515 valid1515

theorem f1516 : PackedForcing.Closed 16 s1516 :=
  checked [] seg1516 valid1516

theorem f1517 : PackedForcing.Closed 16 s1517 :=
  checked [] seg1517 valid1517

theorem f1518 : PackedForcing.Closed 16 s1518 :=
  checked [⟨s1516,f1516⟩,⟨s1517,f1517⟩] seg1518 valid1518

theorem f1519 : PackedForcing.Closed 16 s1519 :=
  checked [⟨s1515,f1515⟩,⟨s1518,f1518⟩] seg1519 valid1519

theorem f1520 : PackedForcing.Closed 16 s1520 :=
  checked [⟨s1511,f1511⟩,⟨s1519,f1519⟩] seg1520 valid1520

theorem f1521 : PackedForcing.Closed 16 s1521 :=
  checked [⟨s1520,f1520⟩] seg1521 valid1521

theorem f1522 : PackedForcing.Closed 16 s1522 :=
  checked [] seg1522 valid1522

theorem f1523 : PackedForcing.Closed 16 s1523 :=
  checked [⟨s1522,f1522⟩] seg1523 valid1523

theorem f1524 : PackedForcing.Closed 16 s1524 :=
  checked [⟨s1523,f1523⟩] seg1524 valid1524

theorem f1525 : PackedForcing.Closed 16 s1525 :=
  checked [] seg1525 valid1525

theorem f1526 : PackedForcing.Closed 16 s1526 :=
  checked [⟨s1525,f1525⟩] seg1526 valid1526

theorem f1527 : PackedForcing.Closed 16 s1527 :=
  checked [⟨s1524,f1524⟩,⟨s1526,f1526⟩] seg1527 valid1527

theorem f1528 : PackedForcing.Closed 16 s1528 :=
  checked [⟨s1527,f1527⟩] seg1528 valid1528

theorem f1529 : PackedForcing.Closed 16 s1529 :=
  checked [] seg1529 valid1529

theorem f1530 : PackedForcing.Closed 16 s1530 :=
  checked [] seg1530 valid1530

theorem f1531 : PackedForcing.Closed 16 s1531 :=
  checked [⟨s1529,f1529⟩,⟨s1530,f1530⟩] seg1531 valid1531

theorem f1532 : PackedForcing.Closed 16 s1532 :=
  checked [⟨s1521,f1521⟩,⟨s1528,f1528⟩,⟨s1531,f1531⟩] seg1532 valid1532

theorem f1533 : PackedForcing.Closed 16 s1533 :=
  checked [] seg1533 valid1533

theorem f1534 : PackedForcing.Closed 16 s1534 :=
  checked [⟨s1533,f1533⟩] seg1534 valid1534

theorem f1535 : PackedForcing.Closed 16 s1535 :=
  checked [] seg1535 valid1535

theorem f1536 : PackedForcing.Closed 16 s1536 :=
  checked [] seg1536 valid1536

theorem f1537 : PackedForcing.Closed 16 s1537 :=
  checked [⟨s1536,f1536⟩] seg1537 valid1537

theorem f1538 : PackedForcing.Closed 16 s1538 :=
  checked [⟨s1537,f1537⟩] seg1538 valid1538

theorem f1539 : PackedForcing.Closed 16 s1539 :=
  checked [] seg1539 valid1539

theorem f1540 : PackedForcing.Closed 16 s1540 :=
  checked [⟨s1539,f1539⟩] seg1540 valid1540

theorem f1541 : PackedForcing.Closed 16 s1541 :=
  checked [⟨s1538,f1538⟩,⟨s1535,f1535⟩,⟨s1540,f1540⟩] seg1541 valid1541

theorem f1542 : PackedForcing.Closed 16 s1542 :=
  checked [⟨s1535,f1535⟩,⟨s1541,f1541⟩] seg1542 valid1542

end ErdosGyarfas.Rows.K16
