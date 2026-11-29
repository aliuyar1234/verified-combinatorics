import ErdosGyarfas.Rows.K15Data11
import ErdosGyarfas.Rows.K15Proof10

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f2087 : RowForcing.Closed 15 s2087 :=
  checked [⟨s2086,f2086⟩] seg2087 valid2087

theorem f2088 : RowForcing.Closed 15 s2088 :=
  checked [⟨s2087,f2087⟩] seg2088 valid2088

theorem f2089 : RowForcing.Closed 15 s2089 :=
  checked [] seg2089 valid2089

theorem f2090 : RowForcing.Closed 15 s2090 :=
  checked [⟨s2089,f2089⟩] seg2090 valid2090

theorem f2091 : RowForcing.Closed 15 s2091 :=
  checked [⟨s2088,f2088⟩,⟨s2090,f2090⟩] seg2091 valid2091

theorem f2092 : RowForcing.Closed 15 s2092 :=
  checked [⟨s2085,f2085⟩,⟨s2091,f2091⟩] seg2092 valid2092

theorem f2093 : RowForcing.Closed 15 s2093 :=
  checked [⟨s2092,f2092⟩] seg2093 valid2093

theorem f2094 : RowForcing.Closed 15 s2094 :=
  checked [⟨s2093,f2093⟩] seg2094 valid2094

theorem f2095 : RowForcing.Closed 15 s2095 :=
  checked [⟨s2094,f2094⟩] seg2095 valid2095

theorem f2096 : RowForcing.Closed 15 s2096 :=
  checked [] seg2096 valid2096

theorem f2097 : RowForcing.Closed 15 s2097 :=
  checked [⟨s2095,f2095⟩,⟨s2096,f2096⟩] seg2097 valid2097

theorem f2098 : RowForcing.Closed 15 s2098 :=
  checked [⟨s2084,f2084⟩,⟨s1640,f1640⟩,⟨s2097,f2097⟩] seg2098 valid2098

theorem f2099 : RowForcing.Closed 15 s2099 :=
  checked [⟨s2084,f2084⟩,⟨s1640,f1640⟩,⟨s2098,f2098⟩] seg2099 valid2099

theorem f2100 : RowForcing.Closed 15 s2100 :=
  checked [] seg2100 valid2100

theorem f2101 : RowForcing.Closed 15 s2101 :=
  checked [] seg2101 valid2101

theorem f2102 : RowForcing.Closed 15 s2102 :=
  checked [⟨s2101,f2101⟩] seg2102 valid2102

theorem f2103 : RowForcing.Closed 15 s2103 :=
  checked [⟨s2102,f2102⟩] seg2103 valid2103

theorem f2104 : RowForcing.Closed 15 s2104 :=
  checked [] seg2104 valid2104

theorem f2105 : RowForcing.Closed 15 s2105 :=
  checked [⟨s2104,f2104⟩] seg2105 valid2105

theorem f2106 : RowForcing.Closed 15 s2106 :=
  checked [⟨s2103,f2103⟩,⟨s2105,f2105⟩] seg2106 valid2106

theorem f2107 : RowForcing.Closed 15 s2107 :=
  checked [⟨s2100,f2100⟩,⟨s2106,f2106⟩] seg2107 valid2107

theorem f2108 : RowForcing.Closed 15 s2108 :=
  checked [⟨s2107,f2107⟩] seg2108 valid2108

theorem f2109 : RowForcing.Closed 15 s2109 :=
  checked [⟨s2108,f2108⟩] seg2109 valid2109

theorem f2110 : RowForcing.Closed 15 s2110 :=
  checked [⟨s2109,f2109⟩] seg2110 valid2110

theorem f2111 : RowForcing.Closed 15 s2111 :=
  checked [] seg2111 valid2111

theorem f2112 : RowForcing.Closed 15 s2112 :=
  checked [⟨s2110,f2110⟩,⟨s2111,f2111⟩] seg2112 valid2112

theorem f2113 : RowForcing.Closed 15 s2113 :=
  checked [⟨s1629,f1629⟩,⟨s2099,f2099⟩,⟨s2112,f2112⟩] seg2113 valid2113

theorem f2114 : RowForcing.Closed 15 s2114 :=
  checked [⟨s2113,f2113⟩] seg2114 valid2114

theorem f2115 : RowForcing.Closed 15 s2115 :=
  checked [⟨s2114,f2114⟩] seg2115 valid2115

theorem f2116 : RowForcing.Closed 15 s2116 :=
  checked [] seg2116 valid2116

theorem f2117 : RowForcing.Closed 15 s2117 :=
  checked [⟨s2116,f2116⟩] seg2117 valid2117

theorem f2118 : RowForcing.Closed 15 s2118 :=
  checked [⟨s2117,f2117⟩] seg2118 valid2118

theorem f2119 : RowForcing.Closed 15 s2119 :=
  checked [⟨s2118,f2118⟩] seg2119 valid2119

theorem f2120 : RowForcing.Closed 15 s2120 :=
  checked [] seg2120 valid2120

theorem f2121 : RowForcing.Closed 15 s2121 :=
  checked [⟨s2120,f2120⟩] seg2121 valid2121

theorem f2122 : RowForcing.Closed 15 s2122 :=
  checked [⟨s2119,f2119⟩,⟨s2121,f2121⟩] seg2122 valid2122

theorem f2123 : RowForcing.Closed 15 s2123 :=
  checked [⟨s2055,f2055⟩,⟨s2122,f2122⟩] seg2123 valid2123

theorem f2124 : RowForcing.Closed 15 s2124 :=
  checked [⟨s2055,f2055⟩,⟨s2123,f2123⟩] seg2124 valid2124

theorem f2125 : RowForcing.Closed 15 s2125 :=
  checked [⟨s2124,f2124⟩] seg2125 valid2125

theorem f2126 : RowForcing.Closed 15 s2126 :=
  checked [] seg2126 valid2126

theorem f2127 : RowForcing.Closed 15 s2127 :=
  checked [⟨s2126,f2126⟩] seg2127 valid2127

theorem f2128 : RowForcing.Closed 15 s2128 :=
  checked [⟨s2127,f2127⟩] seg2128 valid2128

theorem f2129 : RowForcing.Closed 15 s2129 :=
  checked [⟨s2128,f2128⟩] seg2129 valid2129

theorem f2130 : RowForcing.Closed 15 s2130 :=
  checked [⟨s2129,f2129⟩] seg2130 valid2130

theorem f2131 : RowForcing.Closed 15 s2131 :=
  checked [⟨s2130,f2130⟩] seg2131 valid2131

theorem f2132 : RowForcing.Closed 15 s2132 :=
  checked [⟨s2131,f2131⟩] seg2132 valid2132

theorem f2133 : RowForcing.Closed 15 s2133 :=
  checked [⟨s2132,f2132⟩] seg2133 valid2133

theorem f2134 : RowForcing.Closed 15 s2134 :=
  checked [⟨s2133,f2133⟩] seg2134 valid2134

theorem f2135 : RowForcing.Closed 15 s2135 :=
  checked [] seg2135 valid2135

theorem f2136 : RowForcing.Closed 15 s2136 :=
  checked [⟨s2135,f2135⟩] seg2136 valid2136

theorem f2137 : RowForcing.Closed 15 s2137 :=
  checked [⟨s2136,f2136⟩] seg2137 valid2137

theorem f2138 : RowForcing.Closed 15 s2138 :=
  checked [⟨s2137,f2137⟩] seg2138 valid2138

theorem f2139 : RowForcing.Closed 15 s2139 :=
  checked [⟨s2138,f2138⟩] seg2139 valid2139

theorem f2140 : RowForcing.Closed 15 s2140 :=
  checked [⟨s2139,f2139⟩] seg2140 valid2140

theorem f2141 : RowForcing.Closed 15 s2141 :=
  checked [⟨s2140,f2140⟩] seg2141 valid2141

theorem f2142 : RowForcing.Closed 15 s2142 :=
  checked [⟨s2134,f2134⟩,⟨s2141,f2141⟩] seg2142 valid2142

theorem f2143 : RowForcing.Closed 15 s2143 :=
  checked [⟨s2125,f2125⟩,⟨s2142,f2142⟩] seg2143 valid2143

theorem f2144 : RowForcing.Closed 15 s2144 :=
  checked [⟨s2115,f2115⟩,⟨s2143,f2143⟩] seg2144 valid2144

theorem f2145 : RowForcing.Closed 15 s2145 :=
  checked [⟨s2144,f2144⟩] seg2145 valid2145

theorem f2146 : RowForcing.Closed 15 s2146 :=
  checked [⟨s2145,f2145⟩] seg2146 valid2146

theorem f2147 : RowForcing.Closed 15 s2147 :=
  checked [⟨s2144,f2144⟩] seg2147 valid2147

theorem f2148 : RowForcing.Closed 15 s2148 :=
  checked [⟨s2146,f2146⟩,⟨s2147,f2147⟩] seg2148 valid2148

theorem f2149 : RowForcing.Closed 15 s2149 :=
  checked [⟨s2055,f2055⟩,⟨s2148,f2148⟩] seg2149 valid2149

theorem f2150 : RowForcing.Closed 15 s2150 :=
  checked [⟨s2055,f2055⟩,⟨s2149,f2149⟩] seg2150 valid2150

theorem f2151 : RowForcing.Closed 15 s2151 :=
  checked [⟨s2150,f2150⟩] seg2151 valid2151

theorem f2152 : RowForcing.Closed 15 s2152 :=
  checked [] seg2152 valid2152

theorem f2153 : RowForcing.Closed 15 s2153 :=
  checked [⟨s2152,f2152⟩] seg2153 valid2153

theorem f2154 : RowForcing.Closed 15 s2154 :=
  checked [⟨s2153,f2153⟩] seg2154 valid2154

theorem f2155 : RowForcing.Closed 15 s2155 :=
  checked [⟨s2154,f2154⟩] seg2155 valid2155

theorem f2156 : RowForcing.Closed 15 s2156 :=
  checked [⟨s2155,f2155⟩] seg2156 valid2156

theorem f2157 : RowForcing.Closed 15 s2157 :=
  checked [⟨s2156,f2156⟩] seg2157 valid2157

theorem f2158 : RowForcing.Closed 15 s2158 :=
  checked [⟨s2157,f2157⟩] seg2158 valid2158

theorem f2159 : RowForcing.Closed 15 s2159 :=
  checked [⟨s2158,f2158⟩] seg2159 valid2159

theorem f2160 : RowForcing.Closed 15 s2160 :=
  checked [⟨s2159,f2159⟩] seg2160 valid2160

theorem f2161 : RowForcing.Closed 15 s2161 :=
  checked [] seg2161 valid2161

theorem f2162 : RowForcing.Closed 15 s2162 :=
  checked [⟨s2161,f2161⟩] seg2162 valid2162

theorem f2163 : RowForcing.Closed 15 s2163 :=
  checked [⟨s2162,f2162⟩] seg2163 valid2163

theorem f2164 : RowForcing.Closed 15 s2164 :=
  checked [⟨s2163,f2163⟩] seg2164 valid2164

theorem f2165 : RowForcing.Closed 15 s2165 :=
  checked [⟨s2164,f2164⟩] seg2165 valid2165

theorem f2166 : RowForcing.Closed 15 s2166 :=
  checked [⟨s2165,f2165⟩] seg2166 valid2166

theorem f2167 : RowForcing.Closed 15 s2167 :=
  checked [⟨s2166,f2166⟩] seg2167 valid2167

theorem f2168 : RowForcing.Closed 15 s2168 :=
  checked [⟨s2160,f2160⟩,⟨s2167,f2167⟩] seg2168 valid2168

theorem f2169 : RowForcing.Closed 15 s2169 :=
  checked [⟨s2151,f2151⟩,⟨s2168,f2168⟩] seg2169 valid2169

theorem f2170 : RowForcing.Closed 15 s2170 :=
  checked [⟨s2115,f2115⟩,⟨s2144,f2144⟩,⟨s2169,f2169⟩] seg2170 valid2170

theorem f2171 : RowForcing.Closed 15 s2171 :=
  checked [⟨s2170,f2170⟩] seg2171 valid2171

theorem f2172 : RowForcing.Closed 15 s2172 :=
  checked [] seg2172 valid2172

theorem f2173 : RowForcing.Closed 15 s2173 :=
  checked [] seg2173 valid2173

theorem f2174 : RowForcing.Closed 15 s2174 :=
  checked [⟨s2173,f2173⟩] seg2174 valid2174

theorem f2175 : RowForcing.Closed 15 s2175 :=
  checked [⟨s2174,f2174⟩] seg2175 valid2175

theorem f2176 : RowForcing.Closed 15 s2176 :=
  checked [] seg2176 valid2176

theorem f2177 : RowForcing.Closed 15 s2177 :=
  checked [⟨s2176,f2176⟩] seg2177 valid2177

theorem f2178 : RowForcing.Closed 15 s2178 :=
  checked [⟨s2175,f2175⟩,⟨s2177,f2177⟩] seg2178 valid2178

theorem f2179 : RowForcing.Closed 15 s2179 :=
  checked [⟨s2172,f2172⟩,⟨s2178,f2178⟩] seg2179 valid2179

theorem f2180 : RowForcing.Closed 15 s2180 :=
  checked [⟨s2179,f2179⟩] seg2180 valid2180

theorem f2181 : RowForcing.Closed 15 s2181 :=
  checked [⟨s2180,f2180⟩] seg2181 valid2181

theorem f2182 : RowForcing.Closed 15 s2182 :=
  checked [⟨s2181,f2181⟩] seg2182 valid2182

theorem f2183 : RowForcing.Closed 15 s2183 :=
  checked [] seg2183 valid2183

theorem f2184 : RowForcing.Closed 15 s2184 :=
  checked [⟨s2182,f2182⟩,⟨s2183,f2183⟩] seg2184 valid2184

theorem f2185 : RowForcing.Closed 15 s2185 :=
  checked [⟨s2115,f2115⟩,⟨s2184,f2184⟩] seg2185 valid2185

theorem f2186 : RowForcing.Closed 15 s2186 :=
  checked [] seg2186 valid2186

theorem f2187 : RowForcing.Closed 15 s2187 :=
  checked [⟨s2185,f2185⟩] seg2187 valid2187

theorem f2188 : RowForcing.Closed 15 s2188 :=
  checked [⟨s2187,f2187⟩] seg2188 valid2188

theorem f2189 : RowForcing.Closed 15 s2189 :=
  checked [⟨s2185,f2185⟩] seg2189 valid2189

theorem f2190 : RowForcing.Closed 15 s2190 :=
  checked [⟨s2188,f2188⟩,⟨s2189,f2189⟩] seg2190 valid2190

theorem f2191 : RowForcing.Closed 15 s2191 :=
  checked [⟨s2186,f2186⟩,⟨s2190,f2190⟩] seg2191 valid2191

theorem f2192 : RowForcing.Closed 15 s2192 :=
  checked [⟨s2191,f2191⟩] seg2192 valid2192

theorem f2193 : RowForcing.Closed 15 s2193 :=
  checked [⟨s2192,f2192⟩] seg2193 valid2193

theorem f2194 : RowForcing.Closed 15 s2194 :=
  checked [⟨s2193,f2193⟩] seg2194 valid2194

theorem f2195 : RowForcing.Closed 15 s2195 :=
  checked [⟨s2185,f2185⟩] seg2195 valid2195

theorem f2196 : RowForcing.Closed 15 s2196 :=
  checked [⟨s2194,f2194⟩,⟨s2195,f2195⟩] seg2196 valid2196

theorem f2197 : RowForcing.Closed 15 s2197 :=
  checked [⟨s2115,f2115⟩,⟨s2185,f2185⟩,⟨s2196,f2196⟩] seg2197 valid2197

theorem f2198 : RowForcing.Closed 15 s2198 :=
  checked [⟨s2171,f2171⟩,⟨s1640,f1640⟩,⟨s2197,f2197⟩] seg2198 valid2198

theorem f2199 : RowForcing.Closed 15 s2199 :=
  checked [⟨s2171,f2171⟩,⟨s1640,f1640⟩,⟨s2198,f2198⟩] seg2199 valid2199

theorem f2200 : RowForcing.Closed 15 s2200 :=
  checked [] seg2200 valid2200

theorem f2201 : RowForcing.Closed 15 s2201 :=
  checked [⟨s2200,f2200⟩] seg2201 valid2201

theorem f2202 : RowForcing.Closed 15 s2202 :=
  checked [⟨s2201,f2201⟩] seg2202 valid2202

theorem f2203 : RowForcing.Closed 15 s2203 :=
  checked [⟨s2202,f2202⟩] seg2203 valid2203

theorem f2204 : RowForcing.Closed 15 s2204 :=
  checked [⟨s2203,f2203⟩] seg2204 valid2204

theorem f2205 : RowForcing.Closed 15 s2205 :=
  checked [⟨s2204,f2204⟩] seg2205 valid2205

theorem f2206 : RowForcing.Closed 15 s2206 :=
  checked [⟨s2205,f2205⟩] seg2206 valid2206

theorem f2207 : RowForcing.Closed 15 s2207 :=
  checked [⟨s2206,f2206⟩] seg2207 valid2207

theorem f2208 : RowForcing.Closed 15 s2208 :=
  checked [⟨s2055,f2055⟩,⟨s2115,f2115⟩,⟨s2207,f2207⟩] seg2208 valid2208

theorem f2209 : RowForcing.Closed 15 s2209 :=
  checked [⟨s2208,f2208⟩] seg2209 valid2209

theorem f2210 : RowForcing.Closed 15 s2210 :=
  checked [] seg2210 valid2210

theorem f2211 : RowForcing.Closed 15 s2211 :=
  checked [⟨s2210,f2210⟩] seg2211 valid2211

theorem f2212 : RowForcing.Closed 15 s2212 :=
  checked [⟨s2211,f2211⟩] seg2212 valid2212

theorem f2213 : RowForcing.Closed 15 s2213 :=
  checked [⟨s2212,f2212⟩] seg2213 valid2213

theorem f2214 : RowForcing.Closed 15 s2214 :=
  checked [⟨s2213,f2213⟩] seg2214 valid2214

theorem f2215 : RowForcing.Closed 15 s2215 :=
  checked [⟨s2214,f2214⟩] seg2215 valid2215

theorem f2216 : RowForcing.Closed 15 s2216 :=
  checked [⟨s2215,f2215⟩] seg2216 valid2216

theorem f2217 : RowForcing.Closed 15 s2217 :=
  checked [⟨s2209,f2209⟩,⟨s2216,f2216⟩] seg2217 valid2217

theorem f2218 : RowForcing.Closed 15 s2218 :=
  checked [⟨s2209,f2209⟩,⟨s2217,f2217⟩] seg2218 valid2218

theorem f2219 : RowForcing.Closed 15 s2219 :=
  checked [⟨s2209,f2209⟩,⟨s2218,f2218⟩] seg2219 valid2219

theorem f2220 : RowForcing.Closed 15 s2220 :=
  checked [⟨s2209,f2209⟩,⟨s2219,f2219⟩] seg2220 valid2220

theorem f2221 : RowForcing.Closed 15 s2221 :=
  checked [] seg2221 valid2221

theorem f2222 : RowForcing.Closed 15 s2222 :=
  checked [⟨s2220,f2220⟩] seg2222 valid2222

theorem f2223 : RowForcing.Closed 15 s2223 :=
  checked [⟨s2222,f2222⟩] seg2223 valid2223

theorem f2224 : RowForcing.Closed 15 s2224 :=
  checked [⟨s2220,f2220⟩] seg2224 valid2224

end ErdosGyarfas.Rows.K15
