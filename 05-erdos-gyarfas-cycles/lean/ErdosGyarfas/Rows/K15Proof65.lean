import ErdosGyarfas.Rows.K15Data65
import ErdosGyarfas.Rows.K15Proof64

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f14212 : RowForcing.Closed 15 s14212 :=
  checked [⟨s14211,f14211⟩] seg14212 valid14212

theorem f14213 : RowForcing.Closed 15 s14213 :=
  checked [⟨s14210,f14210⟩,⟨s14212,f14212⟩] seg14213 valid14213

theorem f14214 : RowForcing.Closed 15 s14214 :=
  checked [⟨s14207,f14207⟩,⟨s14213,f14213⟩] seg14214 valid14214

theorem f14215 : RowForcing.Closed 15 s14215 :=
  checked [⟨s14207,f14207⟩,⟨s14214,f14214⟩] seg14215 valid14215

theorem f14216 : RowForcing.Closed 15 s14216 :=
  checked [⟨s14207,f14207⟩,⟨s14215,f14215⟩] seg14216 valid14216

theorem f14217 : RowForcing.Closed 15 s14217 :=
  checked [⟨s14216,f14216⟩] seg14217 valid14217

theorem f14218 : RowForcing.Closed 15 s14218 :=
  checked [⟨s14217,f14217⟩] seg14218 valid14218

theorem f14219 : RowForcing.Closed 15 s14219 :=
  checked [⟨s14218,f14218⟩] seg14219 valid14219

theorem f14220 : RowForcing.Closed 15 s14220 :=
  checked [⟨s14218,f14218⟩,⟨s14219,f14219⟩] seg14220 valid14220

theorem f14221 : RowForcing.Closed 15 s14221 :=
  checked [] seg14221 valid14221

theorem f14222 : RowForcing.Closed 15 s14222 :=
  checked [⟨s14221,f14221⟩] seg14222 valid14222

theorem f14223 : RowForcing.Closed 15 s14223 :=
  checked [] seg14223 valid14223

theorem f14224 : RowForcing.Closed 15 s14224 :=
  checked [⟨s14223,f14223⟩] seg14224 valid14224

theorem f14225 : RowForcing.Closed 15 s14225 :=
  checked [⟨s14224,f14224⟩] seg14225 valid14225

theorem f14226 : RowForcing.Closed 15 s14226 :=
  checked [] seg14226 valid14226

theorem f14227 : RowForcing.Closed 15 s14227 :=
  checked [⟨s14226,f14226⟩] seg14227 valid14227

theorem f14228 : RowForcing.Closed 15 s14228 :=
  checked [⟨s7156,f7156⟩,⟨s14227,f14227⟩] seg14228 valid14228

theorem f14229 : RowForcing.Closed 15 s14229 :=
  checked [⟨s14225,f14225⟩,⟨s14228,f14228⟩] seg14229 valid14229

theorem f14230 : RowForcing.Closed 15 s14230 :=
  checked [⟨s14229,f14229⟩] seg14230 valid14230

theorem f14231 : RowForcing.Closed 15 s14231 :=
  checked [] seg14231 valid14231

theorem f14232 : RowForcing.Closed 15 s14232 :=
  checked [⟨s14231,f14231⟩] seg14232 valid14232

theorem f14233 : RowForcing.Closed 15 s14233 :=
  checked [⟨s14232,f14232⟩] seg14233 valid14233

theorem f14234 : RowForcing.Closed 15 s14234 :=
  checked [] seg14234 valid14234

theorem f14235 : RowForcing.Closed 15 s14235 :=
  checked [⟨s14234,f14234⟩] seg14235 valid14235

theorem f14236 : RowForcing.Closed 15 s14236 :=
  checked [⟨s14233,f14233⟩,⟨s14235,f14235⟩] seg14236 valid14236

theorem f14237 : RowForcing.Closed 15 s14237 :=
  checked [⟨s14236,f14236⟩] seg14237 valid14237

theorem f14238 : RowForcing.Closed 15 s14238 :=
  checked [⟨s14237,f14237⟩] seg14238 valid14238

theorem f14239 : RowForcing.Closed 15 s14239 :=
  checked [⟨s14238,f14238⟩] seg14239 valid14239

theorem f14240 : RowForcing.Closed 15 s14240 :=
  checked [⟨s14239,f14239⟩] seg14240 valid14240

theorem f14241 : RowForcing.Closed 15 s14241 :=
  checked [⟨s10465,f10465⟩,⟨s10466,f10466⟩,⟨s14239,f14239⟩,⟨s14240,f14240⟩] seg14241 valid14241

theorem f14242 : RowForcing.Closed 15 s14242 :=
  checked [⟨s14230,f14230⟩,⟨s14241,f14241⟩] seg14242 valid14242

theorem f14243 : RowForcing.Closed 15 s14243 :=
  checked [⟨s14225,f14225⟩,⟨s14242,f14242⟩] seg14243 valid14243

theorem f14244 : RowForcing.Closed 15 s14244 :=
  checked [⟨s13764,f13764⟩] seg14244 valid14244

theorem f14245 : RowForcing.Closed 15 s14245 :=
  checked [⟨s14244,f14244⟩,⟨s13764,f13764⟩] seg14245 valid14245

theorem f14246 : RowForcing.Closed 15 s14246 :=
  checked [⟨s12842,f12842⟩,⟨s14245,f14245⟩] seg14246 valid14246

theorem f14247 : RowForcing.Closed 15 s14247 :=
  checked [⟨s14220,f14220⟩,⟨s13195,f13195⟩,⟨s14222,f14222⟩,⟨s14243,f14243⟩,⟨s14246,f14246⟩] seg14247 valid14247

theorem f14248 : RowForcing.Closed 15 s14248 :=
  checked [⟨s14191,f14191⟩,⟨s14196,f14196⟩,⟨s14198,f14198⟩,⟨s14247,f14247⟩] seg14248 valid14248

theorem f14249 : RowForcing.Closed 15 s14249 :=
  checked [] seg14249 valid14249

theorem f14250 : RowForcing.Closed 15 s14250 :=
  checked [] seg14250 valid14250

theorem f14251 : RowForcing.Closed 15 s14251 :=
  checked [⟨s14250,f14250⟩] seg14251 valid14251

theorem f14252 : RowForcing.Closed 15 s14252 :=
  checked [⟨s14249,f14249⟩,⟨s6690,f6690⟩,⟨s14251,f14251⟩] seg14252 valid14252

theorem f14253 : RowForcing.Closed 15 s14253 :=
  checked [⟨s10465,f10465⟩,⟨s14252,f14252⟩] seg14253 valid14253

theorem f14254 : RowForcing.Closed 15 s14254 :=
  checked [⟨s14253,f14253⟩] seg14254 valid14254

theorem f14255 : RowForcing.Closed 15 s14255 :=
  checked [] seg14255 valid14255

theorem f14256 : RowForcing.Closed 15 s14256 :=
  checked [⟨s14255,f14255⟩] seg14256 valid14256

theorem f14257 : RowForcing.Closed 15 s14257 :=
  checked [⟨s14254,f14254⟩,⟨s14256,f14256⟩] seg14257 valid14257

theorem f14258 : RowForcing.Closed 15 s14258 :=
  checked [⟨s14248,f14248⟩,⟨s14257,f14257⟩,⟨s12842,f12842⟩] seg14258 valid14258

theorem f14259 : RowForcing.Closed 15 s14259 :=
  checked [] seg14259 valid14259

theorem f14260 : RowForcing.Closed 15 s14260 :=
  checked [⟨s14248,f14248⟩,⟨s14259,f14259⟩] seg14260 valid14260

theorem f14261 : RowForcing.Closed 15 s14261 :=
  checked [⟨s12842,f12842⟩,⟨s14260,f14260⟩] seg14261 valid14261

theorem f14262 : RowForcing.Closed 15 s14262 :=
  checked [⟨s14248,f14248⟩,⟨s14257,f14257⟩,⟨s14261,f14261⟩] seg14262 valid14262

theorem f14263 : RowForcing.Closed 15 s14263 :=
  checked [⟨s14153,f14153⟩,⟨s14248,f14248⟩] seg14263 valid14263

theorem f14264 : RowForcing.Closed 15 s14264 :=
  checked [⟨s14263,f14263⟩] seg14264 valid14264

theorem f14265 : RowForcing.Closed 15 s14265 :=
  checked [⟨s14153,f14153⟩,⟨s14248,f14248⟩] seg14265 valid14265

theorem f14266 : RowForcing.Closed 15 s14266 :=
  checked [⟨s14264,f14264⟩,⟨s14265,f14265⟩] seg14266 valid14266

theorem f14267 : RowForcing.Closed 15 s14267 :=
  checked [⟨s14266,f14266⟩] seg14267 valid14267

theorem f14268 : RowForcing.Closed 15 s14268 :=
  checked [⟨s14267,f14267⟩] seg14268 valid14268

theorem f14269 : RowForcing.Closed 15 s14269 :=
  checked [⟨s6690,f6690⟩,⟨s13281,f13281⟩,⟨s14268,f14268⟩,⟨s13764,f13764⟩] seg14269 valid14269

theorem f14270 : RowForcing.Closed 15 s14270 :=
  checked [⟨s14153,f14153⟩,⟨s14248,f14248⟩] seg14270 valid14270

theorem f14271 : RowForcing.Closed 15 s14271 :=
  checked [⟨s14270,f14270⟩] seg14271 valid14271

theorem f14272 : RowForcing.Closed 15 s14272 :=
  checked [⟨s10776,f10776⟩] seg14272 valid14272

theorem f14273 : RowForcing.Closed 15 s14273 :=
  checked [⟨s14257,f14257⟩,⟨s14153,f14153⟩,⟨s10465,f10465⟩,⟨s14248,f14248⟩,⟨s13195,f13195⟩] seg14273 valid14273

theorem f14274 : RowForcing.Closed 15 s14274 :=
  checked [⟨s14272,f14272⟩,⟨s14271,f14271⟩,⟨s14273,f14273⟩] seg14274 valid14274

theorem f14275 : RowForcing.Closed 15 s14275 :=
  checked [⟨s14248,f14248⟩,⟨s14268,f14268⟩,⟨s14269,f14269⟩,⟨s10465,f10465⟩,⟨s14271,f14271⟩,⟨s14274,f14274⟩] seg14275 valid14275

theorem f14276 : RowForcing.Closed 15 s14276 :=
  checked [⟨s14248,f14248⟩,⟨s14269,f14269⟩,⟨s14268,f14268⟩,⟨s14271,f14271⟩,⟨s14275,f14275⟩] seg14276 valid14276

theorem f14277 : RowForcing.Closed 15 s14277 :=
  checked [⟨s14248,f14248⟩,⟨s14269,f14269⟩,⟨s14268,f14268⟩,⟨s14276,f14276⟩] seg14277 valid14277

theorem f14278 : RowForcing.Closed 15 s14278 :=
  checked [⟨s14248,f14248⟩,⟨s6690,f6690⟩,⟨s13281,f13281⟩,⟨s14268,f14268⟩,⟨s14269,f14269⟩,⟨s10465,f10465⟩,⟨s14277,f14277⟩] seg14278 valid14278

theorem f14279 : RowForcing.Closed 15 s14279 :=
  checked [⟨s5008,f5008⟩,⟨s14190,f14190⟩,⟨s12787,f12787⟩,⟨s14248,f14248⟩,⟨s14257,f14257⟩,⟨s14258,f14258⟩,⟨s14262,f14262⟩,⟨s10465,f10465⟩,⟨s14278,f14278⟩] seg14279 valid14279

theorem f14280 : RowForcing.Closed 15 s14280 :=
  checked [⟨s14257,f14257⟩,⟨s14157,f14157⟩,⟨s14190,f14190⟩,⟨s12787,f12787⟩,⟨s14248,f14248⟩,⟨s14258,f14258⟩,⟨s14262,f14262⟩,⟨s10465,f10465⟩,⟨s14279,f14279⟩] seg14280 valid14280

theorem f14281 : RowForcing.Closed 15 s14281 :=
  checked [] seg14281 valid14281

theorem f14282 : RowForcing.Closed 15 s14282 :=
  checked [] seg14282 valid14282

theorem f14283 : RowForcing.Closed 15 s14283 :=
  checked [⟨s14282,f14282⟩] seg14283 valid14283

theorem f14284 : RowForcing.Closed 15 s14284 :=
  checked [⟨s14283,f14283⟩] seg14284 valid14284

theorem f14285 : RowForcing.Closed 15 s14285 :=
  checked [] seg14285 valid14285

theorem f14286 : RowForcing.Closed 15 s14286 :=
  checked [⟨s14285,f14285⟩] seg14286 valid14286

theorem f14287 : RowForcing.Closed 15 s14287 :=
  checked [⟨s14286,f14286⟩] seg14287 valid14287

theorem f14288 : RowForcing.Closed 15 s14288 :=
  checked [⟨s8353,f8353⟩] seg14288 valid14288

theorem f14289 : RowForcing.Closed 15 s14289 :=
  checked [⟨s8353,f8353⟩,⟨s14288,f14288⟩] seg14289 valid14289

theorem f14290 : RowForcing.Closed 15 s14290 :=
  checked [⟨s14287,f14287⟩,⟨s14289,f14289⟩] seg14290 valid14290

theorem f14291 : RowForcing.Closed 15 s14291 :=
  checked [⟨s14284,f14284⟩,⟨s14290,f14290⟩] seg14291 valid14291

theorem f14292 : RowForcing.Closed 15 s14292 :=
  checked [⟨s14291,f14291⟩] seg14292 valid14292

theorem f14293 : RowForcing.Closed 15 s14293 :=
  checked [⟨s14292,f14292⟩] seg14293 valid14293

theorem f14294 : RowForcing.Closed 15 s14294 :=
  checked [] seg14294 valid14294

theorem f14295 : RowForcing.Closed 15 s14295 :=
  checked [⟨s14294,f14294⟩] seg14295 valid14295

theorem f14296 : RowForcing.Closed 15 s14296 :=
  checked [⟨s14295,f14295⟩] seg14296 valid14296

theorem f14297 : RowForcing.Closed 15 s14297 :=
  checked [] seg14297 valid14297

theorem f14298 : RowForcing.Closed 15 s14298 :=
  checked [⟨s14297,f14297⟩] seg14298 valid14298

theorem f14299 : RowForcing.Closed 15 s14299 :=
  checked [⟨s14298,f14298⟩] seg14299 valid14299

theorem f14300 : RowForcing.Closed 15 s14300 :=
  checked [] seg14300 valid14300

theorem f14301 : RowForcing.Closed 15 s14301 :=
  checked [⟨s14300,f14300⟩] seg14301 valid14301

theorem f14302 : RowForcing.Closed 15 s14302 :=
  checked [⟨s14299,f14299⟩,⟨s14301,f14301⟩] seg14302 valid14302

theorem f14303 : RowForcing.Closed 15 s14303 :=
  checked [⟨s14296,f14296⟩,⟨s14302,f14302⟩] seg14303 valid14303

theorem f14304 : RowForcing.Closed 15 s14304 :=
  checked [⟨s14296,f14296⟩,⟨s14303,f14303⟩] seg14304 valid14304

theorem f14305 : RowForcing.Closed 15 s14305 :=
  checked [⟨s14296,f14296⟩,⟨s14304,f14304⟩] seg14305 valid14305

theorem f14306 : RowForcing.Closed 15 s14306 :=
  checked [⟨s14296,f14296⟩,⟨s14305,f14305⟩] seg14306 valid14306

theorem f14307 : RowForcing.Closed 15 s14307 :=
  checked [⟨s14306,f14306⟩] seg14307 valid14307

theorem f14308 : RowForcing.Closed 15 s14308 :=
  checked [⟨s14307,f14307⟩] seg14308 valid14308

theorem f14309 : RowForcing.Closed 15 s14309 :=
  checked [] seg14309 valid14309

theorem f14310 : RowForcing.Closed 15 s14310 :=
  checked [⟨s14309,f14309⟩] seg14310 valid14310

theorem f14311 : RowForcing.Closed 15 s14311 :=
  checked [⟨s6791,f6791⟩,⟨s14310,f14310⟩] seg14311 valid14311

theorem f14312 : RowForcing.Closed 15 s14312 :=
  checked [⟨s14311,f14311⟩] seg14312 valid14312

theorem f14313 : RowForcing.Closed 15 s14313 :=
  checked [⟨s14308,f14308⟩,⟨s14312,f14312⟩] seg14313 valid14313

theorem f14314 : RowForcing.Closed 15 s14314 :=
  checked [] seg14314 valid14314

theorem f14315 : RowForcing.Closed 15 s14315 :=
  checked [⟨s14314,f14314⟩] seg14315 valid14315

theorem f14316 : RowForcing.Closed 15 s14316 :=
  checked [⟨s6791,f6791⟩,⟨s14315,f14315⟩] seg14316 valid14316

theorem f14317 : RowForcing.Closed 15 s14317 :=
  checked [⟨s14316,f14316⟩] seg14317 valid14317

theorem f14318 : RowForcing.Closed 15 s14318 :=
  checked [⟨s13714,f13714⟩,⟨s14313,f14313⟩,⟨s14317,f14317⟩] seg14318 valid14318

theorem f14319 : RowForcing.Closed 15 s14319 :=
  checked [⟨s14293,f14293⟩,⟨s14313,f14313⟩,⟨s14318,f14318⟩] seg14319 valid14319

theorem f14320 : RowForcing.Closed 15 s14320 :=
  checked [⟨s14293,f14293⟩,⟨s14319,f14319⟩] seg14320 valid14320

theorem f14321 : RowForcing.Closed 15 s14321 :=
  checked [⟨s14281,f14281⟩,⟨s14320,f14320⟩] seg14321 valid14321

theorem f14322 : RowForcing.Closed 15 s14322 :=
  checked [] seg14322 valid14322

theorem f14323 : RowForcing.Closed 15 s14323 :=
  checked [⟨s14322,f14322⟩] seg14323 valid14323

theorem f14324 : RowForcing.Closed 15 s14324 :=
  checked [⟨s14323,f14323⟩] seg14324 valid14324

theorem f14325 : RowForcing.Closed 15 s14325 :=
  checked [] seg14325 valid14325

theorem f14326 : RowForcing.Closed 15 s14326 :=
  checked [⟨s5252,f5252⟩,⟨s14325,f14325⟩] seg14326 valid14326

theorem f14327 : RowForcing.Closed 15 s14327 :=
  checked [⟨s14324,f14324⟩,⟨s14326,f14326⟩] seg14327 valid14327

theorem f14328 : RowForcing.Closed 15 s14328 :=
  checked [⟨s4415,f4415⟩,⟨s14327,f14327⟩] seg14328 valid14328

theorem f14329 : RowForcing.Closed 15 s14329 :=
  checked [⟨s14328,f14328⟩] seg14329 valid14329

theorem f14330 : RowForcing.Closed 15 s14330 :=
  checked [⟨s14143,f14143⟩,⟨s13281,f13281⟩] seg14330 valid14330

theorem f14331 : RowForcing.Closed 15 s14331 :=
  checked [] seg14331 valid14331

theorem f14332 : RowForcing.Closed 15 s14332 :=
  checked [⟨s14331,f14331⟩] seg14332 valid14332

theorem f14333 : RowForcing.Closed 15 s14333 :=
  checked [⟨s14332,f14332⟩] seg14333 valid14333

theorem f14334 : RowForcing.Closed 15 s14334 :=
  checked [] seg14334 valid14334

theorem f14335 : RowForcing.Closed 15 s14335 :=
  checked [⟨s14334,f14334⟩] seg14335 valid14335

theorem f14336 : RowForcing.Closed 15 s14336 :=
  checked [⟨s14333,f14333⟩,⟨s14335,f14335⟩] seg14336 valid14336

theorem f14337 : RowForcing.Closed 15 s14337 :=
  checked [⟨s14336,f14336⟩] seg14337 valid14337

theorem f14338 : RowForcing.Closed 15 s14338 :=
  checked [⟨s14337,f14337⟩] seg14338 valid14338

theorem f14339 : RowForcing.Closed 15 s14339 :=
  checked [⟨s14338,f14338⟩] seg14339 valid14339

theorem f14340 : RowForcing.Closed 15 s14340 :=
  checked [] seg14340 valid14340

theorem f14341 : RowForcing.Closed 15 s14341 :=
  checked [⟨s14340,f14340⟩] seg14341 valid14341

theorem f14342 : RowForcing.Closed 15 s14342 :=
  checked [⟨s14341,f14341⟩] seg14342 valid14342

theorem f14343 : RowForcing.Closed 15 s14343 :=
  checked [] seg14343 valid14343

theorem f14344 : RowForcing.Closed 15 s14344 :=
  checked [⟨s14343,f14343⟩] seg14344 valid14344

theorem f14345 : RowForcing.Closed 15 s14345 :=
  checked [⟨s14342,f14342⟩,⟨s14344,f14344⟩] seg14345 valid14345

theorem f14346 : RowForcing.Closed 15 s14346 :=
  checked [⟨s14339,f14339⟩,⟨s14345,f14345⟩] seg14346 valid14346

theorem f14347 : RowForcing.Closed 15 s14347 :=
  checked [⟨s14339,f14339⟩,⟨s14346,f14346⟩] seg14347 valid14347

theorem f14348 : RowForcing.Closed 15 s14348 :=
  checked [⟨s14339,f14339⟩,⟨s14347,f14347⟩] seg14348 valid14348

theorem f14349 : RowForcing.Closed 15 s14349 :=
  checked [⟨s14348,f14348⟩] seg14349 valid14349

theorem f14350 : RowForcing.Closed 15 s14350 :=
  checked [⟨s14330,f14330⟩,⟨s12470,f12470⟩,⟨s14349,f14349⟩] seg14350 valid14350

theorem f14351 : RowForcing.Closed 15 s14351 :=
  checked [⟨s14350,f14350⟩] seg14351 valid14351

theorem f14352 : RowForcing.Closed 15 s14352 :=
  checked [⟨s14330,f14330⟩,⟨s12470,f12470⟩,⟨s14350,f14350⟩,⟨s14351,f14351⟩] seg14352 valid14352

theorem f14353 : RowForcing.Closed 15 s14353 :=
  checked [⟨s5252,f5252⟩,⟨s14329,f14329⟩,⟨s12787,f12787⟩,⟨s14352,f14352⟩] seg14353 valid14353

theorem f14354 : RowForcing.Closed 15 s14354 :=
  checked [⟨s14321,f14321⟩,⟨s14353,f14353⟩] seg14354 valid14354

theorem f14355 : RowForcing.Closed 15 s14355 :=
  checked [⟨s10392,f10392⟩,⟨s14354,f14354⟩,⟨s13165,f13165⟩] seg14355 valid14355

theorem f14356 : RowForcing.Closed 15 s14356 :=
  checked [⟨s10344,f10344⟩,⟨s14109,f14109⟩,⟨s14125,f14125⟩,⟨s14143,f14143⟩,⟨s14153,f14153⟩,⟨s14157,f14157⟩,⟨s14190,f14190⟩,⟨s12787,f12787⟩,⟨s14248,f14248⟩,⟨s10465,f10465⟩,⟨s14280,f14280⟩,⟨s3953,f3953⟩,⟨s12258,f12258⟩,⟨s10466,f10466⟩,⟨s14355,f14355⟩,⟨s10469,f10469⟩,⟨s5322,f5322⟩,⟨s13764,f13764⟩] seg14356 valid14356

theorem f14357 : RowForcing.Closed 15 s14357 :=
  checked [] seg14357 valid14357

theorem f14358 : RowForcing.Closed 15 s14358 :=
  checked [] seg14358 valid14358

theorem f14359 : RowForcing.Closed 15 s14359 :=
  checked [⟨s14358,f14358⟩] seg14359 valid14359

theorem f14360 : RowForcing.Closed 15 s14360 :=
  checked [⟨s14359,f14359⟩] seg14360 valid14360

theorem f14361 : RowForcing.Closed 15 s14361 :=
  checked [] seg14361 valid14361

theorem f14362 : RowForcing.Closed 15 s14362 :=
  checked [⟨s13606,f13606⟩,⟨s14361,f14361⟩] seg14362 valid14362

theorem f14363 : RowForcing.Closed 15 s14363 :=
  checked [⟨s10392,f10392⟩,⟨s14362,f14362⟩] seg14363 valid14363

theorem f14364 : RowForcing.Closed 15 s14364 :=
  checked [⟨s10392,f10392⟩,⟨s14363,f14363⟩] seg14364 valid14364

theorem f14365 : RowForcing.Closed 15 s14365 :=
  checked [⟨s12442,f12442⟩] seg14365 valid14365

theorem f14366 : RowForcing.Closed 15 s14366 :=
  checked [⟨s4513,f4513⟩,⟨s12442,f12442⟩,⟨s3990,f3990⟩,⟨s14365,f14365⟩] seg14366 valid14366

theorem f14367 : RowForcing.Closed 15 s14367 :=
  checked [⟨s14364,f14364⟩,⟨s14366,f14366⟩] seg14367 valid14367

theorem f14368 : RowForcing.Closed 15 s14368 :=
  checked [⟨s14367,f14367⟩] seg14368 valid14368

theorem f14369 : RowForcing.Closed 15 s14369 :=
  checked [⟨s14360,f14360⟩,⟨s14357,f14357⟩,⟨s13606,f13606⟩,⟨s10477,f10477⟩,⟨s14368,f14368⟩] seg14369 valid14369

theorem f14370 : RowForcing.Closed 15 s14370 :=
  checked [] seg14370 valid14370

theorem f14371 : RowForcing.Closed 15 s14371 :=
  checked [⟨s14370,f14370⟩] seg14371 valid14371

theorem f14372 : RowForcing.Closed 15 s14372 :=
  checked [⟨s14371,f14371⟩] seg14372 valid14372

theorem f14373 : RowForcing.Closed 15 s14373 :=
  checked [] seg14373 valid14373

theorem f14374 : RowForcing.Closed 15 s14374 :=
  checked [] seg14374 valid14374

theorem f14375 : RowForcing.Closed 15 s14375 :=
  checked [⟨s14373,f14373⟩,⟨s14374,f14374⟩] seg14375 valid14375

theorem f14376 : RowForcing.Closed 15 s14376 :=
  checked [⟨s14369,f14369⟩,⟨s14372,f14372⟩,⟨s14375,f14375⟩] seg14376 valid14376

theorem f14377 : RowForcing.Closed 15 s14377 :=
  checked [⟨s13606,f13606⟩,⟨s10776,f10776⟩] seg14377 valid14377

theorem f14378 : RowForcing.Closed 15 s14378 :=
  checked [] seg14378 valid14378

theorem f14379 : RowForcing.Closed 15 s14379 :=
  checked [⟨s13714,f13714⟩,⟨s13606,f13606⟩,⟨s14378,f14378⟩] seg14379 valid14379

theorem f14380 : RowForcing.Closed 15 s14380 :=
  checked [⟨s10477,f10477⟩,⟨s10392,f10392⟩,⟨s14379,f14379⟩] seg14380 valid14380

theorem f14381 : RowForcing.Closed 15 s14381 :=
  checked [⟨s10392,f10392⟩,⟨s14380,f14380⟩] seg14381 valid14381

theorem f14382 : RowForcing.Closed 15 s14382 :=
  checked [⟨s4513,f4513⟩,⟨s12442,f12442⟩,⟨s13165,f13165⟩] seg14382 valid14382

theorem f14383 : RowForcing.Closed 15 s14383 :=
  checked [⟨s701,f701⟩,⟨s4675,f4675⟩,⟨s3948,f3948⟩,⟨s4513,f4513⟩,⟨s12442,f12442⟩,⟨s13165,f13165⟩,⟨s14382,f14382⟩] seg14383 valid14383

theorem f14384 : RowForcing.Closed 15 s14384 :=
  checked [⟨s14376,f14376⟩,⟨s13606,f13606⟩,⟨s14381,f14381⟩,⟨s14383,f14383⟩] seg14384 valid14384

theorem f14385 : RowForcing.Closed 15 s14385 :=
  checked [⟨s14376,f14376⟩,⟨s14381,f14381⟩,⟨s13606,f13606⟩,⟨s10776,f10776⟩,⟨s14384,f14384⟩] seg14385 valid14385

theorem f14386 : RowForcing.Closed 15 s14386 :=
  checked [⟨s14360,f14360⟩,⟨s14369,f14369⟩,⟨s14376,f14376⟩,⟨s14377,f14377⟩,⟨s14385,f14385⟩] seg14386 valid14386

theorem f14387 : RowForcing.Closed 15 s14387 :=
  checked [⟨s14360,f14360⟩,⟨s14369,f14369⟩,⟨s14376,f14376⟩,⟨s14386,f14386⟩] seg14387 valid14387

theorem f14388 : RowForcing.Closed 15 s14388 :=
  checked [⟨s6325,f6325⟩] seg14388 valid14388

theorem f14389 : RowForcing.Closed 15 s14389 :=
  checked [⟨s6325,f6325⟩,⟨s14388,f14388⟩] seg14389 valid14389

theorem f14390 : RowForcing.Closed 15 s14390 :=
  checked [⟨s14389,f14389⟩] seg14390 valid14390

theorem f14391 : RowForcing.Closed 15 s14391 :=
  checked [] seg14391 valid14391

theorem f14392 : RowForcing.Closed 15 s14392 :=
  checked [⟨s13195,f13195⟩,⟨s14391,f14391⟩] seg14392 valid14392

theorem f14393 : RowForcing.Closed 15 s14393 :=
  checked [⟨s14392,f14392⟩] seg14393 valid14393

theorem f14394 : RowForcing.Closed 15 s14394 :=
  checked [] seg14394 valid14394

theorem f14395 : RowForcing.Closed 15 s14395 :=
  checked [⟨s10239,f10239⟩,⟨s14394,f14394⟩] seg14395 valid14395

theorem f14396 : RowForcing.Closed 15 s14396 :=
  checked [⟨s14395,f14395⟩] seg14396 valid14396

theorem f14397 : RowForcing.Closed 15 s14397 :=
  checked [] seg14397 valid14397

theorem f14398 : RowForcing.Closed 15 s14398 :=
  checked [⟨s14397,f14397⟩] seg14398 valid14398

theorem f14399 : RowForcing.Closed 15 s14399 :=
  checked [⟨s14398,f14398⟩] seg14399 valid14399

theorem f14400 : RowForcing.Closed 15 s14400 :=
  checked [] seg14400 valid14400

theorem f14401 : RowForcing.Closed 15 s14401 :=
  checked [⟨s14400,f14400⟩] seg14401 valid14401

theorem f14402 : RowForcing.Closed 15 s14402 :=
  checked [⟨s14399,f14399⟩,⟨s14401,f14401⟩] seg14402 valid14402

theorem f14403 : RowForcing.Closed 15 s14403 :=
  checked [⟨s14402,f14402⟩] seg14403 valid14403

theorem f14404 : RowForcing.Closed 15 s14404 :=
  checked [⟨s14403,f14403⟩] seg14404 valid14404

theorem f14405 : RowForcing.Closed 15 s14405 :=
  checked [⟨s14404,f14404⟩] seg14405 valid14405

theorem f14406 : RowForcing.Closed 15 s14406 :=
  checked [] seg14406 valid14406

theorem f14407 : RowForcing.Closed 15 s14407 :=
  checked [⟨s14406,f14406⟩] seg14407 valid14407

theorem f14408 : RowForcing.Closed 15 s14408 :=
  checked [⟨s14407,f14407⟩] seg14408 valid14408

theorem f14409 : RowForcing.Closed 15 s14409 :=
  checked [] seg14409 valid14409

theorem f14410 : RowForcing.Closed 15 s14410 :=
  checked [⟨s14409,f14409⟩] seg14410 valid14410

theorem f14411 : RowForcing.Closed 15 s14411 :=
  checked [⟨s14408,f14408⟩,⟨s14410,f14410⟩] seg14411 valid14411

theorem f14412 : RowForcing.Closed 15 s14412 :=
  checked [⟨s14405,f14405⟩,⟨s14411,f14411⟩] seg14412 valid14412

theorem f14413 : RowForcing.Closed 15 s14413 :=
  checked [⟨s14405,f14405⟩,⟨s14412,f14412⟩] seg14413 valid14413

theorem f14414 : RowForcing.Closed 15 s14414 :=
  checked [⟨s14405,f14405⟩,⟨s14413,f14413⟩] seg14414 valid14414

theorem f14415 : RowForcing.Closed 15 s14415 :=
  checked [⟨s13281,f13281⟩,⟨s14414,f14414⟩] seg14415 valid14415

theorem f14416 : RowForcing.Closed 15 s14416 :=
  checked [⟨s14415,f14415⟩] seg14416 valid14416

theorem f14417 : RowForcing.Closed 15 s14417 :=
  checked [⟨s13281,f13281⟩,⟨s14416,f14416⟩] seg14417 valid14417

theorem f14418 : RowForcing.Closed 15 s14418 :=
  checked [⟨s13281,f13281⟩,⟨s14416,f14416⟩,⟨s14417,f14417⟩] seg14418 valid14418

theorem f14419 : RowForcing.Closed 15 s14419 :=
  checked [⟨s14387,f14387⟩,⟨s14396,f14396⟩,⟨s14418,f14418⟩] seg14419 valid14419

theorem f14420 : RowForcing.Closed 15 s14420 :=
  checked [⟨s14393,f14393⟩,⟨s14419,f14419⟩] seg14420 valid14420

theorem f14421 : RowForcing.Closed 15 s14421 :=
  checked [⟨s13714,f13714⟩] seg14421 valid14421

theorem f14422 : RowForcing.Closed 15 s14422 :=
  checked [⟨s14421,f14421⟩,⟨s13714,f13714⟩] seg14422 valid14422

theorem f14423 : RowForcing.Closed 15 s14423 :=
  checked [⟨s14422,f14422⟩] seg14423 valid14423

theorem f14424 : RowForcing.Closed 15 s14424 :=
  checked [] seg14424 valid14424

theorem f14425 : RowForcing.Closed 15 s14425 :=
  checked [⟨s14424,f14424⟩] seg14425 valid14425

theorem f14426 : RowForcing.Closed 15 s14426 :=
  checked [⟨s14425,f14425⟩] seg14426 valid14426

theorem f14427 : RowForcing.Closed 15 s14427 :=
  checked [⟨s14426,f14426⟩] seg14427 valid14427

theorem f14428 : RowForcing.Closed 15 s14428 :=
  checked [] seg14428 valid14428

theorem f14429 : RowForcing.Closed 15 s14429 :=
  checked [⟨s14428,f14428⟩] seg14429 valid14429

theorem f14430 : RowForcing.Closed 15 s14430 :=
  checked [⟨s14429,f14429⟩] seg14430 valid14430

theorem f14431 : RowForcing.Closed 15 s14431 :=
  checked [] seg14431 valid14431

theorem f14432 : RowForcing.Closed 15 s14432 :=
  checked [⟨s14431,f14431⟩] seg14432 valid14432

theorem f14433 : RowForcing.Closed 15 s14433 :=
  checked [⟨s14430,f14430⟩,⟨s14432,f14432⟩] seg14433 valid14433

theorem f14434 : RowForcing.Closed 15 s14434 :=
  checked [⟨s14433,f14433⟩] seg14434 valid14434

theorem f14435 : RowForcing.Closed 15 s14435 :=
  checked [⟨s14434,f14434⟩] seg14435 valid14435

theorem f14436 : RowForcing.Closed 15 s14436 :=
  checked [⟨s14435,f14435⟩] seg14436 valid14436

theorem f14437 : RowForcing.Closed 15 s14437 :=
  checked [⟨s14436,f14436⟩] seg14437 valid14437

theorem f14438 : RowForcing.Closed 15 s14438 :=
  checked [⟨s14437,f14437⟩] seg14438 valid14438

theorem f14439 : RowForcing.Closed 15 s14439 :=
  checked [⟨s14427,f14427⟩,⟨s14437,f14437⟩,⟨s14438,f14438⟩] seg14439 valid14439

theorem f14440 : RowForcing.Closed 15 s14440 :=
  checked [⟨s14427,f14427⟩,⟨s14439,f14439⟩] seg14440 valid14440

theorem f14441 : RowForcing.Closed 15 s14441 :=
  checked [⟨s14427,f14427⟩,⟨s14440,f14440⟩] seg14441 valid14441

theorem f14442 : RowForcing.Closed 15 s14442 :=
  checked [⟨s14441,f14441⟩] seg14442 valid14442

theorem f14443 : RowForcing.Closed 15 s14443 :=
  checked [⟨s14442,f14442⟩] seg14443 valid14443

theorem f14444 : RowForcing.Closed 15 s14444 :=
  checked [] seg14444 valid14444

theorem f14445 : RowForcing.Closed 15 s14445 :=
  checked [⟨s14444,f14444⟩] seg14445 valid14445

theorem f14446 : RowForcing.Closed 15 s14446 :=
  checked [⟨s14445,f14445⟩] seg14446 valid14446

theorem f14447 : RowForcing.Closed 15 s14447 :=
  checked [⟨s14446,f14446⟩] seg14447 valid14447

theorem f14448 : RowForcing.Closed 15 s14448 :=
  checked [] seg14448 valid14448

theorem f14449 : RowForcing.Closed 15 s14449 :=
  checked [] seg14449 valid14449

theorem f14450 : RowForcing.Closed 15 s14450 :=
  checked [⟨s14449,f14449⟩] seg14450 valid14450

theorem f14451 : RowForcing.Closed 15 s14451 :=
  checked [⟨s14447,f14447⟩,⟨s14450,f14450⟩] seg14451 valid14451

theorem f14452 : RowForcing.Closed 15 s14452 :=
  checked [⟨s14443,f14443⟩,⟨s14451,f14451⟩] seg14452 valid14452

theorem f14453 : RowForcing.Closed 15 s14453 :=
  checked [⟨s14452,f14452⟩] seg14453 valid14453

theorem f14454 : RowForcing.Closed 15 s14454 :=
  checked [⟨s14443,f14443⟩,⟨s14453,f14453⟩] seg14454 valid14454

theorem f14455 : RowForcing.Closed 15 s14455 :=
  checked [⟨s14448,f14448⟩,⟨s14454,f14454⟩] seg14455 valid14455

theorem f14456 : RowForcing.Closed 15 s14456 :=
  checked [⟨s14455,f14455⟩] seg14456 valid14456

theorem f14457 : RowForcing.Closed 15 s14457 :=
  checked [⟨s14447,f14447⟩,⟨s14455,f14455⟩,⟨s14456,f14456⟩] seg14457 valid14457

theorem f14458 : RowForcing.Closed 15 s14458 :=
  checked [⟨s14447,f14447⟩,⟨s14457,f14457⟩] seg14458 valid14458

theorem f14459 : RowForcing.Closed 15 s14459 :=
  checked [⟨s14443,f14443⟩,⟨s14447,f14447⟩,⟨s14458,f14458⟩] seg14459 valid14459

theorem f14460 : RowForcing.Closed 15 s14460 :=
  checked [⟨s14447,f14447⟩,⟨s14459,f14459⟩] seg14460 valid14460

theorem f14461 : RowForcing.Closed 15 s14461 :=
  checked [⟨s14443,f14443⟩,⟨s14460,f14460⟩] seg14461 valid14461

theorem f14462 : RowForcing.Closed 15 s14462 :=
  checked [⟨s14461,f14461⟩] seg14462 valid14462

theorem f14463 : RowForcing.Closed 15 s14463 :=
  checked [⟨s14423,f14423⟩,⟨s14462,f14462⟩] seg14463 valid14463

end ErdosGyarfas.Rows.K15
