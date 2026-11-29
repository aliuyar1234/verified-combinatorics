import ErdosGyarfas.Rows.K15Data52
import ErdosGyarfas.Rows.K15Proof51

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f11246 : RowForcing.Closed 15 s11246 :=
  checked [⟨s11232,f11232⟩,⟨s11244,f11244⟩,⟨s11245,f11245⟩] seg11246 valid11246

theorem f11247 : RowForcing.Closed 15 s11247 :=
  checked [⟨s11232,f11232⟩,⟨s11246,f11246⟩] seg11247 valid11247

theorem f11248 : RowForcing.Closed 15 s11248 :=
  checked [⟨s11232,f11232⟩,⟨s11247,f11247⟩] seg11248 valid11248

theorem f11249 : RowForcing.Closed 15 s11249 :=
  checked [⟨s11248,f11248⟩] seg11249 valid11249

theorem f11250 : RowForcing.Closed 15 s11250 :=
  checked [⟨s11249,f11249⟩] seg11250 valid11250

theorem f11251 : RowForcing.Closed 15 s11251 :=
  checked [] seg11251 valid11251

theorem f11252 : RowForcing.Closed 15 s11252 :=
  checked [⟨s10810,f10810⟩] seg11252 valid11252

theorem f11253 : RowForcing.Closed 15 s11253 :=
  checked [] seg11253 valid11253

theorem f11254 : RowForcing.Closed 15 s11254 :=
  checked [⟨s11253,f11253⟩] seg11254 valid11254

theorem f11255 : RowForcing.Closed 15 s11255 :=
  checked [⟨s11224,f11224⟩,⟨s11252,f11252⟩,⟨s11254,f11254⟩] seg11255 valid11255

theorem f11256 : RowForcing.Closed 15 s11256 :=
  checked [⟨s11255,f11255⟩] seg11256 valid11256

theorem f11257 : RowForcing.Closed 15 s11257 :=
  checked [] seg11257 valid11257

theorem f11258 : RowForcing.Closed 15 s11258 :=
  checked [⟨s11218,f11218⟩,⟨s5008,f5008⟩,⟨s10835,f10835⟩,⟨s11257,f11257⟩] seg11258 valid11258

theorem f11259 : RowForcing.Closed 15 s11259 :=
  checked [⟨s11258,f11258⟩] seg11259 valid11259

theorem f11260 : RowForcing.Closed 15 s11260 :=
  checked [⟨s11259,f11259⟩] seg11260 valid11260

theorem f11261 : RowForcing.Closed 15 s11261 :=
  checked [⟨s11260,f11260⟩] seg11261 valid11261

theorem f11262 : RowForcing.Closed 15 s11262 :=
  checked [⟨s11209,f11209⟩] seg11262 valid11262

theorem f11263 : RowForcing.Closed 15 s11263 :=
  checked [] seg11263 valid11263

theorem f11264 : RowForcing.Closed 15 s11264 :=
  checked [] seg11264 valid11264

theorem f11265 : RowForcing.Closed 15 s11265 :=
  checked [⟨s11264,f11264⟩] seg11265 valid11265

theorem f11266 : RowForcing.Closed 15 s11266 :=
  checked [⟨s11263,f11263⟩,⟨s11260,f11260⟩,⟨s11265,f11265⟩] seg11266 valid11266

theorem f11267 : RowForcing.Closed 15 s11267 :=
  checked [⟨s11250,f11250⟩,⟨s11266,f11266⟩] seg11267 valid11267

theorem f11268 : RowForcing.Closed 15 s11268 :=
  checked [⟨s5252,f5252⟩,⟨s5008,f5008⟩,⟨s11263,f11263⟩,⟨s11267,f11267⟩,⟨s10776,f10776⟩] seg11268 valid11268

theorem f11269 : RowForcing.Closed 15 s11269 :=
  checked [⟨s5252,f5252⟩,⟨s5008,f5008⟩,⟨s11268,f11268⟩] seg11269 valid11269

theorem f11270 : RowForcing.Closed 15 s11270 :=
  checked [⟨s11260,f11260⟩,⟨s11268,f11268⟩,⟨s11269,f11269⟩] seg11270 valid11270

theorem f11271 : RowForcing.Closed 15 s11271 :=
  checked [⟨s11224,f11224⟩,⟨s11262,f11262⟩,⟨s11270,f11270⟩] seg11271 valid11271

theorem f11272 : RowForcing.Closed 15 s11272 :=
  checked [⟨s11260,f11260⟩,⟨s11271,f11271⟩] seg11272 valid11272

theorem f11273 : RowForcing.Closed 15 s11273 :=
  checked [⟨s11261,f11261⟩,⟨s11260,f11260⟩,⟨s11272,f11272⟩] seg11273 valid11273

theorem f11274 : RowForcing.Closed 15 s11274 :=
  checked [⟨s10477,f10477⟩,⟨s11226,f11226⟩,⟨s11228,f11228⟩,⟨s10467,f10467⟩,⟨s11250,f11250⟩,⟨s11251,f11251⟩,⟨s11256,f11256⟩,⟨s11260,f11260⟩,⟨s11273,f11273⟩] seg11274 valid11274

theorem f11275 : RowForcing.Closed 15 s11275 :=
  checked [⟨s10477,f10477⟩,⟨s11226,f11226⟩,⟨s11228,f11228⟩,⟨s10467,f10467⟩,⟨s11250,f11250⟩,⟨s3924,f3924⟩,⟨s11251,f11251⟩,⟨s11256,f11256⟩,⟨s11274,f11274⟩] seg11275 valid11275

theorem f11276 : RowForcing.Closed 15 s11276 :=
  checked [⟨s3954,f3954⟩,⟨s11218,f11218⟩,⟨s11224,f11224⟩,⟨s10408,f10408⟩,⟨s11275,f11275⟩] seg11276 valid11276

theorem f11277 : RowForcing.Closed 15 s11277 :=
  checked [⟨s11116,f11116⟩] seg11277 valid11277

theorem f11278 : RowForcing.Closed 15 s11278 :=
  checked [⟨s10466,f10466⟩,⟨s11277,f11277⟩] seg11278 valid11278

theorem f11279 : RowForcing.Closed 15 s11279 :=
  checked [] seg11279 valid11279

theorem f11280 : RowForcing.Closed 15 s11280 :=
  checked [] seg11280 valid11280

theorem f11281 : RowForcing.Closed 15 s11281 :=
  checked [⟨s3990,f3990⟩,⟨s11278,f11278⟩] seg11281 valid11281

theorem f11282 : RowForcing.Closed 15 s11282 :=
  checked [⟨s10897,f10897⟩,⟨s11281,f11281⟩] seg11282 valid11282

theorem f11283 : RowForcing.Closed 15 s11283 :=
  checked [⟨s11282,f11282⟩] seg11283 valid11283

theorem f11284 : RowForcing.Closed 15 s11284 :=
  checked [] seg11284 valid11284

theorem f11285 : RowForcing.Closed 15 s11285 :=
  checked [⟨s11284,f11284⟩] seg11285 valid11285

theorem f11286 : RowForcing.Closed 15 s11286 :=
  checked [⟨s11285,f11285⟩] seg11286 valid11286

theorem f11287 : RowForcing.Closed 15 s11287 :=
  checked [⟨s11286,f11286⟩] seg11287 valid11287

theorem f11288 : RowForcing.Closed 15 s11288 :=
  checked [⟨s11287,f11287⟩] seg11288 valid11288

theorem f11289 : RowForcing.Closed 15 s11289 :=
  checked [] seg11289 valid11289

theorem f11290 : RowForcing.Closed 15 s11290 :=
  checked [⟨s10468,f10468⟩,⟨s11289,f11289⟩] seg11290 valid11290

theorem f11291 : RowForcing.Closed 15 s11291 :=
  checked [⟨s11290,f11290⟩] seg11291 valid11291

theorem f11292 : RowForcing.Closed 15 s11292 :=
  checked [⟨s11288,f11288⟩,⟨s11291,f11291⟩] seg11292 valid11292

theorem f11293 : RowForcing.Closed 15 s11293 :=
  checked [⟨s11288,f11288⟩,⟨s11292,f11292⟩] seg11293 valid11293

theorem f11294 : RowForcing.Closed 15 s11294 :=
  checked [⟨s11293,f11293⟩] seg11294 valid11294

theorem f11295 : RowForcing.Closed 15 s11295 :=
  checked [⟨s11294,f11294⟩] seg11295 valid11295

theorem f11296 : RowForcing.Closed 15 s11296 :=
  checked [] seg11296 valid11296

theorem f11297 : RowForcing.Closed 15 s11297 :=
  checked [⟨s10835,f10835⟩,⟨s11296,f11296⟩] seg11297 valid11297

theorem f11298 : RowForcing.Closed 15 s11298 :=
  checked [⟨s11297,f11297⟩] seg11298 valid11298

theorem f11299 : RowForcing.Closed 15 s11299 :=
  checked [⟨s11298,f11298⟩] seg11299 valid11299

theorem f11300 : RowForcing.Closed 15 s11300 :=
  checked [⟨s11299,f11299⟩] seg11300 valid11300

theorem f11301 : RowForcing.Closed 15 s11301 :=
  checked [] seg11301 valid11301

theorem f11302 : RowForcing.Closed 15 s11302 :=
  checked [] seg11302 valid11302

theorem f11303 : RowForcing.Closed 15 s11303 :=
  checked [⟨s10468,f10468⟩,⟨s11302,f11302⟩] seg11303 valid11303

theorem f11304 : RowForcing.Closed 15 s11304 :=
  checked [⟨s11303,f11303⟩] seg11304 valid11304

theorem f11305 : RowForcing.Closed 15 s11305 :=
  checked [⟨s11301,f11301⟩,⟨s11300,f11300⟩,⟨s11304,f11304⟩] seg11305 valid11305

theorem f11306 : RowForcing.Closed 15 s11306 :=
  checked [⟨s11295,f11295⟩,⟨s11300,f11300⟩,⟨s11305,f11305⟩] seg11306 valid11306

theorem f11307 : RowForcing.Closed 15 s11307 :=
  checked [⟨s11295,f11295⟩,⟨s11306,f11306⟩] seg11307 valid11307

theorem f11308 : RowForcing.Closed 15 s11308 :=
  checked [⟨s11280,f11280⟩,⟨s11283,f11283⟩,⟨s11307,f11307⟩] seg11308 valid11308

theorem f11309 : RowForcing.Closed 15 s11309 :=
  checked [] seg11309 valid11309

theorem f11310 : RowForcing.Closed 15 s11310 :=
  checked [⟨s10477,f10477⟩,⟨s3949,f3949⟩,⟨s11309,f11309⟩] seg11310 valid11310

theorem f11311 : RowForcing.Closed 15 s11311 :=
  checked [⟨s10437,f10437⟩,⟨s11310,f11310⟩] seg11311 valid11311

theorem f11312 : RowForcing.Closed 15 s11312 :=
  checked [⟨s11311,f11311⟩] seg11312 valid11312

theorem f11313 : RowForcing.Closed 15 s11313 :=
  checked [⟨s10776,f10776⟩] seg11313 valid11313

theorem f11314 : RowForcing.Closed 15 s11314 :=
  checked [⟨s11313,f11313⟩] seg11314 valid11314

theorem f11315 : RowForcing.Closed 15 s11315 :=
  checked [⟨s11314,f11314⟩] seg11315 valid11315

theorem f11316 : RowForcing.Closed 15 s11316 :=
  checked [⟨s10776,f10776⟩] seg11316 valid11316

theorem f11317 : RowForcing.Closed 15 s11317 :=
  checked [⟨s11316,f11316⟩] seg11317 valid11317

theorem f11318 : RowForcing.Closed 15 s11318 :=
  checked [] seg11318 valid11318

theorem f11319 : RowForcing.Closed 15 s11319 :=
  checked [⟨s10984,f10984⟩] seg11319 valid11319

theorem f11320 : RowForcing.Closed 15 s11320 :=
  checked [] seg11320 valid11320

theorem f11321 : RowForcing.Closed 15 s11321 :=
  checked [] seg11321 valid11321

theorem f11322 : RowForcing.Closed 15 s11322 :=
  checked [⟨s11321,f11321⟩] seg11322 valid11322

theorem f11323 : RowForcing.Closed 15 s11323 :=
  checked [⟨s11322,f11322⟩] seg11323 valid11323

theorem f11324 : RowForcing.Closed 15 s11324 :=
  checked [⟨s11323,f11323⟩] seg11324 valid11324

theorem f11325 : RowForcing.Closed 15 s11325 :=
  checked [] seg11325 valid11325

theorem f11326 : RowForcing.Closed 15 s11326 :=
  checked [⟨s11325,f11325⟩] seg11326 valid11326

theorem f11327 : RowForcing.Closed 15 s11327 :=
  checked [⟨s11326,f11326⟩] seg11327 valid11327

theorem f11328 : RowForcing.Closed 15 s11328 :=
  checked [] seg11328 valid11328

theorem f11329 : RowForcing.Closed 15 s11329 :=
  checked [⟨s11328,f11328⟩] seg11329 valid11329

theorem f11330 : RowForcing.Closed 15 s11330 :=
  checked [⟨s11327,f11327⟩,⟨s11329,f11329⟩] seg11330 valid11330

theorem f11331 : RowForcing.Closed 15 s11331 :=
  checked [⟨s11330,f11330⟩] seg11331 valid11331

theorem f11332 : RowForcing.Closed 15 s11332 :=
  checked [⟨s11331,f11331⟩] seg11332 valid11332

theorem f11333 : RowForcing.Closed 15 s11333 :=
  checked [⟨s11332,f11332⟩] seg11333 valid11333

theorem f11334 : RowForcing.Closed 15 s11334 :=
  checked [⟨s11333,f11333⟩] seg11334 valid11334

theorem f11335 : RowForcing.Closed 15 s11335 :=
  checked [⟨s11334,f11334⟩] seg11335 valid11335

theorem f11336 : RowForcing.Closed 15 s11336 :=
  checked [⟨s11334,f11334⟩,⟨s11335,f11335⟩] seg11336 valid11336

theorem f11337 : RowForcing.Closed 15 s11337 :=
  checked [⟨s3951,f3951⟩,⟨s8495,f8495⟩,⟨s10392,f10392⟩,⟨s11324,f11324⟩,⟨s11336,f11336⟩] seg11337 valid11337

theorem f11338 : RowForcing.Closed 15 s11338 :=
  checked [⟨s3951,f3951⟩,⟨s11320,f11320⟩,⟨s8495,f8495⟩,⟨s10392,f10392⟩,⟨s11324,f11324⟩,⟨s11337,f11337⟩] seg11338 valid11338

theorem f11339 : RowForcing.Closed 15 s11339 :=
  checked [⟨s11338,f11338⟩] seg11339 valid11339

theorem f11340 : RowForcing.Closed 15 s11340 :=
  checked [⟨s11339,f11339⟩] seg11340 valid11340

theorem f11341 : RowForcing.Closed 15 s11341 :=
  checked [] seg11341 valid11341

theorem f11342 : RowForcing.Closed 15 s11342 :=
  checked [] seg11342 valid11342

theorem f11343 : RowForcing.Closed 15 s11343 :=
  checked [⟨s11342,f11342⟩] seg11343 valid11343

theorem f11344 : RowForcing.Closed 15 s11344 :=
  checked [⟨s11343,f11343⟩] seg11344 valid11344

theorem f11345 : RowForcing.Closed 15 s11345 :=
  checked [⟨s11344,f11344⟩] seg11345 valid11345

theorem f11346 : RowForcing.Closed 15 s11346 :=
  checked [] seg11346 valid11346

theorem f11347 : RowForcing.Closed 15 s11347 :=
  checked [⟨s6201,f6201⟩,⟨s11346,f11346⟩] seg11347 valid11347

theorem f11348 : RowForcing.Closed 15 s11348 :=
  checked [⟨s11347,f11347⟩] seg11348 valid11348

theorem f11349 : RowForcing.Closed 15 s11349 :=
  checked [⟨s11348,f11348⟩] seg11349 valid11349

theorem f11350 : RowForcing.Closed 15 s11350 :=
  checked [⟨s11345,f11345⟩,⟨s11349,f11349⟩] seg11350 valid11350

theorem f11351 : RowForcing.Closed 15 s11351 :=
  checked [⟨s11345,f11345⟩,⟨s11341,f11341⟩,⟨s11350,f11350⟩] seg11351 valid11351

theorem f11352 : RowForcing.Closed 15 s11352 :=
  checked [⟨s11116,f11116⟩,⟨s11341,f11341⟩,⟨s11351,f11351⟩] seg11352 valid11352

theorem f11353 : RowForcing.Closed 15 s11353 :=
  checked [⟨s11116,f11116⟩,⟨s11352,f11352⟩] seg11353 valid11353

theorem f11354 : RowForcing.Closed 15 s11354 :=
  checked [] seg11354 valid11354

theorem f11355 : RowForcing.Closed 15 s11355 :=
  checked [⟨s11354,f11354⟩] seg11355 valid11355

theorem f11356 : RowForcing.Closed 15 s11356 :=
  checked [⟨s11355,f11355⟩] seg11356 valid11356

theorem f11357 : RowForcing.Closed 15 s11357 :=
  checked [⟨s4707,f4707⟩,⟨s11278,f11278⟩,⟨s11356,f11356⟩] seg11357 valid11357

theorem f11358 : RowForcing.Closed 15 s11358 :=
  checked [⟨s11357,f11357⟩] seg11358 valid11358

theorem f11359 : RowForcing.Closed 15 s11359 :=
  checked [⟨s11358,f11358⟩] seg11359 valid11359

theorem f11360 : RowForcing.Closed 15 s11360 :=
  checked [⟨s11074,f11074⟩,⟨s11359,f11359⟩] seg11360 valid11360

theorem f11361 : RowForcing.Closed 15 s11361 :=
  checked [⟨s11360,f11360⟩] seg11361 valid11361

theorem f11362 : RowForcing.Closed 15 s11362 :=
  checked [] seg11362 valid11362

theorem f11363 : RowForcing.Closed 15 s11363 :=
  checked [⟨s11362,f11362⟩] seg11363 valid11363

theorem f11364 : RowForcing.Closed 15 s11364 :=
  checked [⟨s11361,f11361⟩,⟨s10392,f10392⟩,⟨s11363,f11363⟩] seg11364 valid11364

theorem f11365 : RowForcing.Closed 15 s11365 :=
  checked [] seg11365 valid11365

theorem f11366 : RowForcing.Closed 15 s11366 :=
  checked [⟨s11365,f11365⟩,⟨s10835,f10835⟩] seg11366 valid11366

theorem f11367 : RowForcing.Closed 15 s11367 :=
  checked [⟨s4707,f4707⟩,⟨s11278,f11278⟩,⟨s10467,f10467⟩,⟨s11366,f11366⟩] seg11367 valid11367

theorem f11368 : RowForcing.Closed 15 s11368 :=
  checked [⟨s11367,f11367⟩] seg11368 valid11368

theorem f11369 : RowForcing.Closed 15 s11369 :=
  checked [] seg11369 valid11369

theorem f11370 : RowForcing.Closed 15 s11370 :=
  checked [] seg11370 valid11370

theorem f11371 : RowForcing.Closed 15 s11371 :=
  checked [] seg11371 valid11371

theorem f11372 : RowForcing.Closed 15 s11372 :=
  checked [⟨s11371,f11371⟩] seg11372 valid11372

theorem f11373 : RowForcing.Closed 15 s11373 :=
  checked [⟨s11364,f11364⟩,⟨s11372,f11372⟩] seg11373 valid11373

theorem f11374 : RowForcing.Closed 15 s11374 :=
  checked [⟨s11340,f11340⟩,⟨s11353,f11353⟩,⟨s11373,f11373⟩] seg11374 valid11374

theorem f11375 : RowForcing.Closed 15 s11375 :=
  checked [⟨s11364,f11364⟩,⟨s11374,f11374⟩] seg11375 valid11375

theorem f11376 : RowForcing.Closed 15 s11376 :=
  checked [⟨s11340,f11340⟩,⟨s11353,f11353⟩,⟨s11375,f11375⟩] seg11376 valid11376

theorem f11377 : RowForcing.Closed 15 s11377 :=
  checked [⟨s11376,f11376⟩,⟨s10392,f10392⟩] seg11377 valid11377

theorem f11378 : RowForcing.Closed 15 s11378 :=
  checked [⟨s11370,f11370⟩,⟨s11377,f11377⟩,⟨s10392,f10392⟩] seg11378 valid11378

theorem f11379 : RowForcing.Closed 15 s11379 :=
  checked [⟨s10477,f10477⟩,⟨s10465,f10465⟩,⟨s3951,f3951⟩,⟨s11276,f11276⟩,⟨s11368,f11368⟩,⟨s10469,f10469⟩,⟨s11378,f11378⟩] seg11379 valid11379

theorem f11380 : RowForcing.Closed 15 s11380 :=
  checked [⟨s11368,f11368⟩,⟨s10467,f10467⟩,⟨s11369,f11369⟩,⟨s11364,f11364⟩,⟨s11378,f11378⟩,⟨s11379,f11379⟩] seg11380 valid11380

theorem f11381 : RowForcing.Closed 15 s11381 :=
  checked [⟨s11368,f11368⟩,⟨s10467,f10467⟩,⟨s11369,f11369⟩,⟨s11364,f11364⟩,⟨s11380,f11380⟩] seg11381 valid11381

theorem f11382 : RowForcing.Closed 15 s11382 :=
  checked [⟨s11368,f11368⟩,⟨s10467,f10467⟩,⟨s11369,f11369⟩,⟨s11364,f11364⟩,⟨s11381,f11381⟩] seg11382 valid11382

theorem f11383 : RowForcing.Closed 15 s11383 :=
  checked [⟨s11218,f11218⟩,⟨s11279,f11279⟩,⟨s11308,f11308⟩,⟨s11318,f11318⟩,⟨s11319,f11319⟩,⟨s10776,f10776⟩,⟨s11312,f11312⟩,⟨s11317,f11317⟩,⟨s11340,f11340⟩,⟨s11353,f11353⟩,⟨s11116,f11116⟩,⟨s11364,f11364⟩,⟨s11382,f11382⟩] seg11383 valid11383

theorem f11384 : RowForcing.Closed 15 s11384 :=
  checked [⟨s10835,f10835⟩,⟨s11279,f11279⟩,⟨s11308,f11308⟩,⟨s11318,f11318⟩,⟨s11319,f11319⟩,⟨s10776,f10776⟩,⟨s11312,f11312⟩,⟨s11317,f11317⟩,⟨s11340,f11340⟩,⟨s11353,f11353⟩,⟨s11116,f11116⟩,⟨s11383,f11383⟩] seg11384 valid11384

theorem f11385 : RowForcing.Closed 15 s11385 :=
  checked [⟨s11279,f11279⟩,⟨s11308,f11308⟩,⟨s11312,f11312⟩,⟨s11315,f11315⟩,⟨s11317,f11317⟩,⟨s10776,f10776⟩,⟨s11384,f11384⟩] seg11385 valid11385

theorem f11386 : RowForcing.Closed 15 s11386 :=
  checked [] seg11386 valid11386

theorem f11387 : RowForcing.Closed 15 s11387 :=
  checked [] seg11387 valid11387

theorem f11388 : RowForcing.Closed 15 s11388 :=
  checked [⟨s11387,f11387⟩] seg11388 valid11388

theorem f11389 : RowForcing.Closed 15 s11389 :=
  checked [⟨s11388,f11388⟩] seg11389 valid11389

theorem f11390 : RowForcing.Closed 15 s11390 :=
  checked [⟨s11389,f11389⟩] seg11390 valid11390

theorem f11391 : RowForcing.Closed 15 s11391 :=
  checked [] seg11391 valid11391

theorem f11392 : RowForcing.Closed 15 s11392 :=
  checked [] seg11392 valid11392

theorem f11393 : RowForcing.Closed 15 s11393 :=
  checked [⟨s11392,f11392⟩,⟨s10468,f10468⟩] seg11393 valid11393

theorem f11394 : RowForcing.Closed 15 s11394 :=
  checked [] seg11394 valid11394

theorem f11395 : RowForcing.Closed 15 s11395 :=
  checked [] seg11395 valid11395

theorem f11396 : RowForcing.Closed 15 s11396 :=
  checked [⟨s11393,f11393⟩,⟨s6690,f6690⟩,⟨s11074,f11074⟩] seg11396 valid11396

theorem f11397 : RowForcing.Closed 15 s11397 :=
  checked [⟨s11393,f11393⟩,⟨s11396,f11396⟩] seg11397 valid11397

theorem f11398 : RowForcing.Closed 15 s11398 :=
  checked [⟨s11395,f11395⟩,⟨s11397,f11397⟩] seg11398 valid11398

theorem f11399 : RowForcing.Closed 15 s11399 :=
  checked [] seg11399 valid11399

theorem f11400 : RowForcing.Closed 15 s11400 :=
  checked [] seg11400 valid11400

theorem f11401 : RowForcing.Closed 15 s11401 :=
  checked [⟨s11394,f11394⟩,⟨s11398,f11398⟩] seg11401 valid11401

theorem f11402 : RowForcing.Closed 15 s11402 :=
  checked [⟨s3861,f3861⟩,⟨s10468,f10468⟩,⟨s11400,f11400⟩,⟨s4415,f4415⟩,⟨s10408,f10408⟩,⟨s11401,f11401⟩] seg11402 valid11402

theorem f11403 : RowForcing.Closed 15 s11403 :=
  checked [⟨s10776,f10776⟩,⟨s11074,f11074⟩,⟨s11399,f11399⟩,⟨s11402,f11402⟩] seg11403 valid11403

theorem f11404 : RowForcing.Closed 15 s11404 :=
  checked [⟨s3954,f3954⟩,⟨s11386,f11386⟩,⟨s10467,f10467⟩,⟨s11390,f11390⟩,⟨s11391,f11391⟩,⟨s11393,f11393⟩,⟨s3953,f3953⟩,⟨s11394,f11394⟩,⟨s11398,f11398⟩,⟨s11399,f11399⟩,⟨s11403,f11403⟩,⟨s11074,f11074⟩] seg11404 valid11404

theorem f11405 : RowForcing.Closed 15 s11405 :=
  checked [⟨s11209,f11209⟩] seg11405 valid11405

theorem f11406 : RowForcing.Closed 15 s11406 :=
  checked [] seg11406 valid11406

theorem f11407 : RowForcing.Closed 15 s11407 :=
  checked [] seg11407 valid11407

theorem f11408 : RowForcing.Closed 15 s11408 :=
  checked [⟨s10776,f10776⟩,⟨s11407,f11407⟩] seg11408 valid11408

theorem f11409 : RowForcing.Closed 15 s11409 :=
  checked [⟨s11408,f11408⟩] seg11409 valid11409

theorem f11410 : RowForcing.Closed 15 s11410 :=
  checked [⟨s11409,f11409⟩] seg11410 valid11410

theorem f11411 : RowForcing.Closed 15 s11411 :=
  checked [⟨s11410,f11410⟩] seg11411 valid11411

theorem f11412 : RowForcing.Closed 15 s11412 :=
  checked [⟨s11406,f11406⟩,⟨s11411,f11411⟩] seg11412 valid11412

theorem f11413 : RowForcing.Closed 15 s11413 :=
  checked [⟨s11405,f11405⟩,⟨s11406,f11406⟩,⟨s11412,f11412⟩] seg11413 valid11413

theorem f11414 : RowForcing.Closed 15 s11414 :=
  checked [⟨s4209,f4209⟩] seg11414 valid11414

theorem f11415 : RowForcing.Closed 15 s11415 :=
  checked [] seg11415 valid11415

theorem f11416 : RowForcing.Closed 15 s11416 :=
  checked [⟨s11415,f11415⟩] seg11416 valid11416

theorem f11417 : RowForcing.Closed 15 s11417 :=
  checked [⟨s11414,f11414⟩,⟨s11416,f11416⟩] seg11417 valid11417

theorem f11418 : RowForcing.Closed 15 s11418 :=
  checked [⟨s3923,f3923⟩,⟨s11417,f11417⟩] seg11418 valid11418

theorem f11419 : RowForcing.Closed 15 s11419 :=
  checked [] seg11419 valid11419

theorem f11420 : RowForcing.Closed 15 s11420 :=
  checked [⟨s11030,f11030⟩] seg11420 valid11420

theorem f11421 : RowForcing.Closed 15 s11421 :=
  checked [⟨s11419,f11419⟩,⟨s11030,f11030⟩,⟨s10466,f10466⟩,⟨s11420,f11420⟩] seg11421 valid11421

theorem f11422 : RowForcing.Closed 15 s11422 :=
  checked [⟨s10984,f10984⟩] seg11422 valid11422

theorem f11423 : RowForcing.Closed 15 s11423 :=
  checked [⟨s11030,f11030⟩] seg11423 valid11423

theorem f11424 : RowForcing.Closed 15 s11424 :=
  checked [⟨s10810,f10810⟩,⟨s11423,f11423⟩] seg11424 valid11424

theorem f11425 : RowForcing.Closed 15 s11425 :=
  checked [] seg11425 valid11425

theorem f11426 : RowForcing.Closed 15 s11426 :=
  checked [⟨s10465,f10465⟩,⟨s11425,f11425⟩] seg11426 valid11426

theorem f11427 : RowForcing.Closed 15 s11427 :=
  checked [⟨s10984,f10984⟩,⟨s11426,f11426⟩] seg11427 valid11427

theorem f11428 : RowForcing.Closed 15 s11428 :=
  checked [] seg11428 valid11428

theorem f11429 : RowForcing.Closed 15 s11429 :=
  checked [] seg11429 valid11429

theorem f11430 : RowForcing.Closed 15 s11430 :=
  checked [] seg11430 valid11430

theorem f11431 : RowForcing.Closed 15 s11431 :=
  checked [⟨s11430,f11430⟩] seg11431 valid11431

theorem f11432 : RowForcing.Closed 15 s11432 :=
  checked [⟨s11431,f11431⟩] seg11432 valid11432

theorem f11433 : RowForcing.Closed 15 s11433 :=
  checked [] seg11433 valid11433

theorem f11434 : RowForcing.Closed 15 s11434 :=
  checked [⟨s11433,f11433⟩,⟨s11030,f11030⟩] seg11434 valid11434

theorem f11435 : RowForcing.Closed 15 s11435 :=
  checked [] seg11435 valid11435

theorem f11436 : RowForcing.Closed 15 s11436 :=
  checked [] seg11436 valid11436

theorem f11437 : RowForcing.Closed 15 s11437 :=
  checked [⟨s11209,f11209⟩,⟨s11435,f11435⟩,⟨s11276,f11276⟩,⟨s3953,f3953⟩,⟨s11436,f11436⟩,⟨s10776,f10776⟩,⟨s10437,f10437⟩,⟨s3907,f3907⟩] seg11437 valid11437

theorem f11438 : RowForcing.Closed 15 s11438 :=
  checked [⟨s10776,f10776⟩,⟨s11209,f11209⟩,⟨s11428,f11428⟩,⟨s11429,f11429⟩,⟨s11432,f11432⟩,⟨s11434,f11434⟩,⟨s11437,f11437⟩] seg11438 valid11438

theorem f11439 : RowForcing.Closed 15 s11439 :=
  checked [⟨s4675,f4675⟩,⟨s11421,f11421⟩,⟨s11422,f11422⟩,⟨s11424,f11424⟩,⟨s11427,f11427⟩,⟨s11438,f11438⟩] seg11439 valid11439

theorem f11440 : RowForcing.Closed 15 s11440 :=
  checked [⟨s852,f852⟩,⟨s3907,f3907⟩,⟨s11418,f11418⟩,⟨s11439,f11439⟩] seg11440 valid11440

theorem f11441 : RowForcing.Closed 15 s11441 :=
  checked [⟨s3923,f3923⟩] seg11441 valid11441

theorem f11442 : RowForcing.Closed 15 s11442 :=
  checked [⟨s11441,f11441⟩] seg11442 valid11442

theorem f11443 : RowForcing.Closed 15 s11443 :=
  checked [⟨s11442,f11442⟩] seg11443 valid11443

theorem f11444 : RowForcing.Closed 15 s11444 :=
  checked [⟨s11443,f11443⟩] seg11444 valid11444

theorem f11445 : RowForcing.Closed 15 s11445 :=
  checked [] seg11445 valid11445

theorem f11446 : RowForcing.Closed 15 s11446 :=
  checked [] seg11446 valid11446

theorem f11447 : RowForcing.Closed 15 s11447 :=
  checked [⟨s10392,f10392⟩] seg11447 valid11447

theorem f11448 : RowForcing.Closed 15 s11448 :=
  checked [⟨s11446,f11446⟩,⟨s11447,f11447⟩] seg11448 valid11448

theorem f11449 : RowForcing.Closed 15 s11449 :=
  checked [⟨s11446,f11446⟩,⟨s11448,f11448⟩] seg11449 valid11449

theorem f11450 : RowForcing.Closed 15 s11450 :=
  checked [⟨s11445,f11445⟩,⟨s11449,f11449⟩] seg11450 valid11450

theorem f11451 : RowForcing.Closed 15 s11451 :=
  checked [] seg11451 valid11451

theorem f11452 : RowForcing.Closed 15 s11452 :=
  checked [⟨s11451,f11451⟩,⟨s3950,f3950⟩] seg11452 valid11452

theorem f11453 : RowForcing.Closed 15 s11453 :=
  checked [⟨s3950,f3950⟩,⟨s11452,f11452⟩] seg11453 valid11453

theorem f11454 : RowForcing.Closed 15 s11454 :=
  checked [⟨s11453,f11453⟩] seg11454 valid11454

theorem f11455 : RowForcing.Closed 15 s11455 :=
  checked [] seg11455 valid11455

theorem f11456 : RowForcing.Closed 15 s11456 :=
  checked [⟨s10465,f10465⟩,⟨s10466,f10466⟩,⟨s11455,f11455⟩] seg11456 valid11456

theorem f11457 : RowForcing.Closed 15 s11457 :=
  checked [] seg11457 valid11457

theorem f11458 : RowForcing.Closed 15 s11458 :=
  checked [⟨s11457,f11457⟩] seg11458 valid11458

theorem f11459 : RowForcing.Closed 15 s11459 :=
  checked [⟨s11458,f11458⟩,⟨s10468,f10468⟩] seg11459 valid11459

theorem f11460 : RowForcing.Closed 15 s11460 :=
  checked [] seg11460 valid11460

theorem f11461 : RowForcing.Closed 15 s11461 :=
  checked [⟨s11460,f11460⟩] seg11461 valid11461

theorem f11462 : RowForcing.Closed 15 s11462 :=
  checked [⟨s6325,f6325⟩,⟨s4209,f4209⟩,⟨s11461,f11461⟩] seg11462 valid11462

theorem f11463 : RowForcing.Closed 15 s11463 :=
  checked [] seg11463 valid11463

theorem f11464 : RowForcing.Closed 15 s11464 :=
  checked [] seg11464 valid11464

theorem f11465 : RowForcing.Closed 15 s11465 :=
  checked [⟨s11459,f11459⟩,⟨s10984,f10984⟩,⟨s11463,f11463⟩,⟨s11464,f11464⟩] seg11465 valid11465

theorem f11466 : RowForcing.Closed 15 s11466 :=
  checked [] seg11466 valid11466

theorem f11467 : RowForcing.Closed 15 s11467 :=
  checked [⟨s11466,f11466⟩] seg11467 valid11467

theorem f11468 : RowForcing.Closed 15 s11468 :=
  checked [] seg11468 valid11468

theorem f11469 : RowForcing.Closed 15 s11469 :=
  checked [] seg11469 valid11469

theorem f11470 : RowForcing.Closed 15 s11470 :=
  checked [⟨s11469,f11469⟩] seg11470 valid11470

theorem f11471 : RowForcing.Closed 15 s11471 :=
  checked [⟨s11470,f11470⟩] seg11471 valid11471

theorem f11472 : RowForcing.Closed 15 s11472 :=
  checked [⟨s11471,f11471⟩] seg11472 valid11472

theorem f11473 : RowForcing.Closed 15 s11473 :=
  checked [⟨s10392,f10392⟩] seg11473 valid11473

theorem f11474 : RowForcing.Closed 15 s11474 :=
  checked [⟨s10835,f10835⟩,⟨s11116,f11116⟩,⟨s11468,f11468⟩,⟨s11473,f11473⟩,⟨s10437,f10437⟩] seg11474 valid11474

theorem f11475 : RowForcing.Closed 15 s11475 :=
  checked [⟨s11472,f11472⟩,⟨s11474,f11474⟩] seg11475 valid11475

theorem f11476 : RowForcing.Closed 15 s11476 :=
  checked [⟨s11472,f11472⟩,⟨s11475,f11475⟩] seg11476 valid11476

theorem f11477 : RowForcing.Closed 15 s11477 :=
  checked [⟨s11476,f11476⟩] seg11477 valid11477

theorem f11478 : RowForcing.Closed 15 s11478 :=
  checked [⟨s11477,f11477⟩] seg11478 valid11478

theorem f11479 : RowForcing.Closed 15 s11479 :=
  checked [] seg11479 valid11479

theorem f11480 : RowForcing.Closed 15 s11480 :=
  checked [⟨s11479,f11479⟩] seg11480 valid11480

theorem f11481 : RowForcing.Closed 15 s11481 :=
  checked [⟨s11480,f11480⟩] seg11481 valid11481

theorem f11482 : RowForcing.Closed 15 s11482 :=
  checked [⟨s11481,f11481⟩] seg11482 valid11482

theorem f11483 : RowForcing.Closed 15 s11483 :=
  checked [⟨s10392,f10392⟩] seg11483 valid11483

theorem f11484 : RowForcing.Closed 15 s11484 :=
  checked [⟨s10835,f10835⟩,⟨s11116,f11116⟩,⟨s11468,f11468⟩,⟨s11483,f11483⟩,⟨s10437,f10437⟩] seg11484 valid11484

theorem f11485 : RowForcing.Closed 15 s11485 :=
  checked [⟨s11482,f11482⟩,⟨s11484,f11484⟩] seg11485 valid11485

theorem f11486 : RowForcing.Closed 15 s11486 :=
  checked [⟨s11478,f11478⟩,⟨s11468,f11468⟩,⟨s11482,f11482⟩,⟨s11485,f11485⟩] seg11486 valid11486

theorem f11487 : RowForcing.Closed 15 s11487 :=
  checked [⟨s11482,f11482⟩,⟨s11486,f11486⟩] seg11487 valid11487

theorem f11488 : RowForcing.Closed 15 s11488 :=
  checked [⟨s11478,f11478⟩,⟨s11468,f11468⟩,⟨s11487,f11487⟩] seg11488 valid11488

theorem f11489 : RowForcing.Closed 15 s11489 :=
  checked [⟨s11467,f11467⟩,⟨s10437,f10437⟩,⟨s11468,f11468⟩,⟨s11488,f11488⟩] seg11489 valid11489

theorem f11490 : RowForcing.Closed 15 s11490 :=
  checked [] seg11490 valid11490

theorem f11491 : RowForcing.Closed 15 s11491 :=
  checked [] seg11491 valid11491

theorem f11492 : RowForcing.Closed 15 s11492 :=
  checked [] seg11492 valid11492

theorem f11493 : RowForcing.Closed 15 s11493 :=
  checked [⟨s11491,f11491⟩,⟨s5695,f5695⟩,⟨s11492,f11492⟩] seg11493 valid11493

theorem f11494 : RowForcing.Closed 15 s11494 :=
  checked [⟨s11490,f11490⟩,⟨s11493,f11493⟩] seg11494 valid11494

theorem f11495 : RowForcing.Closed 15 s11495 :=
  checked [⟨s3953,f3953⟩,⟨s11494,f11494⟩] seg11495 valid11495

theorem f11496 : RowForcing.Closed 15 s11496 :=
  checked [] seg11496 valid11496

theorem f11497 : RowForcing.Closed 15 s11497 :=
  checked [⟨s10392,f10392⟩] seg11497 valid11497

end ErdosGyarfas.Rows.K15
