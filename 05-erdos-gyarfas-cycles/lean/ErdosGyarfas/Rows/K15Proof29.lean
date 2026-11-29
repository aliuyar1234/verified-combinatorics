import ErdosGyarfas.Rows.K15Data29
import ErdosGyarfas.Rows.K15Proof28

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f6255 : RowForcing.Closed 15 s6255 :=
  checked [] seg6255 valid6255

theorem f6256 : RowForcing.Closed 15 s6256 :=
  checked [⟨s6253,f6253⟩,⟨s6254,f6254⟩,⟨s6255,f6255⟩] seg6256 valid6256

theorem f6257 : RowForcing.Closed 15 s6257 :=
  checked [⟨s6256,f6256⟩] seg6257 valid6257

theorem f6258 : RowForcing.Closed 15 s6258 :=
  checked [⟨s6256,f6256⟩] seg6258 valid6258

theorem f6259 : RowForcing.Closed 15 s6259 :=
  checked [⟨s3954,f3954⟩,⟨s6256,f6256⟩] seg6259 valid6259

theorem f6260 : RowForcing.Closed 15 s6260 :=
  checked [⟨s6257,f6257⟩,⟨s6258,f6258⟩,⟨s6259,f6259⟩] seg6260 valid6260

theorem f6261 : RowForcing.Closed 15 s6261 :=
  checked [⟨s6252,f6252⟩,⟨s6256,f6256⟩,⟨s6260,f6260⟩] seg6261 valid6261

theorem f6262 : RowForcing.Closed 15 s6262 :=
  checked [⟨s5634,f5634⟩,⟨s4209,f4209⟩,⟨s6261,f6261⟩] seg6262 valid6262

theorem f6263 : RowForcing.Closed 15 s6263 :=
  checked [⟨s6252,f6252⟩,⟨s6262,f6262⟩] seg6263 valid6263

theorem f6264 : RowForcing.Closed 15 s6264 :=
  checked [⟨s6243,f6243⟩,⟨s6263,f6263⟩] seg6264 valid6264

theorem f6265 : RowForcing.Closed 15 s6265 :=
  checked [⟨s6240,f6240⟩,⟨s6264,f6264⟩] seg6265 valid6265

theorem f6266 : RowForcing.Closed 15 s6266 :=
  checked [] seg6266 valid6266

theorem f6267 : RowForcing.Closed 15 s6267 :=
  checked [⟨s6266,f6266⟩] seg6267 valid6267

theorem f6268 : RowForcing.Closed 15 s6268 :=
  checked [] seg6268 valid6268

theorem f6269 : RowForcing.Closed 15 s6269 :=
  checked [] seg6269 valid6269

theorem f6270 : RowForcing.Closed 15 s6270 :=
  checked [] seg6270 valid6270

theorem f6271 : RowForcing.Closed 15 s6271 :=
  checked [⟨s6270,f6270⟩] seg6271 valid6271

theorem f6272 : RowForcing.Closed 15 s6272 :=
  checked [⟨s6269,f6269⟩,⟨s6271,f6271⟩] seg6272 valid6272

theorem f6273 : RowForcing.Closed 15 s6273 :=
  checked [⟨s6268,f6268⟩,⟨s6272,f6272⟩] seg6273 valid6273

theorem f6274 : RowForcing.Closed 15 s6274 :=
  checked [⟨s6273,f6273⟩] seg6274 valid6274

theorem f6275 : RowForcing.Closed 15 s6275 :=
  checked [] seg6275 valid6275

theorem f6276 : RowForcing.Closed 15 s6276 :=
  checked [⟨s6275,f6275⟩,⟨s4209,f4209⟩] seg6276 valid6276

theorem f6277 : RowForcing.Closed 15 s6277 :=
  checked [⟨s6276,f6276⟩] seg6277 valid6277

theorem f6278 : RowForcing.Closed 15 s6278 :=
  checked [] seg6278 valid6278

theorem f6279 : RowForcing.Closed 15 s6279 :=
  checked [] seg6279 valid6279

theorem f6280 : RowForcing.Closed 15 s6280 :=
  checked [⟨s6278,f6278⟩,⟨s6279,f6279⟩,⟨s4209,f4209⟩] seg6280 valid6280

theorem f6281 : RowForcing.Closed 15 s6281 :=
  checked [⟨s6274,f6274⟩,⟨s6277,f6277⟩,⟨s6280,f6280⟩] seg6281 valid6281

theorem f6282 : RowForcing.Closed 15 s6282 :=
  checked [⟨s6281,f6281⟩] seg6282 valid6282

theorem f6283 : RowForcing.Closed 15 s6283 :=
  checked [⟨s6282,f6282⟩] seg6283 valid6283

theorem f6284 : RowForcing.Closed 15 s6284 :=
  checked [] seg6284 valid6284

theorem f6285 : RowForcing.Closed 15 s6285 :=
  checked [] seg6285 valid6285

theorem f6286 : RowForcing.Closed 15 s6286 :=
  checked [⟨s6285,f6285⟩] seg6286 valid6286

theorem f6287 : RowForcing.Closed 15 s6287 :=
  checked [] seg6287 valid6287

theorem f6288 : RowForcing.Closed 15 s6288 :=
  checked [⟨s6287,f6287⟩] seg6288 valid6288

theorem f6289 : RowForcing.Closed 15 s6289 :=
  checked [⟨s6288,f6288⟩] seg6289 valid6289

theorem f6290 : RowForcing.Closed 15 s6290 :=
  checked [⟨s6289,f6289⟩] seg6290 valid6290

theorem f6291 : RowForcing.Closed 15 s6291 :=
  checked [] seg6291 valid6291

theorem f6292 : RowForcing.Closed 15 s6292 :=
  checked [⟨s6291,f6291⟩] seg6292 valid6292

theorem f6293 : RowForcing.Closed 15 s6293 :=
  checked [⟨s6286,f6286⟩,⟨s6290,f6290⟩,⟨s6292,f6292⟩] seg6293 valid6293

theorem f6294 : RowForcing.Closed 15 s6294 :=
  checked [⟨s6286,f6286⟩,⟨s6290,f6290⟩,⟨s6293,f6293⟩] seg6294 valid6294

theorem f6295 : RowForcing.Closed 15 s6295 :=
  checked [⟨s6284,f6284⟩,⟨s6294,f6294⟩] seg6295 valid6295

theorem f6296 : RowForcing.Closed 15 s6296 :=
  checked [⟨s6284,f6284⟩,⟨s6295,f6295⟩] seg6296 valid6296

theorem f6297 : RowForcing.Closed 15 s6297 :=
  checked [] seg6297 valid6297

theorem f6298 : RowForcing.Closed 15 s6298 :=
  checked [⟨s5008,f5008⟩,⟨s6296,f6296⟩] seg6298 valid6298

theorem f6299 : RowForcing.Closed 15 s6299 :=
  checked [] seg6299 valid6299

theorem f6300 : RowForcing.Closed 15 s6300 :=
  checked [⟨s6299,f6299⟩] seg6300 valid6300

theorem f6301 : RowForcing.Closed 15 s6301 :=
  checked [⟨s6298,f6298⟩,⟨s6300,f6300⟩] seg6301 valid6301

theorem f6302 : RowForcing.Closed 15 s6302 :=
  checked [⟨s6297,f6297⟩,⟨s6301,f6301⟩] seg6302 valid6302

theorem f6303 : RowForcing.Closed 15 s6303 :=
  checked [] seg6303 valid6303

theorem f6304 : RowForcing.Closed 15 s6304 :=
  checked [⟨s6303,f6303⟩,⟨s4209,f4209⟩] seg6304 valid6304

theorem f6305 : RowForcing.Closed 15 s6305 :=
  checked [⟨s6304,f6304⟩] seg6305 valid6305

theorem f6306 : RowForcing.Closed 15 s6306 :=
  checked [] seg6306 valid6306

theorem f6307 : RowForcing.Closed 15 s6307 :=
  checked [] seg6307 valid6307

theorem f6308 : RowForcing.Closed 15 s6308 :=
  checked [⟨s6306,f6306⟩,⟨s6307,f6307⟩,⟨s4209,f4209⟩] seg6308 valid6308

theorem f6309 : RowForcing.Closed 15 s6309 :=
  checked [⟨s6302,f6302⟩,⟨s6305,f6305⟩,⟨s6308,f6308⟩] seg6309 valid6309

theorem f6310 : RowForcing.Closed 15 s6310 :=
  checked [⟨s3923,f3923⟩,⟨s6283,f6283⟩,⟨s6296,f6296⟩,⟨s6309,f6309⟩] seg6310 valid6310

theorem f6311 : RowForcing.Closed 15 s6311 :=
  checked [⟨s3923,f3923⟩,⟨s6283,f6283⟩,⟨s6310,f6310⟩] seg6311 valid6311

theorem f6312 : RowForcing.Closed 15 s6312 :=
  checked [⟨s6267,f6267⟩,⟨s6311,f6311⟩] seg6312 valid6312

theorem f6313 : RowForcing.Closed 15 s6313 :=
  checked [⟨s4209,f4209⟩,⟨s6312,f6312⟩] seg6313 valid6313

theorem f6314 : RowForcing.Closed 15 s6314 :=
  checked [] seg6314 valid6314

theorem f6315 : RowForcing.Closed 15 s6315 :=
  checked [] seg6315 valid6315

theorem f6316 : RowForcing.Closed 15 s6316 :=
  checked [] seg6316 valid6316

theorem f6317 : RowForcing.Closed 15 s6317 :=
  checked [] seg6317 valid6317

theorem f6318 : RowForcing.Closed 15 s6318 :=
  checked [⟨s6317,f6317⟩] seg6318 valid6318

theorem f6319 : RowForcing.Closed 15 s6319 :=
  checked [⟨s6318,f6318⟩] seg6319 valid6319

theorem f6320 : RowForcing.Closed 15 s6320 :=
  checked [⟨s6319,f6319⟩] seg6320 valid6320

theorem f6321 : RowForcing.Closed 15 s6321 :=
  checked [⟨s6320,f6320⟩] seg6321 valid6321

theorem f6322 : RowForcing.Closed 15 s6322 :=
  checked [] seg6322 valid6322

theorem f6323 : RowForcing.Closed 15 s6323 :=
  checked [⟨s6321,f6321⟩] seg6323 valid6323

theorem f6324 : RowForcing.Closed 15 s6324 :=
  checked [⟨s6314,f6314⟩,⟨s6315,f6315⟩,⟨s6316,f6316⟩,⟨s6321,f6321⟩,⟨s6322,f6322⟩,⟨s4843,f4843⟩,⟨s6323,f6323⟩] seg6324 valid6324

theorem f6325 : RowForcing.Closed 15 s6325 :=
  checked [⟨s6208,f6208⟩,⟨s6234,f6234⟩,⟨s6265,f6265⟩,⟨s6313,f6313⟩,⟨s6324,f6324⟩] seg6325 valid6325

theorem f6326 : RowForcing.Closed 15 s6326 :=
  checked [] seg6326 valid6326

theorem f6327 : RowForcing.Closed 15 s6327 :=
  checked [⟨s6326,f6326⟩] seg6327 valid6327

theorem f6328 : RowForcing.Closed 15 s6328 :=
  checked [⟨s6327,f6327⟩] seg6328 valid6328

theorem f6329 : RowForcing.Closed 15 s6329 :=
  checked [⟨s6328,f6328⟩] seg6329 valid6329

theorem f6330 : RowForcing.Closed 15 s6330 :=
  checked [⟨s6329,f6329⟩] seg6330 valid6330

theorem f6331 : RowForcing.Closed 15 s6331 :=
  checked [⟨s6330,f6330⟩] seg6331 valid6331

theorem f6332 : RowForcing.Closed 15 s6332 :=
  checked [] seg6332 valid6332

theorem f6333 : RowForcing.Closed 15 s6333 :=
  checked [⟨s5008,f5008⟩] seg6333 valid6333

theorem f6334 : RowForcing.Closed 15 s6334 :=
  checked [⟨s5008,f5008⟩,⟨s6332,f6332⟩,⟨s3861,f3861⟩,⟨s6333,f6333⟩] seg6334 valid6334

theorem f6335 : RowForcing.Closed 15 s6335 :=
  checked [⟨s6331,f6331⟩,⟨s6334,f6334⟩] seg6335 valid6335

theorem f6336 : RowForcing.Closed 15 s6336 :=
  checked [] seg6336 valid6336

theorem f6337 : RowForcing.Closed 15 s6337 :=
  checked [⟨s6336,f6336⟩] seg6337 valid6337

theorem f6338 : RowForcing.Closed 15 s6338 :=
  checked [⟨s6337,f6337⟩] seg6338 valid6338

theorem f6339 : RowForcing.Closed 15 s6339 :=
  checked [⟨s6338,f6338⟩] seg6339 valid6339

theorem f6340 : RowForcing.Closed 15 s6340 :=
  checked [] seg6340 valid6340

theorem f6341 : RowForcing.Closed 15 s6341 :=
  checked [⟨s6340,f6340⟩] seg6341 valid6341

theorem f6342 : RowForcing.Closed 15 s6342 :=
  checked [⟨s6341,f6341⟩] seg6342 valid6342

theorem f6343 : RowForcing.Closed 15 s6343 :=
  checked [] seg6343 valid6343

theorem f6344 : RowForcing.Closed 15 s6344 :=
  checked [⟨s6343,f6343⟩] seg6344 valid6344

theorem f6345 : RowForcing.Closed 15 s6345 :=
  checked [⟨s6342,f6342⟩,⟨s6344,f6344⟩] seg6345 valid6345

theorem f6346 : RowForcing.Closed 15 s6346 :=
  checked [⟨s6345,f6345⟩] seg6346 valid6346

theorem f6347 : RowForcing.Closed 15 s6347 :=
  checked [] seg6347 valid6347

theorem f6348 : RowForcing.Closed 15 s6348 :=
  checked [] seg6348 valid6348

theorem f6349 : RowForcing.Closed 15 s6349 :=
  checked [⟨s6347,f6347⟩,⟨s6348,f6348⟩] seg6349 valid6349

theorem f6350 : RowForcing.Closed 15 s6350 :=
  checked [⟨s6349,f6349⟩] seg6350 valid6350

theorem f6351 : RowForcing.Closed 15 s6351 :=
  checked [⟨s6350,f6350⟩] seg6351 valid6351

theorem f6352 : RowForcing.Closed 15 s6352 :=
  checked [] seg6352 valid6352

theorem f6353 : RowForcing.Closed 15 s6353 :=
  checked [] seg6353 valid6353

theorem f6354 : RowForcing.Closed 15 s6354 :=
  checked [⟨s6352,f6352⟩,⟨s6353,f6353⟩] seg6354 valid6354

theorem f6355 : RowForcing.Closed 15 s6355 :=
  checked [⟨s6354,f6354⟩] seg6355 valid6355

theorem f6356 : RowForcing.Closed 15 s6356 :=
  checked [] seg6356 valid6356

theorem f6357 : RowForcing.Closed 15 s6357 :=
  checked [⟨s6355,f6355⟩,⟨s6356,f6356⟩] seg6357 valid6357

theorem f6358 : RowForcing.Closed 15 s6358 :=
  checked [⟨s6351,f6351⟩,⟨s6354,f6354⟩,⟨s6357,f6357⟩] seg6358 valid6358

theorem f6359 : RowForcing.Closed 15 s6359 :=
  checked [⟨s6351,f6351⟩,⟨s6358,f6358⟩] seg6359 valid6359

theorem f6360 : RowForcing.Closed 15 s6360 :=
  checked [⟨s6339,f6339⟩,⟨s6346,f6346⟩,⟨s6359,f6359⟩] seg6360 valid6360

theorem f6361 : RowForcing.Closed 15 s6361 :=
  checked [⟨s6360,f6360⟩] seg6361 valid6361

theorem f6362 : RowForcing.Closed 15 s6362 :=
  checked [] seg6362 valid6362

theorem f6363 : RowForcing.Closed 15 s6363 :=
  checked [⟨s6362,f6362⟩] seg6363 valid6363

theorem f6364 : RowForcing.Closed 15 s6364 :=
  checked [⟨s6363,f6363⟩] seg6364 valid6364

theorem f6365 : RowForcing.Closed 15 s6365 :=
  checked [⟨s6364,f6364⟩] seg6365 valid6365

theorem f6366 : RowForcing.Closed 15 s6366 :=
  checked [] seg6366 valid6366

theorem f6367 : RowForcing.Closed 15 s6367 :=
  checked [⟨s4707,f4707⟩,⟨s6366,f6366⟩] seg6367 valid6367

theorem f6368 : RowForcing.Closed 15 s6368 :=
  checked [⟨s6365,f6365⟩,⟨s6367,f6367⟩] seg6368 valid6368

theorem f6369 : RowForcing.Closed 15 s6369 :=
  checked [⟨s6368,f6368⟩] seg6369 valid6369

theorem f6370 : RowForcing.Closed 15 s6370 :=
  checked [] seg6370 valid6370

theorem f6371 : RowForcing.Closed 15 s6371 :=
  checked [⟨s6370,f6370⟩] seg6371 valid6371

theorem f6372 : RowForcing.Closed 15 s6372 :=
  checked [] seg6372 valid6372

theorem f6373 : RowForcing.Closed 15 s6373 :=
  checked [⟨s6372,f6372⟩] seg6373 valid6373

theorem f6374 : RowForcing.Closed 15 s6374 :=
  checked [⟨s6373,f6373⟩] seg6374 valid6374

theorem f6375 : RowForcing.Closed 15 s6375 :=
  checked [⟨s6371,f6371⟩,⟨s6374,f6374⟩] seg6375 valid6375

theorem f6376 : RowForcing.Closed 15 s6376 :=
  checked [] seg6376 valid6376

theorem f6377 : RowForcing.Closed 15 s6377 :=
  checked [⟨s6376,f6376⟩] seg6377 valid6377

theorem f6378 : RowForcing.Closed 15 s6378 :=
  checked [] seg6378 valid6378

theorem f6379 : RowForcing.Closed 15 s6379 :=
  checked [⟨s6378,f6378⟩] seg6379 valid6379

theorem f6380 : RowForcing.Closed 15 s6380 :=
  checked [⟨s6375,f6375⟩,⟨s6377,f6377⟩,⟨s6379,f6379⟩] seg6380 valid6380

theorem f6381 : RowForcing.Closed 15 s6381 :=
  checked [⟨s6380,f6380⟩] seg6381 valid6381

theorem f6382 : RowForcing.Closed 15 s6382 :=
  checked [⟨s6381,f6381⟩] seg6382 valid6382

theorem f6383 : RowForcing.Closed 15 s6383 :=
  checked [] seg6383 valid6383

theorem f6384 : RowForcing.Closed 15 s6384 :=
  checked [⟨s6383,f6383⟩] seg6384 valid6384

theorem f6385 : RowForcing.Closed 15 s6385 :=
  checked [⟨s6384,f6384⟩] seg6385 valid6385

theorem f6386 : RowForcing.Closed 15 s6386 :=
  checked [⟨s6385,f6385⟩] seg6386 valid6386

theorem f6387 : RowForcing.Closed 15 s6387 :=
  checked [] seg6387 valid6387

theorem f6388 : RowForcing.Closed 15 s6388 :=
  checked [⟨s4707,f4707⟩,⟨s6387,f6387⟩] seg6388 valid6388

theorem f6389 : RowForcing.Closed 15 s6389 :=
  checked [⟨s6181,f6181⟩,⟨s6382,f6382⟩,⟨s6386,f6386⟩,⟨s6388,f6388⟩] seg6389 valid6389

theorem f6390 : RowForcing.Closed 15 s6390 :=
  checked [⟨s6181,f6181⟩,⟨s6386,f6386⟩,⟨s6389,f6389⟩] seg6390 valid6390

theorem f6391 : RowForcing.Closed 15 s6391 :=
  checked [⟨s6181,f6181⟩,⟨s6382,f6382⟩,⟨s6390,f6390⟩] seg6391 valid6391

theorem f6392 : RowForcing.Closed 15 s6392 :=
  checked [⟨s6361,f6361⟩,⟨s6369,f6369⟩,⟨s6391,f6391⟩] seg6392 valid6392

theorem f6393 : RowForcing.Closed 15 s6393 :=
  checked [] seg6393 valid6393

theorem f6394 : RowForcing.Closed 15 s6394 :=
  checked [⟨s6393,f6393⟩] seg6394 valid6394

theorem f6395 : RowForcing.Closed 15 s6395 :=
  checked [⟨s6394,f6394⟩] seg6395 valid6395

theorem f6396 : RowForcing.Closed 15 s6396 :=
  checked [⟨s6395,f6395⟩] seg6396 valid6396

theorem f6397 : RowForcing.Closed 15 s6397 :=
  checked [] seg6397 valid6397

theorem f6398 : RowForcing.Closed 15 s6398 :=
  checked [⟨s6397,f6397⟩] seg6398 valid6398

theorem f6399 : RowForcing.Closed 15 s6399 :=
  checked [⟨s6396,f6396⟩,⟨s6398,f6398⟩] seg6399 valid6399

theorem f6400 : RowForcing.Closed 15 s6400 :=
  checked [⟨s6396,f6396⟩,⟨s6399,f6399⟩] seg6400 valid6400

theorem f6401 : RowForcing.Closed 15 s6401 :=
  checked [⟨s6400,f6400⟩] seg6401 valid6401

theorem f6402 : RowForcing.Closed 15 s6402 :=
  checked [⟨s6401,f6401⟩] seg6402 valid6402

theorem f6403 : RowForcing.Closed 15 s6403 :=
  checked [] seg6403 valid6403

theorem f6404 : RowForcing.Closed 15 s6404 :=
  checked [⟨s4707,f4707⟩,⟨s6403,f6403⟩] seg6404 valid6404

theorem f6405 : RowForcing.Closed 15 s6405 :=
  checked [⟨s4707,f4707⟩,⟨s6404,f6404⟩] seg6405 valid6405

theorem f6406 : RowForcing.Closed 15 s6406 :=
  checked [⟨s6405,f6405⟩] seg6406 valid6406

theorem f6407 : RowForcing.Closed 15 s6407 :=
  checked [] seg6407 valid6407

theorem f6408 : RowForcing.Closed 15 s6408 :=
  checked [⟨s6407,f6407⟩] seg6408 valid6408

theorem f6409 : RowForcing.Closed 15 s6409 :=
  checked [⟨s6408,f6408⟩] seg6409 valid6409

theorem f6410 : RowForcing.Closed 15 s6410 :=
  checked [] seg6410 valid6410

theorem f6411 : RowForcing.Closed 15 s6411 :=
  checked [⟨s6410,f6410⟩] seg6411 valid6411

theorem f6412 : RowForcing.Closed 15 s6412 :=
  checked [⟨s6181,f6181⟩,⟨s6409,f6409⟩,⟨s6411,f6411⟩] seg6412 valid6412

theorem f6413 : RowForcing.Closed 15 s6413 :=
  checked [⟨s6406,f6406⟩,⟨s6412,f6412⟩] seg6413 valid6413

theorem f6414 : RowForcing.Closed 15 s6414 :=
  checked [⟨s6413,f6413⟩] seg6414 valid6414

theorem f6415 : RowForcing.Closed 15 s6415 :=
  checked [] seg6415 valid6415

theorem f6416 : RowForcing.Closed 15 s6416 :=
  checked [⟨s6415,f6415⟩] seg6416 valid6416

theorem f6417 : RowForcing.Closed 15 s6417 :=
  checked [⟨s6416,f6416⟩] seg6417 valid6417

theorem f6418 : RowForcing.Closed 15 s6418 :=
  checked [⟨s6417,f6417⟩] seg6418 valid6418

theorem f6419 : RowForcing.Closed 15 s6419 :=
  checked [⟨s6418,f6418⟩] seg6419 valid6419

theorem f6420 : RowForcing.Closed 15 s6420 :=
  checked [⟨s6419,f6419⟩] seg6420 valid6420

theorem f6421 : RowForcing.Closed 15 s6421 :=
  checked [⟨s6420,f6420⟩] seg6421 valid6421

theorem f6422 : RowForcing.Closed 15 s6422 :=
  checked [⟨s6421,f6421⟩] seg6422 valid6422

theorem f6423 : RowForcing.Closed 15 s6423 :=
  checked [] seg6423 valid6423

theorem f6424 : RowForcing.Closed 15 s6424 :=
  checked [⟨s6423,f6423⟩] seg6424 valid6424

theorem f6425 : RowForcing.Closed 15 s6425 :=
  checked [⟨s6424,f6424⟩] seg6425 valid6425

theorem f6426 : RowForcing.Closed 15 s6426 :=
  checked [] seg6426 valid6426

theorem f6427 : RowForcing.Closed 15 s6427 :=
  checked [] seg6427 valid6427

theorem f6428 : RowForcing.Closed 15 s6428 :=
  checked [⟨s6426,f6426⟩,⟨s4707,f4707⟩,⟨s6427,f6427⟩] seg6428 valid6428

theorem f6429 : RowForcing.Closed 15 s6429 :=
  checked [⟨s6422,f6422⟩,⟨s6425,f6425⟩,⟨s6428,f6428⟩] seg6429 valid6429

theorem f6430 : RowForcing.Closed 15 s6430 :=
  checked [⟨s6429,f6429⟩] seg6430 valid6430

theorem f6431 : RowForcing.Closed 15 s6431 :=
  checked [⟨s6430,f6430⟩] seg6431 valid6431

theorem f6432 : RowForcing.Closed 15 s6432 :=
  checked [] seg6432 valid6432

theorem f6433 : RowForcing.Closed 15 s6433 :=
  checked [⟨s6432,f6432⟩] seg6433 valid6433

theorem f6434 : RowForcing.Closed 15 s6434 :=
  checked [⟨s6433,f6433⟩] seg6434 valid6434

theorem f6435 : RowForcing.Closed 15 s6435 :=
  checked [⟨s6434,f6434⟩] seg6435 valid6435

theorem f6436 : RowForcing.Closed 15 s6436 :=
  checked [⟨s6435,f6435⟩] seg6436 valid6436

theorem f6437 : RowForcing.Closed 15 s6437 :=
  checked [⟨s6436,f6436⟩] seg6437 valid6437

theorem f6438 : RowForcing.Closed 15 s6438 :=
  checked [⟨s6437,f6437⟩] seg6438 valid6438

theorem f6439 : RowForcing.Closed 15 s6439 :=
  checked [⟨s6438,f6438⟩] seg6439 valid6439

theorem f6440 : RowForcing.Closed 15 s6440 :=
  checked [] seg6440 valid6440

theorem f6441 : RowForcing.Closed 15 s6441 :=
  checked [⟨s6440,f6440⟩] seg6441 valid6441

theorem f6442 : RowForcing.Closed 15 s6442 :=
  checked [⟨s6441,f6441⟩] seg6442 valid6442

theorem f6443 : RowForcing.Closed 15 s6443 :=
  checked [⟨s6442,f6442⟩] seg6443 valid6443

theorem f6444 : RowForcing.Closed 15 s6444 :=
  checked [⟨s6443,f6443⟩] seg6444 valid6444

theorem f6445 : RowForcing.Closed 15 s6445 :=
  checked [] seg6445 valid6445

theorem f6446 : RowForcing.Closed 15 s6446 :=
  checked [] seg6446 valid6446

theorem f6447 : RowForcing.Closed 15 s6447 :=
  checked [⟨s6445,f6445⟩,⟨s4707,f4707⟩,⟨s6446,f6446⟩] seg6447 valid6447

theorem f6448 : RowForcing.Closed 15 s6448 :=
  checked [⟨s6439,f6439⟩,⟨s6444,f6444⟩,⟨s6447,f6447⟩] seg6448 valid6448

theorem f6449 : RowForcing.Closed 15 s6449 :=
  checked [] seg6449 valid6449

theorem f6450 : RowForcing.Closed 15 s6450 :=
  checked [⟨s6449,f6449⟩] seg6450 valid6450

theorem f6451 : RowForcing.Closed 15 s6451 :=
  checked [⟨s6450,f6450⟩] seg6451 valid6451

theorem f6452 : RowForcing.Closed 15 s6452 :=
  checked [⟨s6451,f6451⟩] seg6452 valid6452

theorem f6453 : RowForcing.Closed 15 s6453 :=
  checked [⟨s6452,f6452⟩] seg6453 valid6453

theorem f6454 : RowForcing.Closed 15 s6454 :=
  checked [⟨s6453,f6453⟩] seg6454 valid6454

theorem f6455 : RowForcing.Closed 15 s6455 :=
  checked [⟨s6448,f6448⟩,⟨s6454,f6454⟩] seg6455 valid6455

theorem f6456 : RowForcing.Closed 15 s6456 :=
  checked [⟨s6448,f6448⟩,⟨s6455,f6455⟩] seg6456 valid6456

theorem f6457 : RowForcing.Closed 15 s6457 :=
  checked [] seg6457 valid6457

theorem f6458 : RowForcing.Closed 15 s6458 :=
  checked [⟨s6457,f6457⟩] seg6458 valid6458

theorem f6459 : RowForcing.Closed 15 s6459 :=
  checked [⟨s6458,f6458⟩] seg6459 valid6459

theorem f6460 : RowForcing.Closed 15 s6460 :=
  checked [⟨s6448,f6448⟩,⟨s6459,f6459⟩] seg6460 valid6460

theorem f6461 : RowForcing.Closed 15 s6461 :=
  checked [⟨s6448,f6448⟩,⟨s6460,f6460⟩] seg6461 valid6461

theorem f6462 : RowForcing.Closed 15 s6462 :=
  checked [⟨s6448,f6448⟩] seg6462 valid6462

theorem f6463 : RowForcing.Closed 15 s6463 :=
  checked [] seg6463 valid6463

theorem f6464 : RowForcing.Closed 15 s6464 :=
  checked [⟨s6462,f6462⟩,⟨s4707,f4707⟩,⟨s6463,f6463⟩] seg6464 valid6464

theorem f6465 : RowForcing.Closed 15 s6465 :=
  checked [⟨s6456,f6456⟩,⟨s6461,f6461⟩,⟨s6464,f6464⟩] seg6465 valid6465

theorem f6466 : RowForcing.Closed 15 s6466 :=
  checked [⟨s6431,f6431⟩,⟨s6448,f6448⟩,⟨s6465,f6465⟩] seg6466 valid6466

theorem f6467 : RowForcing.Closed 15 s6467 :=
  checked [⟨s6431,f6431⟩,⟨s6466,f6466⟩] seg6467 valid6467

theorem f6468 : RowForcing.Closed 15 s6468 :=
  checked [⟨s6402,f6402⟩,⟨s6414,f6414⟩,⟨s6467,f6467⟩] seg6468 valid6468

theorem f6469 : RowForcing.Closed 15 s6469 :=
  checked [] seg6469 valid6469

theorem f6470 : RowForcing.Closed 15 s6470 :=
  checked [⟨s6469,f6469⟩] seg6470 valid6470

theorem f6471 : RowForcing.Closed 15 s6471 :=
  checked [⟨s6470,f6470⟩] seg6471 valid6471

theorem f6472 : RowForcing.Closed 15 s6472 :=
  checked [⟨s6471,f6471⟩] seg6472 valid6472

theorem f6473 : RowForcing.Closed 15 s6473 :=
  checked [] seg6473 valid6473

theorem f6474 : RowForcing.Closed 15 s6474 :=
  checked [⟨s5322,f5322⟩,⟨s6473,f6473⟩] seg6474 valid6474

theorem f6475 : RowForcing.Closed 15 s6475 :=
  checked [⟨s6472,f6472⟩,⟨s6474,f6474⟩] seg6475 valid6475

theorem f6476 : RowForcing.Closed 15 s6476 :=
  checked [⟨s6475,f6475⟩] seg6476 valid6476

theorem f6477 : RowForcing.Closed 15 s6477 :=
  checked [⟨s6476,f6476⟩] seg6477 valid6477

theorem f6478 : RowForcing.Closed 15 s6478 :=
  checked [] seg6478 valid6478

theorem f6479 : RowForcing.Closed 15 s6479 :=
  checked [⟨s6478,f6478⟩] seg6479 valid6479

theorem f6480 : RowForcing.Closed 15 s6480 :=
  checked [⟨s6479,f6479⟩] seg6480 valid6480

theorem f6481 : RowForcing.Closed 15 s6481 :=
  checked [⟨s6480,f6480⟩] seg6481 valid6481

theorem f6482 : RowForcing.Closed 15 s6482 :=
  checked [] seg6482 valid6482

theorem f6483 : RowForcing.Closed 15 s6483 :=
  checked [⟨s6482,f6482⟩] seg6483 valid6483

theorem f6484 : RowForcing.Closed 15 s6484 :=
  checked [⟨s6481,f6481⟩,⟨s6483,f6483⟩] seg6484 valid6484

theorem f6485 : RowForcing.Closed 15 s6485 :=
  checked [⟨s6484,f6484⟩] seg6485 valid6485

theorem f6486 : RowForcing.Closed 15 s6486 :=
  checked [⟨s6485,f6485⟩] seg6486 valid6486

theorem f6487 : RowForcing.Closed 15 s6487 :=
  checked [] seg6487 valid6487

theorem f6488 : RowForcing.Closed 15 s6488 :=
  checked [⟨s6487,f6487⟩] seg6488 valid6488

theorem f6489 : RowForcing.Closed 15 s6489 :=
  checked [⟨s6488,f6488⟩] seg6489 valid6489

theorem f6490 : RowForcing.Closed 15 s6490 :=
  checked [⟨s6489,f6489⟩] seg6490 valid6490

theorem f6491 : RowForcing.Closed 15 s6491 :=
  checked [] seg6491 valid6491

theorem f6492 : RowForcing.Closed 15 s6492 :=
  checked [⟨s5322,f5322⟩,⟨s6491,f6491⟩] seg6492 valid6492

theorem f6493 : RowForcing.Closed 15 s6493 :=
  checked [⟨s6490,f6490⟩,⟨s6492,f6492⟩] seg6493 valid6493

theorem f6494 : RowForcing.Closed 15 s6494 :=
  checked [⟨s6477,f6477⟩,⟨s6486,f6486⟩,⟨s6493,f6493⟩] seg6494 valid6494

theorem f6495 : RowForcing.Closed 15 s6495 :=
  checked [⟨s6477,f6477⟩,⟨s6494,f6494⟩] seg6495 valid6495

theorem f6496 : RowForcing.Closed 15 s6496 :=
  checked [⟨s6495,f6495⟩] seg6496 valid6496

theorem f6497 : RowForcing.Closed 15 s6497 :=
  checked [⟨s6496,f6496⟩] seg6497 valid6497

theorem f6498 : RowForcing.Closed 15 s6498 :=
  checked [] seg6498 valid6498

theorem f6499 : RowForcing.Closed 15 s6499 :=
  checked [⟨s6498,f6498⟩] seg6499 valid6499

theorem f6500 : RowForcing.Closed 15 s6500 :=
  checked [⟨s6499,f6499⟩] seg6500 valid6500

theorem f6501 : RowForcing.Closed 15 s6501 :=
  checked [⟨s6500,f6500⟩] seg6501 valid6501

theorem f6502 : RowForcing.Closed 15 s6502 :=
  checked [] seg6502 valid6502

theorem f6503 : RowForcing.Closed 15 s6503 :=
  checked [⟨s6502,f6502⟩] seg6503 valid6503

theorem f6504 : RowForcing.Closed 15 s6504 :=
  checked [⟨s6501,f6501⟩,⟨s6503,f6503⟩] seg6504 valid6504

theorem f6505 : RowForcing.Closed 15 s6505 :=
  checked [⟨s6181,f6181⟩,⟨s6504,f6504⟩] seg6505 valid6505

theorem f6506 : RowForcing.Closed 15 s6506 :=
  checked [⟨s6505,f6505⟩] seg6506 valid6506

theorem f6507 : RowForcing.Closed 15 s6507 :=
  checked [] seg6507 valid6507

theorem f6508 : RowForcing.Closed 15 s6508 :=
  checked [⟨s6507,f6507⟩] seg6508 valid6508

theorem f6509 : RowForcing.Closed 15 s6509 :=
  checked [⟨s6508,f6508⟩] seg6509 valid6509

theorem f6510 : RowForcing.Closed 15 s6510 :=
  checked [⟨s6509,f6509⟩] seg6510 valid6510

theorem f6511 : RowForcing.Closed 15 s6511 :=
  checked [] seg6511 valid6511

theorem f6512 : RowForcing.Closed 15 s6512 :=
  checked [⟨s6510,f6510⟩,⟨s6511,f6511⟩] seg6512 valid6512

theorem f6513 : RowForcing.Closed 15 s6513 :=
  checked [] seg6513 valid6513

theorem f6514 : RowForcing.Closed 15 s6514 :=
  checked [⟨s6513,f6513⟩] seg6514 valid6514

theorem f6515 : RowForcing.Closed 15 s6515 :=
  checked [⟨s6510,f6510⟩,⟨s6512,f6512⟩,⟨s6514,f6514⟩] seg6515 valid6515

theorem f6516 : RowForcing.Closed 15 s6516 :=
  checked [⟨s6510,f6510⟩,⟨s6512,f6512⟩,⟨s6515,f6515⟩] seg6516 valid6516

theorem f6517 : RowForcing.Closed 15 s6517 :=
  checked [⟨s6510,f6510⟩,⟨s6512,f6512⟩,⟨s6516,f6516⟩] seg6517 valid6517

theorem f6518 : RowForcing.Closed 15 s6518 :=
  checked [⟨s6510,f6510⟩,⟨s6512,f6512⟩,⟨s6517,f6517⟩] seg6518 valid6518

theorem f6519 : RowForcing.Closed 15 s6519 :=
  checked [⟨s6518,f6518⟩] seg6519 valid6519

theorem f6520 : RowForcing.Closed 15 s6520 :=
  checked [⟨s6519,f6519⟩] seg6520 valid6520

theorem f6521 : RowForcing.Closed 15 s6521 :=
  checked [] seg6521 valid6521

theorem f6522 : RowForcing.Closed 15 s6522 :=
  checked [⟨s6521,f6521⟩] seg6522 valid6522

end ErdosGyarfas.Rows.K15
