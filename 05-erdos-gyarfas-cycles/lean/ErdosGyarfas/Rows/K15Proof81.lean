import ErdosGyarfas.Rows.K15Data81
import ErdosGyarfas.Rows.K15Proof80

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f17302 : RowForcing.Closed 15 s17302 :=
  checked [] seg17302 valid17302

theorem f17303 : RowForcing.Closed 15 s17303 :=
  checked [⟨s17302,f17302⟩] seg17303 valid17303

theorem f17304 : RowForcing.Closed 15 s17304 :=
  checked [⟨s17303,f17303⟩] seg17304 valid17304

theorem f17305 : RowForcing.Closed 15 s17305 :=
  checked [] seg17305 valid17305

theorem f17306 : RowForcing.Closed 15 s17306 :=
  checked [⟨s17305,f17305⟩] seg17306 valid17306

theorem f17307 : RowForcing.Closed 15 s17307 :=
  checked [⟨s17304,f17304⟩,⟨s17306,f17306⟩] seg17307 valid17307

theorem f17308 : RowForcing.Closed 15 s17308 :=
  checked [⟨s17307,f17307⟩] seg17308 valid17308

theorem f17309 : RowForcing.Closed 15 s17309 :=
  checked [⟨s14649,f14649⟩,⟨s17308,f17308⟩] seg17309 valid17309

theorem f17310 : RowForcing.Closed 15 s17310 :=
  checked [] seg17310 valid17310

theorem f17311 : RowForcing.Closed 15 s17311 :=
  checked [] seg17311 valid17311

theorem f17312 : RowForcing.Closed 15 s17312 :=
  checked [⟨s17311,f17311⟩] seg17312 valid17312

theorem f17313 : RowForcing.Closed 15 s17313 :=
  checked [⟨s17312,f17312⟩] seg17313 valid17313

theorem f17314 : RowForcing.Closed 15 s17314 :=
  checked [] seg17314 valid17314

theorem f17315 : RowForcing.Closed 15 s17315 :=
  checked [⟨s17314,f17314⟩] seg17315 valid17315

theorem f17316 : RowForcing.Closed 15 s17316 :=
  checked [⟨s17313,f17313⟩,⟨s17310,f17310⟩,⟨s17315,f17315⟩] seg17316 valid17316

theorem f17317 : RowForcing.Closed 15 s17317 :=
  checked [⟨s17309,f17309⟩,⟨s17310,f17310⟩,⟨s17316,f17316⟩] seg17317 valid17317

theorem f17318 : RowForcing.Closed 15 s17318 :=
  checked [⟨s17309,f17309⟩,⟨s17317,f17317⟩] seg17318 valid17318

theorem f17319 : RowForcing.Closed 15 s17319 :=
  checked [] seg17319 valid17319

theorem f17320 : RowForcing.Closed 15 s17320 :=
  checked [] seg17320 valid17320

theorem f17321 : RowForcing.Closed 15 s17321 :=
  checked [⟨s17320,f17320⟩] seg17321 valid17321

theorem f17322 : RowForcing.Closed 15 s17322 :=
  checked [⟨s17319,f17319⟩,⟨s17321,f17321⟩] seg17322 valid17322

theorem f17323 : RowForcing.Closed 15 s17323 :=
  checked [⟨s17175,f17175⟩,⟨s17301,f17301⟩,⟨s17318,f17318⟩,⟨s14709,f14709⟩,⟨s17322,f17322⟩] seg17323 valid17323

theorem f17324 : RowForcing.Closed 15 s17324 :=
  checked [⟨s17300,f17300⟩,⟨s14709,f14709⟩,⟨s17301,f17301⟩,⟨s17323,f17323⟩] seg17324 valid17324

theorem f17325 : RowForcing.Closed 15 s17325 :=
  checked [⟨s17324,f17324⟩] seg17325 valid17325

theorem f17326 : RowForcing.Closed 15 s17326 :=
  checked [⟨s13165,f13165⟩,⟨s13764,f13764⟩,⟨s17325,f17325⟩] seg17326 valid17326

theorem f17327 : RowForcing.Closed 15 s17327 :=
  checked [] seg17327 valid17327

theorem f17328 : RowForcing.Closed 15 s17328 :=
  checked [⟨s17198,f17198⟩,⟨s17326,f17326⟩] seg17328 valid17328

theorem f17329 : RowForcing.Closed 15 s17329 :=
  checked [⟨s17328,f17328⟩] seg17329 valid17329

theorem f17330 : RowForcing.Closed 15 s17330 :=
  checked [] seg17330 valid17330

theorem f17331 : RowForcing.Closed 15 s17331 :=
  checked [] seg17331 valid17331

theorem f17332 : RowForcing.Closed 15 s17332 :=
  checked [⟨s17262,f17262⟩,⟨s17330,f17330⟩,⟨s17331,f17331⟩] seg17332 valid17332

theorem f17333 : RowForcing.Closed 15 s17333 :=
  checked [⟨s17327,f17327⟩,⟨s17198,f17198⟩,⟨s17329,f17329⟩,⟨s17326,f17326⟩,⟨s17332,f17332⟩] seg17333 valid17333

theorem f17334 : RowForcing.Closed 15 s17334 :=
  checked [⟨s17198,f17198⟩,⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17333,f17333⟩] seg17334 valid17334

theorem f17335 : RowForcing.Closed 15 s17335 :=
  checked [] seg17335 valid17335

theorem f17336 : RowForcing.Closed 15 s17336 :=
  checked [] seg17336 valid17336

theorem f17337 : RowForcing.Closed 15 s17337 :=
  checked [⟨s17262,f17262⟩,⟨s17335,f17335⟩,⟨s17336,f17336⟩] seg17337 valid17337

theorem f17338 : RowForcing.Closed 15 s17338 :=
  checked [⟨s13195,f13195⟩,⟨s17326,f17326⟩,⟨s17334,f17334⟩,⟨s17337,f17337⟩] seg17338 valid17338

theorem f17339 : RowForcing.Closed 15 s17339 :=
  checked [⟨s17338,f17338⟩] seg17339 valid17339

theorem f17340 : RowForcing.Closed 15 s17340 :=
  checked [⟨s17339,f17339⟩] seg17340 valid17340

theorem f17341 : RowForcing.Closed 15 s17341 :=
  checked [] seg17341 valid17341

theorem f17342 : RowForcing.Closed 15 s17342 :=
  checked [] seg17342 valid17342

theorem f17343 : RowForcing.Closed 15 s17343 :=
  checked [⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17341,f17341⟩,⟨s17342,f17342⟩] seg17343 valid17343

theorem f17344 : RowForcing.Closed 15 s17344 :=
  checked [⟨s17327,f17327⟩,⟨s17198,f17198⟩,⟨s17329,f17329⟩,⟨s17326,f17326⟩,⟨s17343,f17343⟩] seg17344 valid17344

theorem f17345 : RowForcing.Closed 15 s17345 :=
  checked [⟨s17198,f17198⟩,⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17344,f17344⟩] seg17345 valid17345

theorem f17346 : RowForcing.Closed 15 s17346 :=
  checked [] seg17346 valid17346

theorem f17347 : RowForcing.Closed 15 s17347 :=
  checked [] seg17347 valid17347

theorem f17348 : RowForcing.Closed 15 s17348 :=
  checked [⟨s17262,f17262⟩,⟨s17346,f17346⟩,⟨s17347,f17347⟩] seg17348 valid17348

theorem f17349 : RowForcing.Closed 15 s17349 :=
  checked [⟨s13195,f13195⟩,⟨s17326,f17326⟩,⟨s17345,f17345⟩,⟨s17348,f17348⟩] seg17349 valid17349

theorem f17350 : RowForcing.Closed 15 s17350 :=
  checked [⟨s3687,f3687⟩,⟨s17340,f17340⟩,⟨s17349,f17349⟩] seg17350 valid17350

theorem f17351 : RowForcing.Closed 15 s17351 :=
  checked [⟨s3687,f3687⟩,⟨s17340,f17340⟩,⟨s17350,f17350⟩] seg17351 valid17351

theorem f17352 : RowForcing.Closed 15 s17352 :=
  checked [⟨s17326,f17326⟩,⟨s17340,f17340⟩,⟨s17351,f17351⟩] seg17352 valid17352

theorem f17353 : RowForcing.Closed 15 s17353 :=
  checked [⟨s17352,f17352⟩] seg17353 valid17353

theorem f17354 : RowForcing.Closed 15 s17354 :=
  checked [⟨s17353,f17353⟩] seg17354 valid17354

theorem f17355 : RowForcing.Closed 15 s17355 :=
  checked [] seg17355 valid17355

theorem f17356 : RowForcing.Closed 15 s17356 :=
  checked [] seg17356 valid17356

theorem f17357 : RowForcing.Closed 15 s17357 :=
  checked [⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17355,f17355⟩,⟨s17356,f17356⟩] seg17357 valid17357

theorem f17358 : RowForcing.Closed 15 s17358 :=
  checked [⟨s17327,f17327⟩,⟨s17198,f17198⟩,⟨s17329,f17329⟩,⟨s17326,f17326⟩,⟨s17357,f17357⟩] seg17358 valid17358

theorem f17359 : RowForcing.Closed 15 s17359 :=
  checked [⟨s17198,f17198⟩,⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17358,f17358⟩] seg17359 valid17359

theorem f17360 : RowForcing.Closed 15 s17360 :=
  checked [] seg17360 valid17360

theorem f17361 : RowForcing.Closed 15 s17361 :=
  checked [] seg17361 valid17361

theorem f17362 : RowForcing.Closed 15 s17362 :=
  checked [⟨s17262,f17262⟩,⟨s17360,f17360⟩,⟨s17361,f17361⟩] seg17362 valid17362

theorem f17363 : RowForcing.Closed 15 s17363 :=
  checked [⟨s13195,f13195⟩,⟨s17326,f17326⟩,⟨s17359,f17359⟩,⟨s17362,f17362⟩] seg17363 valid17363

theorem f17364 : RowForcing.Closed 15 s17364 :=
  checked [⟨s3687,f3687⟩,⟨s17354,f17354⟩,⟨s17363,f17363⟩] seg17364 valid17364

theorem f17365 : RowForcing.Closed 15 s17365 :=
  checked [⟨s3687,f3687⟩,⟨s17354,f17354⟩,⟨s17364,f17364⟩] seg17365 valid17365

theorem f17366 : RowForcing.Closed 15 s17366 :=
  checked [⟨s3687,f3687⟩,⟨s17354,f17354⟩,⟨s17365,f17365⟩] seg17366 valid17366

theorem f17367 : RowForcing.Closed 15 s17367 :=
  checked [⟨s3687,f3687⟩,⟨s17354,f17354⟩,⟨s17366,f17366⟩] seg17367 valid17367

theorem f17368 : RowForcing.Closed 15 s17368 :=
  checked [⟨s17326,f17326⟩,⟨s17354,f17354⟩,⟨s17367,f17367⟩] seg17368 valid17368

theorem f17369 : RowForcing.Closed 15 s17369 :=
  checked [⟨s17326,f17326⟩,⟨s17354,f17354⟩,⟨s17368,f17368⟩] seg17369 valid17369

theorem f17370 : RowForcing.Closed 15 s17370 :=
  checked [⟨s17326,f17326⟩,⟨s17369,f17369⟩] seg17370 valid17370

theorem f17371 : RowForcing.Closed 15 s17371 :=
  checked [⟨s17326,f17326⟩,⟨s17370,f17370⟩] seg17371 valid17371

theorem f17372 : RowForcing.Closed 15 s17372 :=
  checked [⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17371,f17371⟩] seg17372 valid17372

theorem f17373 : RowForcing.Closed 15 s17373 :=
  checked [] seg17373 valid17373

theorem f17374 : RowForcing.Closed 15 s17374 :=
  checked [⟨s17373,f17373⟩] seg17374 valid17374

theorem f17375 : RowForcing.Closed 15 s17375 :=
  checked [⟨s17374,f17374⟩] seg17375 valid17375

theorem f17376 : RowForcing.Closed 15 s17376 :=
  checked [] seg17376 valid17376

theorem f17377 : RowForcing.Closed 15 s17377 :=
  checked [] seg17377 valid17377

theorem f17378 : RowForcing.Closed 15 s17378 :=
  checked [⟨s17372,f17372⟩,⟨s17376,f17376⟩,⟨s17377,f17377⟩] seg17378 valid17378

theorem f17379 : RowForcing.Closed 15 s17379 :=
  checked [⟨s17378,f17378⟩] seg17379 valid17379

theorem f17380 : RowForcing.Closed 15 s17380 :=
  checked [⟨s17379,f17379⟩] seg17380 valid17380

theorem f17381 : RowForcing.Closed 15 s17381 :=
  checked [] seg17381 valid17381

theorem f17382 : RowForcing.Closed 15 s17382 :=
  checked [] seg17382 valid17382

theorem f17383 : RowForcing.Closed 15 s17383 :=
  checked [⟨s17372,f17372⟩,⟨s17381,f17381⟩,⟨s17382,f17382⟩] seg17383 valid17383

theorem f17384 : RowForcing.Closed 15 s17384 :=
  checked [⟨s3687,f3687⟩,⟨s17380,f17380⟩,⟨s17383,f17383⟩] seg17384 valid17384

theorem f17385 : RowForcing.Closed 15 s17385 :=
  checked [⟨s3687,f3687⟩,⟨s17380,f17380⟩,⟨s17384,f17384⟩] seg17385 valid17385

theorem f17386 : RowForcing.Closed 15 s17386 :=
  checked [⟨s17375,f17375⟩,⟨s17326,f17326⟩,⟨s17380,f17380⟩,⟨s17385,f17385⟩] seg17386 valid17386

theorem f17387 : RowForcing.Closed 15 s17387 :=
  checked [⟨s17375,f17375⟩,⟨s17326,f17326⟩,⟨s17386,f17386⟩] seg17387 valid17387

theorem f17388 : RowForcing.Closed 15 s17388 :=
  checked [⟨s17372,f17372⟩,⟨s17387,f17387⟩] seg17388 valid17388

theorem f17389 : RowForcing.Closed 15 s17389 :=
  checked [⟨s17388,f17388⟩] seg17389 valid17389

theorem f17390 : RowForcing.Closed 15 s17390 :=
  checked [⟨s17262,f17262⟩,⟨s17326,f17326⟩,⟨s17389,f17389⟩] seg17390 valid17390

theorem f17391 : RowForcing.Closed 15 s17391 :=
  checked [⟨s17390,f17390⟩] seg17391 valid17391

theorem f17392 : RowForcing.Closed 15 s17392 :=
  checked [] seg17392 valid17392

theorem f17393 : RowForcing.Closed 15 s17393 :=
  checked [] seg17393 valid17393

theorem f17394 : RowForcing.Closed 15 s17394 :=
  checked [⟨s17262,f17262⟩,⟨s17391,f17391⟩,⟨s17392,f17392⟩,⟨s17393,f17393⟩] seg17394 valid17394

theorem f17395 : RowForcing.Closed 15 s17395 :=
  checked [⟨s13165,f13165⟩,⟨s17391,f17391⟩,⟨s17394,f17394⟩] seg17395 valid17395

theorem f17396 : RowForcing.Closed 15 s17396 :=
  checked [⟨s13764,f13764⟩,⟨s13165,f13165⟩,⟨s17391,f17391⟩,⟨s17395,f17395⟩] seg17396 valid17396

theorem f17397 : RowForcing.Closed 15 s17397 :=
  checked [⟨s13606,f13606⟩,⟨s13165,f13165⟩,⟨s10477,f10477⟩,⟨s17391,f17391⟩,⟨s17396,f17396⟩] seg17397 valid17397

theorem f17398 : RowForcing.Closed 15 s17398 :=
  checked [⟨s13606,f13606⟩,⟨s13764,f13764⟩,⟨s13165,f13165⟩,⟨s17391,f17391⟩,⟨s17397,f17397⟩] seg17398 valid17398

theorem f17399 : RowForcing.Closed 15 s17399 :=
  checked [] seg17399 valid17399

theorem f17400 : RowForcing.Closed 15 s17400 :=
  checked [⟨s10344,f10344⟩,⟨s10285,f10285⟩,⟨s17399,f17399⟩] seg17400 valid17400

theorem f17401 : RowForcing.Closed 15 s17401 :=
  checked [⟨s17400,f17400⟩] seg17401 valid17401

theorem f17402 : RowForcing.Closed 15 s17402 :=
  checked [⟨s17401,f17401⟩] seg17402 valid17402

theorem f17403 : RowForcing.Closed 15 s17403 :=
  checked [] seg17403 valid17403

theorem f17404 : RowForcing.Closed 15 s17404 :=
  checked [⟨s17403,f17403⟩] seg17404 valid17404

theorem f17405 : RowForcing.Closed 15 s17405 :=
  checked [⟨s17404,f17404⟩] seg17405 valid17405

theorem f17406 : RowForcing.Closed 15 s17406 :=
  checked [⟨s17405,f17405⟩] seg17406 valid17406

theorem f17407 : RowForcing.Closed 15 s17407 :=
  checked [⟨s17406,f17406⟩] seg17407 valid17407

theorem f17408 : RowForcing.Closed 15 s17408 :=
  checked [⟨s17407,f17407⟩] seg17408 valid17408

theorem f17409 : RowForcing.Closed 15 s17409 :=
  checked [⟨s10285,f10285⟩,⟨s17408,f17408⟩] seg17409 valid17409

theorem f17410 : RowForcing.Closed 15 s17410 :=
  checked [⟨s17402,f17402⟩,⟨s17408,f17408⟩,⟨s17409,f17409⟩] seg17410 valid17410

theorem f17411 : RowForcing.Closed 15 s17411 :=
  checked [⟨s17402,f17402⟩,⟨s17410,f17410⟩] seg17411 valid17411

theorem f17412 : RowForcing.Closed 15 s17412 :=
  checked [⟨s17411,f17411⟩] seg17412 valid17412

theorem f17413 : RowForcing.Closed 15 s17413 :=
  checked [⟨s14649,f14649⟩,⟨s17412,f17412⟩] seg17413 valid17413

theorem f17414 : RowForcing.Closed 15 s17414 :=
  checked [] seg17414 valid17414

theorem f17415 : RowForcing.Closed 15 s17415 :=
  checked [⟨s17414,f17414⟩] seg17415 valid17415

theorem f17416 : RowForcing.Closed 15 s17416 :=
  checked [⟨s17415,f17415⟩] seg17416 valid17416

theorem f17417 : RowForcing.Closed 15 s17417 :=
  checked [] seg17417 valid17417

theorem f17418 : RowForcing.Closed 15 s17418 :=
  checked [⟨s17417,f17417⟩] seg17418 valid17418

theorem f17419 : RowForcing.Closed 15 s17419 :=
  checked [⟨s17416,f17416⟩,⟨s17418,f17418⟩] seg17419 valid17419

theorem f17420 : RowForcing.Closed 15 s17420 :=
  checked [⟨s17419,f17419⟩] seg17420 valid17420

theorem f17421 : RowForcing.Closed 15 s17421 :=
  checked [⟨s17420,f17420⟩] seg17421 valid17421

theorem f17422 : RowForcing.Closed 15 s17422 :=
  checked [] seg17422 valid17422

theorem f17423 : RowForcing.Closed 15 s17423 :=
  checked [⟨s17422,f17422⟩] seg17423 valid17423

theorem f17424 : RowForcing.Closed 15 s17424 :=
  checked [⟨s17423,f17423⟩] seg17424 valid17424

theorem f17425 : RowForcing.Closed 15 s17425 :=
  checked [] seg17425 valid17425

theorem f17426 : RowForcing.Closed 15 s17426 :=
  checked [⟨s17425,f17425⟩] seg17426 valid17426

theorem f17427 : RowForcing.Closed 15 s17427 :=
  checked [⟨s17424,f17424⟩,⟨s17426,f17426⟩] seg17427 valid17427

theorem f17428 : RowForcing.Closed 15 s17428 :=
  checked [⟨s17421,f17421⟩,⟨s17427,f17427⟩] seg17428 valid17428

theorem f17429 : RowForcing.Closed 15 s17429 :=
  checked [⟨s17421,f17421⟩,⟨s17428,f17428⟩] seg17429 valid17429

theorem f17430 : RowForcing.Closed 15 s17430 :=
  checked [] seg17430 valid17430

theorem f17431 : RowForcing.Closed 15 s17431 :=
  checked [] seg17431 valid17431

theorem f17432 : RowForcing.Closed 15 s17432 :=
  checked [⟨s17431,f17431⟩] seg17432 valid17432

theorem f17433 : RowForcing.Closed 15 s17433 :=
  checked [⟨s17430,f17430⟩,⟨s17432,f17432⟩] seg17433 valid17433

theorem f17434 : RowForcing.Closed 15 s17434 :=
  checked [⟨s17429,f17429⟩,⟨s14709,f14709⟩,⟨s17433,f17433⟩] seg17434 valid17434

theorem f17435 : RowForcing.Closed 15 s17435 :=
  checked [⟨s14709,f14709⟩,⟨s17434,f17434⟩] seg17435 valid17435

theorem f17436 : RowForcing.Closed 15 s17436 :=
  checked [⟨s17413,f17413⟩,⟨s17435,f17435⟩] seg17436 valid17436

theorem f17437 : RowForcing.Closed 15 s17437 :=
  checked [⟨s14649,f14649⟩] seg17437 valid17437

theorem f17438 : RowForcing.Closed 15 s17438 :=
  checked [] seg17438 valid17438

theorem f17439 : RowForcing.Closed 15 s17439 :=
  checked [⟨s17438,f17438⟩] seg17439 valid17439

theorem f17440 : RowForcing.Closed 15 s17440 :=
  checked [⟨s17439,f17439⟩] seg17440 valid17440

theorem f17441 : RowForcing.Closed 15 s17441 :=
  checked [] seg17441 valid17441

theorem f17442 : RowForcing.Closed 15 s17442 :=
  checked [⟨s17441,f17441⟩] seg17442 valid17442

theorem f17443 : RowForcing.Closed 15 s17443 :=
  checked [⟨s17440,f17440⟩,⟨s17442,f17442⟩] seg17443 valid17443

theorem f17444 : RowForcing.Closed 15 s17444 :=
  checked [⟨s17443,f17443⟩] seg17444 valid17444

theorem f17445 : RowForcing.Closed 15 s17445 :=
  checked [⟨s14649,f14649⟩,⟨s17444,f17444⟩] seg17445 valid17445

theorem f17446 : RowForcing.Closed 15 s17446 :=
  checked [] seg17446 valid17446

theorem f17447 : RowForcing.Closed 15 s17447 :=
  checked [] seg17447 valid17447

theorem f17448 : RowForcing.Closed 15 s17448 :=
  checked [⟨s17447,f17447⟩] seg17448 valid17448

theorem f17449 : RowForcing.Closed 15 s17449 :=
  checked [⟨s17448,f17448⟩] seg17449 valid17449

theorem f17450 : RowForcing.Closed 15 s17450 :=
  checked [] seg17450 valid17450

theorem f17451 : RowForcing.Closed 15 s17451 :=
  checked [⟨s17450,f17450⟩] seg17451 valid17451

theorem f17452 : RowForcing.Closed 15 s17452 :=
  checked [⟨s17449,f17449⟩,⟨s17446,f17446⟩,⟨s17451,f17451⟩] seg17452 valid17452

theorem f17453 : RowForcing.Closed 15 s17453 :=
  checked [⟨s17445,f17445⟩,⟨s17446,f17446⟩,⟨s17452,f17452⟩] seg17453 valid17453

theorem f17454 : RowForcing.Closed 15 s17454 :=
  checked [⟨s17445,f17445⟩,⟨s17453,f17453⟩] seg17454 valid17454

theorem f17455 : RowForcing.Closed 15 s17455 :=
  checked [] seg17455 valid17455

theorem f17456 : RowForcing.Closed 15 s17456 :=
  checked [] seg17456 valid17456

theorem f17457 : RowForcing.Closed 15 s17457 :=
  checked [⟨s17456,f17456⟩] seg17457 valid17457

theorem f17458 : RowForcing.Closed 15 s17458 :=
  checked [⟨s17455,f17455⟩,⟨s17457,f17457⟩] seg17458 valid17458

theorem f17459 : RowForcing.Closed 15 s17459 :=
  checked [⟨s17175,f17175⟩,⟨s17437,f17437⟩,⟨s17454,f17454⟩,⟨s14709,f14709⟩,⟨s17458,f17458⟩] seg17459 valid17459

theorem f17460 : RowForcing.Closed 15 s17460 :=
  checked [⟨s17436,f17436⟩,⟨s14709,f14709⟩,⟨s17437,f17437⟩,⟨s17459,f17459⟩] seg17460 valid17460

theorem f17461 : RowForcing.Closed 15 s17461 :=
  checked [⟨s13165,f13165⟩,⟨s13764,f13764⟩,⟨s17327,f17327⟩,⟨s17198,f17198⟩,⟨s17326,f17326⟩,⟨s17398,f17398⟩,⟨s17460,f17460⟩] seg17461 valid17461

theorem f17462 : RowForcing.Closed 15 s17462 :=
  checked [⟨s13165,f13165⟩,⟨s13764,f13764⟩,⟨s17327,f17327⟩,⟨s17198,f17198⟩,⟨s17326,f17326⟩,⟨s17461,f17461⟩] seg17462 valid17462

theorem f17463 : RowForcing.Closed 15 s17463 :=
  checked [] seg17463 valid17463

theorem f17464 : RowForcing.Closed 15 s17464 :=
  checked [⟨s10344,f10344⟩,⟨s10285,f10285⟩,⟨s17463,f17463⟩] seg17464 valid17464

theorem f17465 : RowForcing.Closed 15 s17465 :=
  checked [⟨s17464,f17464⟩] seg17465 valid17465

theorem f17466 : RowForcing.Closed 15 s17466 :=
  checked [⟨s17465,f17465⟩] seg17466 valid17466

theorem f17467 : RowForcing.Closed 15 s17467 :=
  checked [] seg17467 valid17467

theorem f17468 : RowForcing.Closed 15 s17468 :=
  checked [⟨s17467,f17467⟩] seg17468 valid17468

theorem f17469 : RowForcing.Closed 15 s17469 :=
  checked [⟨s17468,f17468⟩] seg17469 valid17469

theorem f17470 : RowForcing.Closed 15 s17470 :=
  checked [⟨s17469,f17469⟩] seg17470 valid17470

theorem f17471 : RowForcing.Closed 15 s17471 :=
  checked [⟨s17470,f17470⟩] seg17471 valid17471

theorem f17472 : RowForcing.Closed 15 s17472 :=
  checked [⟨s17471,f17471⟩] seg17472 valid17472

theorem f17473 : RowForcing.Closed 15 s17473 :=
  checked [⟨s10285,f10285⟩,⟨s17472,f17472⟩] seg17473 valid17473

theorem f17474 : RowForcing.Closed 15 s17474 :=
  checked [⟨s17466,f17466⟩,⟨s17472,f17472⟩,⟨s17473,f17473⟩] seg17474 valid17474

theorem f17475 : RowForcing.Closed 15 s17475 :=
  checked [⟨s17466,f17466⟩,⟨s17474,f17474⟩] seg17475 valid17475

end ErdosGyarfas.Rows.K15
