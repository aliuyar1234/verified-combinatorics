import ErdosGyarfas.Rows.K15Data2
import ErdosGyarfas.Rows.K15Proof1

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f296 : RowForcing.Closed 15 s296 :=
  checked [⟨s289,f289⟩,⟨s295,f295⟩] seg296 valid296

theorem f297 : RowForcing.Closed 15 s297 :=
  checked [⟨s289,f289⟩,⟨s296,f296⟩] seg297 valid297

theorem f298 : RowForcing.Closed 15 s298 :=
  checked [⟨s297,f297⟩] seg298 valid298

theorem f299 : RowForcing.Closed 15 s299 :=
  checked [⟨s298,f298⟩] seg299 valid299

theorem f300 : RowForcing.Closed 15 s300 :=
  checked [] seg300 valid300

theorem f301 : RowForcing.Closed 15 s301 :=
  checked [⟨s300,f300⟩] seg301 valid301

theorem f302 : RowForcing.Closed 15 s302 :=
  checked [⟨s301,f301⟩] seg302 valid302

theorem f303 : RowForcing.Closed 15 s303 :=
  checked [⟨s302,f302⟩] seg303 valid303

theorem f304 : RowForcing.Closed 15 s304 :=
  checked [⟨s303,f303⟩] seg304 valid304

theorem f305 : RowForcing.Closed 15 s305 :=
  checked [⟨s304,f304⟩] seg305 valid305

theorem f306 : RowForcing.Closed 15 s306 :=
  checked [] seg306 valid306

theorem f307 : RowForcing.Closed 15 s307 :=
  checked [⟨s306,f306⟩] seg307 valid307

theorem f308 : RowForcing.Closed 15 s308 :=
  checked [⟨s307,f307⟩] seg308 valid308

theorem f309 : RowForcing.Closed 15 s309 :=
  checked [] seg309 valid309

theorem f310 : RowForcing.Closed 15 s310 :=
  checked [⟨s309,f309⟩] seg310 valid310

theorem f311 : RowForcing.Closed 15 s311 :=
  checked [⟨s308,f308⟩,⟨s310,f310⟩] seg311 valid311

theorem f312 : RowForcing.Closed 15 s312 :=
  checked [⟨s305,f305⟩,⟨s311,f311⟩] seg312 valid312

theorem f313 : RowForcing.Closed 15 s313 :=
  checked [⟨s305,f305⟩,⟨s312,f312⟩] seg313 valid313

theorem f314 : RowForcing.Closed 15 s314 :=
  checked [⟨s313,f313⟩] seg314 valid314

theorem f315 : RowForcing.Closed 15 s315 :=
  checked [⟨s314,f314⟩] seg315 valid315

theorem f316 : RowForcing.Closed 15 s316 :=
  checked [] seg316 valid316

theorem f317 : RowForcing.Closed 15 s317 :=
  checked [⟨s316,f316⟩] seg317 valid317

theorem f318 : RowForcing.Closed 15 s318 :=
  checked [⟨s317,f317⟩] seg318 valid318

theorem f319 : RowForcing.Closed 15 s319 :=
  checked [] seg319 valid319

theorem f320 : RowForcing.Closed 15 s320 :=
  checked [⟨s319,f319⟩] seg320 valid320

theorem f321 : RowForcing.Closed 15 s321 :=
  checked [⟨s320,f320⟩] seg321 valid321

theorem f322 : RowForcing.Closed 15 s322 :=
  checked [⟨s321,f321⟩] seg322 valid322

theorem f323 : RowForcing.Closed 15 s323 :=
  checked [⟨s322,f322⟩] seg323 valid323

theorem f324 : RowForcing.Closed 15 s324 :=
  checked [] seg324 valid324

theorem f325 : RowForcing.Closed 15 s325 :=
  checked [⟨s324,f324⟩] seg325 valid325

theorem f326 : RowForcing.Closed 15 s326 :=
  checked [⟨s318,f318⟩,⟨s323,f323⟩,⟨s325,f325⟩] seg326 valid326

theorem f327 : RowForcing.Closed 15 s327 :=
  checked [⟨s318,f318⟩,⟨s323,f323⟩,⟨s326,f326⟩] seg327 valid327

theorem f328 : RowForcing.Closed 15 s328 :=
  checked [⟨s318,f318⟩,⟨s323,f323⟩,⟨s327,f327⟩] seg328 valid328

theorem f329 : RowForcing.Closed 15 s329 :=
  checked [] seg329 valid329

theorem f330 : RowForcing.Closed 15 s330 :=
  checked [⟨s329,f329⟩] seg330 valid330

theorem f331 : RowForcing.Closed 15 s331 :=
  checked [⟨s330,f330⟩] seg331 valid331

theorem f332 : RowForcing.Closed 15 s332 :=
  checked [] seg332 valid332

theorem f333 : RowForcing.Closed 15 s333 :=
  checked [⟨s332,f332⟩] seg333 valid333

theorem f334 : RowForcing.Closed 15 s334 :=
  checked [⟨s331,f331⟩,⟨s333,f333⟩] seg334 valid334

theorem f335 : RowForcing.Closed 15 s335 :=
  checked [⟨s315,f315⟩,⟨s318,f318⟩,⟨s328,f328⟩,⟨s334,f334⟩] seg335 valid335

theorem f336 : RowForcing.Closed 15 s336 :=
  checked [⟨s315,f315⟩,⟨s318,f318⟩,⟨s335,f335⟩] seg336 valid336

theorem f337 : RowForcing.Closed 15 s337 :=
  checked [] seg337 valid337

theorem f338 : RowForcing.Closed 15 s338 :=
  checked [⟨s337,f337⟩] seg338 valid338

theorem f339 : RowForcing.Closed 15 s339 :=
  checked [⟨s338,f338⟩] seg339 valid339

theorem f340 : RowForcing.Closed 15 s340 :=
  checked [⟨s339,f339⟩] seg340 valid340

theorem f341 : RowForcing.Closed 15 s341 :=
  checked [⟨s340,f340⟩] seg341 valid341

theorem f342 : RowForcing.Closed 15 s342 :=
  checked [⟨s341,f341⟩] seg342 valid342

theorem f343 : RowForcing.Closed 15 s343 :=
  checked [] seg343 valid343

theorem f344 : RowForcing.Closed 15 s344 :=
  checked [⟨s343,f343⟩] seg344 valid344

theorem f345 : RowForcing.Closed 15 s345 :=
  checked [⟨s344,f344⟩] seg345 valid345

theorem f346 : RowForcing.Closed 15 s346 :=
  checked [] seg346 valid346

theorem f347 : RowForcing.Closed 15 s347 :=
  checked [⟨s346,f346⟩] seg347 valid347

theorem f348 : RowForcing.Closed 15 s348 :=
  checked [⟨s345,f345⟩,⟨s347,f347⟩] seg348 valid348

theorem f349 : RowForcing.Closed 15 s349 :=
  checked [⟨s342,f342⟩,⟨s348,f348⟩] seg349 valid349

theorem f350 : RowForcing.Closed 15 s350 :=
  checked [⟨s342,f342⟩,⟨s349,f349⟩] seg350 valid350

theorem f351 : RowForcing.Closed 15 s351 :=
  checked [] seg351 valid351

theorem f352 : RowForcing.Closed 15 s352 :=
  checked [⟨s351,f351⟩] seg352 valid352

theorem f353 : RowForcing.Closed 15 s353 :=
  checked [⟨s352,f352⟩] seg353 valid353

theorem f354 : RowForcing.Closed 15 s354 :=
  checked [⟨s353,f353⟩] seg354 valid354

theorem f355 : RowForcing.Closed 15 s355 :=
  checked [⟨s354,f354⟩] seg355 valid355

theorem f356 : RowForcing.Closed 15 s356 :=
  checked [⟨s355,f355⟩] seg356 valid356

theorem f357 : RowForcing.Closed 15 s357 :=
  checked [⟨s350,f350⟩] seg357 valid357

theorem f358 : RowForcing.Closed 15 s358 :=
  checked [⟨s357,f357⟩] seg358 valid358

theorem f359 : RowForcing.Closed 15 s359 :=
  checked [⟨s350,f350⟩] seg359 valid359

theorem f360 : RowForcing.Closed 15 s360 :=
  checked [⟨s358,f358⟩,⟨s359,f359⟩] seg360 valid360

theorem f361 : RowForcing.Closed 15 s361 :=
  checked [⟨s356,f356⟩,⟨s360,f360⟩] seg361 valid361

theorem f362 : RowForcing.Closed 15 s362 :=
  checked [⟨s356,f356⟩,⟨s361,f361⟩] seg362 valid362

theorem f363 : RowForcing.Closed 15 s363 :=
  checked [⟨s315,f315⟩,⟨s336,f336⟩,⟨s350,f350⟩,⟨s362,f362⟩] seg363 valid363

theorem f364 : RowForcing.Closed 15 s364 :=
  checked [⟨s315,f315⟩,⟨s336,f336⟩,⟨s350,f350⟩,⟨s363,f363⟩] seg364 valid364

theorem f365 : RowForcing.Closed 15 s365 :=
  checked [⟨s315,f315⟩,⟨s336,f336⟩,⟨s364,f364⟩] seg365 valid365

theorem f366 : RowForcing.Closed 15 s366 :=
  checked [⟨s299,f299⟩,⟨s315,f315⟩,⟨s365,f365⟩] seg366 valid366

theorem f367 : RowForcing.Closed 15 s367 :=
  checked [⟨s315,f315⟩,⟨s366,f366⟩] seg367 valid367

theorem f368 : RowForcing.Closed 15 s368 :=
  checked [⟨s299,f299⟩,⟨s367,f367⟩] seg368 valid368

theorem f369 : RowForcing.Closed 15 s369 :=
  checked [⟨s368,f368⟩] seg369 valid369

theorem f370 : RowForcing.Closed 15 s370 :=
  checked [⟨s369,f369⟩] seg370 valid370

theorem f371 : RowForcing.Closed 15 s371 :=
  checked [⟨s370,f370⟩] seg371 valid371

theorem f372 : RowForcing.Closed 15 s372 :=
  checked [] seg372 valid372

theorem f373 : RowForcing.Closed 15 s373 :=
  checked [⟨s372,f372⟩] seg373 valid373

theorem f374 : RowForcing.Closed 15 s374 :=
  checked [⟨s373,f373⟩] seg374 valid374

theorem f375 : RowForcing.Closed 15 s375 :=
  checked [⟨s374,f374⟩] seg375 valid375

theorem f376 : RowForcing.Closed 15 s376 :=
  checked [⟨s375,f375⟩] seg376 valid376

theorem f377 : RowForcing.Closed 15 s377 :=
  checked [⟨s376,f376⟩] seg377 valid377

theorem f378 : RowForcing.Closed 15 s378 :=
  checked [] seg378 valid378

theorem f379 : RowForcing.Closed 15 s379 :=
  checked [⟨s378,f378⟩] seg379 valid379

theorem f380 : RowForcing.Closed 15 s380 :=
  checked [⟨s379,f379⟩] seg380 valid380

theorem f381 : RowForcing.Closed 15 s381 :=
  checked [] seg381 valid381

theorem f382 : RowForcing.Closed 15 s382 :=
  checked [⟨s381,f381⟩] seg382 valid382

theorem f383 : RowForcing.Closed 15 s383 :=
  checked [⟨s380,f380⟩,⟨s382,f382⟩] seg383 valid383

theorem f384 : RowForcing.Closed 15 s384 :=
  checked [⟨s377,f377⟩,⟨s383,f383⟩] seg384 valid384

theorem f385 : RowForcing.Closed 15 s385 :=
  checked [⟨s377,f377⟩,⟨s384,f384⟩] seg385 valid385

theorem f386 : RowForcing.Closed 15 s386 :=
  checked [⟨s385,f385⟩] seg386 valid386

theorem f387 : RowForcing.Closed 15 s387 :=
  checked [⟨s386,f386⟩] seg387 valid387

theorem f388 : RowForcing.Closed 15 s388 :=
  checked [] seg388 valid388

theorem f389 : RowForcing.Closed 15 s389 :=
  checked [⟨s388,f388⟩] seg389 valid389

theorem f390 : RowForcing.Closed 15 s390 :=
  checked [⟨s389,f389⟩] seg390 valid390

theorem f391 : RowForcing.Closed 15 s391 :=
  checked [⟨s390,f390⟩] seg391 valid391

theorem f392 : RowForcing.Closed 15 s392 :=
  checked [⟨s391,f391⟩] seg392 valid392

theorem f393 : RowForcing.Closed 15 s393 :=
  checked [⟨s392,f392⟩] seg393 valid393

theorem f394 : RowForcing.Closed 15 s394 :=
  checked [] seg394 valid394

theorem f395 : RowForcing.Closed 15 s395 :=
  checked [⟨s394,f394⟩] seg395 valid395

theorem f396 : RowForcing.Closed 15 s396 :=
  checked [⟨s395,f395⟩] seg396 valid396

theorem f397 : RowForcing.Closed 15 s397 :=
  checked [] seg397 valid397

theorem f398 : RowForcing.Closed 15 s398 :=
  checked [⟨s397,f397⟩] seg398 valid398

theorem f399 : RowForcing.Closed 15 s399 :=
  checked [⟨s396,f396⟩,⟨s398,f398⟩] seg399 valid399

theorem f400 : RowForcing.Closed 15 s400 :=
  checked [⟨s393,f393⟩,⟨s399,f399⟩] seg400 valid400

theorem f401 : RowForcing.Closed 15 s401 :=
  checked [⟨s393,f393⟩,⟨s400,f400⟩] seg401 valid401

theorem f402 : RowForcing.Closed 15 s402 :=
  checked [⟨s401,f401⟩] seg402 valid402

theorem f403 : RowForcing.Closed 15 s403 :=
  checked [⟨s402,f402⟩] seg403 valid403

theorem f404 : RowForcing.Closed 15 s404 :=
  checked [] seg404 valid404

theorem f405 : RowForcing.Closed 15 s405 :=
  checked [⟨s404,f404⟩] seg405 valid405

theorem f406 : RowForcing.Closed 15 s406 :=
  checked [⟨s405,f405⟩] seg406 valid406

theorem f407 : RowForcing.Closed 15 s407 :=
  checked [] seg407 valid407

theorem f408 : RowForcing.Closed 15 s408 :=
  checked [⟨s407,f407⟩] seg408 valid408

theorem f409 : RowForcing.Closed 15 s409 :=
  checked [⟨s408,f408⟩] seg409 valid409

theorem f410 : RowForcing.Closed 15 s410 :=
  checked [⟨s409,f409⟩] seg410 valid410

theorem f411 : RowForcing.Closed 15 s411 :=
  checked [⟨s410,f410⟩] seg411 valid411

theorem f412 : RowForcing.Closed 15 s412 :=
  checked [] seg412 valid412

theorem f413 : RowForcing.Closed 15 s413 :=
  checked [⟨s412,f412⟩] seg413 valid413

theorem f414 : RowForcing.Closed 15 s414 :=
  checked [⟨s406,f406⟩,⟨s411,f411⟩,⟨s413,f413⟩] seg414 valid414

theorem f415 : RowForcing.Closed 15 s415 :=
  checked [⟨s406,f406⟩,⟨s411,f411⟩,⟨s414,f414⟩] seg415 valid415

theorem f416 : RowForcing.Closed 15 s416 :=
  checked [⟨s406,f406⟩,⟨s411,f411⟩,⟨s415,f415⟩] seg416 valid416

theorem f417 : RowForcing.Closed 15 s417 :=
  checked [] seg417 valid417

theorem f418 : RowForcing.Closed 15 s418 :=
  checked [⟨s417,f417⟩] seg418 valid418

theorem f419 : RowForcing.Closed 15 s419 :=
  checked [⟨s418,f418⟩] seg419 valid419

theorem f420 : RowForcing.Closed 15 s420 :=
  checked [] seg420 valid420

theorem f421 : RowForcing.Closed 15 s421 :=
  checked [⟨s420,f420⟩] seg421 valid421

theorem f422 : RowForcing.Closed 15 s422 :=
  checked [⟨s419,f419⟩,⟨s421,f421⟩] seg422 valid422

theorem f423 : RowForcing.Closed 15 s423 :=
  checked [⟨s403,f403⟩,⟨s406,f406⟩,⟨s416,f416⟩,⟨s422,f422⟩] seg423 valid423

theorem f424 : RowForcing.Closed 15 s424 :=
  checked [⟨s403,f403⟩,⟨s406,f406⟩,⟨s423,f423⟩] seg424 valid424

theorem f425 : RowForcing.Closed 15 s425 :=
  checked [] seg425 valid425

theorem f426 : RowForcing.Closed 15 s426 :=
  checked [⟨s425,f425⟩] seg426 valid426

theorem f427 : RowForcing.Closed 15 s427 :=
  checked [⟨s426,f426⟩] seg427 valid427

theorem f428 : RowForcing.Closed 15 s428 :=
  checked [⟨s427,f427⟩] seg428 valid428

theorem f429 : RowForcing.Closed 15 s429 :=
  checked [⟨s428,f428⟩] seg429 valid429

theorem f430 : RowForcing.Closed 15 s430 :=
  checked [⟨s429,f429⟩] seg430 valid430

theorem f431 : RowForcing.Closed 15 s431 :=
  checked [] seg431 valid431

theorem f432 : RowForcing.Closed 15 s432 :=
  checked [⟨s431,f431⟩] seg432 valid432

theorem f433 : RowForcing.Closed 15 s433 :=
  checked [⟨s432,f432⟩] seg433 valid433

theorem f434 : RowForcing.Closed 15 s434 :=
  checked [] seg434 valid434

theorem f435 : RowForcing.Closed 15 s435 :=
  checked [⟨s434,f434⟩] seg435 valid435

theorem f436 : RowForcing.Closed 15 s436 :=
  checked [⟨s433,f433⟩,⟨s435,f435⟩] seg436 valid436

theorem f437 : RowForcing.Closed 15 s437 :=
  checked [⟨s430,f430⟩,⟨s436,f436⟩] seg437 valid437

theorem f438 : RowForcing.Closed 15 s438 :=
  checked [⟨s430,f430⟩,⟨s437,f437⟩] seg438 valid438

theorem f439 : RowForcing.Closed 15 s439 :=
  checked [] seg439 valid439

theorem f440 : RowForcing.Closed 15 s440 :=
  checked [⟨s439,f439⟩] seg440 valid440

theorem f441 : RowForcing.Closed 15 s441 :=
  checked [⟨s440,f440⟩] seg441 valid441

theorem f442 : RowForcing.Closed 15 s442 :=
  checked [⟨s441,f441⟩] seg442 valid442

theorem f443 : RowForcing.Closed 15 s443 :=
  checked [⟨s442,f442⟩] seg443 valid443

theorem f444 : RowForcing.Closed 15 s444 :=
  checked [⟨s443,f443⟩] seg444 valid444

theorem f445 : RowForcing.Closed 15 s445 :=
  checked [⟨s438,f438⟩] seg445 valid445

theorem f446 : RowForcing.Closed 15 s446 :=
  checked [⟨s445,f445⟩] seg446 valid446

theorem f447 : RowForcing.Closed 15 s447 :=
  checked [⟨s438,f438⟩] seg447 valid447

theorem f448 : RowForcing.Closed 15 s448 :=
  checked [⟨s446,f446⟩,⟨s447,f447⟩] seg448 valid448

theorem f449 : RowForcing.Closed 15 s449 :=
  checked [⟨s444,f444⟩,⟨s448,f448⟩] seg449 valid449

theorem f450 : RowForcing.Closed 15 s450 :=
  checked [⟨s444,f444⟩,⟨s449,f449⟩] seg450 valid450

theorem f451 : RowForcing.Closed 15 s451 :=
  checked [⟨s403,f403⟩,⟨s424,f424⟩,⟨s438,f438⟩,⟨s450,f450⟩] seg451 valid451

theorem f452 : RowForcing.Closed 15 s452 :=
  checked [⟨s403,f403⟩,⟨s424,f424⟩,⟨s438,f438⟩,⟨s451,f451⟩] seg452 valid452

theorem f453 : RowForcing.Closed 15 s453 :=
  checked [⟨s403,f403⟩,⟨s424,f424⟩,⟨s452,f452⟩] seg453 valid453

theorem f454 : RowForcing.Closed 15 s454 :=
  checked [⟨s387,f387⟩,⟨s403,f403⟩,⟨s453,f453⟩] seg454 valid454

theorem f455 : RowForcing.Closed 15 s455 :=
  checked [⟨s403,f403⟩,⟨s454,f454⟩] seg455 valid455

theorem f456 : RowForcing.Closed 15 s456 :=
  checked [⟨s387,f387⟩,⟨s455,f455⟩] seg456 valid456

theorem f457 : RowForcing.Closed 15 s457 :=
  checked [⟨s456,f456⟩] seg457 valid457

theorem f458 : RowForcing.Closed 15 s458 :=
  checked [⟨s457,f457⟩] seg458 valid458

theorem f459 : RowForcing.Closed 15 s459 :=
  checked [] seg459 valid459

theorem f460 : RowForcing.Closed 15 s460 :=
  checked [⟨s459,f459⟩] seg460 valid460

theorem f461 : RowForcing.Closed 15 s461 :=
  checked [⟨s460,f460⟩] seg461 valid461

theorem f462 : RowForcing.Closed 15 s462 :=
  checked [⟨s461,f461⟩] seg462 valid462

theorem f463 : RowForcing.Closed 15 s463 :=
  checked [⟨s462,f462⟩] seg463 valid463

theorem f464 : RowForcing.Closed 15 s464 :=
  checked [⟨s463,f463⟩] seg464 valid464

theorem f465 : RowForcing.Closed 15 s465 :=
  checked [] seg465 valid465

theorem f466 : RowForcing.Closed 15 s466 :=
  checked [⟨s465,f465⟩] seg466 valid466

theorem f467 : RowForcing.Closed 15 s467 :=
  checked [⟨s466,f466⟩] seg467 valid467

theorem f468 : RowForcing.Closed 15 s468 :=
  checked [] seg468 valid468

theorem f469 : RowForcing.Closed 15 s469 :=
  checked [⟨s468,f468⟩] seg469 valid469

theorem f470 : RowForcing.Closed 15 s470 :=
  checked [⟨s467,f467⟩,⟨s469,f469⟩] seg470 valid470

theorem f471 : RowForcing.Closed 15 s471 :=
  checked [⟨s464,f464⟩,⟨s470,f470⟩] seg471 valid471

theorem f472 : RowForcing.Closed 15 s472 :=
  checked [⟨s464,f464⟩,⟨s471,f471⟩] seg472 valid472

theorem f473 : RowForcing.Closed 15 s473 :=
  checked [⟨s472,f472⟩] seg473 valid473

theorem f474 : RowForcing.Closed 15 s474 :=
  checked [⟨s473,f473⟩] seg474 valid474

theorem f475 : RowForcing.Closed 15 s475 :=
  checked [] seg475 valid475

theorem f476 : RowForcing.Closed 15 s476 :=
  checked [⟨s475,f475⟩] seg476 valid476

theorem f477 : RowForcing.Closed 15 s477 :=
  checked [⟨s476,f476⟩] seg477 valid477

theorem f478 : RowForcing.Closed 15 s478 :=
  checked [⟨s477,f477⟩] seg478 valid478

theorem f479 : RowForcing.Closed 15 s479 :=
  checked [⟨s478,f478⟩] seg479 valid479

theorem f480 : RowForcing.Closed 15 s480 :=
  checked [⟨s479,f479⟩] seg480 valid480

theorem f481 : RowForcing.Closed 15 s481 :=
  checked [] seg481 valid481

theorem f482 : RowForcing.Closed 15 s482 :=
  checked [⟨s481,f481⟩] seg482 valid482

theorem f483 : RowForcing.Closed 15 s483 :=
  checked [⟨s482,f482⟩] seg483 valid483

theorem f484 : RowForcing.Closed 15 s484 :=
  checked [] seg484 valid484

theorem f485 : RowForcing.Closed 15 s485 :=
  checked [⟨s484,f484⟩] seg485 valid485

theorem f486 : RowForcing.Closed 15 s486 :=
  checked [⟨s483,f483⟩,⟨s485,f485⟩] seg486 valid486

theorem f487 : RowForcing.Closed 15 s487 :=
  checked [⟨s480,f480⟩,⟨s486,f486⟩] seg487 valid487

theorem f488 : RowForcing.Closed 15 s488 :=
  checked [⟨s480,f480⟩,⟨s487,f487⟩] seg488 valid488

theorem f489 : RowForcing.Closed 15 s489 :=
  checked [⟨s488,f488⟩] seg489 valid489

theorem f490 : RowForcing.Closed 15 s490 :=
  checked [⟨s489,f489⟩] seg490 valid490

theorem f491 : RowForcing.Closed 15 s491 :=
  checked [] seg491 valid491

theorem f492 : RowForcing.Closed 15 s492 :=
  checked [⟨s491,f491⟩] seg492 valid492

theorem f493 : RowForcing.Closed 15 s493 :=
  checked [⟨s492,f492⟩] seg493 valid493

end ErdosGyarfas.Rows.K15
