import ErdosGyarfas.Rows.K16Data2
import ErdosGyarfas.Rows.K16Proof1

namespace ErdosGyarfas.Rows.K16
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f420 : PackedForcing.Closed 16 s420 :=
  checked [⟨s419,f419⟩] seg420 valid420

theorem f421 : PackedForcing.Closed 16 s421 :=
  checked [] seg421 valid421

theorem f422 : PackedForcing.Closed 16 s422 :=
  checked [⟨s421,f421⟩] seg422 valid422

theorem f423 : PackedForcing.Closed 16 s423 :=
  checked [⟨s420,f420⟩,⟨s422,f422⟩] seg423 valid423

theorem f424 : PackedForcing.Closed 16 s424 :=
  checked [⟨s423,f423⟩] seg424 valid424

theorem f425 : PackedForcing.Closed 16 s425 :=
  checked [⟨s424,f424⟩] seg425 valid425

theorem f426 : PackedForcing.Closed 16 s426 :=
  checked [] seg426 valid426

theorem f427 : PackedForcing.Closed 16 s427 :=
  checked [⟨s426,f426⟩] seg427 valid427

theorem f428 : PackedForcing.Closed 16 s428 :=
  checked [] seg428 valid428

theorem f429 : PackedForcing.Closed 16 s429 :=
  checked [⟨s428,f428⟩] seg429 valid429

theorem f430 : PackedForcing.Closed 16 s430 :=
  checked [⟨s429,f429⟩] seg430 valid430

theorem f431 : PackedForcing.Closed 16 s431 :=
  checked [] seg431 valid431

theorem f432 : PackedForcing.Closed 16 s432 :=
  checked [⟨s431,f431⟩] seg432 valid432

theorem f433 : PackedForcing.Closed 16 s433 :=
  checked [⟨s430,f430⟩,⟨s432,f432⟩] seg433 valid433

theorem f434 : PackedForcing.Closed 16 s434 :=
  checked [] seg434 valid434

theorem f435 : PackedForcing.Closed 16 s435 :=
  checked [⟨s434,f434⟩] seg435 valid435

theorem f436 : PackedForcing.Closed 16 s436 :=
  checked [⟨s435,f435⟩] seg436 valid436

theorem f437 : PackedForcing.Closed 16 s437 :=
  checked [] seg437 valid437

theorem f438 : PackedForcing.Closed 16 s438 :=
  checked [⟨s437,f437⟩] seg438 valid438

theorem f439 : PackedForcing.Closed 16 s439 :=
  checked [⟨s438,f438⟩] seg439 valid439

theorem f440 : PackedForcing.Closed 16 s440 :=
  checked [⟨s439,f439⟩] seg440 valid440

theorem f441 : PackedForcing.Closed 16 s441 :=
  checked [⟨s440,f440⟩] seg441 valid441

theorem f442 : PackedForcing.Closed 16 s442 :=
  checked [⟨s441,f441⟩,⟨s436,f436⟩] seg442 valid442

theorem f443 : PackedForcing.Closed 16 s443 :=
  checked [⟨s436,f436⟩,⟨s442,f442⟩] seg443 valid443

theorem f444 : PackedForcing.Closed 16 s444 :=
  checked [⟨s425,f425⟩,⟨s427,f427⟩,⟨s433,f433⟩,⟨s443,f443⟩] seg444 valid444

theorem f445 : PackedForcing.Closed 16 s445 :=
  checked [⟨s425,f425⟩,⟨s427,f427⟩,⟨s433,f433⟩,⟨s444,f444⟩] seg445 valid445

theorem f446 : PackedForcing.Closed 16 s446 :=
  checked [⟨s425,f425⟩,⟨s427,f427⟩,⟨s445,f445⟩] seg446 valid446

theorem f447 : PackedForcing.Closed 16 s447 :=
  checked [⟨s417,f417⟩,⟨s425,f425⟩,⟨s446,f446⟩] seg447 valid447

theorem f448 : PackedForcing.Closed 16 s448 :=
  checked [⟨s425,f425⟩,⟨s447,f447⟩] seg448 valid448

theorem f449 : PackedForcing.Closed 16 s449 :=
  checked [⟨s417,f417⟩,⟨s448,f448⟩] seg449 valid449

theorem f450 : PackedForcing.Closed 16 s450 :=
  checked [⟨s366,f366⟩,⟨s409,f409⟩,⟨s369,f369⟩,⟨s449,f449⟩] seg450 valid450

theorem f451 : PackedForcing.Closed 16 s451 :=
  checked [⟨s366,f366⟩,⟨s369,f369⟩,⟨s409,f409⟩,⟨s450,f450⟩] seg451 valid451

theorem f452 : PackedForcing.Closed 16 s452 :=
  checked [⟨s366,f366⟩,⟨s369,f369⟩,⟨s451,f451⟩] seg452 valid452

theorem f453 : PackedForcing.Closed 16 s453 :=
  checked [⟨s324,f324⟩,⟨s366,f366⟩,⟨s452,f452⟩] seg453 valid453

theorem f454 : PackedForcing.Closed 16 s454 :=
  checked [⟨s366,f366⟩,⟨s453,f453⟩] seg454 valid454

theorem f455 : PackedForcing.Closed 16 s455 :=
  checked [⟨s324,f324⟩,⟨s454,f454⟩] seg455 valid455

theorem f456 : PackedForcing.Closed 16 s456 :=
  checked [⟨s455,f455⟩] seg456 valid456

theorem f457 : PackedForcing.Closed 16 s457 :=
  checked [⟨s456,f456⟩] seg457 valid457

theorem f458 : PackedForcing.Closed 16 s458 :=
  checked [] seg458 valid458

theorem f459 : PackedForcing.Closed 16 s459 :=
  checked [] seg459 valid459

theorem f460 : PackedForcing.Closed 16 s460 :=
  checked [⟨s458,f458⟩,⟨s459,f459⟩] seg460 valid460

theorem f461 : PackedForcing.Closed 16 s461 :=
  checked [⟨s460,f460⟩] seg461 valid461

theorem f462 : PackedForcing.Closed 16 s462 :=
  checked [⟨s461,f461⟩] seg462 valid462

theorem f463 : PackedForcing.Closed 16 s463 :=
  checked [] seg463 valid463

theorem f464 : PackedForcing.Closed 16 s464 :=
  checked [] seg464 valid464

theorem f465 : PackedForcing.Closed 16 s465 :=
  checked [⟨s463,f463⟩,⟨s464,f464⟩] seg465 valid465

theorem f466 : PackedForcing.Closed 16 s466 :=
  checked [⟨s465,f465⟩] seg466 valid466

theorem f467 : PackedForcing.Closed 16 s467 :=
  checked [⟨s466,f466⟩] seg467 valid467

theorem f468 : PackedForcing.Closed 16 s468 :=
  checked [] seg468 valid468

theorem f469 : PackedForcing.Closed 16 s469 :=
  checked [⟨s468,f468⟩] seg469 valid469

theorem f470 : PackedForcing.Closed 16 s470 :=
  checked [⟨s467,f467⟩,⟨s469,f469⟩] seg470 valid470

theorem f471 : PackedForcing.Closed 16 s471 :=
  checked [] seg471 valid471

theorem f472 : PackedForcing.Closed 16 s472 :=
  checked [] seg472 valid472

theorem f473 : PackedForcing.Closed 16 s473 :=
  checked [⟨s471,f471⟩,⟨s472,f472⟩] seg473 valid473

theorem f474 : PackedForcing.Closed 16 s474 :=
  checked [⟨s473,f473⟩] seg474 valid474

theorem f475 : PackedForcing.Closed 16 s475 :=
  checked [] seg475 valid475

theorem f476 : PackedForcing.Closed 16 s476 :=
  checked [⟨s474,f474⟩,⟨s475,f475⟩] seg476 valid476

theorem f477 : PackedForcing.Closed 16 s477 :=
  checked [⟨s467,f467⟩,⟨s473,f473⟩,⟨s470,f470⟩,⟨s476,f476⟩] seg477 valid477

theorem f478 : PackedForcing.Closed 16 s478 :=
  checked [⟨s467,f467⟩,⟨s470,f470⟩,⟨s473,f473⟩,⟨s477,f477⟩] seg478 valid478

theorem f479 : PackedForcing.Closed 16 s479 :=
  checked [⟨s467,f467⟩,⟨s470,f470⟩,⟨s478,f478⟩] seg479 valid479

theorem f480 : PackedForcing.Closed 16 s480 :=
  checked [⟨s462,f462⟩,⟨s467,f467⟩,⟨s479,f479⟩] seg480 valid480

theorem f481 : PackedForcing.Closed 16 s481 :=
  checked [⟨s467,f467⟩,⟨s480,f480⟩] seg481 valid481

theorem f482 : PackedForcing.Closed 16 s482 :=
  checked [⟨s462,f462⟩,⟨s481,f481⟩] seg482 valid482

theorem f483 : PackedForcing.Closed 16 s483 :=
  checked [⟨s482,f482⟩] seg483 valid483

theorem f484 : PackedForcing.Closed 16 s484 :=
  checked [⟨s483,f483⟩] seg484 valid484

theorem f485 : PackedForcing.Closed 16 s485 :=
  checked [] seg485 valid485

theorem f486 : PackedForcing.Closed 16 s486 :=
  checked [] seg486 valid486

theorem f487 : PackedForcing.Closed 16 s487 :=
  checked [⟨s485,f485⟩,⟨s486,f486⟩] seg487 valid487

theorem f488 : PackedForcing.Closed 16 s488 :=
  checked [⟨s487,f487⟩] seg488 valid488

theorem f489 : PackedForcing.Closed 16 s489 :=
  checked [⟨s488,f488⟩] seg489 valid489

theorem f490 : PackedForcing.Closed 16 s490 :=
  checked [] seg490 valid490

theorem f491 : PackedForcing.Closed 16 s491 :=
  checked [] seg491 valid491

theorem f492 : PackedForcing.Closed 16 s492 :=
  checked [⟨s490,f490⟩,⟨s491,f491⟩] seg492 valid492

theorem f493 : PackedForcing.Closed 16 s493 :=
  checked [⟨s492,f492⟩] seg493 valid493

theorem f494 : PackedForcing.Closed 16 s494 :=
  checked [⟨s493,f493⟩] seg494 valid494

theorem f495 : PackedForcing.Closed 16 s495 :=
  checked [] seg495 valid495

theorem f496 : PackedForcing.Closed 16 s496 :=
  checked [] seg496 valid496

theorem f497 : PackedForcing.Closed 16 s497 :=
  checked [⟨s495,f495⟩,⟨s496,f496⟩] seg497 valid497

theorem f498 : PackedForcing.Closed 16 s498 :=
  checked [⟨s494,f494⟩,⟨s497,f497⟩] seg498 valid498

theorem f499 : PackedForcing.Closed 16 s499 :=
  checked [⟨s489,f489⟩,⟨s494,f494⟩,⟨s498,f498⟩] seg499 valid499

theorem f500 : PackedForcing.Closed 16 s500 :=
  checked [⟨s489,f489⟩,⟨s499,f499⟩] seg500 valid500

theorem f501 : PackedForcing.Closed 16 s501 :=
  checked [⟨s500,f500⟩] seg501 valid501

theorem f502 : PackedForcing.Closed 16 s502 :=
  checked [⟨s501,f501⟩] seg502 valid502

theorem f503 : PackedForcing.Closed 16 s503 :=
  checked [] seg503 valid503

theorem f504 : PackedForcing.Closed 16 s504 :=
  checked [] seg504 valid504

theorem f505 : PackedForcing.Closed 16 s505 :=
  checked [⟨s503,f503⟩,⟨s504,f504⟩] seg505 valid505

theorem f506 : PackedForcing.Closed 16 s506 :=
  checked [⟨s505,f505⟩] seg506 valid506

theorem f507 : PackedForcing.Closed 16 s507 :=
  checked [⟨s506,f506⟩] seg507 valid507

theorem f508 : PackedForcing.Closed 16 s508 :=
  checked [] seg508 valid508

theorem f509 : PackedForcing.Closed 16 s509 :=
  checked [] seg509 valid509

theorem f510 : PackedForcing.Closed 16 s510 :=
  checked [⟨s508,f508⟩,⟨s509,f509⟩] seg510 valid510

theorem f511 : PackedForcing.Closed 16 s511 :=
  checked [⟨s510,f510⟩] seg511 valid511

theorem f512 : PackedForcing.Closed 16 s512 :=
  checked [⟨s511,f511⟩] seg512 valid512

theorem f513 : PackedForcing.Closed 16 s513 :=
  checked [] seg513 valid513

theorem f514 : PackedForcing.Closed 16 s514 :=
  checked [⟨s513,f513⟩] seg514 valid514

theorem f515 : PackedForcing.Closed 16 s515 :=
  checked [⟨s512,f512⟩,⟨s514,f514⟩] seg515 valid515

theorem f516 : PackedForcing.Closed 16 s516 :=
  checked [] seg516 valid516

theorem f517 : PackedForcing.Closed 16 s517 :=
  checked [⟨s516,f516⟩] seg517 valid517

theorem f518 : PackedForcing.Closed 16 s518 :=
  checked [⟨s517,f517⟩] seg518 valid518

theorem f519 : PackedForcing.Closed 16 s519 :=
  checked [⟨s507,f507⟩,⟨s512,f512⟩,⟨s518,f518⟩] seg519 valid519

theorem f520 : PackedForcing.Closed 16 s520 :=
  checked [⟨s519,f519⟩] seg520 valid520

theorem f521 : PackedForcing.Closed 16 s521 :=
  checked [] seg521 valid521

theorem f522 : PackedForcing.Closed 16 s522 :=
  checked [⟨s521,f521⟩] seg522 valid522

theorem f523 : PackedForcing.Closed 16 s523 :=
  checked [⟨s520,f520⟩,⟨s522,f522⟩] seg523 valid523

theorem f524 : PackedForcing.Closed 16 s524 :=
  checked [⟨s520,f520⟩,⟨s523,f523⟩] seg524 valid524

theorem f525 : PackedForcing.Closed 16 s525 :=
  checked [⟨s520,f520⟩,⟨s524,f524⟩] seg525 valid525

theorem f526 : PackedForcing.Closed 16 s526 :=
  checked [⟨s520,f520⟩,⟨s525,f525⟩] seg526 valid526

theorem f527 : PackedForcing.Closed 16 s527 :=
  checked [⟨s526,f526⟩] seg527 valid527

theorem f528 : PackedForcing.Closed 16 s528 :=
  checked [] seg528 valid528

theorem f529 : PackedForcing.Closed 16 s529 :=
  checked [⟨s527,f527⟩,⟨s528,f528⟩] seg529 valid529

theorem f530 : PackedForcing.Closed 16 s530 :=
  checked [⟨s512,f512⟩,⟨s526,f526⟩,⟨s515,f515⟩,⟨s529,f529⟩] seg530 valid530

theorem f531 : PackedForcing.Closed 16 s531 :=
  checked [⟨s530,f530⟩] seg531 valid531

theorem f532 : PackedForcing.Closed 16 s532 :=
  checked [] seg532 valid532

theorem f533 : PackedForcing.Closed 16 s533 :=
  checked [⟨s531,f531⟩,⟨s532,f532⟩] seg533 valid533

theorem f534 : PackedForcing.Closed 16 s534 :=
  checked [⟨s512,f512⟩,⟨s530,f530⟩,⟨s515,f515⟩,⟨s533,f533⟩] seg534 valid534

theorem f535 : PackedForcing.Closed 16 s535 :=
  checked [⟨s512,f512⟩,⟨s515,f515⟩,⟨s530,f530⟩,⟨s534,f534⟩] seg535 valid535

theorem f536 : PackedForcing.Closed 16 s536 :=
  checked [⟨s512,f512⟩,⟨s515,f515⟩,⟨s535,f535⟩] seg536 valid536

theorem f537 : PackedForcing.Closed 16 s537 :=
  checked [⟨s507,f507⟩,⟨s512,f512⟩,⟨s536,f536⟩] seg537 valid537

theorem f538 : PackedForcing.Closed 16 s538 :=
  checked [⟨s512,f512⟩,⟨s537,f537⟩] seg538 valid538

theorem f539 : PackedForcing.Closed 16 s539 :=
  checked [⟨s507,f507⟩,⟨s538,f538⟩] seg539 valid539

theorem f540 : PackedForcing.Closed 16 s540 :=
  checked [⟨s502,f502⟩,⟨s539,f539⟩] seg540 valid540

theorem f541 : PackedForcing.Closed 16 s541 :=
  checked [⟨s502,f502⟩,⟨s540,f540⟩] seg541 valid541

theorem f542 : PackedForcing.Closed 16 s542 :=
  checked [⟨s541,f541⟩] seg542 valid542

theorem f543 : PackedForcing.Closed 16 s543 :=
  checked [⟨s502,f502⟩,⟨s542,f542⟩] seg543 valid543

theorem f544 : PackedForcing.Closed 16 s544 :=
  checked [⟨s502,f502⟩,⟨s543,f543⟩] seg544 valid544

theorem f545 : PackedForcing.Closed 16 s545 :=
  checked [] seg545 valid545

theorem f546 : PackedForcing.Closed 16 s546 :=
  checked [⟨s484,f484⟩,⟨s544,f544⟩,⟨s545,f545⟩] seg546 valid546

theorem f547 : PackedForcing.Closed 16 s547 :=
  checked [⟨s546,f546⟩] seg547 valid547

theorem f548 : PackedForcing.Closed 16 s548 :=
  checked [⟨s484,f484⟩,⟨s502,f502⟩,⟨s547,f547⟩] seg548 valid548

theorem f549 : PackedForcing.Closed 16 s549 :=
  checked [⟨s548,f548⟩] seg549 valid549

theorem f550 : PackedForcing.Closed 16 s550 :=
  checked [] seg550 valid550

theorem f551 : PackedForcing.Closed 16 s551 :=
  checked [⟨s484,f484⟩,⟨s549,f549⟩,⟨s544,f544⟩,⟨s550,f550⟩] seg551 valid551

theorem f552 : PackedForcing.Closed 16 s552 :=
  checked [⟨s549,f549⟩,⟨s551,f551⟩] seg552 valid552

theorem f553 : PackedForcing.Closed 16 s553 :=
  checked [⟨s549,f549⟩,⟨s552,f552⟩] seg553 valid553

theorem f554 : PackedForcing.Closed 16 s554 :=
  checked [⟨s549,f549⟩,⟨s553,f553⟩] seg554 valid554

theorem f555 : PackedForcing.Closed 16 s555 :=
  checked [⟨s549,f549⟩,⟨s554,f554⟩] seg555 valid555

theorem f556 : PackedForcing.Closed 16 s556 :=
  checked [] seg556 valid556

theorem f557 : PackedForcing.Closed 16 s557 :=
  checked [] seg557 valid557

theorem f558 : PackedForcing.Closed 16 s558 :=
  checked [⟨s556,f556⟩,⟨s557,f557⟩] seg558 valid558

theorem f559 : PackedForcing.Closed 16 s559 :=
  checked [⟨s502,f502⟩,⟨s555,f555⟩,⟨s544,f544⟩,⟨s558,f558⟩] seg559 valid559

theorem f560 : PackedForcing.Closed 16 s560 :=
  checked [⟨s559,f559⟩] seg560 valid560

theorem f561 : PackedForcing.Closed 16 s561 :=
  checked [⟨s560,f560⟩] seg561 valid561

theorem f562 : PackedForcing.Closed 16 s562 :=
  checked [] seg562 valid562

theorem f563 : PackedForcing.Closed 16 s563 :=
  checked [] seg563 valid563

theorem f564 : PackedForcing.Closed 16 s564 :=
  checked [⟨s562,f562⟩,⟨s563,f563⟩] seg564 valid564

theorem f565 : PackedForcing.Closed 16 s565 :=
  checked [⟨s564,f564⟩] seg565 valid565

theorem f566 : PackedForcing.Closed 16 s566 :=
  checked [⟨s565,f565⟩] seg566 valid566

theorem f567 : PackedForcing.Closed 16 s567 :=
  checked [] seg567 valid567

theorem f568 : PackedForcing.Closed 16 s568 :=
  checked [] seg568 valid568

theorem f569 : PackedForcing.Closed 16 s569 :=
  checked [⟨s567,f567⟩,⟨s568,f568⟩] seg569 valid569

theorem f570 : PackedForcing.Closed 16 s570 :=
  checked [⟨s566,f566⟩,⟨s569,f569⟩] seg570 valid570

theorem f571 : PackedForcing.Closed 16 s571 :=
  checked [⟨s561,f561⟩,⟨s566,f566⟩,⟨s570,f570⟩] seg571 valid571

theorem f572 : PackedForcing.Closed 16 s572 :=
  checked [⟨s561,f561⟩,⟨s571,f571⟩] seg572 valid572

theorem f573 : PackedForcing.Closed 16 s573 :=
  checked [] seg573 valid573

theorem f574 : PackedForcing.Closed 16 s574 :=
  checked [] seg574 valid574

theorem f575 : PackedForcing.Closed 16 s575 :=
  checked [⟨s573,f573⟩,⟨s574,f574⟩] seg575 valid575

theorem f576 : PackedForcing.Closed 16 s576 :=
  checked [⟨s575,f575⟩] seg576 valid576

theorem f577 : PackedForcing.Closed 16 s577 :=
  checked [⟨s576,f576⟩] seg577 valid577

theorem f578 : PackedForcing.Closed 16 s578 :=
  checked [] seg578 valid578

theorem f579 : PackedForcing.Closed 16 s579 :=
  checked [] seg579 valid579

theorem f580 : PackedForcing.Closed 16 s580 :=
  checked [⟨s578,f578⟩,⟨s579,f579⟩] seg580 valid580

theorem f581 : PackedForcing.Closed 16 s581 :=
  checked [⟨s580,f580⟩] seg581 valid581

theorem f582 : PackedForcing.Closed 16 s582 :=
  checked [⟨s581,f581⟩] seg582 valid582

theorem f583 : PackedForcing.Closed 16 s583 :=
  checked [] seg583 valid583

theorem f584 : PackedForcing.Closed 16 s584 :=
  checked [] seg584 valid584

theorem f585 : PackedForcing.Closed 16 s585 :=
  checked [⟨s583,f583⟩,⟨s584,f584⟩] seg585 valid585

theorem f586 : PackedForcing.Closed 16 s586 :=
  checked [⟨s582,f582⟩,⟨s585,f585⟩] seg586 valid586

theorem f587 : PackedForcing.Closed 16 s587 :=
  checked [⟨s577,f577⟩,⟨s582,f582⟩,⟨s586,f586⟩] seg587 valid587

theorem f588 : PackedForcing.Closed 16 s588 :=
  checked [⟨s577,f577⟩,⟨s587,f587⟩] seg588 valid588

theorem f589 : PackedForcing.Closed 16 s589 :=
  checked [⟨s502,f502⟩,⟨s572,f572⟩,⟨s544,f544⟩,⟨s588,f588⟩] seg589 valid589

theorem f590 : PackedForcing.Closed 16 s590 :=
  checked [⟨s502,f502⟩,⟨s544,f544⟩,⟨s572,f572⟩,⟨s589,f589⟩] seg590 valid590

theorem f591 : PackedForcing.Closed 16 s591 :=
  checked [⟨s502,f502⟩,⟨s544,f544⟩,⟨s590,f590⟩] seg591 valid591

theorem f592 : PackedForcing.Closed 16 s592 :=
  checked [⟨s484,f484⟩,⟨s502,f502⟩,⟨s591,f591⟩] seg592 valid592

theorem f593 : PackedForcing.Closed 16 s593 :=
  checked [⟨s502,f502⟩,⟨s592,f592⟩] seg593 valid593

theorem f594 : PackedForcing.Closed 16 s594 :=
  checked [⟨s484,f484⟩,⟨s593,f593⟩] seg594 valid594

theorem f595 : PackedForcing.Closed 16 s595 :=
  checked [⟨s594,f594⟩] seg595 valid595

theorem f596 : PackedForcing.Closed 16 s596 :=
  checked [] seg596 valid596

theorem f597 : PackedForcing.Closed 16 s597 :=
  checked [⟨s596,f596⟩] seg597 valid597

theorem f598 : PackedForcing.Closed 16 s598 :=
  checked [⟨s597,f597⟩] seg598 valid598

theorem f599 : PackedForcing.Closed 16 s599 :=
  checked [] seg599 valid599

theorem f600 : PackedForcing.Closed 16 s600 :=
  checked [⟨s599,f599⟩] seg600 valid600

theorem f601 : PackedForcing.Closed 16 s601 :=
  checked [⟨s598,f598⟩,⟨s600,f600⟩] seg601 valid601

theorem f602 : PackedForcing.Closed 16 s602 :=
  checked [⟨s601,f601⟩] seg602 valid602

theorem f603 : PackedForcing.Closed 16 s603 :=
  checked [⟨s602,f602⟩] seg603 valid603

theorem f604 : PackedForcing.Closed 16 s604 :=
  checked [⟨s603,f603⟩] seg604 valid604

theorem f605 : PackedForcing.Closed 16 s605 :=
  checked [] seg605 valid605

theorem f606 : PackedForcing.Closed 16 s606 :=
  checked [⟨s605,f605⟩] seg606 valid606

theorem f607 : PackedForcing.Closed 16 s607 :=
  checked [⟨s606,f606⟩] seg607 valid607

theorem f608 : PackedForcing.Closed 16 s608 :=
  checked [] seg608 valid608

theorem f609 : PackedForcing.Closed 16 s609 :=
  checked [⟨s608,f608⟩] seg609 valid609

theorem f610 : PackedForcing.Closed 16 s610 :=
  checked [⟨s607,f607⟩,⟨s609,f609⟩] seg610 valid610

theorem f611 : PackedForcing.Closed 16 s611 :=
  checked [⟨s610,f610⟩] seg611 valid611

theorem f612 : PackedForcing.Closed 16 s612 :=
  checked [⟨s611,f611⟩] seg612 valid612

theorem f613 : PackedForcing.Closed 16 s613 :=
  checked [] seg613 valid613

theorem f614 : PackedForcing.Closed 16 s614 :=
  checked [⟨s613,f613⟩] seg614 valid614

theorem f615 : PackedForcing.Closed 16 s615 :=
  checked [⟨s614,f614⟩] seg615 valid615

theorem f616 : PackedForcing.Closed 16 s616 :=
  checked [⟨s615,f615⟩] seg616 valid616

theorem f617 : PackedForcing.Closed 16 s617 :=
  checked [⟨s616,f616⟩] seg617 valid617

theorem f618 : PackedForcing.Closed 16 s618 :=
  checked [] seg618 valid618

theorem f619 : PackedForcing.Closed 16 s619 :=
  checked [⟨s618,f618⟩] seg619 valid619

theorem f620 : PackedForcing.Closed 16 s620 :=
  checked [⟨s619,f619⟩] seg620 valid620

theorem f621 : PackedForcing.Closed 16 s621 :=
  checked [⟨s612,f612⟩,⟨s617,f617⟩,⟨s620,f620⟩] seg621 valid621

theorem f622 : PackedForcing.Closed 16 s622 :=
  checked [⟨s617,f617⟩,⟨s621,f621⟩] seg622 valid622

theorem f623 : PackedForcing.Closed 16 s623 :=
  checked [⟨s612,f612⟩,⟨s622,f622⟩] seg623 valid623

theorem f624 : PackedForcing.Closed 16 s624 :=
  checked [⟨s623,f623⟩] seg624 valid624

theorem f625 : PackedForcing.Closed 16 s625 :=
  checked [⟨s624,f624⟩] seg625 valid625

theorem f626 : PackedForcing.Closed 16 s626 :=
  checked [] seg626 valid626

theorem f627 : PackedForcing.Closed 16 s627 :=
  checked [⟨s626,f626⟩] seg627 valid627

theorem f628 : PackedForcing.Closed 16 s628 :=
  checked [⟨s627,f627⟩] seg628 valid628

theorem f629 : PackedForcing.Closed 16 s629 :=
  checked [⟨s628,f628⟩] seg629 valid629

theorem f630 : PackedForcing.Closed 16 s630 :=
  checked [⟨s629,f629⟩] seg630 valid630

theorem f631 : PackedForcing.Closed 16 s631 :=
  checked [] seg631 valid631

theorem f632 : PackedForcing.Closed 16 s632 :=
  checked [⟨s631,f631⟩] seg632 valid632

theorem f633 : PackedForcing.Closed 16 s633 :=
  checked [⟨s632,f632⟩] seg633 valid633

theorem f634 : PackedForcing.Closed 16 s634 :=
  checked [⟨s625,f625⟩,⟨s630,f630⟩,⟨s633,f633⟩] seg634 valid634

theorem f635 : PackedForcing.Closed 16 s635 :=
  checked [⟨s625,f625⟩,⟨s630,f630⟩,⟨s634,f634⟩] seg635 valid635

theorem f636 : PackedForcing.Closed 16 s636 :=
  checked [⟨s630,f630⟩,⟨s635,f635⟩] seg636 valid636

theorem f637 : PackedForcing.Closed 16 s637 :=
  checked [⟨s630,f630⟩,⟨s636,f636⟩] seg637 valid637

theorem f638 : PackedForcing.Closed 16 s638 :=
  checked [⟨s625,f625⟩,⟨s637,f637⟩] seg638 valid638

theorem f639 : PackedForcing.Closed 16 s639 :=
  checked [⟨s625,f625⟩,⟨s638,f638⟩] seg639 valid639

theorem f640 : PackedForcing.Closed 16 s640 :=
  checked [⟨s639,f639⟩] seg640 valid640

theorem f641 : PackedForcing.Closed 16 s641 :=
  checked [⟨s604,f604⟩,⟨s640,f640⟩] seg641 valid641

theorem f642 : PackedForcing.Closed 16 s642 :=
  checked [⟨s595,f595⟩,⟨s641,f641⟩] seg642 valid642

theorem f643 : PackedForcing.Closed 16 s643 :=
  checked [⟨s457,f457⟩,⟨s642,f642⟩] seg643 valid643

theorem f644 : PackedForcing.Closed 16 s644 :=
  checked [⟨s643,f643⟩] seg644 valid644

theorem f645 : PackedForcing.Closed 16 s645 :=
  checked [⟨s644,f644⟩] seg645 valid645

theorem f646 : PackedForcing.Closed 16 s646 :=
  checked [] seg646 valid646

theorem f647 : PackedForcing.Closed 16 s647 :=
  checked [⟨s646,f646⟩] seg647 valid647

theorem f648 : PackedForcing.Closed 16 s648 :=
  checked [⟨s647,f647⟩] seg648 valid648

theorem f649 : PackedForcing.Closed 16 s649 :=
  checked [] seg649 valid649

theorem f650 : PackedForcing.Closed 16 s650 :=
  checked [⟨s649,f649⟩] seg650 valid650

theorem f651 : PackedForcing.Closed 16 s651 :=
  checked [⟨s648,f648⟩,⟨s650,f650⟩] seg651 valid651

theorem f652 : PackedForcing.Closed 16 s652 :=
  checked [⟨s651,f651⟩] seg652 valid652

theorem f653 : PackedForcing.Closed 16 s653 :=
  checked [⟨s652,f652⟩] seg653 valid653

theorem f654 : PackedForcing.Closed 16 s654 :=
  checked [⟨s653,f653⟩] seg654 valid654

theorem f655 : PackedForcing.Closed 16 s655 :=
  checked [⟨s654,f654⟩] seg655 valid655

theorem f656 : PackedForcing.Closed 16 s656 :=
  checked [⟨s655,f655⟩] seg656 valid656

theorem f657 : PackedForcing.Closed 16 s657 :=
  checked [⟨s656,f656⟩] seg657 valid657

theorem f658 : PackedForcing.Closed 16 s658 :=
  checked [⟨s657,f657⟩] seg658 valid658

theorem f659 : PackedForcing.Closed 16 s659 :=
  checked [] seg659 valid659

theorem f660 : PackedForcing.Closed 16 s660 :=
  checked [⟨s659,f659⟩] seg660 valid660

theorem f661 : PackedForcing.Closed 16 s661 :=
  checked [⟨s660,f660⟩] seg661 valid661

theorem f662 : PackedForcing.Closed 16 s662 :=
  checked [] seg662 valid662

theorem f663 : PackedForcing.Closed 16 s663 :=
  checked [⟨s662,f662⟩] seg663 valid663

theorem f664 : PackedForcing.Closed 16 s664 :=
  checked [⟨s661,f661⟩,⟨s663,f663⟩] seg664 valid664

theorem f665 : PackedForcing.Closed 16 s665 :=
  checked [⟨s664,f664⟩] seg665 valid665

theorem f666 : PackedForcing.Closed 16 s666 :=
  checked [⟨s665,f665⟩] seg666 valid666

theorem f667 : PackedForcing.Closed 16 s667 :=
  checked [⟨s666,f666⟩] seg667 valid667

theorem f668 : PackedForcing.Closed 16 s668 :=
  checked [⟨s667,f667⟩] seg668 valid668

theorem f669 : PackedForcing.Closed 16 s669 :=
  checked [⟨s668,f668⟩] seg669 valid669

theorem f670 : PackedForcing.Closed 16 s670 :=
  checked [] seg670 valid670

theorem f671 : PackedForcing.Closed 16 s671 :=
  checked [⟨s670,f670⟩] seg671 valid671

theorem f672 : PackedForcing.Closed 16 s672 :=
  checked [⟨s671,f671⟩] seg672 valid672

theorem f673 : PackedForcing.Closed 16 s673 :=
  checked [] seg673 valid673

theorem f674 : PackedForcing.Closed 16 s674 :=
  checked [⟨s673,f673⟩] seg674 valid674

theorem f675 : PackedForcing.Closed 16 s675 :=
  checked [⟨s672,f672⟩,⟨s674,f674⟩] seg675 valid675

theorem f676 : PackedForcing.Closed 16 s676 :=
  checked [⟨s669,f669⟩,⟨s675,f675⟩] seg676 valid676

theorem f677 : PackedForcing.Closed 16 s677 :=
  checked [⟨s669,f669⟩,⟨s676,f676⟩] seg677 valid677

theorem f678 : PackedForcing.Closed 16 s678 :=
  checked [⟨s677,f677⟩,⟨s282,f282⟩] seg678 valid678

theorem f679 : PackedForcing.Closed 16 s679 :=
  checked [] seg679 valid679

theorem f680 : PackedForcing.Closed 16 s680 :=
  checked [⟨s679,f679⟩] seg680 valid680

theorem f681 : PackedForcing.Closed 16 s681 :=
  checked [⟨s680,f680⟩] seg681 valid681

theorem f682 : PackedForcing.Closed 16 s682 :=
  checked [] seg682 valid682

theorem f683 : PackedForcing.Closed 16 s683 :=
  checked [⟨s682,f682⟩] seg683 valid683

theorem f684 : PackedForcing.Closed 16 s684 :=
  checked [⟨s681,f681⟩,⟨s683,f683⟩] seg684 valid684

theorem f685 : PackedForcing.Closed 16 s685 :=
  checked [⟨s684,f684⟩] seg685 valid685

theorem f686 : PackedForcing.Closed 16 s686 :=
  checked [⟨s685,f685⟩] seg686 valid686

theorem f687 : PackedForcing.Closed 16 s687 :=
  checked [⟨s686,f686⟩] seg687 valid687

theorem f688 : PackedForcing.Closed 16 s688 :=
  checked [⟨s687,f687⟩] seg688 valid688

theorem f689 : PackedForcing.Closed 16 s689 :=
  checked [] seg689 valid689

theorem f690 : PackedForcing.Closed 16 s690 :=
  checked [⟨s689,f689⟩] seg690 valid690

theorem f691 : PackedForcing.Closed 16 s691 :=
  checked [⟨s690,f690⟩] seg691 valid691

theorem f692 : PackedForcing.Closed 16 s692 :=
  checked [⟨s691,f691⟩] seg692 valid692

theorem f693 : PackedForcing.Closed 16 s693 :=
  checked [⟨s692,f692⟩] seg693 valid693

theorem f694 : PackedForcing.Closed 16 s694 :=
  checked [⟨s692,f692⟩,⟨s693,f693⟩] seg694 valid694

theorem f695 : PackedForcing.Closed 16 s695 :=
  checked [⟨s694,f694⟩] seg695 valid695

theorem f696 : PackedForcing.Closed 16 s696 :=
  checked [⟨s695,f695⟩] seg696 valid696

theorem f697 : PackedForcing.Closed 16 s697 :=
  checked [] seg697 valid697

theorem f698 : PackedForcing.Closed 16 s698 :=
  checked [⟨s697,f697⟩] seg698 valid698

theorem f699 : PackedForcing.Closed 16 s699 :=
  checked [⟨s698,f698⟩] seg699 valid699

theorem f700 : PackedForcing.Closed 16 s700 :=
  checked [⟨s699,f699⟩] seg700 valid700

theorem f701 : PackedForcing.Closed 16 s701 :=
  checked [] seg701 valid701

theorem f702 : PackedForcing.Closed 16 s702 :=
  checked [⟨s701,f701⟩] seg702 valid702

theorem f703 : PackedForcing.Closed 16 s703 :=
  checked [⟨s700,f700⟩,⟨s702,f702⟩] seg703 valid703

theorem f704 : PackedForcing.Closed 16 s704 :=
  checked [⟨s696,f696⟩,⟨s703,f703⟩] seg704 valid704

theorem f705 : PackedForcing.Closed 16 s705 :=
  checked [⟨s704,f704⟩] seg705 valid705

theorem f706 : PackedForcing.Closed 16 s706 :=
  checked [⟨s705,f705⟩] seg706 valid706

theorem f707 : PackedForcing.Closed 16 s707 :=
  checked [] seg707 valid707

theorem f708 : PackedForcing.Closed 16 s708 :=
  checked [⟨s707,f707⟩] seg708 valid708

theorem f709 : PackedForcing.Closed 16 s709 :=
  checked [⟨s708,f708⟩] seg709 valid709

theorem f710 : PackedForcing.Closed 16 s710 :=
  checked [⟨s709,f709⟩] seg710 valid710

theorem f711 : PackedForcing.Closed 16 s711 :=
  checked [⟨s710,f710⟩] seg711 valid711

theorem f712 : PackedForcing.Closed 16 s712 :=
  checked [⟨s710,f710⟩,⟨s711,f711⟩] seg712 valid712

theorem f713 : PackedForcing.Closed 16 s713 :=
  checked [⟨s706,f706⟩,⟨s712,f712⟩] seg713 valid713

theorem f714 : PackedForcing.Closed 16 s714 :=
  checked [⟨s706,f706⟩,⟨s713,f713⟩] seg714 valid714

theorem f715 : PackedForcing.Closed 16 s715 :=
  checked [⟨s714,f714⟩] seg715 valid715

theorem f716 : PackedForcing.Closed 16 s716 :=
  checked [⟨s688,f688⟩,⟨s715,f715⟩] seg716 valid716

theorem f717 : PackedForcing.Closed 16 s717 :=
  checked [⟨s716,f716⟩] seg717 valid717

theorem f718 : PackedForcing.Closed 16 s718 :=
  checked [⟨s717,f717⟩] seg718 valid718

theorem f719 : PackedForcing.Closed 16 s719 :=
  checked [] seg719 valid719

theorem f720 : PackedForcing.Closed 16 s720 :=
  checked [] seg720 valid720

theorem f721 : PackedForcing.Closed 16 s721 :=
  checked [] seg721 valid721

theorem f722 : PackedForcing.Closed 16 s722 :=
  checked [] seg722 valid722

theorem f723 : PackedForcing.Closed 16 s723 :=
  checked [⟨s720,f720⟩,⟨s721,f721⟩,⟨s722,f722⟩] seg723 valid723

theorem f724 : PackedForcing.Closed 16 s724 :=
  checked [⟨s720,f720⟩,⟨s723,f723⟩] seg724 valid724

theorem f725 : PackedForcing.Closed 16 s725 :=
  checked [⟨s719,f719⟩,⟨s724,f724⟩] seg725 valid725

theorem f726 : PackedForcing.Closed 16 s726 :=
  checked [⟨s725,f725⟩] seg726 valid726

theorem f727 : PackedForcing.Closed 16 s727 :=
  checked [] seg727 valid727

theorem f728 : PackedForcing.Closed 16 s728 :=
  checked [] seg728 valid728

theorem f729 : PackedForcing.Closed 16 s729 :=
  checked [⟨s93,f93⟩,⟨s727,f727⟩,⟨s236,f236⟩,⟨s728,f728⟩] seg729 valid729

theorem f730 : PackedForcing.Closed 16 s730 :=
  checked [⟨s729,f729⟩] seg730 valid730

theorem f731 : PackedForcing.Closed 16 s731 :=
  checked [⟨s730,f730⟩] seg731 valid731

theorem f732 : PackedForcing.Closed 16 s732 :=
  checked [] seg732 valid732

theorem f733 : PackedForcing.Closed 16 s733 :=
  checked [] seg733 valid733

theorem f734 : PackedForcing.Closed 16 s734 :=
  checked [⟨s93,f93⟩,⟨s732,f732⟩,⟨s236,f236⟩,⟨s733,f733⟩] seg734 valid734

theorem f735 : PackedForcing.Closed 16 s735 :=
  checked [⟨s734,f734⟩] seg735 valid735

theorem f736 : PackedForcing.Closed 16 s736 :=
  checked [⟨s735,f735⟩] seg736 valid736

theorem f737 : PackedForcing.Closed 16 s737 :=
  checked [] seg737 valid737

theorem f738 : PackedForcing.Closed 16 s738 :=
  checked [⟨s737,f737⟩] seg738 valid738

theorem f739 : PackedForcing.Closed 16 s739 :=
  checked [⟨s738,f738⟩] seg739 valid739

theorem f740 : PackedForcing.Closed 16 s740 :=
  checked [] seg740 valid740

theorem f741 : PackedForcing.Closed 16 s741 :=
  checked [⟨s740,f740⟩] seg741 valid741

theorem f742 : PackedForcing.Closed 16 s742 :=
  checked [⟨s739,f739⟩,⟨s741,f741⟩] seg742 valid742

theorem f743 : PackedForcing.Closed 16 s743 :=
  checked [⟨s736,f736⟩,⟨s742,f742⟩] seg743 valid743

theorem f744 : PackedForcing.Closed 16 s744 :=
  checked [⟨s736,f736⟩,⟨s743,f743⟩] seg744 valid744

theorem f745 : PackedForcing.Closed 16 s745 :=
  checked [⟨s744,f744⟩] seg745 valid745

theorem f746 : PackedForcing.Closed 16 s746 :=
  checked [⟨s736,f736⟩,⟨s745,f745⟩] seg746 valid746

theorem f747 : PackedForcing.Closed 16 s747 :=
  checked [⟨s746,f746⟩] seg747 valid747

theorem f748 : PackedForcing.Closed 16 s748 :=
  checked [⟨s747,f747⟩] seg748 valid748

theorem f749 : PackedForcing.Closed 16 s749 :=
  checked [⟨s736,f736⟩,⟨s748,f748⟩] seg749 valid749

theorem f750 : PackedForcing.Closed 16 s750 :=
  checked [] seg750 valid750

theorem f751 : PackedForcing.Closed 16 s751 :=
  checked [⟨s731,f731⟩,⟨s749,f749⟩,⟨s750,f750⟩] seg751 valid751

theorem f752 : PackedForcing.Closed 16 s752 :=
  checked [⟨s751,f751⟩] seg752 valid752

theorem f753 : PackedForcing.Closed 16 s753 :=
  checked [⟨s752,f752⟩] seg753 valid753

theorem f754 : PackedForcing.Closed 16 s754 :=
  checked [⟨s753,f753⟩] seg754 valid754

theorem f755 : PackedForcing.Closed 16 s755 :=
  checked [⟨s731,f731⟩,⟨s736,f736⟩,⟨s754,f754⟩] seg755 valid755

theorem f756 : PackedForcing.Closed 16 s756 :=
  checked [⟨s755,f755⟩] seg756 valid756

theorem f757 : PackedForcing.Closed 16 s757 :=
  checked [] seg757 valid757

theorem f758 : PackedForcing.Closed 16 s758 :=
  checked [⟨s731,f731⟩,⟨s756,f756⟩,⟨s749,f749⟩,⟨s757,f757⟩] seg758 valid758

theorem f759 : PackedForcing.Closed 16 s759 :=
  checked [⟨s758,f758⟩] seg759 valid759

theorem f760 : PackedForcing.Closed 16 s760 :=
  checked [⟨s759,f759⟩] seg760 valid760

theorem f761 : PackedForcing.Closed 16 s761 :=
  checked [⟨s756,f756⟩,⟨s760,f760⟩] seg761 valid761

theorem f762 : PackedForcing.Closed 16 s762 :=
  checked [⟨s756,f756⟩,⟨s761,f761⟩] seg762 valid762

theorem f763 : PackedForcing.Closed 16 s763 :=
  checked [⟨s756,f756⟩,⟨s762,f762⟩] seg763 valid763

theorem f764 : PackedForcing.Closed 16 s764 :=
  checked [⟨s756,f756⟩,⟨s763,f763⟩] seg764 valid764

theorem f765 : PackedForcing.Closed 16 s765 :=
  checked [] seg765 valid765

theorem f766 : PackedForcing.Closed 16 s766 :=
  checked [] seg766 valid766

theorem f767 : PackedForcing.Closed 16 s767 :=
  checked [⟨s93,f93⟩,⟨s765,f765⟩,⟨s236,f236⟩,⟨s766,f766⟩] seg767 valid767

theorem f768 : PackedForcing.Closed 16 s768 :=
  checked [⟨s736,f736⟩,⟨s764,f764⟩,⟨s749,f749⟩,⟨s767,f767⟩] seg768 valid768

theorem f769 : PackedForcing.Closed 16 s769 :=
  checked [] seg769 valid769

theorem f770 : PackedForcing.Closed 16 s770 :=
  checked [] seg770 valid770

theorem f771 : PackedForcing.Closed 16 s771 :=
  checked [⟨s93,f93⟩,⟨s769,f769⟩,⟨s236,f236⟩,⟨s770,f770⟩] seg771 valid771

theorem f772 : PackedForcing.Closed 16 s772 :=
  checked [⟨s736,f736⟩,⟨s768,f768⟩,⟨s749,f749⟩,⟨s771,f771⟩] seg772 valid772

theorem f773 : PackedForcing.Closed 16 s773 :=
  checked [⟨s736,f736⟩,⟨s749,f749⟩,⟨s768,f768⟩,⟨s772,f772⟩] seg773 valid773

theorem f774 : PackedForcing.Closed 16 s774 :=
  checked [⟨s736,f736⟩,⟨s749,f749⟩,⟨s773,f773⟩] seg774 valid774

theorem f775 : PackedForcing.Closed 16 s775 :=
  checked [⟨s731,f731⟩,⟨s736,f736⟩,⟨s774,f774⟩] seg775 valid775

theorem f776 : PackedForcing.Closed 16 s776 :=
  checked [⟨s736,f736⟩,⟨s775,f775⟩] seg776 valid776

theorem f777 : PackedForcing.Closed 16 s777 :=
  checked [⟨s731,f731⟩,⟨s776,f776⟩] seg777 valid777

theorem f778 : PackedForcing.Closed 16 s778 :=
  checked [⟨s777,f777⟩] seg778 valid778

theorem f779 : PackedForcing.Closed 16 s779 :=
  checked [⟨s778,f778⟩] seg779 valid779

theorem f780 : PackedForcing.Closed 16 s780 :=
  checked [] seg780 valid780

theorem f781 : PackedForcing.Closed 16 s781 :=
  checked [⟨s780,f780⟩] seg781 valid781

theorem f782 : PackedForcing.Closed 16 s782 :=
  checked [⟨s781,f781⟩] seg782 valid782

theorem f783 : PackedForcing.Closed 16 s783 :=
  checked [] seg783 valid783

end ErdosGyarfas.Rows.K16
