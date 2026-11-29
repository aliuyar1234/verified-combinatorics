import ErdosGyarfas.Rows.K17Data256
import ErdosGyarfas.Rows.K17Proof255

namespace ErdosGyarfas.Rows.K17
open PackedForcing
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f86432 : PackedForcing.Closed 17 s86432 :=
  checked [⟨s86431,f86431⟩] seg86432 valid86432

theorem f86433 : PackedForcing.Closed 17 s86433 :=
  checked [⟨s56304,f56304⟩] seg86433 valid86433

theorem f86434 : PackedForcing.Closed 17 s86434 :=
  checked [⟨s86433,f86433⟩,⟨s56304,f56304⟩] seg86434 valid86434

theorem f86435 : PackedForcing.Closed 17 s86435 :=
  checked [⟨s86432,f86432⟩,⟨s86434,f86434⟩] seg86435 valid86435

theorem f86436 : PackedForcing.Closed 17 s86436 :=
  checked [⟨s86429,f86429⟩,⟨s52989,f52989⟩,⟨s86435,f86435⟩] seg86436 valid86436

theorem f86437 : PackedForcing.Closed 17 s86437 :=
  checked [⟨s86436,f86436⟩,⟨s56304,f56304⟩] seg86437 valid86437

theorem f86438 : PackedForcing.Closed 17 s86438 :=
  checked [⟨s86437,f86437⟩,⟨s56304,f56304⟩] seg86438 valid86438

theorem f86439 : PackedForcing.Closed 17 s86439 :=
  checked [⟨s86438,f86438⟩,⟨s56304,f56304⟩] seg86439 valid86439

theorem f86440 : PackedForcing.Closed 17 s86440 :=
  checked [⟨s86438,f86438⟩,⟨s86439,f86439⟩,⟨s56304,f56304⟩] seg86440 valid86440

theorem f86441 : PackedForcing.Closed 17 s86441 :=
  checked [⟨s86432,f86432⟩,⟨s86440,f86440⟩] seg86441 valid86441

theorem f86442 : PackedForcing.Closed 17 s86442 :=
  checked [⟨s86429,f86429⟩,⟨s86441,f86441⟩] seg86442 valid86442

theorem f86443 : PackedForcing.Closed 17 s86443 :=
  checked [⟨s86442,f86442⟩] seg86443 valid86443

theorem f86444 : PackedForcing.Closed 17 s86444 :=
  checked [⟨s80566,f80566⟩] seg86444 valid86444

theorem f86445 : PackedForcing.Closed 17 s86445 :=
  checked [⟨s86444,f86444⟩,⟨s80566,f80566⟩] seg86445 valid86445

theorem f86446 : PackedForcing.Closed 17 s86446 :=
  checked [⟨s86443,f86443⟩,⟨s86445,f86445⟩] seg86446 valid86446

theorem f86447 : PackedForcing.Closed 17 s86447 :=
  checked [⟨s53005,f53005⟩] seg86447 valid86447

theorem f86448 : PackedForcing.Closed 17 s86448 :=
  checked [⟨s52989,f52989⟩,⟨s86447,f86447⟩,⟨s53005,f53005⟩] seg86448 valid86448

theorem f86449 : PackedForcing.Closed 17 s86449 :=
  checked [⟨s86448,f86448⟩] seg86449 valid86449

theorem f86450 : PackedForcing.Closed 17 s86450 :=
  checked [⟨s53005,f53005⟩] seg86450 valid86450

theorem f86451 : PackedForcing.Closed 17 s86451 :=
  checked [⟨s86450,f86450⟩,⟨s53005,f53005⟩] seg86451 valid86451

theorem f86452 : PackedForcing.Closed 17 s86452 :=
  checked [⟨s86451,f86451⟩] seg86452 valid86452

theorem f86453 : PackedForcing.Closed 17 s86453 :=
  checked [⟨s53005,f53005⟩] seg86453 valid86453

theorem f86454 : PackedForcing.Closed 17 s86454 :=
  checked [⟨s86453,f86453⟩,⟨s53005,f53005⟩] seg86454 valid86454

theorem f86455 : PackedForcing.Closed 17 s86455 :=
  checked [⟨s86452,f86452⟩,⟨s86454,f86454⟩] seg86455 valid86455

theorem f86456 : PackedForcing.Closed 17 s86456 :=
  checked [⟨s86455,f86455⟩] seg86456 valid86456

theorem f86457 : PackedForcing.Closed 17 s86457 :=
  checked [⟨s86456,f86456⟩,⟨s53005,f53005⟩] seg86457 valid86457

theorem f86458 : PackedForcing.Closed 17 s86458 :=
  checked [⟨s86449,f86449⟩,⟨s86457,f86457⟩,⟨s53005,f53005⟩] seg86458 valid86458

theorem f86459 : PackedForcing.Closed 17 s86459 :=
  checked [⟨s86458,f86458⟩,⟨s53005,f53005⟩] seg86459 valid86459

theorem f86460 : PackedForcing.Closed 17 s86460 :=
  checked [⟨s86458,f86458⟩,⟨s52989,f52989⟩,⟨s86459,f86459⟩,⟨s53005,f53005⟩] seg86460 valid86460

theorem f86461 : PackedForcing.Closed 17 s86461 :=
  checked [⟨s86449,f86449⟩,⟨s86460,f86460⟩] seg86461 valid86461

theorem f86462 : PackedForcing.Closed 17 s86462 :=
  checked [⟨s86461,f86461⟩] seg86462 valid86462

theorem f86463 : PackedForcing.Closed 17 s86463 :=
  checked [⟨s52989,f52989⟩,⟨s53005,f53005⟩] seg86463 valid86463

theorem f86464 : PackedForcing.Closed 17 s86464 :=
  checked [⟨s52989,f52989⟩,⟨s86463,f86463⟩,⟨s53005,f53005⟩] seg86464 valid86464

theorem f86465 : PackedForcing.Closed 17 s86465 :=
  checked [⟨s86464,f86464⟩] seg86465 valid86465

theorem f86466 : PackedForcing.Closed 17 s86466 :=
  checked [⟨s53005,f53005⟩] seg86466 valid86466

theorem f86467 : PackedForcing.Closed 17 s86467 :=
  checked [⟨s86466,f86466⟩,⟨s53005,f53005⟩] seg86467 valid86467

theorem f86468 : PackedForcing.Closed 17 s86468 :=
  checked [⟨s86465,f86465⟩,⟨s86467,f86467⟩] seg86468 valid86468

theorem f86469 : PackedForcing.Closed 17 s86469 :=
  checked [⟨s86462,f86462⟩,⟨s52989,f52989⟩,⟨s86468,f86468⟩] seg86469 valid86469

theorem f86470 : PackedForcing.Closed 17 s86470 :=
  checked [⟨s86469,f86469⟩,⟨s53005,f53005⟩] seg86470 valid86470

theorem f86471 : PackedForcing.Closed 17 s86471 :=
  checked [⟨s86470,f86470⟩,⟨s53005,f53005⟩] seg86471 valid86471

theorem f86472 : PackedForcing.Closed 17 s86472 :=
  checked [⟨s86471,f86471⟩,⟨s53005,f53005⟩] seg86472 valid86472

theorem f86473 : PackedForcing.Closed 17 s86473 :=
  checked [⟨s86471,f86471⟩,⟨s86472,f86472⟩,⟨s53005,f53005⟩] seg86473 valid86473

theorem f86474 : PackedForcing.Closed 17 s86474 :=
  checked [⟨s86465,f86465⟩,⟨s86473,f86473⟩] seg86474 valid86474

theorem f86475 : PackedForcing.Closed 17 s86475 :=
  checked [⟨s86462,f86462⟩,⟨s86474,f86474⟩] seg86475 valid86475

theorem f86476 : PackedForcing.Closed 17 s86476 :=
  checked [⟨s86475,f86475⟩] seg86476 valid86476

theorem f86477 : PackedForcing.Closed 17 s86477 :=
  checked [⟨s56304,f56304⟩] seg86477 valid86477

theorem f86478 : PackedForcing.Closed 17 s86478 :=
  checked [⟨s52989,f52989⟩,⟨s86477,f86477⟩,⟨s56304,f56304⟩] seg86478 valid86478

theorem f86479 : PackedForcing.Closed 17 s86479 :=
  checked [⟨s86478,f86478⟩] seg86479 valid86479

theorem f86480 : PackedForcing.Closed 17 s86480 :=
  checked [⟨s56304,f56304⟩] seg86480 valid86480

theorem f86481 : PackedForcing.Closed 17 s86481 :=
  checked [⟨s86480,f86480⟩,⟨s56304,f56304⟩] seg86481 valid86481

theorem f86482 : PackedForcing.Closed 17 s86482 :=
  checked [⟨s86481,f86481⟩] seg86482 valid86482

theorem f86483 : PackedForcing.Closed 17 s86483 :=
  checked [⟨s56304,f56304⟩] seg86483 valid86483

theorem f86484 : PackedForcing.Closed 17 s86484 :=
  checked [⟨s86483,f86483⟩,⟨s56304,f56304⟩] seg86484 valid86484

theorem f86485 : PackedForcing.Closed 17 s86485 :=
  checked [⟨s86482,f86482⟩,⟨s86484,f86484⟩] seg86485 valid86485

theorem f86486 : PackedForcing.Closed 17 s86486 :=
  checked [⟨s86485,f86485⟩] seg86486 valid86486

theorem f86487 : PackedForcing.Closed 17 s86487 :=
  checked [⟨s86486,f86486⟩,⟨s56304,f56304⟩] seg86487 valid86487

theorem f86488 : PackedForcing.Closed 17 s86488 :=
  checked [⟨s86479,f86479⟩,⟨s86487,f86487⟩,⟨s56304,f56304⟩] seg86488 valid86488

theorem f86489 : PackedForcing.Closed 17 s86489 :=
  checked [⟨s86488,f86488⟩,⟨s56304,f56304⟩] seg86489 valid86489

theorem f86490 : PackedForcing.Closed 17 s86490 :=
  checked [⟨s86488,f86488⟩,⟨s52989,f52989⟩,⟨s86489,f86489⟩,⟨s56304,f56304⟩] seg86490 valid86490

theorem f86491 : PackedForcing.Closed 17 s86491 :=
  checked [⟨s86479,f86479⟩,⟨s86490,f86490⟩] seg86491 valid86491

theorem f86492 : PackedForcing.Closed 17 s86492 :=
  checked [⟨s86491,f86491⟩] seg86492 valid86492

theorem f86493 : PackedForcing.Closed 17 s86493 :=
  checked [⟨s52989,f52989⟩,⟨s56304,f56304⟩] seg86493 valid86493

theorem f86494 : PackedForcing.Closed 17 s86494 :=
  checked [⟨s52989,f52989⟩,⟨s86493,f86493⟩,⟨s56304,f56304⟩] seg86494 valid86494

theorem f86495 : PackedForcing.Closed 17 s86495 :=
  checked [⟨s86494,f86494⟩] seg86495 valid86495

theorem f86496 : PackedForcing.Closed 17 s86496 :=
  checked [⟨s56304,f56304⟩] seg86496 valid86496

theorem f86497 : PackedForcing.Closed 17 s86497 :=
  checked [⟨s86496,f86496⟩,⟨s56304,f56304⟩] seg86497 valid86497

theorem f86498 : PackedForcing.Closed 17 s86498 :=
  checked [⟨s86495,f86495⟩,⟨s86497,f86497⟩] seg86498 valid86498

theorem f86499 : PackedForcing.Closed 17 s86499 :=
  checked [⟨s86492,f86492⟩,⟨s52989,f52989⟩,⟨s86498,f86498⟩] seg86499 valid86499

theorem f86500 : PackedForcing.Closed 17 s86500 :=
  checked [⟨s86499,f86499⟩,⟨s56304,f56304⟩] seg86500 valid86500

theorem f86501 : PackedForcing.Closed 17 s86501 :=
  checked [⟨s86500,f86500⟩,⟨s56304,f56304⟩] seg86501 valid86501

theorem f86502 : PackedForcing.Closed 17 s86502 :=
  checked [⟨s86501,f86501⟩,⟨s56304,f56304⟩] seg86502 valid86502

theorem f86503 : PackedForcing.Closed 17 s86503 :=
  checked [⟨s86501,f86501⟩,⟨s86502,f86502⟩,⟨s56304,f56304⟩] seg86503 valid86503

theorem f86504 : PackedForcing.Closed 17 s86504 :=
  checked [⟨s86495,f86495⟩,⟨s86503,f86503⟩] seg86504 valid86504

theorem f86505 : PackedForcing.Closed 17 s86505 :=
  checked [⟨s86492,f86492⟩,⟨s86504,f86504⟩] seg86505 valid86505

theorem f86506 : PackedForcing.Closed 17 s86506 :=
  checked [⟨s86476,f86476⟩,⟨s52995,f52995⟩,⟨s86505,f86505⟩] seg86506 valid86506

theorem f86507 : PackedForcing.Closed 17 s86507 :=
  checked [⟨s80566,f80566⟩] seg86507 valid86507

theorem f86508 : PackedForcing.Closed 17 s86508 :=
  checked [⟨s86507,f86507⟩,⟨s80566,f80566⟩] seg86508 valid86508

theorem f86509 : PackedForcing.Closed 17 s86509 :=
  checked [⟨s86508,f86508⟩] seg86509 valid86509

theorem f86510 : PackedForcing.Closed 17 s86510 :=
  checked [⟨s80566,f80566⟩] seg86510 valid86510

theorem f86511 : PackedForcing.Closed 17 s86511 :=
  checked [⟨s86510,f86510⟩,⟨s80566,f80566⟩] seg86511 valid86511

theorem f86512 : PackedForcing.Closed 17 s86512 :=
  checked [⟨s86509,f86509⟩,⟨s86511,f86511⟩] seg86512 valid86512

theorem f86513 : PackedForcing.Closed 17 s86513 :=
  checked [⟨s80566,f80566⟩] seg86513 valid86513

theorem f86514 : PackedForcing.Closed 17 s86514 :=
  checked [⟨s80566,f80566⟩] seg86514 valid86514

theorem f86515 : PackedForcing.Closed 17 s86515 :=
  checked [⟨s86514,f86514⟩,⟨s80566,f80566⟩] seg86515 valid86515

theorem f86516 : PackedForcing.Closed 17 s86516 :=
  checked [⟨s86513,f86513⟩,⟨s86446,f86446⟩,⟨s86515,f86515⟩] seg86516 valid86516

theorem f86517 : PackedForcing.Closed 17 s86517 :=
  checked [⟨s80566,f80566⟩] seg86517 valid86517

theorem f86518 : PackedForcing.Closed 17 s86518 :=
  checked [⟨s80566,f80566⟩] seg86518 valid86518

theorem f86519 : PackedForcing.Closed 17 s86519 :=
  checked [⟨s86518,f86518⟩,⟨s80566,f80566⟩] seg86519 valid86519

theorem f86520 : PackedForcing.Closed 17 s86520 :=
  checked [⟨s86506,f86506⟩,⟨s86446,f86446⟩,⟨s86516,f86516⟩,⟨s86517,f86517⟩,⟨s86519,f86519⟩] seg86520 valid86520

theorem f86521 : PackedForcing.Closed 17 s86521 :=
  checked [⟨s80566,f80566⟩] seg86521 valid86521

theorem f86522 : PackedForcing.Closed 17 s86522 :=
  checked [⟨s86521,f86521⟩,⟨s80566,f80566⟩] seg86522 valid86522

theorem f86523 : PackedForcing.Closed 17 s86523 :=
  checked [⟨s86520,f86520⟩,⟨s86522,f86522⟩] seg86523 valid86523

theorem f86524 : PackedForcing.Closed 17 s86524 :=
  checked [⟨s80566,f80566⟩] seg86524 valid86524

theorem f86525 : PackedForcing.Closed 17 s86525 :=
  checked [⟨s86520,f86520⟩,⟨s86524,f86524⟩,⟨s80566,f80566⟩] seg86525 valid86525

theorem f86526 : PackedForcing.Closed 17 s86526 :=
  checked [⟨s86512,f86512⟩,⟨s86520,f86520⟩,⟨s86525,f86525⟩] seg86526 valid86526

theorem f86527 : PackedForcing.Closed 17 s86527 :=
  checked [⟨s80566,f80566⟩] seg86527 valid86527

theorem f86528 : PackedForcing.Closed 17 s86528 :=
  checked [⟨s86520,f86520⟩,⟨s86527,f86527⟩,⟨s80566,f80566⟩] seg86528 valid86528

theorem f86529 : PackedForcing.Closed 17 s86529 :=
  checked [⟨s86512,f86512⟩,⟨s86383,f86383⟩,⟨s86520,f86520⟩,⟨s86506,f86506⟩,⟨s86523,f86523⟩,⟨s86526,f86526⟩,⟨s86528,f86528⟩] seg86529 valid86529

theorem f86530 : PackedForcing.Closed 17 s86530 :=
  checked [⟨s85512,f85512⟩,⟨s86383,f86383⟩,⟨s86413,f86413⟩,⟨s86446,f86446⟩,⟨s86137,f86137⟩,⟨s86506,f86506⟩,⟨s86529,f86529⟩] seg86530 valid86530

theorem f86531 : PackedForcing.Closed 17 s86531 :=
  checked [⟨s80566,f80566⟩] seg86531 valid86531

theorem f86532 : PackedForcing.Closed 17 s86532 :=
  checked [⟨s86531,f86531⟩,⟨s80566,f80566⟩] seg86532 valid86532

theorem f86533 : PackedForcing.Closed 17 s86533 :=
  checked [⟨s86532,f86532⟩] seg86533 valid86533

theorem f86534 : PackedForcing.Closed 17 s86534 :=
  checked [] seg86534 valid86534

theorem f86535 : PackedForcing.Closed 17 s86535 :=
  checked [⟨s86534,f86534⟩] seg86535 valid86535

theorem f86536 : PackedForcing.Closed 17 s86536 :=
  checked [⟨s86535,f86535⟩] seg86536 valid86536

theorem f86537 : PackedForcing.Closed 17 s86537 :=
  checked [] seg86537 valid86537

theorem f86538 : PackedForcing.Closed 17 s86538 :=
  checked [⟨s86537,f86537⟩] seg86538 valid86538

theorem f86539 : PackedForcing.Closed 17 s86539 :=
  checked [⟨s86536,f86536⟩,⟨s86538,f86538⟩] seg86539 valid86539

theorem f86540 : PackedForcing.Closed 17 s86540 :=
  checked [⟨s86533,f86533⟩,⟨s86539,f86539⟩] seg86540 valid86540

theorem f86541 : PackedForcing.Closed 17 s86541 :=
  checked [⟨s80566,f80566⟩] seg86541 valid86541

theorem f86542 : PackedForcing.Closed 17 s86542 :=
  checked [⟨s86541,f86541⟩,⟨s80566,f80566⟩] seg86542 valid86542

theorem f86543 : PackedForcing.Closed 17 s86543 :=
  checked [⟨s86542,f86542⟩] seg86543 valid86543

theorem f86544 : PackedForcing.Closed 17 s86544 :=
  checked [] seg86544 valid86544

theorem f86545 : PackedForcing.Closed 17 s86545 :=
  checked [⟨s86544,f86544⟩] seg86545 valid86545

theorem f86546 : PackedForcing.Closed 17 s86546 :=
  checked [⟨s86545,f86545⟩] seg86546 valid86546

theorem f86547 : PackedForcing.Closed 17 s86547 :=
  checked [] seg86547 valid86547

theorem f86548 : PackedForcing.Closed 17 s86548 :=
  checked [⟨s86547,f86547⟩] seg86548 valid86548

theorem f86549 : PackedForcing.Closed 17 s86549 :=
  checked [⟨s86548,f86548⟩] seg86549 valid86549

theorem f86550 : PackedForcing.Closed 17 s86550 :=
  checked [] seg86550 valid86550

theorem f86551 : PackedForcing.Closed 17 s86551 :=
  checked [⟨s86550,f86550⟩] seg86551 valid86551

theorem f86552 : PackedForcing.Closed 17 s86552 :=
  checked [⟨s86543,f86543⟩,⟨s86546,f86546⟩,⟨s86549,f86549⟩,⟨s86551,f86551⟩] seg86552 valid86552

theorem f86553 : PackedForcing.Closed 17 s86553 :=
  checked [⟨s86543,f86543⟩,⟨s86552,f86552⟩] seg86553 valid86553

theorem f86554 : PackedForcing.Closed 17 s86554 :=
  checked [] seg86554 valid86554

theorem f86555 : PackedForcing.Closed 17 s86555 :=
  checked [⟨s86554,f86554⟩] seg86555 valid86555

theorem f86556 : PackedForcing.Closed 17 s86556 :=
  checked [⟨s86555,f86555⟩] seg86556 valid86556

theorem f86557 : PackedForcing.Closed 17 s86557 :=
  checked [] seg86557 valid86557

theorem f86558 : PackedForcing.Closed 17 s86558 :=
  checked [⟨s86557,f86557⟩] seg86558 valid86558

theorem f86559 : PackedForcing.Closed 17 s86559 :=
  checked [⟨s86556,f86556⟩,⟨s86558,f86558⟩] seg86559 valid86559

theorem f86560 : PackedForcing.Closed 17 s86560 :=
  checked [⟨s86559,f86559⟩] seg86560 valid86560

theorem f86561 : PackedForcing.Closed 17 s86561 :=
  checked [⟨s80566,f80566⟩] seg86561 valid86561

theorem f86562 : PackedForcing.Closed 17 s86562 :=
  checked [⟨s86561,f86561⟩,⟨s80566,f80566⟩] seg86562 valid86562

theorem f86563 : PackedForcing.Closed 17 s86563 :=
  checked [⟨s86562,f86562⟩] seg86563 valid86563

theorem f86564 : PackedForcing.Closed 17 s86564 :=
  checked [] seg86564 valid86564

theorem f86565 : PackedForcing.Closed 17 s86565 :=
  checked [⟨s86564,f86564⟩] seg86565 valid86565

theorem f86566 : PackedForcing.Closed 17 s86566 :=
  checked [⟨s86565,f86565⟩] seg86566 valid86566

theorem f86567 : PackedForcing.Closed 17 s86567 :=
  checked [] seg86567 valid86567

theorem f86568 : PackedForcing.Closed 17 s86568 :=
  checked [⟨s86567,f86567⟩] seg86568 valid86568

theorem f86569 : PackedForcing.Closed 17 s86569 :=
  checked [⟨s86566,f86566⟩,⟨s86568,f86568⟩] seg86569 valid86569

theorem f86570 : PackedForcing.Closed 17 s86570 :=
  checked [⟨s86563,f86563⟩,⟨s86569,f86569⟩] seg86570 valid86570

theorem f86571 : PackedForcing.Closed 17 s86571 :=
  checked [] seg86571 valid86571

theorem f86572 : PackedForcing.Closed 17 s86572 :=
  checked [⟨s86571,f86571⟩] seg86572 valid86572

theorem f86573 : PackedForcing.Closed 17 s86573 :=
  checked [⟨s86572,f86572⟩] seg86573 valid86573

theorem f86574 : PackedForcing.Closed 17 s86574 :=
  checked [] seg86574 valid86574

theorem f86575 : PackedForcing.Closed 17 s86575 :=
  checked [⟨s86574,f86574⟩] seg86575 valid86575

theorem f86576 : PackedForcing.Closed 17 s86576 :=
  checked [⟨s86573,f86573⟩,⟨s86575,f86575⟩] seg86576 valid86576

theorem f86577 : PackedForcing.Closed 17 s86577 :=
  checked [⟨s86576,f86576⟩] seg86577 valid86577

theorem f86578 : PackedForcing.Closed 17 s86578 :=
  checked [] seg86578 valid86578

theorem f86579 : PackedForcing.Closed 17 s86579 :=
  checked [⟨s86578,f86578⟩] seg86579 valid86579

theorem f86580 : PackedForcing.Closed 17 s86580 :=
  checked [⟨s86579,f86579⟩] seg86580 valid86580

theorem f86581 : PackedForcing.Closed 17 s86581 :=
  checked [] seg86581 valid86581

theorem f86582 : PackedForcing.Closed 17 s86582 :=
  checked [⟨s86581,f86581⟩] seg86582 valid86582

theorem f86583 : PackedForcing.Closed 17 s86583 :=
  checked [⟨s86580,f86580⟩,⟨s86582,f86582⟩] seg86583 valid86583

theorem f86584 : PackedForcing.Closed 17 s86584 :=
  checked [⟨s86583,f86583⟩] seg86584 valid86584

theorem f86585 : PackedForcing.Closed 17 s86585 :=
  checked [] seg86585 valid86585

theorem f86586 : PackedForcing.Closed 17 s86586 :=
  checked [⟨s86585,f86585⟩] seg86586 valid86586

theorem f86587 : PackedForcing.Closed 17 s86587 :=
  checked [⟨s86586,f86586⟩] seg86587 valid86587

theorem f86588 : PackedForcing.Closed 17 s86588 :=
  checked [] seg86588 valid86588

theorem f86589 : PackedForcing.Closed 17 s86589 :=
  checked [⟨s86588,f86588⟩] seg86589 valid86589

theorem f86590 : PackedForcing.Closed 17 s86590 :=
  checked [⟨s86589,f86589⟩] seg86590 valid86590

theorem f86591 : PackedForcing.Closed 17 s86591 :=
  checked [] seg86591 valid86591

theorem f86592 : PackedForcing.Closed 17 s86592 :=
  checked [⟨s86591,f86591⟩] seg86592 valid86592

theorem f86593 : PackedForcing.Closed 17 s86593 :=
  checked [⟨s86592,f86592⟩] seg86593 valid86593

theorem f86594 : PackedForcing.Closed 17 s86594 :=
  checked [] seg86594 valid86594

theorem f86595 : PackedForcing.Closed 17 s86595 :=
  checked [⟨s86594,f86594⟩] seg86595 valid86595

theorem f86596 : PackedForcing.Closed 17 s86596 :=
  checked [⟨s86590,f86590⟩,⟨s86593,f86593⟩,⟨s86595,f86595⟩] seg86596 valid86596

theorem f86597 : PackedForcing.Closed 17 s86597 :=
  checked [⟨s86587,f86587⟩,⟨s86137,f86137⟩,⟨s86596,f86596⟩] seg86597 valid86597

theorem f86598 : PackedForcing.Closed 17 s86598 :=
  checked [] seg86598 valid86598

theorem f86599 : PackedForcing.Closed 17 s86599 :=
  checked [⟨s86598,f86598⟩] seg86599 valid86599

theorem f86600 : PackedForcing.Closed 17 s86600 :=
  checked [⟨s86599,f86599⟩] seg86600 valid86600

theorem f86601 : PackedForcing.Closed 17 s86601 :=
  checked [] seg86601 valid86601

theorem f86602 : PackedForcing.Closed 17 s86602 :=
  checked [⟨s86601,f86601⟩] seg86602 valid86602

theorem f86603 : PackedForcing.Closed 17 s86603 :=
  checked [⟨s86602,f86602⟩] seg86603 valid86603

theorem f86604 : PackedForcing.Closed 17 s86604 :=
  checked [] seg86604 valid86604

theorem f86605 : PackedForcing.Closed 17 s86605 :=
  checked [⟨s86604,f86604⟩] seg86605 valid86605

theorem f86606 : PackedForcing.Closed 17 s86606 :=
  checked [⟨s86605,f86605⟩] seg86606 valid86606

theorem f86607 : PackedForcing.Closed 17 s86607 :=
  checked [] seg86607 valid86607

theorem f86608 : PackedForcing.Closed 17 s86608 :=
  checked [⟨s86607,f86607⟩] seg86608 valid86608

theorem f86609 : PackedForcing.Closed 17 s86609 :=
  checked [⟨s86597,f86597⟩,⟨s86603,f86603⟩,⟨s86606,f86606⟩,⟨s86608,f86608⟩] seg86609 valid86609

theorem f86610 : PackedForcing.Closed 17 s86610 :=
  checked [⟨s86530,f86530⟩,⟨s86137,f86137⟩,⟨s86584,f86584⟩,⟨s86597,f86597⟩,⟨s86600,f86600⟩,⟨s86609,f86609⟩] seg86610 valid86610

theorem f86611 : PackedForcing.Closed 17 s86611 :=
  checked [] seg86611 valid86611

theorem f86612 : PackedForcing.Closed 17 s86612 :=
  checked [⟨s86611,f86611⟩] seg86612 valid86612

theorem f86613 : PackedForcing.Closed 17 s86613 :=
  checked [⟨s86612,f86612⟩] seg86613 valid86613

theorem f86614 : PackedForcing.Closed 17 s86614 :=
  checked [] seg86614 valid86614

theorem f86615 : PackedForcing.Closed 17 s86615 :=
  checked [⟨s86614,f86614⟩] seg86615 valid86615

theorem f86616 : PackedForcing.Closed 17 s86616 :=
  checked [⟨s86613,f86613⟩,⟨s86615,f86615⟩] seg86616 valid86616

theorem f86617 : PackedForcing.Closed 17 s86617 :=
  checked [⟨s86616,f86616⟩] seg86617 valid86617

theorem f86618 : PackedForcing.Closed 17 s86618 :=
  checked [] seg86618 valid86618

theorem f86619 : PackedForcing.Closed 17 s86619 :=
  checked [⟨s86618,f86618⟩] seg86619 valid86619

theorem f86620 : PackedForcing.Closed 17 s86620 :=
  checked [⟨s86619,f86619⟩] seg86620 valid86620

theorem f86621 : PackedForcing.Closed 17 s86621 :=
  checked [] seg86621 valid86621

theorem f86622 : PackedForcing.Closed 17 s86622 :=
  checked [⟨s86621,f86621⟩] seg86622 valid86622

theorem f86623 : PackedForcing.Closed 17 s86623 :=
  checked [⟨s86620,f86620⟩,⟨s86622,f86622⟩] seg86623 valid86623

theorem f86624 : PackedForcing.Closed 17 s86624 :=
  checked [⟨s86623,f86623⟩] seg86624 valid86624

theorem f86625 : PackedForcing.Closed 17 s86625 :=
  checked [⟨s56304,f56304⟩] seg86625 valid86625

theorem f86626 : PackedForcing.Closed 17 s86626 :=
  checked [⟨s52989,f52989⟩,⟨s86625,f86625⟩,⟨s56304,f56304⟩] seg86626 valid86626

theorem f86627 : PackedForcing.Closed 17 s86627 :=
  checked [⟨s86626,f86626⟩] seg86627 valid86627

theorem f86628 : PackedForcing.Closed 17 s86628 :=
  checked [⟨s56304,f56304⟩] seg86628 valid86628

theorem f86629 : PackedForcing.Closed 17 s86629 :=
  checked [⟨s86628,f86628⟩,⟨s56304,f56304⟩] seg86629 valid86629

theorem f86630 : PackedForcing.Closed 17 s86630 :=
  checked [⟨s86629,f86629⟩] seg86630 valid86630

theorem f86631 : PackedForcing.Closed 17 s86631 :=
  checked [⟨s56304,f56304⟩] seg86631 valid86631

theorem f86632 : PackedForcing.Closed 17 s86632 :=
  checked [⟨s86631,f86631⟩,⟨s56304,f56304⟩] seg86632 valid86632

theorem f86633 : PackedForcing.Closed 17 s86633 :=
  checked [⟨s86630,f86630⟩,⟨s86632,f86632⟩] seg86633 valid86633

theorem f86634 : PackedForcing.Closed 17 s86634 :=
  checked [⟨s86633,f86633⟩] seg86634 valid86634

theorem f86635 : PackedForcing.Closed 17 s86635 :=
  checked [⟨s86634,f86634⟩,⟨s56304,f56304⟩] seg86635 valid86635

theorem f86636 : PackedForcing.Closed 17 s86636 :=
  checked [⟨s86627,f86627⟩,⟨s86635,f86635⟩,⟨s56304,f56304⟩] seg86636 valid86636

theorem f86637 : PackedForcing.Closed 17 s86637 :=
  checked [⟨s86636,f86636⟩,⟨s56304,f56304⟩] seg86637 valid86637

theorem f86638 : PackedForcing.Closed 17 s86638 :=
  checked [⟨s86636,f86636⟩,⟨s52989,f52989⟩,⟨s86637,f86637⟩,⟨s56304,f56304⟩] seg86638 valid86638

theorem f86639 : PackedForcing.Closed 17 s86639 :=
  checked [⟨s86627,f86627⟩,⟨s86638,f86638⟩] seg86639 valid86639

theorem f86640 : PackedForcing.Closed 17 s86640 :=
  checked [⟨s86639,f86639⟩] seg86640 valid86640

theorem f86641 : PackedForcing.Closed 17 s86641 :=
  checked [⟨s52989,f52989⟩,⟨s56304,f56304⟩] seg86641 valid86641

theorem f86642 : PackedForcing.Closed 17 s86642 :=
  checked [⟨s52989,f52989⟩,⟨s86641,f86641⟩,⟨s56304,f56304⟩] seg86642 valid86642

theorem f86643 : PackedForcing.Closed 17 s86643 :=
  checked [⟨s86642,f86642⟩] seg86643 valid86643

theorem f86644 : PackedForcing.Closed 17 s86644 :=
  checked [⟨s56304,f56304⟩] seg86644 valid86644

theorem f86645 : PackedForcing.Closed 17 s86645 :=
  checked [⟨s86644,f86644⟩,⟨s56304,f56304⟩] seg86645 valid86645

theorem f86646 : PackedForcing.Closed 17 s86646 :=
  checked [⟨s86643,f86643⟩,⟨s86645,f86645⟩] seg86646 valid86646

theorem f86647 : PackedForcing.Closed 17 s86647 :=
  checked [⟨s86640,f86640⟩,⟨s52989,f52989⟩,⟨s86646,f86646⟩] seg86647 valid86647

theorem f86648 : PackedForcing.Closed 17 s86648 :=
  checked [⟨s86647,f86647⟩,⟨s56304,f56304⟩] seg86648 valid86648

theorem f86649 : PackedForcing.Closed 17 s86649 :=
  checked [⟨s86648,f86648⟩,⟨s56304,f56304⟩] seg86649 valid86649

theorem f86650 : PackedForcing.Closed 17 s86650 :=
  checked [⟨s86649,f86649⟩,⟨s56304,f56304⟩] seg86650 valid86650

theorem f86651 : PackedForcing.Closed 17 s86651 :=
  checked [⟨s86649,f86649⟩,⟨s86650,f86650⟩,⟨s56304,f56304⟩] seg86651 valid86651

theorem f86652 : PackedForcing.Closed 17 s86652 :=
  checked [⟨s86643,f86643⟩,⟨s86651,f86651⟩] seg86652 valid86652

theorem f86653 : PackedForcing.Closed 17 s86653 :=
  checked [⟨s86640,f86640⟩,⟨s86652,f86652⟩] seg86653 valid86653

theorem f86654 : PackedForcing.Closed 17 s86654 :=
  checked [⟨s86653,f86653⟩] seg86654 valid86654

theorem f86655 : PackedForcing.Closed 17 s86655 :=
  checked [⟨s80566,f80566⟩] seg86655 valid86655

theorem f86656 : PackedForcing.Closed 17 s86656 :=
  checked [⟨s86655,f86655⟩] seg86656 valid86656

theorem f86657 : PackedForcing.Closed 17 s86657 :=
  checked [⟨s86656,f86656⟩] seg86657 valid86657

theorem f86658 : PackedForcing.Closed 17 s86658 :=
  checked [⟨s80566,f80566⟩] seg86658 valid86658

theorem f86659 : PackedForcing.Closed 17 s86659 :=
  checked [⟨s86658,f86658⟩] seg86659 valid86659

theorem f86660 : PackedForcing.Closed 17 s86660 :=
  checked [⟨s86657,f86657⟩,⟨s86659,f86659⟩] seg86660 valid86660

theorem f86661 : PackedForcing.Closed 17 s86661 :=
  checked [⟨s86610,f86610⟩,⟨s86654,f86654⟩,⟨s86660,f86660⟩] seg86661 valid86661

theorem f86662 : PackedForcing.Closed 17 s86662 :=
  checked [⟨s80566,f80566⟩] seg86662 valid86662

theorem f86663 : PackedForcing.Closed 17 s86663 :=
  checked [⟨s80566,f80566⟩,⟨s52989,f52989⟩,⟨s86662,f86662⟩] seg86663 valid86663

theorem f86664 : PackedForcing.Closed 17 s86664 :=
  checked [⟨s86663,f86663⟩] seg86664 valid86664

theorem f86665 : PackedForcing.Closed 17 s86665 :=
  checked [⟨s80566,f80566⟩] seg86665 valid86665

theorem f86666 : PackedForcing.Closed 17 s86666 :=
  checked [⟨s80566,f80566⟩,⟨s52989,f52989⟩,⟨s86665,f86665⟩] seg86666 valid86666

theorem f86667 : PackedForcing.Closed 17 s86667 :=
  checked [⟨s86664,f86664⟩,⟨s86666,f86666⟩] seg86667 valid86667

theorem f86668 : PackedForcing.Closed 17 s86668 :=
  checked [⟨s86610,f86610⟩,⟨s86661,f86661⟩,⟨s86667,f86667⟩] seg86668 valid86668

theorem f86669 : PackedForcing.Closed 17 s86669 :=
  checked [] seg86669 valid86669

theorem f86670 : PackedForcing.Closed 17 s86670 :=
  checked [⟨s86669,f86669⟩] seg86670 valid86670

theorem f86671 : PackedForcing.Closed 17 s86671 :=
  checked [⟨s86670,f86670⟩] seg86671 valid86671

theorem f86672 : PackedForcing.Closed 17 s86672 :=
  checked [] seg86672 valid86672

theorem f86673 : PackedForcing.Closed 17 s86673 :=
  checked [⟨s86672,f86672⟩] seg86673 valid86673

theorem f86674 : PackedForcing.Closed 17 s86674 :=
  checked [⟨s86673,f86673⟩] seg86674 valid86674

theorem f86675 : PackedForcing.Closed 17 s86675 :=
  checked [⟨s80566,f80566⟩] seg86675 valid86675

theorem f86676 : PackedForcing.Closed 17 s86676 :=
  checked [⟨s86675,f86675⟩] seg86676 valid86676

theorem f86677 : PackedForcing.Closed 17 s86677 :=
  checked [⟨s86676,f86676⟩] seg86677 valid86677

theorem f86678 : PackedForcing.Closed 17 s86678 :=
  checked [⟨s80566,f80566⟩] seg86678 valid86678

theorem f86679 : PackedForcing.Closed 17 s86679 :=
  checked [⟨s86678,f86678⟩] seg86679 valid86679

theorem f86680 : PackedForcing.Closed 17 s86680 :=
  checked [⟨s86610,f86610⟩,⟨s86674,f86674⟩,⟨s86677,f86677⟩,⟨s86679,f86679⟩] seg86680 valid86680

theorem f86681 : PackedForcing.Closed 17 s86681 :=
  checked [⟨s85506,f85506⟩,⟨s86540,f86540⟩,⟨s86002,f86002⟩,⟨s86553,f86553⟩,⟨s86570,f86570⟩,⟨s86052,f86052⟩,⟨s86610,f86610⟩,⟨s86668,f86668⟩,⟨s86671,f86671⟩,⟨s86680,f86680⟩] seg86681 valid86681

theorem f86682 : PackedForcing.Closed 17 s86682 :=
  checked [] seg86682 valid86682

theorem f86683 : PackedForcing.Closed 17 s86683 :=
  checked [⟨s86682,f86682⟩] seg86683 valid86683

theorem f86684 : PackedForcing.Closed 17 s86684 :=
  checked [⟨s86683,f86683⟩] seg86684 valid86684

theorem f86685 : PackedForcing.Closed 17 s86685 :=
  checked [⟨s52989,f52989⟩,⟨s80566,f80566⟩] seg86685 valid86685

theorem f86686 : PackedForcing.Closed 17 s86686 :=
  checked [⟨s80566,f80566⟩,⟨s86685,f86685⟩] seg86686 valid86686

theorem f86687 : PackedForcing.Closed 17 s86687 :=
  checked [⟨s86686,f86686⟩] seg86687 valid86687

theorem f86688 : PackedForcing.Closed 17 s86688 :=
  checked [⟨s80566,f80566⟩] seg86688 valid86688

theorem f86689 : PackedForcing.Closed 17 s86689 :=
  checked [⟨s52994,f52994⟩,⟨s32824,f32824⟩,⟨s80566,f80566⟩,⟨s86688,f86688⟩] seg86689 valid86689

theorem f86690 : PackedForcing.Closed 17 s86690 :=
  checked [⟨s86610,f86610⟩,⟨s86681,f86681⟩,⟨s86684,f86684⟩,⟨s86687,f86687⟩,⟨s86689,f86689⟩] seg86690 valid86690

theorem f86691 : PackedForcing.Closed 17 s86691 :=
  checked [⟨s85506,f85506⟩,⟨s86540,f86540⟩,⟨s86002,f86002⟩,⟨s86553,f86553⟩,⟨s86560,f86560⟩,⟨s86570,f86570⟩,⟨s86052,f86052⟩,⟨s86577,f86577⟩,⟨s86610,f86610⟩,⟨s86617,f86617⟩,⟨s86624,f86624⟩,⟨s86530,f86530⟩,⟨s86668,f86668⟩,⟨s86681,f86681⟩,⟨s86690,f86690⟩] seg86691 valid86691

theorem f86692 : PackedForcing.Closed 17 s86692 :=
  checked [⟨s85503,f85503⟩,⟨s85506,f85506⟩,⟨s85509,f85509⟩,⟨s85512,f85512⟩,⟨s85529,f85529⟩,⟨s85545,f85545⟩,⟨s86002,f86002⟩,⟨s86009,f86009⟩,⟨s86052,f86052⟩,⟨s86085,f86085⟩,⟨s86088,f86088⟩,⟨s86137,f86137⟩,⟨s86213,f86213⟩,⟨s86256,f86256⟩,⟨s86530,f86530⟩,⟨s86691,f86691⟩] seg86692 valid86692

theorem f86693 : PackedForcing.Closed 17 s86693 :=
  checked [⟨s80566,f80566⟩] seg86693 valid86693

theorem f86694 : PackedForcing.Closed 17 s86694 :=
  checked [⟨s86693,f86693⟩,⟨s80566,f80566⟩] seg86694 valid86694

theorem f86695 : PackedForcing.Closed 17 s86695 :=
  checked [⟨s53801,f53801⟩] seg86695 valid86695

theorem f86696 : PackedForcing.Closed 17 s86696 :=
  checked [⟨s86695,f86695⟩,⟨s53801,f53801⟩] seg86696 valid86696

theorem f86697 : PackedForcing.Closed 17 s86697 :=
  checked [⟨s86696,f86696⟩] seg86697 valid86697

theorem f86698 : PackedForcing.Closed 17 s86698 :=
  checked [⟨s53801,f53801⟩] seg86698 valid86698

theorem f86699 : PackedForcing.Closed 17 s86699 :=
  checked [⟨s86698,f86698⟩,⟨s53801,f53801⟩] seg86699 valid86699

theorem f86700 : PackedForcing.Closed 17 s86700 :=
  checked [⟨s86697,f86697⟩,⟨s86699,f86699⟩] seg86700 valid86700

theorem f86701 : PackedForcing.Closed 17 s86701 :=
  checked [⟨s86700,f86700⟩] seg86701 valid86701

theorem f86702 : PackedForcing.Closed 17 s86702 :=
  checked [⟨s53801,f53801⟩] seg86702 valid86702

theorem f86703 : PackedForcing.Closed 17 s86703 :=
  checked [⟨s86702,f86702⟩,⟨s53801,f53801⟩] seg86703 valid86703

theorem f86704 : PackedForcing.Closed 17 s86704 :=
  checked [⟨s86703,f86703⟩] seg86704 valid86704

theorem f86705 : PackedForcing.Closed 17 s86705 :=
  checked [⟨s53801,f53801⟩] seg86705 valid86705

theorem f86706 : PackedForcing.Closed 17 s86706 :=
  checked [⟨s86705,f86705⟩,⟨s53801,f53801⟩] seg86706 valid86706

theorem f86707 : PackedForcing.Closed 17 s86707 :=
  checked [⟨s86704,f86704⟩,⟨s86706,f86706⟩] seg86707 valid86707

theorem f86708 : PackedForcing.Closed 17 s86708 :=
  checked [⟨s86707,f86707⟩] seg86708 valid86708

theorem f86709 : PackedForcing.Closed 17 s86709 :=
  checked [⟨s80566,f80566⟩] seg86709 valid86709

theorem f86710 : PackedForcing.Closed 17 s86710 :=
  checked [⟨s86709,f86709⟩,⟨s80566,f80566⟩] seg86710 valid86710

theorem f86711 : PackedForcing.Closed 17 s86711 :=
  checked [⟨s86710,f86710⟩] seg86711 valid86711

theorem f86712 : PackedForcing.Closed 17 s86712 :=
  checked [⟨s80566,f80566⟩] seg86712 valid86712

theorem f86713 : PackedForcing.Closed 17 s86713 :=
  checked [⟨s86712,f86712⟩,⟨s80566,f80566⟩] seg86713 valid86713

theorem f86714 : PackedForcing.Closed 17 s86714 :=
  checked [⟨s86713,f86713⟩] seg86714 valid86714

theorem f86715 : PackedForcing.Closed 17 s86715 :=
  checked [⟨s80566,f80566⟩] seg86715 valid86715

theorem f86716 : PackedForcing.Closed 17 s86716 :=
  checked [⟨s86715,f86715⟩,⟨s80566,f80566⟩] seg86716 valid86716

theorem f86717 : PackedForcing.Closed 17 s86717 :=
  checked [⟨s86716,f86716⟩] seg86717 valid86717

theorem f86718 : PackedForcing.Closed 17 s86718 :=
  checked [⟨s80566,f80566⟩] seg86718 valid86718

theorem f86719 : PackedForcing.Closed 17 s86719 :=
  checked [⟨s86718,f86718⟩,⟨s80566,f80566⟩] seg86719 valid86719

theorem f86720 : PackedForcing.Closed 17 s86720 :=
  checked [⟨s86701,f86701⟩,⟨s86711,f86711⟩,⟨s86708,f86708⟩,⟨s86714,f86714⟩,⟨s86717,f86717⟩,⟨s86719,f86719⟩] seg86720 valid86720

theorem f86721 : PackedForcing.Closed 17 s86721 :=
  checked [⟨s86701,f86701⟩,⟨s86708,f86708⟩,⟨s86720,f86720⟩] seg86721 valid86721

theorem f86722 : PackedForcing.Closed 17 s86722 :=
  checked [⟨s80566,f80566⟩] seg86722 valid86722

theorem f86723 : PackedForcing.Closed 17 s86723 :=
  checked [⟨s32824,f32824⟩,⟨s86722,f86722⟩,⟨s80566,f80566⟩] seg86723 valid86723

theorem f86724 : PackedForcing.Closed 17 s86724 :=
  checked [⟨s86721,f86721⟩,⟨s86723,f86723⟩] seg86724 valid86724

theorem f86725 : PackedForcing.Closed 17 s86725 :=
  checked [⟨s80566,f80566⟩] seg86725 valid86725

theorem f86726 : PackedForcing.Closed 17 s86726 :=
  checked [⟨s80566,f80566⟩] seg86726 valid86726

theorem f86727 : PackedForcing.Closed 17 s86727 :=
  checked [⟨s86726,f86726⟩,⟨s80566,f80566⟩] seg86727 valid86727

theorem f86728 : PackedForcing.Closed 17 s86728 :=
  checked [⟨s86727,f86727⟩] seg86728 valid86728

theorem f86729 : PackedForcing.Closed 17 s86729 :=
  checked [⟨s80566,f80566⟩] seg86729 valid86729

theorem f86730 : PackedForcing.Closed 17 s86730 :=
  checked [⟨s86729,f86729⟩,⟨s80566,f80566⟩] seg86730 valid86730

theorem f86731 : PackedForcing.Closed 17 s86731 :=
  checked [⟨s86730,f86730⟩] seg86731 valid86731

theorem f86732 : PackedForcing.Closed 17 s86732 :=
  checked [⟨s80566,f80566⟩] seg86732 valid86732

theorem f86733 : PackedForcing.Closed 17 s86733 :=
  checked [⟨s86732,f86732⟩,⟨s80566,f80566⟩] seg86733 valid86733

theorem f86734 : PackedForcing.Closed 17 s86734 :=
  checked [⟨s86725,f86725⟩,⟨s86728,f86728⟩,⟨s86731,f86731⟩,⟨s86733,f86733⟩] seg86734 valid86734

theorem f86735 : PackedForcing.Closed 17 s86735 :=
  checked [⟨s86725,f86725⟩,⟨s86734,f86734⟩] seg86735 valid86735

theorem f86736 : PackedForcing.Closed 17 s86736 :=
  checked [⟨s80566,f80566⟩] seg86736 valid86736

theorem f86737 : PackedForcing.Closed 17 s86737 :=
  checked [⟨s53801,f53801⟩] seg86737 valid86737

theorem f86738 : PackedForcing.Closed 17 s86738 :=
  checked [⟨s86737,f86737⟩,⟨s53801,f53801⟩] seg86738 valid86738

theorem f86739 : PackedForcing.Closed 17 s86739 :=
  checked [⟨s86738,f86738⟩] seg86739 valid86739

theorem f86740 : PackedForcing.Closed 17 s86740 :=
  checked [⟨s53801,f53801⟩] seg86740 valid86740

theorem f86741 : PackedForcing.Closed 17 s86741 :=
  checked [⟨s86740,f86740⟩,⟨s53801,f53801⟩] seg86741 valid86741

theorem f86742 : PackedForcing.Closed 17 s86742 :=
  checked [⟨s86739,f86739⟩,⟨s86741,f86741⟩] seg86742 valid86742

theorem f86743 : PackedForcing.Closed 17 s86743 :=
  checked [⟨s86742,f86742⟩] seg86743 valid86743

theorem f86744 : PackedForcing.Closed 17 s86744 :=
  checked [⟨s80566,f80566⟩] seg86744 valid86744

theorem f86745 : PackedForcing.Closed 17 s86745 :=
  checked [⟨s86744,f86744⟩,⟨s80566,f80566⟩] seg86745 valid86745

theorem f86746 : PackedForcing.Closed 17 s86746 :=
  checked [⟨s86743,f86743⟩,⟨s86745,f86745⟩] seg86746 valid86746

theorem f86747 : PackedForcing.Closed 17 s86747 :=
  checked [⟨s53801,f53801⟩] seg86747 valid86747

theorem f86748 : PackedForcing.Closed 17 s86748 :=
  checked [⟨s86747,f86747⟩,⟨s53801,f53801⟩] seg86748 valid86748

theorem f86749 : PackedForcing.Closed 17 s86749 :=
  checked [⟨s86748,f86748⟩] seg86749 valid86749

theorem f86750 : PackedForcing.Closed 17 s86750 :=
  checked [⟨s53801,f53801⟩] seg86750 valid86750

theorem f86751 : PackedForcing.Closed 17 s86751 :=
  checked [⟨s86750,f86750⟩,⟨s53801,f53801⟩] seg86751 valid86751

theorem f86752 : PackedForcing.Closed 17 s86752 :=
  checked [⟨s86749,f86749⟩,⟨s86751,f86751⟩] seg86752 valid86752

theorem f86753 : PackedForcing.Closed 17 s86753 :=
  checked [⟨s86752,f86752⟩] seg86753 valid86753

theorem f86754 : PackedForcing.Closed 17 s86754 :=
  checked [⟨s80566,f80566⟩] seg86754 valid86754

theorem f86755 : PackedForcing.Closed 17 s86755 :=
  checked [⟨s80566,f80566⟩] seg86755 valid86755

theorem f86756 : PackedForcing.Closed 17 s86756 :=
  checked [⟨s86755,f86755⟩,⟨s80566,f80566⟩] seg86756 valid86756

theorem f86757 : PackedForcing.Closed 17 s86757 :=
  checked [⟨s86756,f86756⟩] seg86757 valid86757

theorem f86758 : PackedForcing.Closed 17 s86758 :=
  checked [⟨s80566,f80566⟩] seg86758 valid86758

theorem f86759 : PackedForcing.Closed 17 s86759 :=
  checked [⟨s86758,f86758⟩,⟨s80566,f80566⟩] seg86759 valid86759

theorem f86760 : PackedForcing.Closed 17 s86760 :=
  checked [⟨s86757,f86757⟩,⟨s86759,f86759⟩] seg86760 valid86760

theorem f86761 : PackedForcing.Closed 17 s86761 :=
  checked [⟨s80566,f80566⟩] seg86761 valid86761

theorem f86762 : PackedForcing.Closed 17 s86762 :=
  checked [⟨s86761,f86761⟩,⟨s80566,f80566⟩] seg86762 valid86762

theorem f86763 : PackedForcing.Closed 17 s86763 :=
  checked [⟨s86762,f86762⟩] seg86763 valid86763

theorem f86764 : PackedForcing.Closed 17 s86764 :=
  checked [⟨s80566,f80566⟩] seg86764 valid86764

theorem f86765 : PackedForcing.Closed 17 s86765 :=
  checked [⟨s86764,f86764⟩,⟨s80566,f80566⟩] seg86765 valid86765

theorem f86766 : PackedForcing.Closed 17 s86766 :=
  checked [⟨s86754,f86754⟩,⟨s86760,f86760⟩,⟨s86765,f86765⟩] seg86766 valid86766

theorem f86767 : PackedForcing.Closed 17 s86767 :=
  checked [⟨s80566,f80566⟩] seg86767 valid86767

theorem f86768 : PackedForcing.Closed 17 s86768 :=
  checked [⟨s86767,f86767⟩,⟨s80566,f80566⟩] seg86768 valid86768

theorem f86769 : PackedForcing.Closed 17 s86769 :=
  checked [⟨s86736,f86736⟩,⟨s86754,f86754⟩,⟨s86746,f86746⟩,⟨s86760,f86760⟩,⟨s86753,f86753⟩,⟨s86763,f86763⟩,⟨s86766,f86766⟩,⟨s86768,f86768⟩] seg86769 valid86769

theorem f86770 : PackedForcing.Closed 17 s86770 :=
  checked [⟨s86736,f86736⟩,⟨s86746,f86746⟩,⟨s86753,f86753⟩,⟨s86769,f86769⟩] seg86770 valid86770

theorem f86771 : PackedForcing.Closed 17 s86771 :=
  checked [⟨s80566,f80566⟩] seg86771 valid86771

theorem f86772 : PackedForcing.Closed 17 s86772 :=
  checked [⟨s86771,f86771⟩,⟨s80566,f80566⟩] seg86772 valid86772

theorem f86773 : PackedForcing.Closed 17 s86773 :=
  checked [⟨s86772,f86772⟩] seg86773 valid86773

theorem f86774 : PackedForcing.Closed 17 s86774 :=
  checked [⟨s80566,f80566⟩] seg86774 valid86774

theorem f86775 : PackedForcing.Closed 17 s86775 :=
  checked [] seg86775 valid86775

theorem f86776 : PackedForcing.Closed 17 s86776 :=
  checked [⟨s86775,f86775⟩] seg86776 valid86776

theorem f86777 : PackedForcing.Closed 17 s86777 :=
  checked [⟨s86774,f86774⟩,⟨s86776,f86776⟩] seg86777 valid86777

theorem f86778 : PackedForcing.Closed 17 s86778 :=
  checked [] seg86778 valid86778

theorem f86779 : PackedForcing.Closed 17 s86779 :=
  checked [⟨s52995,f52995⟩,⟨s63043,f63043⟩,⟨s86778,f86778⟩] seg86779 valid86779

theorem f86780 : PackedForcing.Closed 17 s86780 :=
  checked [⟨s86774,f86774⟩,⟨s86777,f86777⟩,⟨s86779,f86779⟩] seg86780 valid86780

theorem f86781 : PackedForcing.Closed 17 s86781 :=
  checked [⟨s86773,f86773⟩,⟨s86780,f86780⟩] seg86781 valid86781

theorem f86782 : PackedForcing.Closed 17 s86782 :=
  checked [⟨s80566,f80566⟩] seg86782 valid86782

theorem f86783 : PackedForcing.Closed 17 s86783 :=
  checked [] seg86783 valid86783

theorem f86784 : PackedForcing.Closed 17 s86784 :=
  checked [⟨s80566,f80566⟩,⟨s52989,f52989⟩,⟨s86783,f86783⟩] seg86784 valid86784

theorem f86785 : PackedForcing.Closed 17 s86785 :=
  checked [⟨s86784,f86784⟩] seg86785 valid86785

theorem f86786 : PackedForcing.Closed 17 s86786 :=
  checked [⟨s80566,f80566⟩] seg86786 valid86786

theorem f86787 : PackedForcing.Closed 17 s86787 :=
  checked [⟨s52989,f52989⟩,⟨s80566,f80566⟩,⟨s86786,f86786⟩] seg86787 valid86787

theorem f86788 : PackedForcing.Closed 17 s86788 :=
  checked [⟨s86782,f86782⟩,⟨s86785,f86785⟩,⟨s86787,f86787⟩] seg86788 valid86788

theorem f86789 : PackedForcing.Closed 17 s86789 :=
  checked [⟨s86788,f86788⟩] seg86789 valid86789

theorem f86790 : PackedForcing.Closed 17 s86790 :=
  checked [⟨s80566,f80566⟩] seg86790 valid86790

theorem f86791 : PackedForcing.Closed 17 s86791 :=
  checked [] seg86791 valid86791

end ErdosGyarfas.Rows.K17
