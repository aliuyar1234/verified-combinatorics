import ErdosGyarfas.Rows.K15Data3
import ErdosGyarfas.Rows.K15Proof2

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f494 : RowForcing.Closed 15 s494 :=
  checked [] seg494 valid494

theorem f495 : RowForcing.Closed 15 s495 :=
  checked [⟨s494,f494⟩] seg495 valid495

theorem f496 : RowForcing.Closed 15 s496 :=
  checked [⟨s495,f495⟩] seg496 valid496

theorem f497 : RowForcing.Closed 15 s497 :=
  checked [⟨s496,f496⟩] seg497 valid497

theorem f498 : RowForcing.Closed 15 s498 :=
  checked [⟨s497,f497⟩] seg498 valid498

theorem f499 : RowForcing.Closed 15 s499 :=
  checked [] seg499 valid499

theorem f500 : RowForcing.Closed 15 s500 :=
  checked [⟨s499,f499⟩] seg500 valid500

theorem f501 : RowForcing.Closed 15 s501 :=
  checked [⟨s493,f493⟩,⟨s498,f498⟩,⟨s500,f500⟩] seg501 valid501

theorem f502 : RowForcing.Closed 15 s502 :=
  checked [⟨s493,f493⟩,⟨s498,f498⟩,⟨s501,f501⟩] seg502 valid502

theorem f503 : RowForcing.Closed 15 s503 :=
  checked [⟨s493,f493⟩,⟨s498,f498⟩,⟨s502,f502⟩] seg503 valid503

theorem f504 : RowForcing.Closed 15 s504 :=
  checked [] seg504 valid504

theorem f505 : RowForcing.Closed 15 s505 :=
  checked [⟨s504,f504⟩] seg505 valid505

theorem f506 : RowForcing.Closed 15 s506 :=
  checked [⟨s505,f505⟩] seg506 valid506

theorem f507 : RowForcing.Closed 15 s507 :=
  checked [] seg507 valid507

theorem f508 : RowForcing.Closed 15 s508 :=
  checked [⟨s507,f507⟩] seg508 valid508

theorem f509 : RowForcing.Closed 15 s509 :=
  checked [⟨s506,f506⟩,⟨s508,f508⟩] seg509 valid509

theorem f510 : RowForcing.Closed 15 s510 :=
  checked [⟨s490,f490⟩,⟨s493,f493⟩,⟨s503,f503⟩,⟨s509,f509⟩] seg510 valid510

theorem f511 : RowForcing.Closed 15 s511 :=
  checked [⟨s490,f490⟩,⟨s493,f493⟩,⟨s510,f510⟩] seg511 valid511

theorem f512 : RowForcing.Closed 15 s512 :=
  checked [] seg512 valid512

theorem f513 : RowForcing.Closed 15 s513 :=
  checked [⟨s512,f512⟩] seg513 valid513

theorem f514 : RowForcing.Closed 15 s514 :=
  checked [⟨s513,f513⟩] seg514 valid514

theorem f515 : RowForcing.Closed 15 s515 :=
  checked [⟨s514,f514⟩] seg515 valid515

theorem f516 : RowForcing.Closed 15 s516 :=
  checked [⟨s515,f515⟩] seg516 valid516

theorem f517 : RowForcing.Closed 15 s517 :=
  checked [⟨s516,f516⟩] seg517 valid517

theorem f518 : RowForcing.Closed 15 s518 :=
  checked [] seg518 valid518

theorem f519 : RowForcing.Closed 15 s519 :=
  checked [⟨s518,f518⟩] seg519 valid519

theorem f520 : RowForcing.Closed 15 s520 :=
  checked [⟨s519,f519⟩] seg520 valid520

theorem f521 : RowForcing.Closed 15 s521 :=
  checked [] seg521 valid521

theorem f522 : RowForcing.Closed 15 s522 :=
  checked [⟨s521,f521⟩] seg522 valid522

theorem f523 : RowForcing.Closed 15 s523 :=
  checked [⟨s520,f520⟩,⟨s522,f522⟩] seg523 valid523

theorem f524 : RowForcing.Closed 15 s524 :=
  checked [⟨s517,f517⟩,⟨s523,f523⟩] seg524 valid524

theorem f525 : RowForcing.Closed 15 s525 :=
  checked [⟨s517,f517⟩,⟨s524,f524⟩] seg525 valid525

theorem f526 : RowForcing.Closed 15 s526 :=
  checked [] seg526 valid526

theorem f527 : RowForcing.Closed 15 s527 :=
  checked [⟨s526,f526⟩] seg527 valid527

theorem f528 : RowForcing.Closed 15 s528 :=
  checked [⟨s527,f527⟩] seg528 valid528

theorem f529 : RowForcing.Closed 15 s529 :=
  checked [⟨s528,f528⟩] seg529 valid529

theorem f530 : RowForcing.Closed 15 s530 :=
  checked [⟨s529,f529⟩] seg530 valid530

theorem f531 : RowForcing.Closed 15 s531 :=
  checked [⟨s530,f530⟩] seg531 valid531

theorem f532 : RowForcing.Closed 15 s532 :=
  checked [⟨s525,f525⟩] seg532 valid532

theorem f533 : RowForcing.Closed 15 s533 :=
  checked [⟨s532,f532⟩] seg533 valid533

theorem f534 : RowForcing.Closed 15 s534 :=
  checked [⟨s525,f525⟩] seg534 valid534

theorem f535 : RowForcing.Closed 15 s535 :=
  checked [⟨s533,f533⟩,⟨s534,f534⟩] seg535 valid535

theorem f536 : RowForcing.Closed 15 s536 :=
  checked [⟨s531,f531⟩,⟨s535,f535⟩] seg536 valid536

theorem f537 : RowForcing.Closed 15 s537 :=
  checked [⟨s531,f531⟩,⟨s536,f536⟩] seg537 valid537

theorem f538 : RowForcing.Closed 15 s538 :=
  checked [⟨s490,f490⟩,⟨s511,f511⟩,⟨s525,f525⟩,⟨s537,f537⟩] seg538 valid538

theorem f539 : RowForcing.Closed 15 s539 :=
  checked [⟨s490,f490⟩,⟨s511,f511⟩,⟨s525,f525⟩,⟨s538,f538⟩] seg539 valid539

theorem f540 : RowForcing.Closed 15 s540 :=
  checked [⟨s490,f490⟩,⟨s511,f511⟩,⟨s539,f539⟩] seg540 valid540

theorem f541 : RowForcing.Closed 15 s541 :=
  checked [⟨s474,f474⟩,⟨s490,f490⟩,⟨s540,f540⟩] seg541 valid541

theorem f542 : RowForcing.Closed 15 s542 :=
  checked [⟨s490,f490⟩,⟨s541,f541⟩] seg542 valid542

theorem f543 : RowForcing.Closed 15 s543 :=
  checked [⟨s474,f474⟩,⟨s542,f542⟩] seg543 valid543

theorem f544 : RowForcing.Closed 15 s544 :=
  checked [⟨s458,f458⟩,⟨s543,f543⟩] seg544 valid544

theorem f545 : RowForcing.Closed 15 s545 :=
  checked [⟨s371,f371⟩,⟨s458,f458⟩,⟨s544,f544⟩] seg545 valid545

theorem f546 : RowForcing.Closed 15 s546 :=
  checked [⟨s545,f545⟩] seg546 valid546

theorem f547 : RowForcing.Closed 15 s547 :=
  checked [⟨s371,f371⟩,⟨s546,f546⟩] seg547 valid547

theorem f548 : RowForcing.Closed 15 s548 :=
  checked [⟨s547,f547⟩] seg548 valid548

theorem f549 : RowForcing.Closed 15 s549 :=
  checked [] seg549 valid549

theorem f550 : RowForcing.Closed 15 s550 :=
  checked [⟨s549,f549⟩] seg550 valid550

theorem f551 : RowForcing.Closed 15 s551 :=
  checked [⟨s550,f550⟩] seg551 valid551

theorem f552 : RowForcing.Closed 15 s552 :=
  checked [] seg552 valid552

theorem f553 : RowForcing.Closed 15 s553 :=
  checked [⟨s552,f552⟩] seg553 valid553

theorem f554 : RowForcing.Closed 15 s554 :=
  checked [⟨s551,f551⟩,⟨s553,f553⟩] seg554 valid554

theorem f555 : RowForcing.Closed 15 s555 :=
  checked [⟨s554,f554⟩] seg555 valid555

theorem f556 : RowForcing.Closed 15 s556 :=
  checked [⟨s555,f555⟩] seg556 valid556

theorem f557 : RowForcing.Closed 15 s557 :=
  checked [⟨s556,f556⟩] seg557 valid557

theorem f558 : RowForcing.Closed 15 s558 :=
  checked [] seg558 valid558

theorem f559 : RowForcing.Closed 15 s559 :=
  checked [⟨s558,f558⟩] seg559 valid559

theorem f560 : RowForcing.Closed 15 s560 :=
  checked [⟨s559,f559⟩] seg560 valid560

theorem f561 : RowForcing.Closed 15 s561 :=
  checked [] seg561 valid561

theorem f562 : RowForcing.Closed 15 s562 :=
  checked [⟨s561,f561⟩] seg562 valid562

theorem f563 : RowForcing.Closed 15 s563 :=
  checked [⟨s560,f560⟩,⟨s562,f562⟩] seg563 valid563

theorem f564 : RowForcing.Closed 15 s564 :=
  checked [⟨s557,f557⟩,⟨s563,f563⟩] seg564 valid564

theorem f565 : RowForcing.Closed 15 s565 :=
  checked [⟨s557,f557⟩,⟨s564,f564⟩] seg565 valid565

theorem f566 : RowForcing.Closed 15 s566 :=
  checked [] seg566 valid566

theorem f567 : RowForcing.Closed 15 s567 :=
  checked [⟨s566,f566⟩] seg567 valid567

theorem f568 : RowForcing.Closed 15 s568 :=
  checked [⟨s567,f567⟩] seg568 valid568

theorem f569 : RowForcing.Closed 15 s569 :=
  checked [⟨s565,f565⟩,⟨s568,f568⟩] seg569 valid569

theorem f570 : RowForcing.Closed 15 s570 :=
  checked [⟨s548,f548⟩,⟨s569,f569⟩] seg570 valid570

theorem f571 : RowForcing.Closed 15 s571 :=
  checked [⟨s570,f570⟩] seg571 valid571

theorem f572 : RowForcing.Closed 15 s572 :=
  checked [⟨s571,f571⟩] seg572 valid572

theorem f573 : RowForcing.Closed 15 s573 :=
  checked [] seg573 valid573

theorem f574 : RowForcing.Closed 15 s574 :=
  checked [⟨s573,f573⟩] seg574 valid574

theorem f575 : RowForcing.Closed 15 s575 :=
  checked [⟨s574,f574⟩] seg575 valid575

theorem f576 : RowForcing.Closed 15 s576 :=
  checked [] seg576 valid576

theorem f577 : RowForcing.Closed 15 s577 :=
  checked [⟨s576,f576⟩] seg577 valid577

theorem f578 : RowForcing.Closed 15 s578 :=
  checked [⟨s575,f575⟩,⟨s577,f577⟩] seg578 valid578

theorem f579 : RowForcing.Closed 15 s579 :=
  checked [⟨s578,f578⟩] seg579 valid579

theorem f580 : RowForcing.Closed 15 s580 :=
  checked [⟨s579,f579⟩] seg580 valid580

theorem f581 : RowForcing.Closed 15 s581 :=
  checked [⟨s580,f580⟩,⟨s247,f247⟩] seg581 valid581

theorem f582 : RowForcing.Closed 15 s582 :=
  checked [⟨s581,f581⟩] seg582 valid582

theorem f583 : RowForcing.Closed 15 s583 :=
  checked [⟨s582,f582⟩] seg583 valid583

theorem f584 : RowForcing.Closed 15 s584 :=
  checked [] seg584 valid584

theorem f585 : RowForcing.Closed 15 s585 :=
  checked [⟨s584,f584⟩] seg585 valid585

theorem f586 : RowForcing.Closed 15 s586 :=
  checked [⟨s585,f585⟩] seg586 valid586

theorem f587 : RowForcing.Closed 15 s587 :=
  checked [] seg587 valid587

theorem f588 : RowForcing.Closed 15 s588 :=
  checked [⟨s587,f587⟩] seg588 valid588

theorem f589 : RowForcing.Closed 15 s589 :=
  checked [⟨s586,f586⟩,⟨s588,f588⟩] seg589 valid589

theorem f590 : RowForcing.Closed 15 s590 :=
  checked [⟨s589,f589⟩] seg590 valid590

theorem f591 : RowForcing.Closed 15 s591 :=
  checked [⟨s590,f590⟩] seg591 valid591

theorem f592 : RowForcing.Closed 15 s592 :=
  checked [⟨s591,f591⟩] seg592 valid592

theorem f593 : RowForcing.Closed 15 s593 :=
  checked [⟨s592,f592⟩] seg593 valid593

theorem f594 : RowForcing.Closed 15 s594 :=
  checked [⟨s593,f593⟩] seg594 valid594

theorem f595 : RowForcing.Closed 15 s595 :=
  checked [⟨s594,f594⟩] seg595 valid595

theorem f596 : RowForcing.Closed 15 s596 :=
  checked [] seg596 valid596

theorem f597 : RowForcing.Closed 15 s597 :=
  checked [⟨s596,f596⟩] seg597 valid597

theorem f598 : RowForcing.Closed 15 s598 :=
  checked [⟨s597,f597⟩] seg598 valid598

theorem f599 : RowForcing.Closed 15 s599 :=
  checked [] seg599 valid599

theorem f600 : RowForcing.Closed 15 s600 :=
  checked [⟨s599,f599⟩] seg600 valid600

theorem f601 : RowForcing.Closed 15 s601 :=
  checked [⟨s598,f598⟩,⟨s600,f600⟩] seg601 valid601

theorem f602 : RowForcing.Closed 15 s602 :=
  checked [⟨s601,f601⟩] seg602 valid602

theorem f603 : RowForcing.Closed 15 s603 :=
  checked [⟨s602,f602⟩] seg603 valid603

theorem f604 : RowForcing.Closed 15 s604 :=
  checked [⟨s603,f603⟩] seg604 valid604

theorem f605 : RowForcing.Closed 15 s605 :=
  checked [] seg605 valid605

theorem f606 : RowForcing.Closed 15 s606 :=
  checked [⟨s605,f605⟩] seg606 valid606

theorem f607 : RowForcing.Closed 15 s607 :=
  checked [⟨s606,f606⟩] seg607 valid607

theorem f608 : RowForcing.Closed 15 s608 :=
  checked [⟨s604,f604⟩,⟨s72,f72⟩,⟨s607,f607⟩] seg608 valid608

theorem f609 : RowForcing.Closed 15 s609 :=
  checked [⟨s595,f595⟩,⟨s608,f608⟩] seg609 valid609

theorem f610 : RowForcing.Closed 15 s610 :=
  checked [⟨s609,f609⟩] seg610 valid610

theorem f611 : RowForcing.Closed 15 s611 :=
  checked [] seg611 valid611

theorem f612 : RowForcing.Closed 15 s612 :=
  checked [⟨s611,f611⟩] seg612 valid612

theorem f613 : RowForcing.Closed 15 s613 :=
  checked [⟨s612,f612⟩] seg613 valid613

theorem f614 : RowForcing.Closed 15 s614 :=
  checked [] seg614 valid614

theorem f615 : RowForcing.Closed 15 s615 :=
  checked [⟨s614,f614⟩] seg615 valid615

theorem f616 : RowForcing.Closed 15 s616 :=
  checked [⟨s613,f613⟩,⟨s615,f615⟩] seg616 valid616

theorem f617 : RowForcing.Closed 15 s617 :=
  checked [⟨s616,f616⟩] seg617 valid617

theorem f618 : RowForcing.Closed 15 s618 :=
  checked [⟨s617,f617⟩] seg618 valid618

theorem f619 : RowForcing.Closed 15 s619 :=
  checked [⟨s618,f618⟩,⟨s610,f610⟩] seg619 valid619

theorem f620 : RowForcing.Closed 15 s620 :=
  checked [] seg620 valid620

theorem f621 : RowForcing.Closed 15 s621 :=
  checked [⟨s620,f620⟩] seg621 valid621

theorem f622 : RowForcing.Closed 15 s622 :=
  checked [⟨s621,f621⟩] seg622 valid622

theorem f623 : RowForcing.Closed 15 s623 :=
  checked [] seg623 valid623

theorem f624 : RowForcing.Closed 15 s624 :=
  checked [⟨s623,f623⟩] seg624 valid624

theorem f625 : RowForcing.Closed 15 s625 :=
  checked [⟨s622,f622⟩,⟨s624,f624⟩] seg625 valid625

theorem f626 : RowForcing.Closed 15 s626 :=
  checked [⟨s625,f625⟩] seg626 valid626

theorem f627 : RowForcing.Closed 15 s627 :=
  checked [⟨s626,f626⟩] seg627 valid627

theorem f628 : RowForcing.Closed 15 s628 :=
  checked [⟨s627,f627⟩] seg628 valid628

theorem f629 : RowForcing.Closed 15 s629 :=
  checked [⟨s628,f628⟩] seg629 valid629

theorem f630 : RowForcing.Closed 15 s630 :=
  checked [⟨s629,f629⟩] seg630 valid630

theorem f631 : RowForcing.Closed 15 s631 :=
  checked [⟨s630,f630⟩] seg631 valid631

theorem f632 : RowForcing.Closed 15 s632 :=
  checked [] seg632 valid632

theorem f633 : RowForcing.Closed 15 s633 :=
  checked [⟨s632,f632⟩] seg633 valid633

theorem f634 : RowForcing.Closed 15 s634 :=
  checked [⟨s633,f633⟩] seg634 valid634

theorem f635 : RowForcing.Closed 15 s635 :=
  checked [] seg635 valid635

theorem f636 : RowForcing.Closed 15 s636 :=
  checked [⟨s635,f635⟩] seg636 valid636

theorem f637 : RowForcing.Closed 15 s637 :=
  checked [⟨s634,f634⟩,⟨s636,f636⟩] seg637 valid637

theorem f638 : RowForcing.Closed 15 s638 :=
  checked [⟨s634,f634⟩,⟨s637,f637⟩] seg638 valid638

theorem f639 : RowForcing.Closed 15 s639 :=
  checked [⟨s638,f638⟩] seg639 valid639

theorem f640 : RowForcing.Closed 15 s640 :=
  checked [] seg640 valid640

theorem f641 : RowForcing.Closed 15 s641 :=
  checked [⟨s640,f640⟩] seg641 valid641

theorem f642 : RowForcing.Closed 15 s642 :=
  checked [⟨s641,f641⟩] seg642 valid642

theorem f643 : RowForcing.Closed 15 s643 :=
  checked [⟨s639,f639⟩,⟨s642,f642⟩] seg643 valid643

theorem f644 : RowForcing.Closed 15 s644 :=
  checked [⟨s639,f639⟩,⟨s643,f643⟩] seg644 valid644

theorem f645 : RowForcing.Closed 15 s645 :=
  checked [⟨s201,f201⟩,⟨s644,f644⟩] seg645 valid645

theorem f646 : RowForcing.Closed 15 s646 :=
  checked [⟨s645,f645⟩] seg646 valid646

theorem f647 : RowForcing.Closed 15 s647 :=
  checked [] seg647 valid647

theorem f648 : RowForcing.Closed 15 s648 :=
  checked [] seg648 valid648

theorem f649 : RowForcing.Closed 15 s649 :=
  checked [⟨s647,f647⟩,⟨s648,f648⟩] seg649 valid649

theorem f650 : RowForcing.Closed 15 s650 :=
  checked [⟨s647,f647⟩,⟨s649,f649⟩] seg650 valid650

theorem f651 : RowForcing.Closed 15 s651 :=
  checked [⟨s647,f647⟩,⟨s650,f650⟩] seg651 valid651

theorem f652 : RowForcing.Closed 15 s652 :=
  checked [] seg652 valid652

theorem f653 : RowForcing.Closed 15 s653 :=
  checked [] seg653 valid653

theorem f654 : RowForcing.Closed 15 s654 :=
  checked [⟨s652,f652⟩,⟨s653,f653⟩,⟨s651,f651⟩] seg654 valid654

theorem f655 : RowForcing.Closed 15 s655 :=
  checked [⟨s651,f651⟩,⟨s654,f654⟩] seg655 valid655

theorem f656 : RowForcing.Closed 15 s656 :=
  checked [] seg656 valid656

theorem f657 : RowForcing.Closed 15 s657 :=
  checked [⟨s656,f656⟩] seg657 valid657

theorem f658 : RowForcing.Closed 15 s658 :=
  checked [⟨s657,f657⟩] seg658 valid658

theorem f659 : RowForcing.Closed 15 s659 :=
  checked [] seg659 valid659

theorem f660 : RowForcing.Closed 15 s660 :=
  checked [⟨s659,f659⟩] seg660 valid660

theorem f661 : RowForcing.Closed 15 s661 :=
  checked [⟨s658,f658⟩,⟨s660,f660⟩] seg661 valid661

theorem f662 : RowForcing.Closed 15 s662 :=
  checked [⟨s661,f661⟩] seg662 valid662

theorem f663 : RowForcing.Closed 15 s663 :=
  checked [⟨s662,f662⟩] seg663 valid663

theorem f664 : RowForcing.Closed 15 s664 :=
  checked [⟨s663,f663⟩] seg664 valid664

theorem f665 : RowForcing.Closed 15 s665 :=
  checked [⟨s664,f664⟩] seg665 valid665

theorem f666 : RowForcing.Closed 15 s666 :=
  checked [] seg666 valid666

theorem f667 : RowForcing.Closed 15 s667 :=
  checked [⟨s666,f666⟩] seg667 valid667

theorem f668 : RowForcing.Closed 15 s668 :=
  checked [⟨s667,f667⟩] seg668 valid668

theorem f669 : RowForcing.Closed 15 s669 :=
  checked [] seg669 valid669

theorem f670 : RowForcing.Closed 15 s670 :=
  checked [⟨s669,f669⟩] seg670 valid670

theorem f671 : RowForcing.Closed 15 s671 :=
  checked [⟨s668,f668⟩,⟨s670,f670⟩] seg671 valid671

theorem f672 : RowForcing.Closed 15 s672 :=
  checked [⟨s671,f671⟩] seg672 valid672

theorem f673 : RowForcing.Closed 15 s673 :=
  checked [⟨s672,f672⟩] seg673 valid673

theorem f674 : RowForcing.Closed 15 s674 :=
  checked [] seg674 valid674

theorem f675 : RowForcing.Closed 15 s675 :=
  checked [⟨s674,f674⟩] seg675 valid675

theorem f676 : RowForcing.Closed 15 s676 :=
  checked [⟨s675,f675⟩] seg676 valid676

theorem f677 : RowForcing.Closed 15 s677 :=
  checked [⟨s676,f676⟩] seg677 valid677

theorem f678 : RowForcing.Closed 15 s678 :=
  checked [⟨s677,f677⟩] seg678 valid678

theorem f679 : RowForcing.Closed 15 s679 :=
  checked [⟨s678,f678⟩,⟨s673,f673⟩] seg679 valid679

theorem f680 : RowForcing.Closed 15 s680 :=
  checked [⟨s673,f673⟩,⟨s679,f679⟩] seg680 valid680

theorem f681 : RowForcing.Closed 15 s681 :=
  checked [] seg681 valid681

theorem f682 : RowForcing.Closed 15 s682 :=
  checked [] seg682 valid682

theorem f683 : RowForcing.Closed 15 s683 :=
  checked [⟨s682,f682⟩] seg683 valid683

theorem f684 : RowForcing.Closed 15 s684 :=
  checked [⟨s683,f683⟩] seg684 valid684

theorem f685 : RowForcing.Closed 15 s685 :=
  checked [⟨s684,f684⟩] seg685 valid685

theorem f686 : RowForcing.Closed 15 s686 :=
  checked [⟨s681,f681⟩,⟨s685,f685⟩] seg686 valid686

theorem f687 : RowForcing.Closed 15 s687 :=
  checked [] seg687 valid687

theorem f688 : RowForcing.Closed 15 s688 :=
  checked [⟨s687,f687⟩] seg688 valid688

theorem f689 : RowForcing.Closed 15 s689 :=
  checked [⟨s688,f688⟩] seg689 valid689

theorem f690 : RowForcing.Closed 15 s690 :=
  checked [⟨s689,f689⟩] seg690 valid690

theorem f691 : RowForcing.Closed 15 s691 :=
  checked [] seg691 valid691

theorem f692 : RowForcing.Closed 15 s692 :=
  checked [] seg692 valid692

theorem f693 : RowForcing.Closed 15 s693 :=
  checked [⟨s692,f692⟩] seg693 valid693

theorem f694 : RowForcing.Closed 15 s694 :=
  checked [⟨s693,f693⟩] seg694 valid694

theorem f695 : RowForcing.Closed 15 s695 :=
  checked [] seg695 valid695

theorem f696 : RowForcing.Closed 15 s696 :=
  checked [⟨s695,f695⟩] seg696 valid696

theorem f697 : RowForcing.Closed 15 s697 :=
  checked [⟨s691,f691⟩,⟨s694,f694⟩,⟨s696,f696⟩] seg697 valid697

theorem f698 : RowForcing.Closed 15 s698 :=
  checked [⟨s691,f691⟩,⟨s697,f697⟩] seg698 valid698

theorem f699 : RowForcing.Closed 15 s699 :=
  checked [⟨s690,f690⟩,⟨s698,f698⟩] seg699 valid699

theorem f700 : RowForcing.Closed 15 s700 :=
  checked [⟨s699,f699⟩] seg700 valid700

theorem f701 : RowForcing.Closed 15 s701 :=
  checked [⟨s700,f700⟩] seg701 valid701

theorem f702 : RowForcing.Closed 15 s702 :=
  checked [] seg702 valid702

theorem f703 : RowForcing.Closed 15 s703 :=
  checked [⟨s702,f702⟩] seg703 valid703

theorem f704 : RowForcing.Closed 15 s704 :=
  checked [⟨s703,f703⟩] seg704 valid704

theorem f705 : RowForcing.Closed 15 s705 :=
  checked [] seg705 valid705

theorem f706 : RowForcing.Closed 15 s706 :=
  checked [⟨s705,f705⟩] seg706 valid706

theorem f707 : RowForcing.Closed 15 s707 :=
  checked [⟨s704,f704⟩,⟨s706,f706⟩] seg707 valid707

theorem f708 : RowForcing.Closed 15 s708 :=
  checked [⟨s707,f707⟩] seg708 valid708

theorem f709 : RowForcing.Closed 15 s709 :=
  checked [⟨s708,f708⟩] seg709 valid709

theorem f710 : RowForcing.Closed 15 s710 :=
  checked [] seg710 valid710

theorem f711 : RowForcing.Closed 15 s711 :=
  checked [⟨s710,f710⟩] seg711 valid711

theorem f712 : RowForcing.Closed 15 s712 :=
  checked [⟨s709,f709⟩,⟨s711,f711⟩] seg712 valid712

theorem f713 : RowForcing.Closed 15 s713 :=
  checked [⟨s712,f712⟩] seg713 valid713

theorem f714 : RowForcing.Closed 15 s714 :=
  checked [⟨s713,f713⟩] seg714 valid714

theorem f715 : RowForcing.Closed 15 s715 :=
  checked [] seg715 valid715

theorem f716 : RowForcing.Closed 15 s716 :=
  checked [⟨s715,f715⟩] seg716 valid716

theorem f717 : RowForcing.Closed 15 s717 :=
  checked [⟨s716,f716⟩] seg717 valid717

theorem f718 : RowForcing.Closed 15 s718 :=
  checked [⟨s717,f717⟩] seg718 valid718

theorem f719 : RowForcing.Closed 15 s719 :=
  checked [] seg719 valid719

theorem f720 : RowForcing.Closed 15 s720 :=
  checked [] seg720 valid720

theorem f721 : RowForcing.Closed 15 s721 :=
  checked [⟨s720,f720⟩] seg721 valid721

theorem f722 : RowForcing.Closed 15 s722 :=
  checked [⟨s721,f721⟩] seg722 valid722

theorem f723 : RowForcing.Closed 15 s723 :=
  checked [⟨s722,f722⟩] seg723 valid723

theorem f724 : RowForcing.Closed 15 s724 :=
  checked [] seg724 valid724

theorem f725 : RowForcing.Closed 15 s725 :=
  checked [] seg725 valid725

theorem f726 : RowForcing.Closed 15 s726 :=
  checked [⟨s725,f725⟩] seg726 valid726

theorem f727 : RowForcing.Closed 15 s727 :=
  checked [⟨s724,f724⟩,⟨s726,f726⟩] seg727 valid727

theorem f728 : RowForcing.Closed 15 s728 :=
  checked [⟨s723,f723⟩,⟨s727,f727⟩] seg728 valid728

theorem f729 : RowForcing.Closed 15 s729 :=
  checked [⟨s723,f723⟩,⟨s728,f728⟩] seg729 valid729

theorem f730 : RowForcing.Closed 15 s730 :=
  checked [⟨s729,f729⟩] seg730 valid730

theorem f731 : RowForcing.Closed 15 s731 :=
  checked [⟨s730,f730⟩] seg731 valid731

theorem f732 : RowForcing.Closed 15 s732 :=
  checked [⟨s714,f714⟩] seg732 valid732

theorem f733 : RowForcing.Closed 15 s733 :=
  checked [] seg733 valid733

theorem f734 : RowForcing.Closed 15 s734 :=
  checked [] seg734 valid734

theorem f735 : RowForcing.Closed 15 s735 :=
  checked [⟨s734,f734⟩] seg735 valid735

theorem f736 : RowForcing.Closed 15 s736 :=
  checked [⟨s733,f733⟩,⟨s735,f735⟩] seg736 valid736

theorem f737 : RowForcing.Closed 15 s737 :=
  checked [⟨s732,f732⟩,⟨s736,f736⟩] seg737 valid737

theorem f738 : RowForcing.Closed 15 s738 :=
  checked [⟨s732,f732⟩,⟨s737,f737⟩] seg738 valid738

theorem f739 : RowForcing.Closed 15 s739 :=
  checked [⟨s738,f738⟩] seg739 valid739

theorem f740 : RowForcing.Closed 15 s740 :=
  checked [⟨s739,f739⟩] seg740 valid740

theorem f741 : RowForcing.Closed 15 s741 :=
  checked [] seg741 valid741

theorem f742 : RowForcing.Closed 15 s742 :=
  checked [⟨s741,f741⟩] seg742 valid742

theorem f743 : RowForcing.Closed 15 s743 :=
  checked [⟨s742,f742⟩] seg743 valid743

theorem f744 : RowForcing.Closed 15 s744 :=
  checked [⟨s743,f743⟩] seg744 valid744

theorem f745 : RowForcing.Closed 15 s745 :=
  checked [] seg745 valid745

theorem f746 : RowForcing.Closed 15 s746 :=
  checked [] seg746 valid746

theorem f747 : RowForcing.Closed 15 s747 :=
  checked [⟨s746,f746⟩] seg747 valid747

theorem f748 : RowForcing.Closed 15 s748 :=
  checked [⟨s745,f745⟩,⟨s747,f747⟩] seg748 valid748

theorem f749 : RowForcing.Closed 15 s749 :=
  checked [⟨s744,f744⟩,⟨s748,f748⟩] seg749 valid749

theorem f750 : RowForcing.Closed 15 s750 :=
  checked [⟨s744,f744⟩,⟨s749,f749⟩] seg750 valid750

theorem f751 : RowForcing.Closed 15 s751 :=
  checked [⟨s731,f731⟩,⟨s740,f740⟩,⟨s750,f750⟩] seg751 valid751

theorem f752 : RowForcing.Closed 15 s752 :=
  checked [⟨s731,f731⟩,⟨s751,f751⟩] seg752 valid752

theorem f753 : RowForcing.Closed 15 s753 :=
  checked [⟨s719,f719⟩,⟨s752,f752⟩] seg753 valid753

theorem f754 : RowForcing.Closed 15 s754 :=
  checked [] seg754 valid754

theorem f755 : RowForcing.Closed 15 s755 :=
  checked [⟨s754,f754⟩] seg755 valid755

theorem f756 : RowForcing.Closed 15 s756 :=
  checked [⟨s755,f755⟩] seg756 valid756

theorem f757 : RowForcing.Closed 15 s757 :=
  checked [] seg757 valid757

theorem f758 : RowForcing.Closed 15 s758 :=
  checked [⟨s757,f757⟩] seg758 valid758

theorem f759 : RowForcing.Closed 15 s759 :=
  checked [⟨s756,f756⟩,⟨s758,f758⟩] seg759 valid759

theorem f760 : RowForcing.Closed 15 s760 :=
  checked [⟨s759,f759⟩] seg760 valid760

theorem f761 : RowForcing.Closed 15 s761 :=
  checked [⟨s760,f760⟩] seg761 valid761

theorem f762 : RowForcing.Closed 15 s762 :=
  checked [⟨s761,f761⟩] seg762 valid762

end ErdosGyarfas.Rows.K15
