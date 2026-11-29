import ErdosGyarfas.Rows.K15Data30
import ErdosGyarfas.Rows.K15Proof29

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f6523 : RowForcing.Closed 15 s6523 :=
  checked [⟨s6522,f6522⟩] seg6523 valid6523

theorem f6524 : RowForcing.Closed 15 s6524 :=
  checked [⟨s6523,f6523⟩] seg6524 valid6524

theorem f6525 : RowForcing.Closed 15 s6525 :=
  checked [] seg6525 valid6525

theorem f6526 : RowForcing.Closed 15 s6526 :=
  checked [⟨s6525,f6525⟩] seg6526 valid6526

theorem f6527 : RowForcing.Closed 15 s6527 :=
  checked [⟨s6520,f6520⟩,⟨s6524,f6524⟩,⟨s6526,f6526⟩] seg6527 valid6527

theorem f6528 : RowForcing.Closed 15 s6528 :=
  checked [⟨s6524,f6524⟩,⟨s6527,f6527⟩] seg6528 valid6528

theorem f6529 : RowForcing.Closed 15 s6529 :=
  checked [⟨s6520,f6520⟩,⟨s6528,f6528⟩] seg6529 valid6529

theorem f6530 : RowForcing.Closed 15 s6530 :=
  checked [⟨s6529,f6529⟩] seg6530 valid6530

theorem f6531 : RowForcing.Closed 15 s6531 :=
  checked [⟨s6530,f6530⟩] seg6531 valid6531

theorem f6532 : RowForcing.Closed 15 s6532 :=
  checked [] seg6532 valid6532

theorem f6533 : RowForcing.Closed 15 s6533 :=
  checked [⟨s6532,f6532⟩] seg6533 valid6533

theorem f6534 : RowForcing.Closed 15 s6534 :=
  checked [⟨s6533,f6533⟩] seg6534 valid6534

theorem f6535 : RowForcing.Closed 15 s6535 :=
  checked [⟨s6534,f6534⟩] seg6535 valid6535

theorem f6536 : RowForcing.Closed 15 s6536 :=
  checked [] seg6536 valid6536

theorem f6537 : RowForcing.Closed 15 s6537 :=
  checked [⟨s6536,f6536⟩] seg6537 valid6537

theorem f6538 : RowForcing.Closed 15 s6538 :=
  checked [⟨s6531,f6531⟩,⟨s6535,f6535⟩,⟨s6537,f6537⟩] seg6538 valid6538

theorem f6539 : RowForcing.Closed 15 s6539 :=
  checked [⟨s6531,f6531⟩,⟨s6535,f6535⟩,⟨s6538,f6538⟩] seg6539 valid6539

theorem f6540 : RowForcing.Closed 15 s6540 :=
  checked [⟨s6535,f6535⟩,⟨s6539,f6539⟩] seg6540 valid6540

theorem f6541 : RowForcing.Closed 15 s6541 :=
  checked [⟨s6535,f6535⟩,⟨s6540,f6540⟩] seg6541 valid6541

theorem f6542 : RowForcing.Closed 15 s6542 :=
  checked [⟨s6531,f6531⟩,⟨s6541,f6541⟩] seg6542 valid6542

theorem f6543 : RowForcing.Closed 15 s6543 :=
  checked [⟨s6531,f6531⟩,⟨s6542,f6542⟩] seg6543 valid6543

theorem f6544 : RowForcing.Closed 15 s6544 :=
  checked [⟨s6543,f6543⟩] seg6544 valid6544

theorem f6545 : RowForcing.Closed 15 s6545 :=
  checked [] seg6545 valid6545

theorem f6546 : RowForcing.Closed 15 s6546 :=
  checked [⟨s4707,f4707⟩,⟨s6545,f6545⟩] seg6546 valid6546

theorem f6547 : RowForcing.Closed 15 s6547 :=
  checked [⟨s6546,f6546⟩] seg6547 valid6547

theorem f6548 : RowForcing.Closed 15 s6548 :=
  checked [] seg6548 valid6548

theorem f6549 : RowForcing.Closed 15 s6549 :=
  checked [⟨s6548,f6548⟩] seg6549 valid6549

theorem f6550 : RowForcing.Closed 15 s6550 :=
  checked [⟨s6549,f6549⟩] seg6550 valid6550

theorem f6551 : RowForcing.Closed 15 s6551 :=
  checked [⟨s6550,f6550⟩] seg6551 valid6551

theorem f6552 : RowForcing.Closed 15 s6552 :=
  checked [] seg6552 valid6552

theorem f6553 : RowForcing.Closed 15 s6553 :=
  checked [⟨s6551,f6551⟩,⟨s6552,f6552⟩] seg6553 valid6553

theorem f6554 : RowForcing.Closed 15 s6554 :=
  checked [] seg6554 valid6554

theorem f6555 : RowForcing.Closed 15 s6555 :=
  checked [⟨s6554,f6554⟩] seg6555 valid6555

theorem f6556 : RowForcing.Closed 15 s6556 :=
  checked [⟨s6551,f6551⟩,⟨s6553,f6553⟩,⟨s6555,f6555⟩] seg6556 valid6556

theorem f6557 : RowForcing.Closed 15 s6557 :=
  checked [⟨s6551,f6551⟩,⟨s6553,f6553⟩,⟨s6556,f6556⟩] seg6557 valid6557

theorem f6558 : RowForcing.Closed 15 s6558 :=
  checked [⟨s6557,f6557⟩] seg6558 valid6558

theorem f6559 : RowForcing.Closed 15 s6559 :=
  checked [⟨s6558,f6558⟩] seg6559 valid6559

theorem f6560 : RowForcing.Closed 15 s6560 :=
  checked [] seg6560 valid6560

theorem f6561 : RowForcing.Closed 15 s6561 :=
  checked [⟨s6560,f6560⟩] seg6561 valid6561

theorem f6562 : RowForcing.Closed 15 s6562 :=
  checked [⟨s6561,f6561⟩] seg6562 valid6562

theorem f6563 : RowForcing.Closed 15 s6563 :=
  checked [⟨s6325,f6325⟩,⟨s6562,f6562⟩] seg6563 valid6563

theorem f6564 : RowForcing.Closed 15 s6564 :=
  checked [⟨s6563,f6563⟩] seg6564 valid6564

theorem f6565 : RowForcing.Closed 15 s6565 :=
  checked [] seg6565 valid6565

theorem f6566 : RowForcing.Closed 15 s6566 :=
  checked [⟨s6565,f6565⟩] seg6566 valid6566

theorem f6567 : RowForcing.Closed 15 s6567 :=
  checked [⟨s6566,f6566⟩] seg6567 valid6567

theorem f6568 : RowForcing.Closed 15 s6568 :=
  checked [⟨s6567,f6567⟩] seg6568 valid6568

theorem f6569 : RowForcing.Closed 15 s6569 :=
  checked [] seg6569 valid6569

theorem f6570 : RowForcing.Closed 15 s6570 :=
  checked [⟨s6569,f6569⟩] seg6570 valid6570

theorem f6571 : RowForcing.Closed 15 s6571 :=
  checked [⟨s6568,f6568⟩,⟨s6570,f6570⟩] seg6571 valid6571

theorem f6572 : RowForcing.Closed 15 s6572 :=
  checked [⟨s6564,f6564⟩,⟨s6571,f6571⟩] seg6572 valid6572

theorem f6573 : RowForcing.Closed 15 s6573 :=
  checked [⟨s6547,f6547⟩,⟨s6572,f6572⟩] seg6573 valid6573

theorem f6574 : RowForcing.Closed 15 s6574 :=
  checked [] seg6574 valid6574

theorem f6575 : RowForcing.Closed 15 s6575 :=
  checked [⟨s6574,f6574⟩] seg6575 valid6575

theorem f6576 : RowForcing.Closed 15 s6576 :=
  checked [⟨s6575,f6575⟩] seg6576 valid6576

theorem f6577 : RowForcing.Closed 15 s6577 :=
  checked [⟨s6576,f6576⟩] seg6577 valid6577

theorem f6578 : RowForcing.Closed 15 s6578 :=
  checked [⟨s6577,f6577⟩] seg6578 valid6578

theorem f6579 : RowForcing.Closed 15 s6579 :=
  checked [] seg6579 valid6579

theorem f6580 : RowForcing.Closed 15 s6580 :=
  checked [⟨s6579,f6579⟩] seg6580 valid6580

theorem f6581 : RowForcing.Closed 15 s6581 :=
  checked [⟨s6580,f6580⟩] seg6581 valid6581

theorem f6582 : RowForcing.Closed 15 s6582 :=
  checked [⟨s6581,f6581⟩] seg6582 valid6582

theorem f6583 : RowForcing.Closed 15 s6583 :=
  checked [] seg6583 valid6583

theorem f6584 : RowForcing.Closed 15 s6584 :=
  checked [⟨s6578,f6578⟩,⟨s6583,f6583⟩] seg6584 valid6584

theorem f6585 : RowForcing.Closed 15 s6585 :=
  checked [⟨s6578,f6578⟩,⟨s6582,f6582⟩,⟨s6584,f6584⟩] seg6585 valid6585

theorem f6586 : RowForcing.Closed 15 s6586 :=
  checked [⟨s6547,f6547⟩,⟨s6497,f6497⟩,⟨s6559,f6559⟩,⟨s6573,f6573⟩,⟨s6577,f6577⟩,⟨s6585,f6585⟩] seg6586 valid6586

theorem f6587 : RowForcing.Closed 15 s6587 :=
  checked [⟨s6547,f6547⟩,⟨s6497,f6497⟩,⟨s6559,f6559⟩,⟨s6573,f6573⟩,⟨s6586,f6586⟩] seg6587 valid6587

theorem f6588 : RowForcing.Closed 15 s6588 :=
  checked [⟨s6506,f6506⟩,⟨s6544,f6544⟩,⟨s6587,f6587⟩] seg6588 valid6588

theorem f6589 : RowForcing.Closed 15 s6589 :=
  checked [⟨s2993,f2993⟩,⟨s6325,f6325⟩,⟨s5008,f5008⟩,⟨s6497,f6497⟩,⟨s6588,f6588⟩] seg6589 valid6589

theorem f6590 : RowForcing.Closed 15 s6590 :=
  checked [] seg6590 valid6590

theorem f6591 : RowForcing.Closed 15 s6591 :=
  checked [] seg6591 valid6591

theorem f6592 : RowForcing.Closed 15 s6592 :=
  checked [] seg6592 valid6592

theorem f6593 : RowForcing.Closed 15 s6593 :=
  checked [⟨s6592,f6592⟩] seg6593 valid6593

theorem f6594 : RowForcing.Closed 15 s6594 :=
  checked [⟨s6593,f6593⟩] seg6594 valid6594

theorem f6595 : RowForcing.Closed 15 s6595 :=
  checked [⟨s6594,f6594⟩] seg6595 valid6595

theorem f6596 : RowForcing.Closed 15 s6596 :=
  checked [⟨s6594,f6594⟩,⟨s6595,f6595⟩] seg6596 valid6596

theorem f6597 : RowForcing.Closed 15 s6597 :=
  checked [⟨s6596,f6596⟩] seg6597 valid6597

theorem f6598 : RowForcing.Closed 15 s6598 :=
  checked [⟨s6597,f6597⟩] seg6598 valid6598

theorem f6599 : RowForcing.Closed 15 s6599 :=
  checked [⟨s6598,f6598⟩] seg6599 valid6599

theorem f6600 : RowForcing.Closed 15 s6600 :=
  checked [⟨s6599,f6599⟩] seg6600 valid6600

theorem f6601 : RowForcing.Closed 15 s6601 :=
  checked [⟨s6600,f6600⟩] seg6601 valid6601

theorem f6602 : RowForcing.Closed 15 s6602 :=
  checked [⟨s6392,f6392⟩,⟨s6601,f6601⟩] seg6602 valid6602

theorem f6603 : RowForcing.Closed 15 s6603 :=
  checked [⟨s6602,f6602⟩] seg6603 valid6603

theorem f6604 : RowForcing.Closed 15 s6604 :=
  checked [⟨s6603,f6603⟩] seg6604 valid6604

theorem f6605 : RowForcing.Closed 15 s6605 :=
  checked [⟨s6604,f6604⟩,⟨s2993,f2993⟩,⟨s6325,f6325⟩] seg6605 valid6605

theorem f6606 : RowForcing.Closed 15 s6606 :=
  checked [⟨s6605,f6605⟩] seg6606 valid6606

theorem f6607 : RowForcing.Closed 15 s6607 :=
  checked [⟨s6606,f6606⟩] seg6607 valid6607

theorem f6608 : RowForcing.Closed 15 s6608 :=
  checked [⟨s6607,f6607⟩] seg6608 valid6608

theorem f6609 : RowForcing.Closed 15 s6609 :=
  checked [⟨s6608,f6608⟩] seg6609 valid6609

theorem f6610 : RowForcing.Closed 15 s6610 :=
  checked [⟨s6609,f6609⟩] seg6610 valid6610

theorem f6611 : RowForcing.Closed 15 s6611 :=
  checked [⟨s6590,f6590⟩,⟨s6591,f6591⟩,⟨s6609,f6609⟩,⟨s4707,f4707⟩,⟨s6468,f6468⟩,⟨s5008,f5008⟩,⟨s6610,f6610⟩] seg6611 valid6611

theorem f6612 : RowForcing.Closed 15 s6612 :=
  checked [⟨s6335,f6335⟩,⟨s6392,f6392⟩,⟨s6468,f6468⟩,⟨s6589,f6589⟩,⟨s6611,f6611⟩] seg6612 valid6612

theorem f6613 : RowForcing.Closed 15 s6613 :=
  checked [] seg6613 valid6613

theorem f6614 : RowForcing.Closed 15 s6614 :=
  checked [⟨s6613,f6613⟩] seg6614 valid6614

theorem f6615 : RowForcing.Closed 15 s6615 :=
  checked [⟨s5634,f5634⟩,⟨s6614,f6614⟩] seg6615 valid6615

theorem f6616 : RowForcing.Closed 15 s6616 :=
  checked [] seg6616 valid6616

theorem f6617 : RowForcing.Closed 15 s6617 :=
  checked [⟨s5634,f5634⟩,⟨s4090,f4090⟩,⟨s6616,f6616⟩] seg6617 valid6617

theorem f6618 : RowForcing.Closed 15 s6618 :=
  checked [⟨s6615,f6615⟩,⟨s5634,f5634⟩,⟨s6617,f6617⟩] seg6618 valid6618

theorem f6619 : RowForcing.Closed 15 s6619 :=
  checked [⟨s6618,f6618⟩] seg6619 valid6619

theorem f6620 : RowForcing.Closed 15 s6620 :=
  checked [⟨s6619,f6619⟩] seg6620 valid6620

theorem f6621 : RowForcing.Closed 15 s6621 :=
  checked [⟨s6620,f6620⟩] seg6621 valid6621

theorem f6622 : RowForcing.Closed 15 s6622 :=
  checked [] seg6622 valid6622

theorem f6623 : RowForcing.Closed 15 s6623 :=
  checked [⟨s6622,f6622⟩] seg6623 valid6623

theorem f6624 : RowForcing.Closed 15 s6624 :=
  checked [⟨s6621,f6621⟩,⟨s6623,f6623⟩] seg6624 valid6624

theorem f6625 : RowForcing.Closed 15 s6625 :=
  checked [] seg6625 valid6625

theorem f6626 : RowForcing.Closed 15 s6626 :=
  checked [] seg6626 valid6626

theorem f6627 : RowForcing.Closed 15 s6627 :=
  checked [⟨s6626,f6626⟩] seg6627 valid6627

theorem f6628 : RowForcing.Closed 15 s6628 :=
  checked [⟨s6625,f6625⟩,⟨s6627,f6627⟩] seg6628 valid6628

theorem f6629 : RowForcing.Closed 15 s6629 :=
  checked [] seg6629 valid6629

theorem f6630 : RowForcing.Closed 15 s6630 :=
  checked [⟨s6629,f6629⟩] seg6630 valid6630

theorem f6631 : RowForcing.Closed 15 s6631 :=
  checked [] seg6631 valid6631

theorem f6632 : RowForcing.Closed 15 s6632 :=
  checked [⟨s6630,f6630⟩,⟨s6631,f6631⟩] seg6632 valid6632

theorem f6633 : RowForcing.Closed 15 s6633 :=
  checked [⟨s6628,f6628⟩,⟨s6630,f6630⟩,⟨s6632,f6632⟩] seg6633 valid6633

theorem f6634 : RowForcing.Closed 15 s6634 :=
  checked [⟨s6633,f6633⟩] seg6634 valid6634

theorem f6635 : RowForcing.Closed 15 s6635 :=
  checked [⟨s6634,f6634⟩] seg6635 valid6635

theorem f6636 : RowForcing.Closed 15 s6636 :=
  checked [] seg6636 valid6636

theorem f6637 : RowForcing.Closed 15 s6637 :=
  checked [⟨s6636,f6636⟩] seg6637 valid6637

theorem f6638 : RowForcing.Closed 15 s6638 :=
  checked [⟨s6637,f6637⟩] seg6638 valid6638

theorem f6639 : RowForcing.Closed 15 s6639 :=
  checked [] seg6639 valid6639

theorem f6640 : RowForcing.Closed 15 s6640 :=
  checked [⟨s6639,f6639⟩] seg6640 valid6640

theorem f6641 : RowForcing.Closed 15 s6641 :=
  checked [⟨s6638,f6638⟩,⟨s6640,f6640⟩] seg6641 valid6641

theorem f6642 : RowForcing.Closed 15 s6642 :=
  checked [⟨s6641,f6641⟩] seg6642 valid6642

theorem f6643 : RowForcing.Closed 15 s6643 :=
  checked [⟨s6642,f6642⟩] seg6643 valid6643

theorem f6644 : RowForcing.Closed 15 s6644 :=
  checked [⟨s6643,f6643⟩] seg6644 valid6644

theorem f6645 : RowForcing.Closed 15 s6645 :=
  checked [⟨s6644,f6644⟩] seg6645 valid6645

theorem f6646 : RowForcing.Closed 15 s6646 :=
  checked [⟨s6201,f6201⟩,⟨s6645,f6645⟩] seg6646 valid6646

theorem f6647 : RowForcing.Closed 15 s6647 :=
  checked [] seg6647 valid6647

theorem f6648 : RowForcing.Closed 15 s6648 :=
  checked [⟨s6646,f6646⟩,⟨s6647,f6647⟩] seg6648 valid6648

theorem f6649 : RowForcing.Closed 15 s6649 :=
  checked [⟨s6646,f6646⟩,⟨s6648,f6648⟩] seg6649 valid6649

theorem f6650 : RowForcing.Closed 15 s6650 :=
  checked [⟨s6646,f6646⟩,⟨s6649,f6649⟩] seg6650 valid6650

theorem f6651 : RowForcing.Closed 15 s6651 :=
  checked [] seg6651 valid6651

theorem f6652 : RowForcing.Closed 15 s6652 :=
  checked [⟨s6651,f6651⟩] seg6652 valid6652

theorem f6653 : RowForcing.Closed 15 s6653 :=
  checked [⟨s6652,f6652⟩] seg6653 valid6653

theorem f6654 : RowForcing.Closed 15 s6654 :=
  checked [⟨s6201,f6201⟩,⟨s6653,f6653⟩] seg6654 valid6654

theorem f6655 : RowForcing.Closed 15 s6655 :=
  checked [⟨s6650,f6650⟩,⟨s6654,f6654⟩] seg6655 valid6655

theorem f6656 : RowForcing.Closed 15 s6656 :=
  checked [] seg6656 valid6656

theorem f6657 : RowForcing.Closed 15 s6657 :=
  checked [⟨s6655,f6655⟩,⟨s6656,f6656⟩] seg6657 valid6657

theorem f6658 : RowForcing.Closed 15 s6658 :=
  checked [⟨s6655,f6655⟩,⟨s6650,f6650⟩,⟨s6657,f6657⟩] seg6658 valid6658

theorem f6659 : RowForcing.Closed 15 s6659 :=
  checked [⟨s6650,f6650⟩,⟨s6655,f6655⟩,⟨s6658,f6658⟩] seg6659 valid6659

theorem f6660 : RowForcing.Closed 15 s6660 :=
  checked [⟨s6635,f6635⟩,⟨s6659,f6659⟩] seg6660 valid6660

theorem f6661 : RowForcing.Closed 15 s6661 :=
  checked [⟨s6635,f6635⟩,⟨s6660,f6660⟩] seg6661 valid6661

theorem f6662 : RowForcing.Closed 15 s6662 :=
  checked [] seg6662 valid6662

theorem f6663 : RowForcing.Closed 15 s6663 :=
  checked [⟨s6662,f6662⟩] seg6663 valid6663

theorem f6664 : RowForcing.Closed 15 s6664 :=
  checked [⟨s6663,f6663⟩] seg6664 valid6664

theorem f6665 : RowForcing.Closed 15 s6665 :=
  checked [] seg6665 valid6665

theorem f6666 : RowForcing.Closed 15 s6666 :=
  checked [⟨s6665,f6665⟩] seg6666 valid6666

theorem f6667 : RowForcing.Closed 15 s6667 :=
  checked [⟨s4086,f4086⟩] seg6667 valid6667

theorem f6668 : RowForcing.Closed 15 s6668 :=
  checked [⟨s4086,f4086⟩,⟨s6667,f6667⟩] seg6668 valid6668

theorem f6669 : RowForcing.Closed 15 s6669 :=
  checked [] seg6669 valid6669

theorem f6670 : RowForcing.Closed 15 s6670 :=
  checked [⟨s6669,f6669⟩] seg6670 valid6670

theorem f6671 : RowForcing.Closed 15 s6671 :=
  checked [⟨s6664,f6664⟩,⟨s6670,f6670⟩] seg6671 valid6671

theorem f6672 : RowForcing.Closed 15 s6672 :=
  checked [⟨s6664,f6664⟩,⟨s6671,f6671⟩] seg6672 valid6672

theorem f6673 : RowForcing.Closed 15 s6673 :=
  checked [] seg6673 valid6673

theorem f6674 : RowForcing.Closed 15 s6674 :=
  checked [⟨s6673,f6673⟩] seg6674 valid6674

theorem f6675 : RowForcing.Closed 15 s6675 :=
  checked [⟨s6674,f6674⟩] seg6675 valid6675

theorem f6676 : RowForcing.Closed 15 s6676 :=
  checked [] seg6676 valid6676

theorem f6677 : RowForcing.Closed 15 s6677 :=
  checked [⟨s6676,f6676⟩] seg6677 valid6677

theorem f6678 : RowForcing.Closed 15 s6678 :=
  checked [] seg6678 valid6678

theorem f6679 : RowForcing.Closed 15 s6679 :=
  checked [⟨s6677,f6677⟩,⟨s6678,f6678⟩] seg6679 valid6679

theorem f6680 : RowForcing.Closed 15 s6680 :=
  checked [⟨s6679,f6679⟩] seg6680 valid6680

theorem f6681 : RowForcing.Closed 15 s6681 :=
  checked [⟨s6680,f6680⟩] seg6681 valid6681

theorem f6682 : RowForcing.Closed 15 s6682 :=
  checked [] seg6682 valid6682

theorem f6683 : RowForcing.Closed 15 s6683 :=
  checked [⟨s6682,f6682⟩] seg6683 valid6683

theorem f6684 : RowForcing.Closed 15 s6684 :=
  checked [] seg6684 valid6684

theorem f6685 : RowForcing.Closed 15 s6685 :=
  checked [⟨s6683,f6683⟩,⟨s6684,f6684⟩] seg6685 valid6685

theorem f6686 : RowForcing.Closed 15 s6686 :=
  checked [⟨s6681,f6681⟩,⟨s6685,f6685⟩] seg6686 valid6686

theorem f6687 : RowForcing.Closed 15 s6687 :=
  checked [⟨s6675,f6675⟩,⟨s6686,f6686⟩,⟨s5322,f5322⟩] seg6687 valid6687

theorem f6688 : RowForcing.Closed 15 s6688 :=
  checked [⟨s6672,f6672⟩,⟨s6687,f6687⟩] seg6688 valid6688

theorem f6689 : RowForcing.Closed 15 s6689 :=
  checked [⟨s5322,f5322⟩] seg6689 valid6689

theorem f6690 : RowForcing.Closed 15 s6690 :=
  checked [⟨s6661,f6661⟩,⟨s6664,f6664⟩,⟨s6666,f6666⟩,⟨s6668,f6668⟩,⟨s6688,f6688⟩,⟨s6689,f6689⟩] seg6690 valid6690

theorem f6691 : RowForcing.Closed 15 s6691 :=
  checked [] seg6691 valid6691

theorem f6692 : RowForcing.Closed 15 s6692 :=
  checked [⟨s6691,f6691⟩] seg6692 valid6692

theorem f6693 : RowForcing.Closed 15 s6693 :=
  checked [⟨s6692,f6692⟩] seg6693 valid6693

theorem f6694 : RowForcing.Closed 15 s6694 :=
  checked [⟨s6693,f6693⟩] seg6694 valid6694

theorem f6695 : RowForcing.Closed 15 s6695 :=
  checked [] seg6695 valid6695

theorem f6696 : RowForcing.Closed 15 s6696 :=
  checked [⟨s6695,f6695⟩] seg6696 valid6696

theorem f6697 : RowForcing.Closed 15 s6697 :=
  checked [⟨s6696,f6696⟩] seg6697 valid6697

theorem f6698 : RowForcing.Closed 15 s6698 :=
  checked [] seg6698 valid6698

theorem f6699 : RowForcing.Closed 15 s6699 :=
  checked [⟨s6698,f6698⟩] seg6699 valid6699

theorem f6700 : RowForcing.Closed 15 s6700 :=
  checked [⟨s6697,f6697⟩,⟨s6699,f6699⟩] seg6700 valid6700

theorem f6701 : RowForcing.Closed 15 s6701 :=
  checked [⟨s6697,f6697⟩,⟨s6700,f6700⟩] seg6701 valid6701

theorem f6702 : RowForcing.Closed 15 s6702 :=
  checked [⟨s6697,f6697⟩,⟨s6701,f6701⟩] seg6702 valid6702

theorem f6703 : RowForcing.Closed 15 s6703 :=
  checked [⟨s6702,f6702⟩] seg6703 valid6703

theorem f6704 : RowForcing.Closed 15 s6704 :=
  checked [⟨s6703,f6703⟩] seg6704 valid6704

theorem f6705 : RowForcing.Closed 15 s6705 :=
  checked [⟨s6704,f6704⟩] seg6705 valid6705

theorem f6706 : RowForcing.Closed 15 s6706 :=
  checked [⟨s6705,f6705⟩] seg6706 valid6706

theorem f6707 : RowForcing.Closed 15 s6707 :=
  checked [⟨s6706,f6706⟩] seg6707 valid6707

theorem f6708 : RowForcing.Closed 15 s6708 :=
  checked [⟨s6694,f6694⟩,⟨s6706,f6706⟩,⟨s6707,f6707⟩] seg6708 valid6708

theorem f6709 : RowForcing.Closed 15 s6709 :=
  checked [⟨s6694,f6694⟩,⟨s6708,f6708⟩] seg6709 valid6709

theorem f6710 : RowForcing.Closed 15 s6710 :=
  checked [⟨s967,f967⟩,⟨s6709,f6709⟩] seg6710 valid6710

theorem f6711 : RowForcing.Closed 15 s6711 :=
  checked [⟨s967,f967⟩,⟨s6710,f6710⟩] seg6711 valid6711

theorem f6712 : RowForcing.Closed 15 s6712 :=
  checked [⟨s6711,f6711⟩] seg6712 valid6712

theorem f6713 : RowForcing.Closed 15 s6713 :=
  checked [] seg6713 valid6713

theorem f6714 : RowForcing.Closed 15 s6714 :=
  checked [⟨s6713,f6713⟩] seg6714 valid6714

theorem f6715 : RowForcing.Closed 15 s6715 :=
  checked [⟨s6714,f6714⟩] seg6715 valid6715

theorem f6716 : RowForcing.Closed 15 s6716 :=
  checked [] seg6716 valid6716

theorem f6717 : RowForcing.Closed 15 s6717 :=
  checked [⟨s6716,f6716⟩] seg6717 valid6717

theorem f6718 : RowForcing.Closed 15 s6718 :=
  checked [⟨s6715,f6715⟩,⟨s6717,f6717⟩] seg6718 valid6718

theorem f6719 : RowForcing.Closed 15 s6719 :=
  checked [⟨s5634,f5634⟩,⟨s6712,f6712⟩,⟨s6718,f6718⟩] seg6719 valid6719

theorem f6720 : RowForcing.Closed 15 s6720 :=
  checked [⟨s5634,f5634⟩,⟨s6712,f6712⟩,⟨s6719,f6719⟩] seg6720 valid6720

theorem f6721 : RowForcing.Closed 15 s6721 :=
  checked [⟨s5634,f5634⟩,⟨s6712,f6712⟩,⟨s6720,f6720⟩] seg6721 valid6721

theorem f6722 : RowForcing.Closed 15 s6722 :=
  checked [⟨s4513,f4513⟩,⟨s6721,f6721⟩] seg6722 valid6722

theorem f6723 : RowForcing.Closed 15 s6723 :=
  checked [⟨s6722,f6722⟩] seg6723 valid6723

theorem f6724 : RowForcing.Closed 15 s6724 :=
  checked [⟨s4513,f4513⟩,⟨s6723,f6723⟩] seg6724 valid6724

theorem f6725 : RowForcing.Closed 15 s6725 :=
  checked [⟨s4513,f4513⟩,⟨s3952,f3952⟩,⟨s6723,f6723⟩,⟨s6724,f6724⟩] seg6725 valid6725

theorem f6726 : RowForcing.Closed 15 s6726 :=
  checked [] seg6726 valid6726

theorem f6727 : RowForcing.Closed 15 s6727 :=
  checked [] seg6727 valid6727

theorem f6728 : RowForcing.Closed 15 s6728 :=
  checked [⟨s6727,f6727⟩] seg6728 valid6728

theorem f6729 : RowForcing.Closed 15 s6729 :=
  checked [⟨s6728,f6728⟩] seg6729 valid6729

theorem f6730 : RowForcing.Closed 15 s6730 :=
  checked [⟨s6729,f6729⟩] seg6730 valid6730

theorem f6731 : RowForcing.Closed 15 s6731 :=
  checked [] seg6731 valid6731

theorem f6732 : RowForcing.Closed 15 s6732 :=
  checked [⟨s5776,f5776⟩,⟨s6731,f6731⟩] seg6732 valid6732

theorem f6733 : RowForcing.Closed 15 s6733 :=
  checked [⟨s6732,f6732⟩] seg6733 valid6733

theorem f6734 : RowForcing.Closed 15 s6734 :=
  checked [⟨s5776,f5776⟩,⟨s6731,f6731⟩] seg6734 valid6734

theorem f6735 : RowForcing.Closed 15 s6735 :=
  checked [⟨s6733,f6733⟩,⟨s6734,f6734⟩] seg6735 valid6735

theorem f6736 : RowForcing.Closed 15 s6736 :=
  checked [⟨s6730,f6730⟩,⟨s6731,f6731⟩,⟨s6735,f6735⟩] seg6736 valid6736

theorem f6737 : RowForcing.Closed 15 s6737 :=
  checked [⟨s6730,f6730⟩,⟨s6736,f6736⟩] seg6737 valid6737

theorem f6738 : RowForcing.Closed 15 s6738 :=
  checked [⟨s5695,f5695⟩,⟨s4150,f4150⟩,⟨s6737,f6737⟩] seg6738 valid6738

theorem f6739 : RowForcing.Closed 15 s6739 :=
  checked [⟨s6738,f6738⟩] seg6739 valid6739

theorem f6740 : RowForcing.Closed 15 s6740 :=
  checked [] seg6740 valid6740

theorem f6741 : RowForcing.Closed 15 s6741 :=
  checked [] seg6741 valid6741

theorem f6742 : RowForcing.Closed 15 s6742 :=
  checked [⟨s6741,f6741⟩] seg6742 valid6742

theorem f6743 : RowForcing.Closed 15 s6743 :=
  checked [⟨s6742,f6742⟩] seg6743 valid6743

theorem f6744 : RowForcing.Closed 15 s6744 :=
  checked [⟨s6743,f6743⟩] seg6744 valid6744

theorem f6745 : RowForcing.Closed 15 s6745 :=
  checked [] seg6745 valid6745

theorem f6746 : RowForcing.Closed 15 s6746 :=
  checked [⟨s6745,f6745⟩] seg6746 valid6746

theorem f6747 : RowForcing.Closed 15 s6747 :=
  checked [⟨s6744,f6744⟩,⟨s5695,f5695⟩,⟨s4150,f4150⟩,⟨s6740,f6740⟩,⟨s6746,f6746⟩] seg6747 valid6747

theorem f6748 : RowForcing.Closed 15 s6748 :=
  checked [⟨s6739,f6739⟩,⟨s6740,f6740⟩,⟨s6747,f6747⟩] seg6748 valid6748

theorem f6749 : RowForcing.Closed 15 s6749 :=
  checked [⟨s6739,f6739⟩,⟨s6748,f6748⟩] seg6749 valid6749

theorem f6750 : RowForcing.Closed 15 s6750 :=
  checked [] seg6750 valid6750

theorem f6751 : RowForcing.Closed 15 s6751 :=
  checked [⟨s6750,f6750⟩] seg6751 valid6751

theorem f6752 : RowForcing.Closed 15 s6752 :=
  checked [⟨s6751,f6751⟩] seg6752 valid6752

theorem f6753 : RowForcing.Closed 15 s6753 :=
  checked [] seg6753 valid6753

theorem f6754 : RowForcing.Closed 15 s6754 :=
  checked [] seg6754 valid6754

theorem f6755 : RowForcing.Closed 15 s6755 :=
  checked [⟨s6754,f6754⟩] seg6755 valid6755

theorem f6756 : RowForcing.Closed 15 s6756 :=
  checked [⟨s6753,f6753⟩,⟨s6755,f6755⟩] seg6756 valid6756

theorem f6757 : RowForcing.Closed 15 s6757 :=
  checked [⟨s6752,f6752⟩,⟨s6756,f6756⟩] seg6757 valid6757

theorem f6758 : RowForcing.Closed 15 s6758 :=
  checked [⟨s6757,f6757⟩] seg6758 valid6758

theorem f6759 : RowForcing.Closed 15 s6759 :=
  checked [⟨s6758,f6758⟩] seg6759 valid6759

theorem f6760 : RowForcing.Closed 15 s6760 :=
  checked [] seg6760 valid6760

theorem f6761 : RowForcing.Closed 15 s6761 :=
  checked [] seg6761 valid6761

theorem f6762 : RowForcing.Closed 15 s6762 :=
  checked [⟨s6760,f6760⟩,⟨s6761,f6761⟩] seg6762 valid6762

theorem f6763 : RowForcing.Closed 15 s6763 :=
  checked [] seg6763 valid6763

theorem f6764 : RowForcing.Closed 15 s6764 :=
  checked [⟨s6763,f6763⟩] seg6764 valid6764

theorem f6765 : RowForcing.Closed 15 s6765 :=
  checked [] seg6765 valid6765

theorem f6766 : RowForcing.Closed 15 s6766 :=
  checked [⟨s5695,f5695⟩,⟨s6765,f6765⟩] seg6766 valid6766

theorem f6767 : RowForcing.Closed 15 s6767 :=
  checked [] seg6767 valid6767

theorem f6768 : RowForcing.Closed 15 s6768 :=
  checked [⟨s6767,f6767⟩] seg6768 valid6768

theorem f6769 : RowForcing.Closed 15 s6769 :=
  checked [] seg6769 valid6769

theorem f6770 : RowForcing.Closed 15 s6770 :=
  checked [⟨s6769,f6769⟩] seg6770 valid6770

theorem f6771 : RowForcing.Closed 15 s6771 :=
  checked [] seg6771 valid6771

theorem f6772 : RowForcing.Closed 15 s6772 :=
  checked [] seg6772 valid6772

theorem f6773 : RowForcing.Closed 15 s6773 :=
  checked [⟨s6771,f6771⟩,⟨s6772,f6772⟩] seg6773 valid6773

theorem f6774 : RowForcing.Closed 15 s6774 :=
  checked [⟨s6768,f6768⟩,⟨s6770,f6770⟩,⟨s6764,f6764⟩,⟨s6773,f6773⟩] seg6774 valid6774

theorem f6775 : RowForcing.Closed 15 s6775 :=
  checked [⟨s6762,f6762⟩,⟨s6764,f6764⟩,⟨s6766,f6766⟩,⟨s6774,f6774⟩] seg6775 valid6775

theorem f6776 : RowForcing.Closed 15 s6776 :=
  checked [] seg6776 valid6776

theorem f6777 : RowForcing.Closed 15 s6777 :=
  checked [⟨s6776,f6776⟩] seg6777 valid6777

theorem f6778 : RowForcing.Closed 15 s6778 :=
  checked [⟨s6777,f6777⟩] seg6778 valid6778

theorem f6779 : RowForcing.Closed 15 s6779 :=
  checked [⟨s6778,f6778⟩] seg6779 valid6779

theorem f6780 : RowForcing.Closed 15 s6780 :=
  checked [⟨s6624,f6624⟩] seg6780 valid6780

theorem f6781 : RowForcing.Closed 15 s6781 :=
  checked [⟨s6780,f6780⟩,⟨s5252,f5252⟩] seg6781 valid6781

theorem f6782 : RowForcing.Closed 15 s6782 :=
  checked [] seg6782 valid6782

theorem f6783 : RowForcing.Closed 15 s6783 :=
  checked [⟨s6782,f6782⟩] seg6783 valid6783

theorem f6784 : RowForcing.Closed 15 s6784 :=
  checked [⟨s6783,f6783⟩] seg6784 valid6784

theorem f6785 : RowForcing.Closed 15 s6785 :=
  checked [] seg6785 valid6785

theorem f6786 : RowForcing.Closed 15 s6786 :=
  checked [⟨s5695,f5695⟩,⟨s6785,f6785⟩] seg6786 valid6786

theorem f6787 : RowForcing.Closed 15 s6787 :=
  checked [⟨s6784,f6784⟩,⟨s6786,f6786⟩] seg6787 valid6787

theorem f6788 : RowForcing.Closed 15 s6788 :=
  checked [⟨s6787,f6787⟩] seg6788 valid6788

theorem f6789 : RowForcing.Closed 15 s6789 :=
  checked [⟨s6787,f6787⟩,⟨s6788,f6788⟩] seg6789 valid6789

theorem f6790 : RowForcing.Closed 15 s6790 :=
  checked [⟨s6781,f6781⟩,⟨s6789,f6789⟩] seg6790 valid6790

theorem f6791 : RowForcing.Closed 15 s6791 :=
  checked [⟨s6726,f6726⟩,⟨s6749,f6749⟩,⟨s6759,f6759⟩,⟨s6775,f6775⟩,⟨s6779,f6779⟩,⟨s6790,f6790⟩] seg6791 valid6791

theorem f6792 : RowForcing.Closed 15 s6792 :=
  checked [⟨s2990,f2990⟩] seg6792 valid6792

theorem f6793 : RowForcing.Closed 15 s6793 :=
  checked [⟨s6792,f6792⟩,⟨s2990,f2990⟩] seg6793 valid6793

theorem f6794 : RowForcing.Closed 15 s6794 :=
  checked [⟨s6793,f6793⟩] seg6794 valid6794

theorem f6795 : RowForcing.Closed 15 s6795 :=
  checked [] seg6795 valid6795

theorem f6796 : RowForcing.Closed 15 s6796 :=
  checked [⟨s6795,f6795⟩] seg6796 valid6796

end ErdosGyarfas.Rows.K15
