import ErdosGyarfas.Rows.K15Data46
import ErdosGyarfas.Rows.K15Proof45

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f9612 : RowForcing.Closed 15 s9612 :=
  checked [⟨s9611,f9611⟩] seg9612 valid9612

theorem f9613 : RowForcing.Closed 15 s9613 :=
  checked [⟨s9612,f9612⟩] seg9613 valid9613

theorem f9614 : RowForcing.Closed 15 s9614 :=
  checked [] seg9614 valid9614

theorem f9615 : RowForcing.Closed 15 s9615 :=
  checked [⟨s9614,f9614⟩] seg9615 valid9615

theorem f9616 : RowForcing.Closed 15 s9616 :=
  checked [⟨s9615,f9615⟩] seg9616 valid9616

theorem f9617 : RowForcing.Closed 15 s9617 :=
  checked [] seg9617 valid9617

theorem f9618 : RowForcing.Closed 15 s9618 :=
  checked [⟨s9617,f9617⟩] seg9618 valid9618

theorem f9619 : RowForcing.Closed 15 s9619 :=
  checked [⟨s9616,f9616⟩,⟨s9618,f9618⟩] seg9619 valid9619

theorem f9620 : RowForcing.Closed 15 s9620 :=
  checked [⟨s9609,f9609⟩,⟨s9619,f9619⟩] seg9620 valid9620

theorem f9621 : RowForcing.Closed 15 s9621 :=
  checked [⟨s9620,f9620⟩] seg9621 valid9621

theorem f9622 : RowForcing.Closed 15 s9622 :=
  checked [⟨s9621,f9621⟩] seg9622 valid9622

theorem f9623 : RowForcing.Closed 15 s9623 :=
  checked [⟨s9622,f9622⟩] seg9623 valid9623

theorem f9624 : RowForcing.Closed 15 s9624 :=
  checked [⟨s9623,f9623⟩,⟨s9613,f9613⟩] seg9624 valid9624

theorem f9625 : RowForcing.Closed 15 s9625 :=
  checked [⟨s9613,f9613⟩,⟨s9551,f9551⟩,⟨s9624,f9624⟩] seg9625 valid9625

theorem f9626 : RowForcing.Closed 15 s9626 :=
  checked [⟨s9580,f9580⟩,⟨s9609,f9609⟩,⟨s9625,f9625⟩] seg9626 valid9626

theorem f9627 : RowForcing.Closed 15 s9627 :=
  checked [⟨s9580,f9580⟩,⟨s9626,f9626⟩] seg9627 valid9627

theorem f9628 : RowForcing.Closed 15 s9628 :=
  checked [⟨s9551,f9551⟩,⟨s9627,f9627⟩] seg9628 valid9628

theorem f9629 : RowForcing.Closed 15 s9629 :=
  checked [⟨s9628,f9628⟩] seg9629 valid9629

theorem f9630 : RowForcing.Closed 15 s9630 :=
  checked [⟨s9628,f9628⟩] seg9630 valid9630

theorem f9631 : RowForcing.Closed 15 s9631 :=
  checked [⟨s9630,f9630⟩] seg9631 valid9631

theorem f9632 : RowForcing.Closed 15 s9632 :=
  checked [⟨s9631,f9631⟩] seg9632 valid9632

theorem f9633 : RowForcing.Closed 15 s9633 :=
  checked [⟨s9628,f9628⟩] seg9633 valid9633

theorem f9634 : RowForcing.Closed 15 s9634 :=
  checked [⟨s9633,f9633⟩] seg9634 valid9634

theorem f9635 : RowForcing.Closed 15 s9635 :=
  checked [⟨s9628,f9628⟩] seg9635 valid9635

theorem f9636 : RowForcing.Closed 15 s9636 :=
  checked [⟨s9634,f9634⟩,⟨s9635,f9635⟩] seg9636 valid9636

theorem f9637 : RowForcing.Closed 15 s9637 :=
  checked [⟨s9636,f9636⟩] seg9637 valid9637

theorem f9638 : RowForcing.Closed 15 s9638 :=
  checked [⟨s9637,f9637⟩] seg9638 valid9638

theorem f9639 : RowForcing.Closed 15 s9639 :=
  checked [⟨s9638,f9638⟩] seg9639 valid9639

theorem f9640 : RowForcing.Closed 15 s9640 :=
  checked [⟨s9639,f9639⟩,⟨s9632,f9632⟩] seg9640 valid9640

theorem f9641 : RowForcing.Closed 15 s9641 :=
  checked [⟨s9632,f9632⟩,⟨s9629,f9629⟩,⟨s9640,f9640⟩] seg9641 valid9641

theorem f9642 : RowForcing.Closed 15 s9642 :=
  checked [⟨s9629,f9629⟩,⟨s9641,f9641⟩] seg9642 valid9642

theorem f9643 : RowForcing.Closed 15 s9643 :=
  checked [⟨s9523,f9523⟩,⟨s9628,f9628⟩,⟨s9530,f9530⟩,⟨s9642,f9642⟩] seg9643 valid9643

theorem f9644 : RowForcing.Closed 15 s9644 :=
  checked [⟨s9523,f9523⟩,⟨s9530,f9530⟩,⟨s9628,f9628⟩,⟨s9643,f9643⟩] seg9644 valid9644

theorem f9645 : RowForcing.Closed 15 s9645 :=
  checked [⟨s9523,f9523⟩,⟨s9530,f9530⟩,⟨s9644,f9644⟩] seg9645 valid9645

theorem f9646 : RowForcing.Closed 15 s9646 :=
  checked [⟨s9465,f9465⟩,⟨s9523,f9523⟩,⟨s9645,f9645⟩] seg9646 valid9646

theorem f9647 : RowForcing.Closed 15 s9647 :=
  checked [⟨s9523,f9523⟩,⟨s9646,f9646⟩] seg9647 valid9647

theorem f9648 : RowForcing.Closed 15 s9648 :=
  checked [⟨s9465,f9465⟩,⟨s9647,f9647⟩] seg9648 valid9648

theorem f9649 : RowForcing.Closed 15 s9649 :=
  checked [] seg9649 valid9649

theorem f9650 : RowForcing.Closed 15 s9650 :=
  checked [⟨s9649,f9649⟩] seg9650 valid9650

theorem f9651 : RowForcing.Closed 15 s9651 :=
  checked [⟨s9650,f9650⟩] seg9651 valid9651

theorem f9652 : RowForcing.Closed 15 s9652 :=
  checked [] seg9652 valid9652

theorem f9653 : RowForcing.Closed 15 s9653 :=
  checked [⟨s9652,f9652⟩] seg9653 valid9653

theorem f9654 : RowForcing.Closed 15 s9654 :=
  checked [⟨s9653,f9653⟩] seg9654 valid9654

theorem f9655 : RowForcing.Closed 15 s9655 :=
  checked [] seg9655 valid9655

theorem f9656 : RowForcing.Closed 15 s9656 :=
  checked [⟨s9655,f9655⟩] seg9656 valid9656

theorem f9657 : RowForcing.Closed 15 s9657 :=
  checked [⟨s9654,f9654⟩,⟨s9656,f9656⟩] seg9657 valid9657

theorem f9658 : RowForcing.Closed 15 s9658 :=
  checked [⟨s9651,f9651⟩,⟨s9657,f9657⟩] seg9658 valid9658

theorem f9659 : RowForcing.Closed 15 s9659 :=
  checked [⟨s9651,f9651⟩,⟨s9658,f9658⟩] seg9659 valid9659

theorem f9660 : RowForcing.Closed 15 s9660 :=
  checked [⟨s9659,f9659⟩] seg9660 valid9660

theorem f9661 : RowForcing.Closed 15 s9661 :=
  checked [] seg9661 valid9661

theorem f9662 : RowForcing.Closed 15 s9662 :=
  checked [] seg9662 valid9662

theorem f9663 : RowForcing.Closed 15 s9663 :=
  checked [⟨s9662,f9662⟩] seg9663 valid9663

theorem f9664 : RowForcing.Closed 15 s9664 :=
  checked [⟨s9663,f9663⟩] seg9664 valid9664

theorem f9665 : RowForcing.Closed 15 s9665 :=
  checked [⟨s9661,f9661⟩,⟨s9664,f9664⟩] seg9665 valid9665

theorem f9666 : RowForcing.Closed 15 s9666 :=
  checked [⟨s9665,f9665⟩] seg9666 valid9666

theorem f9667 : RowForcing.Closed 15 s9667 :=
  checked [⟨s9660,f9660⟩,⟨s9666,f9666⟩] seg9667 valid9667

theorem f9668 : RowForcing.Closed 15 s9668 :=
  checked [⟨s9648,f9648⟩,⟨s9667,f9667⟩] seg9668 valid9668

theorem f9669 : RowForcing.Closed 15 s9669 :=
  checked [⟨s9668,f9668⟩] seg9669 valid9669

theorem f9670 : RowForcing.Closed 15 s9670 :=
  checked [⟨s9669,f9669⟩] seg9670 valid9670

theorem f9671 : RowForcing.Closed 15 s9671 :=
  checked [] seg9671 valid9671

theorem f9672 : RowForcing.Closed 15 s9672 :=
  checked [⟨s9671,f9671⟩] seg9672 valid9672

theorem f9673 : RowForcing.Closed 15 s9673 :=
  checked [⟨s9672,f9672⟩] seg9673 valid9673

theorem f9674 : RowForcing.Closed 15 s9674 :=
  checked [] seg9674 valid9674

theorem f9675 : RowForcing.Closed 15 s9675 :=
  checked [⟨s9674,f9674⟩] seg9675 valid9675

theorem f9676 : RowForcing.Closed 15 s9676 :=
  checked [⟨s9673,f9673⟩,⟨s9675,f9675⟩] seg9676 valid9676

theorem f9677 : RowForcing.Closed 15 s9677 :=
  checked [⟨s9676,f9676⟩] seg9677 valid9677

theorem f9678 : RowForcing.Closed 15 s9678 :=
  checked [⟨s9677,f9677⟩] seg9678 valid9678

theorem f9679 : RowForcing.Closed 15 s9679 :=
  checked [] seg9679 valid9679

theorem f9680 : RowForcing.Closed 15 s9680 :=
  checked [⟨s9679,f9679⟩] seg9680 valid9680

theorem f9681 : RowForcing.Closed 15 s9681 :=
  checked [⟨s9680,f9680⟩] seg9681 valid9681

theorem f9682 : RowForcing.Closed 15 s9682 :=
  checked [⟨s9681,f9681⟩] seg9682 valid9682

theorem f9683 : RowForcing.Closed 15 s9683 :=
  checked [] seg9683 valid9683

theorem f9684 : RowForcing.Closed 15 s9684 :=
  checked [⟨s9683,f9683⟩] seg9684 valid9684

theorem f9685 : RowForcing.Closed 15 s9685 :=
  checked [⟨s9682,f9682⟩,⟨s9684,f9684⟩] seg9685 valid9685

theorem f9686 : RowForcing.Closed 15 s9686 :=
  checked [⟨s9682,f9682⟩,⟨s9685,f9685⟩] seg9686 valid9686

theorem f9687 : RowForcing.Closed 15 s9687 :=
  checked [⟨s9678,f9678⟩,⟨s9686,f9686⟩] seg9687 valid9687

theorem f9688 : RowForcing.Closed 15 s9688 :=
  checked [⟨s9678,f9678⟩,⟨s9687,f9687⟩] seg9688 valid9688

theorem f9689 : RowForcing.Closed 15 s9689 :=
  checked [⟨s9688,f9688⟩] seg9689 valid9689

theorem f9690 : RowForcing.Closed 15 s9690 :=
  checked [] seg9690 valid9690

theorem f9691 : RowForcing.Closed 15 s9691 :=
  checked [⟨s9690,f9690⟩] seg9691 valid9691

theorem f9692 : RowForcing.Closed 15 s9692 :=
  checked [⟨s9691,f9691⟩] seg9692 valid9692

theorem f9693 : RowForcing.Closed 15 s9693 :=
  checked [⟨s9692,f9692⟩] seg9693 valid9693

theorem f9694 : RowForcing.Closed 15 s9694 :=
  checked [⟨s9693,f9693⟩] seg9694 valid9694

theorem f9695 : RowForcing.Closed 15 s9695 :=
  checked [⟨s9694,f9694⟩] seg9695 valid9695

theorem f9696 : RowForcing.Closed 15 s9696 :=
  checked [] seg9696 valid9696

theorem f9697 : RowForcing.Closed 15 s9697 :=
  checked [⟨s9696,f9696⟩] seg9697 valid9697

theorem f9698 : RowForcing.Closed 15 s9698 :=
  checked [⟨s9697,f9697⟩] seg9698 valid9698

theorem f9699 : RowForcing.Closed 15 s9699 :=
  checked [⟨s9698,f9698⟩] seg9699 valid9699

theorem f9700 : RowForcing.Closed 15 s9700 :=
  checked [⟨s9695,f9695⟩,⟨s9699,f9699⟩] seg9700 valid9700

theorem f9701 : RowForcing.Closed 15 s9701 :=
  checked [⟨s9700,f9700⟩] seg9701 valid9701

theorem f9702 : RowForcing.Closed 15 s9702 :=
  checked [] seg9702 valid9702

theorem f9703 : RowForcing.Closed 15 s9703 :=
  checked [] seg9703 valid9703

theorem f9704 : RowForcing.Closed 15 s9704 :=
  checked [⟨s9703,f9703⟩] seg9704 valid9704

theorem f9705 : RowForcing.Closed 15 s9705 :=
  checked [⟨s9704,f9704⟩] seg9705 valid9705

theorem f9706 : RowForcing.Closed 15 s9706 :=
  checked [] seg9706 valid9706

theorem f9707 : RowForcing.Closed 15 s9707 :=
  checked [⟨s9706,f9706⟩] seg9707 valid9707

theorem f9708 : RowForcing.Closed 15 s9708 :=
  checked [⟨s9702,f9702⟩,⟨s9705,f9705⟩,⟨s3300,f3300⟩,⟨s9707,f9707⟩] seg9708 valid9708

theorem f9709 : RowForcing.Closed 15 s9709 :=
  checked [⟨s9702,f9702⟩,⟨s9708,f9708⟩] seg9709 valid9709

theorem f9710 : RowForcing.Closed 15 s9710 :=
  checked [⟨s9709,f9709⟩] seg9710 valid9710

theorem f9711 : RowForcing.Closed 15 s9711 :=
  checked [⟨s9689,f9689⟩,⟨s9701,f9701⟩,⟨s3430,f3430⟩,⟨s9710,f9710⟩] seg9711 valid9711

theorem f9712 : RowForcing.Closed 15 s9712 :=
  checked [⟨s5634,f5634⟩,⟨s9711,f9711⟩] seg9712 valid9712

theorem f9713 : RowForcing.Closed 15 s9713 :=
  checked [⟨s9670,f9670⟩,⟨s9712,f9712⟩] seg9713 valid9713

theorem f9714 : RowForcing.Closed 15 s9714 :=
  checked [] seg9714 valid9714

theorem f9715 : RowForcing.Closed 15 s9715 :=
  checked [⟨s6690,f6690⟩] seg9715 valid9715

theorem f9716 : RowForcing.Closed 15 s9716 :=
  checked [] seg9716 valid9716

theorem f9717 : RowForcing.Closed 15 s9717 :=
  checked [⟨s9716,f9716⟩] seg9717 valid9717

theorem f9718 : RowForcing.Closed 15 s9718 :=
  checked [⟨s9717,f9717⟩] seg9718 valid9718

theorem f9719 : RowForcing.Closed 15 s9719 :=
  checked [] seg9719 valid9719

theorem f9720 : RowForcing.Closed 15 s9720 :=
  checked [⟨s9719,f9719⟩] seg9720 valid9720

theorem f9721 : RowForcing.Closed 15 s9721 :=
  checked [⟨s9718,f9718⟩,⟨s9720,f9720⟩] seg9721 valid9721

theorem f9722 : RowForcing.Closed 15 s9722 :=
  checked [⟨s9715,f9715⟩,⟨s9721,f9721⟩] seg9722 valid9722

theorem f9723 : RowForcing.Closed 15 s9723 :=
  checked [⟨s9714,f9714⟩,⟨s9722,f9722⟩] seg9723 valid9723

theorem f9724 : RowForcing.Closed 15 s9724 :=
  checked [⟨s9723,f9723⟩] seg9724 valid9724

theorem f9725 : RowForcing.Closed 15 s9725 :=
  checked [⟨s9724,f9724⟩] seg9725 valid9725

theorem f9726 : RowForcing.Closed 15 s9726 :=
  checked [] seg9726 valid9726

theorem f9727 : RowForcing.Closed 15 s9727 :=
  checked [⟨s9725,f9725⟩,⟨s9726,f9726⟩] seg9727 valid9727

theorem f9728 : RowForcing.Closed 15 s9728 :=
  checked [⟨s9727,f9727⟩] seg9728 valid9728

theorem f9729 : RowForcing.Closed 15 s9729 :=
  checked [] seg9729 valid9729

theorem f9730 : RowForcing.Closed 15 s9730 :=
  checked [] seg9730 valid9730

theorem f9731 : RowForcing.Closed 15 s9731 :=
  checked [⟨s9730,f9730⟩] seg9731 valid9731

theorem f9732 : RowForcing.Closed 15 s9732 :=
  checked [⟨s9731,f9731⟩] seg9732 valid9732

theorem f9733 : RowForcing.Closed 15 s9733 :=
  checked [⟨s9732,f9732⟩] seg9733 valid9733

theorem f9734 : RowForcing.Closed 15 s9734 :=
  checked [] seg9734 valid9734

theorem f9735 : RowForcing.Closed 15 s9735 :=
  checked [] seg9735 valid9735

theorem f9736 : RowForcing.Closed 15 s9736 :=
  checked [⟨s9735,f9735⟩] seg9736 valid9736

theorem f9737 : RowForcing.Closed 15 s9737 :=
  checked [⟨s9736,f9736⟩] seg9737 valid9737

theorem f9738 : RowForcing.Closed 15 s9738 :=
  checked [⟨s9737,f9737⟩] seg9738 valid9738

theorem f9739 : RowForcing.Closed 15 s9739 :=
  checked [] seg9739 valid9739

theorem f9740 : RowForcing.Closed 15 s9740 :=
  checked [] seg9740 valid9740

theorem f9741 : RowForcing.Closed 15 s9741 :=
  checked [⟨s9740,f9740⟩] seg9741 valid9741

theorem f9742 : RowForcing.Closed 15 s9742 :=
  checked [⟨s9741,f9741⟩] seg9742 valid9742

theorem f9743 : RowForcing.Closed 15 s9743 :=
  checked [⟨s9742,f9742⟩] seg9743 valid9743

theorem f9744 : RowForcing.Closed 15 s9744 :=
  checked [] seg9744 valid9744

theorem f9745 : RowForcing.Closed 15 s9745 :=
  checked [⟨s9744,f9744⟩] seg9745 valid9745

theorem f9746 : RowForcing.Closed 15 s9746 :=
  checked [⟨s9743,f9743⟩,⟨s9745,f9745⟩] seg9746 valid9746

theorem f9747 : RowForcing.Closed 15 s9747 :=
  checked [⟨s9743,f9743⟩,⟨s9746,f9746⟩] seg9747 valid9747

theorem f9748 : RowForcing.Closed 15 s9748 :=
  checked [⟨s9747,f9747⟩] seg9748 valid9748

theorem f9749 : RowForcing.Closed 15 s9749 :=
  checked [⟨s9748,f9748⟩] seg9749 valid9749

theorem f9750 : RowForcing.Closed 15 s9750 :=
  checked [] seg9750 valid9750

theorem f9751 : RowForcing.Closed 15 s9751 :=
  checked [⟨s9750,f9750⟩] seg9751 valid9751

theorem f9752 : RowForcing.Closed 15 s9752 :=
  checked [⟨s9751,f9751⟩] seg9752 valid9752

theorem f9753 : RowForcing.Closed 15 s9753 :=
  checked [⟨s9752,f9752⟩] seg9753 valid9753

theorem f9754 : RowForcing.Closed 15 s9754 :=
  checked [] seg9754 valid9754

theorem f9755 : RowForcing.Closed 15 s9755 :=
  checked [⟨s9754,f9754⟩] seg9755 valid9755

theorem f9756 : RowForcing.Closed 15 s9756 :=
  checked [⟨s9753,f9753⟩,⟨s9755,f9755⟩] seg9756 valid9756

theorem f9757 : RowForcing.Closed 15 s9757 :=
  checked [⟨s9749,f9749⟩,⟨s9753,f9753⟩,⟨s9756,f9756⟩] seg9757 valid9757

theorem f9758 : RowForcing.Closed 15 s9758 :=
  checked [⟨s9753,f9753⟩,⟨s9757,f9757⟩] seg9758 valid9758

theorem f9759 : RowForcing.Closed 15 s9759 :=
  checked [⟨s9749,f9749⟩,⟨s9758,f9758⟩] seg9759 valid9759

theorem f9760 : RowForcing.Closed 15 s9760 :=
  checked [⟨s9739,f9739⟩,⟨s9759,f9759⟩,⟨s7319,f7319⟩] seg9760 valid9760

theorem f9761 : RowForcing.Closed 15 s9761 :=
  checked [⟨s9738,f9738⟩,⟨s9760,f9760⟩] seg9761 valid9761

theorem f9762 : RowForcing.Closed 15 s9762 :=
  checked [⟨s9738,f9738⟩,⟨s9761,f9761⟩] seg9762 valid9762

theorem f9763 : RowForcing.Closed 15 s9763 :=
  checked [⟨s9762,f9762⟩] seg9763 valid9763

theorem f9764 : RowForcing.Closed 15 s9764 :=
  checked [⟨s9763,f9763⟩] seg9764 valid9764

theorem f9765 : RowForcing.Closed 15 s9765 :=
  checked [] seg9765 valid9765

theorem f9766 : RowForcing.Closed 15 s9766 :=
  checked [⟨s9733,f9733⟩,⟨s9765,f9765⟩] seg9766 valid9766

theorem f9767 : RowForcing.Closed 15 s9767 :=
  checked [⟨s9766,f9766⟩] seg9767 valid9767

theorem f9768 : RowForcing.Closed 15 s9768 :=
  checked [⟨s9767,f9767⟩] seg9768 valid9768

theorem f9769 : RowForcing.Closed 15 s9769 :=
  checked [] seg9769 valid9769

theorem f9770 : RowForcing.Closed 15 s9770 :=
  checked [] seg9770 valid9770

theorem f9771 : RowForcing.Closed 15 s9771 :=
  checked [⟨s9770,f9770⟩] seg9771 valid9771

theorem f9772 : RowForcing.Closed 15 s9772 :=
  checked [⟨s9771,f9771⟩] seg9772 valid9772

theorem f9773 : RowForcing.Closed 15 s9773 :=
  checked [⟨s9772,f9772⟩] seg9773 valid9773

theorem f9774 : RowForcing.Closed 15 s9774 :=
  checked [] seg9774 valid9774

theorem f9775 : RowForcing.Closed 15 s9775 :=
  checked [⟨s9774,f9774⟩] seg9775 valid9775

theorem f9776 : RowForcing.Closed 15 s9776 :=
  checked [⟨s9773,f9773⟩,⟨s9775,f9775⟩] seg9776 valid9776

theorem f9777 : RowForcing.Closed 15 s9777 :=
  checked [⟨s9773,f9773⟩,⟨s9776,f9776⟩] seg9777 valid9777

theorem f9778 : RowForcing.Closed 15 s9778 :=
  checked [⟨s9777,f9777⟩] seg9778 valid9778

theorem f9779 : RowForcing.Closed 15 s9779 :=
  checked [⟨s9778,f9778⟩] seg9779 valid9779

theorem f9780 : RowForcing.Closed 15 s9780 :=
  checked [] seg9780 valid9780

theorem f9781 : RowForcing.Closed 15 s9781 :=
  checked [⟨s9780,f9780⟩] seg9781 valid9781

theorem f9782 : RowForcing.Closed 15 s9782 :=
  checked [⟨s9781,f9781⟩] seg9782 valid9782

theorem f9783 : RowForcing.Closed 15 s9783 :=
  checked [⟨s9782,f9782⟩] seg9783 valid9783

theorem f9784 : RowForcing.Closed 15 s9784 :=
  checked [] seg9784 valid9784

theorem f9785 : RowForcing.Closed 15 s9785 :=
  checked [⟨s9784,f9784⟩] seg9785 valid9785

theorem f9786 : RowForcing.Closed 15 s9786 :=
  checked [⟨s9783,f9783⟩,⟨s9785,f9785⟩] seg9786 valid9786

theorem f9787 : RowForcing.Closed 15 s9787 :=
  checked [⟨s9779,f9779⟩,⟨s9783,f9783⟩,⟨s9786,f9786⟩] seg9787 valid9787

theorem f9788 : RowForcing.Closed 15 s9788 :=
  checked [⟨s9783,f9783⟩,⟨s9787,f9787⟩] seg9788 valid9788

theorem f9789 : RowForcing.Closed 15 s9789 :=
  checked [⟨s9779,f9779⟩,⟨s9788,f9788⟩] seg9789 valid9789

theorem f9790 : RowForcing.Closed 15 s9790 :=
  checked [⟨s9769,f9769⟩,⟨s9789,f9789⟩,⟨s7319,f7319⟩] seg9790 valid9790

theorem f9791 : RowForcing.Closed 15 s9791 :=
  checked [⟨s9768,f9768⟩,⟨s9790,f9790⟩] seg9791 valid9791

theorem f9792 : RowForcing.Closed 15 s9792 :=
  checked [⟨s9768,f9768⟩,⟨s9791,f9791⟩] seg9792 valid9792

theorem f9793 : RowForcing.Closed 15 s9793 :=
  checked [⟨s9764,f9764⟩,⟨s9768,f9768⟩,⟨s9792,f9792⟩] seg9793 valid9793

theorem f9794 : RowForcing.Closed 15 s9794 :=
  checked [⟨s9734,f9734⟩,⟨s9764,f9764⟩,⟨s9793,f9793⟩] seg9794 valid9794

theorem f9795 : RowForcing.Closed 15 s9795 :=
  checked [⟨s9729,f9729⟩,⟨s9733,f9733⟩,⟨s9794,f9794⟩] seg9795 valid9795

theorem f9796 : RowForcing.Closed 15 s9796 :=
  checked [] seg9796 valid9796

theorem f9797 : RowForcing.Closed 15 s9797 :=
  checked [] seg9797 valid9797

theorem f9798 : RowForcing.Closed 15 s9798 :=
  checked [⟨s9797,f9797⟩] seg9798 valid9798

theorem f9799 : RowForcing.Closed 15 s9799 :=
  checked [⟨s9798,f9798⟩] seg9799 valid9799

theorem f9800 : RowForcing.Closed 15 s9800 :=
  checked [] seg9800 valid9800

theorem f9801 : RowForcing.Closed 15 s9801 :=
  checked [⟨s9800,f9800⟩] seg9801 valid9801

theorem f9802 : RowForcing.Closed 15 s9802 :=
  checked [⟨s9799,f9799⟩,⟨s9801,f9801⟩] seg9802 valid9802

theorem f9803 : RowForcing.Closed 15 s9803 :=
  checked [⟨s9802,f9802⟩] seg9803 valid9803

theorem f9804 : RowForcing.Closed 15 s9804 :=
  checked [⟨s9803,f9803⟩] seg9804 valid9804

theorem f9805 : RowForcing.Closed 15 s9805 :=
  checked [] seg9805 valid9805

theorem f9806 : RowForcing.Closed 15 s9806 :=
  checked [⟨s9805,f9805⟩] seg9806 valid9806

theorem f9807 : RowForcing.Closed 15 s9807 :=
  checked [⟨s9806,f9806⟩] seg9807 valid9807

theorem f9808 : RowForcing.Closed 15 s9808 :=
  checked [⟨s9807,f9807⟩] seg9808 valid9808

theorem f9809 : RowForcing.Closed 15 s9809 :=
  checked [] seg9809 valid9809

theorem f9810 : RowForcing.Closed 15 s9810 :=
  checked [⟨s9809,f9809⟩] seg9810 valid9810

theorem f9811 : RowForcing.Closed 15 s9811 :=
  checked [⟨s9808,f9808⟩,⟨s9810,f9810⟩] seg9811 valid9811

theorem f9812 : RowForcing.Closed 15 s9812 :=
  checked [⟨s9804,f9804⟩,⟨s9808,f9808⟩,⟨s9811,f9811⟩] seg9812 valid9812

theorem f9813 : RowForcing.Closed 15 s9813 :=
  checked [⟨s9808,f9808⟩,⟨s9812,f9812⟩] seg9813 valid9813

theorem f9814 : RowForcing.Closed 15 s9814 :=
  checked [⟨s9804,f9804⟩,⟨s9813,f9813⟩] seg9814 valid9814

theorem f9815 : RowForcing.Closed 15 s9815 :=
  checked [⟨s9814,f9814⟩] seg9815 valid9815

theorem f9816 : RowForcing.Closed 15 s9816 :=
  checked [] seg9816 valid9816

theorem f9817 : RowForcing.Closed 15 s9817 :=
  checked [⟨s9816,f9816⟩] seg9817 valid9817

theorem f9818 : RowForcing.Closed 15 s9818 :=
  checked [⟨s9817,f9817⟩] seg9818 valid9818

theorem f9819 : RowForcing.Closed 15 s9819 :=
  checked [⟨s9818,f9818⟩] seg9819 valid9819

theorem f9820 : RowForcing.Closed 15 s9820 :=
  checked [] seg9820 valid9820

theorem f9821 : RowForcing.Closed 15 s9821 :=
  checked [⟨s9820,f9820⟩] seg9821 valid9821

theorem f9822 : RowForcing.Closed 15 s9822 :=
  checked [⟨s9819,f9819⟩,⟨s9821,f9821⟩] seg9822 valid9822

theorem f9823 : RowForcing.Closed 15 s9823 :=
  checked [⟨s9819,f9819⟩,⟨s9822,f9822⟩] seg9823 valid9823

theorem f9824 : RowForcing.Closed 15 s9824 :=
  checked [⟨s9815,f9815⟩,⟨s9823,f9823⟩] seg9824 valid9824

theorem f9825 : RowForcing.Closed 15 s9825 :=
  checked [⟨s9824,f9824⟩] seg9825 valid9825

theorem f9826 : RowForcing.Closed 15 s9826 :=
  checked [⟨s9825,f9825⟩] seg9826 valid9826

theorem f9827 : RowForcing.Closed 15 s9827 :=
  checked [] seg9827 valid9827

theorem f9828 : RowForcing.Closed 15 s9828 :=
  checked [⟨s9827,f9827⟩] seg9828 valid9828

theorem f9829 : RowForcing.Closed 15 s9829 :=
  checked [⟨s9828,f9828⟩] seg9829 valid9829

theorem f9830 : RowForcing.Closed 15 s9830 :=
  checked [⟨s9829,f9829⟩] seg9830 valid9830

theorem f9831 : RowForcing.Closed 15 s9831 :=
  checked [] seg9831 valid9831

theorem f9832 : RowForcing.Closed 15 s9832 :=
  checked [⟨s9831,f9831⟩] seg9832 valid9832

theorem f9833 : RowForcing.Closed 15 s9833 :=
  checked [⟨s9830,f9830⟩,⟨s9832,f9832⟩] seg9833 valid9833

theorem f9834 : RowForcing.Closed 15 s9834 :=
  checked [⟨s9826,f9826⟩,⟨s9830,f9830⟩,⟨s9833,f9833⟩] seg9834 valid9834

theorem f9835 : RowForcing.Closed 15 s9835 :=
  checked [⟨s9830,f9830⟩,⟨s9834,f9834⟩] seg9835 valid9835

theorem f9836 : RowForcing.Closed 15 s9836 :=
  checked [⟨s9826,f9826⟩,⟨s9835,f9835⟩] seg9836 valid9836

theorem f9837 : RowForcing.Closed 15 s9837 :=
  checked [⟨s9836,f9836⟩] seg9837 valid9837

theorem f9838 : RowForcing.Closed 15 s9838 :=
  checked [⟨s9837,f9837⟩] seg9838 valid9838

theorem f9839 : RowForcing.Closed 15 s9839 :=
  checked [⟨s9838,f9838⟩] seg9839 valid9839

theorem f9840 : RowForcing.Closed 15 s9840 :=
  checked [⟨s9725,f9725⟩,⟨s9839,f9839⟩] seg9840 valid9840

theorem f9841 : RowForcing.Closed 15 s9841 :=
  checked [⟨s9840,f9840⟩] seg9841 valid9841

theorem f9842 : RowForcing.Closed 15 s9842 :=
  checked [⟨s5322,f5322⟩,⟨s5102,f5102⟩,⟨s3877,f3877⟩,⟨s9840,f9840⟩,⟨s9841,f9841⟩] seg9842 valid9842

theorem f9843 : RowForcing.Closed 15 s9843 :=
  checked [⟨s9796,f9796⟩,⟨s9842,f9842⟩] seg9843 valid9843

theorem f9844 : RowForcing.Closed 15 s9844 :=
  checked [⟨s5322,f5322⟩] seg9844 valid9844

theorem f9845 : RowForcing.Closed 15 s9845 :=
  checked [] seg9845 valid9845

theorem f9846 : RowForcing.Closed 15 s9846 :=
  checked [⟨s9796,f9796⟩] seg9846 valid9846

theorem f9847 : RowForcing.Closed 15 s9847 :=
  checked [⟨s5322,f5322⟩] seg9847 valid9847

theorem f9848 : RowForcing.Closed 15 s9848 :=
  checked [⟨s9795,f9795⟩,⟨s5322,f5322⟩,⟨s9844,f9844⟩,⟨s9845,f9845⟩,⟨s9846,f9846⟩,⟨s9847,f9847⟩] seg9848 valid9848

theorem f9849 : RowForcing.Closed 15 s9849 :=
  checked [⟨s9795,f9795⟩,⟨s9796,f9796⟩,⟨s9843,f9843⟩,⟨s5322,f5322⟩,⟨s9848,f9848⟩] seg9849 valid9849

theorem f9850 : RowForcing.Closed 15 s9850 :=
  checked [⟨s9725,f9725⟩,⟨s9728,f9728⟩,⟨s9849,f9849⟩] seg9850 valid9850

theorem f9851 : RowForcing.Closed 15 s9851 :=
  checked [] seg9851 valid9851

theorem f9852 : RowForcing.Closed 15 s9852 :=
  checked [⟨s9851,f9851⟩,⟨s3614,f3614⟩] seg9852 valid9852

theorem f9853 : RowForcing.Closed 15 s9853 :=
  checked [⟨s3614,f3614⟩,⟨s9852,f9852⟩] seg9853 valid9853

end ErdosGyarfas.Rows.K15
