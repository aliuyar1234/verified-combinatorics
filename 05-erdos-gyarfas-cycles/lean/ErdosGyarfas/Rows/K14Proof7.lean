import ErdosGyarfas.Rows.K14Data7
import ErdosGyarfas.Rows.K14Proof6

namespace ErdosGyarfas.Rows.K14
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1617 : RowForcing.Closed 14 s1617 :=
  checked [⟨s1616,f1616⟩] seg1617 valid1617

theorem f1618 : RowForcing.Closed 14 s1618 :=
  checked [] seg1618 valid1618

theorem f1619 : RowForcing.Closed 14 s1619 :=
  checked [⟨s1362,f1362⟩,⟨s1618,f1618⟩] seg1619 valid1619

theorem f1620 : RowForcing.Closed 14 s1620 :=
  checked [⟨s1617,f1617⟩,⟨s1619,f1619⟩] seg1620 valid1620

theorem f1621 : RowForcing.Closed 14 s1621 :=
  checked [] seg1621 valid1621

theorem f1622 : RowForcing.Closed 14 s1622 :=
  checked [⟨s1362,f1362⟩,⟨s1621,f1621⟩] seg1622 valid1622

theorem f1623 : RowForcing.Closed 14 s1623 :=
  checked [⟨s1622,f1622⟩] seg1623 valid1623

theorem f1624 : RowForcing.Closed 14 s1624 :=
  checked [⟨s1623,f1623⟩] seg1624 valid1624

theorem f1625 : RowForcing.Closed 14 s1625 :=
  checked [] seg1625 valid1625

theorem f1626 : RowForcing.Closed 14 s1626 :=
  checked [⟨s1362,f1362⟩,⟨s1625,f1625⟩] seg1626 valid1626

theorem f1627 : RowForcing.Closed 14 s1627 :=
  checked [⟨s1624,f1624⟩,⟨s1626,f1626⟩] seg1627 valid1627

theorem f1628 : RowForcing.Closed 14 s1628 :=
  checked [⟨s1624,f1624⟩,⟨s1627,f1627⟩] seg1628 valid1628

theorem f1629 : RowForcing.Closed 14 s1629 :=
  checked [⟨s1628,f1628⟩] seg1629 valid1629

theorem f1630 : RowForcing.Closed 14 s1630 :=
  checked [⟨s1629,f1629⟩] seg1630 valid1630

theorem f1631 : RowForcing.Closed 14 s1631 :=
  checked [] seg1631 valid1631

theorem f1632 : RowForcing.Closed 14 s1632 :=
  checked [⟨s1631,f1631⟩] seg1632 valid1632

theorem f1633 : RowForcing.Closed 14 s1633 :=
  checked [⟨s1632,f1632⟩] seg1633 valid1633

theorem f1634 : RowForcing.Closed 14 s1634 :=
  checked [⟨s1633,f1633⟩] seg1634 valid1634

theorem f1635 : RowForcing.Closed 14 s1635 :=
  checked [] seg1635 valid1635

theorem f1636 : RowForcing.Closed 14 s1636 :=
  checked [⟨s1362,f1362⟩,⟨s1635,f1635⟩] seg1636 valid1636

theorem f1637 : RowForcing.Closed 14 s1637 :=
  checked [⟨s1634,f1634⟩,⟨s1636,f1636⟩] seg1637 valid1637

theorem f1638 : RowForcing.Closed 14 s1638 :=
  checked [⟨s1630,f1630⟩,⟨s1637,f1637⟩] seg1638 valid1638

theorem f1639 : RowForcing.Closed 14 s1639 :=
  checked [⟨s1638,f1638⟩] seg1639 valid1639

theorem f1640 : RowForcing.Closed 14 s1640 :=
  checked [⟨s1639,f1639⟩] seg1640 valid1640

theorem f1641 : RowForcing.Closed 14 s1641 :=
  checked [⟨s1638,f1638⟩] seg1641 valid1641

theorem f1642 : RowForcing.Closed 14 s1642 :=
  checked [⟨s1640,f1640⟩,⟨s1641,f1641⟩] seg1642 valid1642

theorem f1643 : RowForcing.Closed 14 s1643 :=
  checked [⟨s1642,f1642⟩] seg1643 valid1643

theorem f1644 : RowForcing.Closed 14 s1644 :=
  checked [⟨s1643,f1643⟩] seg1644 valid1644

theorem f1645 : RowForcing.Closed 14 s1645 :=
  checked [⟨s1638,f1638⟩] seg1645 valid1645

theorem f1646 : RowForcing.Closed 14 s1646 :=
  checked [⟨s1645,f1645⟩] seg1646 valid1646

theorem f1647 : RowForcing.Closed 14 s1647 :=
  checked [⟨s1638,f1638⟩] seg1647 valid1647

theorem f1648 : RowForcing.Closed 14 s1648 :=
  checked [⟨s1646,f1646⟩,⟨s1647,f1647⟩] seg1648 valid1648

theorem f1649 : RowForcing.Closed 14 s1649 :=
  checked [⟨s1644,f1644⟩,⟨s1648,f1648⟩] seg1649 valid1649

theorem f1650 : RowForcing.Closed 14 s1650 :=
  checked [⟨s1617,f1617⟩,⟨s1638,f1638⟩,⟨s1620,f1620⟩,⟨s1649,f1649⟩] seg1650 valid1650

theorem f1651 : RowForcing.Closed 14 s1651 :=
  checked [⟨s1617,f1617⟩,⟨s1620,f1620⟩,⟨s1638,f1638⟩,⟨s1650,f1650⟩] seg1651 valid1651

theorem f1652 : RowForcing.Closed 14 s1652 :=
  checked [⟨s1617,f1617⟩,⟨s1620,f1620⟩,⟨s1651,f1651⟩] seg1652 valid1652

theorem f1653 : RowForcing.Closed 14 s1653 :=
  checked [⟨s1597,f1597⟩,⟨s1617,f1617⟩,⟨s1652,f1652⟩] seg1653 valid1653

theorem f1654 : RowForcing.Closed 14 s1654 :=
  checked [⟨s1617,f1617⟩,⟨s1653,f1653⟩] seg1654 valid1654

theorem f1655 : RowForcing.Closed 14 s1655 :=
  checked [⟨s1597,f1597⟩,⟨s1654,f1654⟩] seg1655 valid1655

theorem f1656 : RowForcing.Closed 14 s1656 :=
  checked [⟨s1655,f1655⟩] seg1656 valid1656

theorem f1657 : RowForcing.Closed 14 s1657 :=
  checked [⟨s1656,f1656⟩] seg1657 valid1657

theorem f1658 : RowForcing.Closed 14 s1658 :=
  checked [] seg1658 valid1658

theorem f1659 : RowForcing.Closed 14 s1659 :=
  checked [⟨s1658,f1658⟩] seg1659 valid1659

theorem f1660 : RowForcing.Closed 14 s1660 :=
  checked [⟨s1659,f1659⟩] seg1660 valid1660

theorem f1661 : RowForcing.Closed 14 s1661 :=
  checked [] seg1661 valid1661

theorem f1662 : RowForcing.Closed 14 s1662 :=
  checked [⟨s1661,f1661⟩] seg1662 valid1662

theorem f1663 : RowForcing.Closed 14 s1663 :=
  checked [⟨s1660,f1660⟩,⟨s1662,f1662⟩] seg1663 valid1663

theorem f1664 : RowForcing.Closed 14 s1664 :=
  checked [⟨s1663,f1663⟩] seg1664 valid1664

theorem f1665 : RowForcing.Closed 14 s1665 :=
  checked [⟨s1664,f1664⟩] seg1665 valid1665

theorem f1666 : RowForcing.Closed 14 s1666 :=
  checked [] seg1666 valid1666

theorem f1667 : RowForcing.Closed 14 s1667 :=
  checked [⟨s1666,f1666⟩] seg1667 valid1667

theorem f1668 : RowForcing.Closed 14 s1668 :=
  checked [⟨s1667,f1667⟩] seg1668 valid1668

theorem f1669 : RowForcing.Closed 14 s1669 :=
  checked [] seg1669 valid1669

theorem f1670 : RowForcing.Closed 14 s1670 :=
  checked [⟨s1669,f1669⟩] seg1670 valid1670

theorem f1671 : RowForcing.Closed 14 s1671 :=
  checked [⟨s1668,f1668⟩,⟨s1670,f1670⟩] seg1671 valid1671

theorem f1672 : RowForcing.Closed 14 s1672 :=
  checked [⟨s1665,f1665⟩,⟨s1671,f1671⟩] seg1672 valid1672

theorem f1673 : RowForcing.Closed 14 s1673 :=
  checked [⟨s1665,f1665⟩,⟨s1672,f1672⟩] seg1673 valid1673

theorem f1674 : RowForcing.Closed 14 s1674 :=
  checked [⟨s1673,f1673⟩] seg1674 valid1674

theorem f1675 : RowForcing.Closed 14 s1675 :=
  checked [⟨s1674,f1674⟩] seg1675 valid1675

theorem f1676 : RowForcing.Closed 14 s1676 :=
  checked [] seg1676 valid1676

theorem f1677 : RowForcing.Closed 14 s1677 :=
  checked [⟨s1676,f1676⟩] seg1677 valid1677

theorem f1678 : RowForcing.Closed 14 s1678 :=
  checked [⟨s1677,f1677⟩] seg1678 valid1678

theorem f1679 : RowForcing.Closed 14 s1679 :=
  checked [⟨s1678,f1678⟩] seg1679 valid1679

theorem f1680 : RowForcing.Closed 14 s1680 :=
  checked [] seg1680 valid1680

theorem f1681 : RowForcing.Closed 14 s1681 :=
  checked [⟨s1680,f1680⟩] seg1681 valid1681

theorem f1682 : RowForcing.Closed 14 s1682 :=
  checked [⟨s1681,f1681⟩] seg1682 valid1682

theorem f1683 : RowForcing.Closed 14 s1683 :=
  checked [] seg1683 valid1683

theorem f1684 : RowForcing.Closed 14 s1684 :=
  checked [⟨s1683,f1683⟩] seg1684 valid1684

theorem f1685 : RowForcing.Closed 14 s1685 :=
  checked [⟨s1682,f1682⟩,⟨s1684,f1684⟩] seg1685 valid1685

theorem f1686 : RowForcing.Closed 14 s1686 :=
  checked [⟨s1679,f1679⟩,⟨s1685,f1685⟩] seg1686 valid1686

theorem f1687 : RowForcing.Closed 14 s1687 :=
  checked [⟨s1679,f1679⟩,⟨s1686,f1686⟩] seg1687 valid1687

theorem f1688 : RowForcing.Closed 14 s1688 :=
  checked [⟨s1687,f1687⟩] seg1688 valid1688

theorem f1689 : RowForcing.Closed 14 s1689 :=
  checked [⟨s1688,f1688⟩] seg1689 valid1689

theorem f1690 : RowForcing.Closed 14 s1690 :=
  checked [⟨s1687,f1687⟩] seg1690 valid1690

theorem f1691 : RowForcing.Closed 14 s1691 :=
  checked [⟨s1689,f1689⟩,⟨s1690,f1690⟩] seg1691 valid1691

theorem f1692 : RowForcing.Closed 14 s1692 :=
  checked [⟨s1691,f1691⟩] seg1692 valid1692

theorem f1693 : RowForcing.Closed 14 s1693 :=
  checked [⟨s1692,f1692⟩] seg1693 valid1693

theorem f1694 : RowForcing.Closed 14 s1694 :=
  checked [⟨s1687,f1687⟩] seg1694 valid1694

theorem f1695 : RowForcing.Closed 14 s1695 :=
  checked [⟨s1694,f1694⟩] seg1695 valid1695

theorem f1696 : RowForcing.Closed 14 s1696 :=
  checked [⟨s1687,f1687⟩] seg1696 valid1696

theorem f1697 : RowForcing.Closed 14 s1697 :=
  checked [⟨s1695,f1695⟩,⟨s1696,f1696⟩] seg1697 valid1697

theorem f1698 : RowForcing.Closed 14 s1698 :=
  checked [⟨s1693,f1693⟩,⟨s1697,f1697⟩] seg1698 valid1698

theorem f1699 : RowForcing.Closed 14 s1699 :=
  checked [⟨s1693,f1693⟩,⟨s1698,f1698⟩] seg1699 valid1699

theorem f1700 : RowForcing.Closed 14 s1700 :=
  checked [⟨s1675,f1675⟩,⟨s1687,f1687⟩,⟨s1699,f1699⟩] seg1700 valid1700

theorem f1701 : RowForcing.Closed 14 s1701 :=
  checked [⟨s1675,f1675⟩,⟨s1700,f1700⟩] seg1701 valid1701

theorem f1702 : RowForcing.Closed 14 s1702 :=
  checked [⟨s1657,f1657⟩,⟨s1701,f1701⟩] seg1702 valid1702

theorem f1703 : RowForcing.Closed 14 s1703 :=
  checked [] seg1703 valid1703

theorem f1704 : RowForcing.Closed 14 s1704 :=
  checked [⟨s1703,f1703⟩] seg1704 valid1704

theorem f1705 : RowForcing.Closed 14 s1705 :=
  checked [⟨s1704,f1704⟩] seg1705 valid1705

theorem f1706 : RowForcing.Closed 14 s1706 :=
  checked [] seg1706 valid1706

theorem f1707 : RowForcing.Closed 14 s1707 :=
  checked [⟨s1706,f1706⟩] seg1707 valid1707

theorem f1708 : RowForcing.Closed 14 s1708 :=
  checked [⟨s1705,f1705⟩,⟨s1707,f1707⟩] seg1708 valid1708

theorem f1709 : RowForcing.Closed 14 s1709 :=
  checked [⟨s1708,f1708⟩] seg1709 valid1709

theorem f1710 : RowForcing.Closed 14 s1710 :=
  checked [⟨s1709,f1709⟩] seg1710 valid1710

theorem f1711 : RowForcing.Closed 14 s1711 :=
  checked [] seg1711 valid1711

theorem f1712 : RowForcing.Closed 14 s1712 :=
  checked [⟨s1711,f1711⟩] seg1712 valid1712

theorem f1713 : RowForcing.Closed 14 s1713 :=
  checked [⟨s1712,f1712⟩] seg1713 valid1713

theorem f1714 : RowForcing.Closed 14 s1714 :=
  checked [⟨s1713,f1713⟩] seg1714 valid1714

theorem f1715 : RowForcing.Closed 14 s1715 :=
  checked [] seg1715 valid1715

theorem f1716 : RowForcing.Closed 14 s1716 :=
  checked [⟨s1715,f1715⟩] seg1716 valid1716

theorem f1717 : RowForcing.Closed 14 s1717 :=
  checked [⟨s1714,f1714⟩,⟨s1716,f1716⟩] seg1717 valid1717

theorem f1718 : RowForcing.Closed 14 s1718 :=
  checked [⟨s1714,f1714⟩,⟨s1717,f1717⟩] seg1718 valid1718

theorem f1719 : RowForcing.Closed 14 s1719 :=
  checked [⟨s1710,f1710⟩,⟨s1718,f1718⟩] seg1719 valid1719

theorem f1720 : RowForcing.Closed 14 s1720 :=
  checked [⟨s1710,f1710⟩,⟨s1719,f1719⟩] seg1720 valid1720

theorem f1721 : RowForcing.Closed 14 s1721 :=
  checked [⟨s1702,f1702⟩,⟨s1720,f1720⟩] seg1721 valid1721

theorem f1722 : RowForcing.Closed 14 s1722 :=
  checked [⟨s1721,f1721⟩,⟨s251,f251⟩] seg1722 valid1722

theorem f1723 : RowForcing.Closed 14 s1723 :=
  checked [⟨s1722,f1722⟩] seg1723 valid1723

theorem f1724 : RowForcing.Closed 14 s1724 :=
  checked [⟨s249,f249⟩,⟨s1723,f1723⟩] seg1724 valid1724

theorem f1725 : RowForcing.Closed 14 s1725 :=
  checked [] seg1725 valid1725

theorem f1726 : RowForcing.Closed 14 s1726 :=
  checked [⟨s1725,f1725⟩] seg1726 valid1726

theorem f1727 : RowForcing.Closed 14 s1727 :=
  checked [⟨s1726,f1726⟩] seg1727 valid1727

theorem f1728 : RowForcing.Closed 14 s1728 :=
  checked [⟨s1727,f1727⟩] seg1728 valid1728

theorem f1729 : RowForcing.Closed 14 s1729 :=
  checked [] seg1729 valid1729

theorem f1730 : RowForcing.Closed 14 s1730 :=
  checked [⟨s1729,f1729⟩] seg1730 valid1730

theorem f1731 : RowForcing.Closed 14 s1731 :=
  checked [⟨s1728,f1728⟩,⟨s1730,f1730⟩] seg1731 valid1731

theorem f1732 : RowForcing.Closed 14 s1732 :=
  checked [⟨s1728,f1728⟩,⟨s1731,f1731⟩] seg1732 valid1732

theorem f1733 : RowForcing.Closed 14 s1733 :=
  checked [⟨s1732,f1732⟩] seg1733 valid1733

theorem f1734 : RowForcing.Closed 14 s1734 :=
  checked [⟨s1733,f1733⟩,⟨s290,f290⟩,⟨s232,f232⟩] seg1734 valid1734

theorem f1735 : RowForcing.Closed 14 s1735 :=
  checked [⟨s229,f229⟩,⟨s230,f230⟩,⟨s1734,f1734⟩] seg1735 valid1735

theorem f1736 : RowForcing.Closed 14 s1736 :=
  checked [] seg1736 valid1736

theorem f1737 : RowForcing.Closed 14 s1737 :=
  checked [⟨s1736,f1736⟩] seg1737 valid1737

theorem f1738 : RowForcing.Closed 14 s1738 :=
  checked [⟨s1737,f1737⟩] seg1738 valid1738

theorem f1739 : RowForcing.Closed 14 s1739 :=
  checked [] seg1739 valid1739

theorem f1740 : RowForcing.Closed 14 s1740 :=
  checked [⟨s1739,f1739⟩] seg1740 valid1740

theorem f1741 : RowForcing.Closed 14 s1741 :=
  checked [⟨s1738,f1738⟩,⟨s1740,f1740⟩] seg1741 valid1741

theorem f1742 : RowForcing.Closed 14 s1742 :=
  checked [⟨s1738,f1738⟩,⟨s1741,f1741⟩] seg1742 valid1742

theorem f1743 : RowForcing.Closed 14 s1743 :=
  checked [⟨s1742,f1742⟩] seg1743 valid1743

theorem f1744 : RowForcing.Closed 14 s1744 :=
  checked [⟨s1743,f1743⟩] seg1744 valid1744

theorem f1745 : RowForcing.Closed 14 s1745 :=
  checked [⟨s1744,f1744⟩] seg1745 valid1745

theorem f1746 : RowForcing.Closed 14 s1746 :=
  checked [⟨s1745,f1745⟩,⟨s1472,f1472⟩,⟨s181,f181⟩] seg1746 valid1746

theorem f1747 : RowForcing.Closed 14 s1747 :=
  checked [⟨s1746,f1746⟩] seg1747 valid1747

theorem f1748 : RowForcing.Closed 14 s1748 :=
  checked [] seg1748 valid1748

theorem f1749 : RowForcing.Closed 14 s1749 :=
  checked [⟨s1748,f1748⟩] seg1749 valid1749

theorem f1750 : RowForcing.Closed 14 s1750 :=
  checked [⟨s1749,f1749⟩] seg1750 valid1750

theorem f1751 : RowForcing.Closed 14 s1751 :=
  checked [] seg1751 valid1751

theorem f1752 : RowForcing.Closed 14 s1752 :=
  checked [⟨s1751,f1751⟩] seg1752 valid1752

theorem f1753 : RowForcing.Closed 14 s1753 :=
  checked [⟨s1750,f1750⟩,⟨s1752,f1752⟩] seg1753 valid1753

theorem f1754 : RowForcing.Closed 14 s1754 :=
  checked [⟨s1753,f1753⟩] seg1754 valid1754

theorem f1755 : RowForcing.Closed 14 s1755 :=
  checked [⟨s1754,f1754⟩,⟨s1747,f1747⟩] seg1755 valid1755

theorem f1756 : RowForcing.Closed 14 s1756 :=
  checked [⟨s5,f5⟩,⟨s1755,f1755⟩] seg1756 valid1756

theorem f1757 : RowForcing.Closed 14 s1757 :=
  checked [] seg1757 valid1757

theorem f1758 : RowForcing.Closed 14 s1758 :=
  checked [⟨s1757,f1757⟩] seg1758 valid1758

theorem f1759 : RowForcing.Closed 14 s1759 :=
  checked [⟨s1758,f1758⟩] seg1759 valid1759

theorem f1760 : RowForcing.Closed 14 s1760 :=
  checked [] seg1760 valid1760

theorem f1761 : RowForcing.Closed 14 s1761 :=
  checked [⟨s1760,f1760⟩] seg1761 valid1761

theorem f1762 : RowForcing.Closed 14 s1762 :=
  checked [⟨s1759,f1759⟩,⟨s1761,f1761⟩] seg1762 valid1762

theorem f1763 : RowForcing.Closed 14 s1763 :=
  checked [⟨s627,f627⟩,⟨s626,f626⟩,⟨s1762,f1762⟩] seg1763 valid1763

theorem f1764 : RowForcing.Closed 14 s1764 :=
  checked [⟨s625,f625⟩,⟨s1763,f1763⟩] seg1764 valid1764

theorem f1765 : RowForcing.Closed 14 s1765 :=
  checked [⟨s743,f743⟩,⟨s674,f674⟩,⟨s744,f744⟩,⟨s1764,f1764⟩] seg1765 valid1765

theorem f1766 : RowForcing.Closed 14 s1766 :=
  checked [] seg1766 valid1766

theorem f1767 : RowForcing.Closed 14 s1767 :=
  checked [⟨s1766,f1766⟩] seg1767 valid1767

theorem f1768 : RowForcing.Closed 14 s1768 :=
  checked [⟨s1767,f1767⟩] seg1768 valid1768

theorem f1769 : RowForcing.Closed 14 s1769 :=
  checked [] seg1769 valid1769

theorem f1770 : RowForcing.Closed 14 s1770 :=
  checked [⟨s1769,f1769⟩] seg1770 valid1770

theorem f1771 : RowForcing.Closed 14 s1771 :=
  checked [⟨s1768,f1768⟩,⟨s1770,f1770⟩] seg1771 valid1771

theorem f1772 : RowForcing.Closed 14 s1772 :=
  checked [⟨s738,f738⟩,⟨s1771,f1771⟩] seg1772 valid1772

theorem f1773 : RowForcing.Closed 14 s1773 :=
  checked [⟨s726,f726⟩,⟨s120,f120⟩,⟨s739,f739⟩,⟨s699,f699⟩,⟨s740,f740⟩,⟨s1772,f1772⟩] seg1773 valid1773

theorem f1774 : RowForcing.Closed 14 s1774 :=
  checked [⟨s686,f686⟩,⟨s738,f738⟩,⟨s680,f680⟩,⟨s1773,f1773⟩] seg1774 valid1774

theorem f1775 : RowForcing.Closed 14 s1775 :=
  checked [] seg1775 valid1775

theorem f1776 : RowForcing.Closed 14 s1776 :=
  checked [⟨s1775,f1775⟩] seg1776 valid1776

theorem f1777 : RowForcing.Closed 14 s1777 :=
  checked [⟨s1302,f1302⟩,⟨s1776,f1776⟩] seg1777 valid1777

theorem f1778 : RowForcing.Closed 14 s1778 :=
  checked [] seg1778 valid1778

theorem f1779 : RowForcing.Closed 14 s1779 :=
  checked [⟨s1778,f1778⟩] seg1779 valid1779

theorem f1780 : RowForcing.Closed 14 s1780 :=
  checked [⟨s1779,f1779⟩] seg1780 valid1780

theorem f1781 : RowForcing.Closed 14 s1781 :=
  checked [] seg1781 valid1781

theorem f1782 : RowForcing.Closed 14 s1782 :=
  checked [] seg1782 valid1782

theorem f1783 : RowForcing.Closed 14 s1783 :=
  checked [⟨s1782,f1782⟩] seg1783 valid1783

theorem f1784 : RowForcing.Closed 14 s1784 :=
  checked [⟨s1781,f1781⟩,⟨s1783,f1783⟩] seg1784 valid1784

theorem f1785 : RowForcing.Closed 14 s1785 :=
  checked [⟨s119,f119⟩,⟨s1784,f1784⟩] seg1785 valid1785

theorem f1786 : RowForcing.Closed 14 s1786 :=
  checked [] seg1786 valid1786

theorem f1787 : RowForcing.Closed 14 s1787 :=
  checked [⟨s1786,f1786⟩] seg1787 valid1787

theorem f1788 : RowForcing.Closed 14 s1788 :=
  checked [⟨s1787,f1787⟩] seg1788 valid1788

theorem f1789 : RowForcing.Closed 14 s1789 :=
  checked [] seg1789 valid1789

theorem f1790 : RowForcing.Closed 14 s1790 :=
  checked [⟨s1789,f1789⟩] seg1790 valid1790

theorem f1791 : RowForcing.Closed 14 s1791 :=
  checked [⟨s118,f118⟩,⟨s1785,f1785⟩,⟨s1790,f1790⟩] seg1791 valid1791

theorem f1792 : RowForcing.Closed 14 s1792 :=
  checked [] seg1792 valid1792

theorem f1793 : RowForcing.Closed 14 s1793 :=
  checked [] seg1793 valid1793

theorem f1794 : RowForcing.Closed 14 s1794 :=
  checked [⟨s1793,f1793⟩] seg1794 valid1794

theorem f1795 : RowForcing.Closed 14 s1795 :=
  checked [⟨s1362,f1362⟩,⟨s1788,f1788⟩,⟨s1780,f1780⟩,⟨s1777,f1777⟩,⟨s1791,f1791⟩,⟨s1785,f1785⟩,⟨s118,f118⟩,⟨s1794,f1794⟩] seg1795 valid1795

theorem f1796 : RowForcing.Closed 14 s1796 :=
  checked [⟨s1362,f1362⟩,⟨s734,f734⟩,⟨s1777,f1777⟩,⟨s1780,f1780⟩,⟨s1785,f1785⟩,⟨s1788,f1788⟩,⟨s1791,f1791⟩,⟨s1792,f1792⟩,⟨s1795,f1795⟩] seg1796 valid1796

theorem f1797 : RowForcing.Closed 14 s1797 :=
  checked [⟨s119,f119⟩,⟨s1796,f1796⟩,⟨s733,f733⟩] seg1797 valid1797

theorem f1798 : RowForcing.Closed 14 s1798 :=
  checked [⟨s118,f118⟩,⟨s1364,f1364⟩,⟨s1797,f1797⟩] seg1798 valid1798

theorem f1799 : RowForcing.Closed 14 s1799 :=
  checked [] seg1799 valid1799

theorem f1800 : RowForcing.Closed 14 s1800 :=
  checked [⟨s1799,f1799⟩] seg1800 valid1800

theorem f1801 : RowForcing.Closed 14 s1801 :=
  checked [⟨s1800,f1800⟩] seg1801 valid1801

theorem f1802 : RowForcing.Closed 14 s1802 :=
  checked [] seg1802 valid1802

theorem f1803 : RowForcing.Closed 14 s1803 :=
  checked [⟨s1802,f1802⟩] seg1803 valid1803

theorem f1804 : RowForcing.Closed 14 s1804 :=
  checked [⟨s1803,f1803⟩] seg1804 valid1804

theorem f1805 : RowForcing.Closed 14 s1805 :=
  checked [⟨s1801,f1801⟩,⟨s1804,f1804⟩] seg1805 valid1805

theorem f1806 : RowForcing.Closed 14 s1806 :=
  checked [⟨s1801,f1801⟩,⟨s1805,f1805⟩] seg1806 valid1806

theorem f1807 : RowForcing.Closed 14 s1807 :=
  checked [⟨s1806,f1806⟩] seg1807 valid1807

theorem f1808 : RowForcing.Closed 14 s1808 :=
  checked [⟨s1807,f1807⟩] seg1808 valid1808

theorem f1809 : RowForcing.Closed 14 s1809 :=
  checked [⟨s106,f106⟩,⟨s944,f944⟩,⟨s587,f587⟩,⟨s962,f962⟩,⟨s1297,f1297⟩,⟨s1301,f1301⟩,⟨s1808,f1808⟩] seg1809 valid1809

theorem f1810 : RowForcing.Closed 14 s1810 :=
  checked [⟨s1274,f1274⟩,⟨s1297,f1297⟩,⟨s1298,f1298⟩,⟨s1365,f1365⟩,⟨s1299,f1299⟩,⟨s1809,f1809⟩] seg1810 valid1810

theorem f1811 : RowForcing.Closed 14 s1811 :=
  checked [⟨s75,f75⟩,⟨s717,f717⟩,⟨s718,f718⟩,⟨s720,f720⟩,⟨s74,f74⟩,⟨s1272,f1272⟩,⟨s1273,f1273⟩,⟨s1810,f1810⟩] seg1811 valid1811

theorem f1812 : RowForcing.Closed 14 s1812 :=
  checked [⟨s76,f76⟩,⟨s599,f599⟩,⟨s718,f718⟩,⟨s74,f74⟩,⟨s1272,f1272⟩,⟨s73,f73⟩,⟨s953,f953⟩,⟨s592,f592⟩,⟨s952,f952⟩,⟨s876,f876⟩,⟨s1811,f1811⟩] seg1812 valid1812

theorem f1813 : RowForcing.Closed 14 s1813 :=
  checked [] seg1813 valid1813

theorem f1814 : RowForcing.Closed 14 s1814 :=
  checked [⟨s1813,f1813⟩] seg1814 valid1814

theorem f1815 : RowForcing.Closed 14 s1815 :=
  checked [⟨s1814,f1814⟩] seg1815 valid1815

theorem f1816 : RowForcing.Closed 14 s1816 :=
  checked [⟨s969,f969⟩,⟨s1815,f1815⟩,⟨s917,f917⟩] seg1816 valid1816

theorem f1817 : RowForcing.Closed 14 s1817 :=
  checked [⟨s965,f965⟩,⟨s966,f966⟩,⟨s963,f963⟩,⟨s973,f973⟩,⟨s1275,f1275⟩,⟨s1816,f1816⟩] seg1817 valid1817

theorem f1818 : RowForcing.Closed 14 s1818 :=
  checked [⟨s1812,f1812⟩,⟨s641,f641⟩,⟨s917,f917⟩,⟨s964,f964⟩,⟨s1817,f1817⟩] seg1818 valid1818

theorem f1819 : RowForcing.Closed 14 s1819 :=
  checked [⟨s1279,f1279⟩,⟨s1818,f1818⟩] seg1819 valid1819

theorem f1820 : RowForcing.Closed 14 s1820 :=
  checked [] seg1820 valid1820

theorem f1821 : RowForcing.Closed 14 s1821 :=
  checked [⟨s1820,f1820⟩] seg1821 valid1821

theorem f1822 : RowForcing.Closed 14 s1822 :=
  checked [⟨s967,f967⟩,⟨s1279,f1279⟩,⟨s1821,f1821⟩] seg1822 valid1822

theorem f1823 : RowForcing.Closed 14 s1823 :=
  checked [⟨s895,f895⟩,⟨s1822,f1822⟩] seg1823 valid1823

theorem f1824 : RowForcing.Closed 14 s1824 :=
  checked [⟨s896,f896⟩,⟨s1823,f1823⟩] seg1824 valid1824

theorem f1825 : RowForcing.Closed 14 s1825 :=
  checked [] seg1825 valid1825

theorem f1826 : RowForcing.Closed 14 s1826 :=
  checked [⟨s1825,f1825⟩] seg1826 valid1826

theorem f1827 : RowForcing.Closed 14 s1827 :=
  checked [⟨s1826,f1826⟩] seg1827 valid1827

theorem f1828 : RowForcing.Closed 14 s1828 :=
  checked [] seg1828 valid1828

theorem f1829 : RowForcing.Closed 14 s1829 :=
  checked [⟨s1828,f1828⟩] seg1829 valid1829

theorem f1830 : RowForcing.Closed 14 s1830 :=
  checked [⟨s1827,f1827⟩,⟨s1829,f1829⟩] seg1830 valid1830

theorem f1831 : RowForcing.Closed 14 s1831 :=
  checked [⟨s913,f913⟩,⟨s1277,f1277⟩,⟨s1830,f1830⟩] seg1831 valid1831

theorem f1832 : RowForcing.Closed 14 s1832 :=
  checked [⟨s1831,f1831⟩] seg1832 valid1832

theorem f1833 : RowForcing.Closed 14 s1833 :=
  checked [⟨s1832,f1832⟩] seg1833 valid1833

theorem f1834 : RowForcing.Closed 14 s1834 :=
  checked [⟨s730,f730⟩,⟨s969,f969⟩,⟨s896,f896⟩,⟨s1824,f1824⟩,⟨s1833,f1833⟩] seg1834 valid1834

theorem f1835 : RowForcing.Closed 14 s1835 :=
  checked [⟨s916,f916⟩,⟨s1819,f1819⟩,⟨s1834,f1834⟩] seg1835 valid1835

theorem f1836 : RowForcing.Closed 14 s1836 :=
  checked [⟨s76,f76⟩,⟨s647,f647⟩,⟨s641,f641⟩,⟨s1835,f1835⟩] seg1836 valid1836

theorem f1837 : RowForcing.Closed 14 s1837 :=
  checked [⟨s912,f912⟩,⟨s897,f897⟩,⟨s1836,f1836⟩] seg1837 valid1837

theorem f1838 : RowForcing.Closed 14 s1838 :=
  checked [⟨s1774,f1774⟩] seg1838 valid1838

theorem f1839 : RowForcing.Closed 14 s1839 :=
  checked [] seg1839 valid1839

theorem f1840 : RowForcing.Closed 14 s1840 :=
  checked [⟨s1839,f1839⟩] seg1840 valid1840

theorem f1841 : RowForcing.Closed 14 s1841 :=
  checked [⟨s1840,f1840⟩] seg1841 valid1841

theorem f1842 : RowForcing.Closed 14 s1842 :=
  checked [⟨s1841,f1841⟩] seg1842 valid1842

theorem f1843 : RowForcing.Closed 14 s1843 :=
  checked [] seg1843 valid1843

theorem f1844 : RowForcing.Closed 14 s1844 :=
  checked [⟨s1843,f1843⟩] seg1844 valid1844

theorem f1845 : RowForcing.Closed 14 s1845 :=
  checked [⟨s1843,f1843⟩,⟨s1844,f1844⟩,⟨s1288,f1288⟩] seg1845 valid1845

theorem f1846 : RowForcing.Closed 14 s1846 :=
  checked [⟨s1296,f1296⟩,⟨s1842,f1842⟩,⟨s1843,f1843⟩,⟨s1845,f1845⟩] seg1846 valid1846

theorem f1847 : RowForcing.Closed 14 s1847 :=
  checked [⟨s1295,f1295⟩,⟨s1294,f1294⟩,⟨s1291,f1291⟩,⟨s1296,f1296⟩,⟨s1846,f1846⟩] seg1847 valid1847

theorem f1848 : RowForcing.Closed 14 s1848 :=
  checked [⟨s1288,f1288⟩,⟨s1287,f1287⟩,⟨s1285,f1285⟩,⟨s1847,f1847⟩] seg1848 valid1848

theorem f1849 : RowForcing.Closed 14 s1849 :=
  checked [⟨s1285,f1285⟩,⟨s1287,f1287⟩,⟨s1848,f1848⟩] seg1849 valid1849

theorem f1850 : RowForcing.Closed 14 s1850 :=
  checked [⟨s1293,f1293⟩,⟨s1294,f1294⟩,⟨s1295,f1295⟩,⟨s1849,f1849⟩] seg1850 valid1850

theorem f1851 : RowForcing.Closed 14 s1851 :=
  checked [⟨s460,f460⟩] seg1851 valid1851

theorem f1852 : RowForcing.Closed 14 s1852 :=
  checked [] seg1852 valid1852

theorem f1853 : RowForcing.Closed 14 s1853 :=
  checked [⟨s1852,f1852⟩] seg1853 valid1853

theorem f1854 : RowForcing.Closed 14 s1854 :=
  checked [] seg1854 valid1854

theorem f1855 : RowForcing.Closed 14 s1855 :=
  checked [⟨s1854,f1854⟩] seg1855 valid1855

theorem f1856 : RowForcing.Closed 14 s1856 :=
  checked [⟨s1855,f1855⟩] seg1856 valid1856

theorem f1857 : RowForcing.Closed 14 s1857 :=
  checked [⟨s1856,f1856⟩] seg1857 valid1857

theorem f1858 : RowForcing.Closed 14 s1858 :=
  checked [⟨s901,f901⟩,⟨s1857,f1857⟩] seg1858 valid1858

theorem f1859 : RowForcing.Closed 14 s1859 :=
  checked [⟨s1853,f1853⟩,⟨s1858,f1858⟩] seg1859 valid1859

theorem f1860 : RowForcing.Closed 14 s1860 :=
  checked [] seg1860 valid1860

theorem f1861 : RowForcing.Closed 14 s1861 :=
  checked [⟨s1860,f1860⟩] seg1861 valid1861

theorem f1862 : RowForcing.Closed 14 s1862 :=
  checked [⟨s1049,f1049⟩,⟨s1861,f1861⟩] seg1862 valid1862

theorem f1863 : RowForcing.Closed 14 s1863 :=
  checked [⟨s1079,f1079⟩,⟨s1263,f1263⟩] seg1863 valid1863

theorem f1864 : RowForcing.Closed 14 s1864 :=
  checked [⟨s1859,f1859⟩] seg1864 valid1864

theorem f1865 : RowForcing.Closed 14 s1865 :=
  checked [] seg1865 valid1865

theorem f1866 : RowForcing.Closed 14 s1866 :=
  checked [⟨s1864,f1864⟩,⟨s1865,f1865⟩] seg1866 valid1866

theorem f1867 : RowForcing.Closed 14 s1867 :=
  checked [⟨s1863,f1863⟩,⟨s1866,f1866⟩] seg1867 valid1867

theorem f1868 : RowForcing.Closed 14 s1868 :=
  checked [⟨s1862,f1862⟩,⟨s1867,f1867⟩] seg1868 valid1868

theorem f1869 : RowForcing.Closed 14 s1869 :=
  checked [⟨s1859,f1859⟩,⟨s1868,f1868⟩] seg1869 valid1869

theorem f1870 : RowForcing.Closed 14 s1870 :=
  checked [⟨s323,f323⟩] seg1870 valid1870

theorem f1871 : RowForcing.Closed 14 s1871 :=
  checked [⟨s1870,f1870⟩] seg1871 valid1871

theorem f1872 : RowForcing.Closed 14 s1872 :=
  checked [] seg1872 valid1872

theorem f1873 : RowForcing.Closed 14 s1873 :=
  checked [⟨s1872,f1872⟩,⟨s29,f29⟩] seg1873 valid1873

theorem f1874 : RowForcing.Closed 14 s1874 :=
  checked [⟨s1871,f1871⟩,⟨s969,f969⟩,⟨s1873,f1873⟩] seg1874 valid1874

theorem f1875 : RowForcing.Closed 14 s1875 :=
  checked [⟨s1874,f1874⟩] seg1875 valid1875

theorem f1876 : RowForcing.Closed 14 s1876 :=
  checked [] seg1876 valid1876

theorem f1877 : RowForcing.Closed 14 s1877 :=
  checked [⟨s460,f460⟩,⟨s1876,f1876⟩,⟨s944,f944⟩,⟨s1049,f1049⟩] seg1877 valid1877

theorem f1878 : RowForcing.Closed 14 s1878 :=
  checked [⟨s460,f460⟩,⟨s1269,f1269⟩,⟨s1875,f1875⟩,⟨s1877,f1877⟩] seg1878 valid1878

theorem f1879 : RowForcing.Closed 14 s1879 :=
  checked [] seg1879 valid1879

theorem f1880 : RowForcing.Closed 14 s1880 :=
  checked [⟨s1879,f1879⟩,⟨s1853,f1853⟩,⟨s1285,f1285⟩,⟨s944,f944⟩,⟨s460,f460⟩] seg1880 valid1880

theorem f1881 : RowForcing.Closed 14 s1881 :=
  checked [⟨s460,f460⟩,⟨s1282,f1282⟩,⟨s1875,f1875⟩,⟨s1880,f1880⟩] seg1881 valid1881

theorem f1882 : RowForcing.Closed 14 s1882 :=
  checked [] seg1882 valid1882

theorem f1883 : RowForcing.Closed 14 s1883 :=
  checked [⟨s1882,f1882⟩] seg1883 valid1883

theorem f1884 : RowForcing.Closed 14 s1884 :=
  checked [⟨s1882,f1882⟩,⟨s1883,f1883⟩] seg1884 valid1884

theorem f1885 : RowForcing.Closed 14 s1885 :=
  checked [⟨s1884,f1884⟩] seg1885 valid1885

theorem f1886 : RowForcing.Closed 14 s1886 :=
  checked [⟨s1885,f1885⟩] seg1886 valid1886

theorem f1887 : RowForcing.Closed 14 s1887 :=
  checked [⟨s1869,f1869⟩] seg1887 valid1887

theorem f1888 : RowForcing.Closed 14 s1888 :=
  checked [] seg1888 valid1888

theorem f1889 : RowForcing.Closed 14 s1889 :=
  checked [] seg1889 valid1889

theorem f1890 : RowForcing.Closed 14 s1890 :=
  checked [⟨s1889,f1889⟩] seg1890 valid1890

end ErdosGyarfas.Rows.K14
