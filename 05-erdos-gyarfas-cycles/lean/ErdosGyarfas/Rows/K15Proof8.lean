import ErdosGyarfas.Rows.K15Data8
import ErdosGyarfas.Rows.K15Proof7

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1676 : RowForcing.Closed 15 s1676 :=
  checked [] seg1676 valid1676

theorem f1677 : RowForcing.Closed 15 s1677 :=
  checked [⟨s1676,f1676⟩] seg1677 valid1677

theorem f1678 : RowForcing.Closed 15 s1678 :=
  checked [⟨s1675,f1675⟩,⟨s1677,f1677⟩] seg1678 valid1678

theorem f1679 : RowForcing.Closed 15 s1679 :=
  checked [⟨s1678,f1678⟩] seg1679 valid1679

theorem f1680 : RowForcing.Closed 15 s1680 :=
  checked [⟨s1679,f1679⟩] seg1680 valid1680

theorem f1681 : RowForcing.Closed 15 s1681 :=
  checked [⟨s1680,f1680⟩] seg1681 valid1681

theorem f1682 : RowForcing.Closed 15 s1682 :=
  checked [⟨s1681,f1681⟩] seg1682 valid1682

theorem f1683 : RowForcing.Closed 15 s1683 :=
  checked [⟨s1682,f1682⟩] seg1683 valid1683

theorem f1684 : RowForcing.Closed 15 s1684 :=
  checked [⟨s1672,f1672⟩,⟨s1682,f1682⟩,⟨s1683,f1683⟩] seg1684 valid1684

theorem f1685 : RowForcing.Closed 15 s1685 :=
  checked [⟨s1672,f1672⟩,⟨s1684,f1684⟩] seg1685 valid1685

theorem f1686 : RowForcing.Closed 15 s1686 :=
  checked [⟨s1672,f1672⟩,⟨s1685,f1685⟩] seg1686 valid1686

theorem f1687 : RowForcing.Closed 15 s1687 :=
  checked [⟨s1664,f1664⟩,⟨s1686,f1686⟩] seg1687 valid1687

theorem f1688 : RowForcing.Closed 15 s1688 :=
  checked [⟨s1668,f1668⟩,⟨s1687,f1687⟩] seg1688 valid1688

theorem f1689 : RowForcing.Closed 15 s1689 :=
  checked [⟨s1668,f1668⟩,⟨s1688,f1688⟩] seg1689 valid1689

theorem f1690 : RowForcing.Closed 15 s1690 :=
  checked [⟨s1668,f1668⟩,⟨s1689,f1689⟩] seg1690 valid1690

theorem f1691 : RowForcing.Closed 15 s1691 :=
  checked [⟨s1668,f1668⟩,⟨s1690,f1690⟩] seg1691 valid1691

theorem f1692 : RowForcing.Closed 15 s1692 :=
  checked [⟨s1664,f1664⟩,⟨s1691,f1691⟩] seg1692 valid1692

theorem f1693 : RowForcing.Closed 15 s1693 :=
  checked [⟨s1655,f1655⟩,⟨s1664,f1664⟩,⟨s1692,f1692⟩] seg1693 valid1693

theorem f1694 : RowForcing.Closed 15 s1694 :=
  checked [⟨s1655,f1655⟩,⟨s1693,f1693⟩] seg1694 valid1694

theorem f1695 : RowForcing.Closed 15 s1695 :=
  checked [⟨s1694,f1694⟩] seg1695 valid1695

theorem f1696 : RowForcing.Closed 15 s1696 :=
  checked [⟨s1695,f1695⟩] seg1696 valid1696

theorem f1697 : RowForcing.Closed 15 s1697 :=
  checked [] seg1697 valid1697

theorem f1698 : RowForcing.Closed 15 s1698 :=
  checked [⟨s1697,f1697⟩] seg1698 valid1698

theorem f1699 : RowForcing.Closed 15 s1699 :=
  checked [⟨s1698,f1698⟩] seg1699 valid1699

theorem f1700 : RowForcing.Closed 15 s1700 :=
  checked [⟨s1699,f1699⟩] seg1700 valid1700

theorem f1701 : RowForcing.Closed 15 s1701 :=
  checked [] seg1701 valid1701

theorem f1702 : RowForcing.Closed 15 s1702 :=
  checked [⟨s1701,f1701⟩] seg1702 valid1702

theorem f1703 : RowForcing.Closed 15 s1703 :=
  checked [⟨s1700,f1700⟩,⟨s1702,f1702⟩] seg1703 valid1703

theorem f1704 : RowForcing.Closed 15 s1704 :=
  checked [⟨s1703,f1703⟩] seg1704 valid1704

theorem f1705 : RowForcing.Closed 15 s1705 :=
  checked [⟨s1704,f1704⟩] seg1705 valid1705

theorem f1706 : RowForcing.Closed 15 s1706 :=
  checked [] seg1706 valid1706

theorem f1707 : RowForcing.Closed 15 s1707 :=
  checked [⟨s1706,f1706⟩] seg1707 valid1707

theorem f1708 : RowForcing.Closed 15 s1708 :=
  checked [⟨s1707,f1707⟩] seg1708 valid1708

theorem f1709 : RowForcing.Closed 15 s1709 :=
  checked [⟨s1708,f1708⟩] seg1709 valid1709

theorem f1710 : RowForcing.Closed 15 s1710 :=
  checked [] seg1710 valid1710

theorem f1711 : RowForcing.Closed 15 s1711 :=
  checked [⟨s1710,f1710⟩] seg1711 valid1711

theorem f1712 : RowForcing.Closed 15 s1712 :=
  checked [⟨s1709,f1709⟩,⟨s1711,f1711⟩] seg1712 valid1712

theorem f1713 : RowForcing.Closed 15 s1713 :=
  checked [⟨s1705,f1705⟩,⟨s1712,f1712⟩] seg1713 valid1713

theorem f1714 : RowForcing.Closed 15 s1714 :=
  checked [⟨s1696,f1696⟩,⟨s1705,f1705⟩,⟨s1713,f1713⟩] seg1714 valid1714

theorem f1715 : RowForcing.Closed 15 s1715 :=
  checked [⟨s1714,f1714⟩] seg1715 valid1715

theorem f1716 : RowForcing.Closed 15 s1716 :=
  checked [⟨s1715,f1715⟩] seg1716 valid1716

theorem f1717 : RowForcing.Closed 15 s1717 :=
  checked [] seg1717 valid1717

theorem f1718 : RowForcing.Closed 15 s1718 :=
  checked [⟨s1717,f1717⟩] seg1718 valid1718

theorem f1719 : RowForcing.Closed 15 s1719 :=
  checked [⟨s1718,f1718⟩] seg1719 valid1719

theorem f1720 : RowForcing.Closed 15 s1720 :=
  checked [⟨s1719,f1719⟩] seg1720 valid1720

theorem f1721 : RowForcing.Closed 15 s1721 :=
  checked [] seg1721 valid1721

theorem f1722 : RowForcing.Closed 15 s1722 :=
  checked [⟨s1721,f1721⟩] seg1722 valid1722

theorem f1723 : RowForcing.Closed 15 s1723 :=
  checked [⟨s1722,f1722⟩] seg1723 valid1723

theorem f1724 : RowForcing.Closed 15 s1724 :=
  checked [] seg1724 valid1724

theorem f1725 : RowForcing.Closed 15 s1725 :=
  checked [⟨s1724,f1724⟩] seg1725 valid1725

theorem f1726 : RowForcing.Closed 15 s1726 :=
  checked [⟨s1723,f1723⟩,⟨s1725,f1725⟩] seg1726 valid1726

theorem f1727 : RowForcing.Closed 15 s1727 :=
  checked [⟨s1726,f1726⟩] seg1727 valid1727

theorem f1728 : RowForcing.Closed 15 s1728 :=
  checked [⟨s1727,f1727⟩] seg1728 valid1728

theorem f1729 : RowForcing.Closed 15 s1729 :=
  checked [⟨s1728,f1728⟩] seg1729 valid1729

theorem f1730 : RowForcing.Closed 15 s1730 :=
  checked [⟨s1729,f1729⟩] seg1730 valid1730

theorem f1731 : RowForcing.Closed 15 s1731 :=
  checked [⟨s1730,f1730⟩] seg1731 valid1731

theorem f1732 : RowForcing.Closed 15 s1732 :=
  checked [⟨s1720,f1720⟩,⟨s1730,f1730⟩,⟨s1731,f1731⟩] seg1732 valid1732

theorem f1733 : RowForcing.Closed 15 s1733 :=
  checked [⟨s1716,f1716⟩,⟨s1732,f1732⟩] seg1733 valid1733

theorem f1734 : RowForcing.Closed 15 s1734 :=
  checked [⟨s1716,f1716⟩,⟨s1733,f1733⟩] seg1734 valid1734

theorem f1735 : RowForcing.Closed 15 s1735 :=
  checked [⟨s1720,f1720⟩,⟨s1734,f1734⟩] seg1735 valid1735

theorem f1736 : RowForcing.Closed 15 s1736 :=
  checked [⟨s1720,f1720⟩,⟨s1735,f1735⟩] seg1736 valid1736

theorem f1737 : RowForcing.Closed 15 s1737 :=
  checked [⟨s1720,f1720⟩,⟨s1736,f1736⟩] seg1737 valid1737

theorem f1738 : RowForcing.Closed 15 s1738 :=
  checked [⟨s1720,f1720⟩,⟨s1737,f1737⟩] seg1738 valid1738

theorem f1739 : RowForcing.Closed 15 s1739 :=
  checked [⟨s1716,f1716⟩,⟨s1738,f1738⟩] seg1739 valid1739

theorem f1740 : RowForcing.Closed 15 s1740 :=
  checked [⟨s1716,f1716⟩,⟨s1739,f1739⟩] seg1740 valid1740

theorem f1741 : RowForcing.Closed 15 s1741 :=
  checked [⟨s1696,f1696⟩,⟨s1716,f1716⟩,⟨s1740,f1740⟩] seg1741 valid1741

theorem f1742 : RowForcing.Closed 15 s1742 :=
  checked [⟨s1696,f1696⟩,⟨s1716,f1716⟩,⟨s1741,f1741⟩] seg1742 valid1742

theorem f1743 : RowForcing.Closed 15 s1743 :=
  checked [⟨s1696,f1696⟩,⟨s1742,f1742⟩] seg1743 valid1743

theorem f1744 : RowForcing.Closed 15 s1744 :=
  checked [⟨s1696,f1696⟩,⟨s1743,f1743⟩] seg1744 valid1744

theorem f1745 : RowForcing.Closed 15 s1745 :=
  checked [⟨s1744,f1744⟩] seg1745 valid1745

theorem f1746 : RowForcing.Closed 15 s1746 :=
  checked [] seg1746 valid1746

theorem f1747 : RowForcing.Closed 15 s1747 :=
  checked [⟨s1746,f1746⟩] seg1747 valid1747

theorem f1748 : RowForcing.Closed 15 s1748 :=
  checked [⟨s1747,f1747⟩] seg1748 valid1748

theorem f1749 : RowForcing.Closed 15 s1749 :=
  checked [⟨s1748,f1748⟩] seg1749 valid1749

theorem f1750 : RowForcing.Closed 15 s1750 :=
  checked [⟨s1749,f1749⟩] seg1750 valid1750

theorem f1751 : RowForcing.Closed 15 s1751 :=
  checked [⟨s1750,f1750⟩] seg1751 valid1751

theorem f1752 : RowForcing.Closed 15 s1752 :=
  checked [⟨s1751,f1751⟩] seg1752 valid1752

theorem f1753 : RowForcing.Closed 15 s1753 :=
  checked [⟨s1752,f1752⟩] seg1753 valid1753

theorem f1754 : RowForcing.Closed 15 s1754 :=
  checked [⟨s1753,f1753⟩] seg1754 valid1754

theorem f1755 : RowForcing.Closed 15 s1755 :=
  checked [] seg1755 valid1755

theorem f1756 : RowForcing.Closed 15 s1756 :=
  checked [⟨s1755,f1755⟩] seg1756 valid1756

theorem f1757 : RowForcing.Closed 15 s1757 :=
  checked [⟨s1756,f1756⟩] seg1757 valid1757

theorem f1758 : RowForcing.Closed 15 s1758 :=
  checked [⟨s1757,f1757⟩] seg1758 valid1758

theorem f1759 : RowForcing.Closed 15 s1759 :=
  checked [⟨s1758,f1758⟩] seg1759 valid1759

theorem f1760 : RowForcing.Closed 15 s1760 :=
  checked [⟨s1759,f1759⟩] seg1760 valid1760

theorem f1761 : RowForcing.Closed 15 s1761 :=
  checked [⟨s1760,f1760⟩] seg1761 valid1761

theorem f1762 : RowForcing.Closed 15 s1762 :=
  checked [⟨s1754,f1754⟩,⟨s1761,f1761⟩] seg1762 valid1762

theorem f1763 : RowForcing.Closed 15 s1763 :=
  checked [⟨s1745,f1745⟩,⟨s1762,f1762⟩] seg1763 valid1763

theorem f1764 : RowForcing.Closed 15 s1764 :=
  checked [⟨s1763,f1763⟩] seg1764 valid1764

theorem f1765 : RowForcing.Closed 15 s1765 :=
  checked [] seg1765 valid1765

theorem f1766 : RowForcing.Closed 15 s1766 :=
  checked [] seg1766 valid1766

theorem f1767 : RowForcing.Closed 15 s1767 :=
  checked [⟨s1766,f1766⟩] seg1767 valid1767

theorem f1768 : RowForcing.Closed 15 s1768 :=
  checked [⟨s1767,f1767⟩] seg1768 valid1768

theorem f1769 : RowForcing.Closed 15 s1769 :=
  checked [] seg1769 valid1769

theorem f1770 : RowForcing.Closed 15 s1770 :=
  checked [⟨s1769,f1769⟩] seg1770 valid1770

theorem f1771 : RowForcing.Closed 15 s1771 :=
  checked [⟨s1768,f1768⟩,⟨s1770,f1770⟩] seg1771 valid1771

theorem f1772 : RowForcing.Closed 15 s1772 :=
  checked [⟨s1765,f1765⟩,⟨s1771,f1771⟩] seg1772 valid1772

theorem f1773 : RowForcing.Closed 15 s1773 :=
  checked [⟨s1772,f1772⟩] seg1773 valid1773

theorem f1774 : RowForcing.Closed 15 s1774 :=
  checked [⟨s1773,f1773⟩] seg1774 valid1774

theorem f1775 : RowForcing.Closed 15 s1775 :=
  checked [⟨s1774,f1774⟩] seg1775 valid1775

theorem f1776 : RowForcing.Closed 15 s1776 :=
  checked [] seg1776 valid1776

theorem f1777 : RowForcing.Closed 15 s1777 :=
  checked [⟨s1775,f1775⟩,⟨s1776,f1776⟩] seg1777 valid1777

theorem f1778 : RowForcing.Closed 15 s1778 :=
  checked [⟨s1764,f1764⟩,⟨s1640,f1640⟩,⟨s1777,f1777⟩] seg1778 valid1778

theorem f1779 : RowForcing.Closed 15 s1779 :=
  checked [⟨s1764,f1764⟩,⟨s1640,f1640⟩,⟨s1778,f1778⟩] seg1779 valid1779

theorem f1780 : RowForcing.Closed 15 s1780 :=
  checked [] seg1780 valid1780

theorem f1781 : RowForcing.Closed 15 s1781 :=
  checked [] seg1781 valid1781

theorem f1782 : RowForcing.Closed 15 s1782 :=
  checked [⟨s1781,f1781⟩] seg1782 valid1782

theorem f1783 : RowForcing.Closed 15 s1783 :=
  checked [⟨s1782,f1782⟩] seg1783 valid1783

theorem f1784 : RowForcing.Closed 15 s1784 :=
  checked [] seg1784 valid1784

theorem f1785 : RowForcing.Closed 15 s1785 :=
  checked [⟨s1784,f1784⟩] seg1785 valid1785

theorem f1786 : RowForcing.Closed 15 s1786 :=
  checked [⟨s1783,f1783⟩,⟨s1780,f1780⟩,⟨s1785,f1785⟩] seg1786 valid1786

theorem f1787 : RowForcing.Closed 15 s1787 :=
  checked [⟨s1780,f1780⟩,⟨s1786,f1786⟩] seg1787 valid1787

theorem f1788 : RowForcing.Closed 15 s1788 :=
  checked [⟨s1787,f1787⟩] seg1788 valid1788

theorem f1789 : RowForcing.Closed 15 s1789 :=
  checked [⟨s1788,f1788⟩] seg1789 valid1789

theorem f1790 : RowForcing.Closed 15 s1790 :=
  checked [] seg1790 valid1790

theorem f1791 : RowForcing.Closed 15 s1791 :=
  checked [⟨s1789,f1789⟩,⟨s1790,f1790⟩] seg1791 valid1791

theorem f1792 : RowForcing.Closed 15 s1792 :=
  checked [⟨s1629,f1629⟩,⟨s1779,f1779⟩,⟨s1791,f1791⟩] seg1792 valid1792

theorem f1793 : RowForcing.Closed 15 s1793 :=
  checked [⟨s1792,f1792⟩] seg1793 valid1793

theorem f1794 : RowForcing.Closed 15 s1794 :=
  checked [⟨s1793,f1793⟩] seg1794 valid1794

theorem f1795 : RowForcing.Closed 15 s1795 :=
  checked [] seg1795 valid1795

theorem f1796 : RowForcing.Closed 15 s1796 :=
  checked [⟨s1795,f1795⟩] seg1796 valid1796

theorem f1797 : RowForcing.Closed 15 s1797 :=
  checked [⟨s1796,f1796⟩] seg1797 valid1797

theorem f1798 : RowForcing.Closed 15 s1798 :=
  checked [⟨s1797,f1797⟩] seg1798 valid1798

theorem f1799 : RowForcing.Closed 15 s1799 :=
  checked [] seg1799 valid1799

theorem f1800 : RowForcing.Closed 15 s1800 :=
  checked [⟨s1799,f1799⟩] seg1800 valid1800

theorem f1801 : RowForcing.Closed 15 s1801 :=
  checked [⟨s1798,f1798⟩,⟨s1800,f1800⟩] seg1801 valid1801

theorem f1802 : RowForcing.Closed 15 s1802 :=
  checked [⟨s1798,f1798⟩,⟨s1801,f1801⟩] seg1802 valid1802

theorem f1803 : RowForcing.Closed 15 s1803 :=
  checked [⟨s1794,f1794⟩,⟨s1802,f1802⟩] seg1803 valid1803

theorem f1804 : RowForcing.Closed 15 s1804 :=
  checked [⟨s1803,f1803⟩] seg1804 valid1804

theorem f1805 : RowForcing.Closed 15 s1805 :=
  checked [⟨s1804,f1804⟩] seg1805 valid1805

theorem f1806 : RowForcing.Closed 15 s1806 :=
  checked [] seg1806 valid1806

theorem f1807 : RowForcing.Closed 15 s1807 :=
  checked [⟨s1806,f1806⟩] seg1807 valid1807

theorem f1808 : RowForcing.Closed 15 s1808 :=
  checked [⟨s1807,f1807⟩] seg1808 valid1808

theorem f1809 : RowForcing.Closed 15 s1809 :=
  checked [⟨s1808,f1808⟩] seg1809 valid1809

theorem f1810 : RowForcing.Closed 15 s1810 :=
  checked [] seg1810 valid1810

end ErdosGyarfas.Rows.K15
