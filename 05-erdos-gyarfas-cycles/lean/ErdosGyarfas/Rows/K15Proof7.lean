import ErdosGyarfas.Rows.K15Data7
import ErdosGyarfas.Rows.K15Proof6

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f1506 : RowForcing.Closed 15 s1506 :=
  checked [] seg1506 valid1506

theorem f1507 : RowForcing.Closed 15 s1507 :=
  checked [⟨s1506,f1506⟩] seg1507 valid1507

theorem f1508 : RowForcing.Closed 15 s1508 :=
  checked [⟨s1505,f1505⟩,⟨s1507,f1507⟩] seg1508 valid1508

theorem f1509 : RowForcing.Closed 15 s1509 :=
  checked [⟨s1486,f1486⟩,⟨s1504,f1504⟩,⟨s1500,f1500⟩,⟨s1508,f1508⟩] seg1509 valid1509

theorem f1510 : RowForcing.Closed 15 s1510 :=
  checked [⟨s1486,f1486⟩,⟨s1500,f1500⟩,⟨s1504,f1504⟩,⟨s1509,f1509⟩] seg1510 valid1510

theorem f1511 : RowForcing.Closed 15 s1511 :=
  checked [⟨s1486,f1486⟩,⟨s1500,f1500⟩,⟨s1510,f1510⟩] seg1511 valid1511

theorem f1512 : RowForcing.Closed 15 s1512 :=
  checked [⟨s1480,f1480⟩,⟨s1486,f1486⟩,⟨s1511,f1511⟩] seg1512 valid1512

theorem f1513 : RowForcing.Closed 15 s1513 :=
  checked [⟨s1486,f1486⟩,⟨s1512,f1512⟩] seg1513 valid1513

theorem f1514 : RowForcing.Closed 15 s1514 :=
  checked [⟨s1480,f1480⟩,⟨s1513,f1513⟩] seg1514 valid1514

theorem f1515 : RowForcing.Closed 15 s1515 :=
  checked [⟨s1514,f1514⟩] seg1515 valid1515

theorem f1516 : RowForcing.Closed 15 s1516 :=
  checked [⟨s1515,f1515⟩] seg1516 valid1516

theorem f1517 : RowForcing.Closed 15 s1517 :=
  checked [] seg1517 valid1517

theorem f1518 : RowForcing.Closed 15 s1518 :=
  checked [] seg1518 valid1518

theorem f1519 : RowForcing.Closed 15 s1519 :=
  checked [⟨s1518,f1518⟩] seg1519 valid1519

theorem f1520 : RowForcing.Closed 15 s1520 :=
  checked [⟨s1517,f1517⟩,⟨s1519,f1519⟩] seg1520 valid1520

theorem f1521 : RowForcing.Closed 15 s1521 :=
  checked [⟨s1520,f1520⟩] seg1521 valid1521

theorem f1522 : RowForcing.Closed 15 s1522 :=
  checked [⟨s1521,f1521⟩] seg1522 valid1522

theorem f1523 : RowForcing.Closed 15 s1523 :=
  checked [] seg1523 valid1523

theorem f1524 : RowForcing.Closed 15 s1524 :=
  checked [] seg1524 valid1524

theorem f1525 : RowForcing.Closed 15 s1525 :=
  checked [⟨s1524,f1524⟩] seg1525 valid1525

theorem f1526 : RowForcing.Closed 15 s1526 :=
  checked [⟨s1523,f1523⟩,⟨s1525,f1525⟩] seg1526 valid1526

theorem f1527 : RowForcing.Closed 15 s1527 :=
  checked [⟨s1522,f1522⟩,⟨s1526,f1526⟩] seg1527 valid1527

theorem f1528 : RowForcing.Closed 15 s1528 :=
  checked [⟨s1516,f1516⟩,⟨s1522,f1522⟩,⟨s1527,f1527⟩] seg1528 valid1528

theorem f1529 : RowForcing.Closed 15 s1529 :=
  checked [⟨s1528,f1528⟩] seg1529 valid1529

theorem f1530 : RowForcing.Closed 15 s1530 :=
  checked [⟨s1529,f1529⟩] seg1530 valid1530

theorem f1531 : RowForcing.Closed 15 s1531 :=
  checked [] seg1531 valid1531

theorem f1532 : RowForcing.Closed 15 s1532 :=
  checked [⟨s1531,f1531⟩] seg1532 valid1532

theorem f1533 : RowForcing.Closed 15 s1533 :=
  checked [⟨s1532,f1532⟩] seg1533 valid1533

theorem f1534 : RowForcing.Closed 15 s1534 :=
  checked [⟨s1533,f1533⟩] seg1534 valid1534

theorem f1535 : RowForcing.Closed 15 s1535 :=
  checked [] seg1535 valid1535

theorem f1536 : RowForcing.Closed 15 s1536 :=
  checked [⟨s1535,f1535⟩] seg1536 valid1536

theorem f1537 : RowForcing.Closed 15 s1537 :=
  checked [⟨s1534,f1534⟩,⟨s1536,f1536⟩] seg1537 valid1537

theorem f1538 : RowForcing.Closed 15 s1538 :=
  checked [⟨s1534,f1534⟩,⟨s1537,f1537⟩] seg1538 valid1538

theorem f1539 : RowForcing.Closed 15 s1539 :=
  checked [⟨s1534,f1534⟩,⟨s1538,f1538⟩] seg1539 valid1539

theorem f1540 : RowForcing.Closed 15 s1540 :=
  checked [⟨s1530,f1530⟩,⟨s1539,f1539⟩] seg1540 valid1540

theorem f1541 : RowForcing.Closed 15 s1541 :=
  checked [⟨s1530,f1530⟩,⟨s1540,f1540⟩] seg1541 valid1541

theorem f1542 : RowForcing.Closed 15 s1542 :=
  checked [⟨s1541,f1541⟩] seg1542 valid1542

theorem f1543 : RowForcing.Closed 15 s1543 :=
  checked [⟨s1530,f1530⟩,⟨s1542,f1542⟩] seg1543 valid1543

theorem f1544 : RowForcing.Closed 15 s1544 :=
  checked [⟨s1530,f1530⟩,⟨s1543,f1543⟩] seg1544 valid1544

theorem f1545 : RowForcing.Closed 15 s1545 :=
  checked [] seg1545 valid1545

theorem f1546 : RowForcing.Closed 15 s1546 :=
  checked [] seg1546 valid1546

theorem f1547 : RowForcing.Closed 15 s1547 :=
  checked [⟨s1546,f1546⟩] seg1547 valid1547

theorem f1548 : RowForcing.Closed 15 s1548 :=
  checked [⟨s1545,f1545⟩,⟨s1547,f1547⟩] seg1548 valid1548

theorem f1549 : RowForcing.Closed 15 s1549 :=
  checked [⟨s1530,f1530⟩,⟨s1544,f1544⟩,⟨s1548,f1548⟩] seg1549 valid1549

theorem f1550 : RowForcing.Closed 15 s1550 :=
  checked [⟨s1530,f1530⟩,⟨s1544,f1544⟩,⟨s1549,f1549⟩] seg1550 valid1550

theorem f1551 : RowForcing.Closed 15 s1551 :=
  checked [⟨s1516,f1516⟩,⟨s1530,f1530⟩,⟨s1550,f1550⟩] seg1551 valid1551

theorem f1552 : RowForcing.Closed 15 s1552 :=
  checked [⟨s1516,f1516⟩,⟨s1530,f1530⟩,⟨s1551,f1551⟩] seg1552 valid1552

theorem f1553 : RowForcing.Closed 15 s1553 :=
  checked [⟨s1530,f1530⟩,⟨s1552,f1552⟩] seg1553 valid1553

theorem f1554 : RowForcing.Closed 15 s1554 :=
  checked [⟨s1530,f1530⟩,⟨s1553,f1553⟩] seg1554 valid1554

theorem f1555 : RowForcing.Closed 15 s1555 :=
  checked [⟨s1516,f1516⟩,⟨s1554,f1554⟩] seg1555 valid1555

theorem f1556 : RowForcing.Closed 15 s1556 :=
  checked [⟨s1516,f1516⟩,⟨s1555,f1555⟩] seg1556 valid1556

theorem f1557 : RowForcing.Closed 15 s1557 :=
  checked [⟨s1556,f1556⟩] seg1557 valid1557

theorem f1558 : RowForcing.Closed 15 s1558 :=
  checked [] seg1558 valid1558

theorem f1559 : RowForcing.Closed 15 s1559 :=
  checked [] seg1559 valid1559

theorem f1560 : RowForcing.Closed 15 s1560 :=
  checked [⟨s1559,f1559⟩] seg1560 valid1560

theorem f1561 : RowForcing.Closed 15 s1561 :=
  checked [⟨s1558,f1558⟩,⟨s1560,f1560⟩] seg1561 valid1561

theorem f1562 : RowForcing.Closed 15 s1562 :=
  checked [⟨s1561,f1561⟩] seg1562 valid1562

theorem f1563 : RowForcing.Closed 15 s1563 :=
  checked [⟨s1562,f1562⟩] seg1563 valid1563

theorem f1564 : RowForcing.Closed 15 s1564 :=
  checked [] seg1564 valid1564

theorem f1565 : RowForcing.Closed 15 s1565 :=
  checked [] seg1565 valid1565

theorem f1566 : RowForcing.Closed 15 s1566 :=
  checked [⟨s1565,f1565⟩] seg1566 valid1566

theorem f1567 : RowForcing.Closed 15 s1567 :=
  checked [⟨s1564,f1564⟩,⟨s1566,f1566⟩] seg1567 valid1567

theorem f1568 : RowForcing.Closed 15 s1568 :=
  checked [⟨s1567,f1567⟩] seg1568 valid1568

theorem f1569 : RowForcing.Closed 15 s1569 :=
  checked [⟨s1568,f1568⟩] seg1569 valid1569

theorem f1570 : RowForcing.Closed 15 s1570 :=
  checked [] seg1570 valid1570

theorem f1571 : RowForcing.Closed 15 s1571 :=
  checked [] seg1571 valid1571

theorem f1572 : RowForcing.Closed 15 s1572 :=
  checked [⟨s1571,f1571⟩] seg1572 valid1572

theorem f1573 : RowForcing.Closed 15 s1573 :=
  checked [⟨s1570,f1570⟩,⟨s1572,f1572⟩] seg1573 valid1573

theorem f1574 : RowForcing.Closed 15 s1574 :=
  checked [⟨s1563,f1563⟩,⟨s1569,f1569⟩,⟨s1573,f1573⟩] seg1574 valid1574

theorem f1575 : RowForcing.Closed 15 s1575 :=
  checked [⟨s1563,f1563⟩,⟨s1574,f1574⟩] seg1575 valid1575

theorem f1576 : RowForcing.Closed 15 s1576 :=
  checked [⟨s1557,f1557⟩,⟨s1575,f1575⟩] seg1576 valid1576

theorem f1577 : RowForcing.Closed 15 s1577 :=
  checked [⟨s1474,f1474⟩,⟨s1576,f1576⟩] seg1577 valid1577

theorem f1578 : RowForcing.Closed 15 s1578 :=
  checked [⟨s1474,f1474⟩,⟨s1577,f1577⟩] seg1578 valid1578

theorem f1579 : RowForcing.Closed 15 s1579 :=
  checked [⟨s1470,f1470⟩,⟨s1474,f1474⟩,⟨s1578,f1578⟩] seg1579 valid1579

theorem f1580 : RowForcing.Closed 15 s1580 :=
  checked [⟨s1470,f1470⟩,⟨s1579,f1579⟩] seg1580 valid1580

theorem f1581 : RowForcing.Closed 15 s1581 :=
  checked [⟨s1580,f1580⟩] seg1581 valid1581

theorem f1582 : RowForcing.Closed 15 s1582 :=
  checked [⟨s1581,f1581⟩] seg1582 valid1582

theorem f1583 : RowForcing.Closed 15 s1583 :=
  checked [⟨s1582,f1582⟩] seg1583 valid1583

theorem f1584 : RowForcing.Closed 15 s1584 :=
  checked [⟨s1583,f1583⟩] seg1584 valid1584

theorem f1585 : RowForcing.Closed 15 s1585 :=
  checked [⟨s1584,f1584⟩] seg1585 valid1585

theorem f1586 : RowForcing.Closed 15 s1586 :=
  checked [] seg1586 valid1586

theorem f1587 : RowForcing.Closed 15 s1587 :=
  checked [⟨s1586,f1586⟩] seg1587 valid1587

theorem f1588 : RowForcing.Closed 15 s1588 :=
  checked [] seg1588 valid1588

theorem f1589 : RowForcing.Closed 15 s1589 :=
  checked [] seg1589 valid1589

theorem f1590 : RowForcing.Closed 15 s1590 :=
  checked [⟨s1589,f1589⟩] seg1590 valid1590

theorem f1591 : RowForcing.Closed 15 s1591 :=
  checked [⟨s1590,f1590⟩] seg1591 valid1591

theorem f1592 : RowForcing.Closed 15 s1592 :=
  checked [] seg1592 valid1592

theorem f1593 : RowForcing.Closed 15 s1593 :=
  checked [⟨s1592,f1592⟩] seg1593 valid1593

theorem f1594 : RowForcing.Closed 15 s1594 :=
  checked [⟨s1591,f1591⟩,⟨s1588,f1588⟩,⟨s1593,f1593⟩] seg1594 valid1594

theorem f1595 : RowForcing.Closed 15 s1595 :=
  checked [⟨s1588,f1588⟩,⟨s1594,f1594⟩] seg1595 valid1595

theorem f1596 : RowForcing.Closed 15 s1596 :=
  checked [⟨s1595,f1595⟩] seg1596 valid1596

theorem f1597 : RowForcing.Closed 15 s1597 :=
  checked [⟨s1596,f1596⟩] seg1597 valid1597

theorem f1598 : RowForcing.Closed 15 s1598 :=
  checked [] seg1598 valid1598

theorem f1599 : RowForcing.Closed 15 s1599 :=
  checked [⟨s1597,f1597⟩,⟨s1598,f1598⟩] seg1599 valid1599

theorem f1600 : RowForcing.Closed 15 s1600 :=
  checked [⟨s1599,f1599⟩] seg1600 valid1600

theorem f1601 : RowForcing.Closed 15 s1601 :=
  checked [⟨s1600,f1600⟩] seg1601 valid1601

theorem f1602 : RowForcing.Closed 15 s1602 :=
  checked [] seg1602 valid1602

theorem f1603 : RowForcing.Closed 15 s1603 :=
  checked [] seg1603 valid1603

theorem f1604 : RowForcing.Closed 15 s1604 :=
  checked [⟨s1603,f1603⟩] seg1604 valid1604

theorem f1605 : RowForcing.Closed 15 s1605 :=
  checked [⟨s1604,f1604⟩] seg1605 valid1605

theorem f1606 : RowForcing.Closed 15 s1606 :=
  checked [] seg1606 valid1606

theorem f1607 : RowForcing.Closed 15 s1607 :=
  checked [⟨s1606,f1606⟩] seg1607 valid1607

theorem f1608 : RowForcing.Closed 15 s1608 :=
  checked [⟨s1605,f1605⟩,⟨s1602,f1602⟩,⟨s1607,f1607⟩] seg1608 valid1608

theorem f1609 : RowForcing.Closed 15 s1609 :=
  checked [⟨s1602,f1602⟩,⟨s1608,f1608⟩] seg1609 valid1609

theorem f1610 : RowForcing.Closed 15 s1610 :=
  checked [⟨s1609,f1609⟩] seg1610 valid1610

theorem f1611 : RowForcing.Closed 15 s1611 :=
  checked [⟨s1610,f1610⟩] seg1611 valid1611

theorem f1612 : RowForcing.Closed 15 s1612 :=
  checked [] seg1612 valid1612

theorem f1613 : RowForcing.Closed 15 s1613 :=
  checked [⟨s1611,f1611⟩,⟨s1612,f1612⟩] seg1613 valid1613

theorem f1614 : RowForcing.Closed 15 s1614 :=
  checked [] seg1614 valid1614

theorem f1615 : RowForcing.Closed 15 s1615 :=
  checked [] seg1615 valid1615

theorem f1616 : RowForcing.Closed 15 s1616 :=
  checked [⟨s1615,f1615⟩] seg1616 valid1616

theorem f1617 : RowForcing.Closed 15 s1617 :=
  checked [⟨s1616,f1616⟩] seg1617 valid1617

theorem f1618 : RowForcing.Closed 15 s1618 :=
  checked [] seg1618 valid1618

theorem f1619 : RowForcing.Closed 15 s1619 :=
  checked [⟨s1618,f1618⟩] seg1619 valid1619

theorem f1620 : RowForcing.Closed 15 s1620 :=
  checked [⟨s1617,f1617⟩,⟨s1614,f1614⟩,⟨s1619,f1619⟩] seg1620 valid1620

theorem f1621 : RowForcing.Closed 15 s1621 :=
  checked [⟨s1614,f1614⟩,⟨s1620,f1620⟩] seg1621 valid1621

theorem f1622 : RowForcing.Closed 15 s1622 :=
  checked [⟨s1621,f1621⟩] seg1622 valid1622

theorem f1623 : RowForcing.Closed 15 s1623 :=
  checked [⟨s1622,f1622⟩] seg1623 valid1623

theorem f1624 : RowForcing.Closed 15 s1624 :=
  checked [] seg1624 valid1624

theorem f1625 : RowForcing.Closed 15 s1625 :=
  checked [⟨s1623,f1623⟩,⟨s1624,f1624⟩] seg1625 valid1625

theorem f1626 : RowForcing.Closed 15 s1626 :=
  checked [⟨s1601,f1601⟩,⟨s1613,f1613⟩,⟨s1625,f1625⟩] seg1626 valid1626

theorem f1627 : RowForcing.Closed 15 s1627 :=
  checked [⟨s1601,f1601⟩,⟨s1626,f1626⟩] seg1627 valid1627

theorem f1628 : RowForcing.Closed 15 s1628 :=
  checked [⟨s1627,f1627⟩] seg1628 valid1628

theorem f1629 : RowForcing.Closed 15 s1629 :=
  checked [⟨s1587,f1587⟩,⟨s1628,f1628⟩] seg1629 valid1629

theorem f1630 : RowForcing.Closed 15 s1630 :=
  checked [] seg1630 valid1630

theorem f1631 : RowForcing.Closed 15 s1631 :=
  checked [⟨s1630,f1630⟩] seg1631 valid1631

theorem f1632 : RowForcing.Closed 15 s1632 :=
  checked [⟨s1631,f1631⟩] seg1632 valid1632

theorem f1633 : RowForcing.Closed 15 s1633 :=
  checked [] seg1633 valid1633

theorem f1634 : RowForcing.Closed 15 s1634 :=
  checked [⟨s1633,f1633⟩] seg1634 valid1634

theorem f1635 : RowForcing.Closed 15 s1635 :=
  checked [⟨s1634,f1634⟩] seg1635 valid1635

theorem f1636 : RowForcing.Closed 15 s1636 :=
  checked [⟨s1635,f1635⟩] seg1636 valid1636

theorem f1637 : RowForcing.Closed 15 s1637 :=
  checked [⟨s1636,f1636⟩] seg1637 valid1637

theorem f1638 : RowForcing.Closed 15 s1638 :=
  checked [⟨s1637,f1637⟩] seg1638 valid1638

theorem f1639 : RowForcing.Closed 15 s1639 :=
  checked [⟨s1638,f1638⟩] seg1639 valid1639

theorem f1640 : RowForcing.Closed 15 s1640 :=
  checked [⟨s1629,f1629⟩,⟨s1632,f1632⟩,⟨s1639,f1639⟩] seg1640 valid1640

theorem f1641 : RowForcing.Closed 15 s1641 :=
  checked [⟨s1640,f1640⟩] seg1641 valid1641

theorem f1642 : RowForcing.Closed 15 s1642 :=
  checked [] seg1642 valid1642

theorem f1643 : RowForcing.Closed 15 s1643 :=
  checked [] seg1643 valid1643

theorem f1644 : RowForcing.Closed 15 s1644 :=
  checked [⟨s1643,f1643⟩] seg1644 valid1644

theorem f1645 : RowForcing.Closed 15 s1645 :=
  checked [⟨s1644,f1644⟩] seg1645 valid1645

theorem f1646 : RowForcing.Closed 15 s1646 :=
  checked [] seg1646 valid1646

theorem f1647 : RowForcing.Closed 15 s1647 :=
  checked [⟨s1646,f1646⟩] seg1647 valid1647

theorem f1648 : RowForcing.Closed 15 s1648 :=
  checked [⟨s1645,f1645⟩,⟨s1642,f1642⟩,⟨s1647,f1647⟩] seg1648 valid1648

theorem f1649 : RowForcing.Closed 15 s1649 :=
  checked [⟨s1642,f1642⟩,⟨s1648,f1648⟩] seg1649 valid1649

theorem f1650 : RowForcing.Closed 15 s1650 :=
  checked [⟨s1649,f1649⟩] seg1650 valid1650

theorem f1651 : RowForcing.Closed 15 s1651 :=
  checked [⟨s1650,f1650⟩] seg1651 valid1651

theorem f1652 : RowForcing.Closed 15 s1652 :=
  checked [] seg1652 valid1652

theorem f1653 : RowForcing.Closed 15 s1653 :=
  checked [⟨s1651,f1651⟩,⟨s1652,f1652⟩] seg1653 valid1653

theorem f1654 : RowForcing.Closed 15 s1654 :=
  checked [⟨s1653,f1653⟩] seg1654 valid1654

theorem f1655 : RowForcing.Closed 15 s1655 :=
  checked [⟨s1654,f1654⟩] seg1655 valid1655

theorem f1656 : RowForcing.Closed 15 s1656 :=
  checked [] seg1656 valid1656

theorem f1657 : RowForcing.Closed 15 s1657 :=
  checked [⟨s1656,f1656⟩] seg1657 valid1657

theorem f1658 : RowForcing.Closed 15 s1658 :=
  checked [⟨s1657,f1657⟩] seg1658 valid1658

theorem f1659 : RowForcing.Closed 15 s1659 :=
  checked [⟨s1658,f1658⟩] seg1659 valid1659

theorem f1660 : RowForcing.Closed 15 s1660 :=
  checked [] seg1660 valid1660

theorem f1661 : RowForcing.Closed 15 s1661 :=
  checked [⟨s1660,f1660⟩] seg1661 valid1661

theorem f1662 : RowForcing.Closed 15 s1662 :=
  checked [⟨s1659,f1659⟩,⟨s1661,f1661⟩] seg1662 valid1662

theorem f1663 : RowForcing.Closed 15 s1663 :=
  checked [⟨s1662,f1662⟩] seg1663 valid1663

theorem f1664 : RowForcing.Closed 15 s1664 :=
  checked [⟨s1663,f1663⟩] seg1664 valid1664

theorem f1665 : RowForcing.Closed 15 s1665 :=
  checked [] seg1665 valid1665

theorem f1666 : RowForcing.Closed 15 s1666 :=
  checked [⟨s1665,f1665⟩] seg1666 valid1666

theorem f1667 : RowForcing.Closed 15 s1667 :=
  checked [⟨s1666,f1666⟩] seg1667 valid1667

theorem f1668 : RowForcing.Closed 15 s1668 :=
  checked [⟨s1667,f1667⟩] seg1668 valid1668

theorem f1669 : RowForcing.Closed 15 s1669 :=
  checked [] seg1669 valid1669

theorem f1670 : RowForcing.Closed 15 s1670 :=
  checked [⟨s1669,f1669⟩] seg1670 valid1670

theorem f1671 : RowForcing.Closed 15 s1671 :=
  checked [⟨s1670,f1670⟩] seg1671 valid1671

theorem f1672 : RowForcing.Closed 15 s1672 :=
  checked [⟨s1671,f1671⟩] seg1672 valid1672

theorem f1673 : RowForcing.Closed 15 s1673 :=
  checked [] seg1673 valid1673

theorem f1674 : RowForcing.Closed 15 s1674 :=
  checked [⟨s1673,f1673⟩] seg1674 valid1674

theorem f1675 : RowForcing.Closed 15 s1675 :=
  checked [⟨s1674,f1674⟩] seg1675 valid1675

end ErdosGyarfas.Rows.K15
