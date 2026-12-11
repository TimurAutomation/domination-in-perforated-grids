module

public import FrameADDO2

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr1629 : Tree := .node 116 tr1480 tr1481
def tr1630 : Tree := .node 115 tr1629 tr2
def tr1631 : Tree := .node 93 tr1630 tr1482
def tr1632 : Tree := .node 116 tr1480 tr2
def tr1633 : Tree := .node 115 tr1632 tr2
def tr1634 : Tree := .node 93 tr1633 tr2
def tr1635 : Tree := .node 92 tr1631 tr1634
def g30 : Cert (base vs cs) := Cert.group 30 [input 30,input 435,g21] tr1635 (by decide +kernel)
def tr1644 : Tree := .node 109 tr1230 tr2
def tr1646 : Tree := .node 107 tr1644 tr1496
def tr1647 : Tree := .node 106 tr1646 tr2
def tr1648 : Tree := .node 105 tr1647 tr1497
def tr1649 : Tree := .node 107 tr1644 tr2
def tr1650 : Tree := .node 106 tr1649 tr2
def tr1651 : Tree := .node 105 tr1650 tr2
def tr1652 : Tree := .node 97 tr1648 tr1651
def g31 : Cert (base vs cs) := Cert.group 31 [input 31,input 473,g22] tr1652 (by decide +kernel)
def tr1661 : Tree := .node 106 tr1507 tr2
def tr1662 : Tree := .node 100 tr1661 tr2
def tr1663 : Tree := .node 99 tr1510 tr1662
def tr1664 : Tree := .node 98 tr1663 tr1662
def tr1665 : Tree := .node 96 tr1664 tr1512
def g32 : Cert (base vs cs) := Cert.group 32 [input 32,input 474,g23] tr1665 (by decide +kernel)
def tr1678 : Tree := .node 254 tr1230 tr2
def tr1679 : Tree := .node 253 tr1678 tr2
def tr1680 : Tree := .node 159 tr1679 tr2
def tr1681 : Tree := .node 158 tr1524 tr1680
def tr1682 : Tree := .node 133 tr1681 tr1525
def tr1683 : Tree := .node 133 tr1680 tr2
def tr1684 : Tree := .node 132 tr1682 tr1683
def g33 : Cert (base vs cs) := Cert.group 33 [input 33,input 538,g24] tr1684 (by decide +kernel)
def tr1696 : Tree := .node 278 tr1535 tr2
def tr1697 : Tree := .node 165 tr1696 tr2
def tr1698 : Tree := .node 164 tr1538 tr1697
def tr1699 : Tree := .node 135 tr1698 tr1539
def tr1700 : Tree := .node 135 tr1697 tr2
def tr1701 : Tree := .node 134 tr1699 tr1700
def g34 : Cert (base vs cs) := Cert.group 34 [input 34,input 557,g25] tr1701 (by decide +kernel)
def tr1715 : Tree := .node 100 tr1554 tr1269
def tr1716 : Tree := .node 98 tr1715 tr1269
def tr1717 : Tree := .node 95 tr1716 tr1269
def tr1718 : Tree := .node 87 tr1717 tr1269
def tr1719 : Tree := .node 86 tr1574 tr1718
def tr1720 : Tree := .node 85 tr1719 tr1718
def tr1721 : Tree := .node 36 tr1720 tr1356
def g35 : Cert (base vs cs) := Cert.group 35 [input 35,input 441,g27] tr1721 (by decide +kernel)
def g36 : Cert (base vs cs) := Cert.group 36 [input 36,g35] tr1720 (by decide +kernel)
def tr1733 : Tree := .node 175 tr2 tr0
def tr1734 : Tree := .node 173 tr2 tr1733
def tr1735 : Tree := .node 176 tr2 tr0
def tr1736 : Tree := .node 175 tr1735 tr0
def tr1737 : Tree := .node 172 tr1734 tr1736
def tr1738 : Tree := .node 172 tr1733 tr1736
def tr1739 : Tree := .node 171 tr1737 tr1738
def tr1740 : Tree := .node 172 tr1734 tr0
def tr1741 : Tree := .node 172 tr1733 tr0
def tr1742 : Tree := .node 171 tr1740 tr1741
def tr1743 : Tree := .node 136 tr1739 tr1742
def g37 : Cert (base vs cs) := Cert.group 37 [input 37,input 283,input 284,input 285] tr1743 (by decide +kernel)
def tr1754 : Tree := .node 201 tr2 tr0
def tr1755 : Tree := .node 178 tr2 tr1754
def tr1756 : Tree := .node 179 tr2 tr0
def tr1757 : Tree := .node 178 tr1756 tr0
def tr1758 : Tree := .node 174 tr1755 tr1757
def tr1759 : Tree := .node 178 tr2 tr0
def tr1760 : Tree := .node 174 tr1759 tr1757
def tr1761 : Tree := .node 173 tr1758 tr1760
def tr1762 : Tree := .node 174 tr1755 tr0
def tr1763 : Tree := .node 174 tr1759 tr0
def tr1764 : Tree := .node 173 tr1762 tr1763
def tr1765 : Tree := .node 136 tr1761 tr1764
def g38 : Cert (base vs cs) := Cert.group 38 [input 38,input 323,input 324,input 325] tr1765 (by decide +kernel)
def tr1776 : Tree := .node 180 tr2 tr0
def tr1777 : Tree := .node 177 tr2 tr1776
def tr1778 : Tree := .node 181 tr2 tr0
def tr1779 : Tree := .node 180 tr1778 tr0
def tr1780 : Tree := .node 176 tr1777 tr1779
def tr1781 : Tree := .node 176 tr1776 tr1779
def tr1782 : Tree := .node 175 tr1780 tr1781
def tr1783 : Tree := .node 176 tr1777 tr0
def tr1784 : Tree := .node 176 tr1776 tr0
def tr1785 : Tree := .node 175 tr1783 tr1784
def tr1786 : Tree := .node 137 tr1782 tr1785
def g39 : Cert (base vs cs) := Cert.group 39 [input 39,input 286,input 287,input 288] tr1786 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
