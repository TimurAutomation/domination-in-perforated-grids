module

public import FrameADDO1

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr1463 : Tree := .node 206 tr1230 tr2
def tr1466 : Tree := .node 155 tr1463 tr2
def tr1467 : Tree := .node 154 tr1466 tr2
def tr1468 : Tree := .node 90 tr1467 tr2
def tr1469 : Tree := .node 29 tr1468 tr1211
def g20 : Cert (base vs cs) := Cert.group 20 [input 20,input 301,g1] tr1469 (by decide +kernel)
def tr1480 : Tree := .node 118 tr1230 tr2
def tr1481 : Tree := .node 117 tr1480 tr2
def tr1482 : Tree := .node 115 tr1481 tr2
def tr1483 : Tree := .node 92 tr1482 tr2
def tr1484 : Tree := .node 30 tr1483 tr1389
def g21 : Cert (base vs cs) := Cert.group 21 [input 21,input 403,g14] tr1484 (by decide +kernel)
def tr1495 : Tree := .node 116 tr1230 tr2
def tr1496 : Tree := .node 109 tr1495 tr2
def tr1497 : Tree := .node 106 tr1496 tr2
def tr1498 : Tree := .node 97 tr1497 tr2
def tr1499 : Tree := .node 31 tr1498 tr1400
def g22 : Cert (base vs cs) := Cert.group 22 [input 22,input 451,g15] tr1499 (by decide +kernel)
def tr1507 : Tree := .node 107 tr1230 tr2
def tr1510 : Tree := .node 100 tr1507 tr2
def tr1511 : Tree := .node 99 tr1510 tr2
def tr1512 : Tree := .node 98 tr1511 tr2
def tr1513 : Tree := .node 32 tr1512 tr1413
def g23 : Cert (base vs cs) := Cert.group 23 [input 23,input 456,g16] tr1513 (by decide +kernel)
def tr1521 : Tree := .node 253 tr1230 tr2
def tr1524 : Tree := .node 159 tr1521 tr2
def tr1525 : Tree := .node 158 tr1524 tr2
def tr1526 : Tree := .node 132 tr1525 tr2
def tr1527 : Tree := .node 33 tr1526 tr1424
def g24 : Cert (base vs cs) := Cert.group 24 [input 24,input 496,g17] tr1527 (by decide +kernel)
def tr1535 : Tree := .node 279 tr1230 tr2
def tr1538 : Tree := .node 165 tr1535 tr2
def tr1539 : Tree := .node 164 tr1538 tr2
def tr1540 : Tree := .node 134 tr1539 tr2
def tr1541 : Tree := .node 34 tr1540 tr1437
def g25 : Cert (base vs cs) := Cert.group 25 [input 25,input 519,g18] tr1541 (by decide +kernel)
def tr1554 : Tree := .leaf 4
def tr1555 : Tree := .node 111 tr1554 tr1269
def tr1560 : Tree := .node 110 tr1555 tr1269
def tr1561 : Tree := .node 94 tr1560 tr1269
def tr1562 : Tree := .node 87 tr1561 tr1269
def tr1563 : Tree := .node 86 tr1562 tr1274
def tr1564 : Tree := .node 85 tr1563 tr1294
def g26 : Cert (base vs cs) := Cert.group 26 [input 26,input 409,g7] tr1564 (by decide +kernel)
def tr1573 : Tree := .node 98 tr1554 tr1269
def tr1574 : Tree := .node 87 tr1573 tr1269
def tr1578 : Tree := .node 86 tr1574 tr1269
def tr1579 : Tree := .node 85 tr1578 tr1269
def tr1580 : Tree := .node 36 tr1579 tr1356
def tr1581 : Tree := .node 35 tr1580 tr1357
def g27 : Cert (base vs cs) := Cert.group 27 [input 27,input 411,g13] tr1581 (by decide +kernel)
def tr1594 : Tree := .node 202 tr1230 tr2
def tr1595 : Tree := .node 200 tr1594 tr2
def tr1596 : Tree := .node 172 tr1449 tr1595
def tr1597 : Tree := .node 171 tr1596 tr2
def tr1598 : Tree := .node 89 tr1597 tr1453
def tr1599 : Tree := .node 171 tr1595 tr2
def tr1600 : Tree := .node 89 tr1599 tr2
def tr1601 : Tree := .node 88 tr1598 tr1600
def g28 : Cert (base vs cs) := Cert.group 28 [input 28,input 320,g19] tr1601 (by decide +kernel)
def tr1614 : Tree := .node 209 tr1230 tr2
def tr1615 : Tree := .node 206 tr1614 tr2
def tr1616 : Tree := .node 155 tr1615 tr2
def tr1617 : Tree := .node 154 tr1466 tr1616
def tr1618 : Tree := .node 91 tr1617 tr1467
def tr1619 : Tree := .node 91 tr1616 tr2
def tr1620 : Tree := .node 90 tr1618 tr1619
def g29 : Cert (base vs cs) := Cert.group 29 [input 29,input 343,g20] tr1620 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
