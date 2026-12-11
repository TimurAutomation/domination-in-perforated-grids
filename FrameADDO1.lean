module

public import FrameADDO0

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr1329 : Tree := .node 36 tr1230 tr2
def tr1330 : Tree := .node 27 tr1230 tr1329
def tr1331 : Tree := .node 12 tr1330 tr2
def tr1332 : Tree := .node 11 tr1331 tr2
def g10 : Cert (base vs cs) := Cert.group 10 [input 10,input 443,g9] tr1332 (by decide +kernel)
def tr1341 : Tree := .node 87 tr1230 tr2
def tr1342 : Tree := .node 27 tr1341 tr2
def tr1343 : Tree := .node 13 tr1342 tr2
def tr1344 : Tree := .node 12 tr1330 tr1343
def g11 : Cert (base vs cs) := Cert.group 11 [input 11,input 412,g10] tr1344 (by decide +kernel)
def tr1355 : Tree := .node 98 tr1269 tr1230
def tr1356 : Tree := .node 87 tr1355 tr1230
def tr1357 : Tree := .node 36 tr1356 tr1230
def tr1358 : Tree := .node 27 tr1357 tr1329
def tr1359 : Tree := .node 13 tr1358 tr1330
def g12 : Cert (base vs cs) := Cert.group 12 [input 12,input 442,g11] tr1359 (by decide +kernel)
def tr1376 : Tree := .node 36 tr1269 tr1356
def tr1377 : Tree := .node 35 tr1376 tr1357
def tr1378 : Tree := .node 98 tr1230 tr2
def tr1379 : Tree := .node 87 tr1378 tr2
def tr1380 : Tree := .node 36 tr1356 tr1379
def tr1381 : Tree := .node 35 tr1380 tr1329
def tr1382 : Tree := .node 27 tr1377 tr1381
def g13 : Cert (base vs cs) := Cert.group 13 [input 13,input 425,input 426,g12] tr1382 (by decide +kernel)
def tr1389 : Tree := .node 118 tr2 tr0
def tr1390 : Tree := .node 30 tr2 tr1389
def tr1391 : Tree := .node 115 tr2 tr0
def tr1392 : Tree := .node 30 tr1391 tr0
def tr1393 : Tree := .node 21 tr1390 tr1392
def g14 : Cert (base vs cs) := Cert.group 14 [input 14,input 420,input 433,input 434] tr1393 (by decide +kernel)
def tr1400 : Tree := .node 109 tr2 tr0
def tr1401 : Tree := .node 31 tr2 tr1400
def tr1402 : Tree := .node 106 tr2 tr0
def tr1403 : Tree := .node 31 tr1402 tr0
def tr1404 : Tree := .node 22 tr1401 tr1403
def g15 : Cert (base vs cs) := Cert.group 15 [input 15,input 462,input 471,input 472] tr1404 (by decide +kernel)
def tr1413 : Tree := .node 100 tr2 tr0
def tr1414 : Tree := .node 32 tr2 tr1413
def tr1415 : Tree := .node 107 tr2 tr0
def tr1416 : Tree := .node 32 tr1415 tr0
def tr1417 : Tree := .node 23 tr1414 tr1416
def g16 : Cert (base vs cs) := Cert.group 16 [input 16,input 465,input 475,input 476] tr1417 (by decide +kernel)
def tr1424 : Tree := .node 159 tr2 tr0
def tr1425 : Tree := .node 33 tr2 tr1424
def tr1426 : Tree := .node 253 tr2 tr0
def tr1427 : Tree := .node 33 tr1426 tr0
def tr1428 : Tree := .node 24 tr1425 tr1427
def g17 : Cert (base vs cs) := Cert.group 17 [input 17,input 520,input 536,input 537] tr1428 (by decide +kernel)
def tr1437 : Tree := .node 165 tr2 tr0
def tr1438 : Tree := .node 34 tr2 tr1437
def tr1439 : Tree := .node 279 tr2 tr0
def tr1440 : Tree := .node 34 tr1439 tr0
def tr1441 : Tree := .node 25 tr1438 tr1440
def g18 : Cert (base vs cs) := Cert.group 18 [input 18,input 535,input 558,input 559] tr1441 (by decide +kernel)
def tr1449 : Tree := .node 200 tr1230 tr2
def tr1452 : Tree := .node 172 tr1449 tr2
def tr1453 : Tree := .node 171 tr1452 tr2
def tr1454 : Tree := .node 88 tr1453 tr2
def tr1455 : Tree := .node 28 tr1454 tr1200
def g19 : Cert (base vs cs) := Cert.group 19 [input 19,input 282,g0] tr1455 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
