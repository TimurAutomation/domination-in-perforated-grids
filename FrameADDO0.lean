module

public import FrameADDOBase

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr2 : Tree := .leaf 1
def tr0 : Tree := .leaf 0
def tr1200 : Tree := .node 171 tr2 tr0
def tr1201 : Tree := .node 28 tr2 tr1200
def tr1202 : Tree := .node 200 tr2 tr0
def tr1203 : Tree := .node 28 tr1202 tr0
def tr1204 : Tree := .node 19 tr1201 tr1203
def g0 : Cert (base vs cs) := Cert.group 0 [input 0,input 280,input 281,input 304] tr1204 (by decide +kernel)
def tr1211 : Tree := .node 155 tr2 tr0
def tr1212 : Tree := .node 29 tr2 tr1211
def tr1213 : Tree := .node 206 tr2 tr0
def tr1214 : Tree := .node 29 tr1213 tr0
def tr1215 : Tree := .node 20 tr1212 tr1214
def g1 : Cert (base vs cs) := Cert.group 1 [input 1,input 302,input 303,input 319] tr1215 (by decide +kernel)
def tr1222 : Tree := .node 5 tr2 tr0
def tr1223 : Tree := .node 4 tr2 tr1222
def tr1224 : Tree := .node 26 tr2 tr0
def tr1225 : Tree := .node 5 tr1224 tr0
def tr1226 : Tree := .node 3 tr1223 tr1225
def g2 : Cert (base vs cs) := Cert.group 2 [input 2,input 374,input 375,input 384] tr1226 (by decide +kernel)
def tr1230 : Tree := .leaf 2
def tr1231 : Tree := .node 26 tr1230 tr2
def tr1234 : Tree := .node 6 tr1231 tr2
def tr1235 : Tree := .node 5 tr1234 tr2
def tr1236 : Tree := .node 4 tr1235 tr1222
def g3 : Cert (base vs cs) := Cert.group 3 [input 3,input 376,g2] tr1236 (by decide +kernel)
def tr1246 : Tree := .node 85 tr1230 tr2
def tr1247 : Tree := .node 26 tr1230 tr1246
def tr1248 : Tree := .node 6 tr1247 tr2
def tr1249 : Tree := .node 5 tr1248 tr2
def g4 : Cert (base vs cs) := Cert.group 4 [input 4,input 385,g3] tr1249 (by decide +kernel)
def tr1259 : Tree := .node 111 tr1230 tr2
def tr1260 : Tree := .node 26 tr1259 tr2
def tr1261 : Tree := .node 7 tr1260 tr2
def tr1262 : Tree := .node 6 tr1247 tr1261
def g5 : Cert (base vs cs) := Cert.group 5 [input 5,input 394,g4] tr1262 (by decide +kernel)
def tr1269 : Tree := .leaf 3
def tr1270 : Tree := .node 111 tr1269 tr1230
def tr1274 : Tree := .node 87 tr1270 tr1230
def tr1275 : Tree := .node 85 tr1274 tr1230
def tr1276 : Tree := .node 26 tr1275 tr1246
def tr1277 : Tree := .node 7 tr1276 tr1247
def g6 : Cert (base vs cs) := Cert.group 6 [input 6,input 396,g5] tr1277 (by decide +kernel)
def tr1293 : Tree := .node 86 tr1269 tr1274
def tr1294 : Tree := .node 86 tr1274 tr1230
def tr1295 : Tree := .node 85 tr1293 tr1294
def tr1296 : Tree := .node 87 tr1259 tr2
def tr1297 : Tree := .node 86 tr1296 tr2
def tr1298 : Tree := .node 85 tr1294 tr1297
def tr1299 : Tree := .node 26 tr1295 tr1298
def g7 : Cert (base vs cs) := Cert.group 7 [input 7,input 395,input 410,g6] tr1299 (by decide +kernel)
def tr1306 : Tree := .node 11 tr2 tr0
def tr1307 : Tree := .node 10 tr2 tr1306
def tr1308 : Tree := .node 27 tr2 tr0
def tr1309 : Tree := .node 11 tr1308 tr0
def tr1310 : Tree := .node 9 tr1307 tr1309
def g8 : Cert (base vs cs) := Cert.group 8 [input 8,input 413,input 414,input 427] tr1310 (by decide +kernel)
def tr1314 : Tree := .node 27 tr1230 tr2
def tr1317 : Tree := .node 12 tr1314 tr2
def tr1318 : Tree := .node 11 tr1317 tr2
def tr1319 : Tree := .node 10 tr1318 tr1306
def g9 : Cert (base vs cs) := Cert.group 9 [input 9,input 444,g8] tr1319 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
