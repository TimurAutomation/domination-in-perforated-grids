import FrameRelaxedBatch2
namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum120_0 : Cert (base vs cs) := Cert.plusRel relZero (input 120) M11FrameADDI.tr123 M11FrameADDI.rrel8892
def relSum120_1 : Cert (base vs cs) := Cert.plusRel relSum120_0 (input 717) M11FrameADDI.tr5573 M11FrameADDI.rrel8893
def relSum120_2 : Cert (base vs cs) := Cert.plusRel relSum120_1 (g119) M11FrameADDI.tr5580 M11FrameADDI.rrel8920
def g120 : Cert (base vs cs) := Cert.minRel 120 relSum120_2 M11FrameADDI.tr5571 M11FrameADDI.tr5579 M11FrameADDI.tr5584 (by rfl) M11FrameADDI.rrel8935
def relSum121_0 : Cert (base vs cs) := Cert.plusRel relZero (input 121) M11FrameADDI.tr124 M11FrameADDI.rrel8936
def relSum121_1 : Cert (base vs cs) := Cert.plusRel relSum121_0 (g120) M11FrameADDI.tr5590 M11FrameADDI.rrel8948
def g121 : Cert (base vs cs) := Cert.minRel 121 relSum121_1 M11FrameADDI.tr5583 M11FrameADDI.tr5589 M11FrameADDI.tr5594 (by rfl) M11FrameADDI.rrel8959
def relSum122_0 : Cert (base vs cs) := Cert.plusRel relZero (input 122) M11FrameADDI.tr125 M11FrameADDI.rrel8960
def relSum122_1 : Cert (base vs cs) := Cert.plusRel relSum122_0 (input 360) M11FrameADDI.tr5595 M11FrameADDI.rrel8964
def relSum122_2 : Cert (base vs cs) := Cert.plusRel relSum122_1 (input 369) M11FrameADDI.tr5600 M11FrameADDI.rrel8972
def relSum122_3 : Cert (base vs cs) := Cert.plusRel relSum122_2 (input 677) M11FrameADDI.tr5602 M11FrameADDI.rrel8979
def relSum122_4 : Cert (base vs cs) := Cert.plusRel relSum122_3 (input 688) M11FrameADDI.tr5604 M11FrameADDI.rrel8983
def relSum122_5 : Cert (base vs cs) := Cert.plusRel relSum122_4 (input 690) M11FrameADDI.tr5607 M11FrameADDI.rrel8987
def relSum122_6 : Cert (base vs cs) := Cert.plusRel relSum122_5 (g121) M11FrameADDI.tr5619 M11FrameADDI.rrel9008
def g122 : Cert (base vs cs) := Cert.minRel 122 relSum122_6 M11FrameADDI.tr5615 M11FrameADDI.tr5618 M11FrameADDI.tr5626 (by rfl) M11FrameADDI.rrel9022
def relSum123_0 : Cert (base vs cs) := Cert.plusRel relZero (input 123) M11FrameADDI.tr126 M11FrameADDI.rrel9023
def relSum123_1 : Cert (base vs cs) := Cert.plusRel relSum123_0 (input 674) M11FrameADDI.tr5627 M11FrameADDI.rrel9024
def relSum123_2 : Cert (base vs cs) := Cert.plusRel relSum123_1 (input 675) M11FrameADDI.tr5628 M11FrameADDI.rrel9025
def relSum123_3 : Cert (base vs cs) := Cert.plusRel relSum123_2 (g50) M11FrameADDI.tr5634 M11FrameADDI.rrel9037
def relSum123_4 : Cert (base vs cs) := Cert.plusRel relSum123_3 (g122) M11FrameADDI.tr5657 M11FrameADDI.rrel9066
def g123 : Cert (base vs cs) := Cert.minRel 123 relSum123_4 M11FrameADDI.tr5647 M11FrameADDI.tr5656 M11FrameADDI.tr5665 (by rfl) M11FrameADDI.rrel9092
def relSum124_0 : Cert (base vs cs) := Cert.plusRel relZero (input 124) M11FrameADDI.tr127 M11FrameADDI.rrel9093
def relSum124_1 : Cert (base vs cs) := Cert.plusRel relSum124_0 (g123) M11FrameADDI.tr5671 M11FrameADDI.rrel9112
def g124 : Cert (base vs cs) := Cert.minRel 124 relSum124_1 M11FrameADDI.tr5664 M11FrameADDI.tr5670 M11FrameADDI.tr5674 (by rfl) M11FrameADDI.rrel9130
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum125_0 : Cert (base vs cs) := Cert.plusRel relZero (input 125) M11FrameADDI.tr128 M11FrameADDI.rrel9131
def relSum125_1 : Cert (base vs cs) := Cert.plusRel relSum125_0 (input 676) M11FrameADDI.tr5676 M11FrameADDI.rrel9133
def relSum125_2 : Cert (base vs cs) := Cert.plusRel relSum125_1 (g51) M11FrameADDI.tr5679 M11FrameADDI.rrel9142
def relSum125_3 : Cert (base vs cs) := Cert.plusRel relSum125_2 (g124) M11FrameADDI.tr5704 M11FrameADDI.rrel9178
def g125 : Cert (base vs cs) := Cert.minRel 125 relSum125_3 M11FrameADDI.tr5699 M11FrameADDI.tr5703 M11FrameADDI.tr5711 (by rfl) M11FrameADDI.rrel9209
def relSum126_0 : Cert (base vs cs) := Cert.plusRel relZero (input 126) M11FrameADDI.tr129 M11FrameADDI.rrel9210
def relSum126_1 : Cert (base vs cs) := Cert.plusRel relSum126_0 (input 678) M11FrameADDI.tr5712 M11FrameADDI.rrel9211
def relSum126_2 : Cert (base vs cs) := Cert.plusRel relSum126_1 (g125) M11FrameADDI.tr5718 M11FrameADDI.rrel9238
def g126 : Cert (base vs cs) := Cert.minRel 126 relSum126_2 M11FrameADDI.tr5710 M11FrameADDI.tr5717 M11FrameADDI.tr5725 (by rfl) M11FrameADDI.rrel9256
def relSum127_0 : Cert (base vs cs) := Cert.plusRel relZero (input 127) M11FrameADDI.tr130 M11FrameADDI.rrel9257
def relSum127_1 : Cert (base vs cs) := Cert.plusRel relSum127_0 (g126) M11FrameADDI.tr5731 M11FrameADDI.rrel9273
def g127 : Cert (base vs cs) := Cert.minRel 127 relSum127_1 M11FrameADDI.tr5724 M11FrameADDI.tr5730 M11FrameADDI.tr5737 (by rfl) M11FrameADDI.rrel9286
def relSum128_0 : Cert (base vs cs) := Cert.plusRel relZero (input 128) M11FrameADDI.tr131 M11FrameADDI.rrel9287
def relSum128_1 : Cert (base vs cs) := Cert.plusRel relSum128_0 (input 324) M11FrameADDI.tr5738 M11FrameADDI.rrel9290
def relSum128_2 : Cert (base vs cs) := Cert.plusRel relSum128_1 (input 345) M11FrameADDI.tr5742 M11FrameADDI.rrel9296
def relSum128_3 : Cert (base vs cs) := Cert.plusRel relSum128_2 (input 631) M11FrameADDI.tr5744 M11FrameADDI.rrel9302
def relSum128_4 : Cert (base vs cs) := Cert.plusRel relSum128_3 (input 655) M11FrameADDI.tr5746 M11FrameADDI.rrel9306
def relSum128_5 : Cert (base vs cs) := Cert.plusRel relSum128_4 (input 657) M11FrameADDI.tr5749 M11FrameADDI.rrel9310
def relSum128_6 : Cert (base vs cs) := Cert.plusRel relSum128_5 (g127) M11FrameADDI.tr5760 M11FrameADDI.rrel9335
def g128 : Cert (base vs cs) := Cert.minRel 128 relSum128_6 M11FrameADDI.tr5757 M11FrameADDI.tr5759 M11FrameADDI.tr5763 (by rfl) M11FrameADDI.rrel9350
def relSum129_0 : Cert (base vs cs) := Cert.plusRel relZero (input 129) M11FrameADDI.tr132 M11FrameADDI.rrel9351
def relSum129_1 : Cert (base vs cs) := Cert.plusRel relSum129_0 (input 323) M11FrameADDI.tr5764 M11FrameADDI.rrel9354
def relSum129_2 : Cert (base vs cs) := Cert.plusRel relSum129_1 (input 629) M11FrameADDI.tr5766 M11FrameADDI.rrel9357
def relSum129_3 : Cert (base vs cs) := Cert.plusRel relSum129_2 (g128) M11FrameADDI.tr5779 M11FrameADDI.rrel9381
def g129 : Cert (base vs cs) := Cert.minRel 129 relSum129_3 M11FrameADDI.tr5773 M11FrameADDI.tr5778 M11FrameADDI.tr5785 (by rfl) M11FrameADDI.rrel9397
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum130_0 : Cert (base vs cs) := Cert.plusRel relZero (input 130) M11FrameADDI.tr133 M11FrameADDI.rrel9398
def relSum130_1 : Cert (base vs cs) := Cert.plusRel relSum130_0 (input 325) M11FrameADDI.tr5786 M11FrameADDI.rrel9401
def relSum130_2 : Cert (base vs cs) := Cert.plusRel relSum130_1 (input 628) M11FrameADDI.tr5787 M11FrameADDI.rrel9403
def relSum130_3 : Cert (base vs cs) := Cert.plusRel relSum130_2 (input 630) M11FrameADDI.tr5790 M11FrameADDI.rrel9407
def relSum130_4 : Cert (base vs cs) := Cert.plusRel relSum130_3 (g129) M11FrameADDI.tr5805 M11FrameADDI.rrel9429
def g130 : Cert (base vs cs) := Cert.minRel 130 relSum130_4 M11FrameADDI.tr5799 M11FrameADDI.tr5804 M11FrameADDI.tr5818 (by rfl) M11FrameADDI.rrel9448
def relSum131_0 : Cert (base vs cs) := Cert.plusRel relZero (input 131) M11FrameADDI.tr134 M11FrameADDI.rrel9449
def relSum131_1 : Cert (base vs cs) := Cert.plusRel relSum131_0 (input 633) M11FrameADDI.tr5819 M11FrameADDI.rrel9450
def relSum131_2 : Cert (base vs cs) := Cert.plusRel relSum131_1 (g130) M11FrameADDI.tr5822 M11FrameADDI.rrel9467
def g131 : Cert (base vs cs) := Cert.minRel 131 relSum131_2 M11FrameADDI.tr5816 M11FrameADDI.tr5821 M11FrameADDI.tr5831 (by rfl) M11FrameADDI.rrel9483
def relSum132_0 : Cert (base vs cs) := Cert.plusRel relZero (input 132) M11FrameADDI.tr135 M11FrameADDI.rrel9484
def relSum132_1 : Cert (base vs cs) := Cert.plusRel relSum132_0 (input 488) M11FrameADDI.tr5832 M11FrameADDI.rrel9488
def relSum132_2 : Cert (base vs cs) := Cert.plusRel relSum132_1 (input 494) M11FrameADDI.tr5837 M11FrameADDI.rrel9496
def relSum132_3 : Cert (base vs cs) := Cert.plusRel relSum132_2 (input 495) M11FrameADDI.tr5845 M11FrameADDI.rrel9518
def relSum132_4 : Cert (base vs cs) := Cert.plusRel relSum132_3 (input 853) M11FrameADDI.tr5847 M11FrameADDI.rrel9529
def relSum132_5 : Cert (base vs cs) := Cert.plusRel relSum132_4 (input 860) M11FrameADDI.tr5849 M11FrameADDI.rrel9533
def relSum132_6 : Cert (base vs cs) := Cert.plusRel relSum132_5 (input 862) M11FrameADDI.tr5853 M11FrameADDI.rrel9538
def relSum132_7 : Cert (base vs cs) := Cert.plusRel relSum132_6 (g33) M11FrameADDI.tr5890 M11FrameADDI.rrel9581
def g132 : Cert (base vs cs) := Cert.minRel 132 relSum132_7 M11FrameADDI.tr5880 M11FrameADDI.tr5889 M11FrameADDI.tr5907 (by rfl) M11FrameADDI.rrel9618
def relSum133_0 : Cert (base vs cs) := Cert.plusRel relZero (input 133) M11FrameADDI.tr136 M11FrameADDI.rrel9619
def relSum133_1 : Cert (base vs cs) := Cert.plusRel relSum133_0 (input 518) M11FrameADDI.tr5908 M11FrameADDI.rrel9622
def relSum133_2 : Cert (base vs cs) := Cert.plusRel relSum133_1 (input 519) M11FrameADDI.tr5913 M11FrameADDI.rrel9631
def relSum133_3 : Cert (base vs cs) := Cert.plusRel relSum133_2 (input 864) M11FrameADDI.tr5914 M11FrameADDI.rrel9637
def relSum133_4 : Cert (base vs cs) := Cert.plusRel relSum133_3 (input 900) M11FrameADDI.tr5917 M11FrameADDI.rrel9641
def relSum133_5 : Cert (base vs cs) := Cert.plusRel relSum133_4 (input 901) M11FrameADDI.tr5920 M11FrameADDI.rrel9645
def relSum133_6 : Cert (base vs cs) := Cert.plusRel relSum133_5 (g132) M11FrameADDI.tr5978 M11FrameADDI.rrel9745
def g133 : Cert (base vs cs) := Cert.minRel 133 relSum133_6 M11FrameADDI.tr5966 M11FrameADDI.tr5977 M11FrameADDI.tr6018 (by rfl) M11FrameADDI.rrel9798
def relSum134_0 : Cert (base vs cs) := Cert.plusRel relZero (input 134) M11FrameADDI.tr137 M11FrameADDI.rrel9799
def relSum134_1 : Cert (base vs cs) := Cert.plusRel relSum134_0 (input 491) M11FrameADDI.tr6019 M11FrameADDI.rrel9803
def relSum134_2 : Cert (base vs cs) := Cert.plusRel relSum134_1 (input 514) M11FrameADDI.tr6024 M11FrameADDI.rrel9811
def relSum134_3 : Cert (base vs cs) := Cert.plusRel relSum134_2 (input 515) M11FrameADDI.tr6033 M11FrameADDI.rrel9827
def relSum134_4 : Cert (base vs cs) := Cert.plusRel relSum134_3 (input 858) M11FrameADDI.tr6035 M11FrameADDI.rrel9838
def relSum134_5 : Cert (base vs cs) := Cert.plusRel relSum134_4 (input 895) M11FrameADDI.tr6038 M11FrameADDI.rrel9842
def relSum134_6 : Cert (base vs cs) := Cert.plusRel relSum134_5 (input 897) M11FrameADDI.tr6041 M11FrameADDI.rrel9848
def relSum134_7 : Cert (base vs cs) := Cert.plusRel relSum134_6 (g34) M11FrameADDI.tr6075 M11FrameADDI.rrel9900
def g134 : Cert (base vs cs) := Cert.minRel 134 relSum134_7 M11FrameADDI.tr6065 M11FrameADDI.tr6074 M11FrameADDI.tr6095 (by rfl) M11FrameADDI.rrel9942
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum135_0 : Cert (base vs cs) := Cert.plusRel relZero (input 135) M11FrameADDI.tr138 M11FrameADDI.rrel9943
def relSum135_1 : Cert (base vs cs) := Cert.plusRel relSum135_0 (input 530) M11FrameADDI.tr6096 M11FrameADDI.rrel9946
def relSum135_2 : Cert (base vs cs) := Cert.plusRel relSum135_1 (input 531) M11FrameADDI.tr6101 M11FrameADDI.rrel9954
def relSum135_3 : Cert (base vs cs) := Cert.plusRel relSum135_2 (input 896) M11FrameADDI.tr6102 M11FrameADDI.rrel9960
def relSum135_4 : Cert (base vs cs) := Cert.plusRel relSum135_3 (input 918) M11FrameADDI.tr6105 M11FrameADDI.rrel9964
def relSum135_5 : Cert (base vs cs) := Cert.plusRel relSum135_4 (input 920) M11FrameADDI.tr6108 M11FrameADDI.rrel9968
def relSum135_6 : Cert (base vs cs) := Cert.plusRel relSum135_5 (g134) M11FrameADDI.tr6176 M11FrameADDI.rrel10075
def g135 : Cert (base vs cs) := Cert.minRel 135 relSum135_6 M11FrameADDI.tr6163 M11FrameADDI.tr6175 M11FrameADDI.tr6227 (by rfl) M11FrameADDI.rrel10138
def relSum136_0 : Cert (base vs cs) := Cert.plusRel relZero (input 136) M11FrameADDI.tr139 M11FrameADDI.rrel10139
def relSum136_1 : Cert (base vs cs) := Cert.plusRel relSum136_0 (input 304) M11FrameADDI.tr6228 M11FrameADDI.rrel10142
def relSum136_2 : Cert (base vs cs) := Cert.plusRel relSum136_1 (input 305) M11FrameADDI.tr6233 M11FrameADDI.rrel10151
def relSum136_3 : Cert (base vs cs) := Cert.plusRel relSum136_2 (input 566) M11FrameADDI.tr6234 M11FrameADDI.rrel10157
def relSum136_4 : Cert (base vs cs) := Cert.plusRel relSum136_3 (input 600) M11FrameADDI.tr6237 M11FrameADDI.rrel10161
def relSum136_5 : Cert (base vs cs) := Cert.plusRel relSum136_4 (input 601) M11FrameADDI.tr6240 M11FrameADDI.rrel10164
def tr20263 : Tree := .node 178 M11FrameADDI.tr1 M11FrameADDI.tr6288
def tr20264 : Tree := .node 177 tr20263 M11FrameADDI.tr2452
def tr20265 : Tree := .node 176 tr20264 M11FrameADDI.tr6286
def tr20266 : Tree := .node 175 tr20265 M11FrameADDI.tr6291
def tr20267 : Tree := .node 177 M11FrameADDI.tr6229 M11FrameADDI.tr447
def tr20268 : Tree := .node 176 tr20267 M11FrameADDI.tr6293
def tr20269 : Tree := .node 175 tr20268 M11FrameADDI.tr6282
def tr20270 : Tree := .node 174 tr20266 tr20269
def tr20271 : Tree := .node 177 M11FrameADDI.tr6229 M11FrameADDI.tr2454
def tr20272 : Tree := .node 176 tr20271 M11FrameADDI.tr6297
def tr20273 : Tree := .node 175 tr20272 M11FrameADDI.tr6279
def tr20274 : Tree := .node 174 tr20273 tr20269
def tr20275 : Tree := .node 173 tr20270 tr20274
def tr20276 : Tree := .node 136 tr20275 M11FrameADDI.tr6312
theorem rrel5 : Rel false M11FrameADDI.tr382 M11FrameADDI.tr370 M11FrameADDI.tr6288 := relLeft false 179 M11FrameADDI.tr1 M11FrameADDI.tr0 M11FrameADDI.tr370 M11FrameADDI.tr1 M11FrameADDI.tr370 M11FrameADDI.rrel1355 M11FrameADDI.rrel1356
theorem rrel6 : Rel false M11FrameADDI.tr6229 M11FrameADDI.tr2452 tr20263 := relBoth false 178 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.tr2 M11FrameADDI.tr370 M11FrameADDI.tr1 M11FrameADDI.tr6288 M11FrameADDI.rrel25 rrel5
theorem rrel7 : Rel false M11FrameADDI.tr6230 M11FrameADDI.tr2452 tr20264 := relLeft false 177 M11FrameADDI.tr6229 M11FrameADDI.tr0 M11FrameADDI.tr2452 tr20263 M11FrameADDI.tr2452 rrel6 M11FrameADDI.rrel10234
theorem rrel8 : Rel false M11FrameADDI.tr6231 M11FrameADDI.tr2452 tr20265 := relLeft false 176 M11FrameADDI.tr6230 M11FrameADDI.tr379 M11FrameADDI.tr2452 tr20264 M11FrameADDI.tr6286 rrel7 M11FrameADDI.rrel10235
theorem rrel9 : Rel false M11FrameADDI.tr2452 M11FrameADDI.tr6232 tr20266 := relComm false M11FrameADDI.tr6232 M11FrameADDI.tr2452 tr20266 (relLeft false 175 M11FrameADDI.tr6231 M11FrameADDI.tr384 M11FrameADDI.tr2452 tr20265 M11FrameADDI.tr6291 rrel8 M11FrameADDI.rrel10240)
theorem rrel10 : Rel false M11FrameADDI.tr6229 M11FrameADDI.tr447 M11FrameADDI.tr6229 := relBoth false 178 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.tr382 M11FrameADDI.tr0 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.rrel1363 M11FrameADDI.rrel1365
theorem rrel11 : Rel false M11FrameADDI.tr6230 M11FrameADDI.tr447 tr20267 := relLeft false 177 M11FrameADDI.tr6229 M11FrameADDI.tr0 M11FrameADDI.tr447 M11FrameADDI.tr6229 M11FrameADDI.tr447 rrel10 M11FrameADDI.rrel1366
theorem rrel12 : Rel false M11FrameADDI.tr6231 M11FrameADDI.tr447 tr20268 := relLeft false 176 M11FrameADDI.tr6230 M11FrameADDI.tr379 M11FrameADDI.tr447 tr20267 M11FrameADDI.tr6293 rrel11 M11FrameADDI.rrel10242
theorem rrel13 : Rel false M11FrameADDI.tr447 M11FrameADDI.tr6232 tr20269 := relComm false M11FrameADDI.tr6232 M11FrameADDI.tr447 tr20269 (relLeft false 175 M11FrameADDI.tr6231 M11FrameADDI.tr384 M11FrameADDI.tr447 tr20268 M11FrameADDI.tr6282 rrel12 M11FrameADDI.rrel10229)
theorem rrel14 : Rel false M11FrameADDI.tr2453 M11FrameADDI.tr6232 tr20270 := relLeft false 174 M11FrameADDI.tr2452 M11FrameADDI.tr447 M11FrameADDI.tr6232 tr20266 tr20269 rrel9 rrel13
theorem rrel15 : Rel false M11FrameADDI.tr6229 M11FrameADDI.tr2454 M11FrameADDI.tr6229 := relBoth false 178 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.tr2 M11FrameADDI.tr0 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.rrel25 M11FrameADDI.rrel1365
theorem rrel16 : Rel false M11FrameADDI.tr6230 M11FrameADDI.tr2454 tr20271 := relLeft false 177 M11FrameADDI.tr6229 M11FrameADDI.tr0 M11FrameADDI.tr2454 M11FrameADDI.tr6229 M11FrameADDI.tr2454 rrel15 M11FrameADDI.rrel10222
theorem rrel17 : Rel false M11FrameADDI.tr6231 M11FrameADDI.tr2454 tr20272 := relLeft false 176 M11FrameADDI.tr6230 M11FrameADDI.tr379 M11FrameADDI.tr2454 tr20271 M11FrameADDI.tr6297 rrel16 M11FrameADDI.rrel10248
theorem rrel18 : Rel false M11FrameADDI.tr2454 M11FrameADDI.tr6232 tr20273 := relComm false M11FrameADDI.tr6232 M11FrameADDI.tr2454 tr20273 (relLeft false 175 M11FrameADDI.tr6231 M11FrameADDI.tr384 M11FrameADDI.tr2454 tr20272 M11FrameADDI.tr6279 rrel17 M11FrameADDI.rrel10224)
theorem rrel19 : Rel false M11FrameADDI.tr2455 M11FrameADDI.tr6232 tr20274 := relLeft false 174 M11FrameADDI.tr2454 M11FrameADDI.tr447 M11FrameADDI.tr6232 tr20273 tr20269 rrel18 rrel13
theorem rrel20 : Rel false M11FrameADDI.tr6232 M11FrameADDI.tr2456 tr20275 := relComm false M11FrameADDI.tr2456 M11FrameADDI.tr6232 tr20275 (relLeft false 173 M11FrameADDI.tr2453 M11FrameADDI.tr2455 M11FrameADDI.tr6232 tr20270 tr20274 rrel14 rrel19)
theorem rrel21 : Rel false M11FrameADDI.tr6240 M11FrameADDI.tr2460 tr20276 := relBoth false 136 M11FrameADDI.tr6232 M11FrameADDI.tr6239 M11FrameADDI.tr2456 M11FrameADDI.tr2459 tr20275 M11FrameADDI.tr6312 rrel20 M11FrameADDI.rrel10280
def relSum136_6 : Cert (base vs cs) := Cert.plusRel relSum136_5 (g38) tr20276 rrel21
def tr20277 : Tree := .node 178 M11FrameADDI.tr1830 M11FrameADDI.tr6288
def tr20278 : Tree := .node 177 tr20277 M11FrameADDI.tr2452
def tr20279 : Tree := .node 176 tr20278 M11FrameADDI.tr6337
def tr20280 : Tree := .node 175 tr20279 M11FrameADDI.tr6291
def tr20281 : Tree := .node 178 M11FrameADDI.tr2 M11FrameADDI.tr382
def tr20282 : Tree := .node 177 tr20281 M11FrameADDI.tr447
def tr20283 : Tree := .node 176 tr20282 M11FrameADDI.tr6340
def tr20284 : Tree := .node 175 tr20283 M11FrameADDI.tr6282
def tr20285 : Tree := .node 174 tr20280 tr20284
def tr20286 : Tree := .node 178 M11FrameADDI.tr1830 M11FrameADDI.tr382
def tr20287 : Tree := .node 177 tr20286 M11FrameADDI.tr2454
def tr20288 : Tree := .node 176 tr20287 M11FrameADDI.tr6345
def tr20289 : Tree := .node 175 tr20288 M11FrameADDI.tr6279
def tr20290 : Tree := .node 174 tr20289 tr20284
def tr20291 : Tree := .node 173 tr20285 tr20290
theorem rrel22 : Rel true tr20263 M11FrameADDI.tr6254 tr20277 := relBoth true 178 M11FrameADDI.tr1 M11FrameADDI.tr6288 M11FrameADDI.tr1830 M11FrameADDI.tr1 M11FrameADDI.tr1830 M11FrameADDI.tr6288 M11FrameADDI.rrel145 M11FrameADDI.rrel10323
theorem rrel23 : Rel true tr20264 M11FrameADDI.tr6255 tr20278 := relBoth true 177 tr20263 M11FrameADDI.tr2452 M11FrameADDI.tr6254 M11FrameADDI.tr1 tr20277 M11FrameADDI.tr2452 rrel22 M11FrameADDI.rrel10320
theorem rrel24 : Rel true tr20265 M11FrameADDI.tr6255 tr20279 := relLeft true 176 tr20264 M11FrameADDI.tr6286 M11FrameADDI.tr6255 tr20278 M11FrameADDI.tr6337 rrel23 M11FrameADDI.rrel10321
theorem rrel25 : Rel true tr20266 M11FrameADDI.tr6256 tr20280 := relBoth true 175 tr20265 M11FrameADDI.tr6291 M11FrameADDI.tr6255 M11FrameADDI.tr1 tr20279 M11FrameADDI.tr6291 rrel24 M11FrameADDI.rrel10326
theorem rrel26 : Rel true M11FrameADDI.tr6229 M11FrameADDI.tr2449 tr20281 := relBoth true 178 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.tr2 M11FrameADDI.tr1 M11FrameADDI.tr2 M11FrameADDI.tr382 M11FrameADDI.rrel32 M11FrameADDI.rrel1391
theorem rrel27 : Rel true tr20267 M11FrameADDI.tr6238 tr20282 := relBoth true 177 M11FrameADDI.tr6229 M11FrameADDI.tr447 M11FrameADDI.tr2449 M11FrameADDI.tr1 tr20281 M11FrameADDI.tr447 rrel26 M11FrameADDI.rrel1392
theorem rrel28 : Rel true tr20268 M11FrameADDI.tr6238 tr20283 := relLeft true 176 tr20267 M11FrameADDI.tr6293 M11FrameADDI.tr6238 tr20282 M11FrameADDI.tr6340 rrel27 M11FrameADDI.rrel10330
theorem rrel29 : Rel true tr20269 M11FrameADDI.tr6239 tr20284 := relBoth true 175 tr20268 M11FrameADDI.tr6282 M11FrameADDI.tr6238 M11FrameADDI.tr1 tr20283 M11FrameADDI.tr6282 rrel28 M11FrameADDI.rrel10313
theorem rrel30 : Rel true tr20270 M11FrameADDI.tr6312 tr20285 := relBoth true 174 tr20266 tr20269 M11FrameADDI.tr6256 M11FrameADDI.tr6239 tr20280 tr20284 rrel25 rrel29
theorem rrel31 : Rel true M11FrameADDI.tr6229 M11FrameADDI.tr6254 tr20286 := relBoth true 178 M11FrameADDI.tr1 M11FrameADDI.tr382 M11FrameADDI.tr1830 M11FrameADDI.tr1 M11FrameADDI.tr1830 M11FrameADDI.tr382 M11FrameADDI.rrel145 M11FrameADDI.rrel1391
theorem rrel32 : Rel true tr20271 M11FrameADDI.tr6255 tr20287 := relBoth true 177 M11FrameADDI.tr6229 M11FrameADDI.tr2454 M11FrameADDI.tr6254 M11FrameADDI.tr1 tr20286 M11FrameADDI.tr2454 rrel31 M11FrameADDI.rrel10308
theorem rrel33 : Rel true tr20272 M11FrameADDI.tr6255 tr20288 := relLeft true 176 tr20271 M11FrameADDI.tr6297 M11FrameADDI.tr6255 tr20287 M11FrameADDI.tr6345 rrel32 M11FrameADDI.rrel10335
theorem rrel34 : Rel true tr20273 M11FrameADDI.tr6256 tr20289 := relBoth true 175 tr20272 M11FrameADDI.tr6279 M11FrameADDI.tr6255 M11FrameADDI.tr1 tr20288 M11FrameADDI.tr6279 rrel33 M11FrameADDI.rrel10310
theorem rrel35 : Rel true tr20274 M11FrameADDI.tr6312 tr20290 := relBoth true 174 tr20273 tr20269 M11FrameADDI.tr6256 M11FrameADDI.tr6239 tr20289 tr20284 rrel34 rrel29
theorem rrel36 : Rel true tr20275 M11FrameADDI.tr6312 tr20291 := relLeft true 173 tr20270 tr20274 M11FrameADDI.tr6312 tr20285 tr20290 rrel30 rrel35
def g136 : Cert (base vs cs) := Cert.minRel 136 relSum136_6 tr20275 M11FrameADDI.tr6312 tr20291 (by rfl) rrel36
def relSum137_0 : Cert (base vs cs) := Cert.plusRel relZero (input 137) M11FrameADDI.tr140 M11FrameADDI.rrel10346
def relSum137_1 : Cert (base vs cs) := Cert.plusRel relSum137_0 (input 306) M11FrameADDI.tr6356 M11FrameADDI.rrel10349
def relSum137_2 : Cert (base vs cs) := Cert.plusRel relSum137_1 (input 307) M11FrameADDI.tr6361 M11FrameADDI.rrel10358
def relSum137_3 : Cert (base vs cs) := Cert.plusRel relSum137_2 (input 571) M11FrameADDI.tr6362 M11FrameADDI.rrel10364
def relSum137_4 : Cert (base vs cs) := Cert.plusRel relSum137_3 (input 603) M11FrameADDI.tr6365 M11FrameADDI.rrel10368
def relSum137_5 : Cert (base vs cs) := Cert.plusRel relSum137_4 (input 604) M11FrameADDI.tr6368 M11FrameADDI.rrel10371
def relSum137_6 : Cert (base vs cs) := Cert.plusRel relSum137_5 (g39) M11FrameADDI.tr6387 M11FrameADDI.rrel10402
def relSum137_7 : Cert (base vs cs) := Cert.plusRel relSum137_6 (g131) M11FrameADDI.tr6467 M11FrameADDI.rrel10515
def g137 : Cert (base vs cs) := Cert.minRel 137 relSum137_7 M11FrameADDI.tr6446 M11FrameADDI.tr6466 M11FrameADDI.tr6511 (by rfl) M11FrameADDI.rrel10591
def relSum138_0 : Cert (base vs cs) := Cert.plusRel relZero (input 138) M11FrameADDI.tr141 M11FrameADDI.rrel10592
def relSum138_1 : Cert (base vs cs) := Cert.plusRel relSum138_0 (input 308) M11FrameADDI.tr6512 M11FrameADDI.rrel10595
def relSum138_2 : Cert (base vs cs) := Cert.plusRel relSum138_1 (input 309) M11FrameADDI.tr6517 M11FrameADDI.rrel10604
def relSum138_3 : Cert (base vs cs) := Cert.plusRel relSum138_2 (input 576) M11FrameADDI.tr6518 M11FrameADDI.rrel10610
def relSum138_4 : Cert (base vs cs) := Cert.plusRel relSum138_3 (input 606) M11FrameADDI.tr6521 M11FrameADDI.rrel10614
def relSum138_5 : Cert (base vs cs) := Cert.plusRel relSum138_4 (input 607) M11FrameADDI.tr6524 M11FrameADDI.rrel10617
def relSum138_6 : Cert (base vs cs) := Cert.plusRel relSum138_5 (g40) M11FrameADDI.tr6543 M11FrameADDI.rrel10647
def relSum138_7 : Cert (base vs cs) := Cert.plusRel relSum138_6 (g41) M11FrameADDI.tr6597 M11FrameADDI.rrel10740
def g138 : Cert (base vs cs) := Cert.minRel 138 relSum138_7 M11FrameADDI.tr6590 M11FrameADDI.tr6596 M11FrameADDI.tr6638 (by rfl) M11FrameADDI.rrel10800
def relSum139_0 : Cert (base vs cs) := Cert.plusRel relZero (input 139) M11FrameADDI.tr142 M11FrameADDI.rrel10801
def relSum139_1 : Cert (base vs cs) := Cert.plusRel relSum139_0 (input 310) M11FrameADDI.tr6639 M11FrameADDI.rrel10804
def relSum139_2 : Cert (base vs cs) := Cert.plusRel relSum139_1 (input 311) M11FrameADDI.tr6644 M11FrameADDI.rrel10813
def relSum139_3 : Cert (base vs cs) := Cert.plusRel relSum139_2 (input 581) M11FrameADDI.tr6645 M11FrameADDI.rrel10819
def relSum139_4 : Cert (base vs cs) := Cert.plusRel relSum139_3 (input 609) M11FrameADDI.tr6648 M11FrameADDI.rrel10823
def relSum139_5 : Cert (base vs cs) := Cert.plusRel relSum139_4 (input 610) M11FrameADDI.tr6651 M11FrameADDI.rrel10826
def relSum139_6 : Cert (base vs cs) := Cert.plusRel relSum139_5 (g42) M11FrameADDI.tr6670 M11FrameADDI.rrel10856
def relSum139_7 : Cert (base vs cs) := Cert.plusRel relSum139_6 (g43) M11FrameADDI.tr6724 M11FrameADDI.rrel10949
def g139 : Cert (base vs cs) := Cert.minRel 139 relSum139_7 M11FrameADDI.tr6717 M11FrameADDI.tr6723 M11FrameADDI.tr6765 (by rfl) M11FrameADDI.rrel11009
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum140_0 : Cert (base vs cs) := Cert.plusRel relZero (input 140) M11FrameADDI.tr143 M11FrameADDI.rrel11010
def relSum140_1 : Cert (base vs cs) := Cert.plusRel relSum140_0 (input 312) M11FrameADDI.tr6766 M11FrameADDI.rrel11013
def relSum140_2 : Cert (base vs cs) := Cert.plusRel relSum140_1 (input 313) M11FrameADDI.tr6771 M11FrameADDI.rrel11021
def relSum140_3 : Cert (base vs cs) := Cert.plusRel relSum140_2 (input 586) M11FrameADDI.tr6772 M11FrameADDI.rrel11027
def relSum140_4 : Cert (base vs cs) := Cert.plusRel relSum140_3 (input 612) M11FrameADDI.tr6775 M11FrameADDI.rrel11031
def relSum140_5 : Cert (base vs cs) := Cert.plusRel relSum140_4 (input 613) M11FrameADDI.tr6778 M11FrameADDI.rrel11034
def relSum140_6 : Cert (base vs cs) := Cert.plusRel relSum140_5 (g44) M11FrameADDI.tr6797 M11FrameADDI.rrel11064
def relSum140_7 : Cert (base vs cs) := Cert.plusRel relSum140_6 (g45) M11FrameADDI.tr6851 M11FrameADDI.rrel11156
def g140 : Cert (base vs cs) := Cert.minRel 140 relSum140_7 M11FrameADDI.tr6844 M11FrameADDI.tr6850 M11FrameADDI.tr6892 (by rfl) M11FrameADDI.rrel11216
def relSum141_0 : Cert (base vs cs) := Cert.plusRel relZero (input 141) M11FrameADDI.tr144 M11FrameADDI.rrel11217
def relSum141_1 : Cert (base vs cs) := Cert.plusRel relSum141_0 (input 357) M11FrameADDI.tr6893 M11FrameADDI.rrel11220
def relSum141_2 : Cert (base vs cs) := Cert.plusRel relSum141_1 (input 366) M11FrameADDI.tr6896 M11FrameADDI.rrel11227
def relSum141_3 : Cert (base vs cs) := Cert.plusRel relSum141_2 (input 669) M11FrameADDI.tr6897 M11FrameADDI.rrel11231
def relSum141_4 : Cert (base vs cs) := Cert.plusRel relSum141_3 (input 671) M11FrameADDI.tr6899 M11FrameADDI.rrel11233
def relSum141_5 : Cert (base vs cs) := Cert.plusRel relSum141_4 (input 672) M11FrameADDI.tr6903 M11FrameADDI.rrel11238
def relSum141_6 : Cert (base vs cs) := Cert.plusRel relSum141_5 (g48) M11FrameADDI.tr6922 M11FrameADDI.rrel11268
def relSum141_7 : Cert (base vs cs) := Cert.plusRel relSum141_6 (g49) M11FrameADDI.tr6969 M11FrameADDI.rrel11348
def g141 : Cert (base vs cs) := Cert.minRel 141 relSum141_7 M11FrameADDI.tr6962 M11FrameADDI.tr6968 M11FrameADDI.tr7007 (by rfl) M11FrameADDI.rrel11396
def relSum142_0 : Cert (base vs cs) := Cert.plusRel relZero (input 142) M11FrameADDI.tr145 M11FrameADDI.rrel11397
def relSum142_1 : Cert (base vs cs) := Cert.plusRel relSum142_0 (input 363) M11FrameADDI.tr7008 M11FrameADDI.rrel11400
def relSum142_2 : Cert (base vs cs) := Cert.plusRel relSum142_1 (input 375) M11FrameADDI.tr7011 M11FrameADDI.rrel11407
def relSum142_3 : Cert (base vs cs) := Cert.plusRel relSum142_2 (input 679) M11FrameADDI.tr7012 M11FrameADDI.rrel11411
def relSum142_4 : Cert (base vs cs) := Cert.plusRel relSum142_3 (input 681) M11FrameADDI.tr7014 M11FrameADDI.rrel11413
def relSum142_5 : Cert (base vs cs) := Cert.plusRel relSum142_4 (input 682) M11FrameADDI.tr7018 M11FrameADDI.rrel11418
def relSum142_6 : Cert (base vs cs) := Cert.plusRel relSum142_5 (g52) M11FrameADDI.tr7037 M11FrameADDI.rrel11448
def relSum142_7 : Cert (base vs cs) := Cert.plusRel relSum142_6 (g53) M11FrameADDI.tr7084 M11FrameADDI.rrel11528
def g142 : Cert (base vs cs) := Cert.minRel 142 relSum142_7 M11FrameADDI.tr7077 M11FrameADDI.tr7083 M11FrameADDI.tr7122 (by rfl) M11FrameADDI.rrel11576
def relSum143_0 : Cert (base vs cs) := Cert.plusRel relZero (input 143) M11FrameADDI.tr146 M11FrameADDI.rrel11577
def relSum143_1 : Cert (base vs cs) := Cert.plusRel relSum143_0 (input 386) M11FrameADDI.tr7123 M11FrameADDI.rrel11580
def relSum143_2 : Cert (base vs cs) := Cert.plusRel relSum143_1 (input 398) M11FrameADDI.tr7126 M11FrameADDI.rrel11587
def relSum143_3 : Cert (base vs cs) := Cert.plusRel relSum143_2 (input 708) M11FrameADDI.tr7127 M11FrameADDI.rrel11591
def relSum143_4 : Cert (base vs cs) := Cert.plusRel relSum143_3 (input 710) M11FrameADDI.tr7129 M11FrameADDI.rrel11593
def relSum143_5 : Cert (base vs cs) := Cert.plusRel relSum143_4 (input 711) M11FrameADDI.tr7133 M11FrameADDI.rrel11598
def relSum143_6 : Cert (base vs cs) := Cert.plusRel relSum143_5 (g54) M11FrameADDI.tr7152 M11FrameADDI.rrel11628
def relSum143_7 : Cert (base vs cs) := Cert.plusRel relSum143_6 (g55) M11FrameADDI.tr7199 M11FrameADDI.rrel11708
def g143 : Cert (base vs cs) := Cert.minRel 143 relSum143_7 M11FrameADDI.tr7192 M11FrameADDI.tr7198 M11FrameADDI.tr7237 (by rfl) M11FrameADDI.rrel11756
def relSum144_0 : Cert (base vs cs) := Cert.plusRel relZero (input 144) M11FrameADDI.tr147 M11FrameADDI.rrel11757
def relSum144_1 : Cert (base vs cs) := Cert.plusRel relSum144_0 (input 395) M11FrameADDI.tr7238 M11FrameADDI.rrel11760
def relSum144_2 : Cert (base vs cs) := Cert.plusRel relSum144_1 (input 413) M11FrameADDI.tr7241 M11FrameADDI.rrel11767
def relSum144_3 : Cert (base vs cs) := Cert.plusRel relSum144_2 (input 723) M11FrameADDI.tr7242 M11FrameADDI.rrel11771
def relSum144_4 : Cert (base vs cs) := Cert.plusRel relSum144_3 (input 725) M11FrameADDI.tr7244 M11FrameADDI.rrel11773
def relSum144_5 : Cert (base vs cs) := Cert.plusRel relSum144_4 (input 726) M11FrameADDI.tr7248 M11FrameADDI.rrel11778
def relSum144_6 : Cert (base vs cs) := Cert.plusRel relSum144_5 (g58) M11FrameADDI.tr7267 M11FrameADDI.rrel11808
def relSum144_7 : Cert (base vs cs) := Cert.plusRel relSum144_6 (g59) M11FrameADDI.tr7314 M11FrameADDI.rrel11888
def g144 : Cert (base vs cs) := Cert.minRel 144 relSum144_7 M11FrameADDI.tr7307 M11FrameADDI.tr7313 M11FrameADDI.tr7352 (by rfl) M11FrameADDI.rrel11936
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum145_0 : Cert (base vs cs) := Cert.plusRel relZero (input 145) M11FrameADDI.tr148 M11FrameADDI.rrel11937
def relSum145_1 : Cert (base vs cs) := Cert.plusRel relSum145_0 (input 428) M11FrameADDI.tr7353 M11FrameADDI.rrel11940
def relSum145_2 : Cert (base vs cs) := Cert.plusRel relSum145_1 (input 446) M11FrameADDI.tr7356 M11FrameADDI.rrel11947
def relSum145_3 : Cert (base vs cs) := Cert.plusRel relSum145_2 (input 770) M11FrameADDI.tr7357 M11FrameADDI.rrel11951
def relSum145_4 : Cert (base vs cs) := Cert.plusRel relSum145_3 (input 772) M11FrameADDI.tr7359 M11FrameADDI.rrel11953
def relSum145_5 : Cert (base vs cs) := Cert.plusRel relSum145_4 (input 773) M11FrameADDI.tr7363 M11FrameADDI.rrel11958
def relSum145_6 : Cert (base vs cs) := Cert.plusRel relSum145_5 (g61) M11FrameADDI.tr7382 M11FrameADDI.rrel11988
def relSum145_7 : Cert (base vs cs) := Cert.plusRel relSum145_6 (g62) M11FrameADDI.tr7429 M11FrameADDI.rrel12068
def g145 : Cert (base vs cs) := Cert.minRel 145 relSum145_7 M11FrameADDI.tr7422 M11FrameADDI.tr7428 M11FrameADDI.tr7467 (by rfl) M11FrameADDI.rrel12116
def relSum146_0 : Cert (base vs cs) := Cert.plusRel relZero (input 146) M11FrameADDI.tr149 M11FrameADDI.rrel12117
def relSum146_1 : Cert (base vs cs) := Cert.plusRel relSum146_0 (input 443) M11FrameADDI.tr7468 M11FrameADDI.rrel12120
def relSum146_2 : Cert (base vs cs) := Cert.plusRel relSum146_1 (input 455) M11FrameADDI.tr7471 M11FrameADDI.rrel12127
def relSum146_3 : Cert (base vs cs) := Cert.plusRel relSum146_2 (input 792) M11FrameADDI.tr7472 M11FrameADDI.rrel12131
def relSum146_4 : Cert (base vs cs) := Cert.plusRel relSum146_3 (input 794) M11FrameADDI.tr7474 M11FrameADDI.rrel12133
def relSum146_5 : Cert (base vs cs) := Cert.plusRel relSum146_4 (input 795) M11FrameADDI.tr7478 M11FrameADDI.rrel12138
def relSum146_6 : Cert (base vs cs) := Cert.plusRel relSum146_5 (g63) M11FrameADDI.tr7497 M11FrameADDI.rrel12168
def relSum146_7 : Cert (base vs cs) := Cert.plusRel relSum146_6 (g64) M11FrameADDI.tr7544 M11FrameADDI.rrel12248
def g146 : Cert (base vs cs) := Cert.minRel 146 relSum146_7 M11FrameADDI.tr7537 M11FrameADDI.tr7543 M11FrameADDI.tr7582 (by rfl) M11FrameADDI.rrel12296
def relSum147_0 : Cert (base vs cs) := Cert.plusRel relZero (input 147) M11FrameADDI.tr150 M11FrameADDI.rrel12297
def relSum147_1 : Cert (base vs cs) := Cert.plusRel relSum147_0 (input 466) M11FrameADDI.tr7583 M11FrameADDI.rrel12300
def relSum147_2 : Cert (base vs cs) := Cert.plusRel relSum147_1 (input 478) M11FrameADDI.tr7586 M11FrameADDI.rrel12307
def relSum147_3 : Cert (base vs cs) := Cert.plusRel relSum147_2 (input 823) M11FrameADDI.tr7587 M11FrameADDI.rrel12311
def relSum147_4 : Cert (base vs cs) := Cert.plusRel relSum147_3 (input 825) M11FrameADDI.tr7589 M11FrameADDI.rrel12313
def relSum147_5 : Cert (base vs cs) := Cert.plusRel relSum147_4 (input 826) M11FrameADDI.tr7593 M11FrameADDI.rrel12318
def relSum147_6 : Cert (base vs cs) := Cert.plusRel relSum147_5 (g65) M11FrameADDI.tr7612 M11FrameADDI.rrel12348
def relSum147_7 : Cert (base vs cs) := Cert.plusRel relSum147_6 (g66) M11FrameADDI.tr7659 M11FrameADDI.rrel12425
def g147 : Cert (base vs cs) := Cert.minRel 147 relSum147_7 M11FrameADDI.tr7652 M11FrameADDI.tr7658 M11FrameADDI.tr7697 (by rfl) M11FrameADDI.rrel12472
def relSum148_0 : Cert (base vs cs) := Cert.plusRel relZero (input 148) M11FrameADDI.tr151 M11FrameADDI.rrel12473
def relSum148_1 : Cert (base vs cs) := Cert.plusRel relSum148_0 (input 475) M11FrameADDI.tr7698 M11FrameADDI.rrel12476
def relSum148_2 : Cert (base vs cs) := Cert.plusRel relSum148_1 (input 481) M11FrameADDI.tr7701 M11FrameADDI.rrel12483
def relSum148_3 : Cert (base vs cs) := Cert.plusRel relSum148_2 (input 833) M11FrameADDI.tr7702 M11FrameADDI.rrel12487
def relSum148_4 : Cert (base vs cs) := Cert.plusRel relSum148_3 (input 835) M11FrameADDI.tr7704 M11FrameADDI.rrel12489
def relSum148_5 : Cert (base vs cs) := Cert.plusRel relSum148_4 (input 836) M11FrameADDI.tr7708 M11FrameADDI.rrel12494
def relSum148_6 : Cert (base vs cs) := Cert.plusRel relSum148_5 (g67) M11FrameADDI.tr7727 M11FrameADDI.rrel12524
def relSum148_7 : Cert (base vs cs) := Cert.plusRel relSum148_6 (g68) M11FrameADDI.tr7774 M11FrameADDI.rrel12601
def g148 : Cert (base vs cs) := Cert.minRel 148 relSum148_7 M11FrameADDI.tr7767 M11FrameADDI.tr7773 M11FrameADDI.tr7812 (by rfl) M11FrameADDI.rrel12648
def relSum149_0 : Cert (base vs cs) := Cert.plusRel relZero (input 149) M11FrameADDI.tr152 M11FrameADDI.rrel12649
def relSum149_1 : Cert (base vs cs) := Cert.plusRel relSum149_0 (input 520) M11FrameADDI.tr7813 M11FrameADDI.rrel12652
def relSum149_2 : Cert (base vs cs) := Cert.plusRel relSum149_1 (input 521) M11FrameADDI.tr7818 M11FrameADDI.rrel12661
def relSum149_3 : Cert (base vs cs) := Cert.plusRel relSum149_2 (input 869) M11FrameADDI.tr7819 M11FrameADDI.rrel12667
def relSum149_4 : Cert (base vs cs) := Cert.plusRel relSum149_3 (input 903) M11FrameADDI.tr7822 M11FrameADDI.rrel12671
def relSum149_5 : Cert (base vs cs) := Cert.plusRel relSum149_4 (input 904) M11FrameADDI.tr7825 M11FrameADDI.rrel12674
def relSum149_6 : Cert (base vs cs) := Cert.plusRel relSum149_5 (g73) M11FrameADDI.tr7844 M11FrameADDI.rrel12704
def relSum149_7 : Cert (base vs cs) := Cert.plusRel relSum149_6 (g74) M11FrameADDI.tr7898 M11FrameADDI.rrel12797
def g149 : Cert (base vs cs) := Cert.minRel 149 relSum149_7 M11FrameADDI.tr7891 M11FrameADDI.tr7897 M11FrameADDI.tr7939 (by rfl) M11FrameADDI.rrel12857
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum150_0 : Cert (base vs cs) := Cert.plusRel relZero (input 150) M11FrameADDI.tr153 M11FrameADDI.rrel12858
def relSum150_1 : Cert (base vs cs) := Cert.plusRel relSum150_0 (input 522) M11FrameADDI.tr7940 M11FrameADDI.rrel12861
def relSum150_2 : Cert (base vs cs) := Cert.plusRel relSum150_1 (input 523) M11FrameADDI.tr7945 M11FrameADDI.rrel12870
def relSum150_3 : Cert (base vs cs) := Cert.plusRel relSum150_2 (input 874) M11FrameADDI.tr7946 M11FrameADDI.rrel12876
def relSum150_4 : Cert (base vs cs) := Cert.plusRel relSum150_3 (input 906) M11FrameADDI.tr7949 M11FrameADDI.rrel12880
def relSum150_5 : Cert (base vs cs) := Cert.plusRel relSum150_4 (input 907) M11FrameADDI.tr7952 M11FrameADDI.rrel12883
def relSum150_6 : Cert (base vs cs) := Cert.plusRel relSum150_5 (g75) M11FrameADDI.tr7971 M11FrameADDI.rrel12913
def relSum150_7 : Cert (base vs cs) := Cert.plusRel relSum150_6 (g76) M11FrameADDI.tr8025 M11FrameADDI.rrel13006
def g150 : Cert (base vs cs) := Cert.minRel 150 relSum150_7 M11FrameADDI.tr8018 M11FrameADDI.tr8024 M11FrameADDI.tr8066 (by rfl) M11FrameADDI.rrel13066
def relSum151_0 : Cert (base vs cs) := Cert.plusRel relZero (input 151) M11FrameADDI.tr154 M11FrameADDI.rrel13067
def relSum151_1 : Cert (base vs cs) := Cert.plusRel relSum151_0 (input 524) M11FrameADDI.tr8067 M11FrameADDI.rrel13070
def relSum151_2 : Cert (base vs cs) := Cert.plusRel relSum151_1 (input 525) M11FrameADDI.tr8072 M11FrameADDI.rrel13079
def relSum151_3 : Cert (base vs cs) := Cert.plusRel relSum151_2 (input 879) M11FrameADDI.tr8073 M11FrameADDI.rrel13085
def relSum151_4 : Cert (base vs cs) := Cert.plusRel relSum151_3 (input 909) M11FrameADDI.tr8076 M11FrameADDI.rrel13089
def relSum151_5 : Cert (base vs cs) := Cert.plusRel relSum151_4 (input 910) M11FrameADDI.tr8079 M11FrameADDI.rrel13092
def relSum151_6 : Cert (base vs cs) := Cert.plusRel relSum151_5 (g77) M11FrameADDI.tr8098 M11FrameADDI.rrel13122
def relSum151_7 : Cert (base vs cs) := Cert.plusRel relSum151_6 (g78) M11FrameADDI.tr8152 M11FrameADDI.rrel13215
def g151 : Cert (base vs cs) := Cert.minRel 151 relSum151_7 M11FrameADDI.tr8145 M11FrameADDI.tr8151 M11FrameADDI.tr8193 (by rfl) M11FrameADDI.rrel13275
def relSum152_0 : Cert (base vs cs) := Cert.plusRel relZero (input 152) M11FrameADDI.tr155 M11FrameADDI.rrel13276
def relSum152_1 : Cert (base vs cs) := Cert.plusRel relSum152_0 (input 526) M11FrameADDI.tr8194 M11FrameADDI.rrel13279
def relSum152_2 : Cert (base vs cs) := Cert.plusRel relSum152_1 (input 527) M11FrameADDI.tr8199 M11FrameADDI.rrel13287
def relSum152_3 : Cert (base vs cs) := Cert.plusRel relSum152_2 (input 884) M11FrameADDI.tr8200 M11FrameADDI.rrel13293
def relSum152_4 : Cert (base vs cs) := Cert.plusRel relSum152_3 (input 912) M11FrameADDI.tr8203 M11FrameADDI.rrel13297
def relSum152_5 : Cert (base vs cs) := Cert.plusRel relSum152_4 (input 913) M11FrameADDI.tr8206 M11FrameADDI.rrel13300
def relSum152_6 : Cert (base vs cs) := Cert.plusRel relSum152_5 (g79) M11FrameADDI.tr8226 M11FrameADDI.rrel13331
def relSum152_7 : Cert (base vs cs) := Cert.plusRel relSum152_6 (g80) M11FrameADDI.tr8275 M11FrameADDI.rrel13437
def g152 : Cert (base vs cs) := Cert.minRel 152 relSum152_7 M11FrameADDI.tr8266 M11FrameADDI.tr8274 M11FrameADDI.tr8305 (by rfl) M11FrameADDI.rrel13502
def relSum153_0 : Cert (base vs cs) := Cert.plusRel relZero (input 153) M11FrameADDI.tr156 M11FrameADDI.rrel13503
def relSum153_1 : Cert (base vs cs) := Cert.plusRel relSum153_0 (input 528) M11FrameADDI.tr8306 M11FrameADDI.rrel13507
def relSum153_2 : Cert (base vs cs) := Cert.plusRel relSum153_1 (input 529) M11FrameADDI.tr8311 M11FrameADDI.rrel13517
def relSum153_3 : Cert (base vs cs) := Cert.plusRel relSum153_2 (input 889) M11FrameADDI.tr8313 M11FrameADDI.rrel13524
def relSum153_4 : Cert (base vs cs) := Cert.plusRel relSum153_3 (input 915) M11FrameADDI.tr8316 M11FrameADDI.rrel13528
def relSum153_5 : Cert (base vs cs) := Cert.plusRel relSum153_4 (input 916) M11FrameADDI.tr8320 M11FrameADDI.rrel13533
def relSum153_6 : Cert (base vs cs) := Cert.plusRel relSum153_5 (g81) M11FrameADDI.tr8335 M11FrameADDI.rrel13552
def relSum153_7 : Cert (base vs cs) := Cert.plusRel relSum153_6 (g82) M11FrameADDI.tr8376 M11FrameADDI.rrel13605
def g153 : Cert (base vs cs) := Cert.minRel 153 relSum153_7 M11FrameADDI.tr8370 M11FrameADDI.tr8375 M11FrameADDI.tr8382 (by rfl) M11FrameADDI.rrel13644
def relSum154_0 : Cert (base vs cs) := Cert.plusRel relZero (input 154) M11FrameADDI.tr157 M11FrameADDI.rrel13645
def relSum154_1 : Cert (base vs cs) := Cert.plusRel relSum154_0 (input 590) M11FrameADDI.tr8383 M11FrameADDI.rrel13646
def relSum154_2 : Cert (base vs cs) := Cert.plusRel relSum154_1 (input 591) M11FrameADDI.tr8384 M11FrameADDI.rrel13647
def relSum154_3 : Cert (base vs cs) := Cert.plusRel relSum154_2 (g46) M11FrameADDI.tr8390 M11FrameADDI.rrel13659
def relSum154_4 : Cert (base vs cs) := Cert.plusRel relSum154_3 (g91) M11FrameADDI.tr8433 M11FrameADDI.rrel13764
def g154 : Cert (base vs cs) := Cert.minRel 154 relSum154_4 M11FrameADDI.tr8423 M11FrameADDI.tr8432 M11FrameADDI.tr8442 (by rfl) M11FrameADDI.rrel13847
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum155_0 : Cert (base vs cs) := Cert.plusRel relZero (input 155) M11FrameADDI.tr158 M11FrameADDI.rrel13848
def relSum155_1 : Cert (base vs cs) := Cert.plusRel relSum155_0 (g154) M11FrameADDI.tr8453 M11FrameADDI.rrel13896
def g155 : Cert (base vs cs) := Cert.minRel 155 relSum155_1 M11FrameADDI.tr8441 M11FrameADDI.tr8452 M11FrameADDI.tr8461 (by rfl) M11FrameADDI.rrel13959
def relSum156_0 : Cert (base vs cs) := Cert.plusRel relZero (input 156) M11FrameADDI.tr159 M11FrameADDI.rrel13960
def relSum156_1 : Cert (base vs cs) := Cert.plusRel relSum156_0 (input 616) M11FrameADDI.tr8463 M11FrameADDI.rrel13962
def relSum156_2 : Cert (base vs cs) := Cert.plusRel relSum156_1 (g47) M11FrameADDI.tr8466 M11FrameADDI.rrel13969
def relSum156_3 : Cert (base vs cs) := Cert.plusRel relSum156_2 (g155) M11FrameADDI.tr8517 M11FrameADDI.rrel14067
def g156 : Cert (base vs cs) := Cert.minRel 156 relSum156_3 M11FrameADDI.tr8496 M11FrameADDI.tr8516 M11FrameADDI.tr8532 (by rfl) M11FrameADDI.rrel14178
def relSum157_0 : Cert (base vs cs) := Cert.plusRel relZero (input 157) M11FrameADDI.tr160 M11FrameADDI.rrel14179
def relSum157_1 : Cert (base vs cs) := Cert.plusRel relSum157_0 (input 645) M11FrameADDI.tr8533 M11FrameADDI.rrel14180
def relSum157_2 : Cert (base vs cs) := Cert.plusRel relSum157_1 (g156) M11FrameADDI.tr8544 M11FrameADDI.rrel14234
def g157 : Cert (base vs cs) := Cert.minRel 157 relSum157_2 M11FrameADDI.tr8531 M11FrameADDI.tr8543 M11FrameADDI.tr8568 (by rfl) M11FrameADDI.rrel14299
def relSum158_0 : Cert (base vs cs) := Cert.plusRel relZero (input 158) M11FrameADDI.tr161 M11FrameADDI.rrel14300
def relSum158_1 : Cert (base vs cs) := Cert.plusRel relSum158_0 (input 850) M11FrameADDI.tr8569 M11FrameADDI.rrel14301
def relSum158_2 : Cert (base vs cs) := Cert.plusRel relSum158_1 (input 851) M11FrameADDI.tr8570 M11FrameADDI.rrel14302
def relSum158_3 : Cert (base vs cs) := Cert.plusRel relSum158_2 (g69) M11FrameADDI.tr8575 M11FrameADDI.rrel14313
def relSum158_4 : Cert (base vs cs) := Cert.plusRel relSum158_3 (g133) M11FrameADDI.tr8628 M11FrameADDI.rrel14437
def g158 : Cert (base vs cs) := Cert.minRel 158 relSum158_4 M11FrameADDI.tr8619 M11FrameADDI.tr8627 M11FrameADDI.tr8637 (by rfl) M11FrameADDI.rrel14535
def relSum159_0 : Cert (base vs cs) := Cert.plusRel relZero (input 159) M11FrameADDI.tr162 M11FrameADDI.rrel14536
def relSum159_1 : Cert (base vs cs) := Cert.plusRel relSum159_0 (g158) M11FrameADDI.tr8651 M11FrameADDI.rrel14593
def g159 : Cert (base vs cs) := Cert.minRel 159 relSum159_1 M11FrameADDI.tr8636 M11FrameADDI.tr8650 M11FrameADDI.tr8659 (by rfl) M11FrameADDI.rrel14676
end M11FrameADDR
