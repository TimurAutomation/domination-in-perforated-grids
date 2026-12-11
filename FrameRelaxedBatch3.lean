module

public import FrameRelaxedBatch2

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum120_0 : Cert (base vs cs) := Cert.plusRel relZero (input 120) PerforatedGridProofFrameADDI.tr123 PerforatedGridProofFrameADDI.rrel8892
def relSum120_1 : Cert (base vs cs) := Cert.plusRel relSum120_0 (input 717) PerforatedGridProofFrameADDI.tr5573 PerforatedGridProofFrameADDI.rrel8893
def relSum120_2 : Cert (base vs cs) := Cert.plusRel relSum120_1 (g119) PerforatedGridProofFrameADDI.tr5580 PerforatedGridProofFrameADDI.rrel8920
def g120 : Cert (base vs cs) := Cert.minRel 120 relSum120_2 PerforatedGridProofFrameADDI.tr5571 PerforatedGridProofFrameADDI.tr5579 PerforatedGridProofFrameADDI.tr5584 (by rfl) PerforatedGridProofFrameADDI.rrel8935
def relSum121_0 : Cert (base vs cs) := Cert.plusRel relZero (input 121) PerforatedGridProofFrameADDI.tr124 PerforatedGridProofFrameADDI.rrel8936
def relSum121_1 : Cert (base vs cs) := Cert.plusRel relSum121_0 (g120) PerforatedGridProofFrameADDI.tr5590 PerforatedGridProofFrameADDI.rrel8948
def g121 : Cert (base vs cs) := Cert.minRel 121 relSum121_1 PerforatedGridProofFrameADDI.tr5583 PerforatedGridProofFrameADDI.tr5589 PerforatedGridProofFrameADDI.tr5594 (by rfl) PerforatedGridProofFrameADDI.rrel8959
def relSum122_0 : Cert (base vs cs) := Cert.plusRel relZero (input 122) PerforatedGridProofFrameADDI.tr125 PerforatedGridProofFrameADDI.rrel8960
def relSum122_1 : Cert (base vs cs) := Cert.plusRel relSum122_0 (input 360) PerforatedGridProofFrameADDI.tr5595 PerforatedGridProofFrameADDI.rrel8964
def relSum122_2 : Cert (base vs cs) := Cert.plusRel relSum122_1 (input 369) PerforatedGridProofFrameADDI.tr5600 PerforatedGridProofFrameADDI.rrel8972
def relSum122_3 : Cert (base vs cs) := Cert.plusRel relSum122_2 (input 677) PerforatedGridProofFrameADDI.tr5602 PerforatedGridProofFrameADDI.rrel8979
def relSum122_4 : Cert (base vs cs) := Cert.plusRel relSum122_3 (input 688) PerforatedGridProofFrameADDI.tr5604 PerforatedGridProofFrameADDI.rrel8983
def relSum122_5 : Cert (base vs cs) := Cert.plusRel relSum122_4 (input 690) PerforatedGridProofFrameADDI.tr5607 PerforatedGridProofFrameADDI.rrel8987
def relSum122_6 : Cert (base vs cs) := Cert.plusRel relSum122_5 (g121) PerforatedGridProofFrameADDI.tr5619 PerforatedGridProofFrameADDI.rrel9008
def g122 : Cert (base vs cs) := Cert.minRel 122 relSum122_6 PerforatedGridProofFrameADDI.tr5615 PerforatedGridProofFrameADDI.tr5618 PerforatedGridProofFrameADDI.tr5626 (by rfl) PerforatedGridProofFrameADDI.rrel9022
def relSum123_0 : Cert (base vs cs) := Cert.plusRel relZero (input 123) PerforatedGridProofFrameADDI.tr126 PerforatedGridProofFrameADDI.rrel9023
def relSum123_1 : Cert (base vs cs) := Cert.plusRel relSum123_0 (input 674) PerforatedGridProofFrameADDI.tr5627 PerforatedGridProofFrameADDI.rrel9024
def relSum123_2 : Cert (base vs cs) := Cert.plusRel relSum123_1 (input 675) PerforatedGridProofFrameADDI.tr5628 PerforatedGridProofFrameADDI.rrel9025
def relSum123_3 : Cert (base vs cs) := Cert.plusRel relSum123_2 (g50) PerforatedGridProofFrameADDI.tr5634 PerforatedGridProofFrameADDI.rrel9037
def relSum123_4 : Cert (base vs cs) := Cert.plusRel relSum123_3 (g122) PerforatedGridProofFrameADDI.tr5657 PerforatedGridProofFrameADDI.rrel9066
def g123 : Cert (base vs cs) := Cert.minRel 123 relSum123_4 PerforatedGridProofFrameADDI.tr5647 PerforatedGridProofFrameADDI.tr5656 PerforatedGridProofFrameADDI.tr5665 (by rfl) PerforatedGridProofFrameADDI.rrel9092
def relSum124_0 : Cert (base vs cs) := Cert.plusRel relZero (input 124) PerforatedGridProofFrameADDI.tr127 PerforatedGridProofFrameADDI.rrel9093
def relSum124_1 : Cert (base vs cs) := Cert.plusRel relSum124_0 (g123) PerforatedGridProofFrameADDI.tr5671 PerforatedGridProofFrameADDI.rrel9112
def g124 : Cert (base vs cs) := Cert.minRel 124 relSum124_1 PerforatedGridProofFrameADDI.tr5664 PerforatedGridProofFrameADDI.tr5670 PerforatedGridProofFrameADDI.tr5674 (by rfl) PerforatedGridProofFrameADDI.rrel9130
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum125_0 : Cert (base vs cs) := Cert.plusRel relZero (input 125) PerforatedGridProofFrameADDI.tr128 PerforatedGridProofFrameADDI.rrel9131
def relSum125_1 : Cert (base vs cs) := Cert.plusRel relSum125_0 (input 676) PerforatedGridProofFrameADDI.tr5676 PerforatedGridProofFrameADDI.rrel9133
def relSum125_2 : Cert (base vs cs) := Cert.plusRel relSum125_1 (g51) PerforatedGridProofFrameADDI.tr5679 PerforatedGridProofFrameADDI.rrel9142
def relSum125_3 : Cert (base vs cs) := Cert.plusRel relSum125_2 (g124) PerforatedGridProofFrameADDI.tr5704 PerforatedGridProofFrameADDI.rrel9178
def g125 : Cert (base vs cs) := Cert.minRel 125 relSum125_3 PerforatedGridProofFrameADDI.tr5699 PerforatedGridProofFrameADDI.tr5703 PerforatedGridProofFrameADDI.tr5711 (by rfl) PerforatedGridProofFrameADDI.rrel9209
def relSum126_0 : Cert (base vs cs) := Cert.plusRel relZero (input 126) PerforatedGridProofFrameADDI.tr129 PerforatedGridProofFrameADDI.rrel9210
def relSum126_1 : Cert (base vs cs) := Cert.plusRel relSum126_0 (input 678) PerforatedGridProofFrameADDI.tr5712 PerforatedGridProofFrameADDI.rrel9211
def relSum126_2 : Cert (base vs cs) := Cert.plusRel relSum126_1 (g125) PerforatedGridProofFrameADDI.tr5718 PerforatedGridProofFrameADDI.rrel9238
def g126 : Cert (base vs cs) := Cert.minRel 126 relSum126_2 PerforatedGridProofFrameADDI.tr5710 PerforatedGridProofFrameADDI.tr5717 PerforatedGridProofFrameADDI.tr5725 (by rfl) PerforatedGridProofFrameADDI.rrel9256
def relSum127_0 : Cert (base vs cs) := Cert.plusRel relZero (input 127) PerforatedGridProofFrameADDI.tr130 PerforatedGridProofFrameADDI.rrel9257
def relSum127_1 : Cert (base vs cs) := Cert.plusRel relSum127_0 (g126) PerforatedGridProofFrameADDI.tr5731 PerforatedGridProofFrameADDI.rrel9273
def g127 : Cert (base vs cs) := Cert.minRel 127 relSum127_1 PerforatedGridProofFrameADDI.tr5724 PerforatedGridProofFrameADDI.tr5730 PerforatedGridProofFrameADDI.tr5737 (by rfl) PerforatedGridProofFrameADDI.rrel9286
def relSum128_0 : Cert (base vs cs) := Cert.plusRel relZero (input 128) PerforatedGridProofFrameADDI.tr131 PerforatedGridProofFrameADDI.rrel9287
def relSum128_1 : Cert (base vs cs) := Cert.plusRel relSum128_0 (input 324) PerforatedGridProofFrameADDI.tr5738 PerforatedGridProofFrameADDI.rrel9290
def relSum128_2 : Cert (base vs cs) := Cert.plusRel relSum128_1 (input 345) PerforatedGridProofFrameADDI.tr5742 PerforatedGridProofFrameADDI.rrel9296
def relSum128_3 : Cert (base vs cs) := Cert.plusRel relSum128_2 (input 631) PerforatedGridProofFrameADDI.tr5744 PerforatedGridProofFrameADDI.rrel9302
def relSum128_4 : Cert (base vs cs) := Cert.plusRel relSum128_3 (input 655) PerforatedGridProofFrameADDI.tr5746 PerforatedGridProofFrameADDI.rrel9306
def relSum128_5 : Cert (base vs cs) := Cert.plusRel relSum128_4 (input 657) PerforatedGridProofFrameADDI.tr5749 PerforatedGridProofFrameADDI.rrel9310
def relSum128_6 : Cert (base vs cs) := Cert.plusRel relSum128_5 (g127) PerforatedGridProofFrameADDI.tr5760 PerforatedGridProofFrameADDI.rrel9335
def g128 : Cert (base vs cs) := Cert.minRel 128 relSum128_6 PerforatedGridProofFrameADDI.tr5757 PerforatedGridProofFrameADDI.tr5759 PerforatedGridProofFrameADDI.tr5763 (by rfl) PerforatedGridProofFrameADDI.rrel9350
def relSum129_0 : Cert (base vs cs) := Cert.plusRel relZero (input 129) PerforatedGridProofFrameADDI.tr132 PerforatedGridProofFrameADDI.rrel9351
def relSum129_1 : Cert (base vs cs) := Cert.plusRel relSum129_0 (input 323) PerforatedGridProofFrameADDI.tr5764 PerforatedGridProofFrameADDI.rrel9354
def relSum129_2 : Cert (base vs cs) := Cert.plusRel relSum129_1 (input 629) PerforatedGridProofFrameADDI.tr5766 PerforatedGridProofFrameADDI.rrel9357
def relSum129_3 : Cert (base vs cs) := Cert.plusRel relSum129_2 (g128) PerforatedGridProofFrameADDI.tr5779 PerforatedGridProofFrameADDI.rrel9381
def g129 : Cert (base vs cs) := Cert.minRel 129 relSum129_3 PerforatedGridProofFrameADDI.tr5773 PerforatedGridProofFrameADDI.tr5778 PerforatedGridProofFrameADDI.tr5785 (by rfl) PerforatedGridProofFrameADDI.rrel9397
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum130_0 : Cert (base vs cs) := Cert.plusRel relZero (input 130) PerforatedGridProofFrameADDI.tr133 PerforatedGridProofFrameADDI.rrel9398
def relSum130_1 : Cert (base vs cs) := Cert.plusRel relSum130_0 (input 325) PerforatedGridProofFrameADDI.tr5786 PerforatedGridProofFrameADDI.rrel9401
def relSum130_2 : Cert (base vs cs) := Cert.plusRel relSum130_1 (input 628) PerforatedGridProofFrameADDI.tr5787 PerforatedGridProofFrameADDI.rrel9403
def relSum130_3 : Cert (base vs cs) := Cert.plusRel relSum130_2 (input 630) PerforatedGridProofFrameADDI.tr5790 PerforatedGridProofFrameADDI.rrel9407
def relSum130_4 : Cert (base vs cs) := Cert.plusRel relSum130_3 (g129) PerforatedGridProofFrameADDI.tr5805 PerforatedGridProofFrameADDI.rrel9429
def g130 : Cert (base vs cs) := Cert.minRel 130 relSum130_4 PerforatedGridProofFrameADDI.tr5799 PerforatedGridProofFrameADDI.tr5804 PerforatedGridProofFrameADDI.tr5818 (by rfl) PerforatedGridProofFrameADDI.rrel9448
def relSum131_0 : Cert (base vs cs) := Cert.plusRel relZero (input 131) PerforatedGridProofFrameADDI.tr134 PerforatedGridProofFrameADDI.rrel9449
def relSum131_1 : Cert (base vs cs) := Cert.plusRel relSum131_0 (input 633) PerforatedGridProofFrameADDI.tr5819 PerforatedGridProofFrameADDI.rrel9450
def relSum131_2 : Cert (base vs cs) := Cert.plusRel relSum131_1 (g130) PerforatedGridProofFrameADDI.tr5822 PerforatedGridProofFrameADDI.rrel9467
def g131 : Cert (base vs cs) := Cert.minRel 131 relSum131_2 PerforatedGridProofFrameADDI.tr5816 PerforatedGridProofFrameADDI.tr5821 PerforatedGridProofFrameADDI.tr5831 (by rfl) PerforatedGridProofFrameADDI.rrel9483
def relSum132_0 : Cert (base vs cs) := Cert.plusRel relZero (input 132) PerforatedGridProofFrameADDI.tr135 PerforatedGridProofFrameADDI.rrel9484
def relSum132_1 : Cert (base vs cs) := Cert.plusRel relSum132_0 (input 488) PerforatedGridProofFrameADDI.tr5832 PerforatedGridProofFrameADDI.rrel9488
def relSum132_2 : Cert (base vs cs) := Cert.plusRel relSum132_1 (input 494) PerforatedGridProofFrameADDI.tr5837 PerforatedGridProofFrameADDI.rrel9496
def relSum132_3 : Cert (base vs cs) := Cert.plusRel relSum132_2 (input 495) PerforatedGridProofFrameADDI.tr5845 PerforatedGridProofFrameADDI.rrel9518
def relSum132_4 : Cert (base vs cs) := Cert.plusRel relSum132_3 (input 853) PerforatedGridProofFrameADDI.tr5847 PerforatedGridProofFrameADDI.rrel9529
def relSum132_5 : Cert (base vs cs) := Cert.plusRel relSum132_4 (input 860) PerforatedGridProofFrameADDI.tr5849 PerforatedGridProofFrameADDI.rrel9533
def relSum132_6 : Cert (base vs cs) := Cert.plusRel relSum132_5 (input 862) PerforatedGridProofFrameADDI.tr5853 PerforatedGridProofFrameADDI.rrel9538
def relSum132_7 : Cert (base vs cs) := Cert.plusRel relSum132_6 (g33) PerforatedGridProofFrameADDI.tr5890 PerforatedGridProofFrameADDI.rrel9581
def g132 : Cert (base vs cs) := Cert.minRel 132 relSum132_7 PerforatedGridProofFrameADDI.tr5880 PerforatedGridProofFrameADDI.tr5889 PerforatedGridProofFrameADDI.tr5907 (by rfl) PerforatedGridProofFrameADDI.rrel9618
def relSum133_0 : Cert (base vs cs) := Cert.plusRel relZero (input 133) PerforatedGridProofFrameADDI.tr136 PerforatedGridProofFrameADDI.rrel9619
def relSum133_1 : Cert (base vs cs) := Cert.plusRel relSum133_0 (input 518) PerforatedGridProofFrameADDI.tr5908 PerforatedGridProofFrameADDI.rrel9622
def relSum133_2 : Cert (base vs cs) := Cert.plusRel relSum133_1 (input 519) PerforatedGridProofFrameADDI.tr5913 PerforatedGridProofFrameADDI.rrel9631
def relSum133_3 : Cert (base vs cs) := Cert.plusRel relSum133_2 (input 864) PerforatedGridProofFrameADDI.tr5914 PerforatedGridProofFrameADDI.rrel9637
def relSum133_4 : Cert (base vs cs) := Cert.plusRel relSum133_3 (input 900) PerforatedGridProofFrameADDI.tr5917 PerforatedGridProofFrameADDI.rrel9641
def relSum133_5 : Cert (base vs cs) := Cert.plusRel relSum133_4 (input 901) PerforatedGridProofFrameADDI.tr5920 PerforatedGridProofFrameADDI.rrel9645
def relSum133_6 : Cert (base vs cs) := Cert.plusRel relSum133_5 (g132) PerforatedGridProofFrameADDI.tr5978 PerforatedGridProofFrameADDI.rrel9745
def g133 : Cert (base vs cs) := Cert.minRel 133 relSum133_6 PerforatedGridProofFrameADDI.tr5966 PerforatedGridProofFrameADDI.tr5977 PerforatedGridProofFrameADDI.tr6018 (by rfl) PerforatedGridProofFrameADDI.rrel9798
def relSum134_0 : Cert (base vs cs) := Cert.plusRel relZero (input 134) PerforatedGridProofFrameADDI.tr137 PerforatedGridProofFrameADDI.rrel9799
def relSum134_1 : Cert (base vs cs) := Cert.plusRel relSum134_0 (input 491) PerforatedGridProofFrameADDI.tr6019 PerforatedGridProofFrameADDI.rrel9803
def relSum134_2 : Cert (base vs cs) := Cert.plusRel relSum134_1 (input 514) PerforatedGridProofFrameADDI.tr6024 PerforatedGridProofFrameADDI.rrel9811
def relSum134_3 : Cert (base vs cs) := Cert.plusRel relSum134_2 (input 515) PerforatedGridProofFrameADDI.tr6033 PerforatedGridProofFrameADDI.rrel9827
def relSum134_4 : Cert (base vs cs) := Cert.plusRel relSum134_3 (input 858) PerforatedGridProofFrameADDI.tr6035 PerforatedGridProofFrameADDI.rrel9838
def relSum134_5 : Cert (base vs cs) := Cert.plusRel relSum134_4 (input 895) PerforatedGridProofFrameADDI.tr6038 PerforatedGridProofFrameADDI.rrel9842
def relSum134_6 : Cert (base vs cs) := Cert.plusRel relSum134_5 (input 897) PerforatedGridProofFrameADDI.tr6041 PerforatedGridProofFrameADDI.rrel9848
def relSum134_7 : Cert (base vs cs) := Cert.plusRel relSum134_6 (g34) PerforatedGridProofFrameADDI.tr6075 PerforatedGridProofFrameADDI.rrel9900
def g134 : Cert (base vs cs) := Cert.minRel 134 relSum134_7 PerforatedGridProofFrameADDI.tr6065 PerforatedGridProofFrameADDI.tr6074 PerforatedGridProofFrameADDI.tr6095 (by rfl) PerforatedGridProofFrameADDI.rrel9942
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum135_0 : Cert (base vs cs) := Cert.plusRel relZero (input 135) PerforatedGridProofFrameADDI.tr138 PerforatedGridProofFrameADDI.rrel9943
def relSum135_1 : Cert (base vs cs) := Cert.plusRel relSum135_0 (input 530) PerforatedGridProofFrameADDI.tr6096 PerforatedGridProofFrameADDI.rrel9946
def relSum135_2 : Cert (base vs cs) := Cert.plusRel relSum135_1 (input 531) PerforatedGridProofFrameADDI.tr6101 PerforatedGridProofFrameADDI.rrel9954
def relSum135_3 : Cert (base vs cs) := Cert.plusRel relSum135_2 (input 896) PerforatedGridProofFrameADDI.tr6102 PerforatedGridProofFrameADDI.rrel9960
def relSum135_4 : Cert (base vs cs) := Cert.plusRel relSum135_3 (input 918) PerforatedGridProofFrameADDI.tr6105 PerforatedGridProofFrameADDI.rrel9964
def relSum135_5 : Cert (base vs cs) := Cert.plusRel relSum135_4 (input 920) PerforatedGridProofFrameADDI.tr6108 PerforatedGridProofFrameADDI.rrel9968
def relSum135_6 : Cert (base vs cs) := Cert.plusRel relSum135_5 (g134) PerforatedGridProofFrameADDI.tr6176 PerforatedGridProofFrameADDI.rrel10075
def g135 : Cert (base vs cs) := Cert.minRel 135 relSum135_6 PerforatedGridProofFrameADDI.tr6163 PerforatedGridProofFrameADDI.tr6175 PerforatedGridProofFrameADDI.tr6227 (by rfl) PerforatedGridProofFrameADDI.rrel10138
def relSum136_0 : Cert (base vs cs) := Cert.plusRel relZero (input 136) PerforatedGridProofFrameADDI.tr139 PerforatedGridProofFrameADDI.rrel10139
def relSum136_1 : Cert (base vs cs) := Cert.plusRel relSum136_0 (input 304) PerforatedGridProofFrameADDI.tr6228 PerforatedGridProofFrameADDI.rrel10142
def relSum136_2 : Cert (base vs cs) := Cert.plusRel relSum136_1 (input 305) PerforatedGridProofFrameADDI.tr6233 PerforatedGridProofFrameADDI.rrel10151
def relSum136_3 : Cert (base vs cs) := Cert.plusRel relSum136_2 (input 566) PerforatedGridProofFrameADDI.tr6234 PerforatedGridProofFrameADDI.rrel10157
def relSum136_4 : Cert (base vs cs) := Cert.plusRel relSum136_3 (input 600) PerforatedGridProofFrameADDI.tr6237 PerforatedGridProofFrameADDI.rrel10161
def relSum136_5 : Cert (base vs cs) := Cert.plusRel relSum136_4 (input 601) PerforatedGridProofFrameADDI.tr6240 PerforatedGridProofFrameADDI.rrel10164
def tr20263 : Tree := .node 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr6288
def tr20264 : Tree := .node 177 tr20263 PerforatedGridProofFrameADDI.tr2452
def tr20265 : Tree := .node 176 tr20264 PerforatedGridProofFrameADDI.tr6286
def tr20266 : Tree := .node 175 tr20265 PerforatedGridProofFrameADDI.tr6291
def tr20267 : Tree := .node 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr447
def tr20268 : Tree := .node 176 tr20267 PerforatedGridProofFrameADDI.tr6293
def tr20269 : Tree := .node 175 tr20268 PerforatedGridProofFrameADDI.tr6282
def tr20270 : Tree := .node 174 tr20266 tr20269
def tr20271 : Tree := .node 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2454
def tr20272 : Tree := .node 176 tr20271 PerforatedGridProofFrameADDI.tr6297
def tr20273 : Tree := .node 175 tr20272 PerforatedGridProofFrameADDI.tr6279
def tr20274 : Tree := .node 174 tr20273 tr20269
def tr20275 : Tree := .node 173 tr20270 tr20274
def tr20276 : Tree := .node 136 tr20275 PerforatedGridProofFrameADDI.tr6312
theorem rrel5 : Rel false PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr370 PerforatedGridProofFrameADDI.tr6288 := relLeft false 179 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr370 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr370 PerforatedGridProofFrameADDI.rrel1355 PerforatedGridProofFrameADDI.rrel1356
theorem rrel6 : Rel false PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2452 tr20263 := relBoth false 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr370 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr6288 PerforatedGridProofFrameADDI.rrel25 rrel5
theorem rrel7 : Rel false PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr2452 tr20264 := relLeft false 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2452 tr20263 PerforatedGridProofFrameADDI.tr2452 rrel6 PerforatedGridProofFrameADDI.rrel10234
theorem rrel8 : Rel false PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr2452 tr20265 := relLeft false 176 PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr379 PerforatedGridProofFrameADDI.tr2452 tr20264 PerforatedGridProofFrameADDI.tr6286 rrel7 PerforatedGridProofFrameADDI.rrel10235
theorem rrel9 : Rel false PerforatedGridProofFrameADDI.tr2452 PerforatedGridProofFrameADDI.tr6232 tr20266 := relComm false PerforatedGridProofFrameADDI.tr6232 PerforatedGridProofFrameADDI.tr2452 tr20266 (relLeft false 175 PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr384 PerforatedGridProofFrameADDI.tr2452 tr20265 PerforatedGridProofFrameADDI.tr6291 rrel8 PerforatedGridProofFrameADDI.rrel10240)
theorem rrel10 : Rel false PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr6229 := relBoth false 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.rrel1363 PerforatedGridProofFrameADDI.rrel1365
theorem rrel11 : Rel false PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr447 tr20267 := relLeft false 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr447 rrel10 PerforatedGridProofFrameADDI.rrel1366
theorem rrel12 : Rel false PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr447 tr20268 := relLeft false 176 PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr379 PerforatedGridProofFrameADDI.tr447 tr20267 PerforatedGridProofFrameADDI.tr6293 rrel11 PerforatedGridProofFrameADDI.rrel10242
theorem rrel13 : Rel false PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr6232 tr20269 := relComm false PerforatedGridProofFrameADDI.tr6232 PerforatedGridProofFrameADDI.tr447 tr20269 (relLeft false 175 PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr384 PerforatedGridProofFrameADDI.tr447 tr20268 PerforatedGridProofFrameADDI.tr6282 rrel12 PerforatedGridProofFrameADDI.rrel10229)
theorem rrel14 : Rel false PerforatedGridProofFrameADDI.tr2453 PerforatedGridProofFrameADDI.tr6232 tr20270 := relLeft false 174 PerforatedGridProofFrameADDI.tr2452 PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr6232 tr20266 tr20269 rrel9 rrel13
theorem rrel15 : Rel false PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2454 PerforatedGridProofFrameADDI.tr6229 := relBoth false 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.rrel25 PerforatedGridProofFrameADDI.rrel1365
theorem rrel16 : Rel false PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr2454 tr20271 := relLeft false 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2454 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2454 rrel15 PerforatedGridProofFrameADDI.rrel10222
theorem rrel17 : Rel false PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr2454 tr20272 := relLeft false 176 PerforatedGridProofFrameADDI.tr6230 PerforatedGridProofFrameADDI.tr379 PerforatedGridProofFrameADDI.tr2454 tr20271 PerforatedGridProofFrameADDI.tr6297 rrel16 PerforatedGridProofFrameADDI.rrel10248
theorem rrel18 : Rel false PerforatedGridProofFrameADDI.tr2454 PerforatedGridProofFrameADDI.tr6232 tr20273 := relComm false PerforatedGridProofFrameADDI.tr6232 PerforatedGridProofFrameADDI.tr2454 tr20273 (relLeft false 175 PerforatedGridProofFrameADDI.tr6231 PerforatedGridProofFrameADDI.tr384 PerforatedGridProofFrameADDI.tr2454 tr20272 PerforatedGridProofFrameADDI.tr6279 rrel17 PerforatedGridProofFrameADDI.rrel10224)
theorem rrel19 : Rel false PerforatedGridProofFrameADDI.tr2455 PerforatedGridProofFrameADDI.tr6232 tr20274 := relLeft false 174 PerforatedGridProofFrameADDI.tr2454 PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr6232 tr20273 tr20269 rrel18 rrel13
theorem rrel20 : Rel false PerforatedGridProofFrameADDI.tr6232 PerforatedGridProofFrameADDI.tr2456 tr20275 := relComm false PerforatedGridProofFrameADDI.tr2456 PerforatedGridProofFrameADDI.tr6232 tr20275 (relLeft false 173 PerforatedGridProofFrameADDI.tr2453 PerforatedGridProofFrameADDI.tr2455 PerforatedGridProofFrameADDI.tr6232 tr20270 tr20274 rrel14 rrel19)
theorem rrel21 : Rel false PerforatedGridProofFrameADDI.tr6240 PerforatedGridProofFrameADDI.tr2460 tr20276 := relBoth false 136 PerforatedGridProofFrameADDI.tr6232 PerforatedGridProofFrameADDI.tr6239 PerforatedGridProofFrameADDI.tr2456 PerforatedGridProofFrameADDI.tr2459 tr20275 PerforatedGridProofFrameADDI.tr6312 rrel20 PerforatedGridProofFrameADDI.rrel10280
def relSum136_6 : Cert (base vs cs) := Cert.plusRel relSum136_5 (g38) tr20276 rrel21
def tr20277 : Tree := .node 178 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr6288
def tr20278 : Tree := .node 177 tr20277 PerforatedGridProofFrameADDI.tr2452
def tr20279 : Tree := .node 176 tr20278 PerforatedGridProofFrameADDI.tr6337
def tr20280 : Tree := .node 175 tr20279 PerforatedGridProofFrameADDI.tr6291
def tr20281 : Tree := .node 178 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr382
def tr20282 : Tree := .node 177 tr20281 PerforatedGridProofFrameADDI.tr447
def tr20283 : Tree := .node 176 tr20282 PerforatedGridProofFrameADDI.tr6340
def tr20284 : Tree := .node 175 tr20283 PerforatedGridProofFrameADDI.tr6282
def tr20285 : Tree := .node 174 tr20280 tr20284
def tr20286 : Tree := .node 178 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr382
def tr20287 : Tree := .node 177 tr20286 PerforatedGridProofFrameADDI.tr2454
def tr20288 : Tree := .node 176 tr20287 PerforatedGridProofFrameADDI.tr6345
def tr20289 : Tree := .node 175 tr20288 PerforatedGridProofFrameADDI.tr6279
def tr20290 : Tree := .node 174 tr20289 tr20284
def tr20291 : Tree := .node 173 tr20285 tr20290
theorem rrel22 : Rel true tr20263 PerforatedGridProofFrameADDI.tr6254 tr20277 := relBoth true 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr6288 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr6288 PerforatedGridProofFrameADDI.rrel145 PerforatedGridProofFrameADDI.rrel10323
theorem rrel23 : Rel true tr20264 PerforatedGridProofFrameADDI.tr6255 tr20278 := relBoth true 177 tr20263 PerforatedGridProofFrameADDI.tr2452 PerforatedGridProofFrameADDI.tr6254 PerforatedGridProofFrameADDI.tr1 tr20277 PerforatedGridProofFrameADDI.tr2452 rrel22 PerforatedGridProofFrameADDI.rrel10320
theorem rrel24 : Rel true tr20265 PerforatedGridProofFrameADDI.tr6255 tr20279 := relLeft true 176 tr20264 PerforatedGridProofFrameADDI.tr6286 PerforatedGridProofFrameADDI.tr6255 tr20278 PerforatedGridProofFrameADDI.tr6337 rrel23 PerforatedGridProofFrameADDI.rrel10321
theorem rrel25 : Rel true tr20266 PerforatedGridProofFrameADDI.tr6256 tr20280 := relBoth true 175 tr20265 PerforatedGridProofFrameADDI.tr6291 PerforatedGridProofFrameADDI.tr6255 PerforatedGridProofFrameADDI.tr1 tr20279 PerforatedGridProofFrameADDI.tr6291 rrel24 PerforatedGridProofFrameADDI.rrel10326
theorem rrel26 : Rel true PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2449 tr20281 := relBoth true 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.rrel32 PerforatedGridProofFrameADDI.rrel1391
theorem rrel27 : Rel true tr20267 PerforatedGridProofFrameADDI.tr6238 tr20282 := relBoth true 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr447 PerforatedGridProofFrameADDI.tr2449 PerforatedGridProofFrameADDI.tr1 tr20281 PerforatedGridProofFrameADDI.tr447 rrel26 PerforatedGridProofFrameADDI.rrel1392
theorem rrel28 : Rel true tr20268 PerforatedGridProofFrameADDI.tr6238 tr20283 := relLeft true 176 tr20267 PerforatedGridProofFrameADDI.tr6293 PerforatedGridProofFrameADDI.tr6238 tr20282 PerforatedGridProofFrameADDI.tr6340 rrel27 PerforatedGridProofFrameADDI.rrel10330
theorem rrel29 : Rel true tr20269 PerforatedGridProofFrameADDI.tr6239 tr20284 := relBoth true 175 tr20268 PerforatedGridProofFrameADDI.tr6282 PerforatedGridProofFrameADDI.tr6238 PerforatedGridProofFrameADDI.tr1 tr20283 PerforatedGridProofFrameADDI.tr6282 rrel28 PerforatedGridProofFrameADDI.rrel10313
theorem rrel30 : Rel true tr20270 PerforatedGridProofFrameADDI.tr6312 tr20285 := relBoth true 174 tr20266 tr20269 PerforatedGridProofFrameADDI.tr6256 PerforatedGridProofFrameADDI.tr6239 tr20280 tr20284 rrel25 rrel29
theorem rrel31 : Rel true PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr6254 tr20286 := relBoth true 178 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr1830 PerforatedGridProofFrameADDI.tr382 PerforatedGridProofFrameADDI.rrel145 PerforatedGridProofFrameADDI.rrel1391
theorem rrel32 : Rel true tr20271 PerforatedGridProofFrameADDI.tr6255 tr20287 := relBoth true 177 PerforatedGridProofFrameADDI.tr6229 PerforatedGridProofFrameADDI.tr2454 PerforatedGridProofFrameADDI.tr6254 PerforatedGridProofFrameADDI.tr1 tr20286 PerforatedGridProofFrameADDI.tr2454 rrel31 PerforatedGridProofFrameADDI.rrel10308
theorem rrel33 : Rel true tr20272 PerforatedGridProofFrameADDI.tr6255 tr20288 := relLeft true 176 tr20271 PerforatedGridProofFrameADDI.tr6297 PerforatedGridProofFrameADDI.tr6255 tr20287 PerforatedGridProofFrameADDI.tr6345 rrel32 PerforatedGridProofFrameADDI.rrel10335
theorem rrel34 : Rel true tr20273 PerforatedGridProofFrameADDI.tr6256 tr20289 := relBoth true 175 tr20272 PerforatedGridProofFrameADDI.tr6279 PerforatedGridProofFrameADDI.tr6255 PerforatedGridProofFrameADDI.tr1 tr20288 PerforatedGridProofFrameADDI.tr6279 rrel33 PerforatedGridProofFrameADDI.rrel10310
theorem rrel35 : Rel true tr20274 PerforatedGridProofFrameADDI.tr6312 tr20290 := relBoth true 174 tr20273 tr20269 PerforatedGridProofFrameADDI.tr6256 PerforatedGridProofFrameADDI.tr6239 tr20289 tr20284 rrel34 rrel29
theorem rrel36 : Rel true tr20275 PerforatedGridProofFrameADDI.tr6312 tr20291 := relLeft true 173 tr20270 tr20274 PerforatedGridProofFrameADDI.tr6312 tr20285 tr20290 rrel30 rrel35
def g136 : Cert (base vs cs) := Cert.minRel 136 relSum136_6 tr20275 PerforatedGridProofFrameADDI.tr6312 tr20291 (by rfl) rrel36
def relSum137_0 : Cert (base vs cs) := Cert.plusRel relZero (input 137) PerforatedGridProofFrameADDI.tr140 PerforatedGridProofFrameADDI.rrel10346
def relSum137_1 : Cert (base vs cs) := Cert.plusRel relSum137_0 (input 306) PerforatedGridProofFrameADDI.tr6356 PerforatedGridProofFrameADDI.rrel10349
def relSum137_2 : Cert (base vs cs) := Cert.plusRel relSum137_1 (input 307) PerforatedGridProofFrameADDI.tr6361 PerforatedGridProofFrameADDI.rrel10358
def relSum137_3 : Cert (base vs cs) := Cert.plusRel relSum137_2 (input 571) PerforatedGridProofFrameADDI.tr6362 PerforatedGridProofFrameADDI.rrel10364
def relSum137_4 : Cert (base vs cs) := Cert.plusRel relSum137_3 (input 603) PerforatedGridProofFrameADDI.tr6365 PerforatedGridProofFrameADDI.rrel10368
def relSum137_5 : Cert (base vs cs) := Cert.plusRel relSum137_4 (input 604) PerforatedGridProofFrameADDI.tr6368 PerforatedGridProofFrameADDI.rrel10371
def relSum137_6 : Cert (base vs cs) := Cert.plusRel relSum137_5 (g39) PerforatedGridProofFrameADDI.tr6387 PerforatedGridProofFrameADDI.rrel10402
def relSum137_7 : Cert (base vs cs) := Cert.plusRel relSum137_6 (g131) PerforatedGridProofFrameADDI.tr6467 PerforatedGridProofFrameADDI.rrel10515
def g137 : Cert (base vs cs) := Cert.minRel 137 relSum137_7 PerforatedGridProofFrameADDI.tr6446 PerforatedGridProofFrameADDI.tr6466 PerforatedGridProofFrameADDI.tr6511 (by rfl) PerforatedGridProofFrameADDI.rrel10591
def relSum138_0 : Cert (base vs cs) := Cert.plusRel relZero (input 138) PerforatedGridProofFrameADDI.tr141 PerforatedGridProofFrameADDI.rrel10592
def relSum138_1 : Cert (base vs cs) := Cert.plusRel relSum138_0 (input 308) PerforatedGridProofFrameADDI.tr6512 PerforatedGridProofFrameADDI.rrel10595
def relSum138_2 : Cert (base vs cs) := Cert.plusRel relSum138_1 (input 309) PerforatedGridProofFrameADDI.tr6517 PerforatedGridProofFrameADDI.rrel10604
def relSum138_3 : Cert (base vs cs) := Cert.plusRel relSum138_2 (input 576) PerforatedGridProofFrameADDI.tr6518 PerforatedGridProofFrameADDI.rrel10610
def relSum138_4 : Cert (base vs cs) := Cert.plusRel relSum138_3 (input 606) PerforatedGridProofFrameADDI.tr6521 PerforatedGridProofFrameADDI.rrel10614
def relSum138_5 : Cert (base vs cs) := Cert.plusRel relSum138_4 (input 607) PerforatedGridProofFrameADDI.tr6524 PerforatedGridProofFrameADDI.rrel10617
def relSum138_6 : Cert (base vs cs) := Cert.plusRel relSum138_5 (g40) PerforatedGridProofFrameADDI.tr6543 PerforatedGridProofFrameADDI.rrel10647
def relSum138_7 : Cert (base vs cs) := Cert.plusRel relSum138_6 (g41) PerforatedGridProofFrameADDI.tr6597 PerforatedGridProofFrameADDI.rrel10740
def g138 : Cert (base vs cs) := Cert.minRel 138 relSum138_7 PerforatedGridProofFrameADDI.tr6590 PerforatedGridProofFrameADDI.tr6596 PerforatedGridProofFrameADDI.tr6638 (by rfl) PerforatedGridProofFrameADDI.rrel10800
def relSum139_0 : Cert (base vs cs) := Cert.plusRel relZero (input 139) PerforatedGridProofFrameADDI.tr142 PerforatedGridProofFrameADDI.rrel10801
def relSum139_1 : Cert (base vs cs) := Cert.plusRel relSum139_0 (input 310) PerforatedGridProofFrameADDI.tr6639 PerforatedGridProofFrameADDI.rrel10804
def relSum139_2 : Cert (base vs cs) := Cert.plusRel relSum139_1 (input 311) PerforatedGridProofFrameADDI.tr6644 PerforatedGridProofFrameADDI.rrel10813
def relSum139_3 : Cert (base vs cs) := Cert.plusRel relSum139_2 (input 581) PerforatedGridProofFrameADDI.tr6645 PerforatedGridProofFrameADDI.rrel10819
def relSum139_4 : Cert (base vs cs) := Cert.plusRel relSum139_3 (input 609) PerforatedGridProofFrameADDI.tr6648 PerforatedGridProofFrameADDI.rrel10823
def relSum139_5 : Cert (base vs cs) := Cert.plusRel relSum139_4 (input 610) PerforatedGridProofFrameADDI.tr6651 PerforatedGridProofFrameADDI.rrel10826
def relSum139_6 : Cert (base vs cs) := Cert.plusRel relSum139_5 (g42) PerforatedGridProofFrameADDI.tr6670 PerforatedGridProofFrameADDI.rrel10856
def relSum139_7 : Cert (base vs cs) := Cert.plusRel relSum139_6 (g43) PerforatedGridProofFrameADDI.tr6724 PerforatedGridProofFrameADDI.rrel10949
def g139 : Cert (base vs cs) := Cert.minRel 139 relSum139_7 PerforatedGridProofFrameADDI.tr6717 PerforatedGridProofFrameADDI.tr6723 PerforatedGridProofFrameADDI.tr6765 (by rfl) PerforatedGridProofFrameADDI.rrel11009
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum140_0 : Cert (base vs cs) := Cert.plusRel relZero (input 140) PerforatedGridProofFrameADDI.tr143 PerforatedGridProofFrameADDI.rrel11010
def relSum140_1 : Cert (base vs cs) := Cert.plusRel relSum140_0 (input 312) PerforatedGridProofFrameADDI.tr6766 PerforatedGridProofFrameADDI.rrel11013
def relSum140_2 : Cert (base vs cs) := Cert.plusRel relSum140_1 (input 313) PerforatedGridProofFrameADDI.tr6771 PerforatedGridProofFrameADDI.rrel11021
def relSum140_3 : Cert (base vs cs) := Cert.plusRel relSum140_2 (input 586) PerforatedGridProofFrameADDI.tr6772 PerforatedGridProofFrameADDI.rrel11027
def relSum140_4 : Cert (base vs cs) := Cert.plusRel relSum140_3 (input 612) PerforatedGridProofFrameADDI.tr6775 PerforatedGridProofFrameADDI.rrel11031
def relSum140_5 : Cert (base vs cs) := Cert.plusRel relSum140_4 (input 613) PerforatedGridProofFrameADDI.tr6778 PerforatedGridProofFrameADDI.rrel11034
def relSum140_6 : Cert (base vs cs) := Cert.plusRel relSum140_5 (g44) PerforatedGridProofFrameADDI.tr6797 PerforatedGridProofFrameADDI.rrel11064
def relSum140_7 : Cert (base vs cs) := Cert.plusRel relSum140_6 (g45) PerforatedGridProofFrameADDI.tr6851 PerforatedGridProofFrameADDI.rrel11156
def g140 : Cert (base vs cs) := Cert.minRel 140 relSum140_7 PerforatedGridProofFrameADDI.tr6844 PerforatedGridProofFrameADDI.tr6850 PerforatedGridProofFrameADDI.tr6892 (by rfl) PerforatedGridProofFrameADDI.rrel11216
def relSum141_0 : Cert (base vs cs) := Cert.plusRel relZero (input 141) PerforatedGridProofFrameADDI.tr144 PerforatedGridProofFrameADDI.rrel11217
def relSum141_1 : Cert (base vs cs) := Cert.plusRel relSum141_0 (input 357) PerforatedGridProofFrameADDI.tr6893 PerforatedGridProofFrameADDI.rrel11220
def relSum141_2 : Cert (base vs cs) := Cert.plusRel relSum141_1 (input 366) PerforatedGridProofFrameADDI.tr6896 PerforatedGridProofFrameADDI.rrel11227
def relSum141_3 : Cert (base vs cs) := Cert.plusRel relSum141_2 (input 669) PerforatedGridProofFrameADDI.tr6897 PerforatedGridProofFrameADDI.rrel11231
def relSum141_4 : Cert (base vs cs) := Cert.plusRel relSum141_3 (input 671) PerforatedGridProofFrameADDI.tr6899 PerforatedGridProofFrameADDI.rrel11233
def relSum141_5 : Cert (base vs cs) := Cert.plusRel relSum141_4 (input 672) PerforatedGridProofFrameADDI.tr6903 PerforatedGridProofFrameADDI.rrel11238
def relSum141_6 : Cert (base vs cs) := Cert.plusRel relSum141_5 (g48) PerforatedGridProofFrameADDI.tr6922 PerforatedGridProofFrameADDI.rrel11268
def relSum141_7 : Cert (base vs cs) := Cert.plusRel relSum141_6 (g49) PerforatedGridProofFrameADDI.tr6969 PerforatedGridProofFrameADDI.rrel11348
def g141 : Cert (base vs cs) := Cert.minRel 141 relSum141_7 PerforatedGridProofFrameADDI.tr6962 PerforatedGridProofFrameADDI.tr6968 PerforatedGridProofFrameADDI.tr7007 (by rfl) PerforatedGridProofFrameADDI.rrel11396
def relSum142_0 : Cert (base vs cs) := Cert.plusRel relZero (input 142) PerforatedGridProofFrameADDI.tr145 PerforatedGridProofFrameADDI.rrel11397
def relSum142_1 : Cert (base vs cs) := Cert.plusRel relSum142_0 (input 363) PerforatedGridProofFrameADDI.tr7008 PerforatedGridProofFrameADDI.rrel11400
def relSum142_2 : Cert (base vs cs) := Cert.plusRel relSum142_1 (input 375) PerforatedGridProofFrameADDI.tr7011 PerforatedGridProofFrameADDI.rrel11407
def relSum142_3 : Cert (base vs cs) := Cert.plusRel relSum142_2 (input 679) PerforatedGridProofFrameADDI.tr7012 PerforatedGridProofFrameADDI.rrel11411
def relSum142_4 : Cert (base vs cs) := Cert.plusRel relSum142_3 (input 681) PerforatedGridProofFrameADDI.tr7014 PerforatedGridProofFrameADDI.rrel11413
def relSum142_5 : Cert (base vs cs) := Cert.plusRel relSum142_4 (input 682) PerforatedGridProofFrameADDI.tr7018 PerforatedGridProofFrameADDI.rrel11418
def relSum142_6 : Cert (base vs cs) := Cert.plusRel relSum142_5 (g52) PerforatedGridProofFrameADDI.tr7037 PerforatedGridProofFrameADDI.rrel11448
def relSum142_7 : Cert (base vs cs) := Cert.plusRel relSum142_6 (g53) PerforatedGridProofFrameADDI.tr7084 PerforatedGridProofFrameADDI.rrel11528
def g142 : Cert (base vs cs) := Cert.minRel 142 relSum142_7 PerforatedGridProofFrameADDI.tr7077 PerforatedGridProofFrameADDI.tr7083 PerforatedGridProofFrameADDI.tr7122 (by rfl) PerforatedGridProofFrameADDI.rrel11576
def relSum143_0 : Cert (base vs cs) := Cert.plusRel relZero (input 143) PerforatedGridProofFrameADDI.tr146 PerforatedGridProofFrameADDI.rrel11577
def relSum143_1 : Cert (base vs cs) := Cert.plusRel relSum143_0 (input 386) PerforatedGridProofFrameADDI.tr7123 PerforatedGridProofFrameADDI.rrel11580
def relSum143_2 : Cert (base vs cs) := Cert.plusRel relSum143_1 (input 398) PerforatedGridProofFrameADDI.tr7126 PerforatedGridProofFrameADDI.rrel11587
def relSum143_3 : Cert (base vs cs) := Cert.plusRel relSum143_2 (input 708) PerforatedGridProofFrameADDI.tr7127 PerforatedGridProofFrameADDI.rrel11591
def relSum143_4 : Cert (base vs cs) := Cert.plusRel relSum143_3 (input 710) PerforatedGridProofFrameADDI.tr7129 PerforatedGridProofFrameADDI.rrel11593
def relSum143_5 : Cert (base vs cs) := Cert.plusRel relSum143_4 (input 711) PerforatedGridProofFrameADDI.tr7133 PerforatedGridProofFrameADDI.rrel11598
def relSum143_6 : Cert (base vs cs) := Cert.plusRel relSum143_5 (g54) PerforatedGridProofFrameADDI.tr7152 PerforatedGridProofFrameADDI.rrel11628
def relSum143_7 : Cert (base vs cs) := Cert.plusRel relSum143_6 (g55) PerforatedGridProofFrameADDI.tr7199 PerforatedGridProofFrameADDI.rrel11708
def g143 : Cert (base vs cs) := Cert.minRel 143 relSum143_7 PerforatedGridProofFrameADDI.tr7192 PerforatedGridProofFrameADDI.tr7198 PerforatedGridProofFrameADDI.tr7237 (by rfl) PerforatedGridProofFrameADDI.rrel11756
def relSum144_0 : Cert (base vs cs) := Cert.plusRel relZero (input 144) PerforatedGridProofFrameADDI.tr147 PerforatedGridProofFrameADDI.rrel11757
def relSum144_1 : Cert (base vs cs) := Cert.plusRel relSum144_0 (input 395) PerforatedGridProofFrameADDI.tr7238 PerforatedGridProofFrameADDI.rrel11760
def relSum144_2 : Cert (base vs cs) := Cert.plusRel relSum144_1 (input 413) PerforatedGridProofFrameADDI.tr7241 PerforatedGridProofFrameADDI.rrel11767
def relSum144_3 : Cert (base vs cs) := Cert.plusRel relSum144_2 (input 723) PerforatedGridProofFrameADDI.tr7242 PerforatedGridProofFrameADDI.rrel11771
def relSum144_4 : Cert (base vs cs) := Cert.plusRel relSum144_3 (input 725) PerforatedGridProofFrameADDI.tr7244 PerforatedGridProofFrameADDI.rrel11773
def relSum144_5 : Cert (base vs cs) := Cert.plusRel relSum144_4 (input 726) PerforatedGridProofFrameADDI.tr7248 PerforatedGridProofFrameADDI.rrel11778
def relSum144_6 : Cert (base vs cs) := Cert.plusRel relSum144_5 (g58) PerforatedGridProofFrameADDI.tr7267 PerforatedGridProofFrameADDI.rrel11808
def relSum144_7 : Cert (base vs cs) := Cert.plusRel relSum144_6 (g59) PerforatedGridProofFrameADDI.tr7314 PerforatedGridProofFrameADDI.rrel11888
def g144 : Cert (base vs cs) := Cert.minRel 144 relSum144_7 PerforatedGridProofFrameADDI.tr7307 PerforatedGridProofFrameADDI.tr7313 PerforatedGridProofFrameADDI.tr7352 (by rfl) PerforatedGridProofFrameADDI.rrel11936
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum145_0 : Cert (base vs cs) := Cert.plusRel relZero (input 145) PerforatedGridProofFrameADDI.tr148 PerforatedGridProofFrameADDI.rrel11937
def relSum145_1 : Cert (base vs cs) := Cert.plusRel relSum145_0 (input 428) PerforatedGridProofFrameADDI.tr7353 PerforatedGridProofFrameADDI.rrel11940
def relSum145_2 : Cert (base vs cs) := Cert.plusRel relSum145_1 (input 446) PerforatedGridProofFrameADDI.tr7356 PerforatedGridProofFrameADDI.rrel11947
def relSum145_3 : Cert (base vs cs) := Cert.plusRel relSum145_2 (input 770) PerforatedGridProofFrameADDI.tr7357 PerforatedGridProofFrameADDI.rrel11951
def relSum145_4 : Cert (base vs cs) := Cert.plusRel relSum145_3 (input 772) PerforatedGridProofFrameADDI.tr7359 PerforatedGridProofFrameADDI.rrel11953
def relSum145_5 : Cert (base vs cs) := Cert.plusRel relSum145_4 (input 773) PerforatedGridProofFrameADDI.tr7363 PerforatedGridProofFrameADDI.rrel11958
def relSum145_6 : Cert (base vs cs) := Cert.plusRel relSum145_5 (g61) PerforatedGridProofFrameADDI.tr7382 PerforatedGridProofFrameADDI.rrel11988
def relSum145_7 : Cert (base vs cs) := Cert.plusRel relSum145_6 (g62) PerforatedGridProofFrameADDI.tr7429 PerforatedGridProofFrameADDI.rrel12068
def g145 : Cert (base vs cs) := Cert.minRel 145 relSum145_7 PerforatedGridProofFrameADDI.tr7422 PerforatedGridProofFrameADDI.tr7428 PerforatedGridProofFrameADDI.tr7467 (by rfl) PerforatedGridProofFrameADDI.rrel12116
def relSum146_0 : Cert (base vs cs) := Cert.plusRel relZero (input 146) PerforatedGridProofFrameADDI.tr149 PerforatedGridProofFrameADDI.rrel12117
def relSum146_1 : Cert (base vs cs) := Cert.plusRel relSum146_0 (input 443) PerforatedGridProofFrameADDI.tr7468 PerforatedGridProofFrameADDI.rrel12120
def relSum146_2 : Cert (base vs cs) := Cert.plusRel relSum146_1 (input 455) PerforatedGridProofFrameADDI.tr7471 PerforatedGridProofFrameADDI.rrel12127
def relSum146_3 : Cert (base vs cs) := Cert.plusRel relSum146_2 (input 792) PerforatedGridProofFrameADDI.tr7472 PerforatedGridProofFrameADDI.rrel12131
def relSum146_4 : Cert (base vs cs) := Cert.plusRel relSum146_3 (input 794) PerforatedGridProofFrameADDI.tr7474 PerforatedGridProofFrameADDI.rrel12133
def relSum146_5 : Cert (base vs cs) := Cert.plusRel relSum146_4 (input 795) PerforatedGridProofFrameADDI.tr7478 PerforatedGridProofFrameADDI.rrel12138
def relSum146_6 : Cert (base vs cs) := Cert.plusRel relSum146_5 (g63) PerforatedGridProofFrameADDI.tr7497 PerforatedGridProofFrameADDI.rrel12168
def relSum146_7 : Cert (base vs cs) := Cert.plusRel relSum146_6 (g64) PerforatedGridProofFrameADDI.tr7544 PerforatedGridProofFrameADDI.rrel12248
def g146 : Cert (base vs cs) := Cert.minRel 146 relSum146_7 PerforatedGridProofFrameADDI.tr7537 PerforatedGridProofFrameADDI.tr7543 PerforatedGridProofFrameADDI.tr7582 (by rfl) PerforatedGridProofFrameADDI.rrel12296
def relSum147_0 : Cert (base vs cs) := Cert.plusRel relZero (input 147) PerforatedGridProofFrameADDI.tr150 PerforatedGridProofFrameADDI.rrel12297
def relSum147_1 : Cert (base vs cs) := Cert.plusRel relSum147_0 (input 466) PerforatedGridProofFrameADDI.tr7583 PerforatedGridProofFrameADDI.rrel12300
def relSum147_2 : Cert (base vs cs) := Cert.plusRel relSum147_1 (input 478) PerforatedGridProofFrameADDI.tr7586 PerforatedGridProofFrameADDI.rrel12307
def relSum147_3 : Cert (base vs cs) := Cert.plusRel relSum147_2 (input 823) PerforatedGridProofFrameADDI.tr7587 PerforatedGridProofFrameADDI.rrel12311
def relSum147_4 : Cert (base vs cs) := Cert.plusRel relSum147_3 (input 825) PerforatedGridProofFrameADDI.tr7589 PerforatedGridProofFrameADDI.rrel12313
def relSum147_5 : Cert (base vs cs) := Cert.plusRel relSum147_4 (input 826) PerforatedGridProofFrameADDI.tr7593 PerforatedGridProofFrameADDI.rrel12318
def relSum147_6 : Cert (base vs cs) := Cert.plusRel relSum147_5 (g65) PerforatedGridProofFrameADDI.tr7612 PerforatedGridProofFrameADDI.rrel12348
def relSum147_7 : Cert (base vs cs) := Cert.plusRel relSum147_6 (g66) PerforatedGridProofFrameADDI.tr7659 PerforatedGridProofFrameADDI.rrel12425
def g147 : Cert (base vs cs) := Cert.minRel 147 relSum147_7 PerforatedGridProofFrameADDI.tr7652 PerforatedGridProofFrameADDI.tr7658 PerforatedGridProofFrameADDI.tr7697 (by rfl) PerforatedGridProofFrameADDI.rrel12472
def relSum148_0 : Cert (base vs cs) := Cert.plusRel relZero (input 148) PerforatedGridProofFrameADDI.tr151 PerforatedGridProofFrameADDI.rrel12473
def relSum148_1 : Cert (base vs cs) := Cert.plusRel relSum148_0 (input 475) PerforatedGridProofFrameADDI.tr7698 PerforatedGridProofFrameADDI.rrel12476
def relSum148_2 : Cert (base vs cs) := Cert.plusRel relSum148_1 (input 481) PerforatedGridProofFrameADDI.tr7701 PerforatedGridProofFrameADDI.rrel12483
def relSum148_3 : Cert (base vs cs) := Cert.plusRel relSum148_2 (input 833) PerforatedGridProofFrameADDI.tr7702 PerforatedGridProofFrameADDI.rrel12487
def relSum148_4 : Cert (base vs cs) := Cert.plusRel relSum148_3 (input 835) PerforatedGridProofFrameADDI.tr7704 PerforatedGridProofFrameADDI.rrel12489
def relSum148_5 : Cert (base vs cs) := Cert.plusRel relSum148_4 (input 836) PerforatedGridProofFrameADDI.tr7708 PerforatedGridProofFrameADDI.rrel12494
def relSum148_6 : Cert (base vs cs) := Cert.plusRel relSum148_5 (g67) PerforatedGridProofFrameADDI.tr7727 PerforatedGridProofFrameADDI.rrel12524
def relSum148_7 : Cert (base vs cs) := Cert.plusRel relSum148_6 (g68) PerforatedGridProofFrameADDI.tr7774 PerforatedGridProofFrameADDI.rrel12601
def g148 : Cert (base vs cs) := Cert.minRel 148 relSum148_7 PerforatedGridProofFrameADDI.tr7767 PerforatedGridProofFrameADDI.tr7773 PerforatedGridProofFrameADDI.tr7812 (by rfl) PerforatedGridProofFrameADDI.rrel12648
def relSum149_0 : Cert (base vs cs) := Cert.plusRel relZero (input 149) PerforatedGridProofFrameADDI.tr152 PerforatedGridProofFrameADDI.rrel12649
def relSum149_1 : Cert (base vs cs) := Cert.plusRel relSum149_0 (input 520) PerforatedGridProofFrameADDI.tr7813 PerforatedGridProofFrameADDI.rrel12652
def relSum149_2 : Cert (base vs cs) := Cert.plusRel relSum149_1 (input 521) PerforatedGridProofFrameADDI.tr7818 PerforatedGridProofFrameADDI.rrel12661
def relSum149_3 : Cert (base vs cs) := Cert.plusRel relSum149_2 (input 869) PerforatedGridProofFrameADDI.tr7819 PerforatedGridProofFrameADDI.rrel12667
def relSum149_4 : Cert (base vs cs) := Cert.plusRel relSum149_3 (input 903) PerforatedGridProofFrameADDI.tr7822 PerforatedGridProofFrameADDI.rrel12671
def relSum149_5 : Cert (base vs cs) := Cert.plusRel relSum149_4 (input 904) PerforatedGridProofFrameADDI.tr7825 PerforatedGridProofFrameADDI.rrel12674
def relSum149_6 : Cert (base vs cs) := Cert.plusRel relSum149_5 (g73) PerforatedGridProofFrameADDI.tr7844 PerforatedGridProofFrameADDI.rrel12704
def relSum149_7 : Cert (base vs cs) := Cert.plusRel relSum149_6 (g74) PerforatedGridProofFrameADDI.tr7898 PerforatedGridProofFrameADDI.rrel12797
def g149 : Cert (base vs cs) := Cert.minRel 149 relSum149_7 PerforatedGridProofFrameADDI.tr7891 PerforatedGridProofFrameADDI.tr7897 PerforatedGridProofFrameADDI.tr7939 (by rfl) PerforatedGridProofFrameADDI.rrel12857
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum150_0 : Cert (base vs cs) := Cert.plusRel relZero (input 150) PerforatedGridProofFrameADDI.tr153 PerforatedGridProofFrameADDI.rrel12858
def relSum150_1 : Cert (base vs cs) := Cert.plusRel relSum150_0 (input 522) PerforatedGridProofFrameADDI.tr7940 PerforatedGridProofFrameADDI.rrel12861
def relSum150_2 : Cert (base vs cs) := Cert.plusRel relSum150_1 (input 523) PerforatedGridProofFrameADDI.tr7945 PerforatedGridProofFrameADDI.rrel12870
def relSum150_3 : Cert (base vs cs) := Cert.plusRel relSum150_2 (input 874) PerforatedGridProofFrameADDI.tr7946 PerforatedGridProofFrameADDI.rrel12876
def relSum150_4 : Cert (base vs cs) := Cert.plusRel relSum150_3 (input 906) PerforatedGridProofFrameADDI.tr7949 PerforatedGridProofFrameADDI.rrel12880
def relSum150_5 : Cert (base vs cs) := Cert.plusRel relSum150_4 (input 907) PerforatedGridProofFrameADDI.tr7952 PerforatedGridProofFrameADDI.rrel12883
def relSum150_6 : Cert (base vs cs) := Cert.plusRel relSum150_5 (g75) PerforatedGridProofFrameADDI.tr7971 PerforatedGridProofFrameADDI.rrel12913
def relSum150_7 : Cert (base vs cs) := Cert.plusRel relSum150_6 (g76) PerforatedGridProofFrameADDI.tr8025 PerforatedGridProofFrameADDI.rrel13006
def g150 : Cert (base vs cs) := Cert.minRel 150 relSum150_7 PerforatedGridProofFrameADDI.tr8018 PerforatedGridProofFrameADDI.tr8024 PerforatedGridProofFrameADDI.tr8066 (by rfl) PerforatedGridProofFrameADDI.rrel13066
def relSum151_0 : Cert (base vs cs) := Cert.plusRel relZero (input 151) PerforatedGridProofFrameADDI.tr154 PerforatedGridProofFrameADDI.rrel13067
def relSum151_1 : Cert (base vs cs) := Cert.plusRel relSum151_0 (input 524) PerforatedGridProofFrameADDI.tr8067 PerforatedGridProofFrameADDI.rrel13070
def relSum151_2 : Cert (base vs cs) := Cert.plusRel relSum151_1 (input 525) PerforatedGridProofFrameADDI.tr8072 PerforatedGridProofFrameADDI.rrel13079
def relSum151_3 : Cert (base vs cs) := Cert.plusRel relSum151_2 (input 879) PerforatedGridProofFrameADDI.tr8073 PerforatedGridProofFrameADDI.rrel13085
def relSum151_4 : Cert (base vs cs) := Cert.plusRel relSum151_3 (input 909) PerforatedGridProofFrameADDI.tr8076 PerforatedGridProofFrameADDI.rrel13089
def relSum151_5 : Cert (base vs cs) := Cert.plusRel relSum151_4 (input 910) PerforatedGridProofFrameADDI.tr8079 PerforatedGridProofFrameADDI.rrel13092
def relSum151_6 : Cert (base vs cs) := Cert.plusRel relSum151_5 (g77) PerforatedGridProofFrameADDI.tr8098 PerforatedGridProofFrameADDI.rrel13122
def relSum151_7 : Cert (base vs cs) := Cert.plusRel relSum151_6 (g78) PerforatedGridProofFrameADDI.tr8152 PerforatedGridProofFrameADDI.rrel13215
def g151 : Cert (base vs cs) := Cert.minRel 151 relSum151_7 PerforatedGridProofFrameADDI.tr8145 PerforatedGridProofFrameADDI.tr8151 PerforatedGridProofFrameADDI.tr8193 (by rfl) PerforatedGridProofFrameADDI.rrel13275
def relSum152_0 : Cert (base vs cs) := Cert.plusRel relZero (input 152) PerforatedGridProofFrameADDI.tr155 PerforatedGridProofFrameADDI.rrel13276
def relSum152_1 : Cert (base vs cs) := Cert.plusRel relSum152_0 (input 526) PerforatedGridProofFrameADDI.tr8194 PerforatedGridProofFrameADDI.rrel13279
def relSum152_2 : Cert (base vs cs) := Cert.plusRel relSum152_1 (input 527) PerforatedGridProofFrameADDI.tr8199 PerforatedGridProofFrameADDI.rrel13287
def relSum152_3 : Cert (base vs cs) := Cert.plusRel relSum152_2 (input 884) PerforatedGridProofFrameADDI.tr8200 PerforatedGridProofFrameADDI.rrel13293
def relSum152_4 : Cert (base vs cs) := Cert.plusRel relSum152_3 (input 912) PerforatedGridProofFrameADDI.tr8203 PerforatedGridProofFrameADDI.rrel13297
def relSum152_5 : Cert (base vs cs) := Cert.plusRel relSum152_4 (input 913) PerforatedGridProofFrameADDI.tr8206 PerforatedGridProofFrameADDI.rrel13300
def relSum152_6 : Cert (base vs cs) := Cert.plusRel relSum152_5 (g79) PerforatedGridProofFrameADDI.tr8226 PerforatedGridProofFrameADDI.rrel13331
def relSum152_7 : Cert (base vs cs) := Cert.plusRel relSum152_6 (g80) PerforatedGridProofFrameADDI.tr8275 PerforatedGridProofFrameADDI.rrel13437
def g152 : Cert (base vs cs) := Cert.minRel 152 relSum152_7 PerforatedGridProofFrameADDI.tr8266 PerforatedGridProofFrameADDI.tr8274 PerforatedGridProofFrameADDI.tr8305 (by rfl) PerforatedGridProofFrameADDI.rrel13502
def relSum153_0 : Cert (base vs cs) := Cert.plusRel relZero (input 153) PerforatedGridProofFrameADDI.tr156 PerforatedGridProofFrameADDI.rrel13503
def relSum153_1 : Cert (base vs cs) := Cert.plusRel relSum153_0 (input 528) PerforatedGridProofFrameADDI.tr8306 PerforatedGridProofFrameADDI.rrel13507
def relSum153_2 : Cert (base vs cs) := Cert.plusRel relSum153_1 (input 529) PerforatedGridProofFrameADDI.tr8311 PerforatedGridProofFrameADDI.rrel13517
def relSum153_3 : Cert (base vs cs) := Cert.plusRel relSum153_2 (input 889) PerforatedGridProofFrameADDI.tr8313 PerforatedGridProofFrameADDI.rrel13524
def relSum153_4 : Cert (base vs cs) := Cert.plusRel relSum153_3 (input 915) PerforatedGridProofFrameADDI.tr8316 PerforatedGridProofFrameADDI.rrel13528
def relSum153_5 : Cert (base vs cs) := Cert.plusRel relSum153_4 (input 916) PerforatedGridProofFrameADDI.tr8320 PerforatedGridProofFrameADDI.rrel13533
def relSum153_6 : Cert (base vs cs) := Cert.plusRel relSum153_5 (g81) PerforatedGridProofFrameADDI.tr8335 PerforatedGridProofFrameADDI.rrel13552
def relSum153_7 : Cert (base vs cs) := Cert.plusRel relSum153_6 (g82) PerforatedGridProofFrameADDI.tr8376 PerforatedGridProofFrameADDI.rrel13605
def g153 : Cert (base vs cs) := Cert.minRel 153 relSum153_7 PerforatedGridProofFrameADDI.tr8370 PerforatedGridProofFrameADDI.tr8375 PerforatedGridProofFrameADDI.tr8382 (by rfl) PerforatedGridProofFrameADDI.rrel13644
def relSum154_0 : Cert (base vs cs) := Cert.plusRel relZero (input 154) PerforatedGridProofFrameADDI.tr157 PerforatedGridProofFrameADDI.rrel13645
def relSum154_1 : Cert (base vs cs) := Cert.plusRel relSum154_0 (input 590) PerforatedGridProofFrameADDI.tr8383 PerforatedGridProofFrameADDI.rrel13646
def relSum154_2 : Cert (base vs cs) := Cert.plusRel relSum154_1 (input 591) PerforatedGridProofFrameADDI.tr8384 PerforatedGridProofFrameADDI.rrel13647
def relSum154_3 : Cert (base vs cs) := Cert.plusRel relSum154_2 (g46) PerforatedGridProofFrameADDI.tr8390 PerforatedGridProofFrameADDI.rrel13659
def relSum154_4 : Cert (base vs cs) := Cert.plusRel relSum154_3 (g91) PerforatedGridProofFrameADDI.tr8433 PerforatedGridProofFrameADDI.rrel13764
def g154 : Cert (base vs cs) := Cert.minRel 154 relSum154_4 PerforatedGridProofFrameADDI.tr8423 PerforatedGridProofFrameADDI.tr8432 PerforatedGridProofFrameADDI.tr8442 (by rfl) PerforatedGridProofFrameADDI.rrel13847
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum155_0 : Cert (base vs cs) := Cert.plusRel relZero (input 155) PerforatedGridProofFrameADDI.tr158 PerforatedGridProofFrameADDI.rrel13848
def relSum155_1 : Cert (base vs cs) := Cert.plusRel relSum155_0 (g154) PerforatedGridProofFrameADDI.tr8453 PerforatedGridProofFrameADDI.rrel13896
def g155 : Cert (base vs cs) := Cert.minRel 155 relSum155_1 PerforatedGridProofFrameADDI.tr8441 PerforatedGridProofFrameADDI.tr8452 PerforatedGridProofFrameADDI.tr8461 (by rfl) PerforatedGridProofFrameADDI.rrel13959
def relSum156_0 : Cert (base vs cs) := Cert.plusRel relZero (input 156) PerforatedGridProofFrameADDI.tr159 PerforatedGridProofFrameADDI.rrel13960
def relSum156_1 : Cert (base vs cs) := Cert.plusRel relSum156_0 (input 616) PerforatedGridProofFrameADDI.tr8463 PerforatedGridProofFrameADDI.rrel13962
def relSum156_2 : Cert (base vs cs) := Cert.plusRel relSum156_1 (g47) PerforatedGridProofFrameADDI.tr8466 PerforatedGridProofFrameADDI.rrel13969
def relSum156_3 : Cert (base vs cs) := Cert.plusRel relSum156_2 (g155) PerforatedGridProofFrameADDI.tr8517 PerforatedGridProofFrameADDI.rrel14067
def g156 : Cert (base vs cs) := Cert.minRel 156 relSum156_3 PerforatedGridProofFrameADDI.tr8496 PerforatedGridProofFrameADDI.tr8516 PerforatedGridProofFrameADDI.tr8532 (by rfl) PerforatedGridProofFrameADDI.rrel14178
def relSum157_0 : Cert (base vs cs) := Cert.plusRel relZero (input 157) PerforatedGridProofFrameADDI.tr160 PerforatedGridProofFrameADDI.rrel14179
def relSum157_1 : Cert (base vs cs) := Cert.plusRel relSum157_0 (input 645) PerforatedGridProofFrameADDI.tr8533 PerforatedGridProofFrameADDI.rrel14180
def relSum157_2 : Cert (base vs cs) := Cert.plusRel relSum157_1 (g156) PerforatedGridProofFrameADDI.tr8544 PerforatedGridProofFrameADDI.rrel14234
def g157 : Cert (base vs cs) := Cert.minRel 157 relSum157_2 PerforatedGridProofFrameADDI.tr8531 PerforatedGridProofFrameADDI.tr8543 PerforatedGridProofFrameADDI.tr8568 (by rfl) PerforatedGridProofFrameADDI.rrel14299
def relSum158_0 : Cert (base vs cs) := Cert.plusRel relZero (input 158) PerforatedGridProofFrameADDI.tr161 PerforatedGridProofFrameADDI.rrel14300
def relSum158_1 : Cert (base vs cs) := Cert.plusRel relSum158_0 (input 850) PerforatedGridProofFrameADDI.tr8569 PerforatedGridProofFrameADDI.rrel14301
def relSum158_2 : Cert (base vs cs) := Cert.plusRel relSum158_1 (input 851) PerforatedGridProofFrameADDI.tr8570 PerforatedGridProofFrameADDI.rrel14302
def relSum158_3 : Cert (base vs cs) := Cert.plusRel relSum158_2 (g69) PerforatedGridProofFrameADDI.tr8575 PerforatedGridProofFrameADDI.rrel14313
def relSum158_4 : Cert (base vs cs) := Cert.plusRel relSum158_3 (g133) PerforatedGridProofFrameADDI.tr8628 PerforatedGridProofFrameADDI.rrel14437
def g158 : Cert (base vs cs) := Cert.minRel 158 relSum158_4 PerforatedGridProofFrameADDI.tr8619 PerforatedGridProofFrameADDI.tr8627 PerforatedGridProofFrameADDI.tr8637 (by rfl) PerforatedGridProofFrameADDI.rrel14535
def relSum159_0 : Cert (base vs cs) := Cert.plusRel relZero (input 159) PerforatedGridProofFrameADDI.tr162 PerforatedGridProofFrameADDI.rrel14536
def relSum159_1 : Cert (base vs cs) := Cert.plusRel relSum159_0 (g158) PerforatedGridProofFrameADDI.tr8651 PerforatedGridProofFrameADDI.rrel14593
def g159 : Cert (base vs cs) := Cert.minRel 159 relSum159_1 PerforatedGridProofFrameADDI.tr8636 PerforatedGridProofFrameADDI.tr8650 PerforatedGridProofFrameADDI.tr8659 (by rfl) PerforatedGridProofFrameADDI.rrel14676
end PerforatedGridProofFrameADDR

end
