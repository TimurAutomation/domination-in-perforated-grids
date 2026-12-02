module

public import FrameRelaxedBatch6

@[expose] public section

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum280_0 : Cert (base vs cs) := Cert.plusRel relZero (g37) M11FrameADDI.tr0 M11FrameADDI.rrel0
def relSum280_1 : Cert (base vs cs) := Cert.plusRel relSum280_0 (g279) M11FrameADDI.tr18939 M11FrameADDI.rrel57160
def g280 := relSum280_1
end M11FrameADDR

end
