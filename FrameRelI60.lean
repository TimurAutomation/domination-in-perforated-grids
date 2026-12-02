module

public import FrameRelI59

@[expose] public section

namespace M11FrameADDI
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum280_0 : Cert (base vs cs) := Cert.plusRel relZero (g279) tr18939 rrel57160
def g280 := relSum280_0
end M11FrameADDI

end
