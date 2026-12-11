module

public import FrameRelaxedBatch6

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum280_0 : Cert (base vs cs) := Cert.plusRel relZero (g37) PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.rrel0
def relSum280_1 : Cert (base vs cs) := Cert.plusRel relSum280_0 (g279) PerforatedGridProofFrameADDI.tr18939 PerforatedGridProofFrameADDI.rrel57160
def g280 := relSum280_1
end PerforatedGridProofFrameADDR

end
