module

public import FrameRelO16

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum280_0 : Cert (base vs cs) := Cert.plusRel relZero (g223) tr0 rrel0
def relSum280_1 : Cert (base vs cs) := Cert.plusRel relSum280_0 (g233) tr0 rrel0
def relSum280_2 : Cert (base vs cs) := Cert.plusRel relSum280_1 (g243) tr0 rrel0
def relSum280_3 : Cert (base vs cs) := Cert.plusRel relSum280_2 (g248) tr0 rrel0
def relSum280_4 : Cert (base vs cs) := Cert.plusRel relSum280_3 (g278) tr0 rrel0
def relSum280_5 : Cert (base vs cs) := Cert.plusRel relSum280_4 (g279) tr16876 rrel21517
def g280 := relSum280_5
end PerforatedGridProofFrameADDO

end
