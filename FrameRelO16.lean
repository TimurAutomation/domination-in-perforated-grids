module

public import FrameRelO15

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr278 : Tree := .node 275 tr0 tr2
theorem rrel21494 : Rel false tr0 tr278 tr278 := relComm false tr278 tr0 tr278 (relLeft false 275 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum275_0 : Cert (base vs cs) := Cert.plusRel relZero (input 275) tr278 rrel21494
def tr17988 : Tree := .node 275 tr17986 tr17983
theorem rrel21495 : Rel false tr17081 tr0 tr17081 := relLeft false 277 tr16901 tr17072 tr0 tr16901 tr17072 rrel20110 rrel20262
theorem rrel21496 : Rel false tr0 tr17986 tr17986 := relComm false tr17986 tr0 tr17986 (relLeft false 276 tr17969 tr17081 tr0 tr17969 tr17081 rrel21472 rrel21495)
theorem rrel21497 : Rel false tr2 tr17974 tr17983 := relComm false tr17974 tr2 tr17983 (relLeft false 276 tr17972 tr17973 tr2 tr17981 tr17982 rrel21481 rrel21482)
theorem rrel21498 : Rel false tr278 tr17987 tr17988 := relBoth false 275 tr0 tr2 tr17986 tr17974 tr17986 tr17983 rrel21496 rrel21497
def relSum275_1 : Cert (base vs cs) := Cert.plusRel relSum275_0 (g274) tr17988 rrel21498
theorem rrel21499 : Rel true tr17754 tr16877 tr16877 := relLeftSame true 278 tr16870 tr16869 tr16877 tr16877 rrel19827 rrel19483
theorem rrel21500 : Rel true tr17969 tr17981 tr17981 := relBoth true 277 tr17754 tr16882 tr16877 tr16887 tr16877 tr16887 rrel21499 rrel19520
theorem rrel21501 : Rel true tr17072 tr16887 tr16887 := relLeftSame true 278 tr16882 tr16881 tr16887 tr16887 rrel19520 rrel19505
theorem rrel21502 : Rel true tr17081 tr17982 tr17982 := relBoth true 277 tr16901 tr17072 tr16901 tr16887 tr16901 tr16887 rrel19563 rrel21501
theorem rrel21503 : Rel true tr17986 tr17983 tr17983 := relBoth true 276 tr17969 tr17081 tr17981 tr17982 tr17981 tr17982 rrel21500 rrel21502
def g275 : Cert (base vs cs) := Cert.minRel 275 relSum275_1 tr17986 tr17983 tr17983 (by rfl) rrel21503
def tr279 : Tree := .node 276 tr0 tr2
theorem rrel21504 : Rel false tr0 tr279 tr279 := relComm false tr279 tr0 tr279 (relLeft false 276 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum276_0 : Cert (base vs cs) := Cert.plusRel relZero (input 276) tr279 rrel21504
def tr17989 : Tree := .node 276 tr17981 tr17970
theorem rrel21505 : Rel false tr0 tr17981 tr17981 := relComm false tr17981 tr0 tr17981 (relLeft false 277 tr16877 tr16887 tr0 tr16877 tr16887 rrel20072 rrel20077)
theorem rrel21506 : Rel false tr2 tr17982 tr17970 := relComm false tr17982 tr2 tr17970 (relLeft false 277 tr16901 tr16887 tr2 tr16899 tr16882 rrel20310 rrel20321)
theorem rrel21507 : Rel false tr279 tr17983 tr17989 := relBoth false 276 tr0 tr2 tr17981 tr17982 tr17981 tr17970 rrel21505 rrel21506
def relSum276_1 : Cert (base vs cs) := Cert.plusRel relSum276_0 (g275) tr17989 rrel21507
def tr17990 : Tree := .node 277 tr17070 tr16887
theorem rrel21508 : Rel true tr16877 tr16899 tr17070 := relComm true tr16899 tr16877 tr17070 (relLeft true 278 tr16869 tr16876 tr16877 tr16877 tr16876 rrel19483 rrel19783)
theorem rrel21509 : Rel true tr17981 tr17970 tr17990 := relBoth true 277 tr16877 tr16887 tr16899 tr16882 tr17070 tr16887 rrel21508 rrel19692
def g276 : Cert (base vs cs) := Cert.minRel 276 relSum276_1 tr17981 tr17970 tr17990 (by rfl) rrel21509
def tr280 : Tree := .node 277 tr0 tr2
theorem rrel21510 : Rel false tr0 tr280 tr280 := relComm false tr280 tr0 tr280 (relLeft false 277 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum277_0 : Cert (base vs cs) := Cert.plusRel relZero (input 277) tr280 rrel21510
def tr17991 : Tree := .node 277 tr17070 tr16882
theorem rrel21511 : Rel false tr0 tr17070 tr17070 := relComm false tr17070 tr0 tr17070 (relLeft false 278 tr16877 tr16876 tr0 tr16877 tr16876 rrel20072 rrel20071)
theorem rrel21512 : Rel false tr2 tr16887 tr16882 := relComm false tr16887 tr2 tr16882 (relLeft false 279 tr16881 tr16153 tr2 tr16876 tr16881 rrel20292 rrel20299)
theorem rrel21513 : Rel false tr280 tr17990 tr17991 := relBoth false 277 tr0 tr2 tr17070 tr16887 tr17070 tr16882 rrel21511 rrel21512
def relSum277_1 : Cert (base vs cs) := Cert.plusRel relSum277_0 (g276) tr17991 rrel21513
theorem rrel21514 : Rel true tr17070 tr16882 tr16882 := relLeftSame true 278 tr16877 tr16876 tr16882 tr16882 rrel19486 rrel19519
def g277 : Cert (base vs cs) := Cert.minRel 277 relSum277_1 tr17070 tr16882 tr16882 (by rfl) rrel21514
def tr281 : Tree := .node 278 tr0 tr2
theorem rrel21515 : Rel false tr0 tr281 tr281 := relComm false tr281 tr0 tr281 (relLeft false 278 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum278_0 : Cert (base vs cs) := Cert.plusRel relZero (input 278) tr281 rrel21515
def g278 : Cert (base vs cs) := Cert.minRel 278 relSum278_0 tr0 tr2 tr0 (by rfl) rrel4346
def tr282 : Tree := .node 279 tr0 tr2
theorem rrel21516 : Rel false tr0 tr282 tr282 := relComm false tr282 tr0 tr282 (relLeft false 279 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum279_0 : Cert (base vs cs) := Cert.plusRel relZero (input 279) tr282 rrel21516
theorem rrel21517 : Rel false tr0 tr16876 tr16876 := relLeaf false 0 74
theorem rrel21518 : Rel false tr2 tr16881 tr16876 := relLeaf false 1 73
theorem rrel21519 : Rel false tr282 tr16882 tr16876 := relBothSame false 279 tr0 tr2 tr16876 tr16881 tr16876 rrel21517 rrel21518
def relSum279_1 : Cert (base vs cs) := Cert.plusRel relSum279_0 (g277) tr16876 rrel21519
def g279 := relSum279_1
end PerforatedGridProofFrameADDO

end
