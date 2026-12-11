module

public import FrameRelI58

@[expose] public section

namespace PerforatedGridProofFrameADDI
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr278 : Tree := .node 275 tr0 tr2
theorem rrel57120 : Rel false tr0 tr278 tr278 := relComm false tr278 tr0 tr278 (relLeft false 275 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum275_0 : Cert (base vs cs) := Cert.plusRel relZero (input 275) tr278 rrel57120
def tr20247 : Tree := .node 277 tr19099 tr18507
def tr20248 : Tree := .node 277 tr18959 tr18507
def tr20249 : Tree := .node 276 tr20247 tr20248
def tr20250 : Tree := .node 275 tr20245 tr20249
theorem rrel57121 : Rel false tr19844 tr0 tr19844 := relLeft false 277 tr19287 tr19324 tr0 tr19287 tr19324 rrel57091 rrel55261
theorem rrel57122 : Rel false tr20240 tr0 tr20240 := relLeft false 278 tr18939 tr18022 tr0 tr18939 tr18022 rrel55160 rrel52172
theorem rrel57123 : Rel false tr20241 tr0 tr20241 := relLeft false 277 tr20240 tr19040 tr0 tr20240 tr19040 rrel57122 rrel55272
theorem rrel57124 : Rel false tr0 tr20245 tr20245 := relComm false tr20245 tr0 tr20245 (relLeft false 276 tr19844 tr20241 tr0 tr19844 tr20241 rrel57121 rrel57123)
theorem rrel57125 : Rel false tr20227 tr2 tr20247 := relLeft false 277 tr19106 tr18024 tr2 tr19099 tr18507 rrel56283 rrel55500
theorem rrel57126 : Rel false tr20228 tr2 tr20248 := relLeft false 277 tr18960 tr18024 tr2 tr18959 tr18507 rrel55517 rrel55500
theorem rrel57127 : Rel false tr2 tr20229 tr20249 := relComm false tr20229 tr2 tr20249 (relLeft false 276 tr20227 tr20228 tr2 tr20247 tr20248 rrel57125 rrel57126)
theorem rrel57128 : Rel false tr278 tr20246 tr20250 := relBoth false 275 tr0 tr2 tr20245 tr20229 tr20245 tr20249 rrel57124 rrel57127
def relSum275_1 : Cert (base vs cs) := Cert.plusRel relSum275_0 (g274) tr20250 rrel57128
def tr20251 : Tree := .node 277 tr20240 tr19088
def tr20252 : Tree := .node 276 tr20247 tr20251
theorem rrel57129 : Rel true tr18931 tr18948 tr18948 := relComm true tr18948 tr18931 tr18948 (relLeft true 279 tr18931 tr18939 tr18931 tr18931 tr18939 rrel54372 rrel54407)
theorem rrel57130 : Rel true tr19287 tr19099 tr19099 := relBoth true 278 tr18932 tr18931 tr18932 tr18948 tr18932 tr18948 rrel56009 rrel57129
theorem rrel57131 : Rel true tr18939 tr18507 tr18507 := relComm true tr18507 tr18939 tr18507 (relLeft true 279 tr18505 tr18022 tr18939 tr18505 tr18022 rrel54411 rrel54630)
theorem rrel57132 : Rel true tr19324 tr18507 tr18507 := relLeftSame true 278 tr18948 tr18939 tr18507 tr18507 rrel54457 rrel57131
theorem rrel57133 : Rel true tr19844 tr20247 tr20247 := relBoth true 277 tr19287 tr19324 tr19099 tr18507 tr19099 tr18507 rrel57130 rrel57132
theorem rrel57134 : Rel true tr20240 tr18959 tr20240 := relBoth true 278 tr18939 tr18022 tr18939 tr18505 tr18939 tr18022 rrel54385 rrel51591
theorem rrel57135 : Rel true tr19040 tr18507 tr19088 := relLeft true 278 tr18940 tr18022 tr18507 tr18507 tr18022 rrel54451 rrel56729
theorem rrel57136 : Rel true tr20241 tr20248 tr20251 := relBoth true 277 tr20240 tr19040 tr18959 tr18507 tr20240 tr19088 rrel57134 rrel57135
theorem rrel57137 : Rel true tr20245 tr20249 tr20252 := relBoth true 276 tr19844 tr20241 tr20247 tr20248 tr20247 tr20251 rrel57133 rrel57136
def g275 : Cert (base vs cs) := Cert.minRel 275 relSum275_1 tr20245 tr20249 tr20252 (by rfl) rrel57137
def tr279 : Tree := .node 276 tr0 tr2
theorem rrel57138 : Rel false tr0 tr279 tr279 := relComm false tr279 tr0 tr279 (relLeft false 276 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum276_0 : Cert (base vs cs) := Cert.plusRel relZero (input 276) tr279 rrel57138
def tr1759 : Tree := .node 276 tr0 tr1730
def tr20253 : Tree := .node 276 tr0 tr3413
theorem rrel57139 : Rel false tr279 tr1759 tr20253 := relBoth false 276 tr0 tr2 tr0 tr1730 tr0 tr3413 rrel0 rrel3463
def relSum276_1 : Cert (base vs cs) := Cert.plusRel relSum276_0 (input 939) tr20253 rrel57139
def tr20254 : Tree := .node 278 tr18931 tr18505
def tr20255 : Tree := .node 277 tr20254 tr1
def tr20256 : Tree := .node 276 tr20247 tr20255
theorem rrel57140 : Rel false tr0 tr20247 tr20247 := relComm false tr20247 tr0 tr20247 (relLeft false 277 tr19099 tr18507 tr0 tr19099 tr18507 rrel55325 rrel55177)
theorem rrel57141 : Rel false tr2 tr20240 tr20254 := relComm false tr20240 tr2 tr20254 (relLeft false 278 tr18939 tr18022 tr2 tr18931 tr18505 rrel55485 rrel55495)
theorem rrel57142 : Rel false tr1 tr19088 tr1 := relComm false tr19088 tr1 tr1 (relLeftSame false 278 tr18507 tr18022 tr1 tr1 rrel55540 rrel55534)
theorem rrel57143 : Rel false tr3413 tr20251 tr20255 := relBoth false 277 tr2 tr1 tr20240 tr19088 tr20254 tr1 rrel57141 rrel57142
theorem rrel57144 : Rel false tr20253 tr20252 tr20256 := relBoth false 276 tr0 tr3413 tr20247 tr20251 tr20247 tr20255 rrel57140 rrel57143
def relSum276_2 : Cert (base vs cs) := Cert.plusRel relSum276_1 (g275) tr20256 rrel57144
def tr20257 : Tree := .node 277 tr20254 tr18507
theorem rrel57145 : Rel true tr19099 tr20254 tr20254 := relBoth true 278 tr18932 tr18948 tr18931 tr18505 tr18931 tr18505 rrel56990 rrel56750
theorem rrel57146 : Rel true tr20247 tr20255 tr20257 := relBoth true 277 tr19099 tr18507 tr20254 tr1 tr20254 tr18507 rrel57145 rrel54378
def g276 : Cert (base vs cs) := Cert.minRel 276 relSum276_2 tr20247 tr20255 tr20257 (by rfl) rrel57146
def tr280 : Tree := .node 277 tr0 tr2
theorem rrel57147 : Rel false tr0 tr280 tr280 := relComm false tr280 tr0 tr280 (relLeft false 277 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum277_0 : Cert (base vs cs) := Cert.plusRel relZero (input 277) tr280 rrel57147
def tr20258 : Tree := .node 277 tr20254 tr18940
theorem rrel57148 : Rel false tr0 tr20254 tr20254 := relComm false tr20254 tr0 tr20254 (relLeft false 278 tr18931 tr18505 tr0 tr18931 tr18505 rrel55156 rrel55166)
theorem rrel57149 : Rel false tr2 tr18507 tr18940 := relComm false tr18507 tr2 tr18940 (relLeft false 279 tr18505 tr18022 tr2 tr18939 tr18505 rrel55491 rrel55495)
theorem rrel57150 : Rel false tr280 tr20257 tr20258 := relBoth false 277 tr0 tr2 tr20254 tr18507 tr20254 tr18940 rrel57148 rrel57149
def relSum277_1 : Cert (base vs cs) := Cert.plusRel relSum277_0 (g276) tr20258 rrel57150
theorem rrel57151 : Rel true tr18931 tr18940 tr18940 := relComm true tr18940 tr18931 tr18940 (relLeft true 279 tr18939 tr18505 tr18931 tr18939 tr18505 rrel54407 rrel54609)
theorem rrel57152 : Rel true tr20254 tr18940 tr19057 := relLeft true 278 tr18931 tr18505 tr18940 tr18940 tr18505 rrel57151 rrel56766
def g277 : Cert (base vs cs) := Cert.minRel 277 relSum277_1 tr20254 tr18940 tr19057 (by rfl) rrel57152
def tr281 : Tree := .node 278 tr0 tr2
theorem rrel57153 : Rel false tr0 tr281 tr281 := relComm false tr281 tr0 tr281 (relLeft false 278 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum278_0 : Cert (base vs cs) := Cert.plusRel relZero (input 278) tr281 rrel57153
def tr1765 : Tree := .node 278 tr0 tr1740
def tr20259 : Tree := .node 278 tr0 tr2358
theorem rrel57154 : Rel false tr281 tr1765 tr20259 := relBoth false 278 tr0 tr2 tr0 tr1740 tr0 tr2358 rrel0 rrel1181
def relSum278_1 : Cert (base vs cs) := Cert.plusRel relSum278_0 (input 945) tr20259 rrel57154
def tr20260 : Tree := .node 278 tr18940 tr18942
theorem rrel57155 : Rel false tr0 tr18940 tr18940 := relComm false tr18940 tr0 tr18940 (relLeft false 279 tr18939 tr18505 tr0 tr18939 tr18505 rrel55160 rrel55166)
theorem rrel57156 : Rel false tr2358 tr18505 tr18942 := relLeft false 279 tr2 tr1 tr18505 tr18939 tr1 rrel57039 rrel57040
theorem rrel57157 : Rel false tr20259 tr19057 tr20260 := relBoth false 278 tr0 tr2358 tr18940 tr18505 tr18940 tr18942 rrel57155 rrel57156
def relSum278_2 : Cert (base vs cs) := Cert.plusRel relSum278_1 (g277) tr20260 rrel57157
theorem rrel57158 : Rel true tr18940 tr18942 tr18940 := relBoth true 279 tr18939 tr18505 tr18939 tr1 tr18939 tr18505 rrel54385 rrel54350
def g278 : Cert (base vs cs) := Cert.minRel 278 relSum278_2 tr18940 tr18942 tr18940 (by rfl) rrel57158
def tr282 : Tree := .node 279 tr0 tr2
theorem rrel57159 : Rel false tr0 tr282 tr282 := relComm false tr282 tr0 tr282 (relLeft false 279 tr0 tr2 tr0 tr0 tr2 rrel0 rrel1)
def relSum279_0 : Cert (base vs cs) := Cert.plusRel relZero (input 279) tr282 rrel57159
theorem rrel57160 : Rel false tr0 tr18939 tr18939 := relLeaf false 0 75
theorem rrel57161 : Rel false tr282 tr18940 tr18939 := relBothSame false 279 tr0 tr2 tr18939 tr18505 tr18939 rrel57160 rrel57039
def relSum279_1 : Cert (base vs cs) := Cert.plusRel relSum279_0 (g278) tr18939 rrel57161
def g279 := relSum279_1
end PerforatedGridProofFrameADDI

end
