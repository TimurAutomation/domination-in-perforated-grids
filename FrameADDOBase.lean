module

public import FrameADDBase

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def cs0 : List Constraint := [.cover 0 [0,19,28],.cover 19 [0,19,171],.cover 171 [19,88,171,172],.cover 172 [37,171,172,173],.cover 37 [37,172,175],.cover 175 [37,136,175,176],.cover 176 [39,175,176,177],.cover 39 [39,176,180],.cover 180 [39,137,180,181],.cover 181 [40,180,181,182]]
theorem valid0 : ∀ c∈cs0,validConstraint vs false c := by decide +kernel
def cs1 : List Constraint := [.cover 40 [40,181,185],.cover 185 [40,138,185,186],.cover 186 [42,185,186,187],.cover 42 [42,186,190],.cover 190 [42,139,190,191],.cover 191 [44,190,191,192],.cover 44 [44,191,195],.cover 195 [44,140,195,196],.cover 196 [46,195,196,197],.cover 46 [46,154,196]]
theorem valid1 : ∀ c∈cs1,validConstraint vs false c := by decide +kernel
def cs2 : List Constraint := [.cover 154 [46,154,155,156],.cover 155 [20,90,154,155],.cover 20 [1,20,155],.cover 1 [1,20,29],.cover 28 [0,28,200],.cover 88 [88,171,173,201],.cover 173 [88,172,173,174],.cover 136 [136,175,177,178],.cover 177 [136,176,177,179],.cover 137 [137,180,182,183]]
theorem valid2 : ∀ c∈cs2,validConstraint vs false c := by decide +kernel
def cs3 : List Constraint := [.cover 182 [137,181,182,184],.cover 138 [138,185,187,188],.cover 187 [138,186,187,189],.cover 139 [139,190,192,193],.cover 192 [139,191,192,194],.cover 140 [140,195,197,198],.cover 197 [140,196,197,199],.cover 156 [90,154,156,157],.cover 90 [90,155,156,205],.cover 29 [1,29,206]]
theorem valid3 : ∀ c∈cs3,validConstraint vs false c := by decide +kernel
def cs4 : List Constraint := [.cover 200 [28,89,200,202],.cover 89 [89,200,201,203],.cover 201 [88,89,174,201,204],.cover 174 [38,173,174,201],.cover 38 [38,174,178],.cover 178 [38,136,178,179],.cover 179 [129,130,177,178,179],.cover 130 [128,130,179,183],.cover 183 [130,131,137,183,184],.cover 184 [41,182,183,184]]
theorem valid4 : ∀ c∈cs4,validConstraint vs false c := by decide +kernel
def cs5 : List Constraint := [.cover 41 [41,184,188],.cover 188 [41,138,188,189],.cover 189 [43,187,188,189],.cover 43 [43,189,193],.cover 193 [43,139,193,194],.cover 194 [45,192,193,194],.cover 45 [45,194,198],.cover 198 [45,140,198,199],.cover 199 [47,197,198,199],.cover 47 [47,157,199]]
theorem valid5 : ∀ c∈cs5,validConstraint vs false c := by decide +kernel
def cs6 : List Constraint := [.cover 157 [47,156,157,205],.cover 205 [90,91,157,205,207],.cover 91 [91,205,206,208],.cover 206 [29,91,206,209],.cover 202 [48,200,202,203],.cover 203 [89,202,203,204],.cover 204 [49,201,203,204],.cover 129 [50,128,129,179],.cover 128 [128,129,130,131],.cover 131 [51,128,131,183]]
theorem valid6 : ∀ c∈cs6,validConstraint vs false c := by decide +kernel
def cs7 : List Constraint := [.cover 207 [52,205,207,208],.cover 208 [91,207,208,209],.cover 209 [53,206,208,209],.cover 48 [48,202,210],.cover 49 [49,204,211],.cover 50 [50,123,129],.cover 51 [51,126,131],.cover 52 [52,207,215],.cover 53 [53,209,216],.cover 210 [48,141,210,212]]
theorem valid7 : ∀ c∈cs7,validConstraint vs false c := by decide +kernel
def cs8 : List Constraint := [.cover 141 [141,210,211,213],.cover 211 [49,141,211,214],.cover 123 [50,123,124,125],.cover 125 [122,123,125,126],.cover 126 [51,125,126,127],.cover 215 [52,142,215,217],.cover 142 [142,215,216,218],.cover 216 [53,142,216,219],.cover 212 [54,210,212,213],.cover 213 [141,212,213,214]]
theorem valid8 : ∀ c∈cs8,validConstraint vs false c := by decide +kernel
def cs9 : List Constraint := [.cover 214 [55,211,213,214],.cover 124 [56,122,123,124],.cover 122 [122,124,125,127],.cover 127 [57,122,126,127],.cover 2 [2,3,5],.cover 3 [2,3,4],.cover 4 [3,4,6],.cover 217 [58,215,217,218],.cover 218 [142,217,218,219],.cover 219 [59,216,218,219]]
theorem valid9 : ∀ c∈cs9,validConstraint vs false c := by decide +kernel
def cs10 : List Constraint := [.cover 54 [54,212,220],.cover 55 [55,214,221],.cover 56 [56,117,124],.cover 57 [57,120,127],.cover 5 [2,5,26],.cover 6 [4,6,85],.cover 58 [58,217,225],.cover 59 [59,219,226],.cover 220 [54,143,220,222],.cover 143 [143,220,221,223]]
theorem valid10 : ∀ c∈cs10,validConstraint vs false c := by decide +kernel
def cs11 : List Constraint := [.cover 221 [55,143,221,224],.cover 117 [56,117,118,119],.cover 119 [92,117,119,120],.cover 120 [57,119,120,121],.cover 26 [5,7,26,111],.cover 7 [7,26,85,86],.cover 85 [6,7,85,87],.cover 225 [58,144,225,227],.cover 144 [144,225,226,228],.cover 226 [59,144,226,229]]
theorem valid11 : ∀ c∈cs11,validConstraint vs false c := by decide +kernel
def cs12 : List Constraint := [.cover 222 [61,220,222,223],.cover 223 [143,222,223,224],.cover 224 [62,221,223,224],.cover 118 [21,92,117,118],.cover 92 [92,118,119,121],.cover 121 [92,93,113,120,121],.cover 113 [60,113,114,121],.cover 60 [60,110,113],.cover 110 [60,110,111,112],.cover 111 [26,86,94,110,111]]
theorem valid12 : ∀ c∈cs12,validConstraint vs false c := by decide +kernel
def cs13 : List Constraint := [.cover 86 [7,86,87,111],.cover 87 [27,35,85,86,87],.cover 27 [11,13,27,87],.cover 11 [8,11,27],.cover 8 [8,9,11],.cover 227 [63,225,227,228],.cover 228 [144,227,228,229],.cover 229 [64,226,228,229],.cover 61 [61,222,230],.cover 62 [62,224,231]]
theorem valid13 : ∀ c∈cs13,validConstraint vs false c := by decide +kernel
def cs14 : List Constraint := [.cover 21 [14,21,118],.cover 93 [93,114,115,121],.cover 114 [93,113,114,116],.cover 112 [94,102,110,112],.cover 94 [94,101,111,112],.cover 35 [13,35,87,98],.cover 13 [13,27,35,36],.cover 9 [8,9,10],.cover 63 [63,227,235],.cover 64 [64,229,236]]
theorem valid14 : ∀ c∈cs14,validConstraint vs false c := by decide +kernel
def cs15 : List Constraint := [.cover 230 [61,145,230,232],.cover 145 [145,230,231,233],.cover 231 [62,145,231,234],.cover 14 [14,21,30],.cover 30 [14,30,115],.cover 115 [30,93,115,116],.cover 116 [108,109,114,115,116],.cover 108 [97,102,108,116],.cover 102 [101,102,103,108,112],.cover 101 [94,95,101,102,104]]
theorem valid15 : ∀ c∈cs15,validConstraint vs false c := by decide +kernel
def cs16 : List Constraint := [.cover 95 [95,98,99,101],.cover 98 [35,36,95,98,100],.cover 36 [12,13,36,98],.cover 12 [10,12,36],.cover 10 [9,10,12],.cover 235 [63,146,235,237],.cover 146 [146,235,236,238],.cover 236 [64,146,236,239],.cover 232 [65,230,232,233],.cover 233 [145,232,233,234]]
theorem valid16 : ∀ c∈cs16,validConstraint vs false c := by decide +kernel
def cs17 : List Constraint := [.cover 234 [66,231,233,234],.cover 109 [22,97,109,116],.cover 97 [97,103,108,109],.cover 103 [97,102,103,104,105],.cover 104 [96,99,101,103,104],.cover 99 [95,99,100,104],.cover 100 [23,98,99,100],.cover 237 [67,235,237,238],.cover 238 [146,237,238,239],.cover 239 [68,236,238,239]]
theorem valid17 : ∀ c∈cs17,validConstraint vs false c := by decide +kernel
def cs18 : List Constraint := [.cover 65 [65,232,240],.cover 66 [66,234,241],.cover 22 [15,22,109],.cover 105 [96,103,105,106],.cover 96 [96,104,105,107],.cover 23 [16,23,100],.cover 67 [67,237,245],.cover 68 [68,239,246],.cover 240 [65,147,240,242],.cover 147 [147,240,241,243]]
theorem valid18 : ∀ c∈cs18,validConstraint vs false c := by decide +kernel
def cs19 : List Constraint := [.cover 241 [66,147,241,244],.cover 15 [15,22,31],.cover 31 [15,31,106],.cover 106 [31,105,106,107],.cover 107 [32,96,106,107],.cover 32 [16,32,107],.cover 16 [16,23,32],.cover 245 [67,148,245,247],.cover 148 [148,245,246,248],.cover 246 [68,148,246,249]]
theorem valid19 : ∀ c∈cs19,validConstraint vs false c := by decide +kernel
def cs20 : List Constraint := [.cover 242 [69,240,242,243],.cover 243 [147,242,243,244],.cover 244 [70,241,243,244],.cover 247 [71,245,247,248],.cover 248 [148,247,248,249],.cover 249 [72,246,248,249],.cover 69 [69,158,242],.cover 70 [70,161,244],.cover 71 [71,162,247],.cover 72 [72,164,249]]
theorem valid20 : ∀ c∈cs20,validConstraint vs false c := by decide +kernel
def cs21 : List Constraint := [.cover 158 [69,158,159,160],.cover 160 [132,158,160,161],.cover 161 [70,160,161,250],.cover 162 [71,162,163,270],.cover 163 [134,162,163,164],.cover 164 [72,163,164,165],.cover 159 [24,132,158,159],.cover 132 [132,159,160,250],.cover 250 [132,133,161,250,251],.cover 251 [73,250,251,252]]
theorem valid21 : ∀ c∈cs21,validConstraint vs false c := by decide +kernel
def cs22 : List Constraint := [.cover 73 [73,251,255],.cover 255 [73,149,255,256],.cover 256 [75,255,256,257],.cover 75 [75,256,260],.cover 260 [75,150,260,261],.cover 261 [77,260,261,262],.cover 77 [77,261,265],.cover 265 [77,151,265,266],.cover 266 [79,265,266,271],.cover 79 [79,266,267]]
theorem valid22 : ∀ c∈cs22,validConstraint vs false c := by decide +kernel
def cs23 : List Constraint := [.cover 267 [79,152,267,268],.cover 268 [81,267,268,272],.cover 81 [81,166,268],.cover 166 [81,153,166,167],.cover 167 [83,166,167,168],.cover 83 [83,167,269],.cover 269 [83,269,270,273],.cover 270 [134,135,162,269,270],.cover 134 [134,163,165,270],.cover 165 [25,134,164,165]]
theorem valid23 : ∀ c∈cs23,validConstraint vs false c := by decide +kernel
def cs24 : List Constraint := [.cover 24 [17,24,159],.cover 133 [133,250,252,253],.cover 252 [133,251,252,254],.cover 149 [149,255,257,258],.cover 257 [149,256,257,259],.cover 150 [150,260,262,263],.cover 262 [150,261,262,264],.cover 151 [151,265,271,274],.cover 271 [151,266,271,275],.cover 152 [152,267,272,276]]
theorem valid24 : ∀ c∈cs24,validConstraint vs false c := by decide +kernel
def cs25 : List Constraint := [.cover 272 [152,268,272,277],.cover 153 [153,166,168,169],.cover 168 [153,167,168,170],.cover 273 [135,269,273,278],.cover 135 [135,270,273,279],.cover 25 [18,25,165],.cover 17 [17,24,33],.cover 33 [17,33,253],.cover 253 [33,133,253,254],.cover 254 [74,252,253,254]]
theorem valid25 : ∀ c∈cs25,validConstraint vs false c := by decide +kernel
def cs26 : List Constraint := [.cover 74 [74,254,258],.cover 258 [74,149,258,259],.cover 259 [76,257,258,259],.cover 76 [76,259,263],.cover 263 [76,150,263,264],.cover 264 [78,262,263,264],.cover 78 [78,264,274],.cover 274 [78,151,274,275],.cover 275 [80,271,274,275],.cover 80 [80,275,276]]
theorem valid26 : ∀ c∈cs26,validConstraint vs false c := by decide +kernel
def cs27 : List Constraint := [.cover 276 [80,152,276,277],.cover 277 [82,272,276,277],.cover 82 [82,169,277],.cover 169 [82,153,169,170],.cover 170 [84,168,169,170],.cover 84 [84,170,278],.cover 278 [84,273,278,279],.cover 279 [34,135,278,279],.cover 34 [18,34,279],.cover 18 [18,25,34]]
theorem valid27 : ∀ c∈cs27,validConstraint vs false c := by decide +kernel
def cs : List Constraint := cs0 ++ cs1 ++ cs2 ++ cs3 ++ cs4 ++ cs5 ++ cs6 ++ cs7 ++ cs8 ++ cs9 ++ cs10 ++ cs11 ++ cs12 ++ cs13 ++ cs14 ++ cs15 ++ cs16 ++ cs17 ++ cs18 ++ cs19 ++ cs20 ++ cs21 ++ cs22 ++ cs23 ++ cs24 ++ cs25 ++ cs26 ++ cs27
theorem joinValid (xs ys : List Constraint)
    (a : ∀ c∈xs,validConstraint vs false c) (b : ∀ c∈ys,validConstraint vs false c) :
    ∀ c∈xs++ys,validConstraint vs false c := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact a c h
  · exact b c h
theorem valid : ∀ c∈cs,validConstraint vs false c := by
  unfold cs
  exact (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ valid0 valid1) valid2) valid3) valid4) valid5) valid6) valid7) valid8) valid9) valid10) valid11) valid12) valid13) valid14) valid15) valid16) valid17) valid18) valid19) valid20) valid21) valid22) valid23) valid24) valid25) valid26) valid27)
def input (i : Nat) : Cert (base vs cs) := Cert.input _ i
#print axioms valid
end PerforatedGridProofFrameADDO

end
