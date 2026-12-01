import FrameADDBase
namespace M11FrameADDI
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def cs0 : List Constraint := [.cover 0 [0,19,28],.cover 19 [0,19,171],.cover 171 [19,88,171,172],.cover 172 [37,171,172,173],.cover 37 [37,172,175],.cover 175 [37,136,175,176],.cover 176 [39,175,176,177],.cover 39 [39,176,180],.cover 180 [39,137,180,181],.cover 181 [40,180,181,182]]
theorem valid0 : ∀ c∈cs0,validConstraint vs true c := by decide +kernel
def cs1 : List Constraint := [.cover 40 [40,181,185],.cover 185 [40,138,185,186],.cover 186 [42,185,186,187],.cover 42 [42,186,190],.cover 190 [42,139,190,191],.cover 191 [44,190,191,192],.cover 44 [44,191,195],.cover 195 [44,140,195,196],.cover 196 [46,195,196,197],.cover 46 [46,154,196]]
theorem valid1 : ∀ c∈cs1,validConstraint vs true c := by decide +kernel
def cs2 : List Constraint := [.cover 154 [46,154,155,156],.cover 155 [20,90,154,155],.cover 20 [1,20,155],.cover 1 [1,20,29],.cover 28 [0,28,200],.cover 88 [88,171,173,201],.cover 173 [88,172,173,174],.cover 136 [136,175,177,178],.cover 177 [136,176,177,179],.cover 137 [137,180,182,183]]
theorem valid2 : ∀ c∈cs2,validConstraint vs true c := by decide +kernel
def cs3 : List Constraint := [.cover 182 [137,181,182,184],.cover 138 [138,185,187,188],.cover 187 [138,186,187,189],.cover 139 [139,190,192,193],.cover 192 [139,191,192,194],.cover 140 [140,195,197,198],.cover 197 [140,196,197,199],.cover 156 [90,154,156,157],.cover 90 [90,155,156,205],.cover 29 [1,29,206]]
theorem valid3 : ∀ c∈cs3,validConstraint vs true c := by decide +kernel
def cs4 : List Constraint := [.cover 200 [28,89,200,202],.cover 89 [89,200,201,203],.cover 201 [88,89,174,201,204],.cover 174 [38,173,174,201],.cover 38 [38,174,178],.cover 178 [38,136,178,179],.cover 179 [129,130,177,178,179],.cover 130 [128,130,179,183],.cover 183 [130,131,137,183,184],.cover 184 [41,182,183,184]]
theorem valid4 : ∀ c∈cs4,validConstraint vs true c := by decide +kernel
def cs5 : List Constraint := [.cover 41 [41,184,188],.cover 188 [41,138,188,189],.cover 189 [43,187,188,189],.cover 43 [43,189,193],.cover 193 [43,139,193,194],.cover 194 [45,192,193,194],.cover 45 [45,194,198],.cover 198 [45,140,198,199],.cover 199 [47,197,198,199],.cover 47 [47,157,199]]
theorem valid5 : ∀ c∈cs5,validConstraint vs true c := by decide +kernel
def cs6 : List Constraint := [.cover 157 [47,156,157,205],.cover 205 [90,91,157,205,207],.cover 91 [91,205,206,208],.cover 206 [29,91,206,209],.cover 202 [48,200,202,203],.cover 203 [89,202,203,204],.cover 204 [49,201,203,204],.cover 129 [50,128,129,179],.cover 128 [128,129,130,131],.cover 131 [51,128,131,183]]
theorem valid6 : ∀ c∈cs6,validConstraint vs true c := by decide +kernel
def cs7 : List Constraint := [.cover 207 [52,205,207,208],.cover 208 [91,207,208,209],.cover 209 [53,206,208,209],.cover 48 [48,202,210],.cover 49 [49,204,211],.cover 50 [50,123,129],.cover 51 [51,126,131],.cover 52 [52,207,215],.cover 53 [53,209,216],.cover 210 [48,141,210,212]]
theorem valid7 : ∀ c∈cs7,validConstraint vs true c := by decide +kernel
def cs8 : List Constraint := [.cover 141 [141,210,211,213],.cover 211 [49,141,211,214],.cover 123 [50,123,124,125],.cover 125 [122,123,125,126],.cover 126 [51,125,126,127],.cover 215 [52,142,215,217],.cover 142 [142,215,216,218],.cover 216 [53,142,216,219],.cover 212 [54,210,212,213],.cover 213 [141,212,213,214]]
theorem valid8 : ∀ c∈cs8,validConstraint vs true c := by decide +kernel
def cs9 : List Constraint := [.cover 214 [55,211,213,214],.cover 124 [56,122,123,124],.cover 122 [122,124,125,127],.cover 127 [57,122,126,127],.cover 2 [2,3,5],.cover 3 [2,3,4],.cover 4 [3,4,6],.cover 217 [58,215,217,218],.cover 218 [142,217,218,219],.cover 219 [59,216,218,219]]
theorem valid9 : ∀ c∈cs9,validConstraint vs true c := by decide +kernel
def cs10 : List Constraint := [.cover 54 [54,212,220],.cover 55 [55,214,221],.cover 56 [56,117,124],.cover 57 [57,120,127],.cover 5 [2,5,26],.cover 6 [4,6,85],.cover 58 [58,217,225],.cover 59 [59,219,226],.cover 220 [54,143,220,222],.cover 143 [143,220,221,223]]
theorem valid10 : ∀ c∈cs10,validConstraint vs true c := by decide +kernel
def cs11 : List Constraint := [.cover 221 [55,143,221,224],.cover 117 [56,117,118,119],.cover 119 [92,117,119,120],.cover 120 [57,119,120,121],.cover 26 [5,7,26,111],.cover 7 [7,26,85,86],.cover 85 [6,7,85,87],.cover 225 [58,144,225,227],.cover 144 [144,225,226,228],.cover 226 [59,144,226,229]]
theorem valid11 : ∀ c∈cs11,validConstraint vs true c := by decide +kernel
def cs12 : List Constraint := [.cover 222 [61,220,222,223],.cover 223 [143,222,223,224],.cover 224 [62,221,223,224],.cover 118 [21,92,117,118],.cover 92 [92,118,119,121],.cover 121 [92,93,113,120,121],.cover 113 [60,113,114,121],.cover 60 [60,110,113],.cover 110 [60,110,111,112],.cover 111 [26,86,94,110,111]]
theorem valid12 : ∀ c∈cs12,validConstraint vs true c := by decide +kernel
def cs13 : List Constraint := [.cover 86 [7,86,87,111],.cover 87 [27,35,85,86,87],.cover 27 [11,13,27,87],.cover 11 [8,11,27],.cover 8 [8,9,11],.cover 227 [63,225,227,228],.cover 228 [144,227,228,229],.cover 229 [64,226,228,229],.cover 61 [61,222,230],.cover 62 [62,224,231]]
theorem valid13 : ∀ c∈cs13,validConstraint vs true c := by decide +kernel
def cs14 : List Constraint := [.cover 21 [14,21,118],.cover 93 [93,114,115,121],.cover 114 [93,113,114,116],.cover 112 [94,102,110,112],.cover 94 [94,101,111,112],.cover 35 [13,35,87,98],.cover 13 [13,27,35,36],.cover 9 [8,9,10],.cover 63 [63,227,235],.cover 64 [64,229,236]]
theorem valid14 : ∀ c∈cs14,validConstraint vs true c := by decide +kernel
def cs15 : List Constraint := [.cover 230 [61,145,230,232],.cover 145 [145,230,231,233],.cover 231 [62,145,231,234],.cover 14 [14,21,30],.cover 30 [14,30,115],.cover 115 [30,93,115,116],.cover 116 [108,109,114,115,116],.cover 108 [97,102,108,116],.cover 102 [101,102,103,108,112],.cover 101 [94,95,101,102,104]]
theorem valid15 : ∀ c∈cs15,validConstraint vs true c := by decide +kernel
def cs16 : List Constraint := [.cover 95 [95,98,99,101],.cover 98 [35,36,95,98,100],.cover 36 [12,13,36,98],.cover 12 [10,12,36],.cover 10 [9,10,12],.cover 235 [63,146,235,237],.cover 146 [146,235,236,238],.cover 236 [64,146,236,239],.cover 232 [65,230,232,233],.cover 233 [145,232,233,234]]
theorem valid16 : ∀ c∈cs16,validConstraint vs true c := by decide +kernel
def cs17 : List Constraint := [.cover 234 [66,231,233,234],.cover 109 [22,97,109,116],.cover 97 [97,103,108,109],.cover 103 [97,102,103,104,105],.cover 104 [96,99,101,103,104],.cover 99 [95,99,100,104],.cover 100 [23,98,99,100],.cover 237 [67,235,237,238],.cover 238 [146,237,238,239],.cover 239 [68,236,238,239]]
theorem valid17 : ∀ c∈cs17,validConstraint vs true c := by decide +kernel
def cs18 : List Constraint := [.cover 65 [65,232,240],.cover 66 [66,234,241],.cover 22 [15,22,109],.cover 105 [96,103,105,106],.cover 96 [96,104,105,107],.cover 23 [16,23,100],.cover 67 [67,237,245],.cover 68 [68,239,246],.cover 240 [65,147,240,242],.cover 147 [147,240,241,243]]
theorem valid18 : ∀ c∈cs18,validConstraint vs true c := by decide +kernel
def cs19 : List Constraint := [.cover 241 [66,147,241,244],.cover 15 [15,22,31],.cover 31 [15,31,106],.cover 106 [31,105,106,107],.cover 107 [32,96,106,107],.cover 32 [16,32,107],.cover 16 [16,23,32],.cover 245 [67,148,245,247],.cover 148 [148,245,246,248],.cover 246 [68,148,246,249]]
theorem valid19 : ∀ c∈cs19,validConstraint vs true c := by decide +kernel
def cs20 : List Constraint := [.cover 242 [69,240,242,243],.cover 243 [147,242,243,244],.cover 244 [70,241,243,244],.cover 247 [71,245,247,248],.cover 248 [148,247,248,249],.cover 249 [72,246,248,249],.cover 69 [69,158,242],.cover 70 [70,161,244],.cover 71 [71,162,247],.cover 72 [72,164,249]]
theorem valid20 : ∀ c∈cs20,validConstraint vs true c := by decide +kernel
def cs21 : List Constraint := [.cover 158 [69,158,159,160],.cover 160 [132,158,160,161],.cover 161 [70,160,161,250],.cover 162 [71,162,163,270],.cover 163 [134,162,163,164],.cover 164 [72,163,164,165],.cover 159 [24,132,158,159],.cover 132 [132,159,160,250],.cover 250 [132,133,161,250,251],.cover 251 [73,250,251,252]]
theorem valid21 : ∀ c∈cs21,validConstraint vs true c := by decide +kernel
def cs22 : List Constraint := [.cover 73 [73,251,255],.cover 255 [73,149,255,256],.cover 256 [75,255,256,257],.cover 75 [75,256,260],.cover 260 [75,150,260,261],.cover 261 [77,260,261,262],.cover 77 [77,261,265],.cover 265 [77,151,265,266],.cover 266 [79,265,266,271],.cover 79 [79,266,267]]
theorem valid22 : ∀ c∈cs22,validConstraint vs true c := by decide +kernel
def cs23 : List Constraint := [.cover 267 [79,152,267,268],.cover 268 [81,267,268,272],.cover 81 [81,166,268],.cover 166 [81,153,166,167],.cover 167 [83,166,167,168],.cover 83 [83,167,269],.cover 269 [83,269,270,273],.cover 270 [134,135,162,269,270],.cover 134 [134,163,165,270],.cover 165 [25,134,164,165]]
theorem valid23 : ∀ c∈cs23,validConstraint vs true c := by decide +kernel
def cs24 : List Constraint := [.cover 24 [17,24,159],.cover 133 [133,250,252,253],.cover 252 [133,251,252,254],.cover 149 [149,255,257,258],.cover 257 [149,256,257,259],.cover 150 [150,260,262,263],.cover 262 [150,261,262,264],.cover 151 [151,265,271,274],.cover 271 [151,266,271,275],.cover 152 [152,267,272,276]]
theorem valid24 : ∀ c∈cs24,validConstraint vs true c := by decide +kernel
def cs25 : List Constraint := [.cover 272 [152,268,272,277],.cover 153 [153,166,168,169],.cover 168 [153,167,168,170],.cover 273 [135,269,273,278],.cover 135 [135,270,273,279],.cover 25 [18,25,165],.cover 17 [17,24,33],.cover 33 [17,33,253],.cover 253 [33,133,253,254],.cover 254 [74,252,253,254]]
theorem valid25 : ∀ c∈cs25,validConstraint vs true c := by decide +kernel
def cs26 : List Constraint := [.cover 74 [74,254,258],.cover 258 [74,149,258,259],.cover 259 [76,257,258,259],.cover 76 [76,259,263],.cover 263 [76,150,263,264],.cover 264 [78,262,263,264],.cover 78 [78,264,274],.cover 274 [78,151,274,275],.cover 275 [80,271,274,275],.cover 80 [80,275,276]]
theorem valid26 : ∀ c∈cs26,validConstraint vs true c := by decide +kernel
def cs27 : List Constraint := [.cover 276 [80,152,276,277],.cover 277 [82,272,276,277],.cover 82 [82,169,277],.cover 169 [82,153,169,170],.cover 170 [84,168,169,170],.cover 84 [84,170,278],.cover 278 [84,273,278,279],.cover 279 [34,135,278,279],.cover 34 [18,34,279],.cover 18 [18,25,34]]
theorem valid27 : ∀ c∈cs27,validConstraint vs true c := by decide +kernel
def cs28 : List Constraint := [.avoid 0 19,.avoid 0 28,.avoid 19 171,.avoid 171 172,.avoid 88 171,.avoid 37 172,.avoid 172 173,.avoid 37 175,.avoid 175 176,.avoid 136 175]
theorem valid28 : ∀ c∈cs28,validConstraint vs true c := by decide +kernel
def cs29 : List Constraint := [.avoid 39 176,.avoid 176 177,.avoid 39 180,.avoid 180 181,.avoid 137 180,.avoid 40 181,.avoid 181 182,.avoid 40 185,.avoid 185 186,.avoid 138 185]
theorem valid29 : ∀ c∈cs29,validConstraint vs true c := by decide +kernel
def cs30 : List Constraint := [.avoid 42 186,.avoid 186 187,.avoid 42 190,.avoid 190 191,.avoid 139 190,.avoid 44 191,.avoid 191 192,.avoid 44 195,.avoid 195 196,.avoid 140 195]
theorem valid30 : ∀ c∈cs30,validConstraint vs true c := by decide +kernel
def cs31 : List Constraint := [.avoid 46 196,.avoid 196 197,.avoid 46 154,.avoid 154 155,.avoid 154 156,.avoid 20 155,.avoid 90 155,.avoid 1 20,.avoid 1 29,.avoid 28 200]
theorem valid31 : ∀ c∈cs31,validConstraint vs true c := by decide +kernel
def cs32 : List Constraint := [.avoid 88 173,.avoid 88 201,.avoid 173 174,.avoid 136 177,.avoid 136 178,.avoid 177 179,.avoid 137 182,.avoid 137 183,.avoid 182 184,.avoid 138 187]
theorem valid32 : ∀ c∈cs32,validConstraint vs true c := by decide +kernel
def cs33 : List Constraint := [.avoid 138 188,.avoid 187 189,.avoid 139 192,.avoid 139 193,.avoid 192 194,.avoid 140 197,.avoid 140 198,.avoid 197 199,.avoid 90 156,.avoid 156 157]
theorem valid33 : ∀ c∈cs33,validConstraint vs true c := by decide +kernel
def cs34 : List Constraint := [.avoid 90 205,.avoid 29 206,.avoid 89 200,.avoid 200 202,.avoid 89 201,.avoid 89 203,.avoid 174 201,.avoid 201 204,.avoid 38 174,.avoid 38 178]
theorem valid34 : ∀ c∈cs34,validConstraint vs true c := by decide +kernel
def cs35 : List Constraint := [.avoid 178 179,.avoid 130 179,.avoid 129 179,.avoid 130 183,.avoid 128 130,.avoid 183 184,.avoid 131 183,.avoid 41 184,.avoid 41 188,.avoid 188 189]
theorem valid35 : ∀ c∈cs35,validConstraint vs true c := by decide +kernel
def cs36 : List Constraint := [.avoid 43 189,.avoid 43 193,.avoid 193 194,.avoid 45 194,.avoid 45 198,.avoid 198 199,.avoid 47 199,.avoid 47 157,.avoid 157 205,.avoid 91 205]
theorem valid36 : ∀ c∈cs36,validConstraint vs true c := by decide +kernel
def cs37 : List Constraint := [.avoid 205 207,.avoid 91 206,.avoid 91 208,.avoid 206 209,.avoid 202 203,.avoid 48 202,.avoid 203 204,.avoid 49 204,.avoid 128 129,.avoid 50 129]
theorem valid37 : ∀ c∈cs37,validConstraint vs true c := by decide +kernel
def cs38 : List Constraint := [.avoid 128 131,.avoid 51 131,.avoid 207 208,.avoid 52 207,.avoid 208 209,.avoid 53 209,.avoid 48 210,.avoid 49 211,.avoid 50 123,.avoid 51 126]
theorem valid38 : ∀ c∈cs38,validConstraint vs true c := by decide +kernel
def cs39 : List Constraint := [.avoid 52 215,.avoid 53 216,.avoid 141 210,.avoid 210 212,.avoid 141 211,.avoid 141 213,.avoid 211 214,.avoid 123 125,.avoid 123 124,.avoid 125 126]
theorem valid39 : ∀ c∈cs39,validConstraint vs true c := by decide +kernel
def cs40 : List Constraint := [.avoid 122 125,.avoid 126 127,.avoid 142 215,.avoid 215 217,.avoid 142 216,.avoid 142 218,.avoid 216 219,.avoid 212 213,.avoid 54 212,.avoid 213 214]
theorem valid40 : ∀ c∈cs40,validConstraint vs true c := by decide +kernel
def cs41 : List Constraint := [.avoid 55 214,.avoid 122 124,.avoid 56 124,.avoid 122 127,.avoid 57 127,.avoid 2 3,.avoid 2 5,.avoid 3 4,.avoid 4 6,.avoid 217 218]
theorem valid41 : ∀ c∈cs41,validConstraint vs true c := by decide +kernel
def cs42 : List Constraint := [.avoid 58 217,.avoid 218 219,.avoid 59 219,.avoid 54 220,.avoid 55 221,.avoid 56 117,.avoid 57 120,.avoid 5 26,.avoid 6 85,.avoid 58 225]
theorem valid42 : ∀ c∈cs42,validConstraint vs true c := by decide +kernel
def cs43 : List Constraint := [.avoid 59 226,.avoid 143 220,.avoid 220 222,.avoid 143 221,.avoid 143 223,.avoid 221 224,.avoid 117 119,.avoid 117 118,.avoid 119 120,.avoid 92 119]
theorem valid43 : ∀ c∈cs43,validConstraint vs true c := by decide +kernel
def cs44 : List Constraint := [.avoid 120 121,.avoid 7 26,.avoid 26 111,.avoid 7 85,.avoid 7 86,.avoid 85 87,.avoid 144 225,.avoid 225 227,.avoid 144 226,.avoid 144 228]
theorem valid44 : ∀ c∈cs44,validConstraint vs true c := by decide +kernel
def cs45 : List Constraint := [.avoid 226 229,.avoid 222 223,.avoid 61 222,.avoid 223 224,.avoid 62 224,.avoid 92 118,.avoid 21 118,.avoid 92 121,.avoid 113 121,.avoid 93 121]
theorem valid45 : ∀ c∈cs45,validConstraint vs true c := by decide +kernel
def cs46 : List Constraint := [.avoid 60 113,.avoid 113 114,.avoid 60 110,.avoid 110 111,.avoid 110 112,.avoid 86 111,.avoid 94 111,.avoid 86 87,.avoid 27 87,.avoid 35 87]
theorem valid46 : ∀ c∈cs46,validConstraint vs true c := by decide +kernel
def cs47 : List Constraint := [.avoid 11 27,.avoid 13 27,.avoid 8 11,.avoid 8 9,.avoid 227 228,.avoid 63 227,.avoid 228 229,.avoid 64 229,.avoid 61 230,.avoid 62 231]
theorem valid47 : ∀ c∈cs47,validConstraint vs true c := by decide +kernel
def cs48 : List Constraint := [.avoid 14 21,.avoid 93 114,.avoid 93 115,.avoid 114 116,.avoid 94 112,.avoid 102 112,.avoid 94 101,.avoid 13 35,.avoid 35 98,.avoid 13 36]
theorem valid48 : ∀ c∈cs48,validConstraint vs true c := by decide +kernel
def cs49 : List Constraint := [.avoid 9 10,.avoid 63 235,.avoid 64 236,.avoid 145 230,.avoid 230 232,.avoid 145 231,.avoid 145 233,.avoid 231 234,.avoid 14 30,.avoid 30 115]
theorem valid49 : ∀ c∈cs49,validConstraint vs true c := by decide +kernel
def cs50 : List Constraint := [.avoid 115 116,.avoid 108 116,.avoid 109 116,.avoid 102 108,.avoid 97 108,.avoid 101 102,.avoid 102 103,.avoid 95 101,.avoid 101 104,.avoid 95 98]
theorem valid50 : ∀ c∈cs50,validConstraint vs true c := by decide +kernel
def cs51 : List Constraint := [.avoid 95 99,.avoid 36 98,.avoid 98 100,.avoid 12 36,.avoid 10 12,.avoid 146 235,.avoid 235 237,.avoid 146 236,.avoid 146 238,.avoid 236 239]
theorem valid51 : ∀ c∈cs51,validConstraint vs true c := by decide +kernel
def cs52 : List Constraint := [.avoid 232 233,.avoid 65 232,.avoid 233 234,.avoid 66 234,.avoid 97 109,.avoid 22 109,.avoid 97 103,.avoid 103 104,.avoid 103 105,.avoid 99 104]
theorem valid52 : ∀ c∈cs52,validConstraint vs true c := by decide +kernel
def cs53 : List Constraint := [.avoid 96 104,.avoid 99 100,.avoid 23 100,.avoid 237 238,.avoid 67 237,.avoid 238 239,.avoid 68 239,.avoid 65 240,.avoid 66 241,.avoid 15 22]
theorem valid53 : ∀ c∈cs53,validConstraint vs true c := by decide +kernel
def cs54 : List Constraint := [.avoid 96 105,.avoid 105 106,.avoid 96 107,.avoid 16 23,.avoid 67 245,.avoid 68 246,.avoid 147 240,.avoid 240 242,.avoid 147 241,.avoid 147 243]
theorem valid54 : ∀ c∈cs54,validConstraint vs true c := by decide +kernel
def cs55 : List Constraint := [.avoid 241 244,.avoid 15 31,.avoid 31 106,.avoid 106 107,.avoid 32 107,.avoid 16 32,.avoid 148 245,.avoid 245 247,.avoid 148 246,.avoid 148 248]
theorem valid55 : ∀ c∈cs55,validConstraint vs true c := by decide +kernel
def cs56 : List Constraint := [.avoid 246 249,.avoid 242 243,.avoid 69 242,.avoid 243 244,.avoid 70 244,.avoid 247 248,.avoid 71 247,.avoid 248 249,.avoid 72 249,.avoid 69 158]
theorem valid56 : ∀ c∈cs56,validConstraint vs true c := by decide +kernel
def cs57 : List Constraint := [.avoid 70 161,.avoid 71 162,.avoid 72 164,.avoid 158 160,.avoid 158 159,.avoid 160 161,.avoid 132 160,.avoid 161 250,.avoid 162 163,.avoid 162 270]
theorem valid57 : ∀ c∈cs57,validConstraint vs true c := by decide +kernel
def cs58 : List Constraint := [.avoid 163 164,.avoid 134 163,.avoid 164 165,.avoid 132 159,.avoid 24 159,.avoid 132 250,.avoid 250 251,.avoid 133 250,.avoid 73 251,.avoid 251 252]
theorem valid58 : ∀ c∈cs58,validConstraint vs true c := by decide +kernel
def cs59 : List Constraint := [.avoid 73 255,.avoid 255 256,.avoid 149 255,.avoid 75 256,.avoid 256 257,.avoid 75 260,.avoid 260 261,.avoid 150 260,.avoid 77 261,.avoid 261 262]
theorem valid59 : ∀ c∈cs59,validConstraint vs true c := by decide +kernel
def cs60 : List Constraint := [.avoid 77 265,.avoid 265 266,.avoid 151 265,.avoid 79 266,.avoid 266 271,.avoid 79 267,.avoid 267 268,.avoid 152 267,.avoid 81 268,.avoid 268 272]
theorem valid60 : ∀ c∈cs60,validConstraint vs true c := by decide +kernel
def cs61 : List Constraint := [.avoid 81 166,.avoid 166 167,.avoid 153 166,.avoid 83 167,.avoid 167 168,.avoid 83 269,.avoid 269 270,.avoid 269 273,.avoid 134 270,.avoid 135 270]
theorem valid61 : ∀ c∈cs61,validConstraint vs true c := by decide +kernel
def cs62 : List Constraint := [.avoid 134 165,.avoid 25 165,.avoid 17 24,.avoid 133 252,.avoid 133 253,.avoid 252 254,.avoid 149 257,.avoid 149 258,.avoid 257 259,.avoid 150 262]
theorem valid62 : ∀ c∈cs62,validConstraint vs true c := by decide +kernel
def cs63 : List Constraint := [.avoid 150 263,.avoid 262 264,.avoid 151 271,.avoid 151 274,.avoid 271 275,.avoid 152 272,.avoid 152 276,.avoid 272 277,.avoid 153 168,.avoid 153 169]
theorem valid63 : ∀ c∈cs63,validConstraint vs true c := by decide +kernel
def cs64 : List Constraint := [.avoid 168 170,.avoid 135 273,.avoid 273 278,.avoid 135 279,.avoid 18 25,.avoid 17 33,.avoid 33 253,.avoid 253 254,.avoid 74 254,.avoid 74 258]
theorem valid64 : ∀ c∈cs64,validConstraint vs true c := by decide +kernel
def cs65 : List Constraint := [.avoid 258 259,.avoid 76 259,.avoid 76 263,.avoid 263 264,.avoid 78 264,.avoid 78 274,.avoid 274 275,.avoid 80 275,.avoid 80 276,.avoid 276 277]
theorem valid65 : ∀ c∈cs65,validConstraint vs true c := by decide +kernel
def cs66 : List Constraint := [.avoid 82 277,.avoid 82 169,.avoid 169 170,.avoid 84 170,.avoid 84 278,.avoid 278 279,.avoid 34 279,.avoid 18 34]
theorem valid66 : ∀ c∈cs66,validConstraint vs true c := by decide +kernel
def cs : List Constraint := cs0 ++ cs1 ++ cs2 ++ cs3 ++ cs4 ++ cs5 ++ cs6 ++ cs7 ++ cs8 ++ cs9 ++ cs10 ++ cs11 ++ cs12 ++ cs13 ++ cs14 ++ cs15 ++ cs16 ++ cs17 ++ cs18 ++ cs19 ++ cs20 ++ cs21 ++ cs22 ++ cs23 ++ cs24 ++ cs25 ++ cs26 ++ cs27 ++ cs28 ++ cs29 ++ cs30 ++ cs31 ++ cs32 ++ cs33 ++ cs34 ++ cs35 ++ cs36 ++ cs37 ++ cs38 ++ cs39 ++ cs40 ++ cs41 ++ cs42 ++ cs43 ++ cs44 ++ cs45 ++ cs46 ++ cs47 ++ cs48 ++ cs49 ++ cs50 ++ cs51 ++ cs52 ++ cs53 ++ cs54 ++ cs55 ++ cs56 ++ cs57 ++ cs58 ++ cs59 ++ cs60 ++ cs61 ++ cs62 ++ cs63 ++ cs64 ++ cs65 ++ cs66
theorem joinValid (xs ys : List Constraint)
    (a : ∀ c∈xs,validConstraint vs true c) (b : ∀ c∈ys,validConstraint vs true c) :
    ∀ c∈xs++ys,validConstraint vs true c := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact a c h
  · exact b c h
theorem valid : ∀ c∈cs,validConstraint vs true c := by
  unfold cs
  exact (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ (joinValid _ _ valid0 valid1) valid2) valid3) valid4) valid5) valid6) valid7) valid8) valid9) valid10) valid11) valid12) valid13) valid14) valid15) valid16) valid17) valid18) valid19) valid20) valid21) valid22) valid23) valid24) valid25) valid26) valid27) valid28) valid29) valid30) valid31) valid32) valid33) valid34) valid35) valid36) valid37) valid38) valid39) valid40) valid41) valid42) valid43) valid44) valid45) valid46) valid47) valid48) valid49) valid50) valid51) valid52) valid53) valid54) valid55) valid56) valid57) valid58) valid59) valid60) valid61) valid62) valid63) valid64) valid65) valid66)
def input (i : Nat) : Cert (base vs cs) := Cert.input _ i
#print axioms valid
end M11FrameADDI
