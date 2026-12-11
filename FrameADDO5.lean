module

public import FrameADDO4

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr1990 : Tree := .node 129 tr2 tr0
def tr1991 : Tree := .node 125 tr2 tr1990
def tr1992 : Tree := .node 124 tr1991 tr1990
def tr1993 : Tree := .node 129 tr1756 tr0
def tr1994 : Tree := .node 128 tr1993 tr0
def tr1995 : Tree := .node 123 tr1992 tr1994
def g50 : Cert (base vs cs) := Cert.group 50 [input 50,input 347,input 355,input 362] tr1995 (by decide +kernel)
def tr2003 : Tree := .node 131 tr2 tr0
def tr2004 : Tree := .node 127 tr2 tr2003
def tr2005 : Tree := .node 183 tr2 tr0
def tr2006 : Tree := .node 131 tr2005 tr0
def tr2007 : Tree := .node 128 tr2006 tr0
def tr2008 : Tree := .node 126 tr2004 tr2007
def tr2009 : Tree := .node 126 tr2003 tr2007
def tr2010 : Tree := .node 125 tr2008 tr2009
def g51 : Cert (base vs cs) := Cert.group 51 [input 51,input 349,input 356,input 364] tr2010 (by decide +kernel)
def tr2021 : Tree := .node 215 tr2 tr0
def tr2022 : Tree := .node 208 tr2 tr2021
def tr2023 : Tree := .node 217 tr2 tr0
def tr2024 : Tree := .node 215 tr2023 tr0
def tr2025 : Tree := .node 207 tr2022 tr2024
def tr2026 : Tree := .node 207 tr2021 tr2024
def tr2027 : Tree := .node 205 tr2025 tr2026
def tr2028 : Tree := .node 207 tr2022 tr0
def tr2029 : Tree := .node 207 tr2021 tr0
def tr2030 : Tree := .node 205 tr2028 tr2029
def tr2031 : Tree := .node 142 tr2027 tr2030
def g52 : Cert (base vs cs) := Cert.group 52 [input 52,input 350,input 357,input 365] tr2031 (by decide +kernel)
def tr2042 : Tree := .node 219 tr2 tr0
def tr2043 : Tree := .node 216 tr2042 tr0
def tr2044 : Tree := .node 209 tr2 tr2043
def tr2045 : Tree := .node 216 tr2 tr0
def tr2046 : Tree := .node 209 tr2045 tr2043
def tr2047 : Tree := .node 208 tr2044 tr2046
def tr2048 : Tree := .node 206 tr2047 tr2046
def tr2049 : Tree := .node 209 tr2 tr0
def tr2050 : Tree := .node 209 tr2045 tr0
def tr2051 : Tree := .node 208 tr2049 tr2050
def tr2052 : Tree := .node 206 tr2051 tr2050
def tr2053 : Tree := .node 142 tr2048 tr2052
def g53 : Cert (base vs cs) := Cert.group 53 [input 53,input 352,input 358,input 367] tr2053 (by decide +kernel)
def tr2064 : Tree := .node 220 tr2 tr0
def tr2065 : Tree := .node 213 tr2 tr2064
def tr2066 : Tree := .node 222 tr2 tr0
def tr2067 : Tree := .node 220 tr2066 tr0
def tr2068 : Tree := .node 212 tr2065 tr2067
def tr2069 : Tree := .node 212 tr2064 tr2067
def tr2070 : Tree := .node 210 tr2068 tr2069
def tr2071 : Tree := .node 212 tr2065 tr0
def tr2072 : Tree := .node 212 tr2064 tr0
def tr2073 : Tree := .node 210 tr2071 tr2072
def tr2074 : Tree := .node 143 tr2070 tr2073
def g54 : Cert (base vs cs) := Cert.group 54 [input 54,input 368,input 380,input 388] tr2074 (by decide +kernel)
def tr2085 : Tree := .node 224 tr2 tr0
def tr2086 : Tree := .node 221 tr2085 tr0
def tr2087 : Tree := .node 214 tr2 tr2086
def tr2088 : Tree := .node 221 tr2 tr0
def tr2089 : Tree := .node 214 tr2088 tr2086
def tr2090 : Tree := .node 213 tr2087 tr2089
def tr2091 : Tree := .node 211 tr2090 tr2089
def tr2092 : Tree := .node 214 tr2088 tr0
def tr2093 : Tree := .node 213 tr1971 tr2092
def tr2094 : Tree := .node 211 tr2093 tr2092
def tr2095 : Tree := .node 143 tr2091 tr2094
def g55 : Cert (base vs cs) := Cert.group 55 [input 55,input 370,input 381,input 390] tr2095 (by decide +kernel)
def tr2103 : Tree := .node 124 tr2 tr0
def tr2104 : Tree := .node 119 tr2 tr2103
def tr2105 : Tree := .node 118 tr2104 tr2103
def tr2106 : Tree := .node 123 tr2103 tr0
def tr2107 : Tree := .node 122 tr2106 tr0
def tr2108 : Tree := .node 117 tr2105 tr2107
def g56 : Cert (base vs cs) := Cert.group 56 [input 56,input 371,input 382,input 391] tr2108 (by decide +kernel)
def tr2116 : Tree := .node 127 tr2 tr0
def tr2117 : Tree := .node 121 tr2 tr2116
def tr2118 : Tree := .node 126 tr2116 tr0
def tr2119 : Tree := .node 122 tr2118 tr0
def tr2120 : Tree := .node 120 tr2117 tr2119
def tr2121 : Tree := .node 120 tr2116 tr2119
def tr2122 : Tree := .node 119 tr2120 tr2121
def g57 : Cert (base vs cs) := Cert.group 57 [input 57,input 373,input 383,input 393] tr2122 (by decide +kernel)
def tr2133 : Tree := .node 225 tr2 tr0
def tr2134 : Tree := .node 218 tr2 tr2133
def tr2135 : Tree := .node 227 tr2 tr0
def tr2136 : Tree := .node 225 tr2135 tr0
def tr2137 : Tree := .node 217 tr2134 tr2136
def tr2138 : Tree := .node 217 tr2133 tr2136
def tr2139 : Tree := .node 215 tr2137 tr2138
def tr2140 : Tree := .node 217 tr2134 tr0
def tr2141 : Tree := .node 217 tr2133 tr0
def tr2142 : Tree := .node 215 tr2140 tr2141
def tr2143 : Tree := .node 144 tr2139 tr2142
def g58 : Cert (base vs cs) := Cert.group 58 [input 58,input 377,input 386,input 397] tr2143 (by decide +kernel)
def tr2154 : Tree := .node 229 tr2 tr0
def tr2155 : Tree := .node 226 tr2154 tr0
def tr2156 : Tree := .node 219 tr2 tr2155
def tr2157 : Tree := .node 226 tr2 tr0
def tr2158 : Tree := .node 219 tr2157 tr2155
def tr2159 : Tree := .node 218 tr2156 tr2158
def tr2160 : Tree := .node 216 tr2159 tr2158
def tr2161 : Tree := .node 219 tr2157 tr0
def tr2162 : Tree := .node 218 tr2042 tr2161
def tr2163 : Tree := .node 216 tr2162 tr2161
def tr2164 : Tree := .node 144 tr2160 tr2163
def g59 : Cert (base vs cs) := Cert.group 59 [input 59,input 379,input 387,input 399] tr2164 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
