module

public import FrameADDO5

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr2172 : Tree := .node 113 tr2 tr0
def tr2173 : Tree := .node 112 tr2 tr2172
def tr2174 : Tree := .node 111 tr2173 tr2172
def tr2175 : Tree := .node 121 tr2 tr0
def tr2176 : Tree := .node 114 tr2175 tr0
def tr2177 : Tree := .node 113 tr2176 tr0
def tr2178 : Tree := .node 110 tr2174 tr2177
def g60 : Cert (base vs cs) := Cert.group 60 [input 60,input 406,input 407,input 408] tr2178 (by decide +kernel)
def tr2189 : Tree := .node 230 tr2 tr0
def tr2190 : Tree := .node 223 tr2 tr2189
def tr2191 : Tree := .node 232 tr2 tr0
def tr2192 : Tree := .node 230 tr2191 tr0
def tr2193 : Tree := .node 222 tr2190 tr2192
def tr2194 : Tree := .node 222 tr2189 tr2192
def tr2195 : Tree := .node 220 tr2193 tr2194
def tr2196 : Tree := .node 222 tr2190 tr0
def tr2197 : Tree := .node 222 tr2189 tr0
def tr2198 : Tree := .node 220 tr2196 tr2197
def tr2199 : Tree := .node 145 tr2195 tr2198
def g61 : Cert (base vs cs) := Cert.group 61 [input 61,input 400,input 418,input 430] tr2199 (by decide +kernel)
def tr2210 : Tree := .node 234 tr2 tr0
def tr2211 : Tree := .node 231 tr2210 tr0
def tr2212 : Tree := .node 224 tr2 tr2211
def tr2213 : Tree := .node 231 tr2 tr0
def tr2214 : Tree := .node 224 tr2213 tr2211
def tr2215 : Tree := .node 223 tr2212 tr2214
def tr2216 : Tree := .node 221 tr2215 tr2214
def tr2217 : Tree := .node 224 tr2213 tr0
def tr2218 : Tree := .node 223 tr2085 tr2217
def tr2219 : Tree := .node 221 tr2218 tr2217
def tr2220 : Tree := .node 145 tr2216 tr2219
def g62 : Cert (base vs cs) := Cert.group 62 [input 62,input 402,input 419,input 432] tr2220 (by decide +kernel)
def tr2231 : Tree := .node 235 tr2 tr0
def tr2232 : Tree := .node 228 tr2 tr2231
def tr2233 : Tree := .node 237 tr2 tr0
def tr2234 : Tree := .node 235 tr2233 tr0
def tr2235 : Tree := .node 227 tr2232 tr2234
def tr2236 : Tree := .node 227 tr2231 tr2234
def tr2237 : Tree := .node 225 tr2235 tr2236
def tr2238 : Tree := .node 227 tr2232 tr0
def tr2239 : Tree := .node 227 tr2231 tr0
def tr2240 : Tree := .node 225 tr2238 tr2239
def tr2241 : Tree := .node 146 tr2237 tr2240
def g63 : Cert (base vs cs) := Cert.group 63 [input 63,input 415,input 428,input 445] tr2241 (by decide +kernel)
def tr2252 : Tree := .node 239 tr2 tr0
def tr2253 : Tree := .node 236 tr2252 tr0
def tr2254 : Tree := .node 229 tr2 tr2253
def tr2255 : Tree := .node 236 tr2 tr0
def tr2256 : Tree := .node 229 tr2255 tr2253
def tr2257 : Tree := .node 228 tr2254 tr2256
def tr2258 : Tree := .node 226 tr2257 tr2256
def tr2259 : Tree := .node 229 tr2255 tr0
def tr2260 : Tree := .node 228 tr2154 tr2259
def tr2261 : Tree := .node 226 tr2260 tr2259
def tr2262 : Tree := .node 146 tr2258 tr2261
def g64 : Cert (base vs cs) := Cert.group 64 [input 64,input 417,input 429,input 447] tr2262 (by decide +kernel)
def tr2273 : Tree := .node 240 tr2 tr0
def tr2274 : Tree := .node 233 tr2 tr2273
def tr2275 : Tree := .node 242 tr2 tr0
def tr2276 : Tree := .node 240 tr2275 tr0
def tr2277 : Tree := .node 232 tr2274 tr2276
def tr2278 : Tree := .node 232 tr2273 tr2276
def tr2279 : Tree := .node 230 tr2277 tr2278
def tr2280 : Tree := .node 232 tr2274 tr0
def tr2281 : Tree := .node 232 tr2273 tr0
def tr2282 : Tree := .node 230 tr2280 tr2281
def tr2283 : Tree := .node 147 tr2279 tr2282
def g65 : Cert (base vs cs) := Cert.group 65 [input 65,input 448,input 460,input 468] tr2283 (by decide +kernel)
def tr2294 : Tree := .node 244 tr2 tr0
def tr2295 : Tree := .node 241 tr2294 tr0
def tr2296 : Tree := .node 234 tr2 tr2295
def tr2297 : Tree := .node 241 tr2 tr0
def tr2298 : Tree := .node 234 tr2297 tr2295
def tr2299 : Tree := .node 233 tr2296 tr2298
def tr2300 : Tree := .node 231 tr2299 tr2298
def tr2301 : Tree := .node 234 tr2297 tr0
def tr2302 : Tree := .node 233 tr2210 tr2301
def tr2303 : Tree := .node 231 tr2302 tr2301
def tr2304 : Tree := .node 147 tr2300 tr2303
def g66 : Cert (base vs cs) := Cert.group 66 [input 66,input 450,input 461,input 470] tr2304 (by decide +kernel)
def tr2315 : Tree := .node 245 tr2 tr0
def tr2316 : Tree := .node 238 tr2 tr2315
def tr2317 : Tree := .node 247 tr2 tr0
def tr2318 : Tree := .node 245 tr2317 tr0
def tr2319 : Tree := .node 237 tr2316 tr2318
def tr2320 : Tree := .node 237 tr2315 tr2318
def tr2321 : Tree := .node 235 tr2319 tr2320
def tr2322 : Tree := .node 237 tr2316 tr0
def tr2323 : Tree := .node 237 tr2315 tr0
def tr2324 : Tree := .node 235 tr2322 tr2323
def tr2325 : Tree := .node 148 tr2321 tr2324
def g67 : Cert (base vs cs) := Cert.group 67 [input 67,input 457,input 466,input 477] tr2325 (by decide +kernel)
def tr2336 : Tree := .node 249 tr2 tr0
def tr2337 : Tree := .node 246 tr2336 tr0
def tr2338 : Tree := .node 239 tr2 tr2337
def tr2339 : Tree := .node 246 tr2 tr0
def tr2340 : Tree := .node 239 tr2339 tr2337
def tr2341 : Tree := .node 238 tr2338 tr2340
def tr2342 : Tree := .node 236 tr2341 tr2340
def tr2343 : Tree := .node 239 tr2339 tr0
def tr2344 : Tree := .node 238 tr2252 tr2343
def tr2345 : Tree := .node 236 tr2344 tr2343
def tr2346 : Tree := .node 148 tr2342 tr2345
def g68 : Cert (base vs cs) := Cert.group 68 [input 68,input 459,input 467,input 479] tr2346 (by decide +kernel)
def tr2354 : Tree := .node 160 tr2 tr2275
def tr2355 : Tree := .node 159 tr2354 tr2275
def tr2356 : Tree := .node 243 tr2 tr0
def tr2357 : Tree := .node 242 tr2356 tr0
def tr2358 : Tree := .node 240 tr2357 tr0
def tr2359 : Tree := .node 158 tr2355 tr2358
def g69 : Cert (base vs cs) := Cert.group 69 [input 69,input 480,input 486,input 490] tr2359 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
