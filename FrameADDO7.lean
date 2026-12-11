module

public import FrameADDO6

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def tr2367 : Tree := .node 250 tr2 tr0
def tr2368 : Tree := .node 244 tr2 tr2367
def tr2369 : Tree := .node 243 tr2294 tr0
def tr2370 : Tree := .node 241 tr2369 tr0
def tr2371 : Tree := .node 161 tr2368 tr2370
def tr2372 : Tree := .node 161 tr2294 tr2370
def tr2373 : Tree := .node 160 tr2371 tr2372
def g70 : Cert (base vs cs) := Cert.group 70 [input 70,input 482,input 487,input 492] tr2373 (by decide +kernel)
def tr2381 : Tree := .node 270 tr2 tr0
def tr2382 : Tree := .node 247 tr2 tr2381
def tr2383 : Tree := .node 163 tr2382 tr2317
def tr2384 : Tree := .node 248 tr2 tr0
def tr2385 : Tree := .node 247 tr2384 tr0
def tr2386 : Tree := .node 245 tr2385 tr0
def tr2387 : Tree := .node 162 tr2383 tr2386
def g71 : Cert (base vs cs) := Cert.group 71 [input 71,input 483,input 488,input 493] tr2387 (by decide +kernel)
def tr2395 : Tree := .node 165 tr2 tr2336
def tr2396 : Tree := .node 248 tr2336 tr0
def tr2397 : Tree := .node 246 tr2396 tr0
def tr2398 : Tree := .node 164 tr2395 tr2397
def tr2399 : Tree := .node 164 tr2336 tr2397
def tr2400 : Tree := .node 163 tr2398 tr2399
def g72 : Cert (base vs cs) := Cert.group 72 [input 72,input 485,input 489,input 495] tr2400 (by decide +kernel)
def tr2411 : Tree := .node 255 tr2 tr0
def tr2412 : Tree := .node 252 tr2 tr2411
def tr2413 : Tree := .node 256 tr2 tr0
def tr2414 : Tree := .node 255 tr2413 tr0
def tr2415 : Tree := .node 251 tr2412 tr2414
def tr2416 : Tree := .node 251 tr2411 tr2414
def tr2417 : Tree := .node 250 tr2415 tr2416
def tr2418 : Tree := .node 251 tr2412 tr0
def tr2419 : Tree := .node 251 tr2411 tr0
def tr2420 : Tree := .node 250 tr2418 tr2419
def tr2421 : Tree := .node 149 tr2417 tr2420
def g73 : Cert (base vs cs) := Cert.group 73 [input 73,input 499,input 500,input 501] tr2421 (by decide +kernel)
def tr2432 : Tree := .node 259 tr2 tr0
def tr2433 : Tree := .node 258 tr2432 tr0
def tr2434 : Tree := .node 254 tr2 tr2433
def tr2435 : Tree := .node 258 tr2 tr0
def tr2436 : Tree := .node 254 tr2435 tr2433
def tr2437 : Tree := .node 253 tr2434 tr2436
def tr2438 : Tree := .node 252 tr2437 tr2436
def tr2439 : Tree := .node 254 tr2 tr0
def tr2440 : Tree := .node 254 tr2435 tr0
def tr2441 : Tree := .node 253 tr2439 tr2440
def tr2442 : Tree := .node 252 tr2441 tr2440
def tr2443 : Tree := .node 149 tr2438 tr2442
def g74 : Cert (base vs cs) := Cert.group 74 [input 74,input 539,input 540,input 541] tr2443 (by decide +kernel)
def tr2454 : Tree := .node 260 tr2 tr0
def tr2455 : Tree := .node 257 tr2 tr2454
def tr2456 : Tree := .node 261 tr2 tr0
def tr2457 : Tree := .node 260 tr2456 tr0
def tr2458 : Tree := .node 256 tr2455 tr2457
def tr2459 : Tree := .node 256 tr2454 tr2457
def tr2460 : Tree := .node 255 tr2458 tr2459
def tr2461 : Tree := .node 256 tr2455 tr0
def tr2462 : Tree := .node 256 tr2454 tr0
def tr2463 : Tree := .node 255 tr2461 tr2462
def tr2464 : Tree := .node 150 tr2460 tr2463
def g75 : Cert (base vs cs) := Cert.group 75 [input 75,input 502,input 503,input 504] tr2464 (by decide +kernel)
def tr2475 : Tree := .node 264 tr2 tr0
def tr2476 : Tree := .node 263 tr2475 tr0
def tr2477 : Tree := .node 259 tr2 tr2476
def tr2478 : Tree := .node 263 tr2 tr0
def tr2479 : Tree := .node 259 tr2478 tr2476
def tr2480 : Tree := .node 258 tr2477 tr2479
def tr2481 : Tree := .node 257 tr2480 tr2479
def tr2482 : Tree := .node 259 tr2478 tr0
def tr2483 : Tree := .node 258 tr2432 tr2482
def tr2484 : Tree := .node 257 tr2483 tr2482
def tr2485 : Tree := .node 150 tr2481 tr2484
def g76 : Cert (base vs cs) := Cert.group 76 [input 76,input 542,input 543,input 544] tr2485 (by decide +kernel)
def tr2496 : Tree := .node 265 tr2 tr0
def tr2497 : Tree := .node 262 tr2 tr2496
def tr2498 : Tree := .node 266 tr2 tr0
def tr2499 : Tree := .node 265 tr2498 tr0
def tr2500 : Tree := .node 261 tr2497 tr2499
def tr2501 : Tree := .node 261 tr2496 tr2499
def tr2502 : Tree := .node 260 tr2500 tr2501
def tr2503 : Tree := .node 261 tr2497 tr0
def tr2504 : Tree := .node 261 tr2496 tr0
def tr2505 : Tree := .node 260 tr2503 tr2504
def tr2506 : Tree := .node 151 tr2502 tr2505
def g77 : Cert (base vs cs) := Cert.group 77 [input 77,input 505,input 506,input 507] tr2506 (by decide +kernel)
def tr2517 : Tree := .node 275 tr2 tr0
def tr2518 : Tree := .node 274 tr2517 tr0
def tr2519 : Tree := .node 264 tr2 tr2518
def tr2520 : Tree := .node 274 tr2 tr0
def tr2521 : Tree := .node 264 tr2520 tr2518
def tr2522 : Tree := .node 263 tr2519 tr2521
def tr2523 : Tree := .node 262 tr2522 tr2521
def tr2524 : Tree := .node 264 tr2520 tr0
def tr2525 : Tree := .node 263 tr2475 tr2524
def tr2526 : Tree := .node 262 tr2525 tr2524
def tr2527 : Tree := .node 151 tr2523 tr2526
def g78 : Cert (base vs cs) := Cert.group 78 [input 78,input 545,input 546,input 547] tr2527 (by decide +kernel)
def tr2538 : Tree := .node 271 tr2 tr0
def tr2539 : Tree := .node 267 tr2 tr2538
def tr2540 : Tree := .node 268 tr2 tr0
def tr2541 : Tree := .node 267 tr2540 tr0
def tr2542 : Tree := .node 266 tr2539 tr2541
def tr2543 : Tree := .node 267 tr2 tr0
def tr2544 : Tree := .node 266 tr2543 tr2541
def tr2545 : Tree := .node 265 tr2542 tr2544
def tr2546 : Tree := .node 266 tr2539 tr0
def tr2547 : Tree := .node 266 tr2543 tr0
def tr2548 : Tree := .node 265 tr2546 tr2547
def tr2549 : Tree := .node 152 tr2545 tr2548
def g79 : Cert (base vs cs) := Cert.group 79 [input 79,input 508,input 509,input 510] tr2549 (by decide +kernel)
end PerforatedGridProofFrameADDO

end
