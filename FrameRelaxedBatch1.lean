module

public import FrameRelaxedBatch0

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum40_0 : Cert (base vs cs) := Cert.plusRel relZero (input 40) PerforatedGridProofFrameADDI.tr43 PerforatedGridProofFrameADDI.rrel1454
def relSum40_1 : Cert (base vs cs) := Cert.plusRel relSum40_0 (input 286) PerforatedGridProofFrameADDI.tr2485 PerforatedGridProofFrameADDI.rrel1458
def relSum40_2 : Cert (base vs cs) := Cert.plusRel relSum40_1 (input 287) PerforatedGridProofFrameADDI.tr2489 PerforatedGridProofFrameADDI.rrel1466
def relSum40_3 : Cert (base vs cs) := Cert.plusRel relSum40_2 (input 288) PerforatedGridProofFrameADDI.tr2494 PerforatedGridProofFrameADDI.rrel1482
def relSum40_4 : Cert (base vs cs) := Cert.plusRel relSum40_3 (input 572) PerforatedGridProofFrameADDI.tr2496 PerforatedGridProofFrameADDI.rrel1490
def relSum40_5 : Cert (base vs cs) := Cert.plusRel relSum40_4 (input 574) PerforatedGridProofFrameADDI.tr2499 PerforatedGridProofFrameADDI.rrel1494
def g40 : Cert (base vs cs) := Cert.minRel 40 relSum40_5 PerforatedGridProofFrameADDI.tr2493 PerforatedGridProofFrameADDI.tr2498 PerforatedGridProofFrameADDI.tr2508 (by rfl) PerforatedGridProofFrameADDI.rrel1506
def relSum41_0 : Cert (base vs cs) := Cert.plusRel relZero (input 41) PerforatedGridProofFrameADDI.tr44 PerforatedGridProofFrameADDI.rrel1507
def relSum41_1 : Cert (base vs cs) := Cert.plusRel relSum41_0 (input 326) PerforatedGridProofFrameADDI.tr2509 PerforatedGridProofFrameADDI.rrel1511
def relSum41_2 : Cert (base vs cs) := Cert.plusRel relSum41_1 (input 327) PerforatedGridProofFrameADDI.tr2512 PerforatedGridProofFrameADDI.rrel1518
def relSum41_3 : Cert (base vs cs) := Cert.plusRel relSum41_2 (input 328) PerforatedGridProofFrameADDI.tr2518 PerforatedGridProofFrameADDI.rrel1533
def relSum41_4 : Cert (base vs cs) := Cert.plusRel relSum41_3 (input 634) PerforatedGridProofFrameADDI.tr2520 PerforatedGridProofFrameADDI.rrel1542
def relSum41_5 : Cert (base vs cs) := Cert.plusRel relSum41_4 (input 635) PerforatedGridProofFrameADDI.tr2523 PerforatedGridProofFrameADDI.rrel1546
def g41 : Cert (base vs cs) := Cert.minRel 41 relSum41_5 PerforatedGridProofFrameADDI.tr2517 PerforatedGridProofFrameADDI.tr2522 PerforatedGridProofFrameADDI.tr2533 (by rfl) PerforatedGridProofFrameADDI.rrel1559
def relSum42_0 : Cert (base vs cs) := Cert.plusRel relZero (input 42) PerforatedGridProofFrameADDI.tr45 PerforatedGridProofFrameADDI.rrel1560
def relSum42_1 : Cert (base vs cs) := Cert.plusRel relSum42_0 (input 289) PerforatedGridProofFrameADDI.tr2534 PerforatedGridProofFrameADDI.rrel1564
def relSum42_2 : Cert (base vs cs) := Cert.plusRel relSum42_1 (input 290) PerforatedGridProofFrameADDI.tr2538 PerforatedGridProofFrameADDI.rrel1572
def relSum42_3 : Cert (base vs cs) := Cert.plusRel relSum42_2 (input 291) PerforatedGridProofFrameADDI.tr2543 PerforatedGridProofFrameADDI.rrel1588
def relSum42_4 : Cert (base vs cs) := Cert.plusRel relSum42_3 (input 577) PerforatedGridProofFrameADDI.tr2545 PerforatedGridProofFrameADDI.rrel1596
def relSum42_5 : Cert (base vs cs) := Cert.plusRel relSum42_4 (input 579) PerforatedGridProofFrameADDI.tr2548 PerforatedGridProofFrameADDI.rrel1600
def g42 : Cert (base vs cs) := Cert.minRel 42 relSum42_5 PerforatedGridProofFrameADDI.tr2542 PerforatedGridProofFrameADDI.tr2547 PerforatedGridProofFrameADDI.tr2557 (by rfl) PerforatedGridProofFrameADDI.rrel1612
def relSum43_0 : Cert (base vs cs) := Cert.plusRel relZero (input 43) PerforatedGridProofFrameADDI.tr46 PerforatedGridProofFrameADDI.rrel1613
def relSum43_1 : Cert (base vs cs) := Cert.plusRel relSum43_0 (input 329) PerforatedGridProofFrameADDI.tr2558 PerforatedGridProofFrameADDI.rrel1615
def relSum43_2 : Cert (base vs cs) := Cert.plusRel relSum43_1 (input 330) PerforatedGridProofFrameADDI.tr2561 PerforatedGridProofFrameADDI.rrel1622
def relSum43_3 : Cert (base vs cs) := Cert.plusRel relSum43_2 (input 331) PerforatedGridProofFrameADDI.tr2567 PerforatedGridProofFrameADDI.rrel1637
def relSum43_4 : Cert (base vs cs) := Cert.plusRel relSum43_3 (input 637) PerforatedGridProofFrameADDI.tr2569 PerforatedGridProofFrameADDI.rrel1646
def relSum43_5 : Cert (base vs cs) := Cert.plusRel relSum43_4 (input 638) PerforatedGridProofFrameADDI.tr2572 PerforatedGridProofFrameADDI.rrel1650
def g43 : Cert (base vs cs) := Cert.minRel 43 relSum43_5 PerforatedGridProofFrameADDI.tr2566 PerforatedGridProofFrameADDI.tr2571 PerforatedGridProofFrameADDI.tr2582 (by rfl) PerforatedGridProofFrameADDI.rrel1663
def relSum44_0 : Cert (base vs cs) := Cert.plusRel relZero (input 44) PerforatedGridProofFrameADDI.tr47 PerforatedGridProofFrameADDI.rrel1664
def relSum44_1 : Cert (base vs cs) := Cert.plusRel relSum44_0 (input 292) PerforatedGridProofFrameADDI.tr2583 PerforatedGridProofFrameADDI.rrel1668
def relSum44_2 : Cert (base vs cs) := Cert.plusRel relSum44_1 (input 293) PerforatedGridProofFrameADDI.tr2587 PerforatedGridProofFrameADDI.rrel1676
def relSum44_3 : Cert (base vs cs) := Cert.plusRel relSum44_2 (input 294) PerforatedGridProofFrameADDI.tr2592 PerforatedGridProofFrameADDI.rrel1692
def relSum44_4 : Cert (base vs cs) := Cert.plusRel relSum44_3 (input 582) PerforatedGridProofFrameADDI.tr2594 PerforatedGridProofFrameADDI.rrel1700
def relSum44_5 : Cert (base vs cs) := Cert.plusRel relSum44_4 (input 584) PerforatedGridProofFrameADDI.tr2597 PerforatedGridProofFrameADDI.rrel1704
def g44 : Cert (base vs cs) := Cert.minRel 44 relSum44_5 PerforatedGridProofFrameADDI.tr2591 PerforatedGridProofFrameADDI.tr2596 PerforatedGridProofFrameADDI.tr2606 (by rfl) PerforatedGridProofFrameADDI.rrel1716
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum45_0 : Cert (base vs cs) := Cert.plusRel relZero (input 45) PerforatedGridProofFrameADDI.tr48 PerforatedGridProofFrameADDI.rrel1717
def relSum45_1 : Cert (base vs cs) := Cert.plusRel relSum45_0 (input 332) PerforatedGridProofFrameADDI.tr2607 PerforatedGridProofFrameADDI.rrel1719
def relSum45_2 : Cert (base vs cs) := Cert.plusRel relSum45_1 (input 333) PerforatedGridProofFrameADDI.tr2610 PerforatedGridProofFrameADDI.rrel1726
def relSum45_3 : Cert (base vs cs) := Cert.plusRel relSum45_2 (input 334) PerforatedGridProofFrameADDI.tr2616 PerforatedGridProofFrameADDI.rrel1741
def relSum45_4 : Cert (base vs cs) := Cert.plusRel relSum45_3 (input 640) PerforatedGridProofFrameADDI.tr2618 PerforatedGridProofFrameADDI.rrel1750
def relSum45_5 : Cert (base vs cs) := Cert.plusRel relSum45_4 (input 641) PerforatedGridProofFrameADDI.tr2621 PerforatedGridProofFrameADDI.rrel1754
def g45 : Cert (base vs cs) := Cert.minRel 45 relSum45_5 PerforatedGridProofFrameADDI.tr2615 PerforatedGridProofFrameADDI.tr2620 PerforatedGridProofFrameADDI.tr2631 (by rfl) PerforatedGridProofFrameADDI.rrel1767
def relSum46_0 : Cert (base vs cs) := Cert.plusRel relZero (input 46) PerforatedGridProofFrameADDI.tr49 PerforatedGridProofFrameADDI.rrel1768
def relSum46_1 : Cert (base vs cs) := Cert.plusRel relSum46_0 (input 295) PerforatedGridProofFrameADDI.tr2632 PerforatedGridProofFrameADDI.rrel1772
def relSum46_2 : Cert (base vs cs) := Cert.plusRel relSum46_1 (input 296) PerforatedGridProofFrameADDI.tr2634 PerforatedGridProofFrameADDI.rrel1778
def relSum46_3 : Cert (base vs cs) := Cert.plusRel relSum46_2 (input 297) PerforatedGridProofFrameADDI.tr2638 PerforatedGridProofFrameADDI.rrel1783
def relSum46_4 : Cert (base vs cs) := Cert.plusRel relSum46_3 (input 587) PerforatedGridProofFrameADDI.tr2640 PerforatedGridProofFrameADDI.rrel1788
def relSum46_5 : Cert (base vs cs) := Cert.plusRel relSum46_4 (input 589) PerforatedGridProofFrameADDI.tr2642 PerforatedGridProofFrameADDI.rrel1792
def g46 : Cert (base vs cs) := Cert.minRel 46 relSum46_5 PerforatedGridProofFrameADDI.tr2637 PerforatedGridProofFrameADDI.tr2641 PerforatedGridProofFrameADDI.tr2646 (by rfl) PerforatedGridProofFrameADDI.rrel1800
def relSum47_0 : Cert (base vs cs) := Cert.plusRel relZero (input 47) PerforatedGridProofFrameADDI.tr50 PerforatedGridProofFrameADDI.rrel1801
def relSum47_1 : Cert (base vs cs) := Cert.plusRel relSum47_0 (input 335) PerforatedGridProofFrameADDI.tr2647 PerforatedGridProofFrameADDI.rrel1803
def relSum47_2 : Cert (base vs cs) := Cert.plusRel relSum47_1 (input 336) PerforatedGridProofFrameADDI.tr2649 PerforatedGridProofFrameADDI.rrel1809
def relSum47_3 : Cert (base vs cs) := Cert.plusRel relSum47_2 (input 337) PerforatedGridProofFrameADDI.tr2653 PerforatedGridProofFrameADDI.rrel1817
def relSum47_4 : Cert (base vs cs) := Cert.plusRel relSum47_3 (input 643) PerforatedGridProofFrameADDI.tr2655 PerforatedGridProofFrameADDI.rrel1824
def relSum47_5 : Cert (base vs cs) := Cert.plusRel relSum47_4 (input 644) PerforatedGridProofFrameADDI.tr2657 PerforatedGridProofFrameADDI.rrel1828
def g47 : Cert (base vs cs) := Cert.minRel 47 relSum47_5 PerforatedGridProofFrameADDI.tr2652 PerforatedGridProofFrameADDI.tr2656 PerforatedGridProofFrameADDI.tr2662 (by rfl) PerforatedGridProofFrameADDI.rrel1835
def relSum48_0 : Cert (base vs cs) := Cert.plusRel relZero (input 48) PerforatedGridProofFrameADDI.tr51 PerforatedGridProofFrameADDI.rrel1836
def relSum48_1 : Cert (base vs cs) := Cert.plusRel relSum48_0 (input 341) PerforatedGridProofFrameADDI.tr2663 PerforatedGridProofFrameADDI.rrel1840
def relSum48_2 : Cert (base vs cs) := Cert.plusRel relSum48_1 (input 350) PerforatedGridProofFrameADDI.tr2667 PerforatedGridProofFrameADDI.rrel1848
def relSum48_3 : Cert (base vs cs) := Cert.plusRel relSum48_2 (input 356) PerforatedGridProofFrameADDI.tr2672 PerforatedGridProofFrameADDI.rrel1864
def relSum48_4 : Cert (base vs cs) := Cert.plusRel relSum48_3 (input 652) PerforatedGridProofFrameADDI.tr2674 PerforatedGridProofFrameADDI.rrel1872
def relSum48_5 : Cert (base vs cs) := Cert.plusRel relSum48_4 (input 663) PerforatedGridProofFrameADDI.tr2677 PerforatedGridProofFrameADDI.rrel1876
def g48 : Cert (base vs cs) := Cert.minRel 48 relSum48_5 PerforatedGridProofFrameADDI.tr2671 PerforatedGridProofFrameADDI.tr2676 PerforatedGridProofFrameADDI.tr2686 (by rfl) PerforatedGridProofFrameADDI.rrel1888
def relSum49_0 : Cert (base vs cs) := Cert.plusRel relZero (input 49) PerforatedGridProofFrameADDI.tr52 PerforatedGridProofFrameADDI.rrel1889
def relSum49_1 : Cert (base vs cs) := Cert.plusRel relSum49_0 (input 343) PerforatedGridProofFrameADDI.tr2687 PerforatedGridProofFrameADDI.rrel1893
def relSum49_2 : Cert (base vs cs) := Cert.plusRel relSum49_1 (input 351) PerforatedGridProofFrameADDI.tr2690 PerforatedGridProofFrameADDI.rrel1900
def relSum49_3 : Cert (base vs cs) := Cert.plusRel relSum49_2 (input 358) PerforatedGridProofFrameADDI.tr2696 PerforatedGridProofFrameADDI.rrel1915
def relSum49_4 : Cert (base vs cs) := Cert.plusRel relSum49_3 (input 654) PerforatedGridProofFrameADDI.tr2698 PerforatedGridProofFrameADDI.rrel1924
def relSum49_5 : Cert (base vs cs) := Cert.plusRel relSum49_4 (input 664) PerforatedGridProofFrameADDI.tr2701 PerforatedGridProofFrameADDI.rrel1928
def g49 : Cert (base vs cs) := Cert.minRel 49 relSum49_5 PerforatedGridProofFrameADDI.tr2695 PerforatedGridProofFrameADDI.tr2700 PerforatedGridProofFrameADDI.tr2711 (by rfl) PerforatedGridProofFrameADDI.rrel1941
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum50_0 : Cert (base vs cs) := Cert.plusRel relZero (input 50) PerforatedGridProofFrameADDI.tr53 PerforatedGridProofFrameADDI.rrel1942
def relSum50_1 : Cert (base vs cs) := Cert.plusRel relSum50_0 (input 344) PerforatedGridProofFrameADDI.tr2712 PerforatedGridProofFrameADDI.rrel1945
def relSum50_2 : Cert (base vs cs) := Cert.plusRel relSum50_1 (input 352) PerforatedGridProofFrameADDI.tr2714 PerforatedGridProofFrameADDI.rrel1951
def relSum50_3 : Cert (base vs cs) := Cert.plusRel relSum50_2 (input 359) PerforatedGridProofFrameADDI.tr2718 PerforatedGridProofFrameADDI.rrel1957
def relSum50_4 : Cert (base vs cs) := Cert.plusRel relSum50_3 (input 656) PerforatedGridProofFrameADDI.tr2720 PerforatedGridProofFrameADDI.rrel1963
def relSum50_5 : Cert (base vs cs) := Cert.plusRel relSum50_4 (input 665) PerforatedGridProofFrameADDI.tr2722 PerforatedGridProofFrameADDI.rrel1967
def g50 : Cert (base vs cs) := Cert.minRel 50 relSum50_5 PerforatedGridProofFrameADDI.tr2717 PerforatedGridProofFrameADDI.tr2721 PerforatedGridProofFrameADDI.tr2726 (by rfl) PerforatedGridProofFrameADDI.rrel1974
def relSum51_0 : Cert (base vs cs) := Cert.plusRel relZero (input 51) PerforatedGridProofFrameADDI.tr54 PerforatedGridProofFrameADDI.rrel1975
def relSum51_1 : Cert (base vs cs) := Cert.plusRel relSum51_0 (input 346) PerforatedGridProofFrameADDI.tr2727 PerforatedGridProofFrameADDI.rrel1979
def relSum51_2 : Cert (base vs cs) := Cert.plusRel relSum51_1 (input 353) PerforatedGridProofFrameADDI.tr2729 PerforatedGridProofFrameADDI.rrel1985
def relSum51_3 : Cert (base vs cs) := Cert.plusRel relSum51_2 (input 361) PerforatedGridProofFrameADDI.tr2733 PerforatedGridProofFrameADDI.rrel1993
def relSum51_4 : Cert (base vs cs) := Cert.plusRel relSum51_3 (input 658) PerforatedGridProofFrameADDI.tr2735 PerforatedGridProofFrameADDI.rrel1999
def relSum51_5 : Cert (base vs cs) := Cert.plusRel relSum51_4 (input 666) PerforatedGridProofFrameADDI.tr2737 PerforatedGridProofFrameADDI.rrel2003
def g51 : Cert (base vs cs) := Cert.minRel 51 relSum51_5 PerforatedGridProofFrameADDI.tr2732 PerforatedGridProofFrameADDI.tr2736 PerforatedGridProofFrameADDI.tr2742 (by rfl) PerforatedGridProofFrameADDI.rrel2012
def relSum52_0 : Cert (base vs cs) := Cert.plusRel relZero (input 52) PerforatedGridProofFrameADDI.tr55 PerforatedGridProofFrameADDI.rrel2013
def relSum52_1 : Cert (base vs cs) := Cert.plusRel relSum52_0 (input 347) PerforatedGridProofFrameADDI.tr2743 PerforatedGridProofFrameADDI.rrel2017
def relSum52_2 : Cert (base vs cs) := Cert.plusRel relSum52_1 (input 354) PerforatedGridProofFrameADDI.tr2747 PerforatedGridProofFrameADDI.rrel2025
def relSum52_3 : Cert (base vs cs) := Cert.plusRel relSum52_2 (input 362) PerforatedGridProofFrameADDI.tr2752 PerforatedGridProofFrameADDI.rrel2041
def relSum52_4 : Cert (base vs cs) := Cert.plusRel relSum52_3 (input 660) PerforatedGridProofFrameADDI.tr2754 PerforatedGridProofFrameADDI.rrel2049
def relSum52_5 : Cert (base vs cs) := Cert.plusRel relSum52_4 (input 667) PerforatedGridProofFrameADDI.tr2757 PerforatedGridProofFrameADDI.rrel2053
def g52 : Cert (base vs cs) := Cert.minRel 52 relSum52_5 PerforatedGridProofFrameADDI.tr2751 PerforatedGridProofFrameADDI.tr2756 PerforatedGridProofFrameADDI.tr2766 (by rfl) PerforatedGridProofFrameADDI.rrel2065
def relSum53_0 : Cert (base vs cs) := Cert.plusRel relZero (input 53) PerforatedGridProofFrameADDI.tr56 PerforatedGridProofFrameADDI.rrel2066
def relSum53_1 : Cert (base vs cs) := Cert.plusRel relSum53_0 (input 349) PerforatedGridProofFrameADDI.tr2767 PerforatedGridProofFrameADDI.rrel2069
def relSum53_2 : Cert (base vs cs) := Cert.plusRel relSum53_1 (input 355) PerforatedGridProofFrameADDI.tr2770 PerforatedGridProofFrameADDI.rrel2076
def relSum53_3 : Cert (base vs cs) := Cert.plusRel relSum53_2 (input 364) PerforatedGridProofFrameADDI.tr2776 PerforatedGridProofFrameADDI.rrel2091
def relSum53_4 : Cert (base vs cs) := Cert.plusRel relSum53_3 (input 662) PerforatedGridProofFrameADDI.tr2778 PerforatedGridProofFrameADDI.rrel2100
def relSum53_5 : Cert (base vs cs) := Cert.plusRel relSum53_4 (input 668) PerforatedGridProofFrameADDI.tr2781 PerforatedGridProofFrameADDI.rrel2104
def g53 : Cert (base vs cs) := Cert.minRel 53 relSum53_5 PerforatedGridProofFrameADDI.tr2775 PerforatedGridProofFrameADDI.tr2780 PerforatedGridProofFrameADDI.tr2791 (by rfl) PerforatedGridProofFrameADDI.rrel2117
def relSum54_0 : Cert (base vs cs) := Cert.plusRel relZero (input 54) PerforatedGridProofFrameADDI.tr57 PerforatedGridProofFrameADDI.rrel2118
def relSum54_1 : Cert (base vs cs) := Cert.plusRel relSum54_0 (input 365) PerforatedGridProofFrameADDI.tr2792 PerforatedGridProofFrameADDI.rrel2122
def relSum54_2 : Cert (base vs cs) := Cert.plusRel relSum54_1 (input 377) PerforatedGridProofFrameADDI.tr2796 PerforatedGridProofFrameADDI.rrel2130
def relSum54_3 : Cert (base vs cs) := Cert.plusRel relSum54_2 (input 385) PerforatedGridProofFrameADDI.tr2801 PerforatedGridProofFrameADDI.rrel2146
def relSum54_4 : Cert (base vs cs) := Cert.plusRel relSum54_3 (input 685) PerforatedGridProofFrameADDI.tr2803 PerforatedGridProofFrameADDI.rrel2154
def relSum54_5 : Cert (base vs cs) := Cert.plusRel relSum54_4 (input 700) PerforatedGridProofFrameADDI.tr2806 PerforatedGridProofFrameADDI.rrel2158
def g54 : Cert (base vs cs) := Cert.minRel 54 relSum54_5 PerforatedGridProofFrameADDI.tr2800 PerforatedGridProofFrameADDI.tr2805 PerforatedGridProofFrameADDI.tr2815 (by rfl) PerforatedGridProofFrameADDI.rrel2170
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum55_0 : Cert (base vs cs) := Cert.plusRel relZero (input 55) PerforatedGridProofFrameADDI.tr58 PerforatedGridProofFrameADDI.rrel2171
def relSum55_1 : Cert (base vs cs) := Cert.plusRel relSum55_0 (input 367) PerforatedGridProofFrameADDI.tr2816 PerforatedGridProofFrameADDI.rrel2174
def relSum55_2 : Cert (base vs cs) := Cert.plusRel relSum55_1 (input 378) PerforatedGridProofFrameADDI.tr2819 PerforatedGridProofFrameADDI.rrel2181
def relSum55_3 : Cert (base vs cs) := Cert.plusRel relSum55_2 (input 387) PerforatedGridProofFrameADDI.tr2825 PerforatedGridProofFrameADDI.rrel2196
def relSum55_4 : Cert (base vs cs) := Cert.plusRel relSum55_3 (input 687) PerforatedGridProofFrameADDI.tr2827 PerforatedGridProofFrameADDI.rrel2205
def relSum55_5 : Cert (base vs cs) := Cert.plusRel relSum55_4 (input 701) PerforatedGridProofFrameADDI.tr2830 PerforatedGridProofFrameADDI.rrel2209
def g55 : Cert (base vs cs) := Cert.minRel 55 relSum55_5 PerforatedGridProofFrameADDI.tr2824 PerforatedGridProofFrameADDI.tr2829 PerforatedGridProofFrameADDI.tr2840 (by rfl) PerforatedGridProofFrameADDI.rrel2222
def relSum56_0 : Cert (base vs cs) := Cert.plusRel relZero (input 56) PerforatedGridProofFrameADDI.tr59 PerforatedGridProofFrameADDI.rrel2223
def relSum56_1 : Cert (base vs cs) := Cert.plusRel relSum56_0 (input 368) PerforatedGridProofFrameADDI.tr2841 PerforatedGridProofFrameADDI.rrel2227
def relSum56_2 : Cert (base vs cs) := Cert.plusRel relSum56_1 (input 379) PerforatedGridProofFrameADDI.tr2843 PerforatedGridProofFrameADDI.rrel2233
def relSum56_3 : Cert (base vs cs) := Cert.plusRel relSum56_2 (input 388) PerforatedGridProofFrameADDI.tr2847 PerforatedGridProofFrameADDI.rrel2239
def relSum56_4 : Cert (base vs cs) := Cert.plusRel relSum56_3 (input 689) PerforatedGridProofFrameADDI.tr2849 PerforatedGridProofFrameADDI.rrel2244
def relSum56_5 : Cert (base vs cs) := Cert.plusRel relSum56_4 (input 702) PerforatedGridProofFrameADDI.tr2851 PerforatedGridProofFrameADDI.rrel2248
def g56 : Cert (base vs cs) := Cert.minRel 56 relSum56_5 PerforatedGridProofFrameADDI.tr2846 PerforatedGridProofFrameADDI.tr2850 PerforatedGridProofFrameADDI.tr2855 (by rfl) PerforatedGridProofFrameADDI.rrel2256
def relSum57_0 : Cert (base vs cs) := Cert.plusRel relZero (input 57) PerforatedGridProofFrameADDI.tr60 PerforatedGridProofFrameADDI.rrel2257
def relSum57_1 : Cert (base vs cs) := Cert.plusRel relSum57_0 (input 370) PerforatedGridProofFrameADDI.tr2856 PerforatedGridProofFrameADDI.rrel2261
def relSum57_2 : Cert (base vs cs) := Cert.plusRel relSum57_1 (input 380) PerforatedGridProofFrameADDI.tr2858 PerforatedGridProofFrameADDI.rrel2267
def relSum57_3 : Cert (base vs cs) := Cert.plusRel relSum57_2 (input 390) PerforatedGridProofFrameADDI.tr2862 PerforatedGridProofFrameADDI.rrel2274
def relSum57_4 : Cert (base vs cs) := Cert.plusRel relSum57_3 (input 691) PerforatedGridProofFrameADDI.tr2864 PerforatedGridProofFrameADDI.rrel2280
def relSum57_5 : Cert (base vs cs) := Cert.plusRel relSum57_4 (input 703) PerforatedGridProofFrameADDI.tr2866 PerforatedGridProofFrameADDI.rrel2284
def g57 : Cert (base vs cs) := Cert.minRel 57 relSum57_5 PerforatedGridProofFrameADDI.tr2861 PerforatedGridProofFrameADDI.tr2865 PerforatedGridProofFrameADDI.tr2871 (by rfl) PerforatedGridProofFrameADDI.rrel2293
def relSum58_0 : Cert (base vs cs) := Cert.plusRel relZero (input 58) PerforatedGridProofFrameADDI.tr61 PerforatedGridProofFrameADDI.rrel2294
def relSum58_1 : Cert (base vs cs) := Cert.plusRel relSum58_0 (input 374) PerforatedGridProofFrameADDI.tr2872 PerforatedGridProofFrameADDI.rrel2298
def relSum58_2 : Cert (base vs cs) := Cert.plusRel relSum58_1 (input 383) PerforatedGridProofFrameADDI.tr2876 PerforatedGridProofFrameADDI.rrel2306
def relSum58_3 : Cert (base vs cs) := Cert.plusRel relSum58_2 (input 394) PerforatedGridProofFrameADDI.tr2881 PerforatedGridProofFrameADDI.rrel2322
def relSum58_4 : Cert (base vs cs) := Cert.plusRel relSum58_3 (input 697) PerforatedGridProofFrameADDI.tr2883 PerforatedGridProofFrameADDI.rrel2330
def relSum58_5 : Cert (base vs cs) := Cert.plusRel relSum58_4 (input 706) PerforatedGridProofFrameADDI.tr2886 PerforatedGridProofFrameADDI.rrel2334
def g58 : Cert (base vs cs) := Cert.minRel 58 relSum58_5 PerforatedGridProofFrameADDI.tr2880 PerforatedGridProofFrameADDI.tr2885 PerforatedGridProofFrameADDI.tr2895 (by rfl) PerforatedGridProofFrameADDI.rrel2346
def relSum59_0 : Cert (base vs cs) := Cert.plusRel relZero (input 59) PerforatedGridProofFrameADDI.tr62 PerforatedGridProofFrameADDI.rrel2347
def relSum59_1 : Cert (base vs cs) := Cert.plusRel relSum59_0 (input 376) PerforatedGridProofFrameADDI.tr2896 PerforatedGridProofFrameADDI.rrel2350
def relSum59_2 : Cert (base vs cs) := Cert.plusRel relSum59_1 (input 384) PerforatedGridProofFrameADDI.tr2899 PerforatedGridProofFrameADDI.rrel2357
def relSum59_3 : Cert (base vs cs) := Cert.plusRel relSum59_2 (input 396) PerforatedGridProofFrameADDI.tr2905 PerforatedGridProofFrameADDI.rrel2372
def relSum59_4 : Cert (base vs cs) := Cert.plusRel relSum59_3 (input 699) PerforatedGridProofFrameADDI.tr2907 PerforatedGridProofFrameADDI.rrel2381
def relSum59_5 : Cert (base vs cs) := Cert.plusRel relSum59_4 (input 707) PerforatedGridProofFrameADDI.tr2910 PerforatedGridProofFrameADDI.rrel2385
def g59 : Cert (base vs cs) := Cert.minRel 59 relSum59_5 PerforatedGridProofFrameADDI.tr2904 PerforatedGridProofFrameADDI.tr2909 PerforatedGridProofFrameADDI.tr2920 (by rfl) PerforatedGridProofFrameADDI.rrel2398
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum60_0 : Cert (base vs cs) := Cert.plusRel relZero (input 60) PerforatedGridProofFrameADDI.tr63 PerforatedGridProofFrameADDI.rrel2399
def relSum60_1 : Cert (base vs cs) := Cert.plusRel relSum60_0 (input 403) PerforatedGridProofFrameADDI.tr2921 PerforatedGridProofFrameADDI.rrel2403
def relSum60_2 : Cert (base vs cs) := Cert.plusRel relSum60_1 (input 404) PerforatedGridProofFrameADDI.tr2923 PerforatedGridProofFrameADDI.rrel2408
def relSum60_3 : Cert (base vs cs) := Cert.plusRel relSum60_2 (input 405) PerforatedGridProofFrameADDI.tr2927 PerforatedGridProofFrameADDI.rrel2415
def relSum60_4 : Cert (base vs cs) := Cert.plusRel relSum60_3 (input 737) PerforatedGridProofFrameADDI.tr2929 PerforatedGridProofFrameADDI.rrel2421
def relSum60_5 : Cert (base vs cs) := Cert.plusRel relSum60_4 (input 739) PerforatedGridProofFrameADDI.tr2931 PerforatedGridProofFrameADDI.rrel2425
def g60 : Cert (base vs cs) := Cert.minRel 60 relSum60_5 PerforatedGridProofFrameADDI.tr2926 PerforatedGridProofFrameADDI.tr2930 PerforatedGridProofFrameADDI.tr2935 (by rfl) PerforatedGridProofFrameADDI.rrel2433
def relSum61_0 : Cert (base vs cs) := Cert.plusRel relZero (input 61) PerforatedGridProofFrameADDI.tr64 PerforatedGridProofFrameADDI.rrel2434
def relSum61_1 : Cert (base vs cs) := Cert.plusRel relSum61_0 (input 397) PerforatedGridProofFrameADDI.tr2936 PerforatedGridProofFrameADDI.rrel2438
def relSum61_2 : Cert (base vs cs) := Cert.plusRel relSum61_1 (input 415) PerforatedGridProofFrameADDI.tr2940 PerforatedGridProofFrameADDI.rrel2446
def relSum61_3 : Cert (base vs cs) := Cert.plusRel relSum61_2 (input 427) PerforatedGridProofFrameADDI.tr2945 PerforatedGridProofFrameADDI.rrel2462
def relSum61_4 : Cert (base vs cs) := Cert.plusRel relSum61_3 (input 729) PerforatedGridProofFrameADDI.tr2947 PerforatedGridProofFrameADDI.rrel2470
def relSum61_5 : Cert (base vs cs) := Cert.plusRel relSum61_4 (input 755) PerforatedGridProofFrameADDI.tr2950 PerforatedGridProofFrameADDI.rrel2474
def g61 : Cert (base vs cs) := Cert.minRel 61 relSum61_5 PerforatedGridProofFrameADDI.tr2944 PerforatedGridProofFrameADDI.tr2949 PerforatedGridProofFrameADDI.tr2959 (by rfl) PerforatedGridProofFrameADDI.rrel2486
def relSum62_0 : Cert (base vs cs) := Cert.plusRel relZero (input 62) PerforatedGridProofFrameADDI.tr65 PerforatedGridProofFrameADDI.rrel2487
def relSum62_1 : Cert (base vs cs) := Cert.plusRel relSum62_0 (input 399) PerforatedGridProofFrameADDI.tr2960 PerforatedGridProofFrameADDI.rrel2490
def relSum62_2 : Cert (base vs cs) := Cert.plusRel relSum62_1 (input 416) PerforatedGridProofFrameADDI.tr2963 PerforatedGridProofFrameADDI.rrel2497
def relSum62_3 : Cert (base vs cs) := Cert.plusRel relSum62_2 (input 429) PerforatedGridProofFrameADDI.tr2969 PerforatedGridProofFrameADDI.rrel2512
def relSum62_4 : Cert (base vs cs) := Cert.plusRel relSum62_3 (input 731) PerforatedGridProofFrameADDI.tr2971 PerforatedGridProofFrameADDI.rrel2521
def relSum62_5 : Cert (base vs cs) := Cert.plusRel relSum62_4 (input 756) PerforatedGridProofFrameADDI.tr2974 PerforatedGridProofFrameADDI.rrel2525
def g62 : Cert (base vs cs) := Cert.minRel 62 relSum62_5 PerforatedGridProofFrameADDI.tr2968 PerforatedGridProofFrameADDI.tr2973 PerforatedGridProofFrameADDI.tr2984 (by rfl) PerforatedGridProofFrameADDI.rrel2538
def relSum63_0 : Cert (base vs cs) := Cert.plusRel relZero (input 63) PerforatedGridProofFrameADDI.tr66 PerforatedGridProofFrameADDI.rrel2539
def relSum63_1 : Cert (base vs cs) := Cert.plusRel relSum63_0 (input 412) PerforatedGridProofFrameADDI.tr2985 PerforatedGridProofFrameADDI.rrel2543
def relSum63_2 : Cert (base vs cs) := Cert.plusRel relSum63_1 (input 425) PerforatedGridProofFrameADDI.tr2989 PerforatedGridProofFrameADDI.rrel2551
def relSum63_3 : Cert (base vs cs) := Cert.plusRel relSum63_2 (input 442) PerforatedGridProofFrameADDI.tr2994 PerforatedGridProofFrameADDI.rrel2567
def relSum63_4 : Cert (base vs cs) := Cert.plusRel relSum63_3 (input 752) PerforatedGridProofFrameADDI.tr2996 PerforatedGridProofFrameADDI.rrel2575
def relSum63_5 : Cert (base vs cs) := Cert.plusRel relSum63_4 (input 768) PerforatedGridProofFrameADDI.tr2999 PerforatedGridProofFrameADDI.rrel2579
def g63 : Cert (base vs cs) := Cert.minRel 63 relSum63_5 PerforatedGridProofFrameADDI.tr2993 PerforatedGridProofFrameADDI.tr2998 PerforatedGridProofFrameADDI.tr3008 (by rfl) PerforatedGridProofFrameADDI.rrel2591
def relSum64_0 : Cert (base vs cs) := Cert.plusRel relZero (input 64) PerforatedGridProofFrameADDI.tr67 PerforatedGridProofFrameADDI.rrel2592
def relSum64_1 : Cert (base vs cs) := Cert.plusRel relSum64_0 (input 414) PerforatedGridProofFrameADDI.tr3009 PerforatedGridProofFrameADDI.rrel2595
def relSum64_2 : Cert (base vs cs) := Cert.plusRel relSum64_1 (input 426) PerforatedGridProofFrameADDI.tr3012 PerforatedGridProofFrameADDI.rrel2602
def relSum64_3 : Cert (base vs cs) := Cert.plusRel relSum64_2 (input 444) PerforatedGridProofFrameADDI.tr3018 PerforatedGridProofFrameADDI.rrel2617
def relSum64_4 : Cert (base vs cs) := Cert.plusRel relSum64_3 (input 754) PerforatedGridProofFrameADDI.tr3020 PerforatedGridProofFrameADDI.rrel2626
def relSum64_5 : Cert (base vs cs) := Cert.plusRel relSum64_4 (input 769) PerforatedGridProofFrameADDI.tr3023 PerforatedGridProofFrameADDI.rrel2630
def g64 : Cert (base vs cs) := Cert.minRel 64 relSum64_5 PerforatedGridProofFrameADDI.tr3017 PerforatedGridProofFrameADDI.tr3022 PerforatedGridProofFrameADDI.tr3033 (by rfl) PerforatedGridProofFrameADDI.rrel2643
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum65_0 : Cert (base vs cs) := Cert.plusRel relZero (input 65) PerforatedGridProofFrameADDI.tr68 PerforatedGridProofFrameADDI.rrel2644
def relSum65_1 : Cert (base vs cs) := Cert.plusRel relSum65_0 (input 445) PerforatedGridProofFrameADDI.tr3034 PerforatedGridProofFrameADDI.rrel2648
def relSum65_2 : Cert (base vs cs) := Cert.plusRel relSum65_1 (input 457) PerforatedGridProofFrameADDI.tr3038 PerforatedGridProofFrameADDI.rrel2656
def relSum65_3 : Cert (base vs cs) := Cert.plusRel relSum65_2 (input 465) PerforatedGridProofFrameADDI.tr3043 PerforatedGridProofFrameADDI.rrel2672
def relSum65_4 : Cert (base vs cs) := Cert.plusRel relSum65_3 (input 798) PerforatedGridProofFrameADDI.tr3045 PerforatedGridProofFrameADDI.rrel2680
def relSum65_5 : Cert (base vs cs) := Cert.plusRel relSum65_4 (input 814) PerforatedGridProofFrameADDI.tr3048 PerforatedGridProofFrameADDI.rrel2684
def g65 : Cert (base vs cs) := Cert.minRel 65 relSum65_5 PerforatedGridProofFrameADDI.tr3042 PerforatedGridProofFrameADDI.tr3047 PerforatedGridProofFrameADDI.tr3057 (by rfl) PerforatedGridProofFrameADDI.rrel2696
def relSum66_0 : Cert (base vs cs) := Cert.plusRel relZero (input 66) PerforatedGridProofFrameADDI.tr69 PerforatedGridProofFrameADDI.rrel2697
def relSum66_1 : Cert (base vs cs) := Cert.plusRel relSum66_0 (input 447) PerforatedGridProofFrameADDI.tr3058 PerforatedGridProofFrameADDI.rrel2700
def relSum66_2 : Cert (base vs cs) := Cert.plusRel relSum66_1 (input 458) PerforatedGridProofFrameADDI.tr3061 PerforatedGridProofFrameADDI.rrel2707
def relSum66_3 : Cert (base vs cs) := Cert.plusRel relSum66_2 (input 467) PerforatedGridProofFrameADDI.tr3067 PerforatedGridProofFrameADDI.rrel2722
def relSum66_4 : Cert (base vs cs) := Cert.plusRel relSum66_3 (input 800) PerforatedGridProofFrameADDI.tr3069 PerforatedGridProofFrameADDI.rrel2731
def relSum66_5 : Cert (base vs cs) := Cert.plusRel relSum66_4 (input 815) PerforatedGridProofFrameADDI.tr3072 PerforatedGridProofFrameADDI.rrel2735
def g66 : Cert (base vs cs) := Cert.minRel 66 relSum66_5 PerforatedGridProofFrameADDI.tr3066 PerforatedGridProofFrameADDI.tr3071 PerforatedGridProofFrameADDI.tr3082 (by rfl) PerforatedGridProofFrameADDI.rrel2748
def relSum67_0 : Cert (base vs cs) := Cert.plusRel relZero (input 67) PerforatedGridProofFrameADDI.tr70 PerforatedGridProofFrameADDI.rrel2749
def relSum67_1 : Cert (base vs cs) := Cert.plusRel relSum67_0 (input 454) PerforatedGridProofFrameADDI.tr3083 PerforatedGridProofFrameADDI.rrel2753
def relSum67_2 : Cert (base vs cs) := Cert.plusRel relSum67_1 (input 463) PerforatedGridProofFrameADDI.tr3087 PerforatedGridProofFrameADDI.rrel2761
def relSum67_3 : Cert (base vs cs) := Cert.plusRel relSum67_2 (input 474) PerforatedGridProofFrameADDI.tr3092 PerforatedGridProofFrameADDI.rrel2777
def relSum67_4 : Cert (base vs cs) := Cert.plusRel relSum67_3 (input 811) PerforatedGridProofFrameADDI.tr3094 PerforatedGridProofFrameADDI.rrel2785
def relSum67_5 : Cert (base vs cs) := Cert.plusRel relSum67_4 (input 821) PerforatedGridProofFrameADDI.tr3097 PerforatedGridProofFrameADDI.rrel2789
def g67 : Cert (base vs cs) := Cert.minRel 67 relSum67_5 PerforatedGridProofFrameADDI.tr3091 PerforatedGridProofFrameADDI.tr3096 PerforatedGridProofFrameADDI.tr3106 (by rfl) PerforatedGridProofFrameADDI.rrel2801
def relSum68_0 : Cert (base vs cs) := Cert.plusRel relZero (input 68) PerforatedGridProofFrameADDI.tr71 PerforatedGridProofFrameADDI.rrel2802
def relSum68_1 : Cert (base vs cs) := Cert.plusRel relSum68_0 (input 456) PerforatedGridProofFrameADDI.tr3107 PerforatedGridProofFrameADDI.rrel2805
def relSum68_2 : Cert (base vs cs) := Cert.plusRel relSum68_1 (input 464) PerforatedGridProofFrameADDI.tr3110 PerforatedGridProofFrameADDI.rrel2812
def relSum68_3 : Cert (base vs cs) := Cert.plusRel relSum68_2 (input 476) PerforatedGridProofFrameADDI.tr3116 PerforatedGridProofFrameADDI.rrel2827
def relSum68_4 : Cert (base vs cs) := Cert.plusRel relSum68_3 (input 813) PerforatedGridProofFrameADDI.tr3118 PerforatedGridProofFrameADDI.rrel2836
def relSum68_5 : Cert (base vs cs) := Cert.plusRel relSum68_4 (input 822) PerforatedGridProofFrameADDI.tr3121 PerforatedGridProofFrameADDI.rrel2840
def g68 : Cert (base vs cs) := Cert.minRel 68 relSum68_5 PerforatedGridProofFrameADDI.tr3115 PerforatedGridProofFrameADDI.tr3120 PerforatedGridProofFrameADDI.tr3131 (by rfl) PerforatedGridProofFrameADDI.rrel2853
def relSum69_0 : Cert (base vs cs) := Cert.plusRel relZero (input 69) PerforatedGridProofFrameADDI.tr72 PerforatedGridProofFrameADDI.rrel2854
def relSum69_1 : Cert (base vs cs) := Cert.plusRel relSum69_0 (input 477) PerforatedGridProofFrameADDI.tr3132 PerforatedGridProofFrameADDI.rrel2858
def relSum69_2 : Cert (base vs cs) := Cert.plusRel relSum69_1 (input 483) PerforatedGridProofFrameADDI.tr3134 PerforatedGridProofFrameADDI.rrel2864
def relSum69_3 : Cert (base vs cs) := Cert.plusRel relSum69_2 (input 487) PerforatedGridProofFrameADDI.tr3138 PerforatedGridProofFrameADDI.rrel2869
def relSum69_4 : Cert (base vs cs) := Cert.plusRel relSum69_3 (input 839) PerforatedGridProofFrameADDI.tr3140 PerforatedGridProofFrameADDI.rrel2874
def relSum69_5 : Cert (base vs cs) := Cert.plusRel relSum69_4 (input 846) PerforatedGridProofFrameADDI.tr3142 PerforatedGridProofFrameADDI.rrel2878
def g69 : Cert (base vs cs) := Cert.minRel 69 relSum69_5 PerforatedGridProofFrameADDI.tr3137 PerforatedGridProofFrameADDI.tr3141 PerforatedGridProofFrameADDI.tr3146 (by rfl) PerforatedGridProofFrameADDI.rrel2886
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum70_0 : Cert (base vs cs) := Cert.plusRel relZero (input 70) PerforatedGridProofFrameADDI.tr73 PerforatedGridProofFrameADDI.rrel2887
def relSum70_1 : Cert (base vs cs) := Cert.plusRel relSum70_0 (input 479) PerforatedGridProofFrameADDI.tr3147 PerforatedGridProofFrameADDI.rrel2890
def relSum70_2 : Cert (base vs cs) := Cert.plusRel relSum70_1 (input 484) PerforatedGridProofFrameADDI.tr3149 PerforatedGridProofFrameADDI.rrel2896
def relSum70_3 : Cert (base vs cs) := Cert.plusRel relSum70_2 (input 489) PerforatedGridProofFrameADDI.tr3153 PerforatedGridProofFrameADDI.rrel2904
def relSum70_4 : Cert (base vs cs) := Cert.plusRel relSum70_3 (input 841) PerforatedGridProofFrameADDI.tr3155 PerforatedGridProofFrameADDI.rrel2911
def relSum70_5 : Cert (base vs cs) := Cert.plusRel relSum70_4 (input 847) PerforatedGridProofFrameADDI.tr3157 PerforatedGridProofFrameADDI.rrel2915
def g70 : Cert (base vs cs) := Cert.minRel 70 relSum70_5 PerforatedGridProofFrameADDI.tr3152 PerforatedGridProofFrameADDI.tr3156 PerforatedGridProofFrameADDI.tr3162 (by rfl) PerforatedGridProofFrameADDI.rrel2923
def relSum71_0 : Cert (base vs cs) := Cert.plusRel relZero (input 71) PerforatedGridProofFrameADDI.tr74 PerforatedGridProofFrameADDI.rrel2924
def relSum71_1 : Cert (base vs cs) := Cert.plusRel relSum71_0 (input 480) PerforatedGridProofFrameADDI.tr3163 PerforatedGridProofFrameADDI.rrel2928
def relSum71_2 : Cert (base vs cs) := Cert.plusRel relSum71_1 (input 485) PerforatedGridProofFrameADDI.tr3165 PerforatedGridProofFrameADDI.rrel2934
def relSum71_3 : Cert (base vs cs) := Cert.plusRel relSum71_2 (input 490) PerforatedGridProofFrameADDI.tr3169 PerforatedGridProofFrameADDI.rrel2941
def relSum71_4 : Cert (base vs cs) := Cert.plusRel relSum71_3 (input 843) PerforatedGridProofFrameADDI.tr3171 PerforatedGridProofFrameADDI.rrel2947
def relSum71_5 : Cert (base vs cs) := Cert.plusRel relSum71_4 (input 848) PerforatedGridProofFrameADDI.tr3173 PerforatedGridProofFrameADDI.rrel2951
def g71 : Cert (base vs cs) := Cert.minRel 71 relSum71_5 PerforatedGridProofFrameADDI.tr3168 PerforatedGridProofFrameADDI.tr3172 PerforatedGridProofFrameADDI.tr3177 (by rfl) PerforatedGridProofFrameADDI.rrel2959
def relSum72_0 : Cert (base vs cs) := Cert.plusRel relZero (input 72) PerforatedGridProofFrameADDI.tr75 PerforatedGridProofFrameADDI.rrel2960
def relSum72_1 : Cert (base vs cs) := Cert.plusRel relSum72_0 (input 482) PerforatedGridProofFrameADDI.tr3178 PerforatedGridProofFrameADDI.rrel2963
def relSum72_2 : Cert (base vs cs) := Cert.plusRel relSum72_1 (input 486) PerforatedGridProofFrameADDI.tr3180 PerforatedGridProofFrameADDI.rrel2969
def relSum72_3 : Cert (base vs cs) := Cert.plusRel relSum72_2 (input 492) PerforatedGridProofFrameADDI.tr3184 PerforatedGridProofFrameADDI.rrel2975
def relSum72_4 : Cert (base vs cs) := Cert.plusRel relSum72_3 (input 845) PerforatedGridProofFrameADDI.tr3186 PerforatedGridProofFrameADDI.rrel2981
def relSum72_5 : Cert (base vs cs) := Cert.plusRel relSum72_4 (input 849) PerforatedGridProofFrameADDI.tr3188 PerforatedGridProofFrameADDI.rrel2985
def g72 : Cert (base vs cs) := Cert.minRel 72 relSum72_5 PerforatedGridProofFrameADDI.tr3183 PerforatedGridProofFrameADDI.tr3187 PerforatedGridProofFrameADDI.tr3193 (by rfl) PerforatedGridProofFrameADDI.rrel2993
def relSum73_0 : Cert (base vs cs) := Cert.plusRel relZero (input 73) PerforatedGridProofFrameADDI.tr76 PerforatedGridProofFrameADDI.rrel2994
def relSum73_1 : Cert (base vs cs) := Cert.plusRel relSum73_0 (input 496) PerforatedGridProofFrameADDI.tr3194 PerforatedGridProofFrameADDI.rrel2998
def relSum73_2 : Cert (base vs cs) := Cert.plusRel relSum73_1 (input 497) PerforatedGridProofFrameADDI.tr3198 PerforatedGridProofFrameADDI.rrel3006
def relSum73_3 : Cert (base vs cs) := Cert.plusRel relSum73_2 (input 498) PerforatedGridProofFrameADDI.tr3203 PerforatedGridProofFrameADDI.rrel3022
def relSum73_4 : Cert (base vs cs) := Cert.plusRel relSum73_3 (input 865) PerforatedGridProofFrameADDI.tr3205 PerforatedGridProofFrameADDI.rrel3030
def relSum73_5 : Cert (base vs cs) := Cert.plusRel relSum73_4 (input 867) PerforatedGridProofFrameADDI.tr3208 PerforatedGridProofFrameADDI.rrel3034
def g73 : Cert (base vs cs) := Cert.minRel 73 relSum73_5 PerforatedGridProofFrameADDI.tr3202 PerforatedGridProofFrameADDI.tr3207 PerforatedGridProofFrameADDI.tr3217 (by rfl) PerforatedGridProofFrameADDI.rrel3046
def relSum74_0 : Cert (base vs cs) := Cert.plusRel relZero (input 74) PerforatedGridProofFrameADDI.tr77 PerforatedGridProofFrameADDI.rrel3047
def relSum74_1 : Cert (base vs cs) := Cert.plusRel relSum74_0 (input 536) PerforatedGridProofFrameADDI.tr3218 PerforatedGridProofFrameADDI.rrel3049
def relSum74_2 : Cert (base vs cs) := Cert.plusRel relSum74_1 (input 537) PerforatedGridProofFrameADDI.tr3221 PerforatedGridProofFrameADDI.rrel3056
def relSum74_3 : Cert (base vs cs) := Cert.plusRel relSum74_2 (input 538) PerforatedGridProofFrameADDI.tr3227 PerforatedGridProofFrameADDI.rrel3071
def relSum74_4 : Cert (base vs cs) := Cert.plusRel relSum74_3 (input 925) PerforatedGridProofFrameADDI.tr3229 PerforatedGridProofFrameADDI.rrel3080
def relSum74_5 : Cert (base vs cs) := Cert.plusRel relSum74_4 (input 926) PerforatedGridProofFrameADDI.tr3232 PerforatedGridProofFrameADDI.rrel3084
def g74 : Cert (base vs cs) := Cert.minRel 74 relSum74_5 PerforatedGridProofFrameADDI.tr3226 PerforatedGridProofFrameADDI.tr3231 PerforatedGridProofFrameADDI.tr3242 (by rfl) PerforatedGridProofFrameADDI.rrel3097
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum75_0 : Cert (base vs cs) := Cert.plusRel relZero (input 75) PerforatedGridProofFrameADDI.tr78 PerforatedGridProofFrameADDI.rrel3098
def relSum75_1 : Cert (base vs cs) := Cert.plusRel relSum75_0 (input 499) PerforatedGridProofFrameADDI.tr3243 PerforatedGridProofFrameADDI.rrel3102
def relSum75_2 : Cert (base vs cs) := Cert.plusRel relSum75_1 (input 500) PerforatedGridProofFrameADDI.tr3247 PerforatedGridProofFrameADDI.rrel3110
def relSum75_3 : Cert (base vs cs) := Cert.plusRel relSum75_2 (input 501) PerforatedGridProofFrameADDI.tr3252 PerforatedGridProofFrameADDI.rrel3126
def relSum75_4 : Cert (base vs cs) := Cert.plusRel relSum75_3 (input 870) PerforatedGridProofFrameADDI.tr3254 PerforatedGridProofFrameADDI.rrel3134
def relSum75_5 : Cert (base vs cs) := Cert.plusRel relSum75_4 (input 872) PerforatedGridProofFrameADDI.tr3257 PerforatedGridProofFrameADDI.rrel3138
def g75 : Cert (base vs cs) := Cert.minRel 75 relSum75_5 PerforatedGridProofFrameADDI.tr3251 PerforatedGridProofFrameADDI.tr3256 PerforatedGridProofFrameADDI.tr3266 (by rfl) PerforatedGridProofFrameADDI.rrel3150
def relSum76_0 : Cert (base vs cs) := Cert.plusRel relZero (input 76) PerforatedGridProofFrameADDI.tr79 PerforatedGridProofFrameADDI.rrel3151
def relSum76_1 : Cert (base vs cs) := Cert.plusRel relSum76_0 (input 539) PerforatedGridProofFrameADDI.tr3267 PerforatedGridProofFrameADDI.rrel3153
def relSum76_2 : Cert (base vs cs) := Cert.plusRel relSum76_1 (input 540) PerforatedGridProofFrameADDI.tr3270 PerforatedGridProofFrameADDI.rrel3160
def relSum76_3 : Cert (base vs cs) := Cert.plusRel relSum76_2 (input 541) PerforatedGridProofFrameADDI.tr3276 PerforatedGridProofFrameADDI.rrel3175
def relSum76_4 : Cert (base vs cs) := Cert.plusRel relSum76_3 (input 928) PerforatedGridProofFrameADDI.tr3278 PerforatedGridProofFrameADDI.rrel3184
def relSum76_5 : Cert (base vs cs) := Cert.plusRel relSum76_4 (input 929) PerforatedGridProofFrameADDI.tr3281 PerforatedGridProofFrameADDI.rrel3188
def g76 : Cert (base vs cs) := Cert.minRel 76 relSum76_5 PerforatedGridProofFrameADDI.tr3275 PerforatedGridProofFrameADDI.tr3280 PerforatedGridProofFrameADDI.tr3291 (by rfl) PerforatedGridProofFrameADDI.rrel3201
def relSum77_0 : Cert (base vs cs) := Cert.plusRel relZero (input 77) PerforatedGridProofFrameADDI.tr80 PerforatedGridProofFrameADDI.rrel3202
def relSum77_1 : Cert (base vs cs) := Cert.plusRel relSum77_0 (input 502) PerforatedGridProofFrameADDI.tr3292 PerforatedGridProofFrameADDI.rrel3206
def relSum77_2 : Cert (base vs cs) := Cert.plusRel relSum77_1 (input 503) PerforatedGridProofFrameADDI.tr3296 PerforatedGridProofFrameADDI.rrel3214
def relSum77_3 : Cert (base vs cs) := Cert.plusRel relSum77_2 (input 504) PerforatedGridProofFrameADDI.tr3301 PerforatedGridProofFrameADDI.rrel3230
def relSum77_4 : Cert (base vs cs) := Cert.plusRel relSum77_3 (input 875) PerforatedGridProofFrameADDI.tr3303 PerforatedGridProofFrameADDI.rrel3238
def relSum77_5 : Cert (base vs cs) := Cert.plusRel relSum77_4 (input 877) PerforatedGridProofFrameADDI.tr3306 PerforatedGridProofFrameADDI.rrel3242
def g77 : Cert (base vs cs) := Cert.minRel 77 relSum77_5 PerforatedGridProofFrameADDI.tr3300 PerforatedGridProofFrameADDI.tr3305 PerforatedGridProofFrameADDI.tr3315 (by rfl) PerforatedGridProofFrameADDI.rrel3254
def relSum78_0 : Cert (base vs cs) := Cert.plusRel relZero (input 78) PerforatedGridProofFrameADDI.tr81 PerforatedGridProofFrameADDI.rrel3255
def relSum78_1 : Cert (base vs cs) := Cert.plusRel relSum78_0 (input 542) PerforatedGridProofFrameADDI.tr3316 PerforatedGridProofFrameADDI.rrel3257
def relSum78_2 : Cert (base vs cs) := Cert.plusRel relSum78_1 (input 543) PerforatedGridProofFrameADDI.tr3319 PerforatedGridProofFrameADDI.rrel3264
def relSum78_3 : Cert (base vs cs) := Cert.plusRel relSum78_2 (input 544) PerforatedGridProofFrameADDI.tr3325 PerforatedGridProofFrameADDI.rrel3279
def relSum78_4 : Cert (base vs cs) := Cert.plusRel relSum78_3 (input 931) PerforatedGridProofFrameADDI.tr3327 PerforatedGridProofFrameADDI.rrel3288
def relSum78_5 : Cert (base vs cs) := Cert.plusRel relSum78_4 (input 932) PerforatedGridProofFrameADDI.tr3330 PerforatedGridProofFrameADDI.rrel3292
def g78 : Cert (base vs cs) := Cert.minRel 78 relSum78_5 PerforatedGridProofFrameADDI.tr3324 PerforatedGridProofFrameADDI.tr3329 PerforatedGridProofFrameADDI.tr3340 (by rfl) PerforatedGridProofFrameADDI.rrel3305
def relSum79_0 : Cert (base vs cs) := Cert.plusRel relZero (input 79) PerforatedGridProofFrameADDI.tr82 PerforatedGridProofFrameADDI.rrel3306
def relSum79_1 : Cert (base vs cs) := Cert.plusRel relSum79_0 (input 505) PerforatedGridProofFrameADDI.tr3341 PerforatedGridProofFrameADDI.rrel3310
def relSum79_2 : Cert (base vs cs) := Cert.plusRel relSum79_1 (input 506) PerforatedGridProofFrameADDI.tr3345 PerforatedGridProofFrameADDI.rrel3318
def relSum79_3 : Cert (base vs cs) := Cert.plusRel relSum79_2 (input 507) PerforatedGridProofFrameADDI.tr3350 PerforatedGridProofFrameADDI.rrel3332
def relSum79_4 : Cert (base vs cs) := Cert.plusRel relSum79_3 (input 880) PerforatedGridProofFrameADDI.tr3352 PerforatedGridProofFrameADDI.rrel3340
def relSum79_5 : Cert (base vs cs) := Cert.plusRel relSum79_4 (input 882) PerforatedGridProofFrameADDI.tr3355 PerforatedGridProofFrameADDI.rrel3344
def g79 : Cert (base vs cs) := Cert.minRel 79 relSum79_5 PerforatedGridProofFrameADDI.tr3349 PerforatedGridProofFrameADDI.tr3354 PerforatedGridProofFrameADDI.tr3364 (by rfl) PerforatedGridProofFrameADDI.rrel3356
end PerforatedGridProofFrameADDR

end
