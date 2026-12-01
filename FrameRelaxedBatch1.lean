import FrameRelaxedBatch0
namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum40_0 : Cert (base vs cs) := Cert.plusRel relZero (input 40) M11FrameADDI.tr43 M11FrameADDI.rrel1454
def relSum40_1 : Cert (base vs cs) := Cert.plusRel relSum40_0 (input 286) M11FrameADDI.tr2485 M11FrameADDI.rrel1458
def relSum40_2 : Cert (base vs cs) := Cert.plusRel relSum40_1 (input 287) M11FrameADDI.tr2489 M11FrameADDI.rrel1466
def relSum40_3 : Cert (base vs cs) := Cert.plusRel relSum40_2 (input 288) M11FrameADDI.tr2494 M11FrameADDI.rrel1482
def relSum40_4 : Cert (base vs cs) := Cert.plusRel relSum40_3 (input 572) M11FrameADDI.tr2496 M11FrameADDI.rrel1490
def relSum40_5 : Cert (base vs cs) := Cert.plusRel relSum40_4 (input 574) M11FrameADDI.tr2499 M11FrameADDI.rrel1494
def g40 : Cert (base vs cs) := Cert.minRel 40 relSum40_5 M11FrameADDI.tr2493 M11FrameADDI.tr2498 M11FrameADDI.tr2508 (by rfl) M11FrameADDI.rrel1506
def relSum41_0 : Cert (base vs cs) := Cert.plusRel relZero (input 41) M11FrameADDI.tr44 M11FrameADDI.rrel1507
def relSum41_1 : Cert (base vs cs) := Cert.plusRel relSum41_0 (input 326) M11FrameADDI.tr2509 M11FrameADDI.rrel1511
def relSum41_2 : Cert (base vs cs) := Cert.plusRel relSum41_1 (input 327) M11FrameADDI.tr2512 M11FrameADDI.rrel1518
def relSum41_3 : Cert (base vs cs) := Cert.plusRel relSum41_2 (input 328) M11FrameADDI.tr2518 M11FrameADDI.rrel1533
def relSum41_4 : Cert (base vs cs) := Cert.plusRel relSum41_3 (input 634) M11FrameADDI.tr2520 M11FrameADDI.rrel1542
def relSum41_5 : Cert (base vs cs) := Cert.plusRel relSum41_4 (input 635) M11FrameADDI.tr2523 M11FrameADDI.rrel1546
def g41 : Cert (base vs cs) := Cert.minRel 41 relSum41_5 M11FrameADDI.tr2517 M11FrameADDI.tr2522 M11FrameADDI.tr2533 (by rfl) M11FrameADDI.rrel1559
def relSum42_0 : Cert (base vs cs) := Cert.plusRel relZero (input 42) M11FrameADDI.tr45 M11FrameADDI.rrel1560
def relSum42_1 : Cert (base vs cs) := Cert.plusRel relSum42_0 (input 289) M11FrameADDI.tr2534 M11FrameADDI.rrel1564
def relSum42_2 : Cert (base vs cs) := Cert.plusRel relSum42_1 (input 290) M11FrameADDI.tr2538 M11FrameADDI.rrel1572
def relSum42_3 : Cert (base vs cs) := Cert.plusRel relSum42_2 (input 291) M11FrameADDI.tr2543 M11FrameADDI.rrel1588
def relSum42_4 : Cert (base vs cs) := Cert.plusRel relSum42_3 (input 577) M11FrameADDI.tr2545 M11FrameADDI.rrel1596
def relSum42_5 : Cert (base vs cs) := Cert.plusRel relSum42_4 (input 579) M11FrameADDI.tr2548 M11FrameADDI.rrel1600
def g42 : Cert (base vs cs) := Cert.minRel 42 relSum42_5 M11FrameADDI.tr2542 M11FrameADDI.tr2547 M11FrameADDI.tr2557 (by rfl) M11FrameADDI.rrel1612
def relSum43_0 : Cert (base vs cs) := Cert.plusRel relZero (input 43) M11FrameADDI.tr46 M11FrameADDI.rrel1613
def relSum43_1 : Cert (base vs cs) := Cert.plusRel relSum43_0 (input 329) M11FrameADDI.tr2558 M11FrameADDI.rrel1615
def relSum43_2 : Cert (base vs cs) := Cert.plusRel relSum43_1 (input 330) M11FrameADDI.tr2561 M11FrameADDI.rrel1622
def relSum43_3 : Cert (base vs cs) := Cert.plusRel relSum43_2 (input 331) M11FrameADDI.tr2567 M11FrameADDI.rrel1637
def relSum43_4 : Cert (base vs cs) := Cert.plusRel relSum43_3 (input 637) M11FrameADDI.tr2569 M11FrameADDI.rrel1646
def relSum43_5 : Cert (base vs cs) := Cert.plusRel relSum43_4 (input 638) M11FrameADDI.tr2572 M11FrameADDI.rrel1650
def g43 : Cert (base vs cs) := Cert.minRel 43 relSum43_5 M11FrameADDI.tr2566 M11FrameADDI.tr2571 M11FrameADDI.tr2582 (by rfl) M11FrameADDI.rrel1663
def relSum44_0 : Cert (base vs cs) := Cert.plusRel relZero (input 44) M11FrameADDI.tr47 M11FrameADDI.rrel1664
def relSum44_1 : Cert (base vs cs) := Cert.plusRel relSum44_0 (input 292) M11FrameADDI.tr2583 M11FrameADDI.rrel1668
def relSum44_2 : Cert (base vs cs) := Cert.plusRel relSum44_1 (input 293) M11FrameADDI.tr2587 M11FrameADDI.rrel1676
def relSum44_3 : Cert (base vs cs) := Cert.plusRel relSum44_2 (input 294) M11FrameADDI.tr2592 M11FrameADDI.rrel1692
def relSum44_4 : Cert (base vs cs) := Cert.plusRel relSum44_3 (input 582) M11FrameADDI.tr2594 M11FrameADDI.rrel1700
def relSum44_5 : Cert (base vs cs) := Cert.plusRel relSum44_4 (input 584) M11FrameADDI.tr2597 M11FrameADDI.rrel1704
def g44 : Cert (base vs cs) := Cert.minRel 44 relSum44_5 M11FrameADDI.tr2591 M11FrameADDI.tr2596 M11FrameADDI.tr2606 (by rfl) M11FrameADDI.rrel1716
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum45_0 : Cert (base vs cs) := Cert.plusRel relZero (input 45) M11FrameADDI.tr48 M11FrameADDI.rrel1717
def relSum45_1 : Cert (base vs cs) := Cert.plusRel relSum45_0 (input 332) M11FrameADDI.tr2607 M11FrameADDI.rrel1719
def relSum45_2 : Cert (base vs cs) := Cert.plusRel relSum45_1 (input 333) M11FrameADDI.tr2610 M11FrameADDI.rrel1726
def relSum45_3 : Cert (base vs cs) := Cert.plusRel relSum45_2 (input 334) M11FrameADDI.tr2616 M11FrameADDI.rrel1741
def relSum45_4 : Cert (base vs cs) := Cert.plusRel relSum45_3 (input 640) M11FrameADDI.tr2618 M11FrameADDI.rrel1750
def relSum45_5 : Cert (base vs cs) := Cert.plusRel relSum45_4 (input 641) M11FrameADDI.tr2621 M11FrameADDI.rrel1754
def g45 : Cert (base vs cs) := Cert.minRel 45 relSum45_5 M11FrameADDI.tr2615 M11FrameADDI.tr2620 M11FrameADDI.tr2631 (by rfl) M11FrameADDI.rrel1767
def relSum46_0 : Cert (base vs cs) := Cert.plusRel relZero (input 46) M11FrameADDI.tr49 M11FrameADDI.rrel1768
def relSum46_1 : Cert (base vs cs) := Cert.plusRel relSum46_0 (input 295) M11FrameADDI.tr2632 M11FrameADDI.rrel1772
def relSum46_2 : Cert (base vs cs) := Cert.plusRel relSum46_1 (input 296) M11FrameADDI.tr2634 M11FrameADDI.rrel1778
def relSum46_3 : Cert (base vs cs) := Cert.plusRel relSum46_2 (input 297) M11FrameADDI.tr2638 M11FrameADDI.rrel1783
def relSum46_4 : Cert (base vs cs) := Cert.plusRel relSum46_3 (input 587) M11FrameADDI.tr2640 M11FrameADDI.rrel1788
def relSum46_5 : Cert (base vs cs) := Cert.plusRel relSum46_4 (input 589) M11FrameADDI.tr2642 M11FrameADDI.rrel1792
def g46 : Cert (base vs cs) := Cert.minRel 46 relSum46_5 M11FrameADDI.tr2637 M11FrameADDI.tr2641 M11FrameADDI.tr2646 (by rfl) M11FrameADDI.rrel1800
def relSum47_0 : Cert (base vs cs) := Cert.plusRel relZero (input 47) M11FrameADDI.tr50 M11FrameADDI.rrel1801
def relSum47_1 : Cert (base vs cs) := Cert.plusRel relSum47_0 (input 335) M11FrameADDI.tr2647 M11FrameADDI.rrel1803
def relSum47_2 : Cert (base vs cs) := Cert.plusRel relSum47_1 (input 336) M11FrameADDI.tr2649 M11FrameADDI.rrel1809
def relSum47_3 : Cert (base vs cs) := Cert.plusRel relSum47_2 (input 337) M11FrameADDI.tr2653 M11FrameADDI.rrel1817
def relSum47_4 : Cert (base vs cs) := Cert.plusRel relSum47_3 (input 643) M11FrameADDI.tr2655 M11FrameADDI.rrel1824
def relSum47_5 : Cert (base vs cs) := Cert.plusRel relSum47_4 (input 644) M11FrameADDI.tr2657 M11FrameADDI.rrel1828
def g47 : Cert (base vs cs) := Cert.minRel 47 relSum47_5 M11FrameADDI.tr2652 M11FrameADDI.tr2656 M11FrameADDI.tr2662 (by rfl) M11FrameADDI.rrel1835
def relSum48_0 : Cert (base vs cs) := Cert.plusRel relZero (input 48) M11FrameADDI.tr51 M11FrameADDI.rrel1836
def relSum48_1 : Cert (base vs cs) := Cert.plusRel relSum48_0 (input 341) M11FrameADDI.tr2663 M11FrameADDI.rrel1840
def relSum48_2 : Cert (base vs cs) := Cert.plusRel relSum48_1 (input 350) M11FrameADDI.tr2667 M11FrameADDI.rrel1848
def relSum48_3 : Cert (base vs cs) := Cert.plusRel relSum48_2 (input 356) M11FrameADDI.tr2672 M11FrameADDI.rrel1864
def relSum48_4 : Cert (base vs cs) := Cert.plusRel relSum48_3 (input 652) M11FrameADDI.tr2674 M11FrameADDI.rrel1872
def relSum48_5 : Cert (base vs cs) := Cert.plusRel relSum48_4 (input 663) M11FrameADDI.tr2677 M11FrameADDI.rrel1876
def g48 : Cert (base vs cs) := Cert.minRel 48 relSum48_5 M11FrameADDI.tr2671 M11FrameADDI.tr2676 M11FrameADDI.tr2686 (by rfl) M11FrameADDI.rrel1888
def relSum49_0 : Cert (base vs cs) := Cert.plusRel relZero (input 49) M11FrameADDI.tr52 M11FrameADDI.rrel1889
def relSum49_1 : Cert (base vs cs) := Cert.plusRel relSum49_0 (input 343) M11FrameADDI.tr2687 M11FrameADDI.rrel1893
def relSum49_2 : Cert (base vs cs) := Cert.plusRel relSum49_1 (input 351) M11FrameADDI.tr2690 M11FrameADDI.rrel1900
def relSum49_3 : Cert (base vs cs) := Cert.plusRel relSum49_2 (input 358) M11FrameADDI.tr2696 M11FrameADDI.rrel1915
def relSum49_4 : Cert (base vs cs) := Cert.plusRel relSum49_3 (input 654) M11FrameADDI.tr2698 M11FrameADDI.rrel1924
def relSum49_5 : Cert (base vs cs) := Cert.plusRel relSum49_4 (input 664) M11FrameADDI.tr2701 M11FrameADDI.rrel1928
def g49 : Cert (base vs cs) := Cert.minRel 49 relSum49_5 M11FrameADDI.tr2695 M11FrameADDI.tr2700 M11FrameADDI.tr2711 (by rfl) M11FrameADDI.rrel1941
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum50_0 : Cert (base vs cs) := Cert.plusRel relZero (input 50) M11FrameADDI.tr53 M11FrameADDI.rrel1942
def relSum50_1 : Cert (base vs cs) := Cert.plusRel relSum50_0 (input 344) M11FrameADDI.tr2712 M11FrameADDI.rrel1945
def relSum50_2 : Cert (base vs cs) := Cert.plusRel relSum50_1 (input 352) M11FrameADDI.tr2714 M11FrameADDI.rrel1951
def relSum50_3 : Cert (base vs cs) := Cert.plusRel relSum50_2 (input 359) M11FrameADDI.tr2718 M11FrameADDI.rrel1957
def relSum50_4 : Cert (base vs cs) := Cert.plusRel relSum50_3 (input 656) M11FrameADDI.tr2720 M11FrameADDI.rrel1963
def relSum50_5 : Cert (base vs cs) := Cert.plusRel relSum50_4 (input 665) M11FrameADDI.tr2722 M11FrameADDI.rrel1967
def g50 : Cert (base vs cs) := Cert.minRel 50 relSum50_5 M11FrameADDI.tr2717 M11FrameADDI.tr2721 M11FrameADDI.tr2726 (by rfl) M11FrameADDI.rrel1974
def relSum51_0 : Cert (base vs cs) := Cert.plusRel relZero (input 51) M11FrameADDI.tr54 M11FrameADDI.rrel1975
def relSum51_1 : Cert (base vs cs) := Cert.plusRel relSum51_0 (input 346) M11FrameADDI.tr2727 M11FrameADDI.rrel1979
def relSum51_2 : Cert (base vs cs) := Cert.plusRel relSum51_1 (input 353) M11FrameADDI.tr2729 M11FrameADDI.rrel1985
def relSum51_3 : Cert (base vs cs) := Cert.plusRel relSum51_2 (input 361) M11FrameADDI.tr2733 M11FrameADDI.rrel1993
def relSum51_4 : Cert (base vs cs) := Cert.plusRel relSum51_3 (input 658) M11FrameADDI.tr2735 M11FrameADDI.rrel1999
def relSum51_5 : Cert (base vs cs) := Cert.plusRel relSum51_4 (input 666) M11FrameADDI.tr2737 M11FrameADDI.rrel2003
def g51 : Cert (base vs cs) := Cert.minRel 51 relSum51_5 M11FrameADDI.tr2732 M11FrameADDI.tr2736 M11FrameADDI.tr2742 (by rfl) M11FrameADDI.rrel2012
def relSum52_0 : Cert (base vs cs) := Cert.plusRel relZero (input 52) M11FrameADDI.tr55 M11FrameADDI.rrel2013
def relSum52_1 : Cert (base vs cs) := Cert.plusRel relSum52_0 (input 347) M11FrameADDI.tr2743 M11FrameADDI.rrel2017
def relSum52_2 : Cert (base vs cs) := Cert.plusRel relSum52_1 (input 354) M11FrameADDI.tr2747 M11FrameADDI.rrel2025
def relSum52_3 : Cert (base vs cs) := Cert.plusRel relSum52_2 (input 362) M11FrameADDI.tr2752 M11FrameADDI.rrel2041
def relSum52_4 : Cert (base vs cs) := Cert.plusRel relSum52_3 (input 660) M11FrameADDI.tr2754 M11FrameADDI.rrel2049
def relSum52_5 : Cert (base vs cs) := Cert.plusRel relSum52_4 (input 667) M11FrameADDI.tr2757 M11FrameADDI.rrel2053
def g52 : Cert (base vs cs) := Cert.minRel 52 relSum52_5 M11FrameADDI.tr2751 M11FrameADDI.tr2756 M11FrameADDI.tr2766 (by rfl) M11FrameADDI.rrel2065
def relSum53_0 : Cert (base vs cs) := Cert.plusRel relZero (input 53) M11FrameADDI.tr56 M11FrameADDI.rrel2066
def relSum53_1 : Cert (base vs cs) := Cert.plusRel relSum53_0 (input 349) M11FrameADDI.tr2767 M11FrameADDI.rrel2069
def relSum53_2 : Cert (base vs cs) := Cert.plusRel relSum53_1 (input 355) M11FrameADDI.tr2770 M11FrameADDI.rrel2076
def relSum53_3 : Cert (base vs cs) := Cert.plusRel relSum53_2 (input 364) M11FrameADDI.tr2776 M11FrameADDI.rrel2091
def relSum53_4 : Cert (base vs cs) := Cert.plusRel relSum53_3 (input 662) M11FrameADDI.tr2778 M11FrameADDI.rrel2100
def relSum53_5 : Cert (base vs cs) := Cert.plusRel relSum53_4 (input 668) M11FrameADDI.tr2781 M11FrameADDI.rrel2104
def g53 : Cert (base vs cs) := Cert.minRel 53 relSum53_5 M11FrameADDI.tr2775 M11FrameADDI.tr2780 M11FrameADDI.tr2791 (by rfl) M11FrameADDI.rrel2117
def relSum54_0 : Cert (base vs cs) := Cert.plusRel relZero (input 54) M11FrameADDI.tr57 M11FrameADDI.rrel2118
def relSum54_1 : Cert (base vs cs) := Cert.plusRel relSum54_0 (input 365) M11FrameADDI.tr2792 M11FrameADDI.rrel2122
def relSum54_2 : Cert (base vs cs) := Cert.plusRel relSum54_1 (input 377) M11FrameADDI.tr2796 M11FrameADDI.rrel2130
def relSum54_3 : Cert (base vs cs) := Cert.plusRel relSum54_2 (input 385) M11FrameADDI.tr2801 M11FrameADDI.rrel2146
def relSum54_4 : Cert (base vs cs) := Cert.plusRel relSum54_3 (input 685) M11FrameADDI.tr2803 M11FrameADDI.rrel2154
def relSum54_5 : Cert (base vs cs) := Cert.plusRel relSum54_4 (input 700) M11FrameADDI.tr2806 M11FrameADDI.rrel2158
def g54 : Cert (base vs cs) := Cert.minRel 54 relSum54_5 M11FrameADDI.tr2800 M11FrameADDI.tr2805 M11FrameADDI.tr2815 (by rfl) M11FrameADDI.rrel2170
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum55_0 : Cert (base vs cs) := Cert.plusRel relZero (input 55) M11FrameADDI.tr58 M11FrameADDI.rrel2171
def relSum55_1 : Cert (base vs cs) := Cert.plusRel relSum55_0 (input 367) M11FrameADDI.tr2816 M11FrameADDI.rrel2174
def relSum55_2 : Cert (base vs cs) := Cert.plusRel relSum55_1 (input 378) M11FrameADDI.tr2819 M11FrameADDI.rrel2181
def relSum55_3 : Cert (base vs cs) := Cert.plusRel relSum55_2 (input 387) M11FrameADDI.tr2825 M11FrameADDI.rrel2196
def relSum55_4 : Cert (base vs cs) := Cert.plusRel relSum55_3 (input 687) M11FrameADDI.tr2827 M11FrameADDI.rrel2205
def relSum55_5 : Cert (base vs cs) := Cert.plusRel relSum55_4 (input 701) M11FrameADDI.tr2830 M11FrameADDI.rrel2209
def g55 : Cert (base vs cs) := Cert.minRel 55 relSum55_5 M11FrameADDI.tr2824 M11FrameADDI.tr2829 M11FrameADDI.tr2840 (by rfl) M11FrameADDI.rrel2222
def relSum56_0 : Cert (base vs cs) := Cert.plusRel relZero (input 56) M11FrameADDI.tr59 M11FrameADDI.rrel2223
def relSum56_1 : Cert (base vs cs) := Cert.plusRel relSum56_0 (input 368) M11FrameADDI.tr2841 M11FrameADDI.rrel2227
def relSum56_2 : Cert (base vs cs) := Cert.plusRel relSum56_1 (input 379) M11FrameADDI.tr2843 M11FrameADDI.rrel2233
def relSum56_3 : Cert (base vs cs) := Cert.plusRel relSum56_2 (input 388) M11FrameADDI.tr2847 M11FrameADDI.rrel2239
def relSum56_4 : Cert (base vs cs) := Cert.plusRel relSum56_3 (input 689) M11FrameADDI.tr2849 M11FrameADDI.rrel2244
def relSum56_5 : Cert (base vs cs) := Cert.plusRel relSum56_4 (input 702) M11FrameADDI.tr2851 M11FrameADDI.rrel2248
def g56 : Cert (base vs cs) := Cert.minRel 56 relSum56_5 M11FrameADDI.tr2846 M11FrameADDI.tr2850 M11FrameADDI.tr2855 (by rfl) M11FrameADDI.rrel2256
def relSum57_0 : Cert (base vs cs) := Cert.plusRel relZero (input 57) M11FrameADDI.tr60 M11FrameADDI.rrel2257
def relSum57_1 : Cert (base vs cs) := Cert.plusRel relSum57_0 (input 370) M11FrameADDI.tr2856 M11FrameADDI.rrel2261
def relSum57_2 : Cert (base vs cs) := Cert.plusRel relSum57_1 (input 380) M11FrameADDI.tr2858 M11FrameADDI.rrel2267
def relSum57_3 : Cert (base vs cs) := Cert.plusRel relSum57_2 (input 390) M11FrameADDI.tr2862 M11FrameADDI.rrel2274
def relSum57_4 : Cert (base vs cs) := Cert.plusRel relSum57_3 (input 691) M11FrameADDI.tr2864 M11FrameADDI.rrel2280
def relSum57_5 : Cert (base vs cs) := Cert.plusRel relSum57_4 (input 703) M11FrameADDI.tr2866 M11FrameADDI.rrel2284
def g57 : Cert (base vs cs) := Cert.minRel 57 relSum57_5 M11FrameADDI.tr2861 M11FrameADDI.tr2865 M11FrameADDI.tr2871 (by rfl) M11FrameADDI.rrel2293
def relSum58_0 : Cert (base vs cs) := Cert.plusRel relZero (input 58) M11FrameADDI.tr61 M11FrameADDI.rrel2294
def relSum58_1 : Cert (base vs cs) := Cert.plusRel relSum58_0 (input 374) M11FrameADDI.tr2872 M11FrameADDI.rrel2298
def relSum58_2 : Cert (base vs cs) := Cert.plusRel relSum58_1 (input 383) M11FrameADDI.tr2876 M11FrameADDI.rrel2306
def relSum58_3 : Cert (base vs cs) := Cert.plusRel relSum58_2 (input 394) M11FrameADDI.tr2881 M11FrameADDI.rrel2322
def relSum58_4 : Cert (base vs cs) := Cert.plusRel relSum58_3 (input 697) M11FrameADDI.tr2883 M11FrameADDI.rrel2330
def relSum58_5 : Cert (base vs cs) := Cert.plusRel relSum58_4 (input 706) M11FrameADDI.tr2886 M11FrameADDI.rrel2334
def g58 : Cert (base vs cs) := Cert.minRel 58 relSum58_5 M11FrameADDI.tr2880 M11FrameADDI.tr2885 M11FrameADDI.tr2895 (by rfl) M11FrameADDI.rrel2346
def relSum59_0 : Cert (base vs cs) := Cert.plusRel relZero (input 59) M11FrameADDI.tr62 M11FrameADDI.rrel2347
def relSum59_1 : Cert (base vs cs) := Cert.plusRel relSum59_0 (input 376) M11FrameADDI.tr2896 M11FrameADDI.rrel2350
def relSum59_2 : Cert (base vs cs) := Cert.plusRel relSum59_1 (input 384) M11FrameADDI.tr2899 M11FrameADDI.rrel2357
def relSum59_3 : Cert (base vs cs) := Cert.plusRel relSum59_2 (input 396) M11FrameADDI.tr2905 M11FrameADDI.rrel2372
def relSum59_4 : Cert (base vs cs) := Cert.plusRel relSum59_3 (input 699) M11FrameADDI.tr2907 M11FrameADDI.rrel2381
def relSum59_5 : Cert (base vs cs) := Cert.plusRel relSum59_4 (input 707) M11FrameADDI.tr2910 M11FrameADDI.rrel2385
def g59 : Cert (base vs cs) := Cert.minRel 59 relSum59_5 M11FrameADDI.tr2904 M11FrameADDI.tr2909 M11FrameADDI.tr2920 (by rfl) M11FrameADDI.rrel2398
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum60_0 : Cert (base vs cs) := Cert.plusRel relZero (input 60) M11FrameADDI.tr63 M11FrameADDI.rrel2399
def relSum60_1 : Cert (base vs cs) := Cert.plusRel relSum60_0 (input 403) M11FrameADDI.tr2921 M11FrameADDI.rrel2403
def relSum60_2 : Cert (base vs cs) := Cert.plusRel relSum60_1 (input 404) M11FrameADDI.tr2923 M11FrameADDI.rrel2408
def relSum60_3 : Cert (base vs cs) := Cert.plusRel relSum60_2 (input 405) M11FrameADDI.tr2927 M11FrameADDI.rrel2415
def relSum60_4 : Cert (base vs cs) := Cert.plusRel relSum60_3 (input 737) M11FrameADDI.tr2929 M11FrameADDI.rrel2421
def relSum60_5 : Cert (base vs cs) := Cert.plusRel relSum60_4 (input 739) M11FrameADDI.tr2931 M11FrameADDI.rrel2425
def g60 : Cert (base vs cs) := Cert.minRel 60 relSum60_5 M11FrameADDI.tr2926 M11FrameADDI.tr2930 M11FrameADDI.tr2935 (by rfl) M11FrameADDI.rrel2433
def relSum61_0 : Cert (base vs cs) := Cert.plusRel relZero (input 61) M11FrameADDI.tr64 M11FrameADDI.rrel2434
def relSum61_1 : Cert (base vs cs) := Cert.plusRel relSum61_0 (input 397) M11FrameADDI.tr2936 M11FrameADDI.rrel2438
def relSum61_2 : Cert (base vs cs) := Cert.plusRel relSum61_1 (input 415) M11FrameADDI.tr2940 M11FrameADDI.rrel2446
def relSum61_3 : Cert (base vs cs) := Cert.plusRel relSum61_2 (input 427) M11FrameADDI.tr2945 M11FrameADDI.rrel2462
def relSum61_4 : Cert (base vs cs) := Cert.plusRel relSum61_3 (input 729) M11FrameADDI.tr2947 M11FrameADDI.rrel2470
def relSum61_5 : Cert (base vs cs) := Cert.plusRel relSum61_4 (input 755) M11FrameADDI.tr2950 M11FrameADDI.rrel2474
def g61 : Cert (base vs cs) := Cert.minRel 61 relSum61_5 M11FrameADDI.tr2944 M11FrameADDI.tr2949 M11FrameADDI.tr2959 (by rfl) M11FrameADDI.rrel2486
def relSum62_0 : Cert (base vs cs) := Cert.plusRel relZero (input 62) M11FrameADDI.tr65 M11FrameADDI.rrel2487
def relSum62_1 : Cert (base vs cs) := Cert.plusRel relSum62_0 (input 399) M11FrameADDI.tr2960 M11FrameADDI.rrel2490
def relSum62_2 : Cert (base vs cs) := Cert.plusRel relSum62_1 (input 416) M11FrameADDI.tr2963 M11FrameADDI.rrel2497
def relSum62_3 : Cert (base vs cs) := Cert.plusRel relSum62_2 (input 429) M11FrameADDI.tr2969 M11FrameADDI.rrel2512
def relSum62_4 : Cert (base vs cs) := Cert.plusRel relSum62_3 (input 731) M11FrameADDI.tr2971 M11FrameADDI.rrel2521
def relSum62_5 : Cert (base vs cs) := Cert.plusRel relSum62_4 (input 756) M11FrameADDI.tr2974 M11FrameADDI.rrel2525
def g62 : Cert (base vs cs) := Cert.minRel 62 relSum62_5 M11FrameADDI.tr2968 M11FrameADDI.tr2973 M11FrameADDI.tr2984 (by rfl) M11FrameADDI.rrel2538
def relSum63_0 : Cert (base vs cs) := Cert.plusRel relZero (input 63) M11FrameADDI.tr66 M11FrameADDI.rrel2539
def relSum63_1 : Cert (base vs cs) := Cert.plusRel relSum63_0 (input 412) M11FrameADDI.tr2985 M11FrameADDI.rrel2543
def relSum63_2 : Cert (base vs cs) := Cert.plusRel relSum63_1 (input 425) M11FrameADDI.tr2989 M11FrameADDI.rrel2551
def relSum63_3 : Cert (base vs cs) := Cert.plusRel relSum63_2 (input 442) M11FrameADDI.tr2994 M11FrameADDI.rrel2567
def relSum63_4 : Cert (base vs cs) := Cert.plusRel relSum63_3 (input 752) M11FrameADDI.tr2996 M11FrameADDI.rrel2575
def relSum63_5 : Cert (base vs cs) := Cert.plusRel relSum63_4 (input 768) M11FrameADDI.tr2999 M11FrameADDI.rrel2579
def g63 : Cert (base vs cs) := Cert.minRel 63 relSum63_5 M11FrameADDI.tr2993 M11FrameADDI.tr2998 M11FrameADDI.tr3008 (by rfl) M11FrameADDI.rrel2591
def relSum64_0 : Cert (base vs cs) := Cert.plusRel relZero (input 64) M11FrameADDI.tr67 M11FrameADDI.rrel2592
def relSum64_1 : Cert (base vs cs) := Cert.plusRel relSum64_0 (input 414) M11FrameADDI.tr3009 M11FrameADDI.rrel2595
def relSum64_2 : Cert (base vs cs) := Cert.plusRel relSum64_1 (input 426) M11FrameADDI.tr3012 M11FrameADDI.rrel2602
def relSum64_3 : Cert (base vs cs) := Cert.plusRel relSum64_2 (input 444) M11FrameADDI.tr3018 M11FrameADDI.rrel2617
def relSum64_4 : Cert (base vs cs) := Cert.plusRel relSum64_3 (input 754) M11FrameADDI.tr3020 M11FrameADDI.rrel2626
def relSum64_5 : Cert (base vs cs) := Cert.plusRel relSum64_4 (input 769) M11FrameADDI.tr3023 M11FrameADDI.rrel2630
def g64 : Cert (base vs cs) := Cert.minRel 64 relSum64_5 M11FrameADDI.tr3017 M11FrameADDI.tr3022 M11FrameADDI.tr3033 (by rfl) M11FrameADDI.rrel2643
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum65_0 : Cert (base vs cs) := Cert.plusRel relZero (input 65) M11FrameADDI.tr68 M11FrameADDI.rrel2644
def relSum65_1 : Cert (base vs cs) := Cert.plusRel relSum65_0 (input 445) M11FrameADDI.tr3034 M11FrameADDI.rrel2648
def relSum65_2 : Cert (base vs cs) := Cert.plusRel relSum65_1 (input 457) M11FrameADDI.tr3038 M11FrameADDI.rrel2656
def relSum65_3 : Cert (base vs cs) := Cert.plusRel relSum65_2 (input 465) M11FrameADDI.tr3043 M11FrameADDI.rrel2672
def relSum65_4 : Cert (base vs cs) := Cert.plusRel relSum65_3 (input 798) M11FrameADDI.tr3045 M11FrameADDI.rrel2680
def relSum65_5 : Cert (base vs cs) := Cert.plusRel relSum65_4 (input 814) M11FrameADDI.tr3048 M11FrameADDI.rrel2684
def g65 : Cert (base vs cs) := Cert.minRel 65 relSum65_5 M11FrameADDI.tr3042 M11FrameADDI.tr3047 M11FrameADDI.tr3057 (by rfl) M11FrameADDI.rrel2696
def relSum66_0 : Cert (base vs cs) := Cert.plusRel relZero (input 66) M11FrameADDI.tr69 M11FrameADDI.rrel2697
def relSum66_1 : Cert (base vs cs) := Cert.plusRel relSum66_0 (input 447) M11FrameADDI.tr3058 M11FrameADDI.rrel2700
def relSum66_2 : Cert (base vs cs) := Cert.plusRel relSum66_1 (input 458) M11FrameADDI.tr3061 M11FrameADDI.rrel2707
def relSum66_3 : Cert (base vs cs) := Cert.plusRel relSum66_2 (input 467) M11FrameADDI.tr3067 M11FrameADDI.rrel2722
def relSum66_4 : Cert (base vs cs) := Cert.plusRel relSum66_3 (input 800) M11FrameADDI.tr3069 M11FrameADDI.rrel2731
def relSum66_5 : Cert (base vs cs) := Cert.plusRel relSum66_4 (input 815) M11FrameADDI.tr3072 M11FrameADDI.rrel2735
def g66 : Cert (base vs cs) := Cert.minRel 66 relSum66_5 M11FrameADDI.tr3066 M11FrameADDI.tr3071 M11FrameADDI.tr3082 (by rfl) M11FrameADDI.rrel2748
def relSum67_0 : Cert (base vs cs) := Cert.plusRel relZero (input 67) M11FrameADDI.tr70 M11FrameADDI.rrel2749
def relSum67_1 : Cert (base vs cs) := Cert.plusRel relSum67_0 (input 454) M11FrameADDI.tr3083 M11FrameADDI.rrel2753
def relSum67_2 : Cert (base vs cs) := Cert.plusRel relSum67_1 (input 463) M11FrameADDI.tr3087 M11FrameADDI.rrel2761
def relSum67_3 : Cert (base vs cs) := Cert.plusRel relSum67_2 (input 474) M11FrameADDI.tr3092 M11FrameADDI.rrel2777
def relSum67_4 : Cert (base vs cs) := Cert.plusRel relSum67_3 (input 811) M11FrameADDI.tr3094 M11FrameADDI.rrel2785
def relSum67_5 : Cert (base vs cs) := Cert.plusRel relSum67_4 (input 821) M11FrameADDI.tr3097 M11FrameADDI.rrel2789
def g67 : Cert (base vs cs) := Cert.minRel 67 relSum67_5 M11FrameADDI.tr3091 M11FrameADDI.tr3096 M11FrameADDI.tr3106 (by rfl) M11FrameADDI.rrel2801
def relSum68_0 : Cert (base vs cs) := Cert.plusRel relZero (input 68) M11FrameADDI.tr71 M11FrameADDI.rrel2802
def relSum68_1 : Cert (base vs cs) := Cert.plusRel relSum68_0 (input 456) M11FrameADDI.tr3107 M11FrameADDI.rrel2805
def relSum68_2 : Cert (base vs cs) := Cert.plusRel relSum68_1 (input 464) M11FrameADDI.tr3110 M11FrameADDI.rrel2812
def relSum68_3 : Cert (base vs cs) := Cert.plusRel relSum68_2 (input 476) M11FrameADDI.tr3116 M11FrameADDI.rrel2827
def relSum68_4 : Cert (base vs cs) := Cert.plusRel relSum68_3 (input 813) M11FrameADDI.tr3118 M11FrameADDI.rrel2836
def relSum68_5 : Cert (base vs cs) := Cert.plusRel relSum68_4 (input 822) M11FrameADDI.tr3121 M11FrameADDI.rrel2840
def g68 : Cert (base vs cs) := Cert.minRel 68 relSum68_5 M11FrameADDI.tr3115 M11FrameADDI.tr3120 M11FrameADDI.tr3131 (by rfl) M11FrameADDI.rrel2853
def relSum69_0 : Cert (base vs cs) := Cert.plusRel relZero (input 69) M11FrameADDI.tr72 M11FrameADDI.rrel2854
def relSum69_1 : Cert (base vs cs) := Cert.plusRel relSum69_0 (input 477) M11FrameADDI.tr3132 M11FrameADDI.rrel2858
def relSum69_2 : Cert (base vs cs) := Cert.plusRel relSum69_1 (input 483) M11FrameADDI.tr3134 M11FrameADDI.rrel2864
def relSum69_3 : Cert (base vs cs) := Cert.plusRel relSum69_2 (input 487) M11FrameADDI.tr3138 M11FrameADDI.rrel2869
def relSum69_4 : Cert (base vs cs) := Cert.plusRel relSum69_3 (input 839) M11FrameADDI.tr3140 M11FrameADDI.rrel2874
def relSum69_5 : Cert (base vs cs) := Cert.plusRel relSum69_4 (input 846) M11FrameADDI.tr3142 M11FrameADDI.rrel2878
def g69 : Cert (base vs cs) := Cert.minRel 69 relSum69_5 M11FrameADDI.tr3137 M11FrameADDI.tr3141 M11FrameADDI.tr3146 (by rfl) M11FrameADDI.rrel2886
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum70_0 : Cert (base vs cs) := Cert.plusRel relZero (input 70) M11FrameADDI.tr73 M11FrameADDI.rrel2887
def relSum70_1 : Cert (base vs cs) := Cert.plusRel relSum70_0 (input 479) M11FrameADDI.tr3147 M11FrameADDI.rrel2890
def relSum70_2 : Cert (base vs cs) := Cert.plusRel relSum70_1 (input 484) M11FrameADDI.tr3149 M11FrameADDI.rrel2896
def relSum70_3 : Cert (base vs cs) := Cert.plusRel relSum70_2 (input 489) M11FrameADDI.tr3153 M11FrameADDI.rrel2904
def relSum70_4 : Cert (base vs cs) := Cert.plusRel relSum70_3 (input 841) M11FrameADDI.tr3155 M11FrameADDI.rrel2911
def relSum70_5 : Cert (base vs cs) := Cert.plusRel relSum70_4 (input 847) M11FrameADDI.tr3157 M11FrameADDI.rrel2915
def g70 : Cert (base vs cs) := Cert.minRel 70 relSum70_5 M11FrameADDI.tr3152 M11FrameADDI.tr3156 M11FrameADDI.tr3162 (by rfl) M11FrameADDI.rrel2923
def relSum71_0 : Cert (base vs cs) := Cert.plusRel relZero (input 71) M11FrameADDI.tr74 M11FrameADDI.rrel2924
def relSum71_1 : Cert (base vs cs) := Cert.plusRel relSum71_0 (input 480) M11FrameADDI.tr3163 M11FrameADDI.rrel2928
def relSum71_2 : Cert (base vs cs) := Cert.plusRel relSum71_1 (input 485) M11FrameADDI.tr3165 M11FrameADDI.rrel2934
def relSum71_3 : Cert (base vs cs) := Cert.plusRel relSum71_2 (input 490) M11FrameADDI.tr3169 M11FrameADDI.rrel2941
def relSum71_4 : Cert (base vs cs) := Cert.plusRel relSum71_3 (input 843) M11FrameADDI.tr3171 M11FrameADDI.rrel2947
def relSum71_5 : Cert (base vs cs) := Cert.plusRel relSum71_4 (input 848) M11FrameADDI.tr3173 M11FrameADDI.rrel2951
def g71 : Cert (base vs cs) := Cert.minRel 71 relSum71_5 M11FrameADDI.tr3168 M11FrameADDI.tr3172 M11FrameADDI.tr3177 (by rfl) M11FrameADDI.rrel2959
def relSum72_0 : Cert (base vs cs) := Cert.plusRel relZero (input 72) M11FrameADDI.tr75 M11FrameADDI.rrel2960
def relSum72_1 : Cert (base vs cs) := Cert.plusRel relSum72_0 (input 482) M11FrameADDI.tr3178 M11FrameADDI.rrel2963
def relSum72_2 : Cert (base vs cs) := Cert.plusRel relSum72_1 (input 486) M11FrameADDI.tr3180 M11FrameADDI.rrel2969
def relSum72_3 : Cert (base vs cs) := Cert.plusRel relSum72_2 (input 492) M11FrameADDI.tr3184 M11FrameADDI.rrel2975
def relSum72_4 : Cert (base vs cs) := Cert.plusRel relSum72_3 (input 845) M11FrameADDI.tr3186 M11FrameADDI.rrel2981
def relSum72_5 : Cert (base vs cs) := Cert.plusRel relSum72_4 (input 849) M11FrameADDI.tr3188 M11FrameADDI.rrel2985
def g72 : Cert (base vs cs) := Cert.minRel 72 relSum72_5 M11FrameADDI.tr3183 M11FrameADDI.tr3187 M11FrameADDI.tr3193 (by rfl) M11FrameADDI.rrel2993
def relSum73_0 : Cert (base vs cs) := Cert.plusRel relZero (input 73) M11FrameADDI.tr76 M11FrameADDI.rrel2994
def relSum73_1 : Cert (base vs cs) := Cert.plusRel relSum73_0 (input 496) M11FrameADDI.tr3194 M11FrameADDI.rrel2998
def relSum73_2 : Cert (base vs cs) := Cert.plusRel relSum73_1 (input 497) M11FrameADDI.tr3198 M11FrameADDI.rrel3006
def relSum73_3 : Cert (base vs cs) := Cert.plusRel relSum73_2 (input 498) M11FrameADDI.tr3203 M11FrameADDI.rrel3022
def relSum73_4 : Cert (base vs cs) := Cert.plusRel relSum73_3 (input 865) M11FrameADDI.tr3205 M11FrameADDI.rrel3030
def relSum73_5 : Cert (base vs cs) := Cert.plusRel relSum73_4 (input 867) M11FrameADDI.tr3208 M11FrameADDI.rrel3034
def g73 : Cert (base vs cs) := Cert.minRel 73 relSum73_5 M11FrameADDI.tr3202 M11FrameADDI.tr3207 M11FrameADDI.tr3217 (by rfl) M11FrameADDI.rrel3046
def relSum74_0 : Cert (base vs cs) := Cert.plusRel relZero (input 74) M11FrameADDI.tr77 M11FrameADDI.rrel3047
def relSum74_1 : Cert (base vs cs) := Cert.plusRel relSum74_0 (input 536) M11FrameADDI.tr3218 M11FrameADDI.rrel3049
def relSum74_2 : Cert (base vs cs) := Cert.plusRel relSum74_1 (input 537) M11FrameADDI.tr3221 M11FrameADDI.rrel3056
def relSum74_3 : Cert (base vs cs) := Cert.plusRel relSum74_2 (input 538) M11FrameADDI.tr3227 M11FrameADDI.rrel3071
def relSum74_4 : Cert (base vs cs) := Cert.plusRel relSum74_3 (input 925) M11FrameADDI.tr3229 M11FrameADDI.rrel3080
def relSum74_5 : Cert (base vs cs) := Cert.plusRel relSum74_4 (input 926) M11FrameADDI.tr3232 M11FrameADDI.rrel3084
def g74 : Cert (base vs cs) := Cert.minRel 74 relSum74_5 M11FrameADDI.tr3226 M11FrameADDI.tr3231 M11FrameADDI.tr3242 (by rfl) M11FrameADDI.rrel3097
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum75_0 : Cert (base vs cs) := Cert.plusRel relZero (input 75) M11FrameADDI.tr78 M11FrameADDI.rrel3098
def relSum75_1 : Cert (base vs cs) := Cert.plusRel relSum75_0 (input 499) M11FrameADDI.tr3243 M11FrameADDI.rrel3102
def relSum75_2 : Cert (base vs cs) := Cert.plusRel relSum75_1 (input 500) M11FrameADDI.tr3247 M11FrameADDI.rrel3110
def relSum75_3 : Cert (base vs cs) := Cert.plusRel relSum75_2 (input 501) M11FrameADDI.tr3252 M11FrameADDI.rrel3126
def relSum75_4 : Cert (base vs cs) := Cert.plusRel relSum75_3 (input 870) M11FrameADDI.tr3254 M11FrameADDI.rrel3134
def relSum75_5 : Cert (base vs cs) := Cert.plusRel relSum75_4 (input 872) M11FrameADDI.tr3257 M11FrameADDI.rrel3138
def g75 : Cert (base vs cs) := Cert.minRel 75 relSum75_5 M11FrameADDI.tr3251 M11FrameADDI.tr3256 M11FrameADDI.tr3266 (by rfl) M11FrameADDI.rrel3150
def relSum76_0 : Cert (base vs cs) := Cert.plusRel relZero (input 76) M11FrameADDI.tr79 M11FrameADDI.rrel3151
def relSum76_1 : Cert (base vs cs) := Cert.plusRel relSum76_0 (input 539) M11FrameADDI.tr3267 M11FrameADDI.rrel3153
def relSum76_2 : Cert (base vs cs) := Cert.plusRel relSum76_1 (input 540) M11FrameADDI.tr3270 M11FrameADDI.rrel3160
def relSum76_3 : Cert (base vs cs) := Cert.plusRel relSum76_2 (input 541) M11FrameADDI.tr3276 M11FrameADDI.rrel3175
def relSum76_4 : Cert (base vs cs) := Cert.plusRel relSum76_3 (input 928) M11FrameADDI.tr3278 M11FrameADDI.rrel3184
def relSum76_5 : Cert (base vs cs) := Cert.plusRel relSum76_4 (input 929) M11FrameADDI.tr3281 M11FrameADDI.rrel3188
def g76 : Cert (base vs cs) := Cert.minRel 76 relSum76_5 M11FrameADDI.tr3275 M11FrameADDI.tr3280 M11FrameADDI.tr3291 (by rfl) M11FrameADDI.rrel3201
def relSum77_0 : Cert (base vs cs) := Cert.plusRel relZero (input 77) M11FrameADDI.tr80 M11FrameADDI.rrel3202
def relSum77_1 : Cert (base vs cs) := Cert.plusRel relSum77_0 (input 502) M11FrameADDI.tr3292 M11FrameADDI.rrel3206
def relSum77_2 : Cert (base vs cs) := Cert.plusRel relSum77_1 (input 503) M11FrameADDI.tr3296 M11FrameADDI.rrel3214
def relSum77_3 : Cert (base vs cs) := Cert.plusRel relSum77_2 (input 504) M11FrameADDI.tr3301 M11FrameADDI.rrel3230
def relSum77_4 : Cert (base vs cs) := Cert.plusRel relSum77_3 (input 875) M11FrameADDI.tr3303 M11FrameADDI.rrel3238
def relSum77_5 : Cert (base vs cs) := Cert.plusRel relSum77_4 (input 877) M11FrameADDI.tr3306 M11FrameADDI.rrel3242
def g77 : Cert (base vs cs) := Cert.minRel 77 relSum77_5 M11FrameADDI.tr3300 M11FrameADDI.tr3305 M11FrameADDI.tr3315 (by rfl) M11FrameADDI.rrel3254
def relSum78_0 : Cert (base vs cs) := Cert.plusRel relZero (input 78) M11FrameADDI.tr81 M11FrameADDI.rrel3255
def relSum78_1 : Cert (base vs cs) := Cert.plusRel relSum78_0 (input 542) M11FrameADDI.tr3316 M11FrameADDI.rrel3257
def relSum78_2 : Cert (base vs cs) := Cert.plusRel relSum78_1 (input 543) M11FrameADDI.tr3319 M11FrameADDI.rrel3264
def relSum78_3 : Cert (base vs cs) := Cert.plusRel relSum78_2 (input 544) M11FrameADDI.tr3325 M11FrameADDI.rrel3279
def relSum78_4 : Cert (base vs cs) := Cert.plusRel relSum78_3 (input 931) M11FrameADDI.tr3327 M11FrameADDI.rrel3288
def relSum78_5 : Cert (base vs cs) := Cert.plusRel relSum78_4 (input 932) M11FrameADDI.tr3330 M11FrameADDI.rrel3292
def g78 : Cert (base vs cs) := Cert.minRel 78 relSum78_5 M11FrameADDI.tr3324 M11FrameADDI.tr3329 M11FrameADDI.tr3340 (by rfl) M11FrameADDI.rrel3305
def relSum79_0 : Cert (base vs cs) := Cert.plusRel relZero (input 79) M11FrameADDI.tr82 M11FrameADDI.rrel3306
def relSum79_1 : Cert (base vs cs) := Cert.plusRel relSum79_0 (input 505) M11FrameADDI.tr3341 M11FrameADDI.rrel3310
def relSum79_2 : Cert (base vs cs) := Cert.plusRel relSum79_1 (input 506) M11FrameADDI.tr3345 M11FrameADDI.rrel3318
def relSum79_3 : Cert (base vs cs) := Cert.plusRel relSum79_2 (input 507) M11FrameADDI.tr3350 M11FrameADDI.rrel3332
def relSum79_4 : Cert (base vs cs) := Cert.plusRel relSum79_3 (input 880) M11FrameADDI.tr3352 M11FrameADDI.rrel3340
def relSum79_5 : Cert (base vs cs) := Cert.plusRel relSum79_4 (input 882) M11FrameADDI.tr3355 M11FrameADDI.rrel3344
def g79 : Cert (base vs cs) := Cert.minRel 79 relSum79_5 M11FrameADDI.tr3349 M11FrameADDI.tr3354 M11FrameADDI.tr3364 (by rfl) M11FrameADDI.rrel3356
end M11FrameADDR
