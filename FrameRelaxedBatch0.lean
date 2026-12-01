import FrameADDRBase
import DecisionElimRel
import FrameRelI60
namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relZero : Cert (base vs cs) := Cert.zero _
def relSum0_0 : Cert (base vs cs) := Cert.plusRel relZero (input 0) M11FrameADDI.tr3 M11FrameADDI.rrel2
def relSum0_1 : Cert (base vs cs) := Cert.plusRel relSum0_0 (input 280) M11FrameADDI.tr1769 M11FrameADDI.rrel6
def relSum0_2 : Cert (base vs cs) := Cert.plusRel relSum0_1 (input 281) M11FrameADDI.tr1772 M11FrameADDI.rrel13
def relSum0_3 : Cert (base vs cs) := Cert.plusRel relSum0_2 (input 301) M11FrameADDI.tr1774 M11FrameADDI.rrel20
def relSum0_4 : Cert (base vs cs) := Cert.plusRel relSum0_3 (input 557) M11FrameADDI.tr1776 M11FrameADDI.rrel27
def relSum0_5 : Cert (base vs cs) := Cert.plusRel relSum0_4 (input 558) M11FrameADDI.tr1779 M11FrameADDI.rrel31
def g0 : Cert (base vs cs) := Cert.minRel 0 relSum0_5 M11FrameADDI.tr1773 M11FrameADDI.tr1778 M11FrameADDI.tr1781 (by rfl) M11FrameADDI.rrel39
def relSum1_0 : Cert (base vs cs) := Cert.plusRel relZero (input 1) M11FrameADDI.tr4 M11FrameADDI.rrel40
def relSum1_1 : Cert (base vs cs) := Cert.plusRel relSum1_0 (input 299) M11FrameADDI.tr1782 M11FrameADDI.rrel43
def relSum1_2 : Cert (base vs cs) := Cert.plusRel relSum1_1 (input 300) M11FrameADDI.tr1785 M11FrameADDI.rrel48
def relSum1_3 : Cert (base vs cs) := Cert.plusRel relSum1_2 (input 316) M11FrameADDI.tr1787 M11FrameADDI.rrel54
def relSum1_4 : Cert (base vs cs) := Cert.plusRel relSum1_3 (input 594) M11FrameADDI.tr1789 M11FrameADDI.rrel59
def relSum1_5 : Cert (base vs cs) := Cert.plusRel relSum1_4 (input 595) M11FrameADDI.tr1792 M11FrameADDI.rrel63
def g1 : Cert (base vs cs) := Cert.minRel 1 relSum1_5 M11FrameADDI.tr1786 M11FrameADDI.tr1791 M11FrameADDI.tr1794 (by rfl) M11FrameADDI.rrel68
def relSum2_0 : Cert (base vs cs) := Cert.plusRel relZero (input 2) M11FrameADDI.tr5 M11FrameADDI.rrel69
def relSum2_1 : Cert (base vs cs) := Cert.plusRel relSum2_0 (input 371) M11FrameADDI.tr1795 M11FrameADDI.rrel72
def relSum2_2 : Cert (base vs cs) := Cert.plusRel relSum2_1 (input 372) M11FrameADDI.tr1798 M11FrameADDI.rrel77
def relSum2_3 : Cert (base vs cs) := Cert.plusRel relSum2_2 (input 381) M11FrameADDI.tr1800 M11FrameADDI.rrel86
def relSum2_4 : Cert (base vs cs) := Cert.plusRel relSum2_3 (input 692) M11FrameADDI.tr1802 M11FrameADDI.rrel91
def relSum2_5 : Cert (base vs cs) := Cert.plusRel relSum2_4 (input 693) M11FrameADDI.tr1805 M11FrameADDI.rrel95
def g2 : Cert (base vs cs) := Cert.minRel 2 relSum2_5 M11FrameADDI.tr1799 M11FrameADDI.tr1804 M11FrameADDI.tr1808 (by rfl) M11FrameADDI.rrel102
def relSum3_0 : Cert (base vs cs) := Cert.plusRel relZero (input 3) M11FrameADDI.tr6 M11FrameADDI.rrel103
def relSum3_1 : Cert (base vs cs) := Cert.plusRel relSum3_0 (input 373) M11FrameADDI.tr1809 M11FrameADDI.rrel106
def relSum3_2 : Cert (base vs cs) := Cert.plusRel relSum3_1 (input 694) M11FrameADDI.tr1811 M11FrameADDI.rrel109
def relSum3_3 : Cert (base vs cs) := Cert.plusRel relSum3_2 (g2) M11FrameADDI.tr1818 M11FrameADDI.rrel118
def g3 : Cert (base vs cs) := Cert.minRel 3 relSum3_3 M11FrameADDI.tr1814 M11FrameADDI.tr1817 M11FrameADDI.tr1821 (by rfl) M11FrameADDI.rrel125
def relSum4_0 : Cert (base vs cs) := Cert.plusRel relZero (input 4) M11FrameADDI.tr7 M11FrameADDI.rrel126
def relSum4_1 : Cert (base vs cs) := Cert.plusRel relSum4_0 (input 382) M11FrameADDI.tr1822 M11FrameADDI.rrel129
def relSum4_2 : Cert (base vs cs) := Cert.plusRel relSum4_1 (input 695) M11FrameADDI.tr1824 M11FrameADDI.rrel132
def relSum4_3 : Cert (base vs cs) := Cert.plusRel relSum4_2 (g3) M11FrameADDI.tr1833 M11FrameADDI.rrel144
def g4 : Cert (base vs cs) := Cert.minRel 4 relSum4_3 M11FrameADDI.tr1829 M11FrameADDI.tr1832 M11FrameADDI.tr1837 (by rfl) M11FrameADDI.rrel152
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum5_0 : Cert (base vs cs) := Cert.plusRel relZero (input 5) M11FrameADDI.tr8 M11FrameADDI.rrel153
def relSum5_1 : Cert (base vs cs) := Cert.plusRel relSum5_0 (input 391) M11FrameADDI.tr1838 M11FrameADDI.rrel157
def relSum5_2 : Cert (base vs cs) := Cert.plusRel relSum5_1 (input 704) M11FrameADDI.tr1840 M11FrameADDI.rrel160
def relSum5_3 : Cert (base vs cs) := Cert.plusRel relSum5_2 (g4) M11FrameADDI.tr1849 M11FrameADDI.rrel175
def g5 : Cert (base vs cs) := Cert.minRel 5 relSum5_3 M11FrameADDI.tr1847 M11FrameADDI.tr1848 M11FrameADDI.tr1853 (by rfl) M11FrameADDI.rrel188
def relSum6_0 : Cert (base vs cs) := Cert.plusRel relZero (input 6) M11FrameADDI.tr9 M11FrameADDI.rrel189
def relSum6_1 : Cert (base vs cs) := Cert.plusRel relSum6_0 (input 393) M11FrameADDI.tr1854 M11FrameADDI.rrel193
def relSum6_2 : Cert (base vs cs) := Cert.plusRel relSum6_1 (input 705) M11FrameADDI.tr1856 M11FrameADDI.rrel196
def relSum6_3 : Cert (base vs cs) := Cert.plusRel relSum6_2 (g5) M11FrameADDI.tr1868 M11FrameADDI.rrel212
def g6 : Cert (base vs cs) := Cert.minRel 6 relSum6_3 M11FrameADDI.tr1861 M11FrameADDI.tr1867 M11FrameADDI.tr1872 (by rfl) M11FrameADDI.rrel225
def relSum7_0 : Cert (base vs cs) := Cert.plusRel relZero (input 7) M11FrameADDI.tr10 M11FrameADDI.rrel226
def relSum7_1 : Cert (base vs cs) := Cert.plusRel relSum7_0 (input 392) M11FrameADDI.tr1873 M11FrameADDI.rrel230
def relSum7_2 : Cert (base vs cs) := Cert.plusRel relSum7_1 (input 407) M11FrameADDI.tr1876 M11FrameADDI.rrel238
def relSum7_3 : Cert (base vs cs) := Cert.plusRel relSum7_2 (input 718) M11FrameADDI.tr1877 M11FrameADDI.rrel242
def relSum7_4 : Cert (base vs cs) := Cert.plusRel relSum7_3 (input 720) M11FrameADDI.tr1879 M11FrameADDI.rrel245
def relSum7_5 : Cert (base vs cs) := Cert.plusRel relSum7_4 (input 721) M11FrameADDI.tr1883 M11FrameADDI.rrel250
def relSum7_6 : Cert (base vs cs) := Cert.plusRel relSum7_5 (g6) M11FrameADDI.tr1895 M11FrameADDI.rrel271
def g7 : Cert (base vs cs) := Cert.minRel 7 relSum7_6 M11FrameADDI.tr1891 M11FrameADDI.tr1894 M11FrameADDI.tr1898 (by rfl) M11FrameADDI.rrel284
def relSum8_0 : Cert (base vs cs) := Cert.plusRel relZero (input 8) M11FrameADDI.tr11 M11FrameADDI.rrel285
def relSum8_1 : Cert (base vs cs) := Cert.plusRel relSum8_0 (input 410) M11FrameADDI.tr1899 M11FrameADDI.rrel288
def relSum8_2 : Cert (base vs cs) := Cert.plusRel relSum8_1 (input 411) M11FrameADDI.tr1901 M11FrameADDI.rrel292
def relSum8_3 : Cert (base vs cs) := Cert.plusRel relSum8_2 (input 424) M11FrameADDI.tr1904 M11FrameADDI.rrel298
def relSum8_4 : Cert (base vs cs) := Cert.plusRel relSum8_3 (input 749) M11FrameADDI.tr1906 M11FrameADDI.rrel303
def relSum8_5 : Cert (base vs cs) := Cert.plusRel relSum8_4 (input 750) M11FrameADDI.tr1908 M11FrameADDI.rrel307
def g8 : Cert (base vs cs) := Cert.minRel 8 relSum8_5 M11FrameADDI.tr1903 M11FrameADDI.tr1907 M11FrameADDI.tr1911 (by rfl) M11FrameADDI.rrel313
def relSum9_0 : Cert (base vs cs) := Cert.plusRel relZero (input 9) M11FrameADDI.tr12 M11FrameADDI.rrel314
def relSum9_1 : Cert (base vs cs) := Cert.plusRel relSum9_0 (input 441) M11FrameADDI.tr1912 M11FrameADDI.rrel317
def relSum9_2 : Cert (base vs cs) := Cert.plusRel relSum9_1 (input 767) M11FrameADDI.tr1914 M11FrameADDI.rrel320
def relSum9_3 : Cert (base vs cs) := Cert.plusRel relSum9_2 (g8) M11FrameADDI.tr1921 M11FrameADDI.rrel331
def g9 : Cert (base vs cs) := Cert.minRel 9 relSum9_3 M11FrameADDI.tr1917 M11FrameADDI.tr1920 M11FrameADDI.tr1924 (by rfl) M11FrameADDI.rrel337
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum10_0 : Cert (base vs cs) := Cert.plusRel relZero (input 10) M11FrameADDI.tr13 M11FrameADDI.rrel338
def relSum10_1 : Cert (base vs cs) := Cert.plusRel relSum10_0 (input 440) M11FrameADDI.tr1925 M11FrameADDI.rrel341
def relSum10_2 : Cert (base vs cs) := Cert.plusRel relSum10_1 (input 791) M11FrameADDI.tr1927 M11FrameADDI.rrel344
def relSum10_3 : Cert (base vs cs) := Cert.plusRel relSum10_2 (g9) M11FrameADDI.tr1935 M11FrameADDI.rrel355
def g10 : Cert (base vs cs) := Cert.minRel 10 relSum10_3 M11FrameADDI.tr1932 M11FrameADDI.tr1934 M11FrameADDI.tr1939 (by rfl) M11FrameADDI.rrel361
def relSum11_0 : Cert (base vs cs) := Cert.plusRel relZero (input 11) M11FrameADDI.tr14 M11FrameADDI.rrel362
def relSum11_1 : Cert (base vs cs) := Cert.plusRel relSum11_0 (input 409) M11FrameADDI.tr1940 M11FrameADDI.rrel365
def relSum11_2 : Cert (base vs cs) := Cert.plusRel relSum11_1 (input 747) M11FrameADDI.tr1942 M11FrameADDI.rrel368
def relSum11_3 : Cert (base vs cs) := Cert.plusRel relSum11_2 (g10) M11FrameADDI.tr1950 M11FrameADDI.rrel379
def g11 : Cert (base vs cs) := Cert.minRel 11 relSum11_3 M11FrameADDI.tr1948 M11FrameADDI.tr1949 M11FrameADDI.tr1954 (by rfl) M11FrameADDI.rrel388
def relSum12_0 : Cert (base vs cs) := Cert.plusRel relZero (input 12) M11FrameADDI.tr15 M11FrameADDI.rrel389
def relSum12_1 : Cert (base vs cs) := Cert.plusRel relSum12_0 (input 439) M11FrameADDI.tr1955 M11FrameADDI.rrel393
def relSum12_2 : Cert (base vs cs) := Cert.plusRel relSum12_1 (input 790) M11FrameADDI.tr1957 M11FrameADDI.rrel396
def relSum12_3 : Cert (base vs cs) := Cert.plusRel relSum12_2 (g11) M11FrameADDI.tr1968 M11FrameADDI.rrel409
def g12 : Cert (base vs cs) := Cert.minRel 12 relSum12_3 M11FrameADDI.tr1962 M11FrameADDI.tr1967 M11FrameADDI.tr1973 (by rfl) M11FrameADDI.rrel421
def relSum13_0 : Cert (base vs cs) := Cert.plusRel relZero (input 13) M11FrameADDI.tr16 M11FrameADDI.rrel422
def relSum13_1 : Cert (base vs cs) := Cert.plusRel relSum13_0 (input 422) M11FrameADDI.tr1974 M11FrameADDI.rrel425
def relSum13_2 : Cert (base vs cs) := Cert.plusRel relSum13_1 (input 423) M11FrameADDI.tr1978 M11FrameADDI.rrel432
def relSum13_3 : Cert (base vs cs) := Cert.plusRel relSum13_2 (input 748) M11FrameADDI.tr1979 M11FrameADDI.rrel437
def relSum13_4 : Cert (base vs cs) := Cert.plusRel relSum13_3 (input 764) M11FrameADDI.tr1982 M11FrameADDI.rrel441
def relSum13_5 : Cert (base vs cs) := Cert.plusRel relSum13_4 (input 766) M11FrameADDI.tr1985 M11FrameADDI.rrel445
def relSum13_6 : Cert (base vs cs) := Cert.plusRel relSum13_5 (g12) M11FrameADDI.tr1997 M11FrameADDI.rrel464
def g13 : Cert (base vs cs) := Cert.minRel 13 relSum13_6 M11FrameADDI.tr1993 M11FrameADDI.tr1996 M11FrameADDI.tr2000 (by rfl) M11FrameADDI.rrel476
def relSum14_0 : Cert (base vs cs) := Cert.plusRel relZero (input 14) M11FrameADDI.tr17 M11FrameADDI.rrel477
def relSum14_1 : Cert (base vs cs) := Cert.plusRel relSum14_0 (input 417) M11FrameADDI.tr2001 M11FrameADDI.rrel480
def relSum14_2 : Cert (base vs cs) := Cert.plusRel relSum14_1 (input 430) M11FrameADDI.tr2004 M11FrameADDI.rrel485
def relSum14_3 : Cert (base vs cs) := Cert.plusRel relSum14_2 (input 431) M11FrameADDI.tr2006 M11FrameADDI.rrel491
def relSum14_4 : Cert (base vs cs) := Cert.plusRel relSum14_3 (input 757) M11FrameADDI.tr2008 M11FrameADDI.rrel496
def relSum14_5 : Cert (base vs cs) := Cert.plusRel relSum14_4 (input 775) M11FrameADDI.tr2011 M11FrameADDI.rrel500
def g14 : Cert (base vs cs) := Cert.minRel 14 relSum14_5 M11FrameADDI.tr2005 M11FrameADDI.tr2010 M11FrameADDI.tr2013 (by rfl) M11FrameADDI.rrel505
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum15_0 : Cert (base vs cs) := Cert.plusRel relZero (input 15) M11FrameADDI.tr18 M11FrameADDI.rrel506
def relSum15_1 : Cert (base vs cs) := Cert.plusRel relSum15_0 (input 459) M11FrameADDI.tr2014 M11FrameADDI.rrel509
def relSum15_2 : Cert (base vs cs) := Cert.plusRel relSum15_1 (input 468) M11FrameADDI.tr2017 M11FrameADDI.rrel514
def relSum15_3 : Cert (base vs cs) := Cert.plusRel relSum15_2 (input 469) M11FrameADDI.tr2019 M11FrameADDI.rrel520
def relSum15_4 : Cert (base vs cs) := Cert.plusRel relSum15_3 (input 816) M11FrameADDI.tr2021 M11FrameADDI.rrel525
def relSum15_5 : Cert (base vs cs) := Cert.plusRel relSum15_4 (input 828) M11FrameADDI.tr2024 M11FrameADDI.rrel529
def g15 : Cert (base vs cs) := Cert.minRel 15 relSum15_5 M11FrameADDI.tr2018 M11FrameADDI.tr2023 M11FrameADDI.tr2026 (by rfl) M11FrameADDI.rrel534
def relSum16_0 : Cert (base vs cs) := Cert.plusRel relZero (input 16) M11FrameADDI.tr19 M11FrameADDI.rrel535
def relSum16_1 : Cert (base vs cs) := Cert.plusRel relSum16_0 (input 462) M11FrameADDI.tr2027 M11FrameADDI.rrel538
def relSum16_2 : Cert (base vs cs) := Cert.plusRel relSum16_1 (input 472) M11FrameADDI.tr2031 M11FrameADDI.rrel547
def relSum16_3 : Cert (base vs cs) := Cert.plusRel relSum16_2 (input 473) M11FrameADDI.tr2034 M11FrameADDI.rrel553
def relSum16_4 : Cert (base vs cs) := Cert.plusRel relSum16_3 (input 820) M11FrameADDI.tr2036 M11FrameADDI.rrel557
def relSum16_5 : Cert (base vs cs) := Cert.plusRel relSum16_4 (input 832) M11FrameADDI.tr2039 M11FrameADDI.rrel561
def g16 : Cert (base vs cs) := Cert.minRel 16 relSum16_5 M11FrameADDI.tr2033 M11FrameADDI.tr2038 M11FrameADDI.tr2041 (by rfl) M11FrameADDI.rrel566
def relSum17_0 : Cert (base vs cs) := Cert.plusRel relZero (input 17) M11FrameADDI.tr20 M11FrameADDI.rrel567
def relSum17_1 : Cert (base vs cs) := Cert.plusRel relSum17_0 (input 517) M11FrameADDI.tr2042 M11FrameADDI.rrel570
def relSum17_2 : Cert (base vs cs) := Cert.plusRel relSum17_1 (input 533) M11FrameADDI.tr2045 M11FrameADDI.rrel575
def relSum17_3 : Cert (base vs cs) := Cert.plusRel relSum17_2 (input 534) M11FrameADDI.tr2047 M11FrameADDI.rrel581
def relSum17_4 : Cert (base vs cs) := Cert.plusRel relSum17_3 (input 899) M11FrameADDI.tr2049 M11FrameADDI.rrel586
def relSum17_5 : Cert (base vs cs) := Cert.plusRel relSum17_4 (input 922) M11FrameADDI.tr2052 M11FrameADDI.rrel590
def g17 : Cert (base vs cs) := Cert.minRel 17 relSum17_5 M11FrameADDI.tr2046 M11FrameADDI.tr2051 M11FrameADDI.tr2054 (by rfl) M11FrameADDI.rrel595
def relSum18_0 : Cert (base vs cs) := Cert.plusRel relZero (input 18) M11FrameADDI.tr21 M11FrameADDI.rrel596
def relSum18_1 : Cert (base vs cs) := Cert.plusRel relSum18_0 (input 532) M11FrameADDI.tr2055 M11FrameADDI.rrel599
def relSum18_2 : Cert (base vs cs) := Cert.plusRel relSum18_1 (input 555) M11FrameADDI.tr2059 M11FrameADDI.rrel608
def relSum18_3 : Cert (base vs cs) := Cert.plusRel relSum18_2 (input 556) M11FrameADDI.tr2062 M11FrameADDI.rrel614
def relSum18_4 : Cert (base vs cs) := Cert.plusRel relSum18_3 (input 921) M11FrameADDI.tr2064 M11FrameADDI.rrel618
def relSum18_5 : Cert (base vs cs) := Cert.plusRel relSum18_4 (input 944) M11FrameADDI.tr2067 M11FrameADDI.rrel622
def g18 : Cert (base vs cs) := Cert.minRel 18 relSum18_5 M11FrameADDI.tr2061 M11FrameADDI.tr2066 M11FrameADDI.tr2069 (by rfl) M11FrameADDI.rrel627
def relSum19_0 : Cert (base vs cs) := Cert.plusRel relZero (input 19) M11FrameADDI.tr22 M11FrameADDI.rrel628
def relSum19_1 : Cert (base vs cs) := Cert.plusRel relSum19_0 (input 282) M11FrameADDI.tr2070 M11FrameADDI.rrel632
def relSum19_2 : Cert (base vs cs) := Cert.plusRel relSum19_1 (input 559) M11FrameADDI.tr2072 M11FrameADDI.rrel635
def relSum19_3 : Cert (base vs cs) := Cert.plusRel relSum19_2 (g0) M11FrameADDI.tr2080 M11FrameADDI.rrel647
def g19 : Cert (base vs cs) := Cert.minRel 19 relSum19_3 M11FrameADDI.tr2076 M11FrameADDI.tr2079 M11FrameADDI.tr2085 (by rfl) M11FrameADDI.rrel656
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum20_0 : Cert (base vs cs) := Cert.plusRel relZero (input 20) M11FrameADDI.tr23 M11FrameADDI.rrel657
def relSum20_1 : Cert (base vs cs) := Cert.plusRel relSum20_0 (input 298) M11FrameADDI.tr2086 M11FrameADDI.rrel660
def relSum20_2 : Cert (base vs cs) := Cert.plusRel relSum20_1 (input 592) M11FrameADDI.tr2088 M11FrameADDI.rrel663
def relSum20_3 : Cert (base vs cs) := Cert.plusRel relSum20_2 (g1) M11FrameADDI.tr2096 M11FrameADDI.rrel675
def g20 : Cert (base vs cs) := Cert.minRel 20 relSum20_3 M11FrameADDI.tr2092 M11FrameADDI.tr2095 M11FrameADDI.tr2101 (by rfl) M11FrameADDI.rrel683
def relSum21_0 : Cert (base vs cs) := Cert.plusRel relZero (input 21) M11FrameADDI.tr24 M11FrameADDI.rrel684
def relSum21_1 : Cert (base vs cs) := Cert.plusRel relSum21_0 (input 400) M11FrameADDI.tr2102 M11FrameADDI.rrel687
def relSum21_2 : Cert (base vs cs) := Cert.plusRel relSum21_1 (input 733) M11FrameADDI.tr2104 M11FrameADDI.rrel690
def relSum21_3 : Cert (base vs cs) := Cert.plusRel relSum21_2 (g14) M11FrameADDI.tr2111 M11FrameADDI.rrel702
def g21 : Cert (base vs cs) := Cert.minRel 21 relSum21_3 M11FrameADDI.tr2108 M11FrameADDI.tr2110 M11FrameADDI.tr2115 (by rfl) M11FrameADDI.rrel713
def relSum22_0 : Cert (base vs cs) := Cert.plusRel relZero (input 22) M11FrameADDI.tr25 M11FrameADDI.rrel714
def relSum22_1 : Cert (base vs cs) := Cert.plusRel relSum22_0 (input 448) M11FrameADDI.tr2116 M11FrameADDI.rrel718
def relSum22_2 : Cert (base vs cs) := Cert.plusRel relSum22_1 (input 802) M11FrameADDI.tr2118 M11FrameADDI.rrel721
def relSum22_3 : Cert (base vs cs) := Cert.plusRel relSum22_2 (g15) M11FrameADDI.tr2125 M11FrameADDI.rrel733
def g22 : Cert (base vs cs) := Cert.minRel 22 relSum22_3 M11FrameADDI.tr2122 M11FrameADDI.tr2124 M11FrameADDI.tr2129 (by rfl) M11FrameADDI.rrel743
def relSum23_0 : Cert (base vs cs) := Cert.plusRel relZero (input 23) M11FrameADDI.tr26 M11FrameADDI.rrel744
def relSum23_1 : Cert (base vs cs) := Cert.plusRel relSum23_0 (input 453) M11FrameADDI.tr2130 M11FrameADDI.rrel747
def relSum23_2 : Cert (base vs cs) := Cert.plusRel relSum23_1 (input 809) M11FrameADDI.tr2132 M11FrameADDI.rrel750
def relSum23_3 : Cert (base vs cs) := Cert.plusRel relSum23_2 (g16) M11FrameADDI.tr2140 M11FrameADDI.rrel762
def g23 : Cert (base vs cs) := Cert.minRel 23 relSum23_3 M11FrameADDI.tr2136 M11FrameADDI.tr2139 M11FrameADDI.tr2145 (by rfl) M11FrameADDI.rrel770
def relSum24_0 : Cert (base vs cs) := Cert.plusRel relZero (input 24) M11FrameADDI.tr27 M11FrameADDI.rrel771
def relSum24_1 : Cert (base vs cs) := Cert.plusRel relSum24_0 (input 493) M11FrameADDI.tr2146 M11FrameADDI.rrel774
def relSum24_2 : Cert (base vs cs) := Cert.plusRel relSum24_1 (input 861) M11FrameADDI.tr2148 M11FrameADDI.rrel777
def relSum24_3 : Cert (base vs cs) := Cert.plusRel relSum24_2 (g17) M11FrameADDI.tr2156 M11FrameADDI.rrel789
def g24 : Cert (base vs cs) := Cert.minRel 24 relSum24_3 M11FrameADDI.tr2152 M11FrameADDI.tr2155 M11FrameADDI.tr2161 (by rfl) M11FrameADDI.rrel797
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum25_0 : Cert (base vs cs) := Cert.plusRel relZero (input 25) M11FrameADDI.tr28 M11FrameADDI.rrel798
def relSum25_1 : Cert (base vs cs) := Cert.plusRel relSum25_0 (input 516) M11FrameADDI.tr2162 M11FrameADDI.rrel801
def relSum25_2 : Cert (base vs cs) := Cert.plusRel relSum25_1 (input 898) M11FrameADDI.tr2164 M11FrameADDI.rrel804
def relSum25_3 : Cert (base vs cs) := Cert.plusRel relSum25_2 (g18) M11FrameADDI.tr2172 M11FrameADDI.rrel816
def g25 : Cert (base vs cs) := Cert.minRel 25 relSum25_3 M11FrameADDI.tr2168 M11FrameADDI.tr2171 M11FrameADDI.tr2177 (by rfl) M11FrameADDI.rrel824
def relSum26_0 : Cert (base vs cs) := Cert.plusRel relZero (input 26) M11FrameADDI.tr29 M11FrameADDI.rrel825
def relSum26_1 : Cert (base vs cs) := Cert.plusRel relSum26_0 (input 406) M11FrameADDI.tr2178 M11FrameADDI.rrel829
def relSum26_2 : Cert (base vs cs) := Cert.plusRel relSum26_1 (input 719) M11FrameADDI.tr2180 M11FrameADDI.rrel832
def relSum26_3 : Cert (base vs cs) := Cert.plusRel relSum26_2 (g7) M11FrameADDI.tr2197 M11FrameADDI.rrel858
def g26 : Cert (base vs cs) := Cert.minRel 26 relSum26_3 M11FrameADDI.tr2189 M11FrameADDI.tr2196 M11FrameADDI.tr2200 (by rfl) M11FrameADDI.rrel878
def relSum27_0 : Cert (base vs cs) := Cert.plusRel relZero (input 27) M11FrameADDI.tr30 M11FrameADDI.rrel879
def relSum27_1 : Cert (base vs cs) := Cert.plusRel relSum27_0 (input 408) M11FrameADDI.tr2201 M11FrameADDI.rrel883
def relSum27_2 : Cert (base vs cs) := Cert.plusRel relSum27_1 (input 745) M11FrameADDI.tr2203 M11FrameADDI.rrel886
def relSum27_3 : Cert (base vs cs) := Cert.plusRel relSum27_2 (g13) M11FrameADDI.tr2219 M11FrameADDI.rrel907
def g27 : Cert (base vs cs) := Cert.minRel 27 relSum27_3 M11FrameADDI.tr2210 M11FrameADDI.tr2218 M11FrameADDI.tr2224 (by rfl) M11FrameADDI.rrel925
def relSum28_0 : Cert (base vs cs) := Cert.plusRel relZero (input 28) M11FrameADDI.tr31 M11FrameADDI.rrel926
def relSum28_1 : Cert (base vs cs) := Cert.plusRel relSum28_0 (input 317) M11FrameADDI.tr2225 M11FrameADDI.rrel930
def relSum28_2 : Cert (base vs cs) := Cert.plusRel relSum28_1 (input 596) M11FrameADDI.tr2227 M11FrameADDI.rrel933
def relSum28_3 : Cert (base vs cs) := Cert.plusRel relSum28_2 (g19) M11FrameADDI.tr2237 M11FrameADDI.rrel950
def g28 : Cert (base vs cs) := Cert.minRel 28 relSum28_3 M11FrameADDI.tr2234 M11FrameADDI.tr2236 M11FrameADDI.tr2248 (by rfl) M11FrameADDI.rrel972
def relSum29_0 : Cert (base vs cs) := Cert.plusRel relZero (input 29) M11FrameADDI.tr32 M11FrameADDI.rrel973
def relSum29_1 : Cert (base vs cs) := Cert.plusRel relSum29_0 (input 340) M11FrameADDI.tr2249 M11FrameADDI.rrel977
def relSum29_2 : Cert (base vs cs) := Cert.plusRel relSum29_1 (input 618) M11FrameADDI.tr2251 M11FrameADDI.rrel980
def relSum29_3 : Cert (base vs cs) := Cert.plusRel relSum29_2 (g20) M11FrameADDI.tr2261 M11FrameADDI.rrel997
def g29 : Cert (base vs cs) := Cert.minRel 29 relSum29_3 M11FrameADDI.tr2258 M11FrameADDI.tr2260 M11FrameADDI.tr2271 (by rfl) M11FrameADDI.rrel1016
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum30_0 : Cert (base vs cs) := Cert.plusRel relZero (input 30) M11FrameADDI.tr33 M11FrameADDI.rrel1017
def relSum30_1 : Cert (base vs cs) := Cert.plusRel relSum30_0 (input 432) M11FrameADDI.tr2272 M11FrameADDI.rrel1020
def relSum30_2 : Cert (base vs cs) := Cert.plusRel relSum30_1 (input 776) M11FrameADDI.tr2274 M11FrameADDI.rrel1023
def relSum30_3 : Cert (base vs cs) := Cert.plusRel relSum30_2 (g21) M11FrameADDI.tr2283 M11FrameADDI.rrel1039
def g30 : Cert (base vs cs) := Cert.minRel 30 relSum30_3 M11FrameADDI.tr2280 M11FrameADDI.tr2282 M11FrameADDI.tr2292 (by rfl) M11FrameADDI.rrel1053
def relSum31_0 : Cert (base vs cs) := Cert.plusRel relZero (input 31) M11FrameADDI.tr34 M11FrameADDI.rrel1054
def relSum31_1 : Cert (base vs cs) := Cert.plusRel relSum31_0 (input 470) M11FrameADDI.tr2293 M11FrameADDI.rrel1057
def relSum31_2 : Cert (base vs cs) := Cert.plusRel relSum31_1 (input 829) M11FrameADDI.tr2295 M11FrameADDI.rrel1060
def relSum31_3 : Cert (base vs cs) := Cert.plusRel relSum31_2 (g22) M11FrameADDI.tr2304 M11FrameADDI.rrel1077
def g31 : Cert (base vs cs) := Cert.minRel 31 relSum31_3 M11FrameADDI.tr2301 M11FrameADDI.tr2303 M11FrameADDI.tr2314 (by rfl) M11FrameADDI.rrel1091
def relSum32_0 : Cert (base vs cs) := Cert.plusRel relZero (input 32) M11FrameADDI.tr35 M11FrameADDI.rrel1092
def relSum32_1 : Cert (base vs cs) := Cert.plusRel relSum32_0 (input 471) M11FrameADDI.tr2315 M11FrameADDI.rrel1094
def relSum32_2 : Cert (base vs cs) := Cert.plusRel relSum32_1 (input 831) M11FrameADDI.tr2317 M11FrameADDI.rrel1097
def relSum32_3 : Cert (base vs cs) := Cert.plusRel relSum32_2 (g23) M11FrameADDI.tr2324 M11FrameADDI.rrel1113
def g32 : Cert (base vs cs) := Cert.minRel 32 relSum32_3 M11FrameADDI.tr2321 M11FrameADDI.tr2323 M11FrameADDI.tr2333 (by rfl) M11FrameADDI.rrel1131
def relSum33_0 : Cert (base vs cs) := Cert.plusRel relZero (input 33) M11FrameADDI.tr36 M11FrameADDI.rrel1132
def relSum33_1 : Cert (base vs cs) := Cert.plusRel relSum33_0 (input 535) M11FrameADDI.tr2334 M11FrameADDI.rrel1136
def relSum33_2 : Cert (base vs cs) := Cert.plusRel relSum33_1 (input 923) M11FrameADDI.tr2336 M11FrameADDI.rrel1139
def relSum33_3 : Cert (base vs cs) := Cert.plusRel relSum33_2 (g24) M11FrameADDI.tr2346 M11FrameADDI.rrel1156
def g33 : Cert (base vs cs) := Cert.minRel 33 relSum33_3 M11FrameADDI.tr2343 M11FrameADDI.tr2345 M11FrameADDI.tr2356 (by rfl) M11FrameADDI.rrel1175
def relSum34_0 : Cert (base vs cs) := Cert.plusRel relZero (input 34) M11FrameADDI.tr37 M11FrameADDI.rrel1176
def relSum34_1 : Cert (base vs cs) := Cert.plusRel relSum34_0 (input 554) M11FrameADDI.tr2357 M11FrameADDI.rrel1179
def relSum34_2 : Cert (base vs cs) := Cert.plusRel relSum34_1 (input 943) M11FrameADDI.tr2359 M11FrameADDI.rrel1182
def relSum34_3 : Cert (base vs cs) := Cert.plusRel relSum34_2 (g25) M11FrameADDI.tr2368 M11FrameADDI.rrel1200
def g34 : Cert (base vs cs) := Cert.minRel 34 relSum34_3 M11FrameADDI.tr2365 M11FrameADDI.tr2367 M11FrameADDI.tr2377 (by rfl) M11FrameADDI.rrel1218
end M11FrameADDR

namespace M11FrameADDR
open M11Geometry M11General M11DecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open M11FrameADD
def relSum35_0 : Cert (base vs cs) := Cert.plusRel relZero (input 35) M11FrameADDI.tr38 M11FrameADDI.rrel1219
def relSum35_1 : Cert (base vs cs) := Cert.plusRel relSum35_0 (input 438) M11FrameADDI.tr2378 M11FrameADDI.rrel1223
def relSum35_2 : Cert (base vs cs) := Cert.plusRel relSum35_1 (input 746) M11FrameADDI.tr2379 M11FrameADDI.rrel1225
def relSum35_3 : Cert (base vs cs) := Cert.plusRel relSum35_2 (input 765) M11FrameADDI.tr2382 M11FrameADDI.rrel1229
def relSum35_4 : Cert (base vs cs) := Cert.plusRel relSum35_3 (g27) M11FrameADDI.tr2396 M11FrameADDI.rrel1247
def g35 : Cert (base vs cs) := Cert.minRel 35 relSum35_4 M11FrameADDI.tr2389 M11FrameADDI.tr2395 M11FrameADDI.tr2405 (by rfl) M11FrameADDI.rrel1266
def relSum36_0 : Cert (base vs cs) := Cert.plusRel relZero (input 36) M11FrameADDI.tr39 M11FrameADDI.rrel1267
def relSum36_1 : Cert (base vs cs) := Cert.plusRel relSum36_0 (input 788) M11FrameADDI.tr2406 M11FrameADDI.rrel1268
def relSum36_2 : Cert (base vs cs) := Cert.plusRel relSum36_1 (g35) M11FrameADDI.tr2408 M11FrameADDI.rrel1283
def g36 : Cert (base vs cs) := Cert.minRel 36 relSum36_2 M11FrameADDI.tr2404 M11FrameADDI.tr2407 M11FrameADDI.tr2412 (by rfl) M11FrameADDI.rrel1296
def relSum37_0 : Cert (base vs cs) := Cert.plusRel relZero (input 37) M11FrameADDI.tr40 M11FrameADDI.rrel1297
def tr20261 : Tree := .node 37 M11FrameADDI.tr0 M11FrameADDI.tr2423
theorem rrel0 : Rel false M11FrameADDI.tr40 M11FrameADDI.tr1203 tr20261 := relBoth false 37 M11FrameADDI.tr0 M11FrameADDI.tr2 M11FrameADDI.tr0 M11FrameADDI.tr1200 M11FrameADDI.tr0 M11FrameADDI.tr2423 M11FrameADDI.rrel0 M11FrameADDI.rrel1332
def relSum37_1 : Cert (base vs cs) := Cert.plusRel relSum37_0 (input 562) tr20261 rrel0
def tr20262 : Tree := .node 37 M11FrameADDI.tr0 M11FrameADDI.tr2426
theorem rrel1 : Rel false tr20261 M11FrameADDI.tr1207 tr20262 := relBoth false 37 M11FrameADDI.tr0 M11FrameADDI.tr2423 M11FrameADDI.tr0 M11FrameADDI.tr1206 M11FrameADDI.tr0 M11FrameADDI.tr2426 M11FrameADDI.rrel0 M11FrameADDI.rrel1336
def relSum37_2 : Cert (base vs cs) := Cert.plusRel relSum37_1 (input 564) tr20262 rrel1
theorem rrel2 : Rel true M11FrameADDI.tr2 M11FrameADDI.tr0 M11FrameADDI.tr0 := relLeaf true 1 0
theorem rrel3 : Rel true M11FrameADDI.tr2425 M11FrameADDI.tr0 M11FrameADDI.tr0 := relLeftSame true 175 M11FrameADDI.tr2 M11FrameADDI.tr1 M11FrameADDI.tr0 M11FrameADDI.tr0 rrel2 M11FrameADDI.rrel13480
theorem rrel4 : Rel true M11FrameADDI.tr0 M11FrameADDI.tr2426 M11FrameADDI.tr0 := relComm true M11FrameADDI.tr2426 M11FrameADDI.tr0 M11FrameADDI.tr0 (relLeftSame true 172 M11FrameADDI.tr2425 M11FrameADDI.tr1 M11FrameADDI.tr0 M11FrameADDI.tr0 rrel3 M11FrameADDI.rrel13480)
def g37 : Cert (base vs cs) := Cert.minRel 37 relSum37_2 M11FrameADDI.tr0 M11FrameADDI.tr2426 M11FrameADDI.tr0 (by rfl) rrel4
def relSum38_0 : Cert (base vs cs) := Cert.plusRel relZero (input 38) M11FrameADDI.tr41 M11FrameADDI.rrel1350
def relSum38_1 : Cert (base vs cs) := Cert.plusRel relSum38_0 (input 320) M11FrameADDI.tr2437 M11FrameADDI.rrel1354
def relSum38_2 : Cert (base vs cs) := Cert.plusRel relSum38_1 (input 321) M11FrameADDI.tr2441 M11FrameADDI.rrel1362
def relSum38_3 : Cert (base vs cs) := Cert.plusRel relSum38_2 (input 322) M11FrameADDI.tr2446 M11FrameADDI.rrel1376
def relSum38_4 : Cert (base vs cs) := Cert.plusRel relSum38_3 (input 625) M11FrameADDI.tr2448 M11FrameADDI.rrel1384
def relSum38_5 : Cert (base vs cs) := Cert.plusRel relSum38_4 (input 626) M11FrameADDI.tr2451 M11FrameADDI.rrel1388
def g38 : Cert (base vs cs) := Cert.minRel 38 relSum38_5 M11FrameADDI.tr2445 M11FrameADDI.tr2450 M11FrameADDI.tr2460 (by rfl) M11FrameADDI.rrel1400
def relSum39_0 : Cert (base vs cs) := Cert.plusRel relZero (input 39) M11FrameADDI.tr42 M11FrameADDI.rrel1401
def relSum39_1 : Cert (base vs cs) := Cert.plusRel relSum39_0 (input 283) M11FrameADDI.tr2461 M11FrameADDI.rrel1405
def relSum39_2 : Cert (base vs cs) := Cert.plusRel relSum39_1 (input 284) M11FrameADDI.tr2465 M11FrameADDI.rrel1413
def relSum39_3 : Cert (base vs cs) := Cert.plusRel relSum39_2 (input 285) M11FrameADDI.tr2470 M11FrameADDI.rrel1429
def relSum39_4 : Cert (base vs cs) := Cert.plusRel relSum39_3 (input 567) M11FrameADDI.tr2472 M11FrameADDI.rrel1437
def relSum39_5 : Cert (base vs cs) := Cert.plusRel relSum39_4 (input 569) M11FrameADDI.tr2475 M11FrameADDI.rrel1441
def g39 : Cert (base vs cs) := Cert.minRel 39 relSum39_5 M11FrameADDI.tr2469 M11FrameADDI.tr2474 M11FrameADDI.tr2484 (by rfl) M11FrameADDI.rrel1453
end M11FrameADDR
