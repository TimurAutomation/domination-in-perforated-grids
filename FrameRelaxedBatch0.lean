module

public import FrameADDRBase
public import DecisionElimRel
public import FrameRelI60

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relZero : Cert (base vs cs) := Cert.zero _
def relSum0_0 : Cert (base vs cs) := Cert.plusRel relZero (input 0) PerforatedGridProofFrameADDI.tr3 PerforatedGridProofFrameADDI.rrel2
def relSum0_1 : Cert (base vs cs) := Cert.plusRel relSum0_0 (input 280) PerforatedGridProofFrameADDI.tr1769 PerforatedGridProofFrameADDI.rrel6
def relSum0_2 : Cert (base vs cs) := Cert.plusRel relSum0_1 (input 281) PerforatedGridProofFrameADDI.tr1772 PerforatedGridProofFrameADDI.rrel13
def relSum0_3 : Cert (base vs cs) := Cert.plusRel relSum0_2 (input 301) PerforatedGridProofFrameADDI.tr1774 PerforatedGridProofFrameADDI.rrel20
def relSum0_4 : Cert (base vs cs) := Cert.plusRel relSum0_3 (input 557) PerforatedGridProofFrameADDI.tr1776 PerforatedGridProofFrameADDI.rrel27
def relSum0_5 : Cert (base vs cs) := Cert.plusRel relSum0_4 (input 558) PerforatedGridProofFrameADDI.tr1779 PerforatedGridProofFrameADDI.rrel31
def g0 : Cert (base vs cs) := Cert.minRel 0 relSum0_5 PerforatedGridProofFrameADDI.tr1773 PerforatedGridProofFrameADDI.tr1778 PerforatedGridProofFrameADDI.tr1781 (by rfl) PerforatedGridProofFrameADDI.rrel39
def relSum1_0 : Cert (base vs cs) := Cert.plusRel relZero (input 1) PerforatedGridProofFrameADDI.tr4 PerforatedGridProofFrameADDI.rrel40
def relSum1_1 : Cert (base vs cs) := Cert.plusRel relSum1_0 (input 299) PerforatedGridProofFrameADDI.tr1782 PerforatedGridProofFrameADDI.rrel43
def relSum1_2 : Cert (base vs cs) := Cert.plusRel relSum1_1 (input 300) PerforatedGridProofFrameADDI.tr1785 PerforatedGridProofFrameADDI.rrel48
def relSum1_3 : Cert (base vs cs) := Cert.plusRel relSum1_2 (input 316) PerforatedGridProofFrameADDI.tr1787 PerforatedGridProofFrameADDI.rrel54
def relSum1_4 : Cert (base vs cs) := Cert.plusRel relSum1_3 (input 594) PerforatedGridProofFrameADDI.tr1789 PerforatedGridProofFrameADDI.rrel59
def relSum1_5 : Cert (base vs cs) := Cert.plusRel relSum1_4 (input 595) PerforatedGridProofFrameADDI.tr1792 PerforatedGridProofFrameADDI.rrel63
def g1 : Cert (base vs cs) := Cert.minRel 1 relSum1_5 PerforatedGridProofFrameADDI.tr1786 PerforatedGridProofFrameADDI.tr1791 PerforatedGridProofFrameADDI.tr1794 (by rfl) PerforatedGridProofFrameADDI.rrel68
def relSum2_0 : Cert (base vs cs) := Cert.plusRel relZero (input 2) PerforatedGridProofFrameADDI.tr5 PerforatedGridProofFrameADDI.rrel69
def relSum2_1 : Cert (base vs cs) := Cert.plusRel relSum2_0 (input 371) PerforatedGridProofFrameADDI.tr1795 PerforatedGridProofFrameADDI.rrel72
def relSum2_2 : Cert (base vs cs) := Cert.plusRel relSum2_1 (input 372) PerforatedGridProofFrameADDI.tr1798 PerforatedGridProofFrameADDI.rrel77
def relSum2_3 : Cert (base vs cs) := Cert.plusRel relSum2_2 (input 381) PerforatedGridProofFrameADDI.tr1800 PerforatedGridProofFrameADDI.rrel86
def relSum2_4 : Cert (base vs cs) := Cert.plusRel relSum2_3 (input 692) PerforatedGridProofFrameADDI.tr1802 PerforatedGridProofFrameADDI.rrel91
def relSum2_5 : Cert (base vs cs) := Cert.plusRel relSum2_4 (input 693) PerforatedGridProofFrameADDI.tr1805 PerforatedGridProofFrameADDI.rrel95
def g2 : Cert (base vs cs) := Cert.minRel 2 relSum2_5 PerforatedGridProofFrameADDI.tr1799 PerforatedGridProofFrameADDI.tr1804 PerforatedGridProofFrameADDI.tr1808 (by rfl) PerforatedGridProofFrameADDI.rrel102
def relSum3_0 : Cert (base vs cs) := Cert.plusRel relZero (input 3) PerforatedGridProofFrameADDI.tr6 PerforatedGridProofFrameADDI.rrel103
def relSum3_1 : Cert (base vs cs) := Cert.plusRel relSum3_0 (input 373) PerforatedGridProofFrameADDI.tr1809 PerforatedGridProofFrameADDI.rrel106
def relSum3_2 : Cert (base vs cs) := Cert.plusRel relSum3_1 (input 694) PerforatedGridProofFrameADDI.tr1811 PerforatedGridProofFrameADDI.rrel109
def relSum3_3 : Cert (base vs cs) := Cert.plusRel relSum3_2 (g2) PerforatedGridProofFrameADDI.tr1818 PerforatedGridProofFrameADDI.rrel118
def g3 : Cert (base vs cs) := Cert.minRel 3 relSum3_3 PerforatedGridProofFrameADDI.tr1814 PerforatedGridProofFrameADDI.tr1817 PerforatedGridProofFrameADDI.tr1821 (by rfl) PerforatedGridProofFrameADDI.rrel125
def relSum4_0 : Cert (base vs cs) := Cert.plusRel relZero (input 4) PerforatedGridProofFrameADDI.tr7 PerforatedGridProofFrameADDI.rrel126
def relSum4_1 : Cert (base vs cs) := Cert.plusRel relSum4_0 (input 382) PerforatedGridProofFrameADDI.tr1822 PerforatedGridProofFrameADDI.rrel129
def relSum4_2 : Cert (base vs cs) := Cert.plusRel relSum4_1 (input 695) PerforatedGridProofFrameADDI.tr1824 PerforatedGridProofFrameADDI.rrel132
def relSum4_3 : Cert (base vs cs) := Cert.plusRel relSum4_2 (g3) PerforatedGridProofFrameADDI.tr1833 PerforatedGridProofFrameADDI.rrel144
def g4 : Cert (base vs cs) := Cert.minRel 4 relSum4_3 PerforatedGridProofFrameADDI.tr1829 PerforatedGridProofFrameADDI.tr1832 PerforatedGridProofFrameADDI.tr1837 (by rfl) PerforatedGridProofFrameADDI.rrel152
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum5_0 : Cert (base vs cs) := Cert.plusRel relZero (input 5) PerforatedGridProofFrameADDI.tr8 PerforatedGridProofFrameADDI.rrel153
def relSum5_1 : Cert (base vs cs) := Cert.plusRel relSum5_0 (input 391) PerforatedGridProofFrameADDI.tr1838 PerforatedGridProofFrameADDI.rrel157
def relSum5_2 : Cert (base vs cs) := Cert.plusRel relSum5_1 (input 704) PerforatedGridProofFrameADDI.tr1840 PerforatedGridProofFrameADDI.rrel160
def relSum5_3 : Cert (base vs cs) := Cert.plusRel relSum5_2 (g4) PerforatedGridProofFrameADDI.tr1849 PerforatedGridProofFrameADDI.rrel175
def g5 : Cert (base vs cs) := Cert.minRel 5 relSum5_3 PerforatedGridProofFrameADDI.tr1847 PerforatedGridProofFrameADDI.tr1848 PerforatedGridProofFrameADDI.tr1853 (by rfl) PerforatedGridProofFrameADDI.rrel188
def relSum6_0 : Cert (base vs cs) := Cert.plusRel relZero (input 6) PerforatedGridProofFrameADDI.tr9 PerforatedGridProofFrameADDI.rrel189
def relSum6_1 : Cert (base vs cs) := Cert.plusRel relSum6_0 (input 393) PerforatedGridProofFrameADDI.tr1854 PerforatedGridProofFrameADDI.rrel193
def relSum6_2 : Cert (base vs cs) := Cert.plusRel relSum6_1 (input 705) PerforatedGridProofFrameADDI.tr1856 PerforatedGridProofFrameADDI.rrel196
def relSum6_3 : Cert (base vs cs) := Cert.plusRel relSum6_2 (g5) PerforatedGridProofFrameADDI.tr1868 PerforatedGridProofFrameADDI.rrel212
def g6 : Cert (base vs cs) := Cert.minRel 6 relSum6_3 PerforatedGridProofFrameADDI.tr1861 PerforatedGridProofFrameADDI.tr1867 PerforatedGridProofFrameADDI.tr1872 (by rfl) PerforatedGridProofFrameADDI.rrel225
def relSum7_0 : Cert (base vs cs) := Cert.plusRel relZero (input 7) PerforatedGridProofFrameADDI.tr10 PerforatedGridProofFrameADDI.rrel226
def relSum7_1 : Cert (base vs cs) := Cert.plusRel relSum7_0 (input 392) PerforatedGridProofFrameADDI.tr1873 PerforatedGridProofFrameADDI.rrel230
def relSum7_2 : Cert (base vs cs) := Cert.plusRel relSum7_1 (input 407) PerforatedGridProofFrameADDI.tr1876 PerforatedGridProofFrameADDI.rrel238
def relSum7_3 : Cert (base vs cs) := Cert.plusRel relSum7_2 (input 718) PerforatedGridProofFrameADDI.tr1877 PerforatedGridProofFrameADDI.rrel242
def relSum7_4 : Cert (base vs cs) := Cert.plusRel relSum7_3 (input 720) PerforatedGridProofFrameADDI.tr1879 PerforatedGridProofFrameADDI.rrel245
def relSum7_5 : Cert (base vs cs) := Cert.plusRel relSum7_4 (input 721) PerforatedGridProofFrameADDI.tr1883 PerforatedGridProofFrameADDI.rrel250
def relSum7_6 : Cert (base vs cs) := Cert.plusRel relSum7_5 (g6) PerforatedGridProofFrameADDI.tr1895 PerforatedGridProofFrameADDI.rrel271
def g7 : Cert (base vs cs) := Cert.minRel 7 relSum7_6 PerforatedGridProofFrameADDI.tr1891 PerforatedGridProofFrameADDI.tr1894 PerforatedGridProofFrameADDI.tr1898 (by rfl) PerforatedGridProofFrameADDI.rrel284
def relSum8_0 : Cert (base vs cs) := Cert.plusRel relZero (input 8) PerforatedGridProofFrameADDI.tr11 PerforatedGridProofFrameADDI.rrel285
def relSum8_1 : Cert (base vs cs) := Cert.plusRel relSum8_0 (input 410) PerforatedGridProofFrameADDI.tr1899 PerforatedGridProofFrameADDI.rrel288
def relSum8_2 : Cert (base vs cs) := Cert.plusRel relSum8_1 (input 411) PerforatedGridProofFrameADDI.tr1901 PerforatedGridProofFrameADDI.rrel292
def relSum8_3 : Cert (base vs cs) := Cert.plusRel relSum8_2 (input 424) PerforatedGridProofFrameADDI.tr1904 PerforatedGridProofFrameADDI.rrel298
def relSum8_4 : Cert (base vs cs) := Cert.plusRel relSum8_3 (input 749) PerforatedGridProofFrameADDI.tr1906 PerforatedGridProofFrameADDI.rrel303
def relSum8_5 : Cert (base vs cs) := Cert.plusRel relSum8_4 (input 750) PerforatedGridProofFrameADDI.tr1908 PerforatedGridProofFrameADDI.rrel307
def g8 : Cert (base vs cs) := Cert.minRel 8 relSum8_5 PerforatedGridProofFrameADDI.tr1903 PerforatedGridProofFrameADDI.tr1907 PerforatedGridProofFrameADDI.tr1911 (by rfl) PerforatedGridProofFrameADDI.rrel313
def relSum9_0 : Cert (base vs cs) := Cert.plusRel relZero (input 9) PerforatedGridProofFrameADDI.tr12 PerforatedGridProofFrameADDI.rrel314
def relSum9_1 : Cert (base vs cs) := Cert.plusRel relSum9_0 (input 441) PerforatedGridProofFrameADDI.tr1912 PerforatedGridProofFrameADDI.rrel317
def relSum9_2 : Cert (base vs cs) := Cert.plusRel relSum9_1 (input 767) PerforatedGridProofFrameADDI.tr1914 PerforatedGridProofFrameADDI.rrel320
def relSum9_3 : Cert (base vs cs) := Cert.plusRel relSum9_2 (g8) PerforatedGridProofFrameADDI.tr1921 PerforatedGridProofFrameADDI.rrel331
def g9 : Cert (base vs cs) := Cert.minRel 9 relSum9_3 PerforatedGridProofFrameADDI.tr1917 PerforatedGridProofFrameADDI.tr1920 PerforatedGridProofFrameADDI.tr1924 (by rfl) PerforatedGridProofFrameADDI.rrel337
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum10_0 : Cert (base vs cs) := Cert.plusRel relZero (input 10) PerforatedGridProofFrameADDI.tr13 PerforatedGridProofFrameADDI.rrel338
def relSum10_1 : Cert (base vs cs) := Cert.plusRel relSum10_0 (input 440) PerforatedGridProofFrameADDI.tr1925 PerforatedGridProofFrameADDI.rrel341
def relSum10_2 : Cert (base vs cs) := Cert.plusRel relSum10_1 (input 791) PerforatedGridProofFrameADDI.tr1927 PerforatedGridProofFrameADDI.rrel344
def relSum10_3 : Cert (base vs cs) := Cert.plusRel relSum10_2 (g9) PerforatedGridProofFrameADDI.tr1935 PerforatedGridProofFrameADDI.rrel355
def g10 : Cert (base vs cs) := Cert.minRel 10 relSum10_3 PerforatedGridProofFrameADDI.tr1932 PerforatedGridProofFrameADDI.tr1934 PerforatedGridProofFrameADDI.tr1939 (by rfl) PerforatedGridProofFrameADDI.rrel361
def relSum11_0 : Cert (base vs cs) := Cert.plusRel relZero (input 11) PerforatedGridProofFrameADDI.tr14 PerforatedGridProofFrameADDI.rrel362
def relSum11_1 : Cert (base vs cs) := Cert.plusRel relSum11_0 (input 409) PerforatedGridProofFrameADDI.tr1940 PerforatedGridProofFrameADDI.rrel365
def relSum11_2 : Cert (base vs cs) := Cert.plusRel relSum11_1 (input 747) PerforatedGridProofFrameADDI.tr1942 PerforatedGridProofFrameADDI.rrel368
def relSum11_3 : Cert (base vs cs) := Cert.plusRel relSum11_2 (g10) PerforatedGridProofFrameADDI.tr1950 PerforatedGridProofFrameADDI.rrel379
def g11 : Cert (base vs cs) := Cert.minRel 11 relSum11_3 PerforatedGridProofFrameADDI.tr1948 PerforatedGridProofFrameADDI.tr1949 PerforatedGridProofFrameADDI.tr1954 (by rfl) PerforatedGridProofFrameADDI.rrel388
def relSum12_0 : Cert (base vs cs) := Cert.plusRel relZero (input 12) PerforatedGridProofFrameADDI.tr15 PerforatedGridProofFrameADDI.rrel389
def relSum12_1 : Cert (base vs cs) := Cert.plusRel relSum12_0 (input 439) PerforatedGridProofFrameADDI.tr1955 PerforatedGridProofFrameADDI.rrel393
def relSum12_2 : Cert (base vs cs) := Cert.plusRel relSum12_1 (input 790) PerforatedGridProofFrameADDI.tr1957 PerforatedGridProofFrameADDI.rrel396
def relSum12_3 : Cert (base vs cs) := Cert.plusRel relSum12_2 (g11) PerforatedGridProofFrameADDI.tr1968 PerforatedGridProofFrameADDI.rrel409
def g12 : Cert (base vs cs) := Cert.minRel 12 relSum12_3 PerforatedGridProofFrameADDI.tr1962 PerforatedGridProofFrameADDI.tr1967 PerforatedGridProofFrameADDI.tr1973 (by rfl) PerforatedGridProofFrameADDI.rrel421
def relSum13_0 : Cert (base vs cs) := Cert.plusRel relZero (input 13) PerforatedGridProofFrameADDI.tr16 PerforatedGridProofFrameADDI.rrel422
def relSum13_1 : Cert (base vs cs) := Cert.plusRel relSum13_0 (input 422) PerforatedGridProofFrameADDI.tr1974 PerforatedGridProofFrameADDI.rrel425
def relSum13_2 : Cert (base vs cs) := Cert.plusRel relSum13_1 (input 423) PerforatedGridProofFrameADDI.tr1978 PerforatedGridProofFrameADDI.rrel432
def relSum13_3 : Cert (base vs cs) := Cert.plusRel relSum13_2 (input 748) PerforatedGridProofFrameADDI.tr1979 PerforatedGridProofFrameADDI.rrel437
def relSum13_4 : Cert (base vs cs) := Cert.plusRel relSum13_3 (input 764) PerforatedGridProofFrameADDI.tr1982 PerforatedGridProofFrameADDI.rrel441
def relSum13_5 : Cert (base vs cs) := Cert.plusRel relSum13_4 (input 766) PerforatedGridProofFrameADDI.tr1985 PerforatedGridProofFrameADDI.rrel445
def relSum13_6 : Cert (base vs cs) := Cert.plusRel relSum13_5 (g12) PerforatedGridProofFrameADDI.tr1997 PerforatedGridProofFrameADDI.rrel464
def g13 : Cert (base vs cs) := Cert.minRel 13 relSum13_6 PerforatedGridProofFrameADDI.tr1993 PerforatedGridProofFrameADDI.tr1996 PerforatedGridProofFrameADDI.tr2000 (by rfl) PerforatedGridProofFrameADDI.rrel476
def relSum14_0 : Cert (base vs cs) := Cert.plusRel relZero (input 14) PerforatedGridProofFrameADDI.tr17 PerforatedGridProofFrameADDI.rrel477
def relSum14_1 : Cert (base vs cs) := Cert.plusRel relSum14_0 (input 417) PerforatedGridProofFrameADDI.tr2001 PerforatedGridProofFrameADDI.rrel480
def relSum14_2 : Cert (base vs cs) := Cert.plusRel relSum14_1 (input 430) PerforatedGridProofFrameADDI.tr2004 PerforatedGridProofFrameADDI.rrel485
def relSum14_3 : Cert (base vs cs) := Cert.plusRel relSum14_2 (input 431) PerforatedGridProofFrameADDI.tr2006 PerforatedGridProofFrameADDI.rrel491
def relSum14_4 : Cert (base vs cs) := Cert.plusRel relSum14_3 (input 757) PerforatedGridProofFrameADDI.tr2008 PerforatedGridProofFrameADDI.rrel496
def relSum14_5 : Cert (base vs cs) := Cert.plusRel relSum14_4 (input 775) PerforatedGridProofFrameADDI.tr2011 PerforatedGridProofFrameADDI.rrel500
def g14 : Cert (base vs cs) := Cert.minRel 14 relSum14_5 PerforatedGridProofFrameADDI.tr2005 PerforatedGridProofFrameADDI.tr2010 PerforatedGridProofFrameADDI.tr2013 (by rfl) PerforatedGridProofFrameADDI.rrel505
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum15_0 : Cert (base vs cs) := Cert.plusRel relZero (input 15) PerforatedGridProofFrameADDI.tr18 PerforatedGridProofFrameADDI.rrel506
def relSum15_1 : Cert (base vs cs) := Cert.plusRel relSum15_0 (input 459) PerforatedGridProofFrameADDI.tr2014 PerforatedGridProofFrameADDI.rrel509
def relSum15_2 : Cert (base vs cs) := Cert.plusRel relSum15_1 (input 468) PerforatedGridProofFrameADDI.tr2017 PerforatedGridProofFrameADDI.rrel514
def relSum15_3 : Cert (base vs cs) := Cert.plusRel relSum15_2 (input 469) PerforatedGridProofFrameADDI.tr2019 PerforatedGridProofFrameADDI.rrel520
def relSum15_4 : Cert (base vs cs) := Cert.plusRel relSum15_3 (input 816) PerforatedGridProofFrameADDI.tr2021 PerforatedGridProofFrameADDI.rrel525
def relSum15_5 : Cert (base vs cs) := Cert.plusRel relSum15_4 (input 828) PerforatedGridProofFrameADDI.tr2024 PerforatedGridProofFrameADDI.rrel529
def g15 : Cert (base vs cs) := Cert.minRel 15 relSum15_5 PerforatedGridProofFrameADDI.tr2018 PerforatedGridProofFrameADDI.tr2023 PerforatedGridProofFrameADDI.tr2026 (by rfl) PerforatedGridProofFrameADDI.rrel534
def relSum16_0 : Cert (base vs cs) := Cert.plusRel relZero (input 16) PerforatedGridProofFrameADDI.tr19 PerforatedGridProofFrameADDI.rrel535
def relSum16_1 : Cert (base vs cs) := Cert.plusRel relSum16_0 (input 462) PerforatedGridProofFrameADDI.tr2027 PerforatedGridProofFrameADDI.rrel538
def relSum16_2 : Cert (base vs cs) := Cert.plusRel relSum16_1 (input 472) PerforatedGridProofFrameADDI.tr2031 PerforatedGridProofFrameADDI.rrel547
def relSum16_3 : Cert (base vs cs) := Cert.plusRel relSum16_2 (input 473) PerforatedGridProofFrameADDI.tr2034 PerforatedGridProofFrameADDI.rrel553
def relSum16_4 : Cert (base vs cs) := Cert.plusRel relSum16_3 (input 820) PerforatedGridProofFrameADDI.tr2036 PerforatedGridProofFrameADDI.rrel557
def relSum16_5 : Cert (base vs cs) := Cert.plusRel relSum16_4 (input 832) PerforatedGridProofFrameADDI.tr2039 PerforatedGridProofFrameADDI.rrel561
def g16 : Cert (base vs cs) := Cert.minRel 16 relSum16_5 PerforatedGridProofFrameADDI.tr2033 PerforatedGridProofFrameADDI.tr2038 PerforatedGridProofFrameADDI.tr2041 (by rfl) PerforatedGridProofFrameADDI.rrel566
def relSum17_0 : Cert (base vs cs) := Cert.plusRel relZero (input 17) PerforatedGridProofFrameADDI.tr20 PerforatedGridProofFrameADDI.rrel567
def relSum17_1 : Cert (base vs cs) := Cert.plusRel relSum17_0 (input 517) PerforatedGridProofFrameADDI.tr2042 PerforatedGridProofFrameADDI.rrel570
def relSum17_2 : Cert (base vs cs) := Cert.plusRel relSum17_1 (input 533) PerforatedGridProofFrameADDI.tr2045 PerforatedGridProofFrameADDI.rrel575
def relSum17_3 : Cert (base vs cs) := Cert.plusRel relSum17_2 (input 534) PerforatedGridProofFrameADDI.tr2047 PerforatedGridProofFrameADDI.rrel581
def relSum17_4 : Cert (base vs cs) := Cert.plusRel relSum17_3 (input 899) PerforatedGridProofFrameADDI.tr2049 PerforatedGridProofFrameADDI.rrel586
def relSum17_5 : Cert (base vs cs) := Cert.plusRel relSum17_4 (input 922) PerforatedGridProofFrameADDI.tr2052 PerforatedGridProofFrameADDI.rrel590
def g17 : Cert (base vs cs) := Cert.minRel 17 relSum17_5 PerforatedGridProofFrameADDI.tr2046 PerforatedGridProofFrameADDI.tr2051 PerforatedGridProofFrameADDI.tr2054 (by rfl) PerforatedGridProofFrameADDI.rrel595
def relSum18_0 : Cert (base vs cs) := Cert.plusRel relZero (input 18) PerforatedGridProofFrameADDI.tr21 PerforatedGridProofFrameADDI.rrel596
def relSum18_1 : Cert (base vs cs) := Cert.plusRel relSum18_0 (input 532) PerforatedGridProofFrameADDI.tr2055 PerforatedGridProofFrameADDI.rrel599
def relSum18_2 : Cert (base vs cs) := Cert.plusRel relSum18_1 (input 555) PerforatedGridProofFrameADDI.tr2059 PerforatedGridProofFrameADDI.rrel608
def relSum18_3 : Cert (base vs cs) := Cert.plusRel relSum18_2 (input 556) PerforatedGridProofFrameADDI.tr2062 PerforatedGridProofFrameADDI.rrel614
def relSum18_4 : Cert (base vs cs) := Cert.plusRel relSum18_3 (input 921) PerforatedGridProofFrameADDI.tr2064 PerforatedGridProofFrameADDI.rrel618
def relSum18_5 : Cert (base vs cs) := Cert.plusRel relSum18_4 (input 944) PerforatedGridProofFrameADDI.tr2067 PerforatedGridProofFrameADDI.rrel622
def g18 : Cert (base vs cs) := Cert.minRel 18 relSum18_5 PerforatedGridProofFrameADDI.tr2061 PerforatedGridProofFrameADDI.tr2066 PerforatedGridProofFrameADDI.tr2069 (by rfl) PerforatedGridProofFrameADDI.rrel627
def relSum19_0 : Cert (base vs cs) := Cert.plusRel relZero (input 19) PerforatedGridProofFrameADDI.tr22 PerforatedGridProofFrameADDI.rrel628
def relSum19_1 : Cert (base vs cs) := Cert.plusRel relSum19_0 (input 282) PerforatedGridProofFrameADDI.tr2070 PerforatedGridProofFrameADDI.rrel632
def relSum19_2 : Cert (base vs cs) := Cert.plusRel relSum19_1 (input 559) PerforatedGridProofFrameADDI.tr2072 PerforatedGridProofFrameADDI.rrel635
def relSum19_3 : Cert (base vs cs) := Cert.plusRel relSum19_2 (g0) PerforatedGridProofFrameADDI.tr2080 PerforatedGridProofFrameADDI.rrel647
def g19 : Cert (base vs cs) := Cert.minRel 19 relSum19_3 PerforatedGridProofFrameADDI.tr2076 PerforatedGridProofFrameADDI.tr2079 PerforatedGridProofFrameADDI.tr2085 (by rfl) PerforatedGridProofFrameADDI.rrel656
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum20_0 : Cert (base vs cs) := Cert.plusRel relZero (input 20) PerforatedGridProofFrameADDI.tr23 PerforatedGridProofFrameADDI.rrel657
def relSum20_1 : Cert (base vs cs) := Cert.plusRel relSum20_0 (input 298) PerforatedGridProofFrameADDI.tr2086 PerforatedGridProofFrameADDI.rrel660
def relSum20_2 : Cert (base vs cs) := Cert.plusRel relSum20_1 (input 592) PerforatedGridProofFrameADDI.tr2088 PerforatedGridProofFrameADDI.rrel663
def relSum20_3 : Cert (base vs cs) := Cert.plusRel relSum20_2 (g1) PerforatedGridProofFrameADDI.tr2096 PerforatedGridProofFrameADDI.rrel675
def g20 : Cert (base vs cs) := Cert.minRel 20 relSum20_3 PerforatedGridProofFrameADDI.tr2092 PerforatedGridProofFrameADDI.tr2095 PerforatedGridProofFrameADDI.tr2101 (by rfl) PerforatedGridProofFrameADDI.rrel683
def relSum21_0 : Cert (base vs cs) := Cert.plusRel relZero (input 21) PerforatedGridProofFrameADDI.tr24 PerforatedGridProofFrameADDI.rrel684
def relSum21_1 : Cert (base vs cs) := Cert.plusRel relSum21_0 (input 400) PerforatedGridProofFrameADDI.tr2102 PerforatedGridProofFrameADDI.rrel687
def relSum21_2 : Cert (base vs cs) := Cert.plusRel relSum21_1 (input 733) PerforatedGridProofFrameADDI.tr2104 PerforatedGridProofFrameADDI.rrel690
def relSum21_3 : Cert (base vs cs) := Cert.plusRel relSum21_2 (g14) PerforatedGridProofFrameADDI.tr2111 PerforatedGridProofFrameADDI.rrel702
def g21 : Cert (base vs cs) := Cert.minRel 21 relSum21_3 PerforatedGridProofFrameADDI.tr2108 PerforatedGridProofFrameADDI.tr2110 PerforatedGridProofFrameADDI.tr2115 (by rfl) PerforatedGridProofFrameADDI.rrel713
def relSum22_0 : Cert (base vs cs) := Cert.plusRel relZero (input 22) PerforatedGridProofFrameADDI.tr25 PerforatedGridProofFrameADDI.rrel714
def relSum22_1 : Cert (base vs cs) := Cert.plusRel relSum22_0 (input 448) PerforatedGridProofFrameADDI.tr2116 PerforatedGridProofFrameADDI.rrel718
def relSum22_2 : Cert (base vs cs) := Cert.plusRel relSum22_1 (input 802) PerforatedGridProofFrameADDI.tr2118 PerforatedGridProofFrameADDI.rrel721
def relSum22_3 : Cert (base vs cs) := Cert.plusRel relSum22_2 (g15) PerforatedGridProofFrameADDI.tr2125 PerforatedGridProofFrameADDI.rrel733
def g22 : Cert (base vs cs) := Cert.minRel 22 relSum22_3 PerforatedGridProofFrameADDI.tr2122 PerforatedGridProofFrameADDI.tr2124 PerforatedGridProofFrameADDI.tr2129 (by rfl) PerforatedGridProofFrameADDI.rrel743
def relSum23_0 : Cert (base vs cs) := Cert.plusRel relZero (input 23) PerforatedGridProofFrameADDI.tr26 PerforatedGridProofFrameADDI.rrel744
def relSum23_1 : Cert (base vs cs) := Cert.plusRel relSum23_0 (input 453) PerforatedGridProofFrameADDI.tr2130 PerforatedGridProofFrameADDI.rrel747
def relSum23_2 : Cert (base vs cs) := Cert.plusRel relSum23_1 (input 809) PerforatedGridProofFrameADDI.tr2132 PerforatedGridProofFrameADDI.rrel750
def relSum23_3 : Cert (base vs cs) := Cert.plusRel relSum23_2 (g16) PerforatedGridProofFrameADDI.tr2140 PerforatedGridProofFrameADDI.rrel762
def g23 : Cert (base vs cs) := Cert.minRel 23 relSum23_3 PerforatedGridProofFrameADDI.tr2136 PerforatedGridProofFrameADDI.tr2139 PerforatedGridProofFrameADDI.tr2145 (by rfl) PerforatedGridProofFrameADDI.rrel770
def relSum24_0 : Cert (base vs cs) := Cert.plusRel relZero (input 24) PerforatedGridProofFrameADDI.tr27 PerforatedGridProofFrameADDI.rrel771
def relSum24_1 : Cert (base vs cs) := Cert.plusRel relSum24_0 (input 493) PerforatedGridProofFrameADDI.tr2146 PerforatedGridProofFrameADDI.rrel774
def relSum24_2 : Cert (base vs cs) := Cert.plusRel relSum24_1 (input 861) PerforatedGridProofFrameADDI.tr2148 PerforatedGridProofFrameADDI.rrel777
def relSum24_3 : Cert (base vs cs) := Cert.plusRel relSum24_2 (g17) PerforatedGridProofFrameADDI.tr2156 PerforatedGridProofFrameADDI.rrel789
def g24 : Cert (base vs cs) := Cert.minRel 24 relSum24_3 PerforatedGridProofFrameADDI.tr2152 PerforatedGridProofFrameADDI.tr2155 PerforatedGridProofFrameADDI.tr2161 (by rfl) PerforatedGridProofFrameADDI.rrel797
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum25_0 : Cert (base vs cs) := Cert.plusRel relZero (input 25) PerforatedGridProofFrameADDI.tr28 PerforatedGridProofFrameADDI.rrel798
def relSum25_1 : Cert (base vs cs) := Cert.plusRel relSum25_0 (input 516) PerforatedGridProofFrameADDI.tr2162 PerforatedGridProofFrameADDI.rrel801
def relSum25_2 : Cert (base vs cs) := Cert.plusRel relSum25_1 (input 898) PerforatedGridProofFrameADDI.tr2164 PerforatedGridProofFrameADDI.rrel804
def relSum25_3 : Cert (base vs cs) := Cert.plusRel relSum25_2 (g18) PerforatedGridProofFrameADDI.tr2172 PerforatedGridProofFrameADDI.rrel816
def g25 : Cert (base vs cs) := Cert.minRel 25 relSum25_3 PerforatedGridProofFrameADDI.tr2168 PerforatedGridProofFrameADDI.tr2171 PerforatedGridProofFrameADDI.tr2177 (by rfl) PerforatedGridProofFrameADDI.rrel824
def relSum26_0 : Cert (base vs cs) := Cert.plusRel relZero (input 26) PerforatedGridProofFrameADDI.tr29 PerforatedGridProofFrameADDI.rrel825
def relSum26_1 : Cert (base vs cs) := Cert.plusRel relSum26_0 (input 406) PerforatedGridProofFrameADDI.tr2178 PerforatedGridProofFrameADDI.rrel829
def relSum26_2 : Cert (base vs cs) := Cert.plusRel relSum26_1 (input 719) PerforatedGridProofFrameADDI.tr2180 PerforatedGridProofFrameADDI.rrel832
def relSum26_3 : Cert (base vs cs) := Cert.plusRel relSum26_2 (g7) PerforatedGridProofFrameADDI.tr2197 PerforatedGridProofFrameADDI.rrel858
def g26 : Cert (base vs cs) := Cert.minRel 26 relSum26_3 PerforatedGridProofFrameADDI.tr2189 PerforatedGridProofFrameADDI.tr2196 PerforatedGridProofFrameADDI.tr2200 (by rfl) PerforatedGridProofFrameADDI.rrel878
def relSum27_0 : Cert (base vs cs) := Cert.plusRel relZero (input 27) PerforatedGridProofFrameADDI.tr30 PerforatedGridProofFrameADDI.rrel879
def relSum27_1 : Cert (base vs cs) := Cert.plusRel relSum27_0 (input 408) PerforatedGridProofFrameADDI.tr2201 PerforatedGridProofFrameADDI.rrel883
def relSum27_2 : Cert (base vs cs) := Cert.plusRel relSum27_1 (input 745) PerforatedGridProofFrameADDI.tr2203 PerforatedGridProofFrameADDI.rrel886
def relSum27_3 : Cert (base vs cs) := Cert.plusRel relSum27_2 (g13) PerforatedGridProofFrameADDI.tr2219 PerforatedGridProofFrameADDI.rrel907
def g27 : Cert (base vs cs) := Cert.minRel 27 relSum27_3 PerforatedGridProofFrameADDI.tr2210 PerforatedGridProofFrameADDI.tr2218 PerforatedGridProofFrameADDI.tr2224 (by rfl) PerforatedGridProofFrameADDI.rrel925
def relSum28_0 : Cert (base vs cs) := Cert.plusRel relZero (input 28) PerforatedGridProofFrameADDI.tr31 PerforatedGridProofFrameADDI.rrel926
def relSum28_1 : Cert (base vs cs) := Cert.plusRel relSum28_0 (input 317) PerforatedGridProofFrameADDI.tr2225 PerforatedGridProofFrameADDI.rrel930
def relSum28_2 : Cert (base vs cs) := Cert.plusRel relSum28_1 (input 596) PerforatedGridProofFrameADDI.tr2227 PerforatedGridProofFrameADDI.rrel933
def relSum28_3 : Cert (base vs cs) := Cert.plusRel relSum28_2 (g19) PerforatedGridProofFrameADDI.tr2237 PerforatedGridProofFrameADDI.rrel950
def g28 : Cert (base vs cs) := Cert.minRel 28 relSum28_3 PerforatedGridProofFrameADDI.tr2234 PerforatedGridProofFrameADDI.tr2236 PerforatedGridProofFrameADDI.tr2248 (by rfl) PerforatedGridProofFrameADDI.rrel972
def relSum29_0 : Cert (base vs cs) := Cert.plusRel relZero (input 29) PerforatedGridProofFrameADDI.tr32 PerforatedGridProofFrameADDI.rrel973
def relSum29_1 : Cert (base vs cs) := Cert.plusRel relSum29_0 (input 340) PerforatedGridProofFrameADDI.tr2249 PerforatedGridProofFrameADDI.rrel977
def relSum29_2 : Cert (base vs cs) := Cert.plusRel relSum29_1 (input 618) PerforatedGridProofFrameADDI.tr2251 PerforatedGridProofFrameADDI.rrel980
def relSum29_3 : Cert (base vs cs) := Cert.plusRel relSum29_2 (g20) PerforatedGridProofFrameADDI.tr2261 PerforatedGridProofFrameADDI.rrel997
def g29 : Cert (base vs cs) := Cert.minRel 29 relSum29_3 PerforatedGridProofFrameADDI.tr2258 PerforatedGridProofFrameADDI.tr2260 PerforatedGridProofFrameADDI.tr2271 (by rfl) PerforatedGridProofFrameADDI.rrel1016
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum30_0 : Cert (base vs cs) := Cert.plusRel relZero (input 30) PerforatedGridProofFrameADDI.tr33 PerforatedGridProofFrameADDI.rrel1017
def relSum30_1 : Cert (base vs cs) := Cert.plusRel relSum30_0 (input 432) PerforatedGridProofFrameADDI.tr2272 PerforatedGridProofFrameADDI.rrel1020
def relSum30_2 : Cert (base vs cs) := Cert.plusRel relSum30_1 (input 776) PerforatedGridProofFrameADDI.tr2274 PerforatedGridProofFrameADDI.rrel1023
def relSum30_3 : Cert (base vs cs) := Cert.plusRel relSum30_2 (g21) PerforatedGridProofFrameADDI.tr2283 PerforatedGridProofFrameADDI.rrel1039
def g30 : Cert (base vs cs) := Cert.minRel 30 relSum30_3 PerforatedGridProofFrameADDI.tr2280 PerforatedGridProofFrameADDI.tr2282 PerforatedGridProofFrameADDI.tr2292 (by rfl) PerforatedGridProofFrameADDI.rrel1053
def relSum31_0 : Cert (base vs cs) := Cert.plusRel relZero (input 31) PerforatedGridProofFrameADDI.tr34 PerforatedGridProofFrameADDI.rrel1054
def relSum31_1 : Cert (base vs cs) := Cert.plusRel relSum31_0 (input 470) PerforatedGridProofFrameADDI.tr2293 PerforatedGridProofFrameADDI.rrel1057
def relSum31_2 : Cert (base vs cs) := Cert.plusRel relSum31_1 (input 829) PerforatedGridProofFrameADDI.tr2295 PerforatedGridProofFrameADDI.rrel1060
def relSum31_3 : Cert (base vs cs) := Cert.plusRel relSum31_2 (g22) PerforatedGridProofFrameADDI.tr2304 PerforatedGridProofFrameADDI.rrel1077
def g31 : Cert (base vs cs) := Cert.minRel 31 relSum31_3 PerforatedGridProofFrameADDI.tr2301 PerforatedGridProofFrameADDI.tr2303 PerforatedGridProofFrameADDI.tr2314 (by rfl) PerforatedGridProofFrameADDI.rrel1091
def relSum32_0 : Cert (base vs cs) := Cert.plusRel relZero (input 32) PerforatedGridProofFrameADDI.tr35 PerforatedGridProofFrameADDI.rrel1092
def relSum32_1 : Cert (base vs cs) := Cert.plusRel relSum32_0 (input 471) PerforatedGridProofFrameADDI.tr2315 PerforatedGridProofFrameADDI.rrel1094
def relSum32_2 : Cert (base vs cs) := Cert.plusRel relSum32_1 (input 831) PerforatedGridProofFrameADDI.tr2317 PerforatedGridProofFrameADDI.rrel1097
def relSum32_3 : Cert (base vs cs) := Cert.plusRel relSum32_2 (g23) PerforatedGridProofFrameADDI.tr2324 PerforatedGridProofFrameADDI.rrel1113
def g32 : Cert (base vs cs) := Cert.minRel 32 relSum32_3 PerforatedGridProofFrameADDI.tr2321 PerforatedGridProofFrameADDI.tr2323 PerforatedGridProofFrameADDI.tr2333 (by rfl) PerforatedGridProofFrameADDI.rrel1131
def relSum33_0 : Cert (base vs cs) := Cert.plusRel relZero (input 33) PerforatedGridProofFrameADDI.tr36 PerforatedGridProofFrameADDI.rrel1132
def relSum33_1 : Cert (base vs cs) := Cert.plusRel relSum33_0 (input 535) PerforatedGridProofFrameADDI.tr2334 PerforatedGridProofFrameADDI.rrel1136
def relSum33_2 : Cert (base vs cs) := Cert.plusRel relSum33_1 (input 923) PerforatedGridProofFrameADDI.tr2336 PerforatedGridProofFrameADDI.rrel1139
def relSum33_3 : Cert (base vs cs) := Cert.plusRel relSum33_2 (g24) PerforatedGridProofFrameADDI.tr2346 PerforatedGridProofFrameADDI.rrel1156
def g33 : Cert (base vs cs) := Cert.minRel 33 relSum33_3 PerforatedGridProofFrameADDI.tr2343 PerforatedGridProofFrameADDI.tr2345 PerforatedGridProofFrameADDI.tr2356 (by rfl) PerforatedGridProofFrameADDI.rrel1175
def relSum34_0 : Cert (base vs cs) := Cert.plusRel relZero (input 34) PerforatedGridProofFrameADDI.tr37 PerforatedGridProofFrameADDI.rrel1176
def relSum34_1 : Cert (base vs cs) := Cert.plusRel relSum34_0 (input 554) PerforatedGridProofFrameADDI.tr2357 PerforatedGridProofFrameADDI.rrel1179
def relSum34_2 : Cert (base vs cs) := Cert.plusRel relSum34_1 (input 943) PerforatedGridProofFrameADDI.tr2359 PerforatedGridProofFrameADDI.rrel1182
def relSum34_3 : Cert (base vs cs) := Cert.plusRel relSum34_2 (g25) PerforatedGridProofFrameADDI.tr2368 PerforatedGridProofFrameADDI.rrel1200
def g34 : Cert (base vs cs) := Cert.minRel 34 relSum34_3 PerforatedGridProofFrameADDI.tr2365 PerforatedGridProofFrameADDI.tr2367 PerforatedGridProofFrameADDI.tr2377 (by rfl) PerforatedGridProofFrameADDI.rrel1218
end PerforatedGridProofFrameADDR

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
def relSum35_0 : Cert (base vs cs) := Cert.plusRel relZero (input 35) PerforatedGridProofFrameADDI.tr38 PerforatedGridProofFrameADDI.rrel1219
def relSum35_1 : Cert (base vs cs) := Cert.plusRel relSum35_0 (input 438) PerforatedGridProofFrameADDI.tr2378 PerforatedGridProofFrameADDI.rrel1223
def relSum35_2 : Cert (base vs cs) := Cert.plusRel relSum35_1 (input 746) PerforatedGridProofFrameADDI.tr2379 PerforatedGridProofFrameADDI.rrel1225
def relSum35_3 : Cert (base vs cs) := Cert.plusRel relSum35_2 (input 765) PerforatedGridProofFrameADDI.tr2382 PerforatedGridProofFrameADDI.rrel1229
def relSum35_4 : Cert (base vs cs) := Cert.plusRel relSum35_3 (g27) PerforatedGridProofFrameADDI.tr2396 PerforatedGridProofFrameADDI.rrel1247
def g35 : Cert (base vs cs) := Cert.minRel 35 relSum35_4 PerforatedGridProofFrameADDI.tr2389 PerforatedGridProofFrameADDI.tr2395 PerforatedGridProofFrameADDI.tr2405 (by rfl) PerforatedGridProofFrameADDI.rrel1266
def relSum36_0 : Cert (base vs cs) := Cert.plusRel relZero (input 36) PerforatedGridProofFrameADDI.tr39 PerforatedGridProofFrameADDI.rrel1267
def relSum36_1 : Cert (base vs cs) := Cert.plusRel relSum36_0 (input 788) PerforatedGridProofFrameADDI.tr2406 PerforatedGridProofFrameADDI.rrel1268
def relSum36_2 : Cert (base vs cs) := Cert.plusRel relSum36_1 (g35) PerforatedGridProofFrameADDI.tr2408 PerforatedGridProofFrameADDI.rrel1283
def g36 : Cert (base vs cs) := Cert.minRel 36 relSum36_2 PerforatedGridProofFrameADDI.tr2404 PerforatedGridProofFrameADDI.tr2407 PerforatedGridProofFrameADDI.tr2412 (by rfl) PerforatedGridProofFrameADDI.rrel1296
def relSum37_0 : Cert (base vs cs) := Cert.plusRel relZero (input 37) PerforatedGridProofFrameADDI.tr40 PerforatedGridProofFrameADDI.rrel1297
def tr20261 : Tree := .node 37 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2423
theorem rrel0 : Rel false PerforatedGridProofFrameADDI.tr40 PerforatedGridProofFrameADDI.tr1203 tr20261 := relBoth false 37 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr1200 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2423 PerforatedGridProofFrameADDI.rrel0 PerforatedGridProofFrameADDI.rrel1332
def relSum37_1 : Cert (base vs cs) := Cert.plusRel relSum37_0 (input 562) tr20261 rrel0
def tr20262 : Tree := .node 37 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2426
theorem rrel1 : Rel false tr20261 PerforatedGridProofFrameADDI.tr1207 tr20262 := relBoth false 37 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2423 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr1206 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2426 PerforatedGridProofFrameADDI.rrel0 PerforatedGridProofFrameADDI.rrel1336
def relSum37_2 : Cert (base vs cs) := Cert.plusRel relSum37_1 (input 564) tr20262 rrel1
theorem rrel2 : Rel true PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr0 := relLeaf true 1 0
theorem rrel3 : Rel true PerforatedGridProofFrameADDI.tr2425 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr0 := relLeftSame true 175 PerforatedGridProofFrameADDI.tr2 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr0 rrel2 PerforatedGridProofFrameADDI.rrel13480
theorem rrel4 : Rel true PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2426 PerforatedGridProofFrameADDI.tr0 := relComm true PerforatedGridProofFrameADDI.tr2426 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr0 (relLeftSame true 172 PerforatedGridProofFrameADDI.tr2425 PerforatedGridProofFrameADDI.tr1 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr0 rrel3 PerforatedGridProofFrameADDI.rrel13480)
def g37 : Cert (base vs cs) := Cert.minRel 37 relSum37_2 PerforatedGridProofFrameADDI.tr0 PerforatedGridProofFrameADDI.tr2426 PerforatedGridProofFrameADDI.tr0 (by rfl) rrel4
def relSum38_0 : Cert (base vs cs) := Cert.plusRel relZero (input 38) PerforatedGridProofFrameADDI.tr41 PerforatedGridProofFrameADDI.rrel1350
def relSum38_1 : Cert (base vs cs) := Cert.plusRel relSum38_0 (input 320) PerforatedGridProofFrameADDI.tr2437 PerforatedGridProofFrameADDI.rrel1354
def relSum38_2 : Cert (base vs cs) := Cert.plusRel relSum38_1 (input 321) PerforatedGridProofFrameADDI.tr2441 PerforatedGridProofFrameADDI.rrel1362
def relSum38_3 : Cert (base vs cs) := Cert.plusRel relSum38_2 (input 322) PerforatedGridProofFrameADDI.tr2446 PerforatedGridProofFrameADDI.rrel1376
def relSum38_4 : Cert (base vs cs) := Cert.plusRel relSum38_3 (input 625) PerforatedGridProofFrameADDI.tr2448 PerforatedGridProofFrameADDI.rrel1384
def relSum38_5 : Cert (base vs cs) := Cert.plusRel relSum38_4 (input 626) PerforatedGridProofFrameADDI.tr2451 PerforatedGridProofFrameADDI.rrel1388
def g38 : Cert (base vs cs) := Cert.minRel 38 relSum38_5 PerforatedGridProofFrameADDI.tr2445 PerforatedGridProofFrameADDI.tr2450 PerforatedGridProofFrameADDI.tr2460 (by rfl) PerforatedGridProofFrameADDI.rrel1400
def relSum39_0 : Cert (base vs cs) := Cert.plusRel relZero (input 39) PerforatedGridProofFrameADDI.tr42 PerforatedGridProofFrameADDI.rrel1401
def relSum39_1 : Cert (base vs cs) := Cert.plusRel relSum39_0 (input 283) PerforatedGridProofFrameADDI.tr2461 PerforatedGridProofFrameADDI.rrel1405
def relSum39_2 : Cert (base vs cs) := Cert.plusRel relSum39_1 (input 284) PerforatedGridProofFrameADDI.tr2465 PerforatedGridProofFrameADDI.rrel1413
def relSum39_3 : Cert (base vs cs) := Cert.plusRel relSum39_2 (input 285) PerforatedGridProofFrameADDI.tr2470 PerforatedGridProofFrameADDI.rrel1429
def relSum39_4 : Cert (base vs cs) := Cert.plusRel relSum39_3 (input 567) PerforatedGridProofFrameADDI.tr2472 PerforatedGridProofFrameADDI.rrel1437
def relSum39_5 : Cert (base vs cs) := Cert.plusRel relSum39_4 (input 569) PerforatedGridProofFrameADDI.tr2475 PerforatedGridProofFrameADDI.rrel1441
def g39 : Cert (base vs cs) := Cert.minRel 39 relSum39_5 PerforatedGridProofFrameADDI.tr2469 PerforatedGridProofFrameADDI.tr2474 PerforatedGridProofFrameADDI.tr2484 (by rfl) PerforatedGridProofFrameADDI.rrel1453
end PerforatedGridProofFrameADDR

end
