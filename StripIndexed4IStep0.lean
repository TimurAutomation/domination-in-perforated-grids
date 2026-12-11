module

public import StripIndexed4IData0
public import StripIndexed4IData1

@[expose] public section

namespace PerforatedGridProofStripIndexed4I
open PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripIndexed PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

def gs0 : Groups := [(0,[((0,0),(0,1))])]
theorem groupsGood0 : good gs0=true := by decide +kernel
theorem groupsPerm0 : pack 12 (flattenGroups gs0)=pack 12 s0 := by decide +kernel
def opts0_0 : List (Nat × Nat) := [(0,0),(1,1),(2,1),(4,1),(5,2),(8,1),(9,2),(10,2)]
def out0_0 : Plain := []
theorem part0_0 : opts0_0.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_0 := by decide +kernel
def opts0_1 : List (Nat × Nat) := [(16,1),(17,2),(18,2),(20,2),(21,3),(32,1),(33,2),(34,2)]
def out0_1 : Plain := []
theorem part0_1 : opts0_1.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_1 := by decide +kernel
def opts0_2 : List (Nat × Nat) := [(36,2),(37,3),(40,2),(41,3),(42,3),(64,1),(65,2),(66,2)]
def out0_2 : Plain := []
theorem part0_2 : opts0_2.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_2 := by decide +kernel
def opts0_3 : List (Nat × Nat) := [(68,2),(69,3),(72,2),(73,3),(74,3),(80,2),(81,3),(82,3)]
def out0_3 : Plain := []
theorem part0_3 : opts0_3.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_3 := by decide +kernel
def opts0_4 : List (Nat × Nat) := [(84,3),(85,4),(128,1),(129,2),(130,2),(132,2),(133,3),(136,2)]
def out0_4 : Plain := []
theorem part0_4 : opts0_4.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_4 := by decide +kernel
def opts0_5 : List (Nat × Nat) := [(137,3),(138,3),(144,2),(145,3),(146,3),(148,3),(149,4),(160,2)]
def out0_5 : Plain := []
theorem part0_5 : opts0_5.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_5 := by decide +kernel
def opts0_6 : List (Nat × Nat) := [(161,3),(162,3),(164,3),(165,4),(168,3),(169,4),(170,4),(256,1)]
def out0_6 : Plain := []
theorem part0_6 : opts0_6.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_6 := by decide +kernel
def opts0_7 : List (Nat × Nat) := [(257,2),(258,2),(260,2),(261,3),(264,2),(265,3),(266,3),(272,2)]
def out0_7 : Plain := []
theorem part0_7 : opts0_7.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_7 := by decide +kernel
def opts0_8 : List (Nat × Nat) := [(273,3),(274,3),(276,3),(277,4),(288,2),(289,3),(290,3),(292,3)]
def out0_8 : Plain := []
theorem part0_8 : opts0_8.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_8 := by decide +kernel
def opts0_9 : List (Nat × Nat) := [(293,4),(296,3),(297,4),(298,4),(320,2),(321,3),(322,3),(324,3)]
def out0_9 : Plain := []
theorem part0_9 : opts0_9.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_9 := by decide +kernel
def opts0_10 : List (Nat × Nat) := [(325,4),(328,3),(329,4),(330,4),(336,3),(337,4),(338,4),(340,4)]
def out0_10 : Plain := []
theorem part0_10 : opts0_10.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_10 := by decide +kernel
def opts0_11 : List (Nat × Nat) := [(341,5),(512,1),(513,2),(514,2),(516,2),(517,3),(520,2),(521,3)]
def out0_11 : Plain := []
theorem part0_11 : opts0_11.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_11 := by decide +kernel
def opts0_12 : List (Nat × Nat) := [(522,3),(528,2),(529,3),(530,3),(532,3),(533,4),(544,2),(545,3)]
def out0_12 : Plain := []
theorem part0_12 : opts0_12.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_12 := by decide +kernel
def opts0_13 : List (Nat × Nat) := [(546,3),(548,3),(549,4),(552,3),(553,4),(554,4),(576,2),(577,3)]
def out0_13 : Plain := []
theorem part0_13 : opts0_13.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_13 := by decide +kernel
def opts0_14 : List (Nat × Nat) := [(578,3),(580,3),(581,4),(584,3),(585,4),(586,4),(592,3),(593,4)]
def out0_14 : Plain := [((585,2048),(4,1)),((586,2048),(4,1)),((593,2052),(4,1))]
theorem part0_14 : opts0_14.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_14 := by decide +kernel
def opts0_15 : List (Nat × Nat) := [(594,4),(596,4),(597,5),(640,2),(641,3),(642,3),(644,3),(645,4)]
def out0_15 : Plain := [((594,2048),(4,1)),((596,2049),(4,1)),((597,2048),(5,1))]
theorem part0_15 : opts0_15.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_15 := by decide +kernel
def opts0_16 : List (Nat × Nat) := [(648,3),(649,4),(650,4),(656,3),(657,4),(658,4),(660,4),(661,5)]
def out0_16 : Plain := [((649,2080),(4,1)),((650,2080),(4,1)),((657,2052),(4,1)),((658,2048),(4,1)),((660,2049),(4,1)),((661,2048),(5,1))]
theorem part0_16 : opts0_16.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_16 := by decide +kernel
def opts0_17 : List (Nat × Nat) := [(672,3),(673,4),(674,4),(676,4),(677,5),(680,4),(681,5),(682,5)]
def out0_17 : Plain := [((673,2060),(4,1)),((674,2056),(4,1)),((676,2049),(4,1)),((677,2048),(5,1)),((681,2048),(5,1)),((682,2048),(5,1))]
theorem part0_17 : opts0_17.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_17 := by decide +kernel
def opts0_18 : List (Nat × Nat) := [(1024,1),(1025,2),(1026,2),(1028,2),(1029,3),(1032,2),(1033,3),(1034,3)]
def out0_18 : Plain := []
theorem part0_18 : opts0_18.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_18 := by decide +kernel
def opts0_19 : List (Nat × Nat) := [(1040,2),(1041,3),(1042,3),(1044,3),(1045,4),(1056,2),(1057,3),(1058,3)]
def out0_19 : Plain := []
theorem part0_19 : opts0_19.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_19 := by decide +kernel
def opts0_20 : List (Nat × Nat) := [(1060,3),(1061,4),(1064,3),(1065,4),(1066,4),(1088,2),(1089,3),(1090,3)]
def out0_20 : Plain := []
theorem part0_20 : opts0_20.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_20 := by decide +kernel
def opts0_21 : List (Nat × Nat) := [(1092,3),(1093,4),(1096,3),(1097,4),(1098,4),(1104,3),(1105,4),(1106,4)]
def out0_21 : Plain := [((1097,256),(4,1)),((1098,256),(4,1)),((1105,260),(4,1)),((1106,256),(4,1))]
theorem part0_21 : opts0_21.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_21 := by decide +kernel
def opts0_22 : List (Nat × Nat) := [(1108,4),(1109,5),(1152,2),(1153,3),(1154,3),(1156,3),(1157,4),(1160,3)]
def out0_22 : Plain := [((1108,257),(4,1)),((1109,256),(5,1))]
theorem part0_22 : opts0_22.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_22 := by decide +kernel
def opts0_23 : List (Nat × Nat) := [(1161,4),(1162,4),(1168,3),(1169,4),(1170,4),(1172,4),(1173,5),(1184,3)]
def out0_23 : Plain := [((1161,32),(4,1)),((1162,32),(4,1)),((1169,4),(4,1)),((1170,0),(4,1)),((1172,1),(4,1)),((1173,0),(5,1))]
theorem part0_23 : opts0_23.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_23 := by decide +kernel
def opts0_24 : List (Nat × Nat) := [(1185,4),(1186,4),(1188,4),(1189,5),(1192,4),(1193,5),(1194,5),(1280,2)]
def out0_24 : Plain := [((1185,12),(4,1)),((1186,8),(4,1)),((1188,1),(4,1)),((1189,0),(5,1)),((1193,0),(5,1)),((1194,0),(5,1))]
theorem part0_24 : opts0_24.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_24 := by decide +kernel
def opts0_25 : List (Nat × Nat) := [(1281,3),(1282,3),(1284,3),(1285,4),(1288,3),(1289,4),(1290,4),(1296,3)]
def out0_25 : Plain := [((1289,96),(4,1)),((1290,96),(4,1))]
theorem part0_25 : opts0_25.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_25 := by decide +kernel
def opts0_26 : List (Nat × Nat) := [(1297,4),(1298,4),(1300,4),(1301,5),(1312,3),(1313,4),(1314,4),(1316,4)]
def out0_26 : Plain := [((1297,68),(4,1)),((1298,64),(4,1)),((1300,65),(4,1)),((1301,64),(5,1)),((1313,12),(4,1)),((1314,8),(4,1)),((1316,1),(4,1))]
theorem part0_26 : opts0_26.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_26 := by decide +kernel
def opts0_27 : List (Nat × Nat) := [(1317,5),(1320,4),(1321,5),(1322,5),(1344,3),(1345,4),(1346,4),(1348,4)]
def out0_27 : Plain := [((1317,0),(5,1)),((1321,0),(5,1)),((1322,0),(5,1))]
theorem part0_27 : opts0_27.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_27 := by decide +kernel
def opts0_28 : List (Nat × Nat) := [(1349,5),(1352,4),(1353,5),(1354,5),(1360,4),(1361,5),(1362,5),(1364,5)]
def out0_28 : Plain := [((1353,0),(5,1)),((1354,0),(5,1)),((1361,4),(5,1)),((1362,0),(5,1)),((1364,1),(5,1))]
theorem part0_28 : opts0_28.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_28 := by decide +kernel
def opts0_29 : List (Nat × Nat) := [(1365,6),(2048,1),(2049,2),(2050,2),(2052,2),(2053,3),(2056,2),(2057,3)]
def out0_29 : Plain := [((1365,0),(6,1))]
theorem part0_29 : opts0_29.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_29 := by decide +kernel
def opts0_30 : List (Nat × Nat) := [(2058,3),(2064,2),(2065,3),(2066,3),(2068,3),(2069,4),(2080,2),(2081,3)]
def out0_30 : Plain := []
theorem part0_30 : opts0_30.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_30 := by decide +kernel
def opts0_31 : List (Nat × Nat) := [(2082,3),(2084,3),(2085,4),(2088,3),(2089,4),(2090,4),(2112,2),(2113,3)]
def out0_31 : Plain := []
theorem part0_31 : opts0_31.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_31 := by decide +kernel
def opts0_32 : List (Nat × Nat) := [(2114,3),(2116,3),(2117,4),(2120,3),(2121,4),(2122,4),(2128,3),(2129,4)]
def out0_32 : Plain := [((2121,768),(4,1)),((2122,768),(4,1)),((2129,772),(4,1))]
theorem part0_32 : opts0_32.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_32 := by decide +kernel
def opts0_33 : List (Nat × Nat) := [(2130,4),(2132,4),(2133,5),(2176,2),(2177,3),(2178,3),(2180,3),(2181,4)]
def out0_33 : Plain := [((2130,768),(4,1)),((2132,769),(4,1)),((2133,768),(5,1))]
theorem part0_33 : opts0_33.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_33 := by decide +kernel
def opts0_34 : List (Nat × Nat) := [(2184,3),(2185,4),(2186,4),(2192,3),(2193,4),(2194,4),(2196,4),(2197,5)]
def out0_34 : Plain := [((2185,544),(4,1)),((2186,544),(4,1)),((2193,516),(4,1)),((2194,512),(4,1)),((2196,513),(4,1)),((2197,512),(5,1))]
theorem part0_34 : opts0_34.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_34 := by decide +kernel
def opts0_35 : List (Nat × Nat) := [(2208,3),(2209,4),(2210,4),(2212,4),(2213,5),(2216,4),(2217,5),(2218,5)]
def out0_35 : Plain := [((2209,524),(4,1)),((2210,520),(4,1)),((2212,513),(4,1)),((2213,512),(5,1)),((2217,512),(5,1)),((2218,512),(5,1))]
theorem part0_35 : opts0_35.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_35 := by decide +kernel
def opts0_36 : List (Nat × Nat) := [(2304,2),(2305,3),(2306,3),(2308,3),(2309,4),(2312,3),(2313,4),(2314,4)]
def out0_36 : Plain := [((2313,96),(4,1)),((2314,96),(4,1))]
theorem part0_36 : opts0_36.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_36 := by decide +kernel
def opts0_37 : List (Nat × Nat) := [(2320,3),(2321,4),(2322,4),(2324,4),(2325,5),(2336,3),(2337,4),(2338,4)]
def out0_37 : Plain := [((2321,68),(4,1)),((2322,64),(4,1)),((2324,65),(4,1)),((2325,64),(5,1)),((2337,12),(4,1)),((2338,8),(4,1))]
theorem part0_37 : opts0_37.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_37 := by decide +kernel
def opts0_38 : List (Nat × Nat) := [(2340,4),(2341,5),(2344,4),(2345,5),(2346,5),(2368,3),(2369,4),(2370,4)]
def out0_38 : Plain := [((2340,1),(4,1)),((2341,0),(5,1)),((2345,0),(5,1)),((2346,0),(5,1))]
theorem part0_38 : opts0_38.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_38 := by decide +kernel
def opts0_39 : List (Nat × Nat) := [(2372,4),(2373,5),(2376,4),(2377,5),(2378,5),(2384,4),(2385,5),(2386,5)]
def out0_39 : Plain := [((2377,0),(5,1)),((2378,0),(5,1)),((2385,4),(5,1)),((2386,0),(5,1))]
theorem part0_39 : opts0_39.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_39 := by decide +kernel
def opts0_40 : List (Nat × Nat) := [(2388,5),(2389,6),(2560,2),(2561,3),(2562,3),(2564,3),(2565,4),(2568,3)]
def out0_40 : Plain := [((2388,1),(5,1)),((2389,0),(6,1))]
theorem part0_40 : opts0_40.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_40 := by decide +kernel
def opts0_41 : List (Nat × Nat) := [(2569,4),(2570,4),(2576,3),(2577,4),(2578,4),(2580,4),(2581,5),(2592,3)]
def out0_41 : Plain := []
theorem part0_41 : opts0_41.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_41 := by decide +kernel
def opts0_42 : List (Nat × Nat) := [(2593,4),(2594,4),(2596,4),(2597,5),(2600,4),(2601,5),(2602,5),(2624,3)]
def out0_42 : Plain := []
theorem part0_42 : opts0_42.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_42 := by decide +kernel
def opts0_43 : List (Nat × Nat) := [(2625,4),(2626,4),(2628,4),(2629,5),(2632,4),(2633,5),(2634,5),(2640,4)]
def out0_43 : Plain := [((2633,0),(5,1)),((2634,0),(5,1))]
theorem part0_43 : opts0_43.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_43 := by decide +kernel
def opts0_44 : List (Nat × Nat) := [(2641,5),(2642,5),(2644,5),(2645,6),(2688,3),(2689,4),(2690,4),(2692,4)]
def out0_44 : Plain := [((2641,4),(5,1)),((2642,0),(5,1)),((2644,1),(5,1)),((2645,0),(6,1))]
theorem part0_44 : opts0_44.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_44 := by decide +kernel
def opts0_45 : List (Nat × Nat) := [(2693,5),(2696,4),(2697,5),(2698,5),(2704,4),(2705,5),(2706,5),(2708,5)]
def out0_45 : Plain := [((2697,32),(5,1)),((2698,32),(5,1)),((2705,4),(5,1)),((2706,0),(5,1)),((2708,1),(5,1))]
theorem part0_45 : opts0_45.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_45 := by decide +kernel
def opts0_46 : List (Nat × Nat) := [(2709,6),(2720,4),(2721,5),(2722,5),(2724,5),(2725,6),(2728,5),(2729,6)]
def out0_46 : Plain := [((2709,0),(6,1)),((2721,12),(5,1)),((2722,8),(5,1)),((2724,1),(5,1)),((2725,0),(6,1)),((2729,0),(6,1))]
theorem part0_46 : opts0_46.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_46 := by decide +kernel
def opts0_47 : List (Nat × Nat) := [(2730,6)]
def out0_47 : Plain := [((2730,0),(6,1))]
theorem part0_47 : opts0_47.flatMap (compactBucket 4095 2925 true 0 gs0) = out0_47 := by decide +kernel
theorem opt0 : opts 12 4095 true = opts0_0 ++ opts0_1 ++ opts0_2 ++ opts0_3 ++ opts0_4 ++ opts0_5 ++ opts0_6 ++ opts0_7 ++ opts0_8 ++ opts0_9 ++ opts0_10 ++ opts0_11 ++ opts0_12 ++ opts0_13 ++ opts0_14 ++ opts0_15 ++ opts0_16 ++ opts0_17 ++ opts0_18 ++ opts0_19 ++ opts0_20 ++ opts0_21 ++ opts0_22 ++ opts0_23 ++ opts0_24 ++ opts0_25 ++ opts0_26 ++ opts0_27 ++ opts0_28 ++ opts0_29 ++ opts0_30 ++ opts0_31 ++ opts0_32 ++ opts0_33 ++ opts0_34 ++ opts0_35 ++ opts0_36 ++ opts0_37 ++ opts0_38 ++ opts0_39 ++ opts0_40 ++ opts0_41 ++ opts0_42 ++ opts0_43 ++ opts0_44 ++ opts0_45 ++ opts0_46 ++ opts0_47 := by decide +kernel
theorem out_eq0 : out0_0 ++ out0_1 ++ out0_2 ++ out0_3 ++ out0_4 ++ out0_5 ++ out0_6 ++ out0_7 ++ out0_8 ++ out0_9 ++ out0_10 ++ out0_11 ++ out0_12 ++ out0_13 ++ out0_14 ++ out0_15 ++ out0_16 ++ out0_17 ++ out0_18 ++ out0_19 ++ out0_20 ++ out0_21 ++ out0_22 ++ out0_23 ++ out0_24 ++ out0_25 ++ out0_26 ++ out0_27 ++ out0_28 ++ out0_29 ++ out0_30 ++ out0_31 ++ out0_32 ++ out0_33 ++ out0_34 ++ out0_35 ++ out0_36 ++ out0_37 ++ out0_38 ++ out0_39 ++ out0_40 ++ out0_41 ++ out0_42 ++ out0_43 ++ out0_44 ++ out0_45 ++ out0_46 ++ out0_47=s1 := by decide +kernel
theorem local0 : compactStep 12 4095 2925 true 0 gs0=s1 := by
  unfold compactStep
  rw [opt0]
  simp only [List.flatMap_append, part0_0, part0_1, part0_2, part0_3, part0_4, part0_5, part0_6, part0_7, part0_8, part0_9, part0_10, part0_11, part0_12, part0_13, part0_14, part0_15, part0_16, part0_17, part0_18, part0_19, part0_20, part0_21, part0_22, part0_23, part0_24, part0_25, part0_26, part0_27, part0_28, part0_29, part0_30, part0_31, part0_32, part0_33, part0_34, part0_35, part0_36, part0_37, part0_38, part0_39, part0_40, part0_41, part0_42, part0_43, part0_44, part0_45, part0_46, part0_47]
  exact out_eq0
theorem step0 (q:PerforatedGridProofStripRows.Key) : get (step 12 4095 2925 true 0 s0) q=get s1 q := by
  have h:=compact_exact_pack 12 4095 2925 true 0 gs0 s0 groupsGood0 groupsPerm0 q
  rw [local0] at h
  exact h.symm
#print axioms step0
end PerforatedGridProofStripIndexed4I

end
