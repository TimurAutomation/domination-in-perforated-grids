module

public import StripIndexed3OData0
public import StripIndexed3OData1

@[expose] public section

namespace PerforatedGridProofStripIndexed3O
open PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripIndexed PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

def gs0 : Groups := [(0,[((0,0),(0,1))])]
theorem groupsGood0 : good gs0=true := by decide +kernel
theorem groupsPerm0 : pack 9 (flattenGroups gs0)=pack 9 s0 := by decide +kernel
def opts0_0 : List (Nat × Nat) := [(0,0),(1,1),(2,1),(3,2),(4,1),(5,2),(6,2),(7,3)]
def out0_0 : Plain := []
theorem part0_0 : opts0_0.flatMap (compactBucket 511 365 false 0 gs0) = out0_0 := by decide +kernel
def opts0_1 : List (Nat × Nat) := [(8,1),(9,2),(10,2),(11,3),(12,2),(13,3),(14,3),(15,4)]
def out0_1 : Plain := []
theorem part0_1 : opts0_1.flatMap (compactBucket 511 365 false 0 gs0) = out0_1 := by decide +kernel
def opts0_2 : List (Nat × Nat) := [(16,1),(17,2),(18,2),(19,3),(20,2),(21,3),(22,3),(23,4)]
def out0_2 : Plain := []
theorem part0_2 : opts0_2.flatMap (compactBucket 511 365 false 0 gs0) = out0_2 := by decide +kernel
def opts0_3 : List (Nat × Nat) := [(24,2),(25,3),(26,3),(27,4),(28,3),(29,4),(30,4),(31,5)]
def out0_3 : Plain := []
theorem part0_3 : opts0_3.flatMap (compactBucket 511 365 false 0 gs0) = out0_3 := by decide +kernel
def opts0_4 : List (Nat × Nat) := [(32,1),(33,2),(34,2),(35,3),(36,2),(37,3),(38,3),(39,4)]
def out0_4 : Plain := []
theorem part0_4 : opts0_4.flatMap (compactBucket 511 365 false 0 gs0) = out0_4 := by decide +kernel
def opts0_5 : List (Nat × Nat) := [(40,2),(41,3),(42,3),(43,4),(44,3),(45,4),(46,4),(47,5)]
def out0_5 : Plain := []
theorem part0_5 : opts0_5.flatMap (compactBucket 511 365 false 0 gs0) = out0_5 := by decide +kernel
def opts0_6 : List (Nat × Nat) := [(48,2),(49,3),(50,3),(51,4),(52,3),(53,4),(54,4),(55,5)]
def out0_6 : Plain := []
theorem part0_6 : opts0_6.flatMap (compactBucket 511 365 false 0 gs0) = out0_6 := by decide +kernel
def opts0_7 : List (Nat × Nat) := [(56,3),(57,4),(58,4),(59,5),(60,4),(61,5),(62,5),(63,6)]
def out0_7 : Plain := []
theorem part0_7 : opts0_7.flatMap (compactBucket 511 365 false 0 gs0) = out0_7 := by decide +kernel
def opts0_8 : List (Nat × Nat) := [(64,1),(65,2),(66,2),(67,3),(68,2),(69,3),(70,3),(71,4)]
def out0_8 : Plain := []
theorem part0_8 : opts0_8.flatMap (compactBucket 511 365 false 0 gs0) = out0_8 := by decide +kernel
def opts0_9 : List (Nat × Nat) := [(72,2),(73,3),(74,3),(75,4),(76,3),(77,4),(78,4),(79,5)]
def out0_9 : Plain := [((73,256),(3,1)),((74,256),(3,1)),((75,256),(4,1)),((76,257),(3,1)),((77,256),(4,1)),((78,256),(4,1)),((79,256),(5,1))]
theorem part0_9 : opts0_9.flatMap (compactBucket 511 365 false 0 gs0) = out0_9 := by decide +kernel
def opts0_10 : List (Nat × Nat) := [(80,2),(81,3),(82,3),(83,4),(84,3),(85,4),(86,4),(87,5)]
def out0_10 : Plain := [((81,260),(3,1)),((82,256),(3,1)),((83,256),(4,1)),((84,257),(3,1)),((85,256),(4,1)),((86,256),(4,1)),((87,256),(5,1))]
theorem part0_10 : opts0_10.flatMap (compactBucket 511 365 false 0 gs0) = out0_10 := by decide +kernel
def opts0_11 : List (Nat × Nat) := [(88,3),(89,4),(90,4),(91,5),(92,4),(93,5),(94,5),(95,6)]
def out0_11 : Plain := [((89,256),(4,1)),((90,256),(4,1)),((91,256),(5,1)),((92,257),(4,1)),((93,256),(5,1)),((94,256),(5,1)),((95,256),(6,1))]
theorem part0_11 : opts0_11.flatMap (compactBucket 511 365 false 0 gs0) = out0_11 := by decide +kernel
def opts0_12 : List (Nat × Nat) := [(96,2),(97,3),(98,3),(99,4),(100,3),(101,4),(102,4),(103,5)]
def out0_12 : Plain := [((97,268),(3,1)),((98,264),(3,1)),((99,264),(4,1)),((100,257),(3,1)),((101,256),(4,1)),((102,256),(4,1)),((103,256),(5,1))]
theorem part0_12 : opts0_12.flatMap (compactBucket 511 365 false 0 gs0) = out0_12 := by decide +kernel
def opts0_13 : List (Nat × Nat) := [(104,3),(105,4),(106,4),(107,5),(108,4),(109,5),(110,5),(111,6)]
def out0_13 : Plain := [((105,256),(4,1)),((106,256),(4,1)),((107,256),(5,1)),((108,257),(4,1)),((109,256),(5,1)),((110,256),(5,1)),((111,256),(6,1))]
theorem part0_13 : opts0_13.flatMap (compactBucket 511 365 false 0 gs0) = out0_13 := by decide +kernel
def opts0_14 : List (Nat × Nat) := [(112,3),(113,4),(114,4),(115,5),(116,4),(117,5),(118,5),(119,6)]
def out0_14 : Plain := [((113,260),(4,1)),((114,256),(4,1)),((115,256),(5,1)),((116,257),(4,1)),((117,256),(5,1)),((118,256),(5,1)),((119,256),(6,1))]
theorem part0_14 : opts0_14.flatMap (compactBucket 511 365 false 0 gs0) = out0_14 := by decide +kernel
def opts0_15 : List (Nat × Nat) := [(120,4),(121,5),(122,5),(123,6),(124,5),(125,6),(126,6),(127,7)]
def out0_15 : Plain := [((121,256),(5,1)),((122,256),(5,1)),((123,256),(6,1)),((124,257),(5,1)),((125,256),(6,1)),((126,256),(6,1)),((127,256),(7,1))]
theorem part0_15 : opts0_15.flatMap (compactBucket 511 365 false 0 gs0) = out0_15 := by decide +kernel
def opts0_16 : List (Nat × Nat) := [(128,1),(129,2),(130,2),(131,3),(132,2),(133,3),(134,3),(135,4)]
def out0_16 : Plain := []
theorem part0_16 : opts0_16.flatMap (compactBucket 511 365 false 0 gs0) = out0_16 := by decide +kernel
def opts0_17 : List (Nat × Nat) := [(136,2),(137,3),(138,3),(139,4),(140,3),(141,4),(142,4),(143,5)]
def out0_17 : Plain := [((137,32),(3,1)),((138,32),(3,1)),((139,32),(4,1)),((140,33),(3,1)),((141,32),(4,1)),((142,32),(4,1)),((143,32),(5,1))]
theorem part0_17 : opts0_17.flatMap (compactBucket 511 365 false 0 gs0) = out0_17 := by decide +kernel
def opts0_18 : List (Nat × Nat) := [(144,2),(145,3),(146,3),(147,4),(148,3),(149,4),(150,4),(151,5)]
def out0_18 : Plain := [((145,4),(3,1)),((146,0),(3,1)),((147,0),(4,1)),((148,1),(3,1)),((149,0),(4,1)),((150,0),(4,1)),((151,0),(5,1))]
theorem part0_18 : opts0_18.flatMap (compactBucket 511 365 false 0 gs0) = out0_18 := by decide +kernel
def opts0_19 : List (Nat × Nat) := [(152,3),(153,4),(154,4),(155,5),(156,4),(157,5),(158,5),(159,6)]
def out0_19 : Plain := [((153,0),(4,1)),((154,0),(4,1)),((155,0),(5,1)),((156,1),(4,1)),((157,0),(5,1)),((158,0),(5,1)),((159,0),(6,1))]
theorem part0_19 : opts0_19.flatMap (compactBucket 511 365 false 0 gs0) = out0_19 := by decide +kernel
def opts0_20 : List (Nat × Nat) := [(160,2),(161,3),(162,3),(163,4),(164,3),(165,4),(166,4),(167,5)]
def out0_20 : Plain := [((161,12),(3,1)),((162,8),(3,1)),((163,8),(4,1)),((164,1),(3,1)),((165,0),(4,1)),((166,0),(4,1)),((167,0),(5,1))]
theorem part0_20 : opts0_20.flatMap (compactBucket 511 365 false 0 gs0) = out0_20 := by decide +kernel
def opts0_21 : List (Nat × Nat) := [(168,3),(169,4),(170,4),(171,5),(172,4),(173,5),(174,5),(175,6)]
def out0_21 : Plain := [((169,0),(4,1)),((170,0),(4,1)),((171,0),(5,1)),((172,1),(4,1)),((173,0),(5,1)),((174,0),(5,1)),((175,0),(6,1))]
theorem part0_21 : opts0_21.flatMap (compactBucket 511 365 false 0 gs0) = out0_21 := by decide +kernel
def opts0_22 : List (Nat × Nat) := [(176,3),(177,4),(178,4),(179,5),(180,4),(181,5),(182,5),(183,6)]
def out0_22 : Plain := [((177,4),(4,1)),((178,0),(4,1)),((179,0),(5,1)),((180,1),(4,1)),((181,0),(5,1)),((182,0),(5,1)),((183,0),(6,1))]
theorem part0_22 : opts0_22.flatMap (compactBucket 511 365 false 0 gs0) = out0_22 := by decide +kernel
def opts0_23 : List (Nat × Nat) := [(184,4),(185,5),(186,5),(187,6),(188,5),(189,6),(190,6),(191,7)]
def out0_23 : Plain := [((185,0),(5,1)),((186,0),(5,1)),((187,0),(6,1)),((188,1),(5,1)),((189,0),(6,1)),((190,0),(6,1)),((191,0),(7,1))]
theorem part0_23 : opts0_23.flatMap (compactBucket 511 365 false 0 gs0) = out0_23 := by decide +kernel
def opts0_24 : List (Nat × Nat) := [(192,2),(193,3),(194,3),(195,4),(196,3),(197,4),(198,4),(199,5)]
def out0_24 : Plain := []
theorem part0_24 : opts0_24.flatMap (compactBucket 511 365 false 0 gs0) = out0_24 := by decide +kernel
def opts0_25 : List (Nat × Nat) := [(200,3),(201,4),(202,4),(203,5),(204,4),(205,5),(206,5),(207,6)]
def out0_25 : Plain := [((201,0),(4,1)),((202,0),(4,1)),((203,0),(5,1)),((204,1),(4,1)),((205,0),(5,1)),((206,0),(5,1)),((207,0),(6,1))]
theorem part0_25 : opts0_25.flatMap (compactBucket 511 365 false 0 gs0) = out0_25 := by decide +kernel
def opts0_26 : List (Nat × Nat) := [(208,3),(209,4),(210,4),(211,5),(212,4),(213,5),(214,5),(215,6)]
def out0_26 : Plain := [((209,4),(4,1)),((210,0),(4,1)),((211,0),(5,1)),((212,1),(4,1)),((213,0),(5,1)),((214,0),(5,1)),((215,0),(6,1))]
theorem part0_26 : opts0_26.flatMap (compactBucket 511 365 false 0 gs0) = out0_26 := by decide +kernel
def opts0_27 : List (Nat × Nat) := [(216,4),(217,5),(218,5),(219,6),(220,5),(221,6),(222,6),(223,7)]
def out0_27 : Plain := [((217,0),(5,1)),((218,0),(5,1)),((219,0),(6,1)),((220,1),(5,1)),((221,0),(6,1)),((222,0),(6,1)),((223,0),(7,1))]
theorem part0_27 : opts0_27.flatMap (compactBucket 511 365 false 0 gs0) = out0_27 := by decide +kernel
def opts0_28 : List (Nat × Nat) := [(224,3),(225,4),(226,4),(227,5),(228,4),(229,5),(230,5),(231,6)]
def out0_28 : Plain := [((225,12),(4,1)),((226,8),(4,1)),((227,8),(5,1)),((228,1),(4,1)),((229,0),(5,1)),((230,0),(5,1)),((231,0),(6,1))]
theorem part0_28 : opts0_28.flatMap (compactBucket 511 365 false 0 gs0) = out0_28 := by decide +kernel
def opts0_29 : List (Nat × Nat) := [(232,4),(233,5),(234,5),(235,6),(236,5),(237,6),(238,6),(239,7)]
def out0_29 : Plain := [((233,0),(5,1)),((234,0),(5,1)),((235,0),(6,1)),((236,1),(5,1)),((237,0),(6,1)),((238,0),(6,1)),((239,0),(7,1))]
theorem part0_29 : opts0_29.flatMap (compactBucket 511 365 false 0 gs0) = out0_29 := by decide +kernel
def opts0_30 : List (Nat × Nat) := [(240,4),(241,5),(242,5),(243,6),(244,5),(245,6),(246,6),(247,7)]
def out0_30 : Plain := [((241,4),(5,1)),((242,0),(5,1)),((243,0),(6,1)),((244,1),(5,1)),((245,0),(6,1)),((246,0),(6,1)),((247,0),(7,1))]
theorem part0_30 : opts0_30.flatMap (compactBucket 511 365 false 0 gs0) = out0_30 := by decide +kernel
def opts0_31 : List (Nat × Nat) := [(248,5),(249,6),(250,6),(251,7),(252,6),(253,7),(254,7),(255,8)]
def out0_31 : Plain := [((249,0),(6,1)),((250,0),(6,1)),((251,0),(7,1)),((252,1),(6,1)),((253,0),(7,1)),((254,0),(7,1)),((255,0),(8,1))]
theorem part0_31 : opts0_31.flatMap (compactBucket 511 365 false 0 gs0) = out0_31 := by decide +kernel
def opts0_32 : List (Nat × Nat) := [(256,1),(257,2),(258,2),(259,3),(260,2),(261,3),(262,3),(263,4)]
def out0_32 : Plain := []
theorem part0_32 : opts0_32.flatMap (compactBucket 511 365 false 0 gs0) = out0_32 := by decide +kernel
def opts0_33 : List (Nat × Nat) := [(264,2),(265,3),(266,3),(267,4),(268,3),(269,4),(270,4),(271,5)]
def out0_33 : Plain := [((265,96),(3,1)),((266,96),(3,1)),((267,96),(4,1)),((268,97),(3,1)),((269,96),(4,1)),((270,96),(4,1)),((271,96),(5,1))]
theorem part0_33 : opts0_33.flatMap (compactBucket 511 365 false 0 gs0) = out0_33 := by decide +kernel
def opts0_34 : List (Nat × Nat) := [(272,2),(273,3),(274,3),(275,4),(276,3),(277,4),(278,4),(279,5)]
def out0_34 : Plain := [((273,68),(3,1)),((274,64),(3,1)),((275,64),(4,1)),((276,65),(3,1)),((277,64),(4,1)),((278,64),(4,1)),((279,64),(5,1))]
theorem part0_34 : opts0_34.flatMap (compactBucket 511 365 false 0 gs0) = out0_34 := by decide +kernel
def opts0_35 : List (Nat × Nat) := [(280,3),(281,4),(282,4),(283,5),(284,4),(285,5),(286,5),(287,6)]
def out0_35 : Plain := [((281,64),(4,1)),((282,64),(4,1)),((283,64),(5,1)),((284,65),(4,1)),((285,64),(5,1)),((286,64),(5,1)),((287,64),(6,1))]
theorem part0_35 : opts0_35.flatMap (compactBucket 511 365 false 0 gs0) = out0_35 := by decide +kernel
def opts0_36 : List (Nat × Nat) := [(288,2),(289,3),(290,3),(291,4),(292,3),(293,4),(294,4),(295,5)]
def out0_36 : Plain := [((289,12),(3,1)),((290,8),(3,1)),((291,8),(4,1)),((292,1),(3,1)),((293,0),(4,1)),((294,0),(4,1)),((295,0),(5,1))]
theorem part0_36 : opts0_36.flatMap (compactBucket 511 365 false 0 gs0) = out0_36 := by decide +kernel
def opts0_37 : List (Nat × Nat) := [(296,3),(297,4),(298,4),(299,5),(300,4),(301,5),(302,5),(303,6)]
def out0_37 : Plain := [((297,0),(4,1)),((298,0),(4,1)),((299,0),(5,1)),((300,1),(4,1)),((301,0),(5,1)),((302,0),(5,1)),((303,0),(6,1))]
theorem part0_37 : opts0_37.flatMap (compactBucket 511 365 false 0 gs0) = out0_37 := by decide +kernel
def opts0_38 : List (Nat × Nat) := [(304,3),(305,4),(306,4),(307,5),(308,4),(309,5),(310,5),(311,6)]
def out0_38 : Plain := [((305,4),(4,1)),((306,0),(4,1)),((307,0),(5,1)),((308,1),(4,1)),((309,0),(5,1)),((310,0),(5,1)),((311,0),(6,1))]
theorem part0_38 : opts0_38.flatMap (compactBucket 511 365 false 0 gs0) = out0_38 := by decide +kernel
def opts0_39 : List (Nat × Nat) := [(312,4),(313,5),(314,5),(315,6),(316,5),(317,6),(318,6),(319,7)]
def out0_39 : Plain := [((313,0),(5,1)),((314,0),(5,1)),((315,0),(6,1)),((316,1),(5,1)),((317,0),(6,1)),((318,0),(6,1)),((319,0),(7,1))]
theorem part0_39 : opts0_39.flatMap (compactBucket 511 365 false 0 gs0) = out0_39 := by decide +kernel
def opts0_40 : List (Nat × Nat) := [(320,2),(321,3),(322,3),(323,4),(324,3),(325,4),(326,4),(327,5)]
def out0_40 : Plain := []
theorem part0_40 : opts0_40.flatMap (compactBucket 511 365 false 0 gs0) = out0_40 := by decide +kernel
def opts0_41 : List (Nat × Nat) := [(328,3),(329,4),(330,4),(331,5),(332,4),(333,5),(334,5),(335,6)]
def out0_41 : Plain := [((329,0),(4,1)),((330,0),(4,1)),((331,0),(5,1)),((332,1),(4,1)),((333,0),(5,1)),((334,0),(5,1)),((335,0),(6,1))]
theorem part0_41 : opts0_41.flatMap (compactBucket 511 365 false 0 gs0) = out0_41 := by decide +kernel
def opts0_42 : List (Nat × Nat) := [(336,3),(337,4),(338,4),(339,5),(340,4),(341,5),(342,5),(343,6)]
def out0_42 : Plain := [((337,4),(4,1)),((338,0),(4,1)),((339,0),(5,1)),((340,1),(4,1)),((341,0),(5,1)),((342,0),(5,1)),((343,0),(6,1))]
theorem part0_42 : opts0_42.flatMap (compactBucket 511 365 false 0 gs0) = out0_42 := by decide +kernel
def opts0_43 : List (Nat × Nat) := [(344,4),(345,5),(346,5),(347,6),(348,5),(349,6),(350,6),(351,7)]
def out0_43 : Plain := [((345,0),(5,1)),((346,0),(5,1)),((347,0),(6,1)),((348,1),(5,1)),((349,0),(6,1)),((350,0),(6,1)),((351,0),(7,1))]
theorem part0_43 : opts0_43.flatMap (compactBucket 511 365 false 0 gs0) = out0_43 := by decide +kernel
def opts0_44 : List (Nat × Nat) := [(352,3),(353,4),(354,4),(355,5),(356,4),(357,5),(358,5),(359,6)]
def out0_44 : Plain := [((353,12),(4,1)),((354,8),(4,1)),((355,8),(5,1)),((356,1),(4,1)),((357,0),(5,1)),((358,0),(5,1)),((359,0),(6,1))]
theorem part0_44 : opts0_44.flatMap (compactBucket 511 365 false 0 gs0) = out0_44 := by decide +kernel
def opts0_45 : List (Nat × Nat) := [(360,4),(361,5),(362,5),(363,6),(364,5),(365,6),(366,6),(367,7)]
def out0_45 : Plain := [((361,0),(5,1)),((362,0),(5,1)),((363,0),(6,1)),((364,1),(5,1)),((365,0),(6,1)),((366,0),(6,1)),((367,0),(7,1))]
theorem part0_45 : opts0_45.flatMap (compactBucket 511 365 false 0 gs0) = out0_45 := by decide +kernel
def opts0_46 : List (Nat × Nat) := [(368,4),(369,5),(370,5),(371,6),(372,5),(373,6),(374,6),(375,7)]
def out0_46 : Plain := [((369,4),(5,1)),((370,0),(5,1)),((371,0),(6,1)),((372,1),(5,1)),((373,0),(6,1)),((374,0),(6,1)),((375,0),(7,1))]
theorem part0_46 : opts0_46.flatMap (compactBucket 511 365 false 0 gs0) = out0_46 := by decide +kernel
def opts0_47 : List (Nat × Nat) := [(376,5),(377,6),(378,6),(379,7),(380,6),(381,7),(382,7),(383,8)]
def out0_47 : Plain := [((377,0),(6,1)),((378,0),(6,1)),((379,0),(7,1)),((380,1),(6,1)),((381,0),(7,1)),((382,0),(7,1)),((383,0),(8,1))]
theorem part0_47 : opts0_47.flatMap (compactBucket 511 365 false 0 gs0) = out0_47 := by decide +kernel
def opts0_48 : List (Nat × Nat) := [(384,2),(385,3),(386,3),(387,4),(388,3),(389,4),(390,4),(391,5)]
def out0_48 : Plain := []
theorem part0_48 : opts0_48.flatMap (compactBucket 511 365 false 0 gs0) = out0_48 := by decide +kernel
def opts0_49 : List (Nat × Nat) := [(392,3),(393,4),(394,4),(395,5),(396,4),(397,5),(398,5),(399,6)]
def out0_49 : Plain := [((393,32),(4,1)),((394,32),(4,1)),((395,32),(5,1)),((396,33),(4,1)),((397,32),(5,1)),((398,32),(5,1)),((399,32),(6,1))]
theorem part0_49 : opts0_49.flatMap (compactBucket 511 365 false 0 gs0) = out0_49 := by decide +kernel
def opts0_50 : List (Nat × Nat) := [(400,3),(401,4),(402,4),(403,5),(404,4),(405,5),(406,5),(407,6)]
def out0_50 : Plain := [((401,4),(4,1)),((402,0),(4,1)),((403,0),(5,1)),((404,1),(4,1)),((405,0),(5,1)),((406,0),(5,1)),((407,0),(6,1))]
theorem part0_50 : opts0_50.flatMap (compactBucket 511 365 false 0 gs0) = out0_50 := by decide +kernel
def opts0_51 : List (Nat × Nat) := [(408,4),(409,5),(410,5),(411,6),(412,5),(413,6),(414,6),(415,7)]
def out0_51 : Plain := [((409,0),(5,1)),((410,0),(5,1)),((411,0),(6,1)),((412,1),(5,1)),((413,0),(6,1)),((414,0),(6,1)),((415,0),(7,1))]
theorem part0_51 : opts0_51.flatMap (compactBucket 511 365 false 0 gs0) = out0_51 := by decide +kernel
def opts0_52 : List (Nat × Nat) := [(416,3),(417,4),(418,4),(419,5),(420,4),(421,5),(422,5),(423,6)]
def out0_52 : Plain := [((417,12),(4,1)),((418,8),(4,1)),((419,8),(5,1)),((420,1),(4,1)),((421,0),(5,1)),((422,0),(5,1)),((423,0),(6,1))]
theorem part0_52 : opts0_52.flatMap (compactBucket 511 365 false 0 gs0) = out0_52 := by decide +kernel
def opts0_53 : List (Nat × Nat) := [(424,4),(425,5),(426,5),(427,6),(428,5),(429,6),(430,6),(431,7)]
def out0_53 : Plain := [((425,0),(5,1)),((426,0),(5,1)),((427,0),(6,1)),((428,1),(5,1)),((429,0),(6,1)),((430,0),(6,1)),((431,0),(7,1))]
theorem part0_53 : opts0_53.flatMap (compactBucket 511 365 false 0 gs0) = out0_53 := by decide +kernel
def opts0_54 : List (Nat × Nat) := [(432,4),(433,5),(434,5),(435,6),(436,5),(437,6),(438,6),(439,7)]
def out0_54 : Plain := [((433,4),(5,1)),((434,0),(5,1)),((435,0),(6,1)),((436,1),(5,1)),((437,0),(6,1)),((438,0),(6,1)),((439,0),(7,1))]
theorem part0_54 : opts0_54.flatMap (compactBucket 511 365 false 0 gs0) = out0_54 := by decide +kernel
def opts0_55 : List (Nat × Nat) := [(440,5),(441,6),(442,6),(443,7),(444,6),(445,7),(446,7),(447,8)]
def out0_55 : Plain := [((441,0),(6,1)),((442,0),(6,1)),((443,0),(7,1)),((444,1),(6,1)),((445,0),(7,1)),((446,0),(7,1)),((447,0),(8,1))]
theorem part0_55 : opts0_55.flatMap (compactBucket 511 365 false 0 gs0) = out0_55 := by decide +kernel
def opts0_56 : List (Nat × Nat) := [(448,3),(449,4),(450,4),(451,5),(452,4),(453,5),(454,5),(455,6)]
def out0_56 : Plain := []
theorem part0_56 : opts0_56.flatMap (compactBucket 511 365 false 0 gs0) = out0_56 := by decide +kernel
def opts0_57 : List (Nat × Nat) := [(456,4),(457,5),(458,5),(459,6),(460,5),(461,6),(462,6),(463,7)]
def out0_57 : Plain := [((457,0),(5,1)),((458,0),(5,1)),((459,0),(6,1)),((460,1),(5,1)),((461,0),(6,1)),((462,0),(6,1)),((463,0),(7,1))]
theorem part0_57 : opts0_57.flatMap (compactBucket 511 365 false 0 gs0) = out0_57 := by decide +kernel
def opts0_58 : List (Nat × Nat) := [(464,4),(465,5),(466,5),(467,6),(468,5),(469,6),(470,6),(471,7)]
def out0_58 : Plain := [((465,4),(5,1)),((466,0),(5,1)),((467,0),(6,1)),((468,1),(5,1)),((469,0),(6,1)),((470,0),(6,1)),((471,0),(7,1))]
theorem part0_58 : opts0_58.flatMap (compactBucket 511 365 false 0 gs0) = out0_58 := by decide +kernel
def opts0_59 : List (Nat × Nat) := [(472,5),(473,6),(474,6),(475,7),(476,6),(477,7),(478,7),(479,8)]
def out0_59 : Plain := [((473,0),(6,1)),((474,0),(6,1)),((475,0),(7,1)),((476,1),(6,1)),((477,0),(7,1)),((478,0),(7,1)),((479,0),(8,1))]
theorem part0_59 : opts0_59.flatMap (compactBucket 511 365 false 0 gs0) = out0_59 := by decide +kernel
def opts0_60 : List (Nat × Nat) := [(480,4),(481,5),(482,5),(483,6),(484,5),(485,6),(486,6),(487,7)]
def out0_60 : Plain := [((481,12),(5,1)),((482,8),(5,1)),((483,8),(6,1)),((484,1),(5,1)),((485,0),(6,1)),((486,0),(6,1)),((487,0),(7,1))]
theorem part0_60 : opts0_60.flatMap (compactBucket 511 365 false 0 gs0) = out0_60 := by decide +kernel
def opts0_61 : List (Nat × Nat) := [(488,5),(489,6),(490,6),(491,7),(492,6),(493,7),(494,7),(495,8)]
def out0_61 : Plain := [((489,0),(6,1)),((490,0),(6,1)),((491,0),(7,1)),((492,1),(6,1)),((493,0),(7,1)),((494,0),(7,1)),((495,0),(8,1))]
theorem part0_61 : opts0_61.flatMap (compactBucket 511 365 false 0 gs0) = out0_61 := by decide +kernel
def opts0_62 : List (Nat × Nat) := [(496,5),(497,6),(498,6),(499,7),(500,6),(501,7),(502,7),(503,8)]
def out0_62 : Plain := [((497,4),(6,1)),((498,0),(6,1)),((499,0),(7,1)),((500,1),(6,1)),((501,0),(7,1)),((502,0),(7,1)),((503,0),(8,1))]
theorem part0_62 : opts0_62.flatMap (compactBucket 511 365 false 0 gs0) = out0_62 := by decide +kernel
def opts0_63 : List (Nat × Nat) := [(504,6),(505,7),(506,7),(507,8),(508,7),(509,8),(510,8),(511,9)]
def out0_63 : Plain := [((505,0),(7,1)),((506,0),(7,1)),((507,0),(8,1)),((508,1),(7,1)),((509,0),(8,1)),((510,0),(8,1)),((511,0),(9,1))]
theorem part0_63 : opts0_63.flatMap (compactBucket 511 365 false 0 gs0) = out0_63 := by decide +kernel
theorem opt0 : opts 9 511 false = opts0_0 ++ opts0_1 ++ opts0_2 ++ opts0_3 ++ opts0_4 ++ opts0_5 ++ opts0_6 ++ opts0_7 ++ opts0_8 ++ opts0_9 ++ opts0_10 ++ opts0_11 ++ opts0_12 ++ opts0_13 ++ opts0_14 ++ opts0_15 ++ opts0_16 ++ opts0_17 ++ opts0_18 ++ opts0_19 ++ opts0_20 ++ opts0_21 ++ opts0_22 ++ opts0_23 ++ opts0_24 ++ opts0_25 ++ opts0_26 ++ opts0_27 ++ opts0_28 ++ opts0_29 ++ opts0_30 ++ opts0_31 ++ opts0_32 ++ opts0_33 ++ opts0_34 ++ opts0_35 ++ opts0_36 ++ opts0_37 ++ opts0_38 ++ opts0_39 ++ opts0_40 ++ opts0_41 ++ opts0_42 ++ opts0_43 ++ opts0_44 ++ opts0_45 ++ opts0_46 ++ opts0_47 ++ opts0_48 ++ opts0_49 ++ opts0_50 ++ opts0_51 ++ opts0_52 ++ opts0_53 ++ opts0_54 ++ opts0_55 ++ opts0_56 ++ opts0_57 ++ opts0_58 ++ opts0_59 ++ opts0_60 ++ opts0_61 ++ opts0_62 ++ opts0_63 := by decide +kernel
theorem out_eq0 : out0_0 ++ out0_1 ++ out0_2 ++ out0_3 ++ out0_4 ++ out0_5 ++ out0_6 ++ out0_7 ++ out0_8 ++ out0_9 ++ out0_10 ++ out0_11 ++ out0_12 ++ out0_13 ++ out0_14 ++ out0_15 ++ out0_16 ++ out0_17 ++ out0_18 ++ out0_19 ++ out0_20 ++ out0_21 ++ out0_22 ++ out0_23 ++ out0_24 ++ out0_25 ++ out0_26 ++ out0_27 ++ out0_28 ++ out0_29 ++ out0_30 ++ out0_31 ++ out0_32 ++ out0_33 ++ out0_34 ++ out0_35 ++ out0_36 ++ out0_37 ++ out0_38 ++ out0_39 ++ out0_40 ++ out0_41 ++ out0_42 ++ out0_43 ++ out0_44 ++ out0_45 ++ out0_46 ++ out0_47 ++ out0_48 ++ out0_49 ++ out0_50 ++ out0_51 ++ out0_52 ++ out0_53 ++ out0_54 ++ out0_55 ++ out0_56 ++ out0_57 ++ out0_58 ++ out0_59 ++ out0_60 ++ out0_61 ++ out0_62 ++ out0_63=s1 := by decide +kernel
theorem local0 : compactStep 9 511 365 false 0 gs0=s1 := by
  unfold compactStep
  rw [opt0]
  simp only [List.flatMap_append, part0_0, part0_1, part0_2, part0_3, part0_4, part0_5, part0_6, part0_7, part0_8, part0_9, part0_10, part0_11, part0_12, part0_13, part0_14, part0_15, part0_16, part0_17, part0_18, part0_19, part0_20, part0_21, part0_22, part0_23, part0_24, part0_25, part0_26, part0_27, part0_28, part0_29, part0_30, part0_31, part0_32, part0_33, part0_34, part0_35, part0_36, part0_37, part0_38, part0_39, part0_40, part0_41, part0_42, part0_43, part0_44, part0_45, part0_46, part0_47, part0_48, part0_49, part0_50, part0_51, part0_52, part0_53, part0_54, part0_55, part0_56, part0_57, part0_58, part0_59, part0_60, part0_61, part0_62, part0_63]
  exact out_eq0
theorem step0 (q:PerforatedGridProofStripRows.Key) : get (step 9 511 365 false 0 s0) q=get s1 q := by
  have h:=compact_exact_pack 9 511 365 false 0 gs0 s0 groupsGood0 groupsPerm0 q
  rw [local0] at h
  exact h.symm
#print axioms step0
end PerforatedGridProofStripIndexed3O

end
