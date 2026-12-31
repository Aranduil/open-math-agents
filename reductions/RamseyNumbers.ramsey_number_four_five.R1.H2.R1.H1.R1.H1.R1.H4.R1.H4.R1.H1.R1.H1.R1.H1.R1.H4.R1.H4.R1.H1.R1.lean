import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1

open Finset SimpleGraph
open private Model Model.noK4 Model.noI5 Model.noTri Model.outR Model.adj01 Model.degL Model.degR mkModel feCanon feCanon_eq fsCanon fsCanon_eq ofNat_eq_vertex model_of_compact permOK_of_compact compact_permOK scoreFromPerm_foldl_eq filter_01_card model_not0M model_0AB model_common01 exists_lexmin_orbit Model_comap PermOK scoreFromPerm freeEdgesSym freeEdgeList vertex refuteCubeTree_sound CTree from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_0 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x80000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43] [85] (CTree.leaf 2 2 3 63 1 3 [0x2ae0000015d00000004] [0xe5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_1 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080020000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x0 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85, 29] [] (CTree.leaf 8 8 255 63 55 40 [0x5a6810005e4810005a4810005e2810, 0x5e2718005e2618005e2910005e6810, 0x5e6718005a6718005e4718005a4718, 0x526520005e452000564520005e2520, 0x5a472000564720005e6520005a6520, 0x5e6720005a672000526720005e4720, 0x5e6920005e4920005e292000568720, 0x5e2828005e6628005e4628005e2628, 0x526828005e4828005a482800564828, 0x564838005e2838005e6828005a6828, 0x568838005e683800526838005e4838, 0xb9462010b9062010b10620109106201, 0xb98820109988201091882010bd86201, 0xb9ca2010b1ca201099ca201091ca201, 0x9a08301092083010b9cc201091cc201, 0xba4a30109a4a3010924a3010ba08301, 0x945040109a0c4010920c4010ba50301, 0xb5504010ac504010a45040109c50401, 0xb5224010ace24010a4a240109ca2401, 0xba4e50109a4e5010924e5010b562401, 0xac4e5010a44e50109c4e5010944e501, 0xace25010a4a250109ca250109c8e501, 0xba506010ba4e6010b5625010b522501, 0xb5627010ace27010a4a270109ca2701, 0xace28010a4a280109ca28010bda8701, 0x1c0000000c0bdaa8010bda8801, 0x6c0000005c0000003c0000002c, 0x144000001340000011c0000007c, 0x18c0000017c0000016c00000154, 0x27c00000264000002440000022c, 0x3540000033c0000029c0000028c, 0x39c0000038c0000037400000364, 0x3f4000003e4000003d4000003bc, 0x15d0000056c0000055c00000554, 0xed000002ad] [0x1d7007494a6f124158561c1e4f3f423216216166170b022e0200896e1d704912561e23426f008a886e6f6e008a886e6e008a887b7c7b008a897b7b0088896767, 0xd2e451218550b00262b552e006e705651122627450b008a8509008988383a071d2f020f56570b124333262441651b25043e4e3731090400383a1f0b0088896e, 0xb0d00090b0f0d411a4912181c4f0b006e0f2320704944121827520d000b1b0d4912184f551c4120290b00200d4420006e705649121b00154e1b410b0b000b20, 0x6008988677b040d070834687d0c494a18525d5f100a5359573b191122284804008967887b040d087d68073415515d5e180c4b3c0e2b2a5a5865250c00042f30, 0x410f0b0200891d561f1226430b008a047b0688890a07085c7d010b155d182b450a0088670a0868494a180b0b00525f10535919114d0b0006400b0a00048a0906, 0x9505b1d073d0170717273747e7f80818283265652581e230e84634d392a14610b006e068988028a045b073d01501d704b452656580e0a008889060a505b0702, 0x26e048a505b071d3d70010a494a442356571002006e09068988028a045b073d01501d70717273740a0b6462235156572810605f4c170a007b6e028a04890688, 0x8a04060267888901440329322d35236d406c0868696b6a01000b098709008a09860900078a04010b0009880a760a008a88750a00068889415c070700068889, 0x78797a010c0100510c0c000a898a0207090b7778797a5d5e2b456462162146542c0c000a898a020701090b7778797a2963622b525f241353472c010009070101, 0x107022901000301350100050701230100050407030300050b62050004020701052b26360500010640010001880208010001676801000a097701010009898a0b, 0x5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_2 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x2000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85] [29, 99] (CTree.leaf 3 3 7 63 3 4 [0x15d0000001c0000000c089ca201, 0x31e000000ee000002ad] [0x1ca644a90dc9]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_3 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x20000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [29] [43] (CTree.leaf 2 2 3 63 1 3 [0xed0000015e00000224] [0xb5]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_4 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x0 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x200080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [] [43, 29, 57] (CTree.leaf 2 3 7 63 1 4 [0x1ce000000ee0000015e08906201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_5 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x800000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57] [43, 29, 71] (CTree.leaf 2 3 7 63 1 4 [0x23e000000ee0000015e08946201] [0x3509]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_6 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x800200000000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x80000000000000000000080020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [57, 71] [43, 29, 127] (CTree.leaf 6 6 63 63 37 18 [0x568910005a691000526910005a4910, 0x944620100526618005a461800564618, 0x944c201089cc2010b4462010ac46201, 0xa4a220109ca22010b44c2010ac4c201, 0xb4523010a45230109c5230108a50301, 0xa45260109c526010b5623010b522301, 0xace29010b5626010b5226010b452601, 0x14c0000013c000001240b522901, 0x194000001840000017400000164, 0x344000001d4000001cc000001ac, 0x3a4000003840000036c0000035c, 0x3f4000003ec000003cc000003b4, 0x5ac0000058c0000057400000564, 0x1cd000000ee0000015e000005b4, 0x3fe0000023d] [0xa2001ee9f99e00b45e95e00b45e91e01fe9e8de036e914407f72cb03a7a27c0e397a1780e397a0780df679f780df679e, 0x28e808306280db77de2ce2a7c068002f6eaf2c02d1e6e2c08112ed2c083a7ec800839e2b8008382ea800836de98007f7, 0x367fadde2d47590909f018b001dcf38078b38ad9fea7c350546460403b7eb4380391e33380391e32380eb7c4e0367f7, 0x1d868219c58414d040e9f2c8077d9354219c6c41492400777cc040076dc820007740b003e9f5c3003eb648a00a3832c3, 0x283381040eb62c805fdc9]) (by decide) (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem inl_7 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model 944204 236192 G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ → scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit 0x80000008002000000000080000000000 x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit 0x40000000000000000000000000000000020000000 x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2))) : False :=
  refuteCubeTree_sound hM hMin hCube [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 2, 5, 1, 3, 6, 7], [1, 0, 3, 2, 7, 6, 5, 4], [1, 7, 3, 6, 0, 2, 5, 4], [4, 0, 5, 2, 7, 6, 3, 1], [4, 7, 5, 6, 0, 2, 3, 1], [7, 1, 6, 3, 4, 5, 2, 0], [7, 4, 6, 5, 1, 3, 2, 0]] [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 4, 3, 6, 5]] [[0, 1, 2, 3, 4, 5, 6], [0, 2, 1, 4, 3, 5, 6]] [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (1,2), (1,3), (2,1)] [43, 85, 99, 127] [29, 162] (CTree.leaf 7 7 127 63 87 26 [0x526d50005e4d50005a4d5000564d50, 0x564e5000568d50005e6d50005a6d50, 0x5a6e5000526e50005e4e50005a4e50, 0x5e2f58005e2c5800568e50005e6e50, 0x5e4f68005a4f6800564f6800565060, 0x568f68005e6f68005a6f6800526f68, 0x527068005e5068005a506800565068, 0x564f7000569068005e7068005a7068, 0x5a6f7000526f70005e4f70005a4f70, 0x5a50700056507000568f70005e6f70, 0x5e7070005a707000527070005e5070, 0x5a902000429020004308200569070, 0x632820005b2820004b28200043282, 0x65a8200065282000542820004c282, 0x65b020005cb02000543020004c302, 0x6a18a0003a18a0006e5820006e502, 0x4ba1a00043a1a0006a1920003a192, 0x4c39a00063a1a0005ba1a00053a1a, 0x65b9a0006539a0005cb9a0005439a, 0x65ba2000653a20005cba20004c3a2, 0x6532a0005cb2a0005432a0004c32a, 0x6e52a00065baa0005cbaa00065b2a, 0x7740006e5b20006e5320006e5aa, 0x7ac000007a40000079c00000784, 0x8a40000088c000007d4000007c4, 0x8e4000008d4000008bc000008b4, 0xaa40000091400000904000008ec, 0x516] [0x2764900b92a41284036dc8648a59424e3920088a0f28020bf850078f01736bf7e02e6d830405db9b6fc38602e6dbb7ae80b9b6edd01b6e5c, 0x2525fb2081433d7e02e129308e9c3d69f8029973672801fc12990a007f071940040b1300fecd7204cbc020036a24b349808773692291a620, 0x5400f2c1f0005cda755c75602e6d871903f1e8aca19f0a6132525940081453d7e036dc870a320984c949a6c96a708ea000db721c28c82613, 0xd3aa08082b07ac01b54ac9ab005c367a44101b6e2b93126ec0901e8a0c3e000b9b76449a144c780036dcbb1314dc185580db715c0b471545, 0x41363a1af64a221e7ad28d6ba09401736c384aa720804a49c2676b5a28b35ae833406db90c949851a6202758a3f5474e40b4b35ae82fc068, 0x7e4a4c2b241132a63c21f0c71e891202e43da84a3f252611c50d2a1530ca98c4f38e00b8509498471d043801cec3802e6d864a4c25472740, 0x4f4500bb7c18a1e0c05cdb0e11292fca09a11d013654c2053e9deba0c2878901736c328fc94984844a0313ac221e5d90418dc480b90d094, 0xa34d39301b6189b91e84f21559881cc5b1a9124a9201b6189a13d6a7a4c51c0200368987723d014c5627b674d4814036dc8f3f640542e403, 0x88ac2492002e6d8624547a13c9132c422334620736100368987723d0244ca27630042a712011201b61dc13409138f5599d112189a28004c3, 0x8e2828b7a3c68b00a990b0a19e8b01b6e0a2a109474831b8a00582b724036dc8b2d18b2c15b8a01b44c3a13c42614c5b271cec808017368b, 0xc3478801b6e09050e24a90300bd50646db1e6c180b8218ca91b01817c3008054c68ec142006db93e388d8405c80609e8201736cf11b0840, 0x9064ddb1600482862886c62a138eb6ed60d002456c6ad858a01736a388acac916036dc120a18311395c092c5b284e98adba6b0500040c63d, 0x62a178b4e463073ec2a181600482877056c62a1adb58a5d8f0f28a97b02c00adb7228a002858a017016d862486c6ac45a81b3a324b094797, 0xb6b14d31e6034c7a1418016040808608509b9b424495206010e6543c0200482db0ee0ad8d58a816927444e5adcc581dd8b0024143b9b456c, 0x9014007060920300176dc881c0060228c010016e4a0c0008a065428006104b5060020112d808007b0200da241431570083113a0316ca1395, 0x830a0aa81001218250080050c10c8500104b108002dc]) (by decide) (by decide +kernel)

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,236192)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x40000000080000008002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x20000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,236192)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x8002000000000080000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80000000000000000000000020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,236192)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000002000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x80020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let c : Nat → Fin 24 := Fin.ofNat 24
  let a := fun x y => G.Adj (c x) (c y)
  let L := univ.filter fun v : Fin 24 => v.1 < 10
  let R := univ.filter fun v : Fin 24 => 10 ≤ v.1
  let fc := fun (v : Fin 24) S => (S.filter (G.Adj v)).card
  let eb := fun w x y : Nat => (x != y) && w.testBit (max x y * (max x y - 1) / 2 + min x y)
  let r := List.range; let g := fun k n => (r n).map (k + ·)
  let bk := [(2,8,11836064),(10,7,944204),(17,7,236192)]
  let fe := (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))
  let m := g 2 8 ++ [1]
  let sc : Equiv.Perm (Fin 24) → Nat := fun s => ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v => let x := min u v; let y := max u v; if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups.foldl (fun q p => 2 * q + if G.Adj (s (c p.1)) (s (c p.2)) then 1 else 0) 0
  (∀ S ⊆ L, ¬G.IsNClique 3 S) → (∀ S ⊆ R, ¬Gᶜ.IsNClique 4 S) → a 0 1 →
  (∀ i < 8, ¬a 0 (2 + i)) → (∀ i < 7, a 0 (10 + i) ∧ ¬a 0 (17 + i)) →
  (∀ v ∈ L, fc v L ≤ 4 ∧ fc v R ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ fc u R ∧ 2 ≤ fc u L ∧ fc u L ≤ 8 ∧ 8 ≤ G.degree u) →
  fc 1 (R.filter (G.Adj 0)) ≤ 3 →
  (∀ p ∈ bk, ∀ i j : Fin p.2.1, i < j → (a (p.1 + i.1) (p.1 + j.1) ↔ eb p.2.2 i.1 j.1 = true)) →
  (∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 → let t := fun x => (s (c x)).1
    (∀ p ∈ bk, (∀ i : Fin p.2.1, p.1 ≤ t (p.1 + i.1) ∧ t (p.1 + i.1) < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1, eb p.2.2 i.1 j.1 = eb p.2.2 (t (p.1 + i.1) - p.1) (t (p.1 + j.1) - p.1)) →
    sc 1 ≤ sc s) →
  (∀ x ∈ fe.zipIdx, (Nat.testBit 0x80000000000000800200000000000000 x.2 = true → a x.1.1 x.1.2) ∧ (Nat.testBit 0x2000000000080020000000 x.2 = true → ¬a x.1.1 x.1.2)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  classical
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  simp only [List.mem_singleton] at hw; subst hw
  have hM : Model 944204 236192 G := mkModel 944204 236192 G hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model 944204 236192 G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK 944204 236192 τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have hg1 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    have hg2 : ∀ (xs : List (Nat × Nat)) (acc : Nat), scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
      intro xs; induction xs with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [scoreFromPerm]; exact ih _
    rw [hg1 freeEdgesSym 0, hg2 freeEdgesSym 0]; exact h1
  have hMinC : ∀ s : Equiv.Perm (Fin 24), s 0 = 0 → s 1 = 1 →
      (∀ p ∈ [(2,8,11836064),(10,7,944204),(17,7,236192)],
        (∀ i : Fin p.2.1, p.1 ≤ (s (Fin.ofNat 24 (p.1 + i.1))).1 ∧ (s (Fin.ofNat 24 (p.1 + i.1))).1 < p.1 + p.2.1) ∧
        ∀ i j : Fin p.2.1,
          ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) =
          ((((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) != ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)) &&
            p.2.2.testBit (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) *
              (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) - 1) / 2 +
              min ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)))) →
      scoreFromPerm G' 1 0 fsCanon ≤ scoreFromPerm G' s 0 fsCanon := by
    intro s hs0 hs1 hblk
    rw [fsCanon_eq]; exact hMin' s (permOK_of_compact hs0 hs1 hblk)
  by_cases he_1 : G'.Adj (vertex 3) (vertex 17)
  ·
    by_cases he_2 : G'.Adj (vertex 6) (vertex 17)
    ·
      by_cases he_3 : G'.Adj (vertex 2) (vertex 17)
      ·
        refine inl_1 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080020000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x0 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080020000000 y.2 = true → y.2 ∈ ([43, 85, 29] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · have hm := htp x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (6, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_2
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (2, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_3
            cases hm
          · cases (htn x hx ht)
        )
      ·
        by_cases he_4 : G'.Adj (vertex 7) (vertex 17)
        ·
          by_cases he_5 : G'.Adj (vertex 9) (vertex 17)
          ·
            by_cases he_6 : G'.Adj (vertex 14) (vertex 17)
            ·
              refine h1 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
                (model_not0M hM')
                (model_0AB hM')
                (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
                (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
                (model_common01 hM')
                (model_of_compact hM')
                (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                (by
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000080000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99, 127, 162] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (7, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (14, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_6
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                    cases hm
                )
            ·
              refine inl_7 hM' hMin' (by
                change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x80000008002000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x40000000000000000000000000000000020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000008002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99, 127] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x40000000000000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 162] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (7, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_4
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_5
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (14, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 162 → y.1 = (14, 17) := by decide +kernel
                      exact hdet x hx heq
                    rw [hxy]; exact he_6
                  cases hm
              )
          ·
            refine h2 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
              (model_not0M hM')
              (model_0AB hM')
              (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
              (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
              (model_common01 hM')
              (model_of_compact hM')
              (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
              (by
                have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8002000000000080000000000 y.2 = true → y.2 ∈ ([43, 85, 99] : List Nat) := by decide +kernel
                have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000000020000000 y.2 = true → y.2 ∈ ([29, 127] : List Nat) := by decide +kernel
                intro x hx
                refine ⟨fun ht => ?_, fun ht => ?_⟩
                · have hm := htp x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (3, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (6, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_2
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (7, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_4
                  cases hm
                · have hm := htn x hx ht
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (2, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_3
                  rcases List.mem_cons.mp hm with heq | hm
                  · have hxy : x.1 = (9, 17) := by
                      have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                      exact hdet x hx heq
                    dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_5
                  cases hm
              )
        ·
          refine inl_2 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x2000000000080000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x8000000000000000020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080000000000 y.2 = true → y.2 ∈ ([43, 85] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x8000000000000000020000000 y.2 = true → y.2 ∈ ([29, 99] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (6, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_2
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_3
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (7, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 99 → y.1 = (7, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_4
              cases hm
          )
    ·
      refine inl_0 hM' hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x80000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x2000000000000000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000000000000000 y.2 = true → y.2 ∈ ([85] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_1
          cases hm
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (6, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_2
          cases hm
      )
  ·
    by_cases he_7 : G'.Adj (vertex 2) (vertex 17)
    ·
      refine inl_3 hM' hMin' (by
        change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x20000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80000000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
        have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x20000000 y.2 = true → y.2 ∈ ([29] : List Nat) := by decide +kernel
        have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000 y.2 = true → y.2 ∈ ([43] : List Nat) := by decide +kernel
        intro x hx
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have hm := htp x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (2, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_7
          cases hm
        · have hm := htn x hx ht
          rcases List.mem_cons.mp hm with heq | hm
          · have hxy : x.1 = (3, 17) := by
              have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
              exact hdet x hx heq
            rw [hxy]; exact he_1
          cases hm
      )
    ·
      by_cases he_8 : G'.Adj (vertex 4) (vertex 17)
      ·
        by_cases he_9 : G'.Adj (vertex 5) (vertex 17)
        ·
          by_cases he_10 : G'.Adj (vertex 9) (vertex 17)
          ·
            by_cases he_11 : G'.Adj (vertex 6) (vertex 17)
            ·
              refine h3 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
                (model_not0M hM')
                (model_0AB hM')
                (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
                (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
                (model_common01 hM')
                (model_of_compact hM')
                (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                (by
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000002000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127, 85] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80020000000 y.2 = true → y.2 ∈ ([43, 29] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (4, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (5, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_9
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_10
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_11
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                    cases hm
                )
            ·
              refine h4 G' (Model.noK4 hM') (Model.noI5 hM') (Model.noTri hM') (Model.outR hM') (Model.adj01 hM')
                (model_not0M hM')
                (model_0AB hM')
                (fun v hv => Model.degL hM' v (Finset.mem_filter.mp hv).2)
                (fun u hu => Model.degR hM' u (Finset.mem_filter.mp hu).2)
                (model_common01 hM')
                (model_of_compact hM')
                (fun s hs0 hs1 hblk => by dsimp only; rw [← scoreFromPerm_foldl_eq, ← scoreFromPerm_foldl_eq]; exact hMinC s hs0 hs1 hblk)
                (by
                  have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000800200000000000000 y.2 = true → y.2 ∈ ([57, 71, 127] : List Nat) := by decide +kernel
                  have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x2000000000080020000000 y.2 = true → y.2 ∈ ([43, 29, 85] : List Nat) := by decide +kernel
                  intro x hx
                  refine ⟨fun ht => ?_, fun ht => ?_⟩
                  · have hm := htp x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (4, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_8
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (5, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_9
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (9, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_10
                    cases hm
                  · have hm := htn x hx ht
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (3, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_1
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (2, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_7
                    rcases List.mem_cons.mp hm with heq | hm
                    · have hxy : x.1 = (6, 17) := by
                        have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 85 → y.1 = (6, 17) := by decide +kernel
                        exact hdet x hx heq
                      dsimp only; rw [ofNat_eq_vertex, ofNat_eq_vertex, hxy]; exact he_11
                    cases hm
                )
          ·
            refine inl_6 hM' hMin' (by
              change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x800200000000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x80000000000000000000080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
              have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800200000000000000 y.2 = true → y.2 ∈ ([57, 71] : List Nat) := by decide +kernel
              have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x80000000000000000000080020000000 y.2 = true → y.2 ∈ ([43, 29, 127] : List Nat) := by decide +kernel
              intro x hx
              refine ⟨fun ht => ?_, fun ht => ?_⟩
              · have hm := htp x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (4, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_8
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (5, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_9
                cases hm
              · have hm := htn x hx ht
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (3, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_1
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (2, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_7
                rcases List.mem_cons.mp hm with heq | hm
                · have hxy : x.1 = (9, 17) := by
                    have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 127 → y.1 = (9, 17) := by decide +kernel
                    exact hdet x hx heq
                  rw [hxy]; exact he_10
                cases hm
            )
        ·
          refine inl_5 hM' hMin' (by
            change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x200000000000000 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x800000080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
            have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x200000000000000 y.2 = true → y.2 ∈ ([57] : List Nat) := by decide +kernel
            have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x800000080020000000 y.2 = true → y.2 ∈ ([43, 29, 71] : List Nat) := by decide +kernel
            intro x hx
            refine ⟨fun ht => ?_, fun ht => ?_⟩
            · have hm := htp x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (4, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_8
              cases hm
            · have hm := htn x hx ht
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (3, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_1
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (2, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_7
              rcases List.mem_cons.mp hm with heq | hm
              · have hxy : x.1 = (5, 17) := by
                  have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 71 → y.1 = (5, 17) := by decide +kernel
                  exact hdet x hx heq
                rw [hxy]; exact he_9
              cases hm
          )
      ·
        refine inl_4 hM' hMin' (by
          change ∀ x ∈ feCanon.zipIdx, (Nat.testBit 0x0 x.2 = true → G'.Adj (vertex x.1.1) (vertex x.1.2)) ∧ (Nat.testBit 0x200080020000000 x.2 = true → ¬ G'.Adj (vertex x.1.1) (vertex x.1.2))
          have htp : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x0 y.2 = true → y.2 ∈ ([] : List Nat) := by decide +kernel
          have htn : ∀ y ∈ feCanon.zipIdx, Nat.testBit 0x200080020000000 y.2 = true → y.2 ∈ ([43, 29, 57] : List Nat) := by decide +kernel
          intro x hx
          refine ⟨fun ht => ?_, fun ht => ?_⟩
          · cases (htp x hx ht)
          · have hm := htn x hx ht
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (3, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 43 → y.1 = (3, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_1
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (2, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 29 → y.1 = (2, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_7
            rcases List.mem_cons.mp hm with heq | hm
            · have hxy : x.1 = (4, 17) := by
                have hdet : ∀ y ∈ feCanon.zipIdx, y.2 = 57 → y.1 = (4, 17) := by decide +kernel
                exact hdet x hx heq
              rw [hxy]; exact he_8
            cases hm
        )

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
