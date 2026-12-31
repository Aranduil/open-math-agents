import OMAReductions.R_oeis_a068696_R1_H2_R1
import Mathlib
open Finset
open OMA.S_oeis_a068696

namespace Cert068696

theorem ckd1 (ν0 : _) (h : Nat.Prime ν0 := by norm_num) :
    Nat.Prime ν0 := h

private def pr_263 := ckd1 263
private def pr_271 := ckd1 271
private def pr_281 := ckd1 281
private def pr_293 := ckd1 293
private def pr_307 := ckd1 307
private def pr_311 := ckd1 311
private def pr_331 := ckd1 331
private def pr_347 := ckd1 347
private def pr_353 := ckd1 353
private def pr_367 := ckd1 367
private def pr_373 := ckd1 373
private def pr_383 := ckd1 383
private def pr_397 := ckd1 397
private def pr_401 := ckd1 401
private def pr_419 := ckd1 419
private def pr_421 := ckd1 421
private def pr_431 := ckd1 431
private def pr_443 := ckd1 443
private def pr_457 := ckd1 457
private def pr_461 := ckd1 461
private def pr_479 := ckd1 479
private def pr_487 := ckd1 487
private def pr_491 := ckd1 491
private def pr_503 := ckd1 503
private def pr_521 := ckd1 521
private def pr_541 := ckd1 541
private def pr_557 := ckd1 557
private def pr_563 := ckd1 563
private def pr_571 := ckd1 571
private def pr_587 := ckd1 587
private def pr_593 := ckd1 593
private def pr_601 := ckd1 601
private def pr_613 := ckd1 613
private def pr_631 := ckd1 631
private def pr_641 := ckd1 641
private def pr_653 := ckd1 653
private def pr_661 := ckd1 661
private def pr_673 := ckd1 673
private def pr_683 := ckd1 683
private def pr_691 := ckd1 691
private def pr_701 := ckd1 701
private def pr_719 := ckd1 719
private def pr_727 := ckd1 727
private def pr_733 := ckd1 733
private def pr_743 := ckd1 743
private def pr_751 := ckd1 751
private def pr_761 := ckd1 761
private def pr_773 := ckd1 773
private def pr_787 := ckd1 787
private def pr_797 := ckd1 797
private def pr_809 := ckd1 809
private def pr_811 := ckd1 811
private def pr_821 := ckd1 821
private def pr_839 := ckd1 839
private def pr_853 := ckd1 853
private def pr_863 := ckd1 863
private def pr_877 := ckd1 877
private def pr_881 := ckd1 881
private def pr_907 := ckd1 907
private def pr_911 := ckd1 911
private def pr_929 := ckd1 929
private def pr_937 := ckd1 937
private def pr_941 := ckd1 941
private def pr_953 := ckd1 953
private def pr_967 := ckd1 967
private def pr_971 := ckd1 971
private def pr_983 := ckd1 983
private def pr_991 := ckd1 991
private def pr_1009 := ckd1 1009
private def pr_1013 := ckd1 1013
private def pr_1021 := ckd1 1021
private def pr_1031 := ckd1 1031
private def pr_1049 := ckd1 1049
private def pr_1051 := ckd1 1051
private def pr_1061 := ckd1 1061
private def pr_1087 := ckd1 1087
private def pr_1091 := ckd1 1091
private def pr_1103 := ckd1 1103
private def pr_1117 := ckd1 1117
private def pr_1123 := ckd1 1123
private def pr_1151 := ckd1 1151
private def pr_1163 := ckd1 1163
private def pr_1171 := ckd1 1171
private def pr_1181 := ckd1 1181
private def pr_1193 := ckd1 1193
private def pr_1201 := ckd1 1201
private def pr_1213 := ckd1 1213
private def pr_1223 := ckd1 1223
private def pr_1231 := ckd1 1231
private def pr_1249 := ckd1 1249
private def pr_1259 := ckd1 1259
private def pr_1277 := ckd1 1277
private def pr_1283 := ckd1 1283
private def pr_1291 := ckd1 1291
private def pr_1301 := ckd1 1301
private def pr_1319 := ckd1 1319
private def pr_1321 := ckd1 1321
private def pr_1361 := ckd1 1361
private def pr_1373 := ckd1 1373
private def pr_1381 := ckd1 1381
private def pr_1399 := ckd1 1399
private def pr_1409 := ckd1 1409
private def pr_1423 := ckd1 1423
private def pr_1433 := ckd1 1433
private def pr_1447 := ckd1 1447
private def pr_1451 := ckd1 1451
private def pr_1471 := ckd1 1471
private def pr_1481 := ckd1 1481
private def pr_1493 := ckd1 1493
private def pr_1511 := ckd1 1511
private def pr_1523 := ckd1 1523
private def pr_1531 := ckd1 1531
private def pr_1543 := ckd1 1543
private def pr_1553 := ckd1 1553
private def pr_1567 := ckd1 1567
private def pr_1571 := ckd1 1571
private def pr_1583 := ckd1 1583
private def pr_1597 := ckd1 1597
private def pr_1601 := ckd1 1601
private def pr_1613 := ckd1 1613
private def pr_1621 := ckd1 1621
private def pr_1637 := ckd1 1637
private def pr_1657 := ckd1 1657
private def pr_1663 := ckd1 1663
private def pr_1693 := ckd1 1693
private def pr_1709 := ckd1 1709
private def pr_1721 := ckd1 1721
private def pr_1733 := ckd1 1733
private def pr_1741 := ckd1 1741
private def pr_1753 := ckd1 1753
private def pr_1777 := ckd1 1777
private def pr_1783 := ckd1 1783
private def pr_1801 := ckd1 1801
private def pr_1811 := ckd1 1811
private def pr_1823 := ckd1 1823
private def pr_1831 := ckd1 1831
private def pr_1847 := ckd1 1847
private def pr_1861 := ckd1 1861
private def pr_1871 := ckd1 1871
private def pr_1889 := ckd1 1889
private def pr_1901 := ckd1 1901
private def pr_1913 := ckd1 1913
private def pr_1931 := ckd1 1931
private def pr_1949 := ckd1 1949
private def pr_1951 := ckd1 1951
private def pr_1973 := ckd1 1973
private def pr_1987 := ckd1 1987
private def pr_1993 := ckd1 1993
private def pr_2003 := ckd1 2003
private def pr_2011 := ckd1 2011
private def pr_2027 := ckd1 2027
private def pr_2039 := ckd1 2039
private def pr_2053 := ckd1 2053
private def pr_2063 := ckd1 2063
private def pr_2081 := ckd1 2081
private def pr_2099 := ckd1 2099
private def pr_2111 := ckd1 2111
private def pr_2129 := ckd1 2129
private def pr_2131 := ckd1 2131
private def pr_2141 := ckd1 2141
private def pr_2153 := ckd1 2153
private def pr_2161 := ckd1 2161
private def pr_2179 := ckd1 2179
private def pr_2203 := ckd1 2203
private def pr_2213 := ckd1 2213
private def pr_2221 := ckd1 2221
private def pr_2237 := ckd1 2237
private def pr_2243 := ckd1 2243
private def pr_2251 := ckd1 2251
private def pr_2267 := ckd1 2267
private def pr_2273 := ckd1 2273
private def pr_2281 := ckd1 2281
private def pr_2293 := ckd1 2293
private def pr_2309 := ckd1 2309
private def pr_2311 := ckd1 2311
private def pr_2333 := ckd1 2333
private def pr_2341 := ckd1 2341
private def pr_2351 := ckd1 2351
private def pr_2371 := ckd1 2371
private def pr_2381 := ckd1 2381
private def pr_2393 := ckd1 2393
private def pr_2411 := ckd1 2411
private def pr_2423 := ckd1 2423
private def pr_2437 := ckd1 2437
private def pr_2441 := ckd1 2441
private def pr_2459 := ckd1 2459
private def pr_2467 := ckd1 2467
private def pr_2473 := ckd1 2473
private def pr_2503 := ckd1 2503
private def pr_2521 := ckd1 2521
private def pr_2531 := ckd1 2531
private def pr_2543 := ckd1 2543
private def pr_2551 := ckd1 2551
private def pr_2579 := ckd1 2579
private def pr_2591 := ckd1 2591
private def pr_2609 := ckd1 2609
private def pr_2617 := ckd1 2617
private def pr_2621 := ckd1 2621
private def pr_2633 := ckd1 2633
private def pr_2647 := ckd1 2647
private def pr_2657 := ckd1 2657
private def pr_2663 := ckd1 2663
private def pr_2671 := ckd1 2671
private def pr_2683 := ckd1 2683
private def pr_2693 := ckd1 2693
private def pr_2707 := ckd1 2707
private def pr_2711 := ckd1 2711
private def pr_2729 := ckd1 2729
private def pr_2731 := ckd1 2731
private def pr_2741 := ckd1 2741
private def pr_2753 := ckd1 2753
private def pr_2767 := ckd1 2767
private def pr_2777 := ckd1 2777
private def pr_2789 := ckd1 2789
private def pr_2791 := ckd1 2791
private def pr_2801 := ckd1 2801
private def pr_2819 := ckd1 2819
private def pr_2833 := ckd1 2833
private def pr_2843 := ckd1 2843
private def pr_2851 := ckd1 2851
private def pr_2861 := ckd1 2861
private def pr_2879 := ckd1 2879
private def pr_2887 := ckd1 2887
private def pr_2897 := ckd1 2897
private def pr_2903 := ckd1 2903
private def pr_2917 := ckd1 2917
private def pr_2927 := ckd1 2927
private def pr_2939 := ckd1 2939
private def pr_2953 := ckd1 2953
private def pr_2963 := ckd1 2963
private def pr_2971 := ckd1 2971
private def pr_2999 := ckd1 2999
private def pr_3001 := ckd1 3001
private def pr_3011 := ckd1 3011
private def pr_3023 := ckd1 3023
private def pr_3037 := ckd1 3037
private def pr_3041 := ckd1 3041
private def pr_3061 := ckd1 3061
private def pr_3079 := ckd1 3079
private def pr_3083 := ckd1 3083
private def pr_3109 := ckd1 3109
private def pr_3119 := ckd1 3119
private def pr_3121 := ckd1 3121
private def pr_3137 := ckd1 3137
private def pr_3163 := ckd1 3163
private def pr_3181 := ckd1 3181
private def pr_3191 := ckd1 3191
private def pr_3203 := ckd1 3203
private def pr_3217 := ckd1 3217
private def pr_3221 := ckd1 3221
private def pr_3251 := ckd1 3251
private def pr_5113 := ckd1 5113
private def pr_5323 := ckd1 5323
private def pr_6211 := ckd1 6211
private def pr_8419 := ckd1 8419
private def pr_8923 := ckd1 8923
private def pr_10711 := ckd1 10711
private def pr_11311 := ckd1 11311
private def pr_11411 := ckd1 11411
private def pr_12611 := ckd1 12611
private def pr_13313 := ckd1 13313
private def pr_13411 := ckd1 13411
private def pr_13513 := ckd1 13513
private def pr_14143 := ckd1 14143
private def pr_14621 := ckd1 14621
private def pr_15013 := ckd1 15013
private def pr_16411 := ckd1 16411
private def pr_16729 := ckd1 16729
private def pr_16811 := ckd1 16811
private def pr_17117 := ckd1 17117
private def pr_17623 := ckd1 17623
private def pr_17911 := ckd1 17911
private def pr_18517 := ckd1 18517
private def pr_18911 := ckd1 18911
private def pr_19211 := ckd1 19211
private def pr_19661 := ckd1 19661
private def pr_20411 := ckd1 20411
private def pr_20717 := ckd1 20717
private def pr_21011 := ckd1 21011
private def pr_21817 := ckd1 21817
private def pr_21911 := ckd1 21911
private def pr_23227 := ckd1 23227
private def pr_23623 := ckd1 23623
private def pr_24019 := ckd1 24019
private def pr_24821 := ckd1 24821
private def pr_24917 := ckd1 24917
private def pr_25111 := ckd1 25111
private def pr_25621 := ckd1 25621
private def pr_25819 := ckd1 25819
private def pr_28211 := ckd1 28211
private def pr_29411 := ckd1 29411
private def pr_29819 := ckd1 29819
private def pr_30517 := ckd1 30517
private def pr_30911 := ckd1 30911
private def pr_31469 := ckd1 31469
private def pr_31511 := ckd1 31511
private def pr_31721 := ckd1 31721
private def pr_32321 := ckd1 32321
private def pr_32411 := ckd1 32411

private def P (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (concat n k).Prime
private theorem at_26 : P 26 := ⟨3, by decide, by decide, pr_263⟩
private theorem at_27 : P 27 := ⟨1, by decide, by decide, pr_271⟩
private theorem at_28 : P 28 := ⟨1, by decide, by decide, pr_281⟩
private theorem at_29 : P 29 := ⟨3, by decide, by decide, pr_293⟩
private theorem at_30 : P 30 := ⟨7, by decide, by decide, pr_307⟩
private theorem at_31 : P 31 := ⟨1, by decide, by decide, pr_311⟩
private theorem at_32 : P 32 := ⟨17, by decide, by decide, pr_3217⟩
private theorem at_33 : P 33 := ⟨1, by decide, by decide, pr_331⟩
private theorem at_34 : P 34 := ⟨7, by decide, by decide, pr_347⟩
private theorem at_35 : P 35 := ⟨3, by decide, by decide, pr_353⟩
private theorem at_36 : P 36 := ⟨7, by decide, by decide, pr_367⟩
private theorem at_37 : P 37 := ⟨3, by decide, by decide, pr_373⟩
private theorem at_38 : P 38 := ⟨3, by decide, by decide, pr_383⟩
private theorem at_39 : P 39 := ⟨7, by decide, by decide, pr_397⟩
private theorem at_40 : P 40 := ⟨1, by decide, by decide, pr_401⟩
private theorem at_41 : P 41 := ⟨9, by decide, by decide, pr_419⟩
private theorem at_42 : P 42 := ⟨1, by decide, by decide, pr_421⟩
private theorem at_43 : P 43 := ⟨1, by decide, by decide, pr_431⟩
private theorem at_44 : P 44 := ⟨3, by decide, by decide, pr_443⟩
private theorem at_45 : P 45 := ⟨7, by decide, by decide, pr_457⟩
private theorem at_46 : P 46 := ⟨1, by decide, by decide, pr_461⟩
private theorem at_47 : P 47 := ⟨9, by decide, by decide, pr_479⟩
private theorem at_48 : P 48 := ⟨7, by decide, by decide, pr_487⟩
private theorem at_49 : P 49 := ⟨1, by decide, by decide, pr_491⟩
private theorem at_50 : P 50 := ⟨3, by decide, by decide, pr_503⟩
private theorem at_51 : P 51 := ⟨13, by decide, by decide, pr_5113⟩
private theorem at_52 : P 52 := ⟨1, by decide, by decide, pr_521⟩
private theorem at_53 : P 53 := ⟨23, by decide, by decide, pr_5323⟩
private theorem at_54 : P 54 := ⟨1, by decide, by decide, pr_541⟩
private theorem at_55 : P 55 := ⟨7, by decide, by decide, pr_557⟩
private theorem at_56 : P 56 := ⟨3, by decide, by decide, pr_563⟩
private theorem at_57 : P 57 := ⟨1, by decide, by decide, pr_571⟩
private theorem at_58 : P 58 := ⟨7, by decide, by decide, pr_587⟩
private theorem at_59 : P 59 := ⟨3, by decide, by decide, pr_593⟩
private theorem at_60 : P 60 := ⟨1, by decide, by decide, pr_601⟩
private theorem at_61 : P 61 := ⟨3, by decide, by decide, pr_613⟩
private theorem at_62 : P 62 := ⟨11, by decide, by decide, pr_6211⟩
private theorem at_63 : P 63 := ⟨1, by decide, by decide, pr_631⟩
private theorem at_64 : P 64 := ⟨1, by decide, by decide, pr_641⟩
private theorem at_65 : P 65 := ⟨3, by decide, by decide, pr_653⟩
private theorem at_66 : P 66 := ⟨1, by decide, by decide, pr_661⟩
private theorem at_67 : P 67 := ⟨3, by decide, by decide, pr_673⟩
private theorem at_68 : P 68 := ⟨3, by decide, by decide, pr_683⟩
private theorem at_69 : P 69 := ⟨1, by decide, by decide, pr_691⟩
private theorem at_70 : P 70 := ⟨1, by decide, by decide, pr_701⟩
private theorem at_71 : P 71 := ⟨9, by decide, by decide, pr_719⟩
private theorem at_72 : P 72 := ⟨7, by decide, by decide, pr_727⟩
private theorem at_73 : P 73 := ⟨3, by decide, by decide, pr_733⟩
private theorem at_74 : P 74 := ⟨3, by decide, by decide, pr_743⟩
private theorem at_75 : P 75 := ⟨1, by decide, by decide, pr_751⟩
private theorem at_76 : P 76 := ⟨1, by decide, by decide, pr_761⟩
private theorem at_77 : P 77 := ⟨3, by decide, by decide, pr_773⟩
private theorem at_78 : P 78 := ⟨7, by decide, by decide, pr_787⟩
private theorem at_79 : P 79 := ⟨7, by decide, by decide, pr_797⟩
private theorem at_80 : P 80 := ⟨9, by decide, by decide, pr_809⟩
private theorem at_81 : P 81 := ⟨1, by decide, by decide, pr_811⟩
private theorem at_82 : P 82 := ⟨1, by decide, by decide, pr_821⟩
private theorem at_83 : P 83 := ⟨9, by decide, by decide, pr_839⟩
private theorem at_84 : P 84 := ⟨19, by decide, by decide, pr_8419⟩
private theorem at_85 : P 85 := ⟨3, by decide, by decide, pr_853⟩
private theorem at_86 : P 86 := ⟨3, by decide, by decide, pr_863⟩
private theorem at_87 : P 87 := ⟨7, by decide, by decide, pr_877⟩
private theorem at_88 : P 88 := ⟨1, by decide, by decide, pr_881⟩
private theorem at_89 : P 89 := ⟨23, by decide, by decide, pr_8923⟩
private theorem at_90 : P 90 := ⟨7, by decide, by decide, pr_907⟩
private theorem at_91 : P 91 := ⟨1, by decide, by decide, pr_911⟩
private theorem at_92 : P 92 := ⟨9, by decide, by decide, pr_929⟩
private theorem at_93 : P 93 := ⟨7, by decide, by decide, pr_937⟩
private theorem at_94 : P 94 := ⟨1, by decide, by decide, pr_941⟩
private theorem at_95 : P 95 := ⟨3, by decide, by decide, pr_953⟩
private theorem at_96 : P 96 := ⟨7, by decide, by decide, pr_967⟩
private theorem at_97 : P 97 := ⟨1, by decide, by decide, pr_971⟩
private theorem at_98 : P 98 := ⟨3, by decide, by decide, pr_983⟩
private theorem at_99 : P 99 := ⟨1, by decide, by decide, pr_991⟩
private theorem at_100 : P 100 := ⟨9, by decide, by decide, pr_1009⟩
private theorem at_101 : P 101 := ⟨3, by decide, by decide, pr_1013⟩
private theorem at_102 : P 102 := ⟨1, by decide, by decide, pr_1021⟩
private theorem at_103 : P 103 := ⟨1, by decide, by decide, pr_1031⟩
private theorem at_104 : P 104 := ⟨9, by decide, by decide, pr_1049⟩
private theorem at_105 : P 105 := ⟨1, by decide, by decide, pr_1051⟩
private theorem at_106 : P 106 := ⟨1, by decide, by decide, pr_1061⟩
private theorem at_107 : P 107 := ⟨11, by decide, by decide, pr_10711⟩
private theorem at_108 : P 108 := ⟨7, by decide, by decide, pr_1087⟩
private theorem at_109 : P 109 := ⟨1, by decide, by decide, pr_1091⟩
private theorem at_110 : P 110 := ⟨3, by decide, by decide, pr_1103⟩
private theorem at_111 : P 111 := ⟨7, by decide, by decide, pr_1117⟩
private theorem at_112 : P 112 := ⟨3, by decide, by decide, pr_1123⟩
private theorem at_113 : P 113 := ⟨11, by decide, by decide, pr_11311⟩
private theorem at_114 : P 114 := ⟨11, by decide, by decide, pr_11411⟩
private theorem at_115 : P 115 := ⟨1, by decide, by decide, pr_1151⟩
private theorem at_116 : P 116 := ⟨3, by decide, by decide, pr_1163⟩
private theorem at_117 : P 117 := ⟨1, by decide, by decide, pr_1171⟩
private theorem at_118 : P 118 := ⟨1, by decide, by decide, pr_1181⟩
private theorem at_119 : P 119 := ⟨3, by decide, by decide, pr_1193⟩
private theorem at_120 : P 120 := ⟨1, by decide, by decide, pr_1201⟩
private theorem at_121 : P 121 := ⟨3, by decide, by decide, pr_1213⟩
private theorem at_122 : P 122 := ⟨3, by decide, by decide, pr_1223⟩
private theorem at_123 : P 123 := ⟨1, by decide, by decide, pr_1231⟩
private theorem at_124 : P 124 := ⟨9, by decide, by decide, pr_1249⟩
private theorem at_125 : P 125 := ⟨9, by decide, by decide, pr_1259⟩
private theorem at_126 : P 126 := ⟨11, by decide, by decide, pr_12611⟩
private theorem at_127 : P 127 := ⟨7, by decide, by decide, pr_1277⟩
private theorem at_128 : P 128 := ⟨3, by decide, by decide, pr_1283⟩
private theorem at_129 : P 129 := ⟨1, by decide, by decide, pr_1291⟩
private theorem at_130 : P 130 := ⟨1, by decide, by decide, pr_1301⟩
private theorem at_131 : P 131 := ⟨9, by decide, by decide, pr_1319⟩
private theorem at_132 : P 132 := ⟨1, by decide, by decide, pr_1321⟩
private theorem at_133 : P 133 := ⟨13, by decide, by decide, pr_13313⟩
private theorem at_134 : P 134 := ⟨11, by decide, by decide, pr_13411⟩
private theorem at_135 : P 135 := ⟨13, by decide, by decide, pr_13513⟩
private theorem at_136 : P 136 := ⟨1, by decide, by decide, pr_1361⟩
private theorem at_137 : P 137 := ⟨3, by decide, by decide, pr_1373⟩
private theorem at_138 : P 138 := ⟨1, by decide, by decide, pr_1381⟩
private theorem at_139 : P 139 := ⟨9, by decide, by decide, pr_1399⟩
private theorem at_140 : P 140 := ⟨9, by decide, by decide, pr_1409⟩
private theorem at_141 : P 141 := ⟨43, by decide, by decide, pr_14143⟩
private theorem at_142 : P 142 := ⟨3, by decide, by decide, pr_1423⟩
private theorem at_143 : P 143 := ⟨3, by decide, by decide, pr_1433⟩
private theorem at_144 : P 144 := ⟨7, by decide, by decide, pr_1447⟩
private theorem at_145 : P 145 := ⟨1, by decide, by decide, pr_1451⟩
private theorem at_146 : P 146 := ⟨21, by decide, by decide, pr_14621⟩
private theorem at_147 : P 147 := ⟨1, by decide, by decide, pr_1471⟩
private theorem at_148 : P 148 := ⟨1, by decide, by decide, pr_1481⟩
private theorem at_149 : P 149 := ⟨3, by decide, by decide, pr_1493⟩
private theorem at_150 : P 150 := ⟨13, by decide, by decide, pr_15013⟩
private theorem at_151 : P 151 := ⟨1, by decide, by decide, pr_1511⟩
private theorem at_152 : P 152 := ⟨3, by decide, by decide, pr_1523⟩
private theorem at_153 : P 153 := ⟨1, by decide, by decide, pr_1531⟩
private theorem at_154 : P 154 := ⟨3, by decide, by decide, pr_1543⟩
private theorem at_155 : P 155 := ⟨3, by decide, by decide, pr_1553⟩
private theorem at_156 : P 156 := ⟨7, by decide, by decide, pr_1567⟩
private theorem at_157 : P 157 := ⟨1, by decide, by decide, pr_1571⟩
private theorem at_158 : P 158 := ⟨3, by decide, by decide, pr_1583⟩
private theorem at_159 : P 159 := ⟨7, by decide, by decide, pr_1597⟩
private theorem at_160 : P 160 := ⟨1, by decide, by decide, pr_1601⟩
private theorem at_161 : P 161 := ⟨3, by decide, by decide, pr_1613⟩
private theorem at_162 : P 162 := ⟨1, by decide, by decide, pr_1621⟩
private theorem at_163 : P 163 := ⟨7, by decide, by decide, pr_1637⟩
private theorem at_164 : P 164 := ⟨11, by decide, by decide, pr_16411⟩
private theorem at_165 : P 165 := ⟨7, by decide, by decide, pr_1657⟩
private theorem at_166 : P 166 := ⟨3, by decide, by decide, pr_1663⟩
private theorem at_167 : P 167 := ⟨29, by decide, by decide, pr_16729⟩
private theorem at_168 : P 168 := ⟨11, by decide, by decide, pr_16811⟩
private theorem at_169 : P 169 := ⟨3, by decide, by decide, pr_1693⟩
private theorem at_170 : P 170 := ⟨9, by decide, by decide, pr_1709⟩
private theorem at_171 : P 171 := ⟨17, by decide, by decide, pr_17117⟩
private theorem at_172 : P 172 := ⟨1, by decide, by decide, pr_1721⟩
private theorem at_173 : P 173 := ⟨3, by decide, by decide, pr_1733⟩
private theorem at_174 : P 174 := ⟨1, by decide, by decide, pr_1741⟩
private theorem at_175 : P 175 := ⟨3, by decide, by decide, pr_1753⟩
private theorem at_176 : P 176 := ⟨23, by decide, by decide, pr_17623⟩
private theorem at_177 : P 177 := ⟨7, by decide, by decide, pr_1777⟩
private theorem at_178 : P 178 := ⟨3, by decide, by decide, pr_1783⟩
private theorem at_179 : P 179 := ⟨11, by decide, by decide, pr_17911⟩
private theorem at_180 : P 180 := ⟨1, by decide, by decide, pr_1801⟩
private theorem at_181 : P 181 := ⟨1, by decide, by decide, pr_1811⟩
private theorem at_182 : P 182 := ⟨3, by decide, by decide, pr_1823⟩
private theorem at_183 : P 183 := ⟨1, by decide, by decide, pr_1831⟩
private theorem at_184 : P 184 := ⟨7, by decide, by decide, pr_1847⟩
private theorem at_185 : P 185 := ⟨17, by decide, by decide, pr_18517⟩
private theorem at_186 : P 186 := ⟨1, by decide, by decide, pr_1861⟩
private theorem at_187 : P 187 := ⟨1, by decide, by decide, pr_1871⟩
private theorem at_188 : P 188 := ⟨9, by decide, by decide, pr_1889⟩
private theorem at_189 : P 189 := ⟨11, by decide, by decide, pr_18911⟩
private theorem at_190 : P 190 := ⟨1, by decide, by decide, pr_1901⟩
private theorem at_191 : P 191 := ⟨3, by decide, by decide, pr_1913⟩
private theorem at_192 : P 192 := ⟨11, by decide, by decide, pr_19211⟩
private theorem at_193 : P 193 := ⟨1, by decide, by decide, pr_1931⟩
private theorem at_194 : P 194 := ⟨9, by decide, by decide, pr_1949⟩
private theorem at_195 : P 195 := ⟨1, by decide, by decide, pr_1951⟩
private theorem at_196 : P 196 := ⟨61, by decide, by decide, pr_19661⟩
private theorem at_197 : P 197 := ⟨3, by decide, by decide, pr_1973⟩
private theorem at_198 : P 198 := ⟨7, by decide, by decide, pr_1987⟩
private theorem at_199 : P 199 := ⟨3, by decide, by decide, pr_1993⟩
private theorem at_200 : P 200 := ⟨3, by decide, by decide, pr_2003⟩
private theorem at_201 : P 201 := ⟨1, by decide, by decide, pr_2011⟩
private theorem at_202 : P 202 := ⟨7, by decide, by decide, pr_2027⟩
private theorem at_203 : P 203 := ⟨9, by decide, by decide, pr_2039⟩
private theorem at_204 : P 204 := ⟨11, by decide, by decide, pr_20411⟩
private theorem at_205 : P 205 := ⟨3, by decide, by decide, pr_2053⟩
private theorem at_206 : P 206 := ⟨3, by decide, by decide, pr_2063⟩
private theorem at_207 : P 207 := ⟨17, by decide, by decide, pr_20717⟩
private theorem at_208 : P 208 := ⟨1, by decide, by decide, pr_2081⟩
private theorem at_209 : P 209 := ⟨9, by decide, by decide, pr_2099⟩
private theorem at_210 : P 210 := ⟨11, by decide, by decide, pr_21011⟩
private theorem at_211 : P 211 := ⟨1, by decide, by decide, pr_2111⟩
private theorem at_212 : P 212 := ⟨9, by decide, by decide, pr_2129⟩
private theorem at_213 : P 213 := ⟨1, by decide, by decide, pr_2131⟩
private theorem at_214 : P 214 := ⟨1, by decide, by decide, pr_2141⟩
private theorem at_215 : P 215 := ⟨3, by decide, by decide, pr_2153⟩
private theorem at_216 : P 216 := ⟨1, by decide, by decide, pr_2161⟩
private theorem at_217 : P 217 := ⟨9, by decide, by decide, pr_2179⟩
private theorem at_218 : P 218 := ⟨17, by decide, by decide, pr_21817⟩
private theorem at_219 : P 219 := ⟨11, by decide, by decide, pr_21911⟩
private theorem at_220 : P 220 := ⟨3, by decide, by decide, pr_2203⟩
private theorem at_221 : P 221 := ⟨3, by decide, by decide, pr_2213⟩
private theorem at_222 : P 222 := ⟨1, by decide, by decide, pr_2221⟩
private theorem at_223 : P 223 := ⟨7, by decide, by decide, pr_2237⟩
private theorem at_224 : P 224 := ⟨3, by decide, by decide, pr_2243⟩
private theorem at_225 : P 225 := ⟨1, by decide, by decide, pr_2251⟩
private theorem at_226 : P 226 := ⟨7, by decide, by decide, pr_2267⟩
private theorem at_227 : P 227 := ⟨3, by decide, by decide, pr_2273⟩
private theorem at_228 : P 228 := ⟨1, by decide, by decide, pr_2281⟩
private theorem at_229 : P 229 := ⟨3, by decide, by decide, pr_2293⟩
private theorem at_230 : P 230 := ⟨9, by decide, by decide, pr_2309⟩
private theorem at_231 : P 231 := ⟨1, by decide, by decide, pr_2311⟩
private theorem at_232 : P 232 := ⟨27, by decide, by decide, pr_23227⟩
private theorem at_233 : P 233 := ⟨3, by decide, by decide, pr_2333⟩
private theorem at_234 : P 234 := ⟨1, by decide, by decide, pr_2341⟩
private theorem at_235 : P 235 := ⟨1, by decide, by decide, pr_2351⟩
private theorem at_236 : P 236 := ⟨23, by decide, by decide, pr_23623⟩
private theorem at_237 : P 237 := ⟨1, by decide, by decide, pr_2371⟩
private theorem at_238 : P 238 := ⟨1, by decide, by decide, pr_2381⟩
private theorem at_239 : P 239 := ⟨3, by decide, by decide, pr_2393⟩
private theorem at_240 : P 240 := ⟨19, by decide, by decide, pr_24019⟩
private theorem at_241 : P 241 := ⟨1, by decide, by decide, pr_2411⟩
private theorem at_242 : P 242 := ⟨3, by decide, by decide, pr_2423⟩
private theorem at_243 : P 243 := ⟨7, by decide, by decide, pr_2437⟩
private theorem at_244 : P 244 := ⟨1, by decide, by decide, pr_2441⟩
private theorem at_245 : P 245 := ⟨9, by decide, by decide, pr_2459⟩
private theorem at_246 : P 246 := ⟨7, by decide, by decide, pr_2467⟩
private theorem at_247 : P 247 := ⟨3, by decide, by decide, pr_2473⟩
private theorem at_248 : P 248 := ⟨21, by decide, by decide, pr_24821⟩
private theorem at_249 : P 249 := ⟨17, by decide, by decide, pr_24917⟩
private theorem at_250 : P 250 := ⟨3, by decide, by decide, pr_2503⟩
private theorem at_251 : P 251 := ⟨11, by decide, by decide, pr_25111⟩
private theorem at_252 : P 252 := ⟨1, by decide, by decide, pr_2521⟩
private theorem at_253 : P 253 := ⟨1, by decide, by decide, pr_2531⟩
private theorem at_254 : P 254 := ⟨3, by decide, by decide, pr_2543⟩
private theorem at_255 : P 255 := ⟨1, by decide, by decide, pr_2551⟩
private theorem at_256 : P 256 := ⟨21, by decide, by decide, pr_25621⟩
private theorem at_257 : P 257 := ⟨9, by decide, by decide, pr_2579⟩
private theorem at_258 : P 258 := ⟨19, by decide, by decide, pr_25819⟩
private theorem at_259 : P 259 := ⟨1, by decide, by decide, pr_2591⟩
private theorem at_260 : P 260 := ⟨9, by decide, by decide, pr_2609⟩
private theorem at_261 : P 261 := ⟨7, by decide, by decide, pr_2617⟩
private theorem at_262 : P 262 := ⟨1, by decide, by decide, pr_2621⟩
private theorem at_263 : P 263 := ⟨3, by decide, by decide, pr_2633⟩
private theorem at_264 : P 264 := ⟨7, by decide, by decide, pr_2647⟩
private theorem at_265 : P 265 := ⟨7, by decide, by decide, pr_2657⟩
private theorem at_266 : P 266 := ⟨3, by decide, by decide, pr_2663⟩
private theorem at_267 : P 267 := ⟨1, by decide, by decide, pr_2671⟩
private theorem at_268 : P 268 := ⟨3, by decide, by decide, pr_2683⟩
private theorem at_269 : P 269 := ⟨3, by decide, by decide, pr_2693⟩
private theorem at_270 : P 270 := ⟨7, by decide, by decide, pr_2707⟩
private theorem at_271 : P 271 := ⟨1, by decide, by decide, pr_2711⟩
private theorem at_272 : P 272 := ⟨9, by decide, by decide, pr_2729⟩
private theorem at_273 : P 273 := ⟨1, by decide, by decide, pr_2731⟩
private theorem at_274 : P 274 := ⟨1, by decide, by decide, pr_2741⟩
private theorem at_275 : P 275 := ⟨3, by decide, by decide, pr_2753⟩
private theorem at_276 : P 276 := ⟨7, by decide, by decide, pr_2767⟩
private theorem at_277 : P 277 := ⟨7, by decide, by decide, pr_2777⟩
private theorem at_278 : P 278 := ⟨9, by decide, by decide, pr_2789⟩
private theorem at_279 : P 279 := ⟨1, by decide, by decide, pr_2791⟩
private theorem at_280 : P 280 := ⟨1, by decide, by decide, pr_2801⟩
private theorem at_281 : P 281 := ⟨9, by decide, by decide, pr_2819⟩
private theorem at_282 : P 282 := ⟨11, by decide, by decide, pr_28211⟩
private theorem at_283 : P 283 := ⟨3, by decide, by decide, pr_2833⟩
private theorem at_284 : P 284 := ⟨3, by decide, by decide, pr_2843⟩
private theorem at_285 : P 285 := ⟨1, by decide, by decide, pr_2851⟩
private theorem at_286 : P 286 := ⟨1, by decide, by decide, pr_2861⟩
private theorem at_287 : P 287 := ⟨9, by decide, by decide, pr_2879⟩
private theorem at_288 : P 288 := ⟨7, by decide, by decide, pr_2887⟩
private theorem at_289 : P 289 := ⟨7, by decide, by decide, pr_2897⟩
private theorem at_290 : P 290 := ⟨3, by decide, by decide, pr_2903⟩
private theorem at_291 : P 291 := ⟨7, by decide, by decide, pr_2917⟩
private theorem at_292 : P 292 := ⟨7, by decide, by decide, pr_2927⟩
private theorem at_293 : P 293 := ⟨9, by decide, by decide, pr_2939⟩
private theorem at_294 : P 294 := ⟨11, by decide, by decide, pr_29411⟩
private theorem at_295 : P 295 := ⟨3, by decide, by decide, pr_2953⟩
private theorem at_296 : P 296 := ⟨3, by decide, by decide, pr_2963⟩
private theorem at_297 : P 297 := ⟨1, by decide, by decide, pr_2971⟩
private theorem at_298 : P 298 := ⟨19, by decide, by decide, pr_29819⟩
private theorem at_299 : P 299 := ⟨9, by decide, by decide, pr_2999⟩
private theorem at_300 : P 300 := ⟨1, by decide, by decide, pr_3001⟩
private theorem at_301 : P 301 := ⟨1, by decide, by decide, pr_3011⟩
private theorem at_302 : P 302 := ⟨3, by decide, by decide, pr_3023⟩
private theorem at_303 : P 303 := ⟨7, by decide, by decide, pr_3037⟩
private theorem at_304 : P 304 := ⟨1, by decide, by decide, pr_3041⟩
private theorem at_305 : P 305 := ⟨17, by decide, by decide, pr_30517⟩
private theorem at_306 : P 306 := ⟨1, by decide, by decide, pr_3061⟩
private theorem at_307 : P 307 := ⟨9, by decide, by decide, pr_3079⟩
private theorem at_308 : P 308 := ⟨3, by decide, by decide, pr_3083⟩
private theorem at_309 : P 309 := ⟨11, by decide, by decide, pr_30911⟩
private theorem at_310 : P 310 := ⟨9, by decide, by decide, pr_3109⟩
private theorem at_311 : P 311 := ⟨9, by decide, by decide, pr_3119⟩
private theorem at_312 : P 312 := ⟨1, by decide, by decide, pr_3121⟩
private theorem at_313 : P 313 := ⟨7, by decide, by decide, pr_3137⟩
private theorem at_314 : P 314 := ⟨69, by decide, by decide, pr_31469⟩
private theorem at_315 : P 315 := ⟨11, by decide, by decide, pr_31511⟩
private theorem at_316 : P 316 := ⟨3, by decide, by decide, pr_3163⟩
private theorem at_317 : P 317 := ⟨21, by decide, by decide, pr_31721⟩
private theorem at_318 : P 318 := ⟨1, by decide, by decide, pr_3181⟩
private theorem at_319 : P 319 := ⟨1, by decide, by decide, pr_3191⟩
private theorem at_320 : P 320 := ⟨3, by decide, by decide, pr_3203⟩
private theorem at_321 : P 321 := ⟨7, by decide, by decide, pr_3217⟩
private theorem at_322 : P 322 := ⟨1, by decide, by decide, pr_3221⟩
private theorem at_323 : P 323 := ⟨21, by decide, by decide, pr_32321⟩
private theorem at_324 : P 324 := ⟨11, by decide, by decide, pr_32411⟩
private theorem at_325 : P 325 := ⟨1, by decide, by decide, pr_3251⟩

set_option maxRecDepth 1000000 in
section
private theorem block_0 (v : Fin 20) : P (26 + v.val) := by
  fin_cases v
  exacts [at_26, at_27, at_28, at_29, at_30, at_31, at_32, at_33, at_34, at_35, at_36, at_37, at_38, at_39, at_40, at_41, at_42, at_43, at_44, at_45]

private theorem block_20 (v : Fin 20) : P (46 + v.val) := by
  fin_cases v
  exacts [at_46, at_47, at_48, at_49, at_50, at_51, at_52, at_53, at_54, at_55, at_56, at_57, at_58, at_59, at_60, at_61, at_62, at_63, at_64, at_65]

private theorem block_40 (v : Fin 20) : P (66 + v.val) := by
  fin_cases v
  exacts [at_66, at_67, at_68, at_69, at_70, at_71, at_72, at_73, at_74, at_75, at_76, at_77, at_78, at_79, at_80, at_81, at_82, at_83, at_84, at_85]

private theorem block_60 (v : Fin 20) : P (86 + v.val) := by
  fin_cases v
  exacts [at_86, at_87, at_88, at_89, at_90, at_91, at_92, at_93, at_94, at_95, at_96, at_97, at_98, at_99, at_100, at_101, at_102, at_103, at_104, at_105]

private theorem block_80 (v : Fin 20) : P (106 + v.val) := by
  fin_cases v
  exacts [at_106, at_107, at_108, at_109, at_110, at_111, at_112, at_113, at_114, at_115, at_116, at_117, at_118, at_119, at_120, at_121, at_122, at_123, at_124, at_125]

private theorem block_100 (v : Fin 20) : P (126 + v.val) := by
  fin_cases v
  exacts [at_126, at_127, at_128, at_129, at_130, at_131, at_132, at_133, at_134, at_135, at_136, at_137, at_138, at_139, at_140, at_141, at_142, at_143, at_144, at_145]

private theorem block_120 (v : Fin 20) : P (146 + v.val) := by
  fin_cases v
  exacts [at_146, at_147, at_148, at_149, at_150, at_151, at_152, at_153, at_154, at_155, at_156, at_157, at_158, at_159, at_160, at_161, at_162, at_163, at_164, at_165]

private theorem block_140 (v : Fin 20) : P (166 + v.val) := by
  fin_cases v
  exacts [at_166, at_167, at_168, at_169, at_170, at_171, at_172, at_173, at_174, at_175, at_176, at_177, at_178, at_179, at_180, at_181, at_182, at_183, at_184, at_185]

private theorem block_160 (v : Fin 20) : P (186 + v.val) := by
  fin_cases v
  exacts [at_186, at_187, at_188, at_189, at_190, at_191, at_192, at_193, at_194, at_195, at_196, at_197, at_198, at_199, at_200, at_201, at_202, at_203, at_204, at_205]

private theorem block_180 (v : Fin 20) : P (206 + v.val) := by
  fin_cases v
  exacts [at_206, at_207, at_208, at_209, at_210, at_211, at_212, at_213, at_214, at_215, at_216, at_217, at_218, at_219, at_220, at_221, at_222, at_223, at_224, at_225]

private theorem block_200 (v : Fin 20) : P (226 + v.val) := by
  fin_cases v
  exacts [at_226, at_227, at_228, at_229, at_230, at_231, at_232, at_233, at_234, at_235, at_236, at_237, at_238, at_239, at_240, at_241, at_242, at_243, at_244, at_245]

private theorem block_220 (v : Fin 20) : P (246 + v.val) := by
  fin_cases v
  exacts [at_246, at_247, at_248, at_249, at_250, at_251, at_252, at_253, at_254, at_255, at_256, at_257, at_258, at_259, at_260, at_261, at_262, at_263, at_264, at_265]

private theorem block_240 (v : Fin 20) : P (266 + v.val) := by
  fin_cases v
  exacts [at_266, at_267, at_268, at_269, at_270, at_271, at_272, at_273, at_274, at_275, at_276, at_277, at_278, at_279, at_280, at_281, at_282, at_283, at_284, at_285]

private theorem block_260 (v : Fin 20) : P (286 + v.val) := by
  fin_cases v
  exacts [at_286, at_287, at_288, at_289, at_290, at_291, at_292, at_293, at_294, at_295, at_296, at_297, at_298, at_299, at_300, at_301, at_302, at_303, at_304, at_305]

private theorem block_280 (v : Fin 20) : P (306 + v.val) := by
  fin_cases v
  exacts [at_306, at_307, at_308, at_309, at_310, at_311, at_312, at_313, at_314, at_315, at_316, at_317, at_318, at_319, at_320, at_321, at_322, at_323, at_324, at_325]

set_option maxHeartbeats 0 in
theorem proof : OMA.R_oeis_a068696_R1_H2_R1.H1 := by
  intro n hn hu
  let i := n - 26
  have hw : P n := by
    by_cases h20 : i < 20
    · have hlo : 0 ≤ i := by omega
      let v : Fin 20 := ⟨i-0, by omega⟩
      have he : 26 + v.val = n := by
        change 26 + (i - 0) = n
        dsimp only [i]
        omega
      exact he ▸ block_0 v
    by_cases h40 : i < 40
    · have hlo : 20 ≤ i := by omega
      let v : Fin 20 := ⟨i-20, by omega⟩
      have he : 46 + v.val = n := by
        change 46 + (i - 20) = n
        dsimp only [i]
        omega
      exact he ▸ block_20 v
    by_cases h60 : i < 60
    · have hlo : 40 ≤ i := by omega
      let v : Fin 20 := ⟨i-40, by omega⟩
      have he : 66 + v.val = n := by
        change 66 + (i - 40) = n
        dsimp only [i]
        omega
      exact he ▸ block_40 v
    by_cases h80 : i < 80
    · have hlo : 60 ≤ i := by omega
      let v : Fin 20 := ⟨i-60, by omega⟩
      have he : 86 + v.val = n := by
        change 86 + (i - 60) = n
        dsimp only [i]
        omega
      exact he ▸ block_60 v
    by_cases h100 : i < 100
    · have hlo : 80 ≤ i := by omega
      let v : Fin 20 := ⟨i-80, by omega⟩
      have he : 106 + v.val = n := by
        change 106 + (i - 80) = n
        dsimp only [i]
        omega
      exact he ▸ block_80 v
    by_cases h120 : i < 120
    · have hlo : 100 ≤ i := by omega
      let v : Fin 20 := ⟨i-100, by omega⟩
      have he : 126 + v.val = n := by
        change 126 + (i - 100) = n
        dsimp only [i]
        omega
      exact he ▸ block_100 v
    by_cases h140 : i < 140
    · have hlo : 120 ≤ i := by omega
      let v : Fin 20 := ⟨i-120, by omega⟩
      have he : 146 + v.val = n := by
        change 146 + (i - 120) = n
        dsimp only [i]
        omega
      exact he ▸ block_120 v
    by_cases h160 : i < 160
    · have hlo : 140 ≤ i := by omega
      let v : Fin 20 := ⟨i-140, by omega⟩
      have he : 166 + v.val = n := by
        change 166 + (i - 140) = n
        dsimp only [i]
        omega
      exact he ▸ block_140 v
    by_cases h180 : i < 180
    · have hlo : 160 ≤ i := by omega
      let v : Fin 20 := ⟨i-160, by omega⟩
      have he : 186 + v.val = n := by
        change 186 + (i - 160) = n
        dsimp only [i]
        omega
      exact he ▸ block_160 v
    by_cases h200 : i < 200
    · have hlo : 180 ≤ i := by omega
      let v : Fin 20 := ⟨i-180, by omega⟩
      have he : 206 + v.val = n := by
        change 206 + (i - 180) = n
        dsimp only [i]
        omega
      exact he ▸ block_180 v
    by_cases h220 : i < 220
    · have hlo : 200 ≤ i := by omega
      let v : Fin 20 := ⟨i-200, by omega⟩
      have he : 226 + v.val = n := by
        change 226 + (i - 200) = n
        dsimp only [i]
        omega
      exact he ▸ block_200 v
    by_cases h240 : i < 240
    · have hlo : 220 ≤ i := by omega
      let v : Fin 20 := ⟨i-220, by omega⟩
      have he : 246 + v.val = n := by
        change 246 + (i - 220) = n
        dsimp only [i]
        omega
      exact he ▸ block_220 v
    by_cases h260 : i < 260
    · have hlo : 240 ≤ i := by omega
      let v : Fin 20 := ⟨i-240, by omega⟩
      have he : 266 + v.val = n := by
        change 266 + (i - 240) = n
        dsimp only [i]
        omega
      exact he ▸ block_240 v
    by_cases h280 : i < 280
    · have hlo : 260 ≤ i := by omega
      let v : Fin 20 := ⟨i-260, by omega⟩
      have he : 286 + v.val = n := by
        change 286 + (i - 260) = n
        dsimp only [i]
        omega
      exact he ▸ block_260 v
    by_cases h300 : i < 300
    · have hlo : 280 ≤ i := by omega
      let v : Fin 20 := ⟨i-280, by omega⟩
      have he : 306 + v.val = n := by
        change 306 + (i - 280) = n
        dsimp only [i]
        omega
      exact he ▸ block_280 v
    · exfalso; dsimp only [i] at *; omega
  obtain ⟨k, hk, hkn, hp⟩ := hw
  have ha : 0 < a n := card_pos.2 ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk, hkn⟩, hp⟩⟩
  constructor
  · intro hz; omega
  · intro he; omega
end

end Cert068696

theorem OMA.solution : OMA.R_oeis_a068696_R1_H2_R1.H1 := Cert068696.proof
