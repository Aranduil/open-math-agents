import OMAReductions.R_oeis_a356378_R1_H2_R1_H1_R1
open Nat

-- Step oeis-a356378.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a356378.R1.H2.R1.H1.R1
-- Credit: @amp2600
-- H2 := ∀ x : ℕ → ℕ, x 0 = 251 →     (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (251 + j) + 3)) →     x 5136020 = 5136271

-- Credit: @Alex-Bouchet for the block recursion adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a356378.R1.H2.R1.H1.R1.lean
-- Source: https://oeis.org/A356378

/- The kernel checks 157 independent transitions. Each transition consists
of blocks of 256 steps followed by the remaining steps. The advance lemma
identifies the computed endpoint with the recurrence at the new index. -/
namespace Return251

private def runBlock (r z steps : Nat) : Nat :=
  let block := fun (a b : Nat) => rec (motive := fun _ => Nat) b
    (fun i v => (2 * v + 1) % (2 * (a + i) + 3)) 256
  let y := rec (motive := fun _ => Nat) z
    (fun i v => block (251 + (r + 256 * i)) v) (steps / 256)
  rec (motive := fun _ => Nat) y
    (fun i v => (2 * v + 1) % (2 * (251 + (r + 256 * (steps / 256)) + i) + 3)) (steps % 256)

private theorem advance (x : ℕ → ℕ)
    (hs : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (251 + j) + 3))
    (k t u v : ℕ) (hk : x k = u) (ok : runBlock k u t = v) : x (k + t) = v := by
  have slice (r m : ℕ) :
      rec (motive := fun _ => ℕ) (x r)
        (fun i a => (2 * a + 1) % (2 * (251 + r + i) + 3)) m = x (r + m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [ih, add_succ, hs, Nat.add_assoc 251 r m]
  have blocks (q : ℕ) :
      rec (motive := fun _ => ℕ) (x k)
        (fun i z => rec (motive := fun _ => ℕ) z
          (fun j a => (2 * a + 1) % (2 * (251 + (k + 256 * i) + j) + 3)) 256) q =
        x (k + 256 * q) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [ih, slice, mul_succ, Nat.add_assoc k]
  rw [← hk] at ok
  unfold runBlock at ok
  dsimp only at ok
  rw [blocks, slice, Nat.add_assoc k, div_add_mod] at ok
  exact ok

theorem ckd1 (ν0 ν1 ν2 ν3 : _) (h : runBlock ν0 ν1 ν2 = ν3 := by decide +kernel) :
    runBlock ν0 ν1 ν2 = ν3 := h

set_option maxHeartbeats 4000000 in
section
set_option maxRecDepth 8192 in
section
private def block_0 := ckd1 0 251 32768 42056

private def block_1 := ckd1 32768 42056 32768 111686

private def block_2 := ckd1 65536 111686 32768 5801

private def block_3 := ckd1 98304 5801 32768 162868

private def block_4 := ckd1 131072 162868 32768 41952

private def block_5 := ckd1 163840 41952 32768 306306

private def block_6 := ckd1 196608 306306 32768 341469

private def block_7 := ckd1 229376 341469 32768 173197

private def block_8 := ckd1 262144 173197 32768 152678

private def block_9 := ckd1 294912 152678 32768 256240

private def block_10 := ckd1 327680 256240 32768 462898

private def block_11 := ckd1 360448 462898 32768 184372

private def block_12 := ckd1 393216 184372 32768 555783

private def block_13 := ckd1 425984 555783 32768 420705

private def block_14 := ckd1 458752 420705 32768 592661

private def block_15 := ckd1 491520 592661 32768 448651

private def block_16 := ckd1 524288 448651 32768 874541

private def block_17 := ckd1 557056 874541 32768 939564

private def block_18 := ckd1 589824 939564 32768 313945

private def block_19 := ckd1 622592 313945 32768 670435

private def block_20 := ckd1 655360 670435 32768 711442

private def block_21 := ckd1 688128 711442 32768 865073

private def block_22 := ckd1 720896 865073 32768 1137683

private def block_23 := ckd1 753664 1137683 32768 1394674

private def block_24 := ckd1 786432 1394674 32768 674832

private def block_25 := ckd1 819200 674832 32768 1482990

private def block_26 := ckd1 851968 1482990 32768 393401

private def block_27 := ckd1 884736 393401 32768 1743298

private def block_28 := ckd1 917504 1743298 32768 1472699

private def block_29 := ckd1 950272 1472699 32768 686281

private def block_30 := ckd1 983040 686281 32768 721165

private def block_31 := ckd1 1015808 721165 32768 1733840

private def block_32 := ckd1 1048576 1733840 32768 1026388

private def block_33 := ckd1 1081344 1026388 32768 106103

private def block_34 := ckd1 1114112 106103 32768 395892

private def block_35 := ckd1 1146880 395892 32768 2287702

private def block_36 := ckd1 1179648 2287702 32768 844358

private def block_37 := ckd1 1212416 844358 32768 2373457

private def block_38 := ckd1 1245184 2373457 32768 2224158

private def block_39 := ckd1 1277952 2224158 32768 1692536

private def block_40 := ckd1 1310720 1692536 32768 149472

private def block_41 := ckd1 1343488 149472 32768 2381109

private def block_42 := ckd1 1376256 2381109 32768 281736

private def block_43 := ckd1 1409024 281736 32768 1333823

private def block_44 := ckd1 1441792 1333823 32768 1406584

private def block_45 := ckd1 1474560 1406584 32768 1924070

private def block_46 := ckd1 1507328 1924070 32768 728579

private def block_47 := ckd1 1540096 728579 32768 3095859

private def block_48 := ckd1 1572864 3095859 32768 367752

private def block_49 := ckd1 1605632 367752 32768 811931

private def block_50 := ckd1 1638400 811931 32768 1690693

private def block_51 := ckd1 1671168 1690693 32768 2465864

private def block_52 := ckd1 1703936 2465864 32768 1334808

private def block_53 := ckd1 1736704 1334808 32768 3369125

private def block_54 := ckd1 1769472 3369125 32768 648878

private def block_55 := ckd1 1802240 648878 32768 2706854

private def block_56 := ckd1 1835008 2706854 32768 3531841

private def block_57 := ckd1 1867776 3531841 32768 2444609

private def block_58 := ckd1 1900544 2444609 32768 1455092

private def block_59 := ckd1 1933312 1455092 32768 760463

private def block_60 := ckd1 1966080 760463 32768 3246929

private def block_61 := ckd1 1998848 3246929 32768 1860102

private def block_62 := ckd1 2031616 1860102 32768 2007224

private def block_63 := ckd1 2064384 2007224 32768 3457896

private def block_64 := ckd1 2097152 3457896 32768 2572465

private def block_65 := ckd1 2129920 2572465 32768 2724684

private def block_66 := ckd1 2162688 2724684 32768 2824792

private def block_67 := ckd1 2195456 2824792 32768 3430797

private def block_68 := ckd1 2228224 3430797 32768 2102843

private def block_69 := ckd1 2260992 2102843 32768 2303785

private def block_70 := ckd1 2293760 2303785 32768 4466414

private def block_71 := ckd1 2326528 4466414 32768 3776271

private def block_72 := ckd1 2359296 3776271 32768 1763976

private def block_73 := ckd1 2392064 1763976 32768 354895

private def block_74 := ckd1 2424832 354895 32768 763520

private def block_75 := ckd1 2457600 763520 32768 4506903

private def block_76 := ckd1 2490368 4506903 32768 1480702

private def block_77 := ckd1 2523136 1480702 32768 2969045

private def block_78 := ckd1 2555904 2969045 32768 2606816

private def block_79 := ckd1 2588672 2606816 32768 2999823

private def block_80 := ckd1 2621440 2999823 32768 1238232

private def block_81 := ckd1 2654208 1238232 32768 2401376

private def block_82 := ckd1 2686976 2401376 32768 610035

private def block_83 := ckd1 2719744 610035 32768 274334

private def block_84 := ckd1 2752512 274334 32768 820914

private def block_85 := ckd1 2785280 820914 32768 4043034

private def block_86 := ckd1 2818048 4043034 32768 3063634

private def block_87 := ckd1 2850816 3063634 32768 630210

private def block_88 := ckd1 2883584 630210 32768 2058264

private def block_89 := ckd1 2916352 2058264 32768 2768289

private def block_90 := ckd1 2949120 2768289 32768 1300530

private def block_91 := ckd1 2981888 1300530 32768 739248

private def block_92 := ckd1 3014656 739248 32768 4556857

private def block_93 := ckd1 3047424 4556857 32768 1670858

private def block_94 := ckd1 3080192 1670858 32768 339261

private def block_95 := ckd1 3112960 339261 32768 4417253

private def block_96 := ckd1 3145728 4417253 32768 4957538

private def block_97 := ckd1 3178496 4957538 32768 3661349

private def block_98 := ckd1 3211264 3661349 32768 6046009

private def block_99 := ckd1 3244032 6046009 32768 4415999

private def block_100 := ckd1 3276800 4415999 32768 4105788

private def block_101 := ckd1 3309568 4105788 32768 674947

private def block_102 := ckd1 3342336 674947 32768 6347233

private def block_103 := ckd1 3375104 6347233 32768 3615539

private def block_104 := ckd1 3407872 3615539 32768 3157738

private def block_105 := ckd1 3440640 3157738 32768 3982835

private def block_106 := ckd1 3473408 3982835 32768 789185

private def block_107 := ckd1 3506176 789185 32768 2887377

private def block_108 := ckd1 3538944 2887377 32768 5913488

private def block_109 := ckd1 3571712 5913488 32768 1181983

private def block_110 := ckd1 3604480 1181983 32768 2179410

private def block_111 := ckd1 3637248 2179410 32768 7132654

private def block_112 := ckd1 3670016 7132654 32768 5236361

private def block_113 := ckd1 3702784 5236361 32768 6048061

private def block_114 := ckd1 3735552 6048061 32768 6343354

private def block_115 := ckd1 3768320 6343354 32768 6509435

private def block_116 := ckd1 3801088 6509435 32768 6809327

private def block_117 := ckd1 3833856 6809327 32768 7721286

private def block_118 := ckd1 3866624 7721286 32768 3814925

private def block_119 := ckd1 3899392 3814925 32768 5736337

private def block_120 := ckd1 3932160 5736337 32768 6222213

private def block_121 := ckd1 3964928 6222213 32768 4718467

private def block_122 := ckd1 3997696 4718467 32768 1120291

private def block_123 := ckd1 4030464 1120291 32768 2966819

private def block_124 := ckd1 4063232 2966819 32768 244201

private def block_125 := ckd1 4096000 244201 32768 4121204

private def block_126 := ckd1 4128768 4121204 32768 7305407

private def block_127 := ckd1 4161536 7305407 32768 3812802

private def block_128 := ckd1 4194304 3812802 32768 7701003

private def block_129 := ckd1 4227072 7701003 32768 3781752

private def block_130 := ckd1 4259840 3781752 32768 1035665

private def block_131 := ckd1 4292608 1035665 32768 6078446

private def block_132 := ckd1 4325376 6078446 32768 480473

private def block_133 := ckd1 4358144 480473 32768 3713200

private def block_134 := ckd1 4390912 3713200 32768 5396952

private def block_135 := ckd1 4423680 5396952 32768 4859817

private def block_136 := ckd1 4456448 4859817 32768 3813208

private def block_137 := ckd1 4489216 3813208 32768 184479

private def block_138 := ckd1 4521984 184479 32768 1726401

private def block_139 := ckd1 4554752 1726401 32768 5313083

private def block_140 := ckd1 4587520 5313083 32768 8031703

private def block_141 := ckd1 4620288 8031703 32768 6671832

private def block_142 := ckd1 4653056 6671832 32768 3314607

private def block_143 := ckd1 4685824 3314607 32768 7673219

private def block_144 := ckd1 4718592 7673219 32768 8410057

private def block_145 := ckd1 4751360 8410057 32768 3175418

private def block_146 := ckd1 4784128 3175418 32768 3320807

private def block_147 := ckd1 4816896 3320807 32768 6355126

private def block_148 := ckd1 4849664 6355126 32768 6435134

private def block_149 := ckd1 4882432 6435134 32768 475821

private def block_150 := ckd1 4915200 475821 32768 4433843

private def block_151 := ckd1 4947968 4433843 32768 9936453

private def block_152 := ckd1 4980736 9936453 32768 3285457

private def block_153 := ckd1 5013504 3285457 32768 6550056

private def block_154 := ckd1 5046272 6550056 32768 7861945

private def block_155 := ckd1 5079040 7861945 32768 2208289

private def block_156 := ckd1 5111808 2208289 24212 5136271
end
end

end Return251

open Return251

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a356378_R1_H2_R1_H1_R1.H2 := by
  intro x h0 hs
  have h1 : x 32768 = 42056 := advance x hs 0 32768 _ _ h0 block_0
  have h2 : x 65536 = 111686 := advance x hs 32768 32768 _ _ h1 block_1
  have h3 : x 98304 = 5801 := advance x hs 65536 32768 _ _ h2 block_2
  have h4 : x 131072 = 162868 := advance x hs 98304 32768 _ _ h3 block_3
  have h5 : x 163840 = 41952 := advance x hs 131072 32768 _ _ h4 block_4
  have h6 : x 196608 = 306306 := advance x hs 163840 32768 _ _ h5 block_5
  have h7 : x 229376 = 341469 := advance x hs 196608 32768 _ _ h6 block_6
  have h8 : x 262144 = 173197 := advance x hs 229376 32768 _ _ h7 block_7
  have h9 : x 294912 = 152678 := advance x hs 262144 32768 _ _ h8 block_8
  have h10 : x 327680 = 256240 := advance x hs 294912 32768 _ _ h9 block_9
  have h11 : x 360448 = 462898 := advance x hs 327680 32768 _ _ h10 block_10
  have h12 : x 393216 = 184372 := advance x hs 360448 32768 _ _ h11 block_11
  have h13 : x 425984 = 555783 := advance x hs 393216 32768 _ _ h12 block_12
  have h14 : x 458752 = 420705 := advance x hs 425984 32768 _ _ h13 block_13
  have h15 : x 491520 = 592661 := advance x hs 458752 32768 _ _ h14 block_14
  have h16 : x 524288 = 448651 := advance x hs 491520 32768 _ _ h15 block_15
  have h17 : x 557056 = 874541 := advance x hs 524288 32768 _ _ h16 block_16
  have h18 : x 589824 = 939564 := advance x hs 557056 32768 _ _ h17 block_17
  have h19 : x 622592 = 313945 := advance x hs 589824 32768 _ _ h18 block_18
  have h20 : x 655360 = 670435 := advance x hs 622592 32768 _ _ h19 block_19
  have h21 : x 688128 = 711442 := advance x hs 655360 32768 _ _ h20 block_20
  have h22 : x 720896 = 865073 := advance x hs 688128 32768 _ _ h21 block_21
  have h23 : x 753664 = 1137683 := advance x hs 720896 32768 _ _ h22 block_22
  have h24 : x 786432 = 1394674 := advance x hs 753664 32768 _ _ h23 block_23
  have h25 : x 819200 = 674832 := advance x hs 786432 32768 _ _ h24 block_24
  have h26 : x 851968 = 1482990 := advance x hs 819200 32768 _ _ h25 block_25
  have h27 : x 884736 = 393401 := advance x hs 851968 32768 _ _ h26 block_26
  have h28 : x 917504 = 1743298 := advance x hs 884736 32768 _ _ h27 block_27
  have h29 : x 950272 = 1472699 := advance x hs 917504 32768 _ _ h28 block_28
  have h30 : x 983040 = 686281 := advance x hs 950272 32768 _ _ h29 block_29
  have h31 : x 1015808 = 721165 := advance x hs 983040 32768 _ _ h30 block_30
  have h32 : x 1048576 = 1733840 := advance x hs 1015808 32768 _ _ h31 block_31
  have h33 : x 1081344 = 1026388 := advance x hs 1048576 32768 _ _ h32 block_32
  have h34 : x 1114112 = 106103 := advance x hs 1081344 32768 _ _ h33 block_33
  have h35 : x 1146880 = 395892 := advance x hs 1114112 32768 _ _ h34 block_34
  have h36 : x 1179648 = 2287702 := advance x hs 1146880 32768 _ _ h35 block_35
  have h37 : x 1212416 = 844358 := advance x hs 1179648 32768 _ _ h36 block_36
  have h38 : x 1245184 = 2373457 := advance x hs 1212416 32768 _ _ h37 block_37
  have h39 : x 1277952 = 2224158 := advance x hs 1245184 32768 _ _ h38 block_38
  have h40 : x 1310720 = 1692536 := advance x hs 1277952 32768 _ _ h39 block_39
  have h41 : x 1343488 = 149472 := advance x hs 1310720 32768 _ _ h40 block_40
  have h42 : x 1376256 = 2381109 := advance x hs 1343488 32768 _ _ h41 block_41
  have h43 : x 1409024 = 281736 := advance x hs 1376256 32768 _ _ h42 block_42
  have h44 : x 1441792 = 1333823 := advance x hs 1409024 32768 _ _ h43 block_43
  have h45 : x 1474560 = 1406584 := advance x hs 1441792 32768 _ _ h44 block_44
  have h46 : x 1507328 = 1924070 := advance x hs 1474560 32768 _ _ h45 block_45
  have h47 : x 1540096 = 728579 := advance x hs 1507328 32768 _ _ h46 block_46
  have h48 : x 1572864 = 3095859 := advance x hs 1540096 32768 _ _ h47 block_47
  have h49 : x 1605632 = 367752 := advance x hs 1572864 32768 _ _ h48 block_48
  have h50 : x 1638400 = 811931 := advance x hs 1605632 32768 _ _ h49 block_49
  have h51 : x 1671168 = 1690693 := advance x hs 1638400 32768 _ _ h50 block_50
  have h52 : x 1703936 = 2465864 := advance x hs 1671168 32768 _ _ h51 block_51
  have h53 : x 1736704 = 1334808 := advance x hs 1703936 32768 _ _ h52 block_52
  have h54 : x 1769472 = 3369125 := advance x hs 1736704 32768 _ _ h53 block_53
  have h55 : x 1802240 = 648878 := advance x hs 1769472 32768 _ _ h54 block_54
  have h56 : x 1835008 = 2706854 := advance x hs 1802240 32768 _ _ h55 block_55
  have h57 : x 1867776 = 3531841 := advance x hs 1835008 32768 _ _ h56 block_56
  have h58 : x 1900544 = 2444609 := advance x hs 1867776 32768 _ _ h57 block_57
  have h59 : x 1933312 = 1455092 := advance x hs 1900544 32768 _ _ h58 block_58
  have h60 : x 1966080 = 760463 := advance x hs 1933312 32768 _ _ h59 block_59
  have h61 : x 1998848 = 3246929 := advance x hs 1966080 32768 _ _ h60 block_60
  have h62 : x 2031616 = 1860102 := advance x hs 1998848 32768 _ _ h61 block_61
  have h63 : x 2064384 = 2007224 := advance x hs 2031616 32768 _ _ h62 block_62
  have h64 : x 2097152 = 3457896 := advance x hs 2064384 32768 _ _ h63 block_63
  have h65 : x 2129920 = 2572465 := advance x hs 2097152 32768 _ _ h64 block_64
  have h66 : x 2162688 = 2724684 := advance x hs 2129920 32768 _ _ h65 block_65
  have h67 : x 2195456 = 2824792 := advance x hs 2162688 32768 _ _ h66 block_66
  have h68 : x 2228224 = 3430797 := advance x hs 2195456 32768 _ _ h67 block_67
  have h69 : x 2260992 = 2102843 := advance x hs 2228224 32768 _ _ h68 block_68
  have h70 : x 2293760 = 2303785 := advance x hs 2260992 32768 _ _ h69 block_69
  have h71 : x 2326528 = 4466414 := advance x hs 2293760 32768 _ _ h70 block_70
  have h72 : x 2359296 = 3776271 := advance x hs 2326528 32768 _ _ h71 block_71
  have h73 : x 2392064 = 1763976 := advance x hs 2359296 32768 _ _ h72 block_72
  have h74 : x 2424832 = 354895 := advance x hs 2392064 32768 _ _ h73 block_73
  have h75 : x 2457600 = 763520 := advance x hs 2424832 32768 _ _ h74 block_74
  have h76 : x 2490368 = 4506903 := advance x hs 2457600 32768 _ _ h75 block_75
  have h77 : x 2523136 = 1480702 := advance x hs 2490368 32768 _ _ h76 block_76
  have h78 : x 2555904 = 2969045 := advance x hs 2523136 32768 _ _ h77 block_77
  have h79 : x 2588672 = 2606816 := advance x hs 2555904 32768 _ _ h78 block_78
  have h80 : x 2621440 = 2999823 := advance x hs 2588672 32768 _ _ h79 block_79
  have h81 : x 2654208 = 1238232 := advance x hs 2621440 32768 _ _ h80 block_80
  have h82 : x 2686976 = 2401376 := advance x hs 2654208 32768 _ _ h81 block_81
  have h83 : x 2719744 = 610035 := advance x hs 2686976 32768 _ _ h82 block_82
  have h84 : x 2752512 = 274334 := advance x hs 2719744 32768 _ _ h83 block_83
  have h85 : x 2785280 = 820914 := advance x hs 2752512 32768 _ _ h84 block_84
  have h86 : x 2818048 = 4043034 := advance x hs 2785280 32768 _ _ h85 block_85
  have h87 : x 2850816 = 3063634 := advance x hs 2818048 32768 _ _ h86 block_86
  have h88 : x 2883584 = 630210 := advance x hs 2850816 32768 _ _ h87 block_87
  have h89 : x 2916352 = 2058264 := advance x hs 2883584 32768 _ _ h88 block_88
  have h90 : x 2949120 = 2768289 := advance x hs 2916352 32768 _ _ h89 block_89
  have h91 : x 2981888 = 1300530 := advance x hs 2949120 32768 _ _ h90 block_90
  have h92 : x 3014656 = 739248 := advance x hs 2981888 32768 _ _ h91 block_91
  have h93 : x 3047424 = 4556857 := advance x hs 3014656 32768 _ _ h92 block_92
  have h94 : x 3080192 = 1670858 := advance x hs 3047424 32768 _ _ h93 block_93
  have h95 : x 3112960 = 339261 := advance x hs 3080192 32768 _ _ h94 block_94
  have h96 : x 3145728 = 4417253 := advance x hs 3112960 32768 _ _ h95 block_95
  have h97 : x 3178496 = 4957538 := advance x hs 3145728 32768 _ _ h96 block_96
  have h98 : x 3211264 = 3661349 := advance x hs 3178496 32768 _ _ h97 block_97
  have h99 : x 3244032 = 6046009 := advance x hs 3211264 32768 _ _ h98 block_98
  have h100 : x 3276800 = 4415999 := advance x hs 3244032 32768 _ _ h99 block_99
  have h101 : x 3309568 = 4105788 := advance x hs 3276800 32768 _ _ h100 block_100
  have h102 : x 3342336 = 674947 := advance x hs 3309568 32768 _ _ h101 block_101
  have h103 : x 3375104 = 6347233 := advance x hs 3342336 32768 _ _ h102 block_102
  have h104 : x 3407872 = 3615539 := advance x hs 3375104 32768 _ _ h103 block_103
  have h105 : x 3440640 = 3157738 := advance x hs 3407872 32768 _ _ h104 block_104
  have h106 : x 3473408 = 3982835 := advance x hs 3440640 32768 _ _ h105 block_105
  have h107 : x 3506176 = 789185 := advance x hs 3473408 32768 _ _ h106 block_106
  have h108 : x 3538944 = 2887377 := advance x hs 3506176 32768 _ _ h107 block_107
  have h109 : x 3571712 = 5913488 := advance x hs 3538944 32768 _ _ h108 block_108
  have h110 : x 3604480 = 1181983 := advance x hs 3571712 32768 _ _ h109 block_109
  have h111 : x 3637248 = 2179410 := advance x hs 3604480 32768 _ _ h110 block_110
  have h112 : x 3670016 = 7132654 := advance x hs 3637248 32768 _ _ h111 block_111
  have h113 : x 3702784 = 5236361 := advance x hs 3670016 32768 _ _ h112 block_112
  have h114 : x 3735552 = 6048061 := advance x hs 3702784 32768 _ _ h113 block_113
  have h115 : x 3768320 = 6343354 := advance x hs 3735552 32768 _ _ h114 block_114
  have h116 : x 3801088 = 6509435 := advance x hs 3768320 32768 _ _ h115 block_115
  have h117 : x 3833856 = 6809327 := advance x hs 3801088 32768 _ _ h116 block_116
  have h118 : x 3866624 = 7721286 := advance x hs 3833856 32768 _ _ h117 block_117
  have h119 : x 3899392 = 3814925 := advance x hs 3866624 32768 _ _ h118 block_118
  have h120 : x 3932160 = 5736337 := advance x hs 3899392 32768 _ _ h119 block_119
  have h121 : x 3964928 = 6222213 := advance x hs 3932160 32768 _ _ h120 block_120
  have h122 : x 3997696 = 4718467 := advance x hs 3964928 32768 _ _ h121 block_121
  have h123 : x 4030464 = 1120291 := advance x hs 3997696 32768 _ _ h122 block_122
  have h124 : x 4063232 = 2966819 := advance x hs 4030464 32768 _ _ h123 block_123
  have h125 : x 4096000 = 244201 := advance x hs 4063232 32768 _ _ h124 block_124
  have h126 : x 4128768 = 4121204 := advance x hs 4096000 32768 _ _ h125 block_125
  have h127 : x 4161536 = 7305407 := advance x hs 4128768 32768 _ _ h126 block_126
  have h128 : x 4194304 = 3812802 := advance x hs 4161536 32768 _ _ h127 block_127
  have h129 : x 4227072 = 7701003 := advance x hs 4194304 32768 _ _ h128 block_128
  have h130 : x 4259840 = 3781752 := advance x hs 4227072 32768 _ _ h129 block_129
  have h131 : x 4292608 = 1035665 := advance x hs 4259840 32768 _ _ h130 block_130
  have h132 : x 4325376 = 6078446 := advance x hs 4292608 32768 _ _ h131 block_131
  have h133 : x 4358144 = 480473 := advance x hs 4325376 32768 _ _ h132 block_132
  have h134 : x 4390912 = 3713200 := advance x hs 4358144 32768 _ _ h133 block_133
  have h135 : x 4423680 = 5396952 := advance x hs 4390912 32768 _ _ h134 block_134
  have h136 : x 4456448 = 4859817 := advance x hs 4423680 32768 _ _ h135 block_135
  have h137 : x 4489216 = 3813208 := advance x hs 4456448 32768 _ _ h136 block_136
  have h138 : x 4521984 = 184479 := advance x hs 4489216 32768 _ _ h137 block_137
  have h139 : x 4554752 = 1726401 := advance x hs 4521984 32768 _ _ h138 block_138
  have h140 : x 4587520 = 5313083 := advance x hs 4554752 32768 _ _ h139 block_139
  have h141 : x 4620288 = 8031703 := advance x hs 4587520 32768 _ _ h140 block_140
  have h142 : x 4653056 = 6671832 := advance x hs 4620288 32768 _ _ h141 block_141
  have h143 : x 4685824 = 3314607 := advance x hs 4653056 32768 _ _ h142 block_142
  have h144 : x 4718592 = 7673219 := advance x hs 4685824 32768 _ _ h143 block_143
  have h145 : x 4751360 = 8410057 := advance x hs 4718592 32768 _ _ h144 block_144
  have h146 : x 4784128 = 3175418 := advance x hs 4751360 32768 _ _ h145 block_145
  have h147 : x 4816896 = 3320807 := advance x hs 4784128 32768 _ _ h146 block_146
  have h148 : x 4849664 = 6355126 := advance x hs 4816896 32768 _ _ h147 block_147
  have h149 : x 4882432 = 6435134 := advance x hs 4849664 32768 _ _ h148 block_148
  have h150 : x 4915200 = 475821 := advance x hs 4882432 32768 _ _ h149 block_149
  have h151 : x 4947968 = 4433843 := advance x hs 4915200 32768 _ _ h150 block_150
  have h152 : x 4980736 = 9936453 := advance x hs 4947968 32768 _ _ h151 block_151
  have h153 : x 5013504 = 3285457 := advance x hs 4980736 32768 _ _ h152 block_152
  have h154 : x 5046272 = 6550056 := advance x hs 5013504 32768 _ _ h153 block_153
  have h155 : x 5079040 = 7861945 := advance x hs 5046272 32768 _ _ h154 block_154
  have h156 : x 5111808 = 2208289 := advance x hs 5079040 32768 _ _ h155 block_155
  have h157 : x 5136020 = 5136271 := advance x hs 5111808 24212 _ _ h156 block_156
  exact h157
