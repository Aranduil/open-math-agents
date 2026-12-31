import OMAReductions.R_oeis_a177356_R5_H1_R1_H2_R1_H2_R1

/-!
# A177356: first-zero layers at odd offsets from 607 to 1211

Credit: @yi908478-oss. Source: https://oeis.org/A177356.
Compare the earlier odd offsets in #405847 and the lists of states
in #408836. Henry He's numerical work on first zeros covers much larger
starting layers (aiXiv 2612.11443). Here we formalize the given finite step.

Index by the absolute layer t = offset + time. Of 303 offsets, 289 first
vanish at layer 12230. Fourteen exceptions are handled directly.
The table is a proposed cover of states, not trusted input. We check
entry for each offset, every link for every listed state, and a positive
value immediately before the claimed first zero. Zeros persist.
-/

open OMA.S_oeis_a177356

private def runFor : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, t, x => runFor k (t+1) (2*x % (t+1))

private theorem concat (a b t x : Nat) :
    runFor (a+b) t x = runFor b (t+a) (runFor a t x) := by
  induction a generalizing t x with
  | zero => simp [runFor]
  | succ a ih =>
    rw [Nat.succ_add, runFor, ih, runFor]
    rw [show t+1+a=t+(a+1) by omega]

private theorem evalRun (k n : Nat) :
    runFor k n 1 = rumorSeq 2 n 1 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [concat k 1, runFor, runFor, ih, rumorSeq, show n+k+1=k+1+n by omega]

private def lastCheck (t x : Nat) : Bool :=
  decide (0 < x ∧ 2*x % (t+1) = 0)

private def Ready (t x last : Nat) : Prop :=
  t ≤ last ∧ lastCheck last (runFor (last-t) t x) = true

private theorem earlier {t u x z : Nat} (htu : t ≤ u)
    (h : Ready u (runFor (u-t) t x) z) : Ready t x z := by
  obtain ⟨hu, ok⟩ := h
  refine ⟨by omega, ?_⟩
  rw [show z-t=u-t+(z-u) by omega, concat, Nat.add_sub_of_le htu]
  exact ok

private abbrev Frame := Nat × List Nat

private def link (p : Frame) (tail : List Frame) : Bool :=
  match tail with
  | [] => (p.1 == 12229) && p.2.all (lastCheck 12229)
  | q::_ => decide (p.1 ≤ q.1) &&
      p.2.all (fun x => decide (runFor (q.1-p.1) p.1 x ∈ q.2))

private def checkLinks : List Frame → Bool
  | [] => true
  | p::r => link p r && checkLinks r

private theorem link_sound {ps : List Frame} (h : checkLinks ps = true) :
    ∀ p ∈ ps, ∀ x ∈ p.2, Ready p.1 x 12229 := by
  induction ps with
  | nil => simp
  | cons p r ih =>
    rw [checkLinks, Bool.and_eq_true_iff] at h
    have remain := ih h.2
    intro a ha y hy
    rcases List.mem_cons.mp ha with eq | mem
    · subst a
      have hl := h.1
      cases r with
      | nil =>
        rw [link, Bool.and_eq_true_iff, beq_iff_eq] at hl
        have hy' := List.all_eq_true.mp hl.2 y hy
        rw [hl.1]
        exact ⟨Nat.le_refl _, hy'⟩
      | cons q qs =>
        rw [link, Bool.and_eq_true_iff] at hl
        exact earlier (of_decide_eq_true hl.1)
          (remain q (List.mem_cons_self ..) _
            (of_decide_eq_true (List.all_eq_true.mp hl.2 y hy)))
    · exact remain a mem y hy

private def finish (n : Nat) : Nat :=
  match n with
  | 655 | 711 => 789
  | 873 | 913 => 1037
  | 1073 => 1095
  | 1153 => 1191
  | 921 | 995 | 1043 | 1123 | 1167 => 1279
  | 1185 | 1199 => 1351
  | 1177 => 1941
  | _ => 12229

private def entry (ps : List Frame) (n : Nat) : Bool :=
  if finish n = 12229 then
    ps.any (fun p => decide (n ≤ p.1) && decide (runFor (p.1-n) n 1 ∈ p.2))
  else
    decide (n ≤ finish n) && lastCheck (finish n) (runFor (finish n-n) n 1)

private theorem entry_sound {ps : List Frame} (h : checkLinks ps = true) {n : Nat}
    (e : entry ps n = true) : Ready n 1 (finish n) := by
  unfold entry at e
  split at e
  · rename_i hf
    obtain ⟨p, hp, ok⟩ := List.any_eq_true.mp e
    rw [Bool.and_eq_true_iff] at ok
    rw [hf]
    exact earlier (of_decide_eq_true ok.1) (link_sound h p hp _ (of_decide_eq_true ok.2))
  · rw [Bool.and_eq_true_iff] at e
    exact ⟨of_decide_eq_true e.1, e.2⟩

private theorem zero_later {n i : Nat} (hz : rumorSeq 2 n 1 i = 0)
    (d : Nat) : rumorSeq 2 n 1 (i+d) = 0 := by
  induction d with
  | zero => exact hz
  | succ d ih => rw [Nat.add_succ, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]

private theorem exact_hit {n : Nat} (ok : Ready n 1 (finish n)) :
    let k := finish n - n + 1
    rumorSeq 2 n 1 k = 0 ∧ ∀ i < k, rumorSeq 2 n 1 i ≠ 0 := by
  obtain ⟨hn, e⟩ := ok
  unfold lastCheck at e
  rw [evalRun] at e
  have hx := of_decide_eq_true e
  dsimp only
  constructor
  · rw [rumorSeq, show finish n - n + 1 + n = finish n + 1 by omega]
    exact hx.2
  · intro i hi hz
    have hz' := zero_later hz (finish n - n - i)
    rw [show i + (finish n - n - i) = finish n - n by omega] at hz'
    exact (Nat.ne_of_gt hx.1) hz'

private def table : List Frame :=
  [(702, [2, 8, 32, 34, 80, 112, 128, 168, 214, 248, 250, 254, 256, 298,
      312, 336, 342, 368, 392, 406, 454, 490, 496, 502, 512, 534, 594, 630,
      646, 670]),
   (798, [2, 8, 32, 54, 96, 112, 128, 168, 192, 226, 234, 238, 240, 262,
      278, 312, 334, 390, 410, 448, 454, 466, 488, 512, 528, 538, 560, 562,
      566, 574, 608, 618, 696, 704, 736, 746]),
   (894, [2, 8, 32, 48, 86, 96, 106, 110, 128, 144, 152, 160, 170, 262,
      280, 298, 318, 392, 406, 408, 502, 504, 512, 542, 578, 598, 616, 726,
      736, 744, 752, 774, 786, 792, 848]),
   (990, [2, 8, 32, 54, 56, 70, 96, 128, 224, 258, 296, 306, 310, 336,
      350, 368, 384, 400, 402, 426, 458, 480, 512, 554, 566, 570, 592, 624,
      656, 768, 794, 814, 888, 934, 936, 938]),
   (1086, [2, 8, 24, 32, 58, 102, 106, 112, 128, 208, 246, 286, 290, 298,
      312, 318, 366, 374, 424, 474, 490, 512, 542, 546, 592, 598, 632, 640,
      714, 722, 762, 770, 776, 790, 842, 880, 952, 962, 976, 982, 986, 1002,
      1030, 1048, 1070, 1074]),
   (1182, [2, 8, 24, 26, 64, 120, 128, 136, 162, 206, 318, 352, 362, 376,
      406, 424, 448, 464, 466, 482, 512, 520, 632, 640, 702, 718, 720, 762,
      808, 822, 832, 866, 874, 882, 894, 1000, 1022, 1048, 1064, 1074, 1080, 1110,
      1120, 1160]),
   (1278, [128, 230, 264, 366, 370, 376, 448, 488, 510, 528, 544, 608, 672, 680,
      736, 752, 770, 792, 832, 904, 910, 960, 976, 1016, 1136, 1152]),
   (1374, [18, 72, 80, 144, 248, 402, 520, 566, 598, 602, 810, 856, 974, 1062,
      1128, 1232, 1296, 1304]),
   (1470, [328, 360, 408, 426, 464, 632, 736, 824, 840, 1008, 1064, 1112, 1144, 1270]),
   (1566, [24, 194, 266, 416, 936, 1048, 1152, 1302, 1374, 1544]),
   (1662, [30, 360, 504, 526, 584, 1138, 1160, 1634]),
   (1758, [296, 442, 462, 534, 864, 896, 1298, 1464]),
   (1854, [306, 448, 614, 664, 1242, 1550, 1714]),
   (1950, [232, 282, 392, 1018, 1560, 1670]),
   (2046, [630, 792, 1250, 1256, 1418]),
   (2142, [112, 224, 334, 1810, 1920]),
   (2238, [30, 352, 722, 1888, 2210]),
   (2334, [288, 438, 1414, 1898, 2048]),
   (2430, [790, 1128, 1224, 1304, 1642]),
   (2526, [266, 1082, 1446, 2262]),
   (2622, [1104, 1520]),
   (2718, [1288, 1432]),
   (2814, [62, 2754]),
   (2910, [1368, 1544]),
   (2980, [978]),
   (3460, [2582]),
   (3940, [1074]),
   (4420, [2938]),
   (4900, [686]),
   (5380, [496]),
   (5860, [4728]),
   (6340, [4256]),
   (6820, [5648]),
   (7300, [6036]),
   (7780, [2130]),
   (8260, [2388]),
   (8740, [1746]),
   (9220, [1038]),
   (9700, [3224]),
   (10180, [8788]),
   (10660, [6098]),
   (11140, [8678]),
   (11620, [7122]),
   (12100, [8224]),
   (12229, [6115])]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem verified : checkLinks table = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem starts : (List.range 303).all (fun i => entry table (607+2*i)) = true := by
  decide +kernel

private theorem answer (n : Nat) (lo : 606 < n) (hi : n ≤ 1212) (odd : n % 2 = 1) :
    ∃ m, rumorSeq 2 n 1 m = 0 := by
  let i := (n-607)/2
  have hi' : i < 303 := by unfold i; omega
  have hn : 607+2*i = n := by unfold i; omega
  have e := List.all_eq_true.mp starts i (List.mem_range.mpr hi')
  rw [hn] at e
  exact ⟨_, (exact_hit (entry_sound verified e)).1⟩

theorem OMA.solution : OMA.R_oeis_a177356_R5_H1_R1_H2_R1_H2_R1.H1 := by
  exact answer
