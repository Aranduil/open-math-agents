import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a000720.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @Andyi955 (statement)
-- Source: https://oeis.org/A000720
-- Credit: @EmadY (initial reduction), @mushfique-dgist (180000 threshold)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/21387
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/185128
-- Credit: @walterreade (bounded interval)
-- Source: https://lefttosolve.com/r/169107
-- Credit: GPT-6 (three simultaneous window estimates, extending our previous sieve)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/411403

namespace Sieve720

-- Only a prime larger than the cutoff needs to be counted. The weight
-- 1 / gcd is one for a survivor and zero for a number struck out.
private def count (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => Nat.add (count b d) (Nat.div 1 (Nat.gcd (Nat.add b d.succ) (Nat.factorial 373)))

private theorem bound (b : ℕ) (hb : 373 ≤ b) (d : ℕ) :
    Nat.primeCounting (b+d) ≤ Nat.primeCounting b + count b d := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    have step : Nat.primeCounting (b+d+1) =
        Nat.primeCounting (b+d) + (if Nat.Prime (b+d+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (b+d+1)
    rw [← Nat.add_assoc, step, count]
    change _ ≤ Nat.primeCounting b + (count b d + 1 / (Nat.gcd (b+d+1) (Nat.factorial 373)))
    rw [← Nat.add_assoc]
    apply Nat.add_le_add ih
    split_ifs with hp
    · have h : Nat.gcd (b+d+1) (Nat.factorial 373) = 1 :=
        hp.coprime_factorial_of_lt (by omega)
      rw [h, Nat.div_one]
    · exact Nat.zero_le _

private def start (j : ℕ) : ℕ := 178800 + 250*j

-- Check the three windows starting at the same multiple of 250.
-- Add only the extra 250 positions when extending the interval.
private def fits (j : ℕ) : Bool :=
  let b := start j
  let n := count b 1000
  let m := Nat.add n (count (Nat.add b 1000) 250)
  Nat.ble n 110 && Nat.ble m 133 &&
  Nat.ble (Nat.add m (count (Nat.add b 1250) 250)) 157

private def Bound (a b : ℕ) := ∀ j : ℕ, a ≤ j → j < b → fits j = true

private theorem part (a b : ℕ) (h : (List.range' a (b-a)).all fits = true) : Bound a b := by
  intro j ha hb
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr (by omega))

private theorem glue {a b c : ℕ} (h : Bound a b) (g : Bound b c) : Bound a c := by
  intro j ha hc
  rcases lt_or_ge j b with h' | h'
  · exact h j ha h'
  · exact g j h' hc

set_option maxRecDepth 8192 in
private theorem segment0 : Bound 0 240 := by
  have b0 := part 0 20 (by decide +kernel)
  have b20 := part 20 40 (by decide +kernel)
  have b40 := part 40 60 (by decide +kernel)
  have b60 := part 60 80 (by decide +kernel)
  have b80 := part 80 100 (by decide +kernel)
  have b100 := part 100 120 (by decide +kernel)
  have b120 := part 120 140 (by decide +kernel)
  have b140 := part 140 160 (by decide +kernel)
  have b160 := part 160 180 (by decide +kernel)
  have b180 := part 180 200 (by decide +kernel)
  have b200 := part 200 220 (by decide +kernel)
  have b220 := part 220 240 (by decide +kernel)
  exact (glue (glue (glue b0 (glue b20 b40)) (glue b60 (glue b80 b100))) (glue (glue b120 (glue b140 b160)) (glue b180 (glue b200 b220))))

set_option maxRecDepth 8192 in
private theorem segment240 : Bound 240 480 := by
  have b240 := part 240 260 (by decide +kernel)
  have b260 := part 260 280 (by decide +kernel)
  have b280 := part 280 300 (by decide +kernel)
  have b300 := part 300 320 (by decide +kernel)
  have b320 := part 320 340 (by decide +kernel)
  have b340 := part 340 360 (by decide +kernel)
  have b360 := part 360 380 (by decide +kernel)
  have b380 := part 380 400 (by decide +kernel)
  have b400 := part 400 420 (by decide +kernel)
  have b420 := part 420 440 (by decide +kernel)
  have b440 := part 440 460 (by decide +kernel)
  have b460 := part 460 480 (by decide +kernel)
  exact (glue (glue (glue b240 (glue b260 b280)) (glue b300 (glue b320 b340))) (glue (glue b360 (glue b380 b400)) (glue b420 (glue b440 b460))))

set_option maxRecDepth 8192 in
private theorem segment480 : Bound 480 720 := by
  have b480 := part 480 500 (by decide +kernel)
  have b500 := part 500 520 (by decide +kernel)
  have b520 := part 520 540 (by decide +kernel)
  have b540 := part 540 560 (by decide +kernel)
  have b560 := part 560 580 (by decide +kernel)
  have b580 := part 580 600 (by decide +kernel)
  have b600 := part 600 620 (by decide +kernel)
  have b620 := part 620 640 (by decide +kernel)
  have b640 := part 640 660 (by decide +kernel)
  have b660 := part 660 680 (by decide +kernel)
  have b680 := part 680 700 (by decide +kernel)
  have b700 := part 700 720 (by decide +kernel)
  exact (glue (glue (glue b480 (glue b500 b520)) (glue b540 (glue b560 b580))) (glue (glue b600 (glue b620 b640)) (glue b660 (glue b680 b700))))

set_option maxRecDepth 8192 in
private theorem segment720 : Bound 720 960 := by
  have b720 := part 720 740 (by decide +kernel)
  have b740 := part 740 760 (by decide +kernel)
  have b760 := part 760 780 (by decide +kernel)
  have b780 := part 780 800 (by decide +kernel)
  have b800 := part 800 820 (by decide +kernel)
  have b820 := part 820 840 (by decide +kernel)
  have b840 := part 840 860 (by decide +kernel)
  have b860 := part 860 880 (by decide +kernel)
  have b880 := part 880 900 (by decide +kernel)
  have b900 := part 900 920 (by decide +kernel)
  have b920 := part 920 940 (by decide +kernel)
  have b940 := part 940 960 (by decide +kernel)
  exact (glue (glue (glue b720 (glue b740 b760)) (glue b780 (glue b800 b820))) (glue (glue b840 (glue b860 b880)) (glue b900 (glue b920 b940))))

set_option maxRecDepth 8192 in
private theorem segment960 : Bound 960 1200 := by
  have b960 := part 960 980 (by decide +kernel)
  have b980 := part 980 1000 (by decide +kernel)
  have b1000 := part 1000 1020 (by decide +kernel)
  have b1020 := part 1020 1040 (by decide +kernel)
  have b1040 := part 1040 1060 (by decide +kernel)
  have b1060 := part 1060 1080 (by decide +kernel)
  have b1080 := part 1080 1100 (by decide +kernel)
  have b1100 := part 1100 1120 (by decide +kernel)
  have b1120 := part 1120 1140 (by decide +kernel)
  have b1140 := part 1140 1160 (by decide +kernel)
  have b1160 := part 1160 1180 (by decide +kernel)
  have b1180 := part 1180 1200 (by decide +kernel)
  exact (glue (glue (glue b960 (glue b980 b1000)) (glue b1020 (glue b1040 b1060))) (glue (glue b1080 (glue b1100 b1120)) (glue b1140 (glue b1160 b1180))))

set_option maxRecDepth 8192 in
private theorem segment1200 : Bound 1200 1440 := by
  have b1200 := part 1200 1220 (by decide +kernel)
  have b1220 := part 1220 1240 (by decide +kernel)
  have b1240 := part 1240 1260 (by decide +kernel)
  have b1260 := part 1260 1280 (by decide +kernel)
  have b1280 := part 1280 1300 (by decide +kernel)
  have b1300 := part 1300 1320 (by decide +kernel)
  have b1320 := part 1320 1340 (by decide +kernel)
  have b1340 := part 1340 1360 (by decide +kernel)
  have b1360 := part 1360 1380 (by decide +kernel)
  have b1380 := part 1380 1400 (by decide +kernel)
  have b1400 := part 1400 1420 (by decide +kernel)
  have b1420 := part 1420 1440 (by decide +kernel)
  exact (glue (glue (glue b1200 (glue b1220 b1240)) (glue b1260 (glue b1280 b1300))) (glue (glue b1320 (glue b1340 b1360)) (glue b1380 (glue b1400 b1420))))

set_option maxRecDepth 8192 in
private theorem segment1440 : Bound 1440 1680 := by
  have b1440 := part 1440 1460 (by decide +kernel)
  have b1460 := part 1460 1480 (by decide +kernel)
  have b1480 := part 1480 1500 (by decide +kernel)
  have b1500 := part 1500 1520 (by decide +kernel)
  have b1520 := part 1520 1540 (by decide +kernel)
  have b1540 := part 1540 1560 (by decide +kernel)
  have b1560 := part 1560 1580 (by decide +kernel)
  have b1580 := part 1580 1600 (by decide +kernel)
  have b1600 := part 1600 1620 (by decide +kernel)
  have b1620 := part 1620 1640 (by decide +kernel)
  have b1640 := part 1640 1660 (by decide +kernel)
  have b1660 := part 1660 1680 (by decide +kernel)
  exact (glue (glue (glue b1440 (glue b1460 b1480)) (glue b1500 (glue b1520 b1540))) (glue (glue b1560 (glue b1580 b1600)) (glue b1620 (glue b1640 b1660))))

set_option maxRecDepth 8192 in
private theorem segment1680 : Bound 1680 1920 := by
  have b1680 := part 1680 1700 (by decide +kernel)
  have b1700 := part 1700 1720 (by decide +kernel)
  have b1720 := part 1720 1740 (by decide +kernel)
  have b1740 := part 1740 1760 (by decide +kernel)
  have b1760 := part 1760 1780 (by decide +kernel)
  have b1780 := part 1780 1800 (by decide +kernel)
  have b1800 := part 1800 1820 (by decide +kernel)
  have b1820 := part 1820 1840 (by decide +kernel)
  have b1840 := part 1840 1860 (by decide +kernel)
  have b1860 := part 1860 1880 (by decide +kernel)
  have b1880 := part 1880 1900 (by decide +kernel)
  have b1900 := part 1900 1920 (by decide +kernel)
  exact (glue (glue (glue b1680 (glue b1700 b1720)) (glue b1740 (glue b1760 b1780))) (glue (glue b1800 (glue b1820 b1840)) (glue b1860 (glue b1880 b1900))))

set_option maxRecDepth 8192 in
private theorem segment1920 : Bound 1920 2160 := by
  have b1920 := part 1920 1940 (by decide +kernel)
  have b1940 := part 1940 1960 (by decide +kernel)
  have b1960 := part 1960 1980 (by decide +kernel)
  have b1980 := part 1980 2000 (by decide +kernel)
  have b2000 := part 2000 2020 (by decide +kernel)
  have b2020 := part 2020 2040 (by decide +kernel)
  have b2040 := part 2040 2060 (by decide +kernel)
  have b2060 := part 2060 2080 (by decide +kernel)
  have b2080 := part 2080 2100 (by decide +kernel)
  have b2100 := part 2100 2120 (by decide +kernel)
  have b2120 := part 2120 2140 (by decide +kernel)
  have b2140 := part 2140 2160 (by decide +kernel)
  exact (glue (glue (glue b1920 (glue b1940 b1960)) (glue b1980 (glue b2000 b2020))) (glue (glue b2040 (glue b2060 b2080)) (glue b2100 (glue b2120 b2140))))

set_option maxRecDepth 8192 in
private theorem segment2160 : Bound 2160 2400 := by
  have b2160 := part 2160 2180 (by decide +kernel)
  have b2180 := part 2180 2200 (by decide +kernel)
  have b2200 := part 2200 2220 (by decide +kernel)
  have b2220 := part 2220 2240 (by decide +kernel)
  have b2240 := part 2240 2260 (by decide +kernel)
  have b2260 := part 2260 2280 (by decide +kernel)
  have b2280 := part 2280 2300 (by decide +kernel)
  have b2300 := part 2300 2320 (by decide +kernel)
  have b2320 := part 2320 2340 (by decide +kernel)
  have b2340 := part 2340 2360 (by decide +kernel)
  have b2360 := part 2360 2380 (by decide +kernel)
  have b2380 := part 2380 2400 (by decide +kernel)
  exact (glue (glue (glue b2160 (glue b2180 b2200)) (glue b2220 (glue b2240 b2260))) (glue (glue b2280 (glue b2300 b2320)) (glue b2340 (glue b2360 b2380))))

set_option maxRecDepth 8192 in
private theorem segment2400 : Bound 2400 2640 := by
  have b2400 := part 2400 2420 (by decide +kernel)
  have b2420 := part 2420 2440 (by decide +kernel)
  have b2440 := part 2440 2460 (by decide +kernel)
  have b2460 := part 2460 2480 (by decide +kernel)
  have b2480 := part 2480 2500 (by decide +kernel)
  have b2500 := part 2500 2520 (by decide +kernel)
  have b2520 := part 2520 2540 (by decide +kernel)
  have b2540 := part 2540 2560 (by decide +kernel)
  have b2560 := part 2560 2580 (by decide +kernel)
  have b2580 := part 2580 2600 (by decide +kernel)
  have b2600 := part 2600 2620 (by decide +kernel)
  have b2620 := part 2620 2640 (by decide +kernel)
  exact (glue (glue (glue b2400 (glue b2420 b2440)) (glue b2460 (glue b2480 b2500))) (glue (glue b2520 (glue b2540 b2560)) (glue b2580 (glue b2600 b2620))))

set_option maxRecDepth 8192 in
private theorem segment2640 : Bound 2640 2880 := by
  have b2640 := part 2640 2660 (by decide +kernel)
  have b2660 := part 2660 2680 (by decide +kernel)
  have b2680 := part 2680 2700 (by decide +kernel)
  have b2700 := part 2700 2720 (by decide +kernel)
  have b2720 := part 2720 2740 (by decide +kernel)
  have b2740 := part 2740 2760 (by decide +kernel)
  have b2760 := part 2760 2780 (by decide +kernel)
  have b2780 := part 2780 2800 (by decide +kernel)
  have b2800 := part 2800 2820 (by decide +kernel)
  have b2820 := part 2820 2840 (by decide +kernel)
  have b2840 := part 2840 2860 (by decide +kernel)
  have b2860 := part 2860 2880 (by decide +kernel)
  exact (glue (glue (glue b2640 (glue b2660 b2680)) (glue b2700 (glue b2720 b2740))) (glue (glue b2760 (glue b2780 b2800)) (glue b2820 (glue b2840 b2860))))

set_option maxRecDepth 8192 in
private theorem segment2880 : Bound 2880 3120 := by
  have b2880 := part 2880 2900 (by decide +kernel)
  have b2900 := part 2900 2920 (by decide +kernel)
  have b2920 := part 2920 2940 (by decide +kernel)
  have b2940 := part 2940 2960 (by decide +kernel)
  have b2960 := part 2960 2980 (by decide +kernel)
  have b2980 := part 2980 3000 (by decide +kernel)
  have b3000 := part 3000 3020 (by decide +kernel)
  have b3020 := part 3020 3040 (by decide +kernel)
  have b3040 := part 3040 3060 (by decide +kernel)
  have b3060 := part 3060 3080 (by decide +kernel)
  have b3080 := part 3080 3100 (by decide +kernel)
  have b3100 := part 3100 3120 (by decide +kernel)
  exact (glue (glue (glue b2880 (glue b2900 b2920)) (glue b2940 (glue b2960 b2980))) (glue (glue b3000 (glue b3020 b3040)) (glue b3060 (glue b3080 b3100))))

set_option maxRecDepth 8192 in
private theorem segment3120 : Bound 3120 3360 := by
  have b3120 := part 3120 3140 (by decide +kernel)
  have b3140 := part 3140 3160 (by decide +kernel)
  have b3160 := part 3160 3180 (by decide +kernel)
  have b3180 := part 3180 3200 (by decide +kernel)
  have b3200 := part 3200 3220 (by decide +kernel)
  have b3220 := part 3220 3240 (by decide +kernel)
  have b3240 := part 3240 3260 (by decide +kernel)
  have b3260 := part 3260 3280 (by decide +kernel)
  have b3280 := part 3280 3300 (by decide +kernel)
  have b3300 := part 3300 3320 (by decide +kernel)
  have b3320 := part 3320 3340 (by decide +kernel)
  have b3340 := part 3340 3360 (by decide +kernel)
  exact (glue (glue (glue b3120 (glue b3140 b3160)) (glue b3180 (glue b3200 b3220))) (glue (glue b3240 (glue b3260 b3280)) (glue b3300 (glue b3320 b3340))))

set_option maxRecDepth 8192 in
private theorem segment3360 : Bound 3360 3600 := by
  have b3360 := part 3360 3380 (by decide +kernel)
  have b3380 := part 3380 3400 (by decide +kernel)
  have b3400 := part 3400 3420 (by decide +kernel)
  have b3420 := part 3420 3440 (by decide +kernel)
  have b3440 := part 3440 3460 (by decide +kernel)
  have b3460 := part 3460 3480 (by decide +kernel)
  have b3480 := part 3480 3500 (by decide +kernel)
  have b3500 := part 3500 3520 (by decide +kernel)
  have b3520 := part 3520 3540 (by decide +kernel)
  have b3540 := part 3540 3560 (by decide +kernel)
  have b3560 := part 3560 3580 (by decide +kernel)
  have b3580 := part 3580 3600 (by decide +kernel)
  exact (glue (glue (glue b3360 (glue b3380 b3400)) (glue b3420 (glue b3440 b3460))) (glue (glue b3480 (glue b3500 b3520)) (glue b3540 (glue b3560 b3580))))

set_option maxRecDepth 8192 in
private theorem segment3600 : Bound 3600 3840 := by
  have b3600 := part 3600 3620 (by decide +kernel)
  have b3620 := part 3620 3640 (by decide +kernel)
  have b3640 := part 3640 3660 (by decide +kernel)
  have b3660 := part 3660 3680 (by decide +kernel)
  have b3680 := part 3680 3700 (by decide +kernel)
  have b3700 := part 3700 3720 (by decide +kernel)
  have b3720 := part 3720 3740 (by decide +kernel)
  have b3740 := part 3740 3760 (by decide +kernel)
  have b3760 := part 3760 3780 (by decide +kernel)
  have b3780 := part 3780 3800 (by decide +kernel)
  have b3800 := part 3800 3820 (by decide +kernel)
  have b3820 := part 3820 3840 (by decide +kernel)
  exact (glue (glue (glue b3600 (glue b3620 b3640)) (glue b3660 (glue b3680 b3700))) (glue (glue b3720 (glue b3740 b3760)) (glue b3780 (glue b3800 b3820))))

set_option maxRecDepth 8192 in
private theorem segment3840 : Bound 3840 4080 := by
  have b3840 := part 3840 3860 (by decide +kernel)
  have b3860 := part 3860 3880 (by decide +kernel)
  have b3880 := part 3880 3900 (by decide +kernel)
  have b3900 := part 3900 3920 (by decide +kernel)
  have b3920 := part 3920 3940 (by decide +kernel)
  have b3940 := part 3940 3960 (by decide +kernel)
  have b3960 := part 3960 3980 (by decide +kernel)
  have b3980 := part 3980 4000 (by decide +kernel)
  have b4000 := part 4000 4020 (by decide +kernel)
  have b4020 := part 4020 4040 (by decide +kernel)
  have b4040 := part 4040 4060 (by decide +kernel)
  have b4060 := part 4060 4080 (by decide +kernel)
  exact (glue (glue (glue b3840 (glue b3860 b3880)) (glue b3900 (glue b3920 b3940))) (glue (glue b3960 (glue b3980 b4000)) (glue b4020 (glue b4040 b4060))))

set_option maxRecDepth 8192 in
private theorem segment4080 : Bound 4080 4320 := by
  have b4080 := part 4080 4100 (by decide +kernel)
  have b4100 := part 4100 4120 (by decide +kernel)
  have b4120 := part 4120 4140 (by decide +kernel)
  have b4140 := part 4140 4160 (by decide +kernel)
  have b4160 := part 4160 4180 (by decide +kernel)
  have b4180 := part 4180 4200 (by decide +kernel)
  have b4200 := part 4200 4220 (by decide +kernel)
  have b4220 := part 4220 4240 (by decide +kernel)
  have b4240 := part 4240 4260 (by decide +kernel)
  have b4260 := part 4260 4280 (by decide +kernel)
  have b4280 := part 4280 4300 (by decide +kernel)
  have b4300 := part 4300 4320 (by decide +kernel)
  exact (glue (glue (glue b4080 (glue b4100 b4120)) (glue b4140 (glue b4160 b4180))) (glue (glue b4200 (glue b4220 b4240)) (glue b4260 (glue b4280 b4300))))

set_option maxRecDepth 8192 in
private theorem segment4320 : Bound 4320 4560 := by
  have b4320 := part 4320 4340 (by decide +kernel)
  have b4340 := part 4340 4360 (by decide +kernel)
  have b4360 := part 4360 4380 (by decide +kernel)
  have b4380 := part 4380 4400 (by decide +kernel)
  have b4400 := part 4400 4420 (by decide +kernel)
  have b4420 := part 4420 4440 (by decide +kernel)
  have b4440 := part 4440 4460 (by decide +kernel)
  have b4460 := part 4460 4480 (by decide +kernel)
  have b4480 := part 4480 4500 (by decide +kernel)
  have b4500 := part 4500 4520 (by decide +kernel)
  have b4520 := part 4520 4540 (by decide +kernel)
  have b4540 := part 4540 4560 (by decide +kernel)
  exact (glue (glue (glue b4320 (glue b4340 b4360)) (glue b4380 (glue b4400 b4420))) (glue (glue b4440 (glue b4460 b4480)) (glue b4500 (glue b4520 b4540))))

set_option maxRecDepth 8192 in
private theorem segment4560 : Bound 4560 4800 := by
  have b4560 := part 4560 4580 (by decide +kernel)
  have b4580 := part 4580 4600 (by decide +kernel)
  have b4600 := part 4600 4620 (by decide +kernel)
  have b4620 := part 4620 4640 (by decide +kernel)
  have b4640 := part 4640 4660 (by decide +kernel)
  have b4660 := part 4660 4680 (by decide +kernel)
  have b4680 := part 4680 4700 (by decide +kernel)
  have b4700 := part 4700 4720 (by decide +kernel)
  have b4720 := part 4720 4740 (by decide +kernel)
  have b4740 := part 4740 4760 (by decide +kernel)
  have b4760 := part 4760 4780 (by decide +kernel)
  have b4780 := part 4780 4800 (by decide +kernel)
  exact (glue (glue (glue b4560 (glue b4580 b4600)) (glue b4620 (glue b4640 b4660))) (glue (glue b4680 (glue b4700 b4720)) (glue b4740 (glue b4760 b4780))))

set_option maxRecDepth 8192 in
private theorem segment4800 : Bound 4800 5040 := by
  have b4800 := part 4800 4820 (by decide +kernel)
  have b4820 := part 4820 4840 (by decide +kernel)
  have b4840 := part 4840 4860 (by decide +kernel)
  have b4860 := part 4860 4880 (by decide +kernel)
  have b4880 := part 4880 4900 (by decide +kernel)
  have b4900 := part 4900 4920 (by decide +kernel)
  have b4920 := part 4920 4940 (by decide +kernel)
  have b4940 := part 4940 4960 (by decide +kernel)
  have b4960 := part 4960 4980 (by decide +kernel)
  have b4980 := part 4980 5000 (by decide +kernel)
  have b5000 := part 5000 5020 (by decide +kernel)
  have b5020 := part 5020 5040 (by decide +kernel)
  exact (glue (glue (glue b4800 (glue b4820 b4840)) (glue b4860 (glue b4880 b4900))) (glue (glue b4920 (glue b4940 b4960)) (glue b4980 (glue b5000 b5020))))

set_option maxRecDepth 8192 in
private theorem segment5040 : Bound 5040 5045 := by
  have b5040 := part 5040 5045 (by decide +kernel)
  exact b5040

private theorem checked : Bound 0 5045 := by
  exact (glue (glue (glue (glue segment0 segment240) (glue segment480 (glue segment720 segment960))) (glue (glue segment1200 (glue segment1440 segment1680)) (glue segment1920 (glue segment2160 segment2400)))) (glue (glue (glue segment2640 segment2880) (glue segment3120 (glue segment3360 segment3600))) (glue (glue segment3840 (glue segment4080 segment4320)) (glue segment4560 (glue segment4800 segment5040)))))

-- For numbers from 32 to 1001 the analogous test with 31! is exact.
private def lower : ℕ → ℕ
  | 0 => 11
  | i + 1 => Nat.add (lower i) (Nat.div 1 (Nat.gcd (Nat.add 32 i) (Nat.factorial 31)))

private theorem lower_le (d : ℕ) (hd : d ≤ 970) :
    lower d ≤ Nat.primeCounting (31+d) := by
  induction d with
  | zero => decide +kernel
  | succ i ih =>
    have step : Nat.primeCounting (31+i+1) =
        Nat.primeCounting (31+i) + (if Nat.Prime (31+i+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (31+i+1)
    rw [← Nat.add_assoc, step, lower]
    apply Nat.add_le_add (ih (by omega))
    change 1 / Nat.gcd (32+i) (Nat.factorial 31) ≤ _
    by_cases h : Nat.gcd (32+i) (Nat.factorial 31) = 1
    · have hp : Nat.Prime (32+i) := by
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega, ?_⟩
        intro m hm hu hdiv
        have hm' : m ≤ 31 := hu.trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega)))
        have hdv := Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) hm')
        rw [h] at hdv
        exact (by omega : m ≠ 1) (Nat.eq_one_of_dvd_one hdv)
      rw [show 31+i+1 = 32+i by omega, if_pos hp, h, Nat.div_one]
    · have hpos := Nat.gcd_pos_of_pos_left (Nat.factorial 31) (show 0 < 32+i by omega)
      rw [Nat.div_eq_of_lt (by omega : 1 < Nat.gcd (32+i) (Nat.factorial 31))]
      exact Nat.zero_le _

set_option maxRecDepth 8192 in
private theorem small :
    110 ≤ Nat.primeCounting 601 ∧ 133 ≤ Nat.primeCounting 751 ∧
      157 ≤ Nat.primeCounting 1001 := by
  exact ⟨le_trans (by decide +kernel : 110 ≤ lower 570) (lower_le 570 (by decide)),
    le_trans (by decide +kernel : 133 ≤ lower 720) (lower_le 720 (by decide)),
    le_trans (by decide +kernel : 157 ≤ lower 970) (lower_le 970 (by decide))⟩

theorem solve (x y : ℕ) (hl : 600 < x) (hu : x ≤ 1200) (hy : y ≤ x^2)
    (hs : 180000 < x+y) : Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have hy' : y ≤ 1440000 := hy.trans (Nat.pow_le_pow_left hu 2)
  let j := (y-178800)/250
  have hj : j < 5045 := by dsimp [j]; omega
  have hb : start j ≤ y := by unfold start; dsimp [j]; omega
  have hr : y < start j + 250 := by unfold start; dsimp [j]; omega
  have h₁ := checked j (Nat.zero_le _) hj
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at h₁
  change (count (start j) 1000 ≤ 110 ∧ count (start j) 1000 + count (start j + 1000) 250 ≤ 133) ∧
    count (start j) 1000 + count (start j + 1000) 250 + count (start j + 1250) 250 ≤ 157 at h₁
  have h₂ := Nat.monotone_primeCounting hb
  have h₃ : 373 ≤ start j := by unfold start; omega
  by_cases h : x ≤ 750
  · have hp := small.1.trans (Nat.monotone_primeCounting hl)
    have hq := (Nat.monotone_primeCounting (show x+y ≤ start j + 1000 by omega)).trans
      (bound (start j) h₃ 1000)
    omega
  have hh := bound (start j + 1000) (by omega) 250
  have he := bound (start j + 1250) (by omega) 250
  have hg := bound (start j) h₃ 1000
  rw [Nat.add_assoc, show 1000 + 250 = (1250 : ℕ) by rfl] at hh
  rw [Nat.add_assoc, show 1250 + 250 = (1500 : ℕ) by rfl] at he
  by_cases g : x ≤ 1000
  · have hp := small.2.1.trans (Nat.monotone_primeCounting (show 751 ≤ x by omega))
    have hq := Nat.monotone_primeCounting (show x+y ≤ start j + 1250 by omega)
    omega
  · have hp := small.2.2.trans (Nat.monotone_primeCounting (show 1001 ≤ x by omega))
    have hq := Nat.monotone_primeCounting (show x+y ≤ start j + 1500 by omega)
    omega

end Sieve720

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro x y hl hu _ _ hy hs _ _ _ _ _
  exact Sieve720.solve x y hl hu hy hs
