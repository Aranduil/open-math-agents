import OMAReductions.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1

/-!
The witness M = 36509 >= 600 works for all K with 300 < K <= 600:
advancing the recurrence in 500-step blocks reaches n = 36500, and
D 36509 .. D 36514 are all strictly positive.
-/

namespace OMA.A182510Range600
open OeisA182510

def D (n : ℕ) : ℤ :=
  (((Finset.range n).filter (fun i => 0 < a i)).card : ℤ) -
    (((Finset.range n).filter (fun i => a i < 0)).card : ℤ)

def score (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem nextD (n : ℕ) : D (n + 1) = D n + score (a n) := by
  unfold D score
  rw [Finset.range_add_one]
  by_cases h : 0 < a n <;> by_cases h' : a n < 0 <;>
    simp [Finset.filter_insert, h, h'] <;> omega

def State (n : ℕ) (x y d : ℤ) : Prop :=
  x = a n ∧ y = a (n + 1) ∧ d = D n

theorem step {n : ℕ} {x y d : ℤ} (h : State n x y d) :
    State (n + 1) y (Int.xor y (n + 2 : ℤ) - x) (d + score x) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, by rw [a], (nextD n).symm⟩

def run (u v b : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0, _, x, y, d => decide (x = u ∧ y = v ∧ d = b)
  | l + 1, n, x, y, d =>
    run u v b l (n + 1) y (Int.xor y (n + 2 : ℤ) - x) (d + score x)

theorem block (l n : ℕ) {x y d : ℤ} (u v b : ℤ)
    (h : State n x y d) (hr : run u v b l n x y d = true) :
    State (n + l) u v b := by
  induction l generalizing n x y d with
  | zero =>
    simp only [run, decide_eq_true_eq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact h
  | succ l ih =>
    simp only [run] at hr
    rw [show n + (l + 1) = n + 1 + l by omega]
    exact ih _ (step h) hr

private theorem start : State 0 0 1 0 := by
  simp [State, D, a]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s500 : State 500 (-8703) (-5929) (-12) :=
  block 500 0 (-8703) (-5929) (-12) start (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s1000 : State 1000 16132 45998 (-18) :=
  block 500 500 16132 45998 (-18) s500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s1500 : State 1500 77208 (-107051) (-16) :=
  block 500 1000 77208 (-107051) (-16) s1000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s2000 : State 2000 (-238591) (-91225) (-16) :=
  block 500 1500 (-238591) (-91225) (-16) s1500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s2500 : State 2500 252984 149950 (-18) :=
  block 500 2000 252984 149950 (-18) s2000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s3000 : State 3000 (-216296) (-280351) (-16) :=
  block 500 2500 (-216296) (-280351) (-16) s2500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s3500 : State 3500 (-14831) 179583 (-18) :=
  block 500 3000 (-14831) 179583 (-18) s3000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s4000 : State 4000 232964 103694 (-20) :=
  block 500 3500 232964 103694 (-20) s3500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s4500 : State 4500 (-96224) (-582667) (-18) :=
  block 500 4000 (-96224) (-582667) (-18) s4000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s5000 : State 5000 (-402559) 209279 (-18) :=
  block 500 4500 (-402559) 209279 (-18) s4500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s5500 : State 5500 927912 427902 (-18) :=
  block 500 5000 927912 427902 (-18) s5000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s6000 : State 6000 (-472640) (-973439) (-16) :=
  block 500 5500 (-472640) (-973439) (-16) s5500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s6500 : State 6500 (-746255) 114263 (-18) :=
  block 500 6000 (-746255) 114263 (-18) s6000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s7000 : State 7000 1020228 800126 (-18) :=
  block 500 6500 1020228 800126 (-18) s6500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s7500 : State 7500 (-234664) (-1375787) (-16) :=
  block 500 7000 (-234664) (-1375787) (-16) s7000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s8000 : State 8000 (-1206383) 220391 (-18) :=
  block 500 7500 (-1206383) 220391 (-18) s7500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s8500 : State 8500 1872600 2201582 (-18) :=
  block 500 8000 1872600 2201582 (-18) s8000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s9000 : State 9000 2015160 (-1593215) (-16) :=
  block 500 8500 2015160 (-1593215) (-16) s8500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s9500 : State 9500 (-3799103) (-2237601) (-16) :=
  block 500 9000 (-3799103) (-2237601) (-16) s9000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s10000 : State 10000 1583332 3919870 (-18) :=
  block 500 9500 1583332 3919870 (-18) s9500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s10500 : State 10500 2485984 (-1659339) (-16) :=
  block 500 10000 2485984 (-1659339) (-16) s10000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s11000 : State 11000 (-4542031) (-2796225) (-16) :=
  block 500 10500 (-4542031) (-2796225) (-16) s10500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s11500 : State 11500 1713352 4704782 (-18) :=
  block 500 11000 1713352 4704782 (-18) s11000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s12000 : State 12000 3481376 (-1134655) (-16) :=
  block 500 11500 3481376 (-1134655) (-16) s11500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s12500 : State 12500 (-4742207) (-3444809) (-16) :=
  block 500 12000 (-4742207) (-3444809) (-16) s12000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s13000 : State 13000 1638276 5169902 (-18) :=
  block 500 12500 1638276 5169902 (-18) s12500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s13500 : State 13500 3532664 (-1481003) (-16) :=
  block 500 13000 3532664 (-1481003) (-16) s13000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s14000 : State 14000 (-5096895) (-3806777) (-16) :=
  block 500 13500 (-5096895) (-3806777) (-16) s13500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s14500 : State 14500 1978168 5760702 (-18) :=
  block 500 14000 1978168 5760702 (-18) s14000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s15000 : State 15000 3271096 (-2337375) (-16) :=
  block 500 14500 3271096 (-2337375) (-16) s14500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s15500 : State 15500 (-5434927) (-3306593) (-16) :=
  block 500 15000 (-5434927) (-3306593) (-16) s15000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s16000 : State 16000 1875204 5419726 (-18) :=
  block 500 15500 1875204 5419726 (-18) s15500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s16500 : State 16500 2236800 (-1894795) (-16) :=
  block 500 16000 2236800 (-1894795) (-16) s16000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s17000 : State 17000 (-1544063) (-794465) (-16) :=
  block 500 16500 (-1544063) (-794465) (-16) s16500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s17500 : State 17500 (-1079384) (-28866) (-14) :=
  block 500 17000 (-1079384) (-28866) (-14) s17000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s18000 : State 18000 637728 (-488703) (-16) :=
  block 500 17500 637728 (-488703) (-16) s17500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s18500 : State 18500 (-919183) (-2054153) (-14) :=
  block 500 18000 (-919183) (-2054153) (-14) s18000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s19000 : State 19000 (-1070012) 1809470 (-16) :=
  block 500 18500 (-1070012) 1809470 (-16) s18500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s19500 : State 19500 3378744 1052117 (-16) :=
  block 500 19000 3378744 1052117 (-16) s19000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s20000 : State 20000 (-1403439) (-3445241) (-14) :=
  block 500 19500 (-1403439) (-3445241) (-14) s19500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s20500 : State 20500 (-403816) 2292078 (-16) :=
  block 500 20000 (-403816) 2292078 (-16) s20000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s21000 : State 21000 2507992 175233 (-18) :=
  block 500 20500 2507992 175233 (-18) s20500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s21500 : State 21500 (-1847295) (-3173377) (-16) :=
  block 500 21000 (-1847295) (-3173377) (-16) s21000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s22000 : State 22000 (-1276124) 2558462 (-18) :=
  block 500 21500 (-1276124) 2558462 (-18) s21500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s22500 : State 22500 3929408 857845 (-18) :=
  block 500 22000 3929408 857845 (-18) s22000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s23000 : State 23000 (-2834831) (-4314785) (-16) :=
  block 500 22500 (-2834831) (-4314785) (-16) s22500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s23500 : State 23500 (-1570872) 3533838 (-18) :=
  block 500 23000 (-1570872) 3533838 (-18) s23000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s24000 : State 24000 4291648 486337 (-18) :=
  block 500 23500 4291648 486337 (-18) s23500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s24500 : State 24500 (-4628671) (-3711209) (-16) :=
  block 500 24000 (-4628671) (-3711209) (-16) s24000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s25000 : State 25000 808644 4489710 (-18) :=
  block 500 24500 808644 4489710 (-18) s24500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s25500 : State 25500 4888664 484885 0 :=
  block 500 25000 4888664 484885 0 s25000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s26000 : State 26000 (-4177343) (-4836377) 2 :=
  block 500 25500 (-4177343) (-4836377) 2 s25500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s26500 : State 26500 (-106632) 5221246 0 :=
  block 500 26000 (-106632) 5221246 0 s26000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s27000 : State 27000 6942296 1567137 0 :=
  block 500 26500 6942296 1567137 0 s26500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s27500 : State 27500 (-5285551) (-6744385) 2 :=
  block 500 27000 (-5285551) (-6744385) 2 s27000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s28000 : State 28000 (-1628092) 5320910 0 :=
  block 500 27500 (-1628092) 5320910 0 s27500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s28500 : State 28500 7522272 1732917 0 :=
  block 500 28000 7522272 1732917 0 s28000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s29000 : State 29000 (-6970303) (-8245057) 2 :=
  block 500 28500 (-6970303) (-8245057) 2 s28500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s29500 : State 29500 (-1197080) 7448126 0 :=
  block 500 29000 (-1197080) 7448126 0 s29000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s30000 : State 30000 8476672 1338049 0 :=
  block 500 29500 8476672 1338049 0 s29500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s30500 : State 30500 (-7226319) (-8514409) 2 :=
  block 500 30000 (-7226319) (-8514409) 2 s30000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s31000 : State 31000 (-1559932) 7194686 0 :=
  block 500 30500 (-1559932) 7194686 0 s30500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s31500 : State 31500 8549400 1500949 0 :=
  block 500 31000 8549400 1500949 0 s31000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s32000 : State 32000 (-8131503) (-8527065) 2 :=
  block 500 31500 (-8131503) (-8527065) 2 s31500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s32500 : State 32500 (-356840) 8125358 0 :=
  block 500 32000 (-356840) 8125358 0 s32000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s33000 : State 33000 9305592 1146049 0 :=
  block 500 32500 9305592 1146049 0 s32500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s33500 : State 33500 (-11007487) (-7719649) 0 :=
  block 500 33000 (-11007487) (-7719649) 0 s33000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s34000 : State 34000 9003940 11217854 (-2) :=
  block 500 33500 9003940 11217854 (-2) s33500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s34500 : State 34500 4001440 (-8820363) 0 :=
  block 500 34000 4001440 (-8820363) 0 s34000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s35000 : State 35000 (-11787535) (-2534529) 0 :=
  block 500 34500 (-11787535) (-2534529) 0 s34500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s35500 : State 35500 8753416 8274638 (-2) :=
  block 500 35000 8753416 8274638 (-2) s35000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s36000 : State 36000 (-895904) (-9266943) 0 :=
  block 500 35500 (-895904) (-9266943) 0 s35500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s36500 : State 36500 (-8514687) (-250249) 2 :=
  block 500 36000 (-8514687) (-250249) 2 s36000 (by decide +kernel)

theorem s36509 : State 36509 8508286 53112 1 :=
  block 9 36500 8508286 53112 1 s36500 (by decide +kernel)
theorem s36510 : State 36510 53112 (-8491415) 2 :=
  block 1 36509 53112 (-8491415) 2 s36509 (by decide +kernel)
theorem s36511 : State 36511 (-8491415) (-8515247) 3 :=
  block 1 36510 (-8491415) (-8515247) 3 s36510 (by decide +kernel)
theorem s36512 : State 36512 (-8515247) 12679 2 :=
  block 1 36511 (-8515247) 12679 2 s36511 (by decide +kernel)
theorem s36513 : State 36513 12679 8564180 1 :=
  block 1 36512 12679 8564180 1 s36512 (by decide +kernel)
theorem s36514 : State 36514 8564180 8516080 2 :=
  block 1 36513 8564180 8516080 2 s36513 (by decide +kernel)

end OMA.A182510Range600

theorem OMA.solution : OMA.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1.H1 := by
  intro K hlo hhi
  refine ⟨36509, by omega, ?_⟩
  intro i hi
  have hD : 0 < OMA.A182510Range600.D (36509 + i) := by
    interval_cases i
    · rw [← OMA.A182510Range600.s36509.2.2]; omega
    · rw [← OMA.A182510Range600.s36510.2.2]; omega
    · rw [← OMA.A182510Range600.s36511.2.2]; omega
    · rw [← OMA.A182510Range600.s36512.2.2]; omega
    · rw [← OMA.A182510Range600.s36513.2.2]; omega
    · rw [← OMA.A182510Range600.s36514.2.2]; omega
  unfold OMA.A182510Range600.D at hD
  omega
