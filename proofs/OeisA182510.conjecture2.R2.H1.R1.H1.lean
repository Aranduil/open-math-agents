import OMAReductions.R_OeisA182510_conjecture2_R2_H1_R1
/-!
Source: https://oeis.org/A182510 and the reduction of @perturbedmuffin.
Credit: @PythonProgrammer77

The earliest start for six consecutive strictly positive prefix balances
is 36509. In fact, this whole first run lasts 2543 prefix lengths,
with zero balances immediately before and after it.
-/

namespace OMA.SignRuns
open OeisA182510

def D (n : ℕ) : ℤ :=
  (((Finset.range n).filter (fun i => 0 < a i)).card : ℤ) -
    (((Finset.range n).filter (fun i => a i < 0)).card : ℤ)

def score (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem nextD (n : ℕ) : D (n+1) = D n + score (a n) := by
  unfold D score
  rw [Finset.range_add_one]
  by_cases h : 0 < a n <;> by_cases h' : a n < 0 <;>
    simp [Finset.filter_insert,h,h'] <;> omega

def checkedAt (i : ℕ) : Prop :=
  (i ≤ 36508 → ∃ j, j ≤ i ∧ i < j+6 ∧ D j ≤ 0) ∧
  (i = 36508 → D i = 0) ∧
  (36509 ≤ i → i ≤ 39051 → 0 < D i) ∧
  (i = 39052 → D i = 0)

def State (n : ℕ) (x y d : ℤ) (z : ℕ) : Prop :=
  x = a n ∧ y = a (n+1) ∧ d = D n ∧ z ≤ n ∧ D z ≤ 0 ∧
    ∀ i, i < n → checkedAt i

def test (n : ℕ) (d : ℤ) (j : ℕ) : Bool :=
  if n < 36508 then decide (n < j+6)
  else if n = 36508 then decide (d = 0)
  else if n ≤ 39051 then decide (0 < d)
  else decide (d = 0)

theorem step {n : ℕ} {x y d : ℤ} {z : ℕ} (h : State n x y d z)
    (ht : test n d (if d ≤ 0 then n else z) = true) :
    State (n+1) y (Int.xor y (n+2 : ℤ) - x) (d + score x)
      (if d ≤ 0 then n else z) := by
  rcases h with ⟨rfl,rfl,rfl,hz,hz',prev⟩
  let j := if D n ≤ 0 then n else z
  have hj : j ≤ n ∧ D j ≤ 0 := by unfold j; split <;> omega
  have hc : checkedAt n := by
    change test n (D n) j = true at ht
    unfold test at ht
    unfold checkedAt
    by_cases hlo : n ≤ 36508
    · have h0 : n = 36508 → D n = 0 := by
        intro eq
        simpa [eq] using ht
      have hj' : n < j+6 := by
        rcases lt_or_eq_of_le hlo with he|he
        · simpa [he] using ht
        · simp [j,h0 he]
      exact ⟨fun _ => ⟨j,hj.1,hj',hj.2⟩,h0,by omega,by omega⟩
    · split_ifs at ht <;> simp only [decide_eq_true_eq] at ht <;> omega
  refine ⟨rfl,?_,(nextD n).symm,le_trans hj.1 (Nat.le_succ n),hj.2,?_⟩
  · rw [a]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact prev i lt
    · exact hc

def run (u v b : ℤ) (w : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℕ → Bool
  | 0, _, x, y, d, z => decide (x=u ∧ y=v ∧ d=b ∧ z=w)
  | l+1, n, x, y, d, z =>
    let j := if d ≤ 0 then n else z
    test n d j &&
      run u v b w l (n+1) y (Int.xor y (n+2 : ℤ) - x) (d + score x) j

theorem block (l n : ℕ) {x y d : ℤ} {z : ℕ} (u v b : ℤ) (w : ℕ)
    (h : State n x y d z) (hr : run u v b w l n x y d z = true) :
    State (n+l) u v b w := by
  induction l generalizing n x y d z with
  | zero =>
    simp only [run,decide_eq_true_eq] at hr
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hr
    exact h
  | succ l ih =>
    simp only [run,Bool.and_eq_true] at hr
    rw [show n+(l+1)=n+1+l by omega]
    exact ih _ (step h hr.1) hr.2

private theorem start : State 0 0 1 0 0 := by
  simp [State,D,a]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s500 : State 500 (-8703) (-5929) (-12) 499 :=
  block 500 0 (-8703) (-5929) (-12) 499 start (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s1000 : State 1000 (16132) (45998) (-18) 999 :=
  block 500 500 (16132) (45998) (-18) 999 s500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s1500 : State 1500 (77208) (-107051) (-16) 1499 :=
  block 500 1000 (77208) (-107051) (-16) 1499 s1000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s2000 : State 2000 (-238591) (-91225) (-16) 1999 :=
  block 500 1500 (-238591) (-91225) (-16) 1999 s1500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s2500 : State 2500 (252984) (149950) (-18) 2499 :=
  block 500 2000 (252984) (149950) (-18) 2499 s2000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s3000 : State 3000 (-216296) (-280351) (-16) 2999 :=
  block 500 2500 (-216296) (-280351) (-16) 2999 s2500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s3500 : State 3500 (-14831) (179583) (-18) 3499 :=
  block 500 3000 (-14831) (179583) (-18) 3499 s3000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s4000 : State 4000 (232964) (103694) (-20) 3999 :=
  block 500 3500 (232964) (103694) (-20) 3999 s3500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s4500 : State 4500 (-96224) (-582667) (-18) 4499 :=
  block 500 4000 (-96224) (-582667) (-18) 4499 s4000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s5000 : State 5000 (-402559) (209279) (-18) 4999 :=
  block 500 4500 (-402559) (209279) (-18) 4999 s4500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s5500 : State 5500 (927912) (427902) (-18) 5499 :=
  block 500 5000 (927912) (427902) (-18) 5499 s5000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s6000 : State 6000 (-472640) (-973439) (-16) 5999 :=
  block 500 5500 (-472640) (-973439) (-16) 5999 s5500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s6500 : State 6500 (-746255) (114263) (-18) 6499 :=
  block 500 6000 (-746255) (114263) (-18) 6499 s6000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s7000 : State 7000 (1020228) (800126) (-18) 6999 :=
  block 500 6500 (1020228) (800126) (-18) 6999 s6500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s7500 : State 7500 (-234664) (-1375787) (-16) 7499 :=
  block 500 7000 (-234664) (-1375787) (-16) 7499 s7000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s8000 : State 8000 (-1206383) (220391) (-18) 7999 :=
  block 500 7500 (-1206383) (220391) (-18) 7999 s7500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s8500 : State 8500 (1872600) (2201582) (-18) 8499 :=
  block 500 8000 (1872600) (2201582) (-18) 8499 s8000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s9000 : State 9000 (2015160) (-1593215) (-16) 8999 :=
  block 500 8500 (2015160) (-1593215) (-16) 8999 s8500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s9500 : State 9500 (-3799103) (-2237601) (-16) 9499 :=
  block 500 9000 (-3799103) (-2237601) (-16) 9499 s9000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s10000 : State 10000 (1583332) (3919870) (-18) 9999 :=
  block 500 9500 (1583332) (3919870) (-18) 9999 s9500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s10500 : State 10500 (2485984) (-1659339) (-16) 10499 :=
  block 500 10000 (2485984) (-1659339) (-16) 10499 s10000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s11000 : State 11000 (-4542031) (-2796225) (-16) 10999 :=
  block 500 10500 (-4542031) (-2796225) (-16) 10999 s10500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s11500 : State 11500 (1713352) (4704782) (-18) 11499 :=
  block 500 11000 (1713352) (4704782) (-18) 11499 s11000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s12000 : State 12000 (3481376) (-1134655) (-16) 11999 :=
  block 500 11500 (3481376) (-1134655) (-16) 11999 s11500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s12500 : State 12500 (-4742207) (-3444809) (-16) 12499 :=
  block 500 12000 (-4742207) (-3444809) (-16) 12499 s12000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s13000 : State 13000 (1638276) (5169902) (-18) 12999 :=
  block 500 12500 (1638276) (5169902) (-18) 12999 s12500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s13500 : State 13500 (3532664) (-1481003) (-16) 13499 :=
  block 500 13000 (3532664) (-1481003) (-16) 13499 s13000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s14000 : State 14000 (-5096895) (-3806777) (-16) 13999 :=
  block 500 13500 (-5096895) (-3806777) (-16) 13999 s13500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s14500 : State 14500 (1978168) (5760702) (-18) 14499 :=
  block 500 14000 (1978168) (5760702) (-18) 14499 s14000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s15000 : State 15000 (3271096) (-2337375) (-16) 14999 :=
  block 500 14500 (3271096) (-2337375) (-16) 14999 s14500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s15500 : State 15500 (-5434927) (-3306593) (-16) 15499 :=
  block 500 15000 (-5434927) (-3306593) (-16) 15499 s15000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s16000 : State 16000 (1875204) (5419726) (-18) 15999 :=
  block 500 15500 (1875204) (5419726) (-18) 15999 s15500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s16500 : State 16500 (2236800) (-1894795) (-16) 16499 :=
  block 500 16000 (2236800) (-1894795) (-16) 16499 s16000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s17000 : State 17000 (-1544063) (-794465) (-16) 16999 :=
  block 500 16500 (-1544063) (-794465) (-16) 16999 s16500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s17500 : State 17500 (-1079384) (-28866) (-14) 17499 :=
  block 500 17000 (-1079384) (-28866) (-14) 17499 s17000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s18000 : State 18000 (637728) (-488703) (-16) 17999 :=
  block 500 17500 (637728) (-488703) (-16) 17999 s17500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s18500 : State 18500 (-919183) (-2054153) (-14) 18499 :=
  block 500 18000 (-919183) (-2054153) (-14) 18499 s18000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s19000 : State 19000 (-1070012) (1809470) (-16) 18999 :=
  block 500 18500 (-1070012) (1809470) (-16) 18999 s18500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s19500 : State 19500 (3378744) (1052117) (-16) 19499 :=
  block 500 19000 (3378744) (1052117) (-16) 19499 s19000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s20000 : State 20000 (-1403439) (-3445241) (-14) 19999 :=
  block 500 19500 (-1403439) (-3445241) (-14) 19999 s19500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s20500 : State 20500 (-403816) (2292078) (-16) 20499 :=
  block 500 20000 (-403816) (2292078) (-16) 20499 s20000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s21000 : State 21000 (2507992) (175233) (-18) 20999 :=
  block 500 20500 (2507992) (175233) (-18) 20999 s20500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s21500 : State 21500 (-1847295) (-3173377) (-16) 21499 :=
  block 500 21000 (-1847295) (-3173377) (-16) 21499 s21000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s22000 : State 22000 (-1276124) (2558462) (-18) 21999 :=
  block 500 21500 (-1276124) (2558462) (-18) 21999 s21500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s22500 : State 22500 (3929408) (857845) (-18) 22499 :=
  block 500 22000 (3929408) (857845) (-18) 22499 s22000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s23000 : State 23000 (-2834831) (-4314785) (-16) 22999 :=
  block 500 22500 (-2834831) (-4314785) (-16) 22999 s22500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s23500 : State 23500 (-1570872) (3533838) (-18) 23499 :=
  block 500 23000 (-1570872) (3533838) (-18) 23499 s23000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s24000 : State 24000 (4291648) (486337) (-18) 23999 :=
  block 500 23500 (4291648) (486337) (-18) 23999 s23500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s24500 : State 24500 (-4628671) (-3711209) (-16) 24499 :=
  block 500 24000 (-4628671) (-3711209) (-16) 24499 s24000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s25000 : State 25000 (808644) (4489710) (-18) 24999 :=
  block 500 24500 (808644) (4489710) (-18) 24999 s24500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s25500 : State 25500 (4888664) (484885) (0) 25499 :=
  block 500 25000 (4888664) (484885) (0) 25499 s25000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s26000 : State 26000 (-4177343) (-4836377) (2) 25998 :=
  block 500 25500 (-4177343) (-4836377) (2) 25998 s25500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s26500 : State 26500 (-106632) (5221246) (0) 26496 :=
  block 500 26000 (-106632) (5221246) (0) 26496 s26000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s27000 : State 27000 (6942296) (1567137) (0) 26999 :=
  block 500 26500 (6942296) (1567137) (0) 26999 s26500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s27500 : State 27500 (-5285551) (-6744385) (2) 27498 :=
  block 500 27000 (-5285551) (-6744385) (2) 27498 s27000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s28000 : State 28000 (-1628092) (5320910) (0) 27996 :=
  block 500 27500 (-1628092) (5320910) (0) 27996 s27500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s28500 : State 28500 (7522272) (1732917) (0) 28499 :=
  block 500 28000 (7522272) (1732917) (0) 28499 s28000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s29000 : State 29000 (-6970303) (-8245057) (2) 28998 :=
  block 500 28500 (-6970303) (-8245057) (2) 28998 s28500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s29500 : State 29500 (-1197080) (7448126) (0) 29496 :=
  block 500 29000 (-1197080) (7448126) (0) 29496 s29000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s30000 : State 30000 (8476672) (1338049) (0) 29999 :=
  block 500 29500 (8476672) (1338049) (0) 29999 s29500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s30500 : State 30500 (-7226319) (-8514409) (2) 30498 :=
  block 500 30000 (-7226319) (-8514409) (2) 30498 s30000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s31000 : State 31000 (-1559932) (7194686) (0) 30996 :=
  block 500 30500 (-1559932) (7194686) (0) 30996 s30500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s31500 : State 31500 (8549400) (1500949) (0) 31499 :=
  block 500 31000 (8549400) (1500949) (0) 31499 s31000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s32000 : State 32000 (-8131503) (-8527065) (2) 31998 :=
  block 500 31500 (-8131503) (-8527065) (2) 31998 s31500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s32500 : State 32500 (-356840) (8125358) (0) 32496 :=
  block 500 32000 (-356840) (8125358) (0) 32496 s32000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s33000 : State 33000 (9305592) (1146049) (0) 32999 :=
  block 500 32500 (9305592) (1146049) (0) 32999 s32500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s33500 : State 33500 (-11007487) (-7719649) (0) 33498 :=
  block 500 33000 (-11007487) (-7719649) (0) 33498 s33000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s34000 : State 34000 (9003940) (11217854) (-2) 33999 :=
  block 500 33500 (9003940) (11217854) (-2) 33999 s33500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s34500 : State 34500 (4001440) (-8820363) (0) 34499 :=
  block 500 34000 (4001440) (-8820363) (0) 34499 s34000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s35000 : State 35000 (-11787535) (-2534529) (0) 34998 :=
  block 500 34500 (-11787535) (-2534529) (0) 34998 s34500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s35500 : State 35500 (8753416) (8274638) (-2) 35499 :=
  block 500 35000 (8753416) (8274638) (-2) 35499 s35000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s36000 : State 36000 (-895904) (-9266943) (0) 35999 :=
  block 500 35500 (-895904) (-9266943) (0) 35999 s35500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s36500 : State 36500 (-8514687) (-250249) (2) 36496 :=
  block 500 36000 (-8514687) (-250249) (2) 36496 s36000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s37000 : State 37000 (12123972) (8216110) (2) 36508 :=
  block 500 36500 (12123972) (8216110) (2) 36508 s36500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s37500 : State 37500 (-5663816) (-15587691) (4) 36508 :=
  block 500 37000 (-5663816) (-15587691) (4) 36508 s37000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s38000 : State 38000 (-9962367) (6595207) (2) 36508 :=
  block 500 37500 (-9962367) (6595207) (2) 36508 s37500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s38500 : State 38500 (16859512) (11430782) (2) 36508 :=
  block 500 38000 (16859512) (11430782) (2) 36508 s38000 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s39000 : State 39000 (-1089800) (-12287903) (4) 36508 :=
  block 500 38500 (-1089800) (-12287903) (4) 36508 s38500 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem s39053 : State 39053 (11220942) (86072) (1) 39052 :=
  block 53 39000 (11220942) (86072) (1) 39052 s39000 (by decide +kernel)

theorem allChecks (i : ℕ) (hi : i ≤ 39052) : checkedAt i :=
  s39053.2.2.2.2.2 i (by omega)

theorem longRun : D 36508 = 0 ∧ D 39052 = 0 ∧
    ∀ j : ℕ, 36509 ≤ j → j ≤ 39051 → 0 < D j :=
  ⟨(allChecks 36508 (by decide)).2.1 rfl,
    (allChecks 39052 (by decide)).2.2.2 rfl,
    fun j lo hi => (allChecks j (by omega)).2.2.1 lo hi⟩

theorem firstSix : IsLeast {n : ℕ | ∀ i : ℕ, i < 6 → 0 < D (n+i)} 36509 := by
  constructor
  · exact fun i hi => longRun.2.2 _ (by omega) (by omega)
  · intro n hn
    change ∀ i : ℕ, i < 6 → 0 < D (n+i) at hn
    by_contra! lt
    by_cases h : n+5 ≤ 36508
    · obtain ⟨j,hj,hj',hd⟩ := (allChecks (n+5) (by omega)).1 h
      have hp := hn (j-n) (by omega)
      rw [Nat.add_sub_of_le (by omega : n ≤ j)] at hp
      omega
    · have hp := hn (36508-n) (by omega)
      rw [Nat.add_sub_of_le (by omega : n ≤ 36508),longRun.1] at hp
      exact (lt_irrefl _ hp)

end OMA.SignRuns

theorem OMA.solution : OMA.R_OeisA182510_conjecture2_R2_H1_R1.H1 := by
  intro K hK
  refine ⟨36509,by omega,?_⟩
  intro i hi
  have h := OMA.SignRuns.firstSix.1 i hi
  unfold OMA.SignRuns.D at h
  omega
