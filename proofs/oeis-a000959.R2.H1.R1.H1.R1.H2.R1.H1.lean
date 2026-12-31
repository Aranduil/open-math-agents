import OMAReductions.R_oeis_a000959_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a000959.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000959.R2.H1.R1.H1.R1.H2.R1
-- Credit: @huurou (port to 300 < t ≤ 600 with chunked diagonal checkpoints)
-- Credit: @ddanila for proofs/oeis-a000959.R2.H1.R1.H1.R1.H1.lean (Receipt 150795, commit 3eff81b9ed964fe750ad4471d9c2c2d9422899f7)
-- Credit: @kumoricc1222 for the sieve lemmas and backward-sieve / diagonal strategy in reductions/oeis-a000959.R2.H1.R1.lean (commit 2c5dacefdadbb0925b1063412a5f01974ac8ec26)

/-!
Port of the proof of `oeis-a000959.R2.H1.R1.H1.R1.H1` (`t ≤ 300`) to `300 < t ≤ 600`.

The constraint `i ≤ 5 * (lucky (t + i)).sqrt + 20` with `t ≤ 600` implies
`n = t + i ≤ 620 + 5 * (lucky n).sqrt`, which forces `n < 2100` via the cubic sieve
upper bound and then `n ≤ 1120` via stabilized sieve stages. We compute the truncated
diagonals (rows `0..600`) from stabilized stage 168 in 16 independent 70-step checkpoints
and verify `gilbreath (b 2) t (i + 1) ≤ 2` for all `300 < t ≤ 600` and `n ≤ 1120`.
-/

open OMA.S_oeis_a000959 OMA.R_oeis_a000959_R2_H1_R1

namespace LuckyTriangle600

-- Credit: @ddanila (proofs/oeis-a000959.R2.H1.R1.H1.R1.H1.lean)
private theorem stage_lower {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    3 * i ≤ s k i := by
  refine le_trans ?_ (s_le_stage_of_le hk i)
  simp only [s, Nat.mul_one, Nat.zero_add]
  omega

private theorem stage_factor {k i d : ℕ} (hd : 3 * k + 2 ≤ d) :
    k * (i + i / d)^3 ≤ (k + 1) * i^3 := by
  have hc : k * (d + 1)^3 ≤ (k + 1) * d^3 := by
    have h₁ := Nat.mul_le_mul_right (d^2) hd
    have h₂ := Nat.mul_le_mul_right d hd
    nlinarith
  have he : d * (i + i / d) ≤ (d + 1) * i := by
    nlinarith [Nat.mul_div_le i d]
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < d by omega) 3)
  calc
    d^3 * (k * (i + i / d)^3) = k * (d * (i + i / d))^3 := by ring
    _ ≤ k * ((d + 1) * i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 3)
    _ = k * (d + 1)^3 * i^3 := by ring
    _ ≤ (k + 1) * d^3 * i^3 := Nat.mul_le_mul_right _ hc
    _ = d^3 * ((k + 1) * i^3) := by ring

/-- After the first stage the denominator is at least `3k + 2`.
Cubing lets the upper estimate telescope without real powers. -/
theorem stage_cube (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    (s k i - 1)^3 ≤ 27 * k * i^3 := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    have h : s 1 i - 1 ≤ 3 * i := by
      simp only [s, Nat.mul_one, Nat.zero_add]
      omega
    exact (Nat.pow_le_pow_left h 3).trans_eq (by ring)
  | succ k hk ih =>
    let d := s k (k + 1) - 1
    have hd : 3 * k + 2 ≤ d := by unfold d; have := stage_lower hk (k + 1); omega
    rw [s]
    refine (ih (i + i / d)).trans ?_
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 27 (stage_factor (i := i) hd)

/-- If `n = t + i` with `t ≤ 600` then `n ≤ 620 + 5 * (lucky n).sqrt` forces `n < 2100`. -/
theorem cut {n : ℕ} (h : n ≤ 620 + 5 * (lucky n).sqrt) : n < 2100 := by
  by_contra! hbig
  have hn : 0 < n := by omega
  have hl : 2100^2 ≤ n^2 := Nat.pow_le_pow_left hbig 2
  have hroot := Nat.pow_le_pow_left (show 7 * n ≤ 50 * (lucky n).sqrt by omega) 2
  have hh : 12 * n^2 ≤ 625 * (lucky n - 1) := by
    have hu : lucky n ≤ lucky n - 1 + 1 := by omega
    nlinarith [Nat.sqrt_le (lucky n)]
  have he : 12^3 * n^2 ≤ 625^3 * 27 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 4)
    calc
      n^4 * (12^3 * n^2) = (12 * n^2)^3 := by ring
      _ ≤ (625 * (lucky n - 1))^3 := Nat.pow_le_pow_left hh 3
      _ = 625^3 * (s n n - 1)^3 := by rw [lucky, mul_pow]
      _ ≤ 625^3 * (27 * n * n^3) := Nat.mul_le_mul_left _ (stage_cube n hn n)
      _ = n^4 * (625^3 * 27) := by ring
  omega

-- Credit: @kumoricc1222 (reductions/oeis-a000959.R2.H1.R1.lean) & @ddanila
def evalFrom : List ℕ → ℕ → ℕ :=
  List.rec (fun idx => 2 * idx + 1) (fun d _ ih idx =>
    match idx + idx / d with
    | 0 => ih 0
    | m + 1 => ih (m + 1))

def buildDs : ℕ → List ℕ :=
  Nat.rec [] (fun k ds =>
    match evalFrom ds (k + 1) - 1 with
    | 0 => 0 :: ds
    | d + 1 => (d + 1) :: ds)

theorem eval_correct (k i : ℕ) : evalFrom (buildDs k) i = s k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hd : buildDs (k + 1) = (evalFrom (buildDs k) (k + 1) - 1) :: buildDs k := by
      change (match evalFrom (buildDs k) (k + 1) - 1 with
        | 0 => 0 :: buildDs k
        | d + 1 => (d + 1) :: buildDs k) = _
      cases evalFrom (buildDs k) (k + 1) - 1 <;> rfl
    have hc (d : ℕ) (ds : List ℕ) :
        evalFrom (d :: ds) i = evalFrom ds (i + i / d) := by
      change (match i + i / d with | 0 => evalFrom ds 0 | m + 1 => evalFrom ds (m + 1)) = _
      cases i + i / d <;> rfl
    rw [hd, hc, ih (k + 1), ih]
    rfl

def ds168 : List ℕ := [
  1116, 1106, 1104, 1100, 1094, 1092, 1086, 1056, 1052, 1040, 1038, 1028, 1022, 1020, 1010,
  1008, 996, 992, 990, 980, 978, 974, 960, 956, 936, 932, 930, 926, 924, 902,
  896, 894, 884, 882, 872, 866, 854, 840, 830, 822, 818, 804, 800, 786, 780,
  776, 768, 744, 740, 738, 734, 728, 726, 722, 716, 698, 692, 684, 678, 672,
  654, 650, 644, 642, 638, 630, 620, 618, 614, 612, 600, 590, 582, 578, 576,
  558, 552, 540, 536, 534, 528, 518, 516, 510, 494, 488, 486, 482, 476, 474,
  462, 450, 432, 428, 426, 420, 414, 408, 398, 392, 390, 384, 366, 360, 356,
  348, 338, 330, 326, 320, 318, 306, 302, 296, 288, 284, 282, 272, 266, 260,
  258, 240, 236, 234, 230, 222, 218, 210, 204, 200, 194, 192, 188, 170, 168,
  162, 158, 150, 140, 134, 132, 128, 126, 114, 110, 104, 98, 92, 86, 78,
  74, 72, 68, 66, 62, 50, 48, 42, 36, 32, 30, 24, 20, 14, 12,
  8, 6, 2
]

def ds287 : List ℕ := [
  2094, 2084, 2082, 2078, 2066, 2064, 2058, 2052, 2030, 2022, 2018, 2000, 1994, 1986, 1982,
  1976, 1964, 1962, 1958, 1944, 1940, 1932, 1922, 1920, 1914, 1898, 1892, 1878, 1868, 1856,
  1838, 1832, 1830, 1826, 1818, 1808, 1800, 1796, 1776, 1772, 1770, 1766, 1764, 1748, 1736,
  1730, 1722, 1710, 1704, 1700, 1692, 1674, 1662, 1658, 1644, 1640, 1638, 1610, 1598, 1596,
  1586, 1584, 1578, 1574, 1566, 1562, 1544, 1542, 1532, 1518, 1502, 1500, 1496, 1494, 1490,
  1484, 1472, 1470, 1458, 1454, 1440, 1434, 1418, 1416, 1400, 1394, 1388, 1386, 1368, 1364,
  1356, 1338, 1328, 1322, 1308, 1302, 1290, 1284, 1280, 1274, 1262, 1260, 1250, 1248, 1244,
  1232, 1230, 1218, 1208, 1202, 1200, 1196, 1188, 1182, 1178, 1166, 1154, 1146, 1122, 1116,
  1106, 1104, 1100, 1094, 1092, 1086, 1056, 1052, 1040, 1038, 1028, 1022, 1020, 1010, 1008,
  996, 992, 990, 980, 978, 974, 960, 956, 936, 932, 930, 926, 924, 902, 896,
  894, 884, 882, 872, 866, 854, 840, 830, 822, 818, 804, 800, 786, 780, 776,
  768, 744, 740, 738, 734, 728, 726, 722, 716, 698, 692, 684, 678, 672, 654,
  650, 644, 642, 638, 630, 620, 618, 614, 612, 600, 590, 582, 578, 576, 558,
  552, 540, 536, 534, 528, 518, 516, 510, 494, 488, 486, 482, 476, 474, 462,
  450, 432, 428, 426, 420, 414, 408, 398, 392, 390, 384, 366, 360, 356, 348,
  338, 330, 326, 320, 318, 306, 302, 296, 288, 284, 282, 272, 266, 260, 258,
  240, 236, 234, 230, 222, 218, 210, 204, 200, 194, 192, 188, 170, 168, 162,
  158, 150, 140, 134, 132, 128, 126, 114, 110, 104, 98, 92, 86, 78, 74,
  72, 68, 66, 62, 50, 48, 42, 36, 32, 30, 24, 20, 14, 12, 8,
  6, 2
]

set_option maxRecDepth 8192 in
theorem ds287_eq : ds287 = buildDs 287 := by decide +kernel

set_option maxRecDepth 8192 in
theorem large_sieve : evalFrom ds287 288 = 2113 ∧
    evalFrom ds287 2100 = 20379 ∧ evalFrom ds287 1330 = 12163 ∧
    evalFrom ds287 1170 = 10531 ∧ evalFrom ds287 1130 = 10111 := by
  decide +kernel

theorem shrink {n : ℕ} (h : n ≤ 620 + 5 * (lucky n).sqrt) : n ≤ 1120 := by
  obtain ⟨hb, h1, h2, h3, h4⟩ := large_sieve
  rw [ds287_eq, eval_correct] at hb h1 h2 h3 h4
  change s 287 (287 + 1) = 2113 at hb
  rw [← lucky_eq_s_of_lt 287 2100 (by omega)] at h1
  rw [← lucky_eq_s_of_lt 287 1330 (by omega)] at h2
  rw [← lucky_eq_s_of_lt 287 1170 (by omega)] at h3
  rw [← lucky_eq_s_of_lt 287 1130 (by omega)] at h4
  have hm : Monotone lucky := (strictMono_nat_of_lt_succ lucky_strictMono).monotone
  have square := Nat.sqrt_le (lucky n)
  have hn1 := hm (cut h).le
  rw [h1] at hn1
  have hs1 : (lucky n).sqrt ≤ 142 := by by_contra! hbad; nlinarith
  have hn2 := hm (show n ≤ 1330 by omega)
  rw [h2] at hn2
  have hs2 : (lucky n).sqrt ≤ 110 := by by_contra! hbad; nlinarith
  have hn3 := hm (show n ≤ 1170 by omega)
  rw [h3] at hn3
  have hs3 : (lucky n).sqrt ≤ 102 := by by_contra! hbad; nlinarith
  have hn4 := hm (show n ≤ 1130 by omega)
  rw [h4] at hn4
  have hs4 : (lucky n).sqrt ≤ 100 := by by_contra! hbad; nlinarith
  omega

set_option maxRecDepth 8192 in
theorem ds168_eq : ds168 = buildDs 168 := by decide +kernel

set_option maxRecDepth 8192 in
theorem small_sieve : evalFrom ds168 169 = 1123 := by decide +kernel

theorem sieve_reads {n : ℕ} (hn : n ≤ 1121) :
    evalFrom ds168 n = lucky n := by
  have h := small_sieve
  rw [ds168_eq, eval_correct] at h ⊢
  change s 168 (168 + 1) = 1123 at h
  exact (lucky_eq_s_of_lt 168 n (by omega)).symm

def distance (x y : ℕ) := x - y + (y - x)

/-- Extend a right-hand diagonal, keeping entries `0..k` (at most `k + 1` elements). -/
def extendCap : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (fun x _ => [x]) (fun _ rec x xs =>
    match xs with
    | [] => [x]
    | y :: ys =>
      match distance x y with
      | 0 => x :: rec 0 ys
      | d + 1 => x :: rec (d + 1) ys)

theorem extendCap_cons (k x y : ℕ) (ys : List ℕ) :
    extendCap (k + 1) x (y :: ys) = x :: extendCap k (distance x y) ys := by
  change (match distance x y with
    | 0 => x :: extendCap k 0 ys
    | d + 1 => x :: extendCap k (d + 1) ys) = _
  cases distance x y <;> rfl

theorem extendCap_zero (k x : ℕ) (ys : List ℕ) : (extendCap k x ys)[0]? = some x := by
  cases k with
  | zero => rfl
  | succ k =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [extendCap_cons]; rfl

theorem extendCap_next {k j y u : ℕ} {ys : List ℕ} {x : ℕ}
    (hjk : j < k) (hy : ys[j]? = some y) (hu : (extendCap k x ys)[j]? = some u) :
    (extendCap k x ys)[j + 1]? = some (distance u y) := by
  induction j generalizing k x ys with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [extendCap_zero] at hu
      cases hu
      cases ys with
      | nil => simp at hy
      | cons h t =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst h
        rw [extendCap_cons, List.getElem?_cons_succ, extendCap_zero]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases ys with
      | nil => simp at hy
      | cons h t =>
        rw [extendCap_cons, List.getElem?_cons_succ]
        rw [List.getElem?_cons_succ] at hy
        rw [extendCap_cons, List.getElem?_cons_succ] at hu
        exact ih (by omega) hy hu

/-- At diagonal `n`, entry `t` (for `t < n` and `t ≤ 600`) is `gilbreath (b 2) t (n + 1 - t)`. -/
def Represents (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ t < n, t ≤ 600 → ∃ u : ℕ, xs[t]? = some u ∧ (u : ℤ) = gilbreath (b 2) t (n + 1 - t)

theorem represents_succ {n v : ℕ} {xs : List ℕ} (h : Represents n xs)
    (hv : (v : ℤ) = b 2 (n + 2)) : Represents (n + 1) (extendCap 600 v xs) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    exact ⟨v, extendCap_zero _ _ _, hv⟩
  | succ t ih =>
    intro ht ht600
    obtain ⟨u, hu, eu⟩ := ih (by omega) (by omega)
    obtain ⟨w, hw, ew⟩ := h t (by omega) (by omega)
    refine ⟨distance u w, extendCap_next (by omega) hw hu, ?_⟩
    rw [gilbreath, show n + 1 + 1 - (t + 1) = n + 1 - t by omega,
      show n + 1 - t + 1 = n + 1 + 1 - t by omega, ← eu, ← ew]
    unfold distance
    rcases le_total u w with hle | hle
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

def allLe2 : List ℕ → Bool :=
  List.rec true (fun x _ rec =>
    match Nat.ble x 2 with
    | true => rec
    | false => false)

theorem allLe2_sound {xs : List ℕ} {j x : ℕ} (h : allLe2 xs = true) (hx : xs[j]? = some x) :
    x ≤ 2 := by
  induction xs generalizing j with
  | nil => simp at hx
  | cons y ys ih =>
    change (match Nat.ble y 2 with | true => allLe2 ys | false => false) = true at h
    cases hb : Nat.ble y 2 with
    | false => rw [hb] at h; contradiction
    | true =>
      rw [hb] at h
      have hle : y ≤ 2 := Nat.ble_eq.mp hb
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hx
        exact ih h hx

def entry (ds : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 5 else evalFrom ds (n + 2)

theorem entry_eq_b {m : ℕ} (hm : m < 1120) : (entry ds168 m : ℤ) = b 2 (m + 2) := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [entry, b, Nat.succ_ne_zero, ↓reduceIte]
    rw [sieve_reads (by omega)]
    simp

def checkEntries (ds : List ℕ) : ℕ → List ℕ → Bool :=
  fun start xs =>
    List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun v _ rec n =>
        match Nat.beq v (entry ds n) with
        | true => rec (n + 1)
        | false => false) xs start

theorem checkEntries_sound {ds : List ℕ} {start : ℕ} {xs : List ℕ}
    (h : checkEntries ds start xs = true) :
    ∀ m v, xs[m]? = some v → v = entry ds (start + m) := by
  induction xs generalizing start with
  | nil => intro m v hm; simp at hm
  | cons y ys ih =>
    change (match Nat.beq y (entry ds start) with
      | true => checkEntries ds (start + 1) ys
      | false => false) = true at h
    cases hb : Nat.beq y (entry ds start) with
    | false => rw [hb] at h; contradiction
    | true =>
      rw [hb] at h
      have heq : y = entry ds start := Nat.beq_eq.mp hb
      intro m v hm
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
        rw [Nat.add_zero, ← hm, heq]
      | succ m =>
        simp only [List.getElem?_cons_succ] at hm
        have := ih h m v hm
        rwa [show start + 1 + m = start + (m + 1) by omega] at this

def Covers (n : ℕ) : Prop :=
  ∀ j ≤ n, ∀ t < j, 300 < t → t ≤ 600 → gilbreath (b 2) t (j + 1 - t) ≤ 2

/-- Advance a diagonal through a chunk of top entries, checking all entries `300 < t ≤ 600` are `≤ 2`. -/
def scanFrom : List ℕ → List ℕ → Option (List ℕ) :=
  List.rec (fun xs => some xs) (fun v _ rec xs =>
    let ys := extendCap 600 v xs
    match allLe2 (ys.drop 301) with
    | true => rec ys
    | false => none)

theorem scanFrom_sound {vs xs xs' : List ℕ} {n : ℕ}
    (hrep : Represents n xs) (hcov : Covers n)
    (hvals : ∀ (m v : ℕ), vs[m]? = some v → (v : ℤ) = b 2 (n + m + 2))
    (hscan : scanFrom vs xs = some xs') :
    Represents (n + vs.length) xs' ∧ Covers (n + vs.length) := by
  induction vs generalizing n xs with
  | nil =>
    change some xs = some xs' at hscan
    injection hscan with hxs
    subst hxs
    simpa using And.intro hrep hcov
  | cons v rest ih =>
    change (match allLe2 ((extendCap 600 v xs).drop 301) with
      | true => scanFrom rest (extendCap 600 v xs)
      | false => none) = some xs' at hscan
    cases htest : allLe2 ((extendCap 600 v xs).drop 301) with
    | false => rw [htest] at hscan; contradiction
    | true =>
      rw [htest] at hscan
      have hv : (v : ℤ) = b 2 (n + 2) := by
        simpa using hvals 0 v (by simp)
      have hrep' := represents_succ hrep hv
      have hcov' : Covers (n + 1) := by
        intro j hj t ht htlo hthi
        rcases Nat.eq_or_lt_of_le hj with heq | hlt
        · subst j
          obtain ⟨u, hu, eu⟩ := hrep' t ht hthi
          have hdrop : ((extendCap 600 v xs).drop 301)[t - 301]? = some u := by
            rw [List.getElem?_drop, show 301 + (t - 301) = t by omega]
            exact hu
          have hle2 := allLe2_sound htest hdrop
          omega
        · exact hcov j (by omega) t ht htlo hthi
      have hvals' : ∀ (m w : ℕ), rest[m]? = some w → (w : ℤ) = b 2 (n + 1 + m + 2) := by
        intro m w hw
        have := hvals (m + 1) w (by simpa using hw)
        rwa [show n + (m + 1) + 2 = n + 1 + m + 2 by omega] at this
      have hres := ih hrep' hcov' hvals' hscan
      rw [List.length_cons, show n + (rest.length + 1) = n + 1 + rest.length by omega]
      exact hres

theorem step_chunk {n len : ℕ} {vs xs xs' : List ℕ}
    (hprev : Represents n xs ∧ Covers n)
    (hlen : vs.length = len)
    (hlim : n + len ≤ 1120)
    (hent : checkEntries ds168 n vs = true)
    (hscan : scanFrom vs xs = some xs') :
    Represents (n + len) xs' ∧ Covers (n + len) := by
  rw [← hlen]
  refine scanFrom_sound hprev.1 hprev.2 ?_ hscan
  intro m v hm
  have hmlt : m < vs.length := by
    by_contra! hge
    rw [List.getElem?_eq_none hge] at hm
    simp at hm
  rw [checkEntries_sound hent m v hm]
  exact entry_eq_b (by omega)

def bChunk0 : List ℕ := [
  5, 9, 13, 15, 21, 25, 31, 33, 37, 43, 49, 51, 63, 67, 69, 73, 75, 79, 87, 93,
  99, 105, 111, 115, 127, 129, 133, 135, 141, 151, 159, 163, 169, 171, 189, 193, 195, 201, 205, 211,
  219, 223, 231, 235, 237, 241, 259, 261, 267, 273, 283, 285, 289, 297, 303, 307, 319, 321, 327, 331,
  339, 349, 357, 361, 367, 385, 391, 393, 399, 409
]
def diag70 : List ℕ := [
  409, 10, 4, 0, 0, 8, 8, 6, 4, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2,
  2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0,
  0, 2, 0, 2, 0, 2, 2, 2, 0, 0
]
set_option maxRecDepth 8192 in
theorem ent_0 : checkEntries ds168 0 bChunk0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_0 : scanFrom bChunk0 [] = some diag70 := by decide +kernel

def bChunk1 : List ℕ := [
  415, 421, 427, 429, 433, 451, 463, 475, 477, 483, 487, 489, 495, 511, 517, 519, 529, 535, 537, 541,
  553, 559, 577, 579, 583, 591, 601, 613, 615, 619, 621, 631, 639, 643, 645, 651, 655, 673, 679, 685,
  693, 699, 717, 723, 727, 729, 735, 739, 741, 745, 769, 777, 781, 787, 801, 805, 819, 823, 831, 841,
  855, 867, 873, 883, 885, 895, 897, 903, 925, 927
]
def diag140 : List ℕ := [
  927, 2, 20, 4, 8, 0, 4, 4, 4, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2,
  0, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0,
  2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0,
  2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2,
  0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0
]
set_option maxRecDepth 8192 in
theorem ent_1 : checkEntries ds168 70 bChunk1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_1 : scanFrom bChunk1 diag70 = some diag140 := by decide +kernel

def bChunk2 : List ℕ := [
  931, 933, 937, 957, 961, 975, 979, 981, 991, 993, 997, 1009, 1011, 1021, 1023, 1029, 1039, 1041, 1053, 1057,
  1087, 1093, 1095, 1101, 1105, 1107, 1117, 1123, 1147, 1155, 1167, 1179, 1183, 1189, 1197, 1201, 1203, 1209, 1219, 1231,
  1233, 1245, 1249, 1251, 1261, 1263, 1275, 1281, 1285, 1291, 1303, 1309, 1323, 1329, 1339, 1357, 1365, 1369, 1387, 1389,
  1395, 1401, 1417, 1419, 1435, 1441, 1455, 1459, 1471, 1473
]
def diag210 : List ℕ := [
  1473, 2, 10, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2,
  0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2,
  0, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2,
  2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2,
  0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0
]
set_option maxRecDepth 8192 in
theorem ent_2 : checkEntries ds168 140 bChunk2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_2 : scanFrom bChunk2 diag140 = some diag210 := by decide +kernel

def bChunk3 : List ℕ := [
  1485, 1491, 1495, 1497, 1501, 1503, 1519, 1533, 1543, 1545, 1563, 1567, 1575, 1579, 1585, 1587, 1597, 1599, 1611, 1639,
  1641, 1645, 1659, 1663, 1675, 1693, 1701, 1705, 1711, 1723, 1731, 1737, 1749, 1765, 1767, 1771, 1773, 1777, 1797, 1801,
  1809, 1819, 1827, 1831, 1833, 1839, 1857, 1869, 1879, 1893, 1899, 1915, 1921, 1923, 1933, 1941, 1945, 1959, 1963, 1965,
  1977, 1983, 1987, 1995, 2001, 2019, 2023, 2031, 2053, 2059
]
def diag280 : List ℕ := [
  2059, 6, 16, 2, 8, 8, 0, 8, 0, 0, 6, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0,
  2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2,
  0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2,
  0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0,
  0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0,
  0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 2, 0,
  0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2,
  2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0,
  0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0,
  2, 2, 2, 2, 2, 0, 2, 2, 2, 0
]
set_option maxRecDepth 8192 in
theorem ent_3 : checkEntries ds168 210 bChunk3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_3 : scanFrom bChunk3 diag210 = some diag280 := by decide +kernel

def bChunk4 : List ℕ := [
  2065, 2067, 2079, 2083, 2085, 2095, 2113, 2115, 2121, 2125, 2127, 2133, 2163, 2173, 2187, 2209, 2211, 2215, 2217, 2221,
  2239, 2251, 2253, 2257, 2271, 2277, 2281, 2283, 2301, 2311, 2317, 2323, 2335, 2343, 2355, 2365, 2379, 2395, 2403, 2407,
  2409, 2415, 2419, 2427, 2439, 2445, 2461, 2467, 2473, 2479, 2491, 2493, 2505, 2511, 2523, 2527, 2545, 2557, 2563, 2571,
  2575, 2587, 2589, 2593, 2599, 2607, 2625, 2635, 2647, 2649
]
def diag350 : List ℕ := [
  2649, 2, 10, 8, 2, 2, 0, 0, 6, 6, 6, 4, 4, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2,
  2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0,
  0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2,
  2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2,
  2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0,
  0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2,
  2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2,
  0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2,
  2, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0,
  2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0,
  2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0,
  2, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0
]
set_option maxRecDepth 8192 in
theorem ent_4 : checkEntries ds168 280 bChunk4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_4 : scanFrom bChunk4 diag280 = some diag350 := by decide +kernel

def bChunk5 : List ℕ := [
  2653, 2661, 2667, 2671, 2689, 2697, 2715, 2725, 2755, 2763, 2773, 2781, 2785, 2787, 2797, 2815, 2817, 2821, 2823, 2827,
  2835, 2841, 2845, 2851, 2877, 2887, 2899, 2901, 2905, 2913, 2923, 2943, 2953, 2961, 2971, 2973, 2977, 2983, 3003, 3007,
  3027, 3031, 3037, 3039, 3049, 3055, 3073, 3075, 3091, 3097, 3099, 3109, 3111, 3121, 3123, 3133, 3153, 3163, 3171, 3175,
  3183, 3187, 3199, 3213, 3223, 3229, 3235, 3243, 3259, 3261
]
def diag420 : List ℕ := [
  3261, 2, 14, 6, 0, 4, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0,
  2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2,
  0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0,
  0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0,
  2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0,
  0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2,
  0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2,
  0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0,
  2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2,
  0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2,
  0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0
]
set_option maxRecDepth 8192 in
theorem ent_5 : checkEntries ds168 350 bChunk5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_5 : scanFrom bChunk5 diag350 = some diag420 := by decide +kernel

def bChunk6 : List ℕ := [
  3289, 3297, 3301, 3307, 3313, 3325, 3339, 3351, 3355, 3363, 3381, 3403, 3405, 3409, 3411, 3427, 3433, 3439, 3451, 3453,
  3465, 3477, 3481, 3487, 3489, 3495, 3499, 3507, 3559, 3565, 3571, 3579, 3595, 3597, 3603, 3607, 3613, 3621, 3625, 3633,
  3655, 3661, 3663, 3669, 3675, 3685, 3687, 3697, 3709, 3717, 3721, 3727, 3747, 3753, 3763, 3771, 3781, 3789, 3793, 3795,
  3811, 3843, 3847, 3849, 3865, 3873, 3879, 3889, 3891, 3897
]
def diag490 : List ℕ := [
  3897, 6, 4, 4, 0, 2, 0, 2, 2, 2, 4, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0,
  0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0,
  0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0,
  2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0,
  2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2,
  2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0,
  2, 0, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0,
  2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2,
  2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2,
  2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0,
  2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0,
  0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2,
  2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0,
  0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2,
  2, 0, 2, 2, 2, 2, 0, 0, 2, 2
]
set_option maxRecDepth 8192 in
theorem ent_6 : checkEntries ds168 420 bChunk6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_6 : scanFrom bChunk6 diag420 = some diag490 := by decide +kernel

def bChunk7 : List ℕ := [
  3909, 3915, 3931, 3943, 3951, 3955, 3969, 3975, 3981, 3991, 3999, 4003, 4015, 4023, 4033, 4035, 4041, 4045, 4063, 4069,
  4081, 4095, 4105, 4107, 4129, 4131, 4161, 4165, 4173, 4179, 4189, 4195, 4201, 4203, 4207, 4227, 4237, 4251, 4255, 4257,
  4263, 4269, 4285, 4287, 4315, 4321, 4329, 4335, 4363, 4377, 4383, 4389, 4399, 4413, 4431, 4441, 4443, 4455, 4461, 4465,
  4483, 4485, 4495, 4509, 4519, 4521, 4539, 4551, 4561, 4567
]
def diag560 : List ℕ := [
  4567, 6, 4, 2, 2, 4, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2,
  2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0,
  2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2,
  2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2,
  0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 0, 2,
  0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2,
  2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2,
  2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2,
  2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0,
  2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2,
  2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2,
  2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2,
  0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2,
  0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0,
  0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2,
  2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2,
  2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2
]
set_option maxRecDepth 8192 in
theorem ent_7 : checkEntries ds168 490 bChunk7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_7 : scanFrom bChunk7 diag490 = some diag560 := by decide +kernel

def bChunk8 : List ℕ := [
  4569, 4573, 4587, 4609, 4611, 4621, 4623, 4629, 4645, 4647, 4653, 4663, 4671, 4675, 4695, 4699, 4713, 4717, 4725, 4741,
  4761, 4767, 4773, 4797, 4801, 4809, 4813, 4819, 4833, 4837, 4839, 4843, 4851, 4863, 4867, 4881, 4887, 4893, 4929, 4951,
  4963, 4965, 4969, 4977, 4987, 4989, 4993, 4999, 5001, 5007, 5019, 5029, 5041, 5043, 5049, 5053, 5089, 5103, 5127, 5137,
  5139, 5149, 5151, 5157, 5169, 5179, 5181, 5191, 5211, 5217
]
def diag630 : List ℕ := [
  5217, 6, 14, 4, 2, 0, 4, 4, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0,
  0, 2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0,
  0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2,
  0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2,
  2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2,
  0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0,
  2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0,
  0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0,
  0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2,
  2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0,
  0, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2,
  0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2,
  0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0,
  0, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2,
  2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0,
  0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0,
  0
]
set_option maxRecDepth 8192 in
theorem ent_8 : checkEntries ds168 560 bChunk8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_8 : scanFrom bChunk8 diag560 = some diag630 := by decide +kernel

def bChunk9 : List ℕ := [
  5229, 5233, 5235, 5253, 5259, 5277, 5283, 5293, 5295, 5299, 5325, 5335, 5341, 5343, 5371, 5377, 5379, 5385, 5409, 5419,
  5427, 5433, 5449, 5455, 5463, 5473, 5487, 5491, 5503, 5515, 5527, 5547, 5551, 5559, 5569, 5577, 5587, 5589, 5593, 5599,
  5613, 5617, 5637, 5641, 5649, 5655, 5661, 5671, 5673, 5679, 5691, 5701, 5707, 5713, 5719, 5737, 5755, 5763, 5767, 5769,
  5803, 5809, 5817, 5827, 5833, 5839, 5851, 5869, 5883, 5889
]
def diag700 : List ℕ := [
  5889, 6, 8, 4, 2, 0, 4, 4, 0, 0, 20, 0, 16, 2, 10, 2, 8, 0, 4, 0, 0, 0, 4, 0, 2, 0, 2, 2, 0, 0,
  2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0,
  0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
  2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0,
  2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0,
  0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2,
  0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2,
  2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2,
  2, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0,
  0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0,
  2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0,
  2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 0, 2, 0,
  2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0,
  2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0,
  0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0,
  2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2,
  2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0,
  0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 0,
  0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2,
  0
]
set_option maxRecDepth 8192 in
theorem ent_9 : checkEntries ds168 630 bChunk9 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_9 : scanFrom bChunk9 diag630 = some diag700 := by decide +kernel

def bChunk10 : List ℕ := [
  5893, 5901, 5905, 5911, 5913, 5923, 5959, 5965, 5967, 5971, 5973, 5977, 5991, 5997, 6009, 6019, 6031, 6049, 6055, 6061,
  6079, 6093, 6111, 6115, 6123, 6141, 6147, 6159, 6163, 6175, 6177, 6195, 6211, 6229, 6237, 6243, 6249, 6253, 6271, 6273,
  6279, 6301, 6309, 6331, 6345, 6351, 6355, 6363, 6367, 6369, 6373, 6379, 6385, 6399, 6411, 6415, 6427, 6433, 6435, 6447,
  6463, 6471, 6475, 6477, 6501, 6505, 6523, 6531, 6535, 6541
]
def diag770 : List ℕ := [
  6541, 6, 2, 2, 4, 2, 2, 0, 10, 2, 6, 2, 2, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0,
  2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2,
  2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2,
  0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2,
  2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2,
  2, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2,
  2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0,
  2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0,
  2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2,
  0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0,
  0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0,
  2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2,
  0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0,
  0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2,
  0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2,
  2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2,
  0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2,
  2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2,
  2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0,
  2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2,
  2
]
set_option maxRecDepth 8192 in
theorem ent_10 : checkEntries ds168 700 bChunk10 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_10 : scanFrom bChunk10 diag700 = some diag770 := by decide +kernel

def bChunk11 : List ℕ := [
  6553, 6559, 6567, 6573, 6601, 6621, 6625, 6631, 6661, 6663, 6667, 6669, 6679, 6687, 6693, 6715, 6723, 6733, 6741, 6745,
  6747, 6753, 6757, 6763, 6765, 6783, 6787, 6789, 6841, 6849, 6867, 6871, 6883, 6891, 6909, 6915, 6921, 6931, 6933, 6937,
  6951, 6981, 6985, 6999, 7003, 7009, 7035, 7041, 7045, 7047, 7069, 7077, 7081, 7087, 7101, 7111, 7129, 7135, 7153, 7167,
  7171, 7173, 7183, 7191, 7195, 7197, 7207, 7215, 7231, 7233
]
def diag840 : List ℕ := [
  7233, 2, 14, 6, 0, 0, 0, 4, 0, 4, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0,
  0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2,
  0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2,
  2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0,
  2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2,
  0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2,
  2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0,
  0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0,
  2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2,
  0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0,
  2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0,
  0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2,
  2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2,
  0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2,
  2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2,
  0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2,
  2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0,
  0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 2, 2, 0, 0, 2, 0,
  0
]
set_option maxRecDepth 8192 in
theorem ent_11 : checkEntries ds168 770 bChunk11 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_11 : scanFrom bChunk11 diag770 = some diag840 := by decide +kernel

def bChunk12 : List ℕ := [
  7237, 7245, 7249, 7279, 7293, 7299, 7311, 7321, 7333, 7339, 7341, 7345, 7357, 7359, 7371, 7377, 7395, 7401, 7405, 7419,
  7435, 7437, 7443, 7447, 7459, 7471, 7489, 7501, 7503, 7507, 7531, 7533, 7549, 7551, 7563, 7567, 7575, 7585, 7591, 7593,
  7603, 7609, 7629, 7633, 7639, 7645, 7677, 7687, 7689, 7701, 7711, 7717, 7737, 7755, 7779, 7791, 7795, 7801, 7803, 7813,
  7827, 7833, 7837, 7855, 7881, 7885, 7897, 7899, 7909, 7917
]
def diag910 : List ℕ := [
  7917, 8, 2, 6, 4, 4, 8, 8, 4, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2,
  2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0,
  0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2,
  0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0,
  0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2,
  0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0,
  0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2,
  0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2,
  2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0,
  0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0,
  2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2,
  0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0,
  2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2,
  0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2,
  2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2,
  2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2,
  2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0,
  2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2,
  2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2,
  2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2,
  2
]
set_option maxRecDepth 8192 in
theorem ent_12 : checkEntries ds168 840 bChunk12 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_12 : scanFrom bChunk12 diag840 = some diag910 := by decide +kernel

def bChunk13 : List ℕ := [
  7921, 7929, 7939, 7947, 7951, 7963, 7969, 7971, 8001, 8005, 8007, 8013, 8037, 8047, 8071, 8073, 8085, 8089, 8107, 8109,
  8127, 8131, 8139, 8151, 8161, 8169, 8173, 8175, 8191, 8193, 8221, 8223, 8227, 8233, 8253, 8257, 8263, 8269, 8283, 8289,
  8299, 8325, 8331, 8347, 8359, 8365, 8367, 8379, 8409, 8413, 8421, 8445, 8449, 8467, 8473, 8475, 8479, 8487, 8493, 8515,
  8535, 8539, 8551, 8553, 8575, 8577, 8583, 8589, 8601, 8605
]
def diag980 : List ℕ := [
  8605, 4, 8, 2, 4, 2, 8, 2, 2, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0,
  2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0,
  2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 2,
  2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0,
  0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2,
  0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0,
  0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2,
  2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0,
  2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2,
  2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0,
  0, 2, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2,
  0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2,
  0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0,
  2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0,
  2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2,
  2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0,
  2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0,
  0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2,
  0
]
set_option maxRecDepth 8192 in
theorem ent_13 : checkEntries ds168 910 bChunk13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_13 : scanFrom bChunk13 diag910 = some diag980 := by decide +kernel

def bChunk14 : List ℕ := [
  8611, 8617, 8635, 8637, 8641, 8647, 8655, 8661, 8673, 8683, 8719, 8757, 8769, 8773, 8787, 8793, 8805, 8809, 8827, 8829,
  8833, 8835, 8841, 8869, 8871, 8895, 8913, 8931, 8937, 8947, 8955, 8961, 8977, 8979, 8989, 8995, 8997, 9009, 9031, 9033,
  9061, 9063, 9073, 9075, 9081, 9085, 9115, 9117, 9121, 9123, 9135, 9139, 9145, 9151, 9177, 9181, 9211, 9213, 9223, 9231,
  9235, 9249, 9253, 9267, 9273, 9277, 9285, 9291, 9303, 9315
]
def diag1050 : List ℕ := [
  9315, 12, 0, 6, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2,
  2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0,
  2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2,
  2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2,
  0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2,
  2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0,
  0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2,
  0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2,
  2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2,
  0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0,
  0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0,
  2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0,
  2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2,
  0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2,
  0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2,
  0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0,
  2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2,
  0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0,
  2
]
set_option maxRecDepth 8192 in
theorem ent_14 : checkEntries ds168 980 bChunk14 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_14 : scanFrom bChunk14 diag980 = some diag1050 := by decide +kernel

def bChunk15 : List ℕ := [
  9331, 9339, 9349, 9373, 9387, 9399, 9403, 9409, 9421, 9423, 9429, 9441, 9451, 9457, 9471, 9475, 9481, 9483, 9487, 9501,
  9535, 9537, 9543, 9547, 9549, 9555, 9561, 9567, 9613, 9621, 9625, 9631, 9643, 9649, 9661, 9663, 9675, 9687, 9691, 9703,
  9727, 9733, 9751, 9753, 9775, 9787, 9789, 9795, 9801, 9807, 9811, 9813, 9837, 9841, 9883, 9895, 9915, 9927, 9937, 9957,
  9961, 9979, 9985, 9987, 9997, 9999, 10003, 10009, 10017, 10041
]
def diag1120 : List ℕ := [
  10041, 24, 16, 14, 14, 14, 8, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 2, 0, 0, 2, 0,
  2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2,
  2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0,
  2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 2,
  0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2,
  2, 2, 2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0,
  2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2,
  0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0,
  2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0,
  2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0,
  2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0,
  2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2,
  2, 2, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0,
  2, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2,
  2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0,
  2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2,
  2
]
set_option maxRecDepth 8192 in
theorem ent_15 : checkEntries ds168 1050 bChunk15 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem scan_15 : scanFrom bChunk15 diag1050 = some diag1120 := by decide +kernel

theorem all_covered : Covers 1120 := by
  have h0 : Represents 0 [] ∧ Covers 0 :=
    ⟨fun t ht _ => by omega, fun j hj t ht _ _ => by omega⟩
  have h1 : Represents 70 diag70 ∧ Covers 70 :=
    step_chunk h0 (by decide : bChunk0.length = 70) (by omega) ent_0 scan_0
  have h2 : Represents 140 diag140 ∧ Covers 140 :=
    step_chunk h1 (by decide : bChunk1.length = 70) (by omega) ent_1 scan_1
  have h3 : Represents 210 diag210 ∧ Covers 210 :=
    step_chunk h2 (by decide : bChunk2.length = 70) (by omega) ent_2 scan_2
  have h4 : Represents 280 diag280 ∧ Covers 280 :=
    step_chunk h3 (by decide : bChunk3.length = 70) (by omega) ent_3 scan_3
  have h5 : Represents 350 diag350 ∧ Covers 350 :=
    step_chunk h4 (by decide : bChunk4.length = 70) (by omega) ent_4 scan_4
  have h6 : Represents 420 diag420 ∧ Covers 420 :=
    step_chunk h5 (by decide : bChunk5.length = 70) (by omega) ent_5 scan_5
  have h7 : Represents 490 diag490 ∧ Covers 490 :=
    step_chunk h6 (by decide : bChunk6.length = 70) (by omega) ent_6 scan_6
  have h8 : Represents 560 diag560 ∧ Covers 560 :=
    step_chunk h7 (by decide : bChunk7.length = 70) (by omega) ent_7 scan_7
  have h9 : Represents 630 diag630 ∧ Covers 630 :=
    step_chunk h8 (by decide : bChunk8.length = 70) (by omega) ent_8 scan_8
  have h10 : Represents 700 diag700 ∧ Covers 700 :=
    step_chunk h9 (by decide : bChunk9.length = 70) (by omega) ent_9 scan_9
  have h11 : Represents 770 diag770 ∧ Covers 770 :=
    step_chunk h10 (by decide : bChunk10.length = 70) (by omega) ent_10 scan_10
  have h12 : Represents 840 diag840 ∧ Covers 840 :=
    step_chunk h11 (by decide : bChunk11.length = 70) (by omega) ent_11 scan_11
  have h13 : Represents 910 diag910 ∧ Covers 910 :=
    step_chunk h12 (by decide : bChunk12.length = 70) (by omega) ent_12 scan_12
  have h14 : Represents 980 diag980 ∧ Covers 980 :=
    step_chunk h13 (by decide : bChunk13.length = 70) (by omega) ent_13 scan_13
  have h15 : Represents 1050 diag1050 ∧ Covers 1050 :=
    step_chunk h14 (by decide : bChunk14.length = 70) (by omega) ent_14 scan_14
  have h16 : Represents 1120 diag1120 ∧ Covers 1120 :=
    step_chunk h15 (by decide : bChunk15.length = 70) (by omega) ent_15 scan_15
  exact h16.2

end LuckyTriangle600

theorem OMA.solution : OMA.R_oeis_a000959_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro t i hlo hhi ht hi hn hi'
  have hsmall : t + i ≤ 1120 := LuckyTriangle600.shrink (by omega)
  have hc := LuckyTriangle600.all_covered (t + i) hsmall t (by omega) hlo hhi
  rwa [show t + i + 1 - t = i + 1 by omega] at hc
