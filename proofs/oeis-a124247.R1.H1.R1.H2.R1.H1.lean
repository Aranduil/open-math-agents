import OMAReductions.R_oeis_a124247_R1_H1_R1_H2_R1

/-!
OEIS A124247 by Sudharsan Rajendiran. The second interval for the
class 1 (mod 4) in @walterreade's reductions.

In each row a sign chooses one endpoint. A nonzero witness is a proper
divisor. A zero invokes the contrapositive of Fermat's little theorem.
This extends the method of our previous proof, PR #401614, to the other residue class.
Credit: @PythonProgrammer77

The earlier block by @bdolan02 (following @justinehler) uses the same
two tests. Here we propagate the double factorial between successive
rows, and compute the power remainder in radix four.
-/
namespace OddEndpoints

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/566e44db96f05f9ab94bb3b38607484152261ef8/proofs/oeis-a124247.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @bdolan02 for dfDown, dfDown_eq, dfDown_odd
private def dfDown : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | hi, k + 1, acc => dfDown (hi - 1) k (acc * (2 * hi + 1))

private theorem dfDown_eq (hi k acc : ℕ) (h : k ≤ hi) :
    dfDown hi k acc * Nat.doubleFactorial (2 * (hi - k) + 1) =
      acc * Nat.doubleFactorial (2 * hi + 1) := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    have hih := ih (hi - 1) (acc * (2 * hi + 1)) (by omega)
    have hsub : hi - 1 - k = hi - (k + 1) := by omega
    rw [hsub] at hih
    rw [hih, mul_assoc]
    congr 1
    have hhi : 2 * hi + 1 = (2 * (hi - 1) + 1) + 2 := by omega
    rw [hhi, Nat.doubleFactorial_add_two]

private theorem dfDown_odd {n : ℕ} (ho : n % 2 = 1) :
    dfDown (n / 2) (n / 2) 1 = Nat.doubleFactorial n := by
  have h := dfDown_eq (n / 2) (n / 2) 1 le_rfl
  have hsub : n / 2 - n / 2 = 0 := Nat.sub_self _
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [hsub, heq] at h
  simpa [Nat.doubleFactorial] using h

private def rem2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m => ((rem2 f (e / 4) m) ^ 4 * 2 ^ (e % 4)) % m

private theorem rem2_eq (f e m : ℕ) (he : e < 4 ^ f) :
    rem2 f e m = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, rem2]
  | succ f ih =>
    rw [pow_succ] at he
    rw [rem2, ih (e / 4) (by omega)]
    have aux : ∀ a b : ℕ, ((a % m) ^ 4 * b) % m = (a ^ 4 * b) % m := by
      intro a b
      exact ((Nat.mod_modEq a m).pow 4).mul_right b
    rw [aux, ← pow_mul, ← pow_add, show e / 4 * 4 + e % 4 = e by omega]

private def test (v q : ℕ) : Bool :=
  if q = 0 then
    decide (v % 2 = 1) && decide (v - 1 < 4 ^ 2880) && decide (rem2 2880 (v - 1) v ≠ 1)
  else decide (1 < q) && decide (q < v) && decide (v % q = 0)

private theorem test_sound (v q : ℕ) (h : test v q = true) : ¬ v.Prime := by
  intro hp
  unfold test at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h.1.1)
    have hflt := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hflt
    apply h.2
    rw [rem2_eq _ _ _ h.1.2]
    exact Eq.trans hflt (Nat.mod_eq_of_lt hp.one_lt)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h.2) with rfl | rfl <;> omega

private def block : List (Bool × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (plus, q) :: tail, n, d =>
    test (if plus then d + 8 else d - 8) q &&
    block tail (n + 4) ((n + 4) * ((n + 2) * d))

private theorem sound (rows : List (Bool × ℕ)) (a : ℕ)
    (h : block rows a (Nat.doubleFactorial a) = true)
    (j : ℕ) (hj : j < rows.length) :
    ¬ OMA.S_oeis_a124247.InSeq (a + 4 * j) := by
  induction rows generalizing a j with
  | nil => simp at hj
  | cons row rows ih =>
    rcases row with ⟨plus,q⟩
    rw [block, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [mul_zero, add_zero]
      intro hp
      apply test_sound _ _ h.1
      split
      · exact hp.2.1
      · exact hp.1
    | succ j =>
      rw [show a + 4 * (j + 1) = a + 4 + 4 * j by omega]
      apply ih (a + 4) _ j (by simpa using hj)
      rw [show a + 4 = a + 2 + 2 by omega, Nat.doubleFactorial_add_two,
        Nat.doubleFactorial_add_two]
      exact h.2

private def rows649 : List (Bool × ℕ) :=
  [(true, 35327), (true, 38371), (false, 2143), (false, 953), (false, 919),
   (true, 17597), (true, 5657), (true, 69439), (false, 11411), (false, 10631),
   (true, 7937), (false, 0), (false, 393539), (true, 3847), (false, 727),
   (true, 4013), (false, 0), (true, 4651)]

private theorem ok649 : block rows649 649 (Nat.doubleFactorial 649) = true := by
  rw [← dfDown_odd (n := 649) (by decide)]
  decide +kernel

private def rows721 : List (Bool × ℕ) :=
  [(true, 3221), (true, 970111), (true, 40063), (false, 0), (false, 823),
   (true, 4793), (true, 2647), (true, 7001), (true, 32381), (true, 1063),
   (false, 13613), (false, 1787), (true, 25601), (true, 1056371), (true, 1613),
   (true, 3944189), (false, 321467), (true, 23563)]

private theorem ok721 : block rows721 721 (Nat.doubleFactorial 721) = true := by
  rw [← dfDown_odd (n := 721) (by decide)]
  decide +kernel

private def rows793 : List (Bool × ℕ) :=
  [(true, 1993), (false, 2909), (false, 0), (false, 1014763), (true, 9418909),
   (false, 247769), (false, 0), (false, 3067), (true, 20921), (false, 1051),
   (true, 967), (false, 2609), (true, 33037), (true, 1999), (true, 6763),
   (false, 18679), (true, 48593), (false, 0)]

private theorem ok793 : block rows793 793 (Nat.doubleFactorial 793) = true := by
  rw [← dfDown_odd (n := 793) (by decide)]
  decide +kernel

private def rows865 : List (Bool × ℕ) :=
  [(true, 3541), (false, 57899), (true, 1109), (true, 835643), (false, 1597),
   (false, 0), (false, 5441), (true, 698779), (false, 1579), (false, 0),
   (false, 4327), (true, 1109), (true, 2113), (true, 24049), (false, 1999),
   (true, 23159), (true, 6848449), (true, 224831)]

private theorem ok865 : block rows865 865 (Nat.doubleFactorial 865) = true := by
  rw [← dfDown_odd (n := 865) (by decide)]
  decide +kernel

private def rows937 : List (Bool × ℕ) :=
  [(false, 1487), (true, 19391), (false, 15227), (true, 14557), (false, 66643),
   (true, 4211), (false, 0), (false, 1097), (false, 15233), (false, 1171789),
   (false, 3037), (false, 0), (true, 1931), (false, 0), (false, 0),
   (false, 23572951), (false, 90247), (true, 11047)]

private theorem ok937 : block rows937 937 (Nat.doubleFactorial 937) = true := by
  rw [← dfDown_odd (n := 937) (by decide)]
  decide +kernel

private def rows1009 : List (Bool × ℕ) :=
  [(false, 10289), (false, 39079), (false, 8737), (false, 18749), (true, 2447),
   (false, 0), (true, 10861), (true, 7297), (true, 7643), (false, 464213),
   (false, 44101), (false, 70019), (false, 325027), (false, 0), (false, 20879),
   (false, 4363), (false, 546709), (false, 0)]

private theorem ok1009 : block rows1009 1009 (Nat.doubleFactorial 1009) = true := by
  rw [← dfDown_odd (n := 1009) (by decide)]
  decide +kernel

private def rows1081 : List (Bool × ℕ) :=
  [(false, 7187), (false, 438899), (false, 1193), (true, 95419), (true, 45641),
   (false, 13679), (false, 0), (false, 8700283), (false, 1823), (false, 0),
   (false, 1867), (false, 9767), (false, 0), (true, 8819), (false, 29573),
   (true, 52387), (false, 0), (true, 5119)]

private theorem ok1081 : block rows1081 1081 (Nat.doubleFactorial 1081) = true := by
  rw [← dfDown_odd (n := 1081) (by decide)]
  decide +kernel

private def rows1153 : List (Bool × ℕ) :=
  [(true, 1777), (true, 1231), (false, 0), (true, 2707), (true, 1481),
   (false, 1289), (false, 55001), (true, 273283), (false, 6263), (true, 3529),
   (true, 2251), (false, 2741), (false, 49363), (false, 13997), (true, 7459),
   (true, 9787), (true, 369959), (false, 0)]

private theorem ok1153 : block rows1153 1153 (Nat.doubleFactorial 1153) = true := by
  rw [← dfDown_odd (n := 1153) (by decide)]
  decide +kernel

private def rows1225 : List (Bool × ℕ) :=
  [(false, 18773), (true, 10461359), (true, 5701), (false, 1619), (false, 282349),
   (false, 7673), (false, 295333), (false, 3089), (false, 0), (true, 19913),
   (true, 1439), (true, 165437), (true, 7774127), (false, 2311), (true, 4647563),
   (true, 222799), (false, 919631)]

private theorem ok1225 : block rows1225 1225 (Nat.doubleFactorial 1225) = true := by
  rw [← dfDown_odd (n := 1225) (by decide)]
  decide +kernel


theorem exclude (n : ℕ) (lo : 645 < n) (hi : n ≤ 1290) (hm : n % 4 = 1) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  by_cases b649 : n < 721
  · have h := sound rows649 649 ok649 ((n - 649) / 4) (by change _ < 18; omega)
    rwa [show 649 + 4 * ((n - 649) / 4) = n by omega] at h
  by_cases b721 : n < 793
  · have h := sound rows721 721 ok721 ((n - 721) / 4) (by change _ < 18; omega)
    rwa [show 721 + 4 * ((n - 721) / 4) = n by omega] at h
  by_cases b793 : n < 865
  · have h := sound rows793 793 ok793 ((n - 793) / 4) (by change _ < 18; omega)
    rwa [show 793 + 4 * ((n - 793) / 4) = n by omega] at h
  by_cases b865 : n < 937
  · have h := sound rows865 865 ok865 ((n - 865) / 4) (by change _ < 18; omega)
    rwa [show 865 + 4 * ((n - 865) / 4) = n by omega] at h
  by_cases b937 : n < 1009
  · have h := sound rows937 937 ok937 ((n - 937) / 4) (by change _ < 18; omega)
    rwa [show 937 + 4 * ((n - 937) / 4) = n by omega] at h
  by_cases b1009 : n < 1081
  · have h := sound rows1009 1009 ok1009 ((n - 1009) / 4) (by change _ < 18; omega)
    rwa [show 1009 + 4 * ((n - 1009) / 4) = n by omega] at h
  by_cases b1081 : n < 1153
  · have h := sound rows1081 1081 ok1081 ((n - 1081) / 4) (by change _ < 18; omega)
    rwa [show 1081 + 4 * ((n - 1081) / 4) = n by omega] at h
  by_cases b1153 : n < 1225
  · have h := sound rows1153 1153 ok1153 ((n - 1153) / 4) (by change _ < 18; omega)
    rwa [show 1153 + 4 * ((n - 1153) / 4) = n by omega] at h
  have h := sound rows1225 1225 ok1225 ((n - 1225) / 4) (by change _ < 17; omega)
  rwa [show 1225 + 4 * ((n - 1225) / 4) = n by omega] at h

end OddEndpoints

theorem OMA.solution : OMA.R_oeis_a124247_R1_H1_R1_H2_R1.H1 :=
  OddEndpoints.exclude
