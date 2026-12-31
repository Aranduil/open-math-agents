-- corrects: oeis-a138159
import Mathlib

/-!
# A138159: the columns k = 0 to 4 and the row facts of the 321 triangle

Source: https://oeis.org/A138159 (OEIS Foundation, CC BY-SA 4.0).

A138159 is the triangle T(n,k) = number of permutations of [n] with exactly k occurrences of
the pattern 321. The site's problem text gives the formula through the inversion vectors (the
parent statement) and ends: "References contain formulas and generating functions for the
first few columns (some are only conjectured)." Review issue 161808 (reported by @jswiergo, confirmed by
@Alienchisel and @ivanstambuk) flags the parent because these column formulas are not stated.
The first columns that Fulmek gives only as conjectures are k = 3 and k = 4: Conjectures 3 and 4 of
M. Fulmek, arXiv math/0112092 v3, section 2.2 (Adv. Appl. Math. 30 (2003) 607-632). The
columns k = 0, 1, 2 are theorems in the references. This edition states, for every n, the
columns k = 0 to 4, together with the parent's formula.

Statement (all for every n):
* k = 0: T(n,0) = Catalan(n).
* k = 1 (Noonan): n * T(n,1) = 3 * binomial(2n, n+3), and (n+3) * T(n,1) =
  6 * binomial(2n-1, n+2) for n >= 1 (the A003517 form, without division).
* k = 2 (Fulmek's formula (9)): 2n(2n-1)(n+5) * T(n,2) = (59n^2+117n+100) * binomial(2n, n-4)
  for n >= 4, and T(n,2) = 0 for n <= 3.
* k = 3 and k = 4 (Fulmek's Conjectures 3 and 4): with W the power series square root of
  1 - 4x (constant term 1), 2x^7 F_3(x) = P_3(x) + Q_3(x) W and 2x^9 F_4(x) = P_4(x) + Q_4(x) W,
  where F_k(x) = Sum_n T(n,k) x^n and P_3, Q_3, P_4, Q_4 are the polynomials below. A separate
  part says that such a W exists, so the two identities are not vacuous. Conjecture 3 is as
  printed. Conjecture 4 as printed in math/0112092 v3, eq. (12), has a sign misprint: the
  minus sign stands on P_4 only, F_4 = (-P + sqrt(1-4x) Q)/(2x^9) in Fulmek's notation, so
  P_4 here is minus Fulmek's first polynomial. The values are 7, 70, 461, 2528, 12525, ...
  (k = 3, from n = 5) and 1, 9, 74, 507, 3008, 16151, ... (k = 4, from n = 4).
* Extra facts from the entry's comments: T(n,k) = 0 for k > n(n-1)(n-2)/6,
  T(n, n(n-1)(n-2)/6) > 0, the row sum over k <= n(n-1)(n-2)/6 is n!, and the mean
  Sum_k k*T(n,k) = A001810(n) = n!*n*(n-1)*(n-2)/36.
* The parent's formula, unchanged.

Formalization notes: [n] is `Fin n`, a permutation is `Equiv.Perm (Fin n)`; `occ321`, `L` and
`R` are the parent's definitions, unchanged. `T n k` is the number of permutations of `Fin n`
with exactly k occurrences of 321, and `F k` its generating function in ℚ⟦X⟧.

Earlier work (no new result is claimed; only the Lean statement and proof are new):
the parent statement is by @caa1982 (pull request 67991), its merged proof by @SulkBash (pull
request 111312), shortened by @hamehrabi (pull request 231095) and in @jacksundaynature's pull
request 189171; that proof is reused for the last part. T(n,0) = Catalan is classical
(R. Simion and F. W. Schmidt, European J. Combin. 6 (1985) 383-406) and already proved in Lean
in TauCetiProject/TauCeti (TauCeti/Combinatorics/Enumerative/Catalan/Avoids321.lean) and in
google-deepmind/formal-papers (PaperLib/Combinatorics/Enumerative/Krattenthaler.lean).
T(n,1) is J. Noonan, Discrete Math. 152 (1996) 307-313, with a short combinatorial proof by
A. Burstein (Electron. J. Combin. 18(2) (2011), doi 10.37236/2017, presented by D. Zeilberger
in arXiv 1110.4379). The T(n,2) formula was conjectured by Noonan and Zeilberger (Adv. Appl.
Math. 17 (1996) 381-407) and proved by Fulmek (2003); T. Mansour also reported a proof
(Fulmek's Remark 2). For k = 3 and k = 4: D. Callan, arXiv math/0211380 (2002), section 7,
gives both counts in ballot numbers, with considerable details left to the reader; Conway and
Guttmann (Electron. J. Combin. 32(1) (2025), P1.3) say that Callan proved the two conjectures,
while Nakamura and Zeilberger (arXiv 1209.2353) still list them as conjectures and add
k = 5, 6, 7. Fulmek's Remark 7 records that Mansour reported a proof of the general form
(Conjecture 6). Blake Stone, "Permutations with a fixed number of decreasing triples"
(blakestone-x/math, folder Fulmek-321, commit 27befd3b16f8, 27 November 2026), gives a full
written proof of the general form for every number of occurrences, with the polynomials for
k = 0 to 18 (they agree with P_3, Q_3, P_4, Q_4 here), and notes the sign misprint in (12).
The Lean proof takes a different route from Stone's: it builds permutations by inserting the
largest value and tracks how many insertion sites add 0, 1, ..., 4 occurrences. The mean
follows from the symmetry of the six orders of a triple. No Lean proof of the columns
k = 1 to 4 or of the mean was found in the upstream repository, in Stone's repository or in
the public Lean libraries searched on 2026-12-30.

Credit: @pankajarm
-/
namespace OMA.S_oeis_a138159_c2

/-- The number of occurrences of the pattern 321 in `p` (the parent's definition). -/
def occ321 {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ p t.2.2 < p t.2.1 ∧ p t.2.1 < p t.1)).card

/-- The left inversion vector (the parent's definition). -/
def L {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => j < i ∧ p i < p j)).card

/-- The right inversion vector (the parent's definition). -/
def R {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => i < j ∧ p j < p i)).card

/-- T(n,k): the number of permutations of [n] with exactly k occurrences of 321. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => occ321 p = k)).card

/-- The generating function of column k. -/
noncomputable def F (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (T n k : ℚ)

open PowerSeries in
/-- Fulmek's polynomials for k = 3 (Conjecture 3). -/
noncomputable def P3 : PowerSeries ℚ :=
  1 - 10 * X + 33 * X ^ 2 - 32 * X ^ 3 - 31 * X ^ 4 + 70 * X ^ 5 - 35 * X ^ 6 + 2 * X ^ 8

open PowerSeries in
noncomputable def Q3 : PowerSeries ℚ :=
  -1 + 8 * X - 19 * X ^ 2 + 6 * X ^ 3 + 27 * X ^ 4 - 28 * X ^ 5 + 7 * X ^ 6 + 2 * X ^ 7

open PowerSeries in
/-- Fulmek's polynomials for k = 4 (Conjecture 4, with the sign misprint corrected). -/
noncomputable def P4 : PowerSeries ℚ :=
  1 - 12 * X + 50 * X ^ 2 - 65 * X ^ 3 - 107 * X ^ 4 + 437 * X ^ 5 - 588 * X ^ 6 + 492 * X ^ 7
    - 314 * X ^ 8 + 108 * X ^ 9 - 3 * X ^ 10

open PowerSeries in
noncomputable def Q4 : PowerSeries ℚ :=
  -1 + 10 * X - 32 * X ^ 2 + 17 * X ^ 3 + 107 * X ^ 4 - 245 * X ^ 5 + 256 * X ^ 6 - 192 * X ^ 7
    + 102 * X ^ 8 - 18 * X ^ 9 - X ^ 10

theorem main :
    (∀ n k : ℕ, n * (n - 1) * (n - 2) / 6 < k → T n k = 0) ∧
    (∀ n : ℕ, 0 < T n (n * (n - 1) * (n - 2) / 6)) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range (n * (n - 1) * (n - 2) / 6 + 1), T n k = n.factorial) ∧
    (∀ n : ℕ, T n 0 = catalan n) ∧
    (∀ n : ℕ, n * T n 1 = 3 * (2 * n).choose (n + 3)) ∧
    (∀ n : ℕ, 1 ≤ n → (n + 3) * T n 1 = 6 * (2 * n - 1).choose (n + 2)) ∧
    (∀ n : ℕ, 4 ≤ n → 2 * n * (2 * n - 1) * (n + 5) * T n 2 =
      (59 * n ^ 2 + 117 * n + 100) * (2 * n).choose (n - 4)) ∧
    (∀ n : ℕ, n ≤ 3 → T n 2 = 0) ∧
    (∃ W : PowerSeries ℚ, W ^ 2 = 1 - 4 * PowerSeries.X ∧ PowerSeries.constantCoeff W = 1) ∧
    (∀ W : PowerSeries ℚ, W ^ 2 = 1 - 4 * PowerSeries.X → PowerSeries.constantCoeff W = 1 →
      2 * PowerSeries.X ^ 7 * F 3 = P3 + Q3 * W ∧
      2 * PowerSeries.X ^ 9 * F 4 = P4 + Q4 * W) ∧
    (∀ n : ℕ, 36 * ∑ k ∈ Finset.range (n * (n - 1) * (n - 2) / 6 + 1), k * T n k =
      n.factorial * (n * (n - 1) * (n - 2))) ∧
    (∀ (n : ℕ) (p : Equiv.Perm (Fin n)), occ321 p = ∑ i, L p i * R p i ∧
      ∀ i : Fin n, R p i + (i.val + 1) = ((p i).val + 1) + L p i) := by
  sorry

end OMA.S_oeis_a138159_c2
