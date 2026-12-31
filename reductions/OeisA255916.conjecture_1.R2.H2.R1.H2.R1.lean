import OMAReductions.R_OeisA255916_conjecture_1_R2_H2_R1
import Mathlib

/-!
A local count and a signed square-root sum for A255916

Fix the nonagonal index y and put t = 120(n - P9(y)) + 67. Completing squares
gives 3u² + 40v² = t, with u = 10k - 3 and v = 3x - 1. The sign of u can
always be chosen. For positive v the restriction on x is exactly v = 2 mod 3.

Each root of -30 modulo a positive t gives a distinct pair (u,v) with v positive.
We use a rectangular pigeonhole argument, then recover the root from the pair.
If v = 2 mod 3 never occurs, each such pair contributes positively to the signed
count D in H2. Thus the local count L in H1 satisfies L ≤ D in that case.
We eliminate u by taking first differences of the integer square root.
There is also a direct construction when t = 121q and -30 is a square modulo q.

The proposed estimates L⁹ ≥ n⁴ and D⁹ < n⁴ are separate open questions.
The exponent 4/9 gives a testable separation between the two counts.
For numerical checks through 1000000, count roots by prime powers and CRT,
and tabulate D by looping over u and positive v with 3u² + 40v² = 67 mod 120.
Then shift both tables by the nonagonal numbers. The lists below give the
exceptions found, with direct witnesses proved here. The remaining two high
values of D, at 2036 and 34442, use the 121 construction with (y,q,r)
equal to (7,1867,555) and (44,27547,1264) respectively.

The completed squares are related to the coordinate criterion in the root
reduction by @steveDOTdigital. All arguments here use the assigned imports.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3035e2b721a169f482f07dd83be6afcda7d842df/reductions/OeisA255916.conjecture_1.R1.lean#L78-L149 (via LTS Wiki)
-/

-- Reduction OeisA255916.conjecture_1.R2.H2.R1.H2.R1 of step OeisA255916.conjecture_1.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA255916_conjecture_1_R2_H2_R1_H2_R1

/-- A lower bound for a sum of local root counts over a quadratic progression. -/
def H1 : Prop :=
  ∀ n : ℕ, 400 < n →
    n ∉ ([468, 500, 521, 559, 583, 592, 726, 844, 887, 961,
          1060, 1207, 1338, 1456, 1507, 1768, 1830, 2429, 2780, 2809, 2860,
          2975, 2997, 3036, 3097, 3526, 4041, 4254, 7942, 11334, 30401] : List ℕ) →
    (n : ℤ) ^ 4 ≤ (∑ y ∈ Finset.range (n + 1),
      let t := 120 * ((n : ℤ) - Nat.polygonalNumber 9 y) + 67
      (((Finset.Ico 0 t).filter (fun r : ℤ => t ∣ r ^ 2 + 30)).card : ℤ)) ^ 9

/-- A one-sided cancellation bound when the factor 121 construction is unavailable. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    n ∉ ([456, 534, 714, 799, 929, 1197, 1753, 2458, 6488] : List ℕ) →
    (∀ (y : ℕ) (q r : ℤ), 0 < q →
      120 * ((n : ℤ) - Nat.polygonalNumber 9 y) + 67 = 121 * q → ¬ q ∣ r ^ 2 + 30) →
    (∑ y ∈ Finset.range (n + 1),
      let t := 120 * ((n : ℤ) - Nat.polygonalNumber 9 y) + 67
      ∑ v ∈ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ),
        let z := 3 * t - 120 * v ^ 2
        (if v % 3 = 1 then (2 : ℤ) else -2) *
          ((z.toNat.sqrt : ℤ) - (z - 1).toNat.sqrt)) ^ 9 < (n : ℤ) ^ 4

-- Compare the witness method of OMA.A255916.tail_key in the finite sibling
-- proofs/OeisA255916.conjecture_1.R2.H2.R1.H1.lean (2b01440ad327bb932201782f111f117a0d1d4803).
lemma of_terms (n x y : ℕ) (k : ℤ)
    (h : Nat.generalizedPolygonalNumber 7 k + Nat.polygonalNumber 8 x +
      Nat.polygonalNumber 9 y = n) (hk : -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)) :
    0 < OeisA255916.a n := by
  have hx : x ≤ n := by unfold Nat.polygonalNumber at h; omega
  have hy : y ≤ n := by unfold Nat.polygonalNumber at h; omega
  unfold OeisA255916.a
  dsimp only
  refine Finset.sum_pos_iff.mpr ⟨(k + (n + 1 : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos_iff.mpr ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.sum_pos_iff.mpr ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
  have hi : ((k + (n + 1 : ℤ)).toNat : ℤ) - (n + 1 : ℤ) = k := by omega
  rw [hi, if_pos h]
  exact Nat.one_pos

lemma of_formula (n y : ℕ) (k : ℤ) (x : ℕ)
    (h : 5 * k ^ 2 - 3 * k + 2 * (x : ℤ) * (3 * x - 2) +
      2 * (Nat.polygonalNumber 9 y : ℤ) = 2 * (n : ℤ)) : 0 < OeisA255916.a n := by
  have hs : k ≤ k ^ 2 := by
    rcases le_or_gt k 0 with h0 | h0
    · exact h0.trans (sq_nonneg _)
    · have h1 : 1 ≤ k := by omega
      nlinarith
  have ht : -k ≤ k ^ 2 := by
    rcases le_or_gt 0 k with h0 | h0
    · exact (neg_nonpos.mpr h0).trans (sq_nonneg _)
    · have h1 : k ≤ -1 := by omega
      nlinarith
  have hx : (Nat.polygonalNumber 8 x : ℤ) = (x : ℤ) * (3 * x - 2) := by
    cases x with
    | zero => norm_num [Nat.polygonalNumber]
    | succ x =>
      unfold Nat.polygonalNumber
      rw [Nat.succ_sub_one, show (8 - 2) * (x + 1) * x = 2 * (3 * (x + 1) * x) by ring,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      push_cast
      ring
  have hk : 2 * (Nat.generalizedPolygonalNumber 7 k : ℤ) = 5 * k ^ 2 - 3 * k := by
    have hdiv : 2 ∣ 5 * k ^ 2 - 3 * k := by
      rcases Int.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨10 * a ^ 2 - 3 * a, by rw [ha]; ring⟩
      · exact ⟨10 * a ^ 2 + 7 * a + 1, by rw [ha]; ring⟩
    unfold Nat.generalizedPolygonalNumber
    norm_num
    omega
  rw [mul_assoc, ← hx] at h
  apply of_terms n x y k <;> omega

/-- Two points in a rectangle with more than t points have equal images modulo t. -/
lemma box (t : ℕ) (ht : 0 < t) (r : ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ 5 * a ^ 2 ≤ (t : ℤ) ∧ b ^ 2 ≤ 5 * (t : ℤ) ∧
      r * a ≡ b [ZMOD (t : ℤ)] := by
  let A := (t / 5).sqrt
  let B := (5 * t).sqrt
  have hA : t < 5 * (A + 1) ^ 2 := by
    have h : t / 5 < (A + 1) ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hB : 5 * t < (B + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hAB : t < (A + 1) * (B + 1) := by
    have h := Nat.mul_lt_mul_of_lt_of_lt hA hB
    by_contra! hn
    have hsq := Nat.pow_le_pow_left hn 2
    nlinarith only [h, hsq]
  let f := fun p : ℕ × ℕ => ((r * p.1 - p.2) % (t : ℤ)).toNat
  let S := (Finset.range (A + 1)) ×ˢ (Finset.range (B + 1))
  have hc : (Finset.range t).card < S.card := by
    simpa [S] using hAB
  have hm : Set.MapsTo f ↑S ↑(Finset.range t) := by
    intro p _
    change f p ∈ Finset.range t
    apply Finset.mem_range.mpr
    unfold f
    have h : (0 : ℤ) < t := by omega
    have := Int.emod_lt_of_pos (r * p.1 - p.2) h
    omega
  obtain ⟨⟨i, j⟩, hij, ⟨k, l⟩, hkl, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  simp only [S, Finset.mem_product, Finset.mem_range] at hij hkl
  refine ⟨(i : ℤ) - k, (j : ℤ) - l, ?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  · have ha : (A : ℤ) ^ 2 ≤ ((t / 5 : ℕ) : ℤ) := by exact_mod_cast Nat.sqrt_le' (t / 5)
    have h₁ : (0 : ℤ) ≤ A - (i - (k : ℤ)) := by omega
    have h₂ : (0 : ℤ) ≤ A + (i - (k : ℤ)) := by omega
    have ht' : 5 * ((t / 5 : ℕ) : ℤ) ≤ t := by omega
    nlinarith only [ha, ht', mul_nonneg h₁ h₂]
  · have hb : (B : ℤ) ^ 2 ≤ 5 * (t : ℤ) := by exact_mod_cast Nat.sqrt_le' (5 * t)
    have h₁ : (0 : ℤ) ≤ B - (j - (l : ℤ)) := by omega
    have h₂ : (0 : ℤ) ≤ B + (j - (l : ℤ)) := by omega
    nlinarith only [hb, mul_nonneg h₁ h₂]
  · dsimp [f] at he
    have h' : r * i - j ≡ r * k - l [ZMOD (t : ℤ)] := by
      have h₁ := Int.emod_nonneg (r * i - j) (by omega : (t : ℤ) ≠ 0)
      have h₂ := Int.emod_nonneg (r * k - l) (by omega : (t : ℤ) ≠ 0)
      unfold Int.ModEq
      omega
    rw [Int.modEq_iff_dvd, show (j : ℤ) - l - r * (i - (k : ℤ)) =
        (r * k - l) - (r * i - j) by ring]
    exact h'.dvd

lemma small_norm (t : ℕ) (ht : 0 < t) (r : ℤ) (hr : (t : ℤ) ∣ r ^ 2 + 30) :
    ∃ a b k : ℤ, 0 < k ∧ k ≤ 11 ∧ b ^ 2 + 30 * a ^ 2 = k * t ∧ (t : ℤ) ∣ b - r * a := by
  obtain ⟨a, b, hn, ha, hb, he⟩ := box t ht r
  have hd : (t : ℤ) ∣ b ^ 2 + 30 * a ^ 2 := by
    rw [show b ^ 2 + 30 * a ^ 2 = b ^ 2 - (r * a) ^ 2 + (r ^ 2 + 30) * a ^ 2 by ring]
    exact dvd_add (he.pow 2).dvd (dvd_mul_of_dvd_left hr _)
  obtain ⟨k, hk⟩ := hd
  rw [mul_comm (t : ℤ) k] at hk
  refine ⟨a, b, k, ?_, ?_, hk, he.dvd⟩
  · have hp : 0 < b ^ 2 + 30 * a ^ 2 := by
      rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h]
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg t)
    omega
  · have h : (0 : ℤ) < t := by omega
    apply le_of_mul_le_mul_right _ h
    omega

lemma square_three (x : ℤ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  interval_cases x % 3 <;> decide

lemma square_five (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (5 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 5)
  interval_cases x % 5 <;> decide

lemma square_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have := Int.emod_nonneg x (by decide : (8 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8)
  interval_cases x % 8 <;> decide

/-- Squares modulo 3, 5 and 8 leave just two possible small multiples of t. -/
lemma possible_quotient (t a b k : ℤ) (ht : t % 120 = 67)
    (hk : 0 < k) (hk' : k ≤ 11) (h : b ^ 2 + 30 * a ^ 2 = k * t) :
    k = 3 ∨ k = 10 := by
  have he : b ^ 2 + 30 * a ^ 2 = 120 * (k * (t / 120)) + 67 * k := by
    rw [h]
    have hq : t - 120 * (t / 120) = 67 := by omega
    linear_combination k * hq
  have h₃ : k % 3 = 0 ∨ k % 3 = 1 := by have := square_three b; omega
  have h₅ : k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3 := by have := square_five b; omega
  have h₈ : k ≠ 7 := by
    have := square_eight a
    have := square_eight b
    omega
  omega

/-- Keep the root congruence in both cases so that multiplicities are preserved. -/
lemma raw_rep (t : ℕ) (ht : (t : ℤ) % 120 = 67) (r : ℤ)
    (hr : (t : ℤ) ∣ r ^ 2 + 30) :
    ∃ u v : ℤ, 3 * u ^ 2 + 40 * v ^ 2 = (t : ℤ) ∧ (t : ℤ) ∣ 3 * u - 2 * v * r := by
  obtain ⟨a, b, k, hk, hk', he, hm⟩ := small_norm t (by omega) r hr
  rcases possible_quotient t a b k ht hk hk' he with rfl | rfl
  · have hd : (3 : ℤ) ∣ b := by
      have h : (3 : ℤ) ∣ b ^ 2 := by omega
      exact (by decide : Prime (3 : ℤ)).dvd_of_dvd_pow h
    obtain ⟨u, rfl⟩ := hd
    have hut : 3 * u ^ 2 + 10 * a ^ 2 = t := by linarith
    have ha : (2 : ℤ) ∣ a := by
      have : (2 : ℤ) ∣ a ^ 2 := by have := square_eight u; omega
      exact (by decide : Prime (2 : ℤ)).dvd_of_dvd_pow this
    obtain ⟨v, rfl⟩ := ha
    refine ⟨u, v, by linarith, ?_⟩
    convert hm using 1
    ring
  · have hd : (10 : ℤ) ∣ b := by
      have h : (10 : ℤ) ∣ b ^ 2 := by omega
      have h₂ : (2 : ℤ) ∣ b := (by decide : Prime (2 : ℤ)).dvd_of_dvd_pow
        (show (2 : ℤ) ∣ b ^ 2 by omega)
      have h₅ : (5 : ℤ) ∣ b := (by decide : Prime (5 : ℤ)).dvd_of_dvd_pow
        (show (5 : ℤ) ∣ b ^ 2 by omega)
      omega
    obtain ⟨z, rfl⟩ := hd
    have hut : 3 * a ^ 2 + 10 * z ^ 2 = t := by linarith
    have hz : (2 : ℤ) ∣ z := by
      have : (2 : ℤ) ∣ z ^ 2 := by have := square_eight a; omega
      exact (by decide : Prime (2 : ℤ)).dvd_of_dvd_pow this
    obtain ⟨v, rfl⟩ := hz
    refine ⟨-a, v, by rw [neg_sq]; linarith, ?_⟩
    have hh : (t : ℤ) ∣ 10 * (3 * -a - 2 * v * r) := by
      rw [show 10 * (3 * -a - 2 * v * r) =
          -(10 * (2 * v) - r * a) * r - (r ^ 2 + 30) * a by ring]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hm) _) (dvd_mul_of_dvd_left hr _)
    have hinv : 3 * (t : ℤ) - 10 * (3 * (t : ℤ) / 10) = 1 := by omega
    generalize 3 * -a - 2 * v * r = m at *
    rw [show m = t * (3 * m) - 10 * m * (3 * (t : ℤ) / 10) by linear_combination -m * hinv]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hh _)

/-- The norm equation and the root supply a Bézout identity for 2v and t. -/
lemma root_determined {t r s u v : ℤ} (ht : t % 120 = 67)
    (hr : t ∣ r ^ 2 + 30) (he : 3 * u ^ 2 + 40 * v ^ 2 = t)
    (h : t ∣ 3 * u - 2 * v * r) (h' : t ∣ 3 * u - 2 * v * s) : r ≡ s [ZMOD t] := by
  have hdiff : t ∣ 2 * v * (s - r) := by
    rw [show 2 * v * (s - r) = (3 * u - 2 * v * r) - (3 * u - 2 * v * s) by ring]
    exact dvd_sub h h'
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := hr
  have hb : 3 = 2 * v * (2 * v * w + 2 * r * z) + t * z ^ 2 := by
    apply mul_left_cancel₀ (by omega : t ≠ 0)
    have heq : 3 * u = t * z + 2 * v * r := by linarith
    calc
      t * 3 = (3 * u) ^ 2 + 120 * v ^ 2 := by linarith
      _ = (t * z + 2 * v * r) ^ 2 + 120 * v ^ 2 := by rw [heq]
      _ = t * (2 * v * (2 * v * w + 2 * r * z) + t * z ^ 2) := by linear_combination 4 * v ^ 2 * hw
  have h3 : t ∣ 3 * (s - r) := by
    rw [hb, add_mul, mul_right_comm (2 * v)]
    exact dvd_add (dvd_mul_of_dvd_left hdiff _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hinv : t - 3 * (t / 3) = 1 := by omega
  apply Int.modEq_iff_dvd.mpr
  rw [show s - r = t * (s - r) - 3 * (s - r) * (t / 3) by linear_combination -(s - r) * hinv]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left h3 _)

lemma hept_res (u v t : ℤ) (ht : t % 120 = 67) (h : 3 * u ^ 2 + 40 * v ^ 2 = t) :
    u % 10 = 3 ∨ u % 10 = 7 := by
  have hu : u ^ 2 % 10 = 9 := by omega
  rw [pow_two, Int.mul_emod] at hu
  have := Int.emod_nonneg u (by decide : (10 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 10)
  interval_cases u % 10 <;> omega

lemma oct_res (u v t : ℤ) (ht : t % 120 = 67) (h : 3 * u ^ 2 + 40 * v ^ 2 = t) :
    v % 3 = 1 ∨ v % 3 = 2 := by
  have hv : v ^ 2 % 3 = 1 := by omega
  rw [pow_two, Int.mul_emod] at hv
  have := Int.emod_nonneg v (by decide : (3 : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 3)
  interval_cases v % 3 <;> omega

lemma orient_u (u v t : ℤ) (ht : t % 120 = 67) (h : 3 * u ^ 2 + 40 * v ^ 2 = t) :
    ∃ k : ℤ, 3 * (10 * k - 3) ^ 2 + 40 * v ^ 2 = t := by
  rcases hept_res u v t ht h with h₁ | h₁
  · refine ⟨((-u) + 3) / 10, ?_⟩
    rw [show 10 * ((-u + 3) / 10) - 3 = -u by omega, neg_sq]
    exact h
  · refine ⟨(u + 3) / 10, ?_⟩
    rw [show 10 * ((u + 3) / 10) - 3 = u by omega]
    exact h

lemma reflected_mul (u v a b : ℤ) :
    3 * (a * u - 40 * b * v) ^ 2 + 40 * (a * v + 3 * b * u) ^ 2 =
      (a ^ 2 + 120 * b ^ 2) * (3 * u ^ 2 + 40 * v ^ 2) := by ring

/-- Choose the factor with the desired residue and make both summands in V positive or zero. -/
lemma two_angles (d t u v : ℤ) (ht : t % 120 = 67)
    (he : 3 * u ^ 2 + 40 * v ^ 2 = t)
    (hd : ∀ i : ℤ, i % 3 ≠ 0 →
      ∃ a b : ℤ, 0 < a ∧ a % 3 = i % 3 ∧ a ^ 2 + 120 * b ^ 2 = d) :
    ∃ U V : ℤ, 3 * U ^ 2 + 40 * V ^ 2 = d * t ∧ V % 3 = 2 ∧ 0 < V := by
  have hv : |v| % 3 = 1 ∨ |v| % 3 = 2 :=
    oct_res u |v| t ht (by rwa [sq_abs])
  have h0 : 0 < |v| := by have := abs_nonneg v; omega
  obtain ⟨a, b, ha, hr, hb⟩ := hd (-|v|) (by omega)
  have hm : (a * |v|)%3 = 2 := by
    rw [Int.mul_emod]
    rcases hv with h | h
    · rw [h, show a % 3 = 2 by omega]; decide
    · rw [h, show a % 3 = 1 by omega]; decide
  refine ⟨a * |u| - 40 * |b| * |v|, a * |v| + 3 * |b| * |u|, ?_, ?_, ?_⟩
  · rw [reflected_mul, sq_abs, sq_abs, sq_abs, he, hb]
  · rw [mul_assoc 3]
    omega
  · positivity

/-- The representations 121 = 11² = 1² + 120 let us choose either residue modulo 3. -/
lemma times_121 (t r : ℤ) (hpos : 0 < t) (ht : t % 120 = 67)
    (hr : t ∣ r ^ 2 + 30) :
    ∃ U V : ℤ, 3 * U ^ 2 + 40 * V ^ 2 = 121 * t ∧ 0 < V ∧ V % 3 = 2 := by
  have he : (t.toNat : ℤ) = t := Int.toNat_of_nonneg hpos.le
  obtain ⟨u, v, hq, _⟩ := raw_rep t.toNat (by rwa [he]) r (by rwa [he])
  rw [he] at hq
  have ha : ∀ i : ℤ, i % 3 ≠ 0 →
      ∃ a b : ℤ, 0 < a ∧ a % 3 = i % 3 ∧ a ^ 2 + 120 * b ^ 2 = 121 := by
    intro i hi
    by_cases h : i % 3 = 1
    · exact ⟨1, 1, by decide, by omega, by decide⟩
    · exact ⟨11, 0, by decide, by omega, by decide⟩
  obtain ⟨U, V, h₁, h₂, h₃⟩ := two_angles 121 t u v ht hq ha
  exact ⟨U, V, h₁, h₃, h₂⟩

lemma sized_rep (t r : ℤ) (ht : t % 120 = 67) (hpos : 0 < t)
    (hr : t ∣ r ^ 2 + 30) :
    ∃ p : ℤ × ℤ,
      p ∈ ((Finset.Icc (-t) t ×ˢ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ)).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + 40 * p.2 ^ 2 = t)) ∧ t ∣ 3 * p.1 - 2 * p.2 * r := by
  have he : (t.toNat : ℤ) = t := Int.toNat_of_nonneg hpos.le
  obtain ⟨u, v, huv, hd⟩ := raw_rep t.toNat (by rwa [he]) r (by rwa [he])
  rw [he] at huv hd
  have hnorm : ∃ a b : ℤ, 0 < b ∧ 3 * a ^ 2 + 40 * b ^ 2 = t ∧ t ∣ 3 * a - 2 * b * r := by
    have hv := oct_res u v t ht huv
    by_cases h : 0 < v
    · exact ⟨u, v, h, huv, hd⟩
    · refine ⟨-u, -v, by omega, by rwa [neg_sq, neg_sq], ?_⟩
      rw [show 3 * -u - 2 * -v * r = -(3 * u - 2 * v * r) by ring]
      exact dvd_neg.mpr hd
  obtain ⟨a, b, hb, hab, hq⟩ := hnorm
  refine ⟨(a, b), ?_, hq⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have h₁ : -t ≤ a := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
  have h₂ : a ≤ t := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have h₃ : b ≤ ((t.toNat / 40).sqrt : ℤ) := by
    have h₄ : b.toNat * b.toNat ≤ t.toNat / 40 := by
      have h₅ : 40 * b ^ 2 ≤ t := by nlinarith
      have h₆ : 40 * b.toNat ^ 2 ≤ t.toNat := by
        have : 40 * (b.toNat : ℤ) ^ 2 ≤ (t.toNat : ℤ) := by
          rw [he, Int.toNat_of_nonneg hb.le]
          exact h₅
        exact_mod_cast this
      rw [← sq]
      omega
    have := Nat.le_sqrt.mpr h₄
    omega
  exact ⟨⟨⟨h₁, h₂⟩, ⟨hb, h₃⟩⟩, hab⟩

/-- Map each root to a representation. Recovering the root proves injectivity. -/
lemma local_count (t : ℤ) (ht : t % 120 = 67) :
    ((Finset.Ico 0 t).filter (fun r : ℤ => t ∣ r ^ 2 + 30)).card ≤
      ((Finset.Icc (-t) t ×ˢ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ)).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + 40 * p.2 ^ 2 = t)).card := by
  let S := (Finset.Ico 0 t).filter (fun r : ℤ => t ∣ r ^ 2 + 30)
  let F := (Finset.Icc (-t) t ×ˢ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ)).filter
    (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + 40 * p.2 ^ 2 = t)
  have h : ∀ r : S, ∃ p : F, t ∣ 3 * p.val.1 - 2 * p.val.2 * r.val := by
    intro r
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp r.property
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hi
    obtain ⟨p, hp, hq⟩ := sized_rep t r ht (by omega) hr
    exact ⟨⟨p, hp⟩, hq⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro r s heq
  obtain ⟨hi, hr⟩ := Finset.mem_filter.mp r.property
  have hj := (Finset.mem_filter.mp s.property).1
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hc, hd⟩ := Finset.mem_Ico.mp hj
  have he := (Finset.mem_filter.mp (f r).property).2
  have hs := hf s
  rw [← heq] at hs
  have hm := root_determined ht hr he (hf r) hs
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt ha hb, Int.emod_eq_of_lt hc hd] at hm
  exact Subtype.ext hm

lemma jump_nonneg (z : ℤ) :
    0 ≤ (z.toNat.sqrt : ℤ) - (z - 1).toNat.sqrt := by
  have := Nat.sqrt_le_sqrt (show (z - 1).toNat ≤ z.toNat by omega)
  omega

lemma jump_pos {z : ℤ} (h : 0 < (z.toNat.sqrt : ℤ) - (z - 1).toNat.sqrt) :
    (z.toNat.sqrt : ℤ) ^ 2 = z := by
  have h₁ : (z - 1).toNat.sqrt < z.toNat.sqrt := by omega
  have h₂ := Nat.sqrt_lt.mp h₁
  rw [← sq] at h₂
  have h₃ := Nat.sqrt_le' z.toNat
  have h₄ : z.toNat.sqrt ^ 2 = z.toNat := by omega
  rw [← Nat.cast_pow, h₄]
  omega

lemma jump_square (u : ℤ) (hu : u ≠ 0) :
    0 < ((u ^ 2).toNat.sqrt : ℤ) - (u ^ 2 - 1).toNat.sqrt := by
  have ht := sq_pos_of_ne_zero hu
  have hu' : (u ^ 2).toNat = u.natAbs * u.natAbs := by
    have h : ((u ^ 2).toNat : ℤ) = (u.natAbs : ℤ) * u.natAbs := by
      rw [Int.toNat_of_nonneg ht.le, Int.natCast_natAbs, ← sq, sq_abs]
    exact_mod_cast h
  have h : (u ^ 2 - 1).toNat.sqrt < u.natAbs := Nat.sqrt_lt.mpr (by omega)
  rw [hu', Nat.sqrt_eq]
  omega

/-- Without the required sign, the two possible values of u are charged to a positive jump. -/
lemma row_bound (t v : ℤ) (ht : t % 120 = 67) (hv : 0 < v)
    (h : ∀ u v : ℤ, 3 * u ^ 2 + 40 * v ^ 2 = t → 0 < v → v % 3 ≠ 2) :
    (∑ u ∈ Finset.Icc (-t) t, if 3 * u ^ 2 + 40 * v ^ 2 = t then (1 : ℤ) else 0) ≤
      (if v % 3 = 1 then (2 : ℤ) else -2) *
        ((((3 * t - 120 * v ^ 2).toNat.sqrt) : ℤ) - (3 * t - 120 * v ^ 2 - 1).toNat.sqrt) := by
  let z := 3 * t - 120 * v ^ 2
  let m : ℤ := z.toNat.sqrt
  let j : ℤ := m - (z - 1).toNat.sqrt
  change _ ≤ _ * j
  let S := (Finset.Icc (-t) t).filter (fun u : ℤ => 3 * u ^ 2 + 40 * v ^ 2 = t)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℤ) ≤ _
  have hj : 0 ≤ j := jump_nonneg z
  by_cases h0 : 0 < j
  · have hz : m ^ 2 = z := jump_pos h0
    have hd : (3 : ℤ) ∣ m ^ 2 := by unfold z at hz; omega
    have hm : (3 : ℤ) ∣ m := (by decide : Prime (3 : ℤ)).dvd_of_dvd_pow hd
    obtain ⟨a, ha⟩ := hm
    have he : 3 * a ^ 2 + 40 * v ^ 2 = t := by
      unfold z at hz
      rw [ha] at hz
      linarith
    have hv' := (oct_res a v t ht he).resolve_right (h a v he hv)
    have hs : S ⊆ {a, -a} := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hs' : u ^ 2 = a ^ 2 := by linarith
      simpa only [Finset.mem_insert, Finset.mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hs'
    have hc : S.card ≤ 2 := (Finset.card_le_card hs).trans (by
      simpa using (Finset.card_insert_le a ({-a} : Finset ℤ)))
    rw [if_pos hv']
    omega
  · have hs : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      have he := (Finset.mem_filter.mp hu).2
      have hm := hept_res u v t ht he
      have hu' : 3 * u ≠ 0 := by omega
      have hz : z = (3 * u) ^ 2 := by unfold z; linarith
      apply h0
      dsimp [j, m]
      rw [hz]
      exact jump_square _ hu'
    rw [hs, Finset.card_empty, show j = 0 by omega, mul_zero]
    simp

/-- Sum the row bound over v and use the injection of roots. -/
lemma obstruction (t : ℤ) (ht : t % 120 = 67)
    (h : ∀ u v : ℤ, 3 * u ^ 2 + 40 * v ^ 2 = t → 0 < v → v % 3 ≠ 2) :
    (((Finset.Ico 0 t).filter (fun r : ℤ => t ∣ r ^ 2 + 30)).card : ℤ) ≤
      ∑ v ∈ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ),
        (if v % 3 = 1 then (2 : ℤ) else -2) *
          (((3 * t - 120 * v ^ 2).toNat.sqrt : ℤ) - (3 * t - 120 * v ^ 2 - 1).toNat.sqrt) := by
  apply le_trans (Int.ofNat_le.mpr (local_count t ht))
  let F := Finset.Icc (-t) t ×ˢ Finset.Icc 1 ((t.toNat / 40).sqrt : ℤ)
  have hc : ((F.filter (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + 40 * p.2 ^ 2 = t)).card : ℤ) =
      ∑ p ∈ F, if 3 * p.1 ^ 2 + 40 * p.2 ^ 2 = t then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hc]
  unfold F
  rw [Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v hv
  exact row_bound t v ht (Finset.mem_Icc.mp hv).1 h

/-- Comparing the two estimates forces a pair with the desired octagonal residue. -/
lemma signs_of_gap (T : ℕ → ℤ) (n : ℕ) (hm : ∀ i, T i % 120 = 67)
    (hl : (n : ℤ) ^ 4 ≤ (∑ y ∈ Finset.range (n + 1),
      (((Finset.Ico 0 (T y)).filter (fun r : ℤ => T y ∣ r ^ 2 + 30)).card : ℤ)) ^ 9)
    (hd : (∑ y ∈ Finset.range (n + 1),
      ∑ v ∈ Finset.Icc 1 (((T y).toNat / 40).sqrt : ℤ),
        (if v % 3 = 1 then (2 : ℤ) else -2) *
          (((3 * T y - 120 * v ^ 2).toNat.sqrt : ℤ) - (3 * T y - 120 * v ^ 2 - 1).toNat.sqrt)) ^ 9 <
      (n : ℤ) ^ 4) :
    ∃ y : ℕ, ∃ u v : ℤ, 3 * u ^ 2 + 40 * v ^ 2 = T y ∧ 0 < v ∧ v % 3 = 2 := by
  by_contra! h
  apply (not_le.mpr hd)
  refine hl.trans (pow_le_pow_left₀ (by positivity) ?_ 9)
  apply Finset.sum_le_sum
  intro i _
  apply obstruction (T i) (hm i)
  intro u v he hv
  exact h i u v he hv

lemma to_sequence (n y : ℕ) (u v : ℤ)
    (he : 3 * u ^ 2 + 40 * v ^ 2 = 120 * ((n : ℤ) - Nat.polygonalNumber 9 y) + 67)
    (hv : 0 < v) (hr : v % 3 = 2) : 0 < OeisA255916.a n := by
  obtain ⟨k, hk⟩ := orient_u u v _ (by omega) he
  let x := ((v + 1) / 3).toNat
  have hx : v = 3 * (x : ℤ) - 1 := by dsimp [x]; omega
  rw [hx] at hk
  apply of_formula n y k x
  linarith

/-- Individual witnesses at the exceptions to the local estimate. -/
lemma low_cases (n : ℕ)
    (h : n ∈ ([468, 500, 521, 559, 583, 592, 726, 844, 887, 961,
          1060, 1207, 1338, 1456, 1507, 1768, 1830, 2429, 2780, 2809, 2860,
          2975, 2997, 3036, 3097, 3526, 4041, 4254, 7942, 11334, 30401] : List ℕ)) :
    0 < OeisA255916.a n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_formula 468 0 (13) 5 (by decide)
  · exact of_formula 500 1 (13) 6 (by decide)
  · exact of_formula 521 1 (7) 12 (by decide)
  · exact of_formula 559 4 (-8) 11 (by decide)
  · exact of_formula 583 5 (-3) 13 (by decide)
  · exact of_formula 592 6 (0) 13 (by decide)
  · exact of_formula 726 0 (6) 15 (by decide)
  · exact of_formula 844 0 (-17) 6 (by decide)
  · exact of_formula 887 4 (16) 9 (by decide)
  · exact of_formula 961 2 (-19) 3 (by decide)
  · exact of_formula 1060 2 (-20) 3 (by decide)
  · exact of_formula 1207 1 (-20) 8 (by decide)
  · exact of_formula 1338 3 (-12) 18 (by decide)
  · exact of_formula 1456 2 (-14) 18 (by decide)
  · exact of_formula 1507 0 (-6) 22 (by decide)
  · exact of_formula 1768 5 (-2) 24 (by decide)
  · exact of_formula 1830 1 (-1) 25 (by decide)
  · exact of_formula 2429 0 (-7) 28 (by decide)
  · exact of_formula 2780 0 (-33) 2 (by decide)
  · exact of_formula 2809 10 (26) 17 (by decide)
  · exact of_formula 2860 0 (34) 3 (by decide)
  · exact of_formula 2975 7 (0) 31 (by decide)
  · exact of_formula 2997 0 (-33) 9 (by decide)
  · exact of_formula 3036 1 (-3) 32 (by decide)
  · exact of_formula 3097 9 (15) 28 (by decide)
  · exact of_formula 3526 10 (0) 33 (by decide)
  · exact of_formula 4041 1 (2) 37 (by decide)
  · exact of_formula 4254 3 (-36) 18 (by decide)
  · exact of_formula 7942 0 (-18) 49 (by decide)
  · exact of_formula 11334 1 (-23) 58 (by decide)
  · exact of_formula 30401 0 (103) 37 (by decide)

/-- Individual witnesses at the exceptions to the signed estimate. -/
lemma high_cases (n : ℕ)
    (h : n ∈ ([456, 534, 714, 799, 929, 1197, 1753, 2458, 6488] : List ℕ)) :
    0 < OeisA255916.a n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_formula 456 6 (-1) 11 (by decide)
  · exact of_formula 534 0 (14) 5 (by decide)
  · exact of_formula 714 2 (17) 2 (by decide)
  · exact of_formula 799 7 (14) 8 (by decide)
  · exact of_formula 929 15 (-4) 7 (by decide)
  · exact of_formula 1197 3 (-2) 20 (by decide)
  · exact of_formula 1753 3 (-26) 0 (by decide)
  · exact of_formula 2458 0 (22) 21 (by decide)
  · exact of_formula 6488 0 (-38) 31 (by decide)

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hl : n ∈ ([468, 500, 521, 559, 583, 592, 726, 844, 887, 961,
          1060, 1207, 1338, 1456, 1507, 1768, 1830, 2429, 2780, 2809, 2860,
          2975, 2997, 3036, 3097, 3526, 4041, 4254, 7942, 11334, 30401] : List ℕ)
  · exact low_cases n hl
  by_cases hd : n ∈ ([456, 534, 714, 799, 929, 1197, 1753, 2458, 6488] : List ℕ)
  · exact high_cases n hd
  let T := fun y : ℕ => 120 * ((n : ℤ) - Nat.polygonalNumber 9 y) + 67
  have ht : ∀ y, T y % 120 = 67 := by intro y; dsimp [T]; omega
  by_cases hs : ∀ (y : ℕ) (q r : ℤ), 0 < q → T y = 121 * q → ¬ q ∣ r ^ 2 + 30
  · obtain ⟨y, u, v, he, hv, hr⟩ := signs_of_gap T n ht (h₁ n hn hl) (h₂ n hn hd hs)
    exact to_sequence n y u v he hv hr
  · push Not at hs
    obtain ⟨y, q, r, hq, he, hroot⟩ := hs
    have hres : q % 120 = 67 := by have := ht y; omega
    obtain ⟨u, v, huv, hv, hr⟩ := times_121 q r hq hres hroot
    exact to_sequence n y u v (huv.trans he.symm) hv hr

end OMA.R_OeisA255916_conjecture_1_R2_H2_R1_H2_R1
