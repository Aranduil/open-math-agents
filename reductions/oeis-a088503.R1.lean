import OMAStatements.S_oeis_a088503

-- Reduction oeis-a088503.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A088503

/-!
Write k = 2n+1, so (k²+3)/4 = F(n) = n²+n+1. For a cutoff D,
take Y divisible by D! and put X=Y^9. In [X,2X) the short part of
the Möbius formula for Λ(F(n)) is exactly X times a sum of local
root densities. The other part involves divisors above D.

The two estimates below are hypotheses. The complete-period identity
and a bound of 800 Y^8 for the weight of proper powers are unconditional.
-/

namespace OMA.R_oeis_a088503_R1

open Finset ArithmeticFunction
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/proofs/Erdos145.erdos_145.R2.H1.lean#L703-L714 (via LTS Wiki)
theorem sum_range_mul_periodic
    (f : ℕ → ℕ) (P : ℕ) (hf : Function.Periodic f P) (q : ℕ) :
    ∑ n ∈ Finset.range (q * P), f n =
      q * ∑ n ∈ Finset.range P, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simpa [Nat.add_comm, Nat.mul_comm] using (hf.nat_mul q n)

/-- A local estimate involving only the roots of the quadratic modulo d ≤ D. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ D ≥ K,
    (∑ d ∈ Icc 1 D, ((moebius d : ℝ) * Real.log d) *
      (((∑ r ∈ range d, if d ∣ r ^ 2 + r + 1 then 1 else 0 : ℕ) : ℝ) / d)) < -1

/-- Cancellation in the complementary divisor sum on arbitrarily late complete blocks. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ D ≥ K, ∃ Y ≥ D, D.factorial ∣ Y ∧
    (∑ n ∈ Ico (Y ^ 9) (2 * Y ^ 9),
      ∑ d ∈ (n ^ 2 + n + 1).divisors.filter (fun d => D < d),
        (moebius d : ℝ) * Real.log d) ≤ ((Y : ℝ) ^ 9) / 2

lemma recover_input (n : ℕ) (hn : 0 < n) : Nat.sqrt (n ^ 2 + n + 1) = n := by
  rw [Nat.add_assoc]
  exact Nat.sqrt_add_eq' n (by omega)

lemma no_square (n q : ℕ) (hn : 0 < n) : n ^ 2 + n + 1 ≠ q ^ 2 := by
  intro he
  have h := congrArg Nat.sqrt he
  rw [recover_input n hn, Nat.sqrt_eq'] at h
  subst q
  omega

lemma periods (d X : ℕ) (hd : 0 < d) (hdiv : d ∣ X) :
    ((∑ n ∈ Ico X (2 * X), if d ∣ n ^ 2 + n + 1 then 1 else 0 : ℕ) : ℝ) =
    (X : ℝ) * (((∑ r ∈ range d, if d ∣ r ^ 2 + r + 1 then 1 else 0 : ℕ) : ℝ) / d) := by
  let f (n : ℕ) : ℕ := if d ∣ n ^ 2 + n + 1 then 1 else 0
  have hp : Function.Periodic f d := by
    intro n
    unfold f
    rw [show (n+d)^2 + (n+d) + 1 = (n^2+n+1) + d*(2*n+d+1) by ring]
    have hdvd : d ∣ (n^2+n+1) + d*(2*n+d+1) ↔ d ∣ n^2+n+1 :=
      (Nat.dvd_add_iff_left (dvd_mul_right d (2*n+d+1))).symm
    by_cases h : d ∣ n^2+n+1
    · rw [if_pos (hdvd.mpr h), if_pos h]
    · rw [if_neg (mt hdvd.mp h), if_neg h]
  obtain ⟨q,hq⟩ := hdiv
  have hx : X = q*d := by rw [hq, Nat.mul_comm]
  have h2 : 2*X = (2*q)*d := by rw [hx, mul_assoc]
  have ha := sum_range_add_sum_Ico f (by omega : X ≤ 2*X)
  have hfirst : ∑ n ∈ range X, f n = q * ∑ n ∈ range d, f n := by
    rw [hx, sum_range_mul_periodic f d hp]
  have hboth : ∑ n ∈ range (2*X), f n = 2*q * ∑ n ∈ range d, f n := by
    rw [h2, sum_range_mul_periodic f d hp]
  rw [hfirst, hboth, mul_assoc] at ha
  have he : ∑ n ∈ Ico X (2*X), f n = q * ∑ n ∈ range d, f n := by omega
  change ((∑ n ∈ Ico X (2*X), f n : ℕ) : ℝ) =
    (X : ℝ) * (((∑ n ∈ range d, f n : ℕ) : ℝ) / d)
  rw [he, hx, Nat.cast_mul, Nat.cast_mul]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  field_simp

lemma divisor_split (m D : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ Icc 1 D, ((moebius d : ℝ) * Real.log d) *
      ((if d ∣ m then 1 else 0 : ℕ) : ℝ)) +
    (∑ d ∈ m.divisors.filter (fun d => D < d), (moebius d : ℝ) * Real.log d) =
      -vonMangoldt m := by
  have hs : m.divisors.filter (fun d => d ≤ D) = (Icc 1 D).filter (fun d => d ∣ m) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),hle⟩,hd⟩
    · exact fun h => ⟨⟨h.2, hm⟩, h.1.2⟩
  have he := sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ D)
    (fun d => (moebius d : ℝ) * Real.log d)
  simp only [not_le, hs] at he
  rw [← sum_moebius_mul_log_eq]
  simp only [log_apply]
  rw [← he]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  split <;> simp

lemma block_identity (D X : ℕ) (hdiv : D.factorial ∣ X) :
    (X : ℝ) * (∑ d ∈ Icc 1 D, ((moebius d : ℝ) * Real.log d) *
      (((∑ r ∈ range d, if d ∣ r ^ 2 + r + 1 then 1 else 0 : ℕ) : ℝ) / d)) +
    (∑ n ∈ Ico X (2 * X),
      ∑ d ∈ (n ^ 2 + n + 1).divisors.filter (fun d => D < d),
        (moebius d : ℝ) * Real.log d) =
    -(∑ n ∈ Ico X (2 * X), vonMangoldt (n ^ 2 + n + 1)) := by
  have h := sum_congr (s₁ := Ico X (2 * X)) rfl
    (fun n _ => divisor_split (n ^ 2 + n + 1) D (by omega))
  rw [sum_add_distrib, sum_neg_distrib, sum_comm] at h
  rw [← h]
  apply congrArg (fun a => a + _)
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,hD⟩ := mem_Icc.mp hd
  have hdX := (Nat.dvd_factorial hp hD).trans hdiv
  rw [← mul_sum, ← Nat.cast_sum, periods d X hp hdX]
  ring

lemma poly_bounds (n Y : ℕ) (hy : 1 ≤ Y) (hn : n < 2 * Y ^ 9) :
    n ^ 2 + n + 1 < (2 * Y ^ 6) ^ 3 ∧ n ^ 2 + n + 1 < 2 ^ (20 * Y) := by
  have h1 : n ^ 2 + n + 1 ≤ 4 * Y ^ 18 := by
    have hu := Nat.pow_le_pow_left (show n + 1 ≤ 2 * Y ^ 9 from hn) 2
    rw [mul_pow, ← pow_mul] at hu
    norm_num at hu
    nlinarith
  constructor
  · rw [mul_pow, ← pow_mul]
    norm_num
    have : 0 < Y ^ 18 := by positivity
    omega
  · have hY : Y < 2 ^ Y := Nat.lt_pow_self (by decide)
    have hpow : Y ^ 18 < (2 ^ Y) ^ 18 := Nat.pow_lt_pow_left hY (by decide)
    calc
      _ ≤ _ := h1
      _ < 4 * (2 ^ Y) ^ 18 := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = 2 ^ (2 + Y * 18) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma power_count (Y : ℕ) (hy : 1 ≤ Y) (T : Finset ℕ)
    (ht : ∀ n ∈ T, (0 < n ∧ n < 2 * Y ^ 9) ∧
      IsPrimePow (n ^ 2 + n + 1) ∧ ¬(n ^ 2 + n + 1).Prime) :
    #T ≤ 2 * Y ^ 6 * (20 * Y) := by
  let E := range (2 * Y ^ 6) ×ˢ range (20 * Y)
  have hs : T ⊆ E.image (fun a => Nat.sqrt (a.1 ^ a.2)) := by
    intro n hn
    obtain ⟨⟨hpos,hlt⟩,hpp,hc⟩ := ht n hn
    obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff _).mp hpp
    have he3 : 3 ≤ e := by
      by_contra! h
      rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
      · rw [pow_one] at heq
        exact hc (heq ▸ hp)
      · exact no_square n p hpos heq.symm
    obtain ⟨hcube,hexp⟩ := poly_bounds n Y hy hlt
    have hb : p < 2 * Y ^ 6 := by
      by_contra! h
      exact hcube.not_ge ((Nat.pow_le_pow_left h 3).trans
        ((Nat.pow_le_pow_right hp.pos he3).trans_eq heq))
    have hu : e < 20 * Y := by
      by_contra! h
      exact hexp.not_ge ((Nat.pow_le_pow_left hp.two_le (20*Y)).trans
        ((Nat.pow_le_pow_right hp.pos h).trans_eq heq))
    refine mem_image.mpr ⟨(p,e), mem_product.mpr ⟨mem_range.mpr hb, mem_range.mpr hu⟩, ?_⟩
    change Nat.sqrt (p ^ e) = n
    rw [heq, recover_input n hpos]
  exact (card_le_card hs).trans (card_image_le.trans (by simp [E]))

lemma no_primes_bound (Y : ℕ) (hy : 1 ≤ Y)
    (hc : ∀ n ∈ Ico (Y ^ 9) (2 * Y ^ 9), ¬ (n ^ 2 + n + 1).Prime) :
    (∑ n ∈ Ico (Y ^ 9) (2 * Y ^ 9), vonMangoldt (n ^ 2 + n + 1)) ≤ 800 * (Y : ℝ) ^ 8 := by
  let I := Ico (Y ^ 9) (2 * Y ^ 9)
  let T := I.filter fun n => IsPrimePow (n ^ 2 + n + 1)
  have hT : #T ≤ 2 * Y ^ 6 * (20 * Y) := by
    apply power_count Y hy
    intro n hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact ⟨⟨lt_of_lt_of_le (by positivity) hl,hu⟩, hp, hc n hi⟩
  have ht : (#T : ℝ) ≤ 2 * (Y : ℝ) ^ 6 * (20 * Y) := by exact_mod_cast hT
  calc
    _ = ∑ n ∈ T, vonMangoldt (n ^ 2 + n + 1) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnt
      exact vonMangoldt_eq_zero_iff.mpr fun h => hnt (mem_filter.mpr ⟨hn,h⟩)
    _ ≤ ∑ _n ∈ T, 20 * (Y : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hu := (poly_bounds n Y hy (mem_Ico.mp (mem_filter.mp hn).1).2).2
      apply vonMangoldt_le_log.trans
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      calc
        _ ≤ Real.log ((2 : ℝ) ^ (20 * Y)) := Real.log_le_log (by positivity)
          (by exact_mod_cast hu.le)
        _ = (20 * (Y : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
    _ = (#T : ℝ) * (20 * Y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (Y : ℝ) ^ 6 * (20 * Y) * (20 * Y) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 800 * (Y : ℝ) ^ 8 := by ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088503.main := by
  rintro ⟨K, local_bound⟩ tail
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨D,hD,Y,hy,hdiv,ht⟩ := tail (max K (max N 1601))
  have hp : 0 < Y := by omega
  have hs := local_bound D (by omega)
  have he := block_identity D (Y ^ 9) (hdiv.trans (dvd_pow_self _ (by decide)))
  rw [Nat.cast_pow] at he
  have hshort := mul_lt_mul_of_pos_left hs (by positivity : (0:ℝ) < (Y:ℝ)^9)
  have hex : ∃ n ∈ Ico (Y ^ 9) (2 * Y ^ 9), (n ^ 2 + n + 1).Prime := by
    by_contra! hc
    have hw := no_primes_bound Y hp hc
    have hlarge : (1600 : ℝ) < Y := by exact_mod_cast (show 1600 < Y by omega)
    have hdom := mul_lt_mul_of_pos_right hlarge (by positivity : (0:ℝ) < (Y:ℝ)^8)
    linarith only [ht, he, hw, hshort, hdom]
  obtain ⟨n,hn,hpr⟩ := hex
  have hnY := (Nat.le_self_pow (by decide) Y).trans (mem_Ico.mp hn).1
  exact ⟨2*n+1, ⟨n^2+n+1, hpr, by ring⟩, by omega⟩

end OMA.R_oeis_a088503_R1
