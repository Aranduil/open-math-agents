import OMAReductions.R_oeis_a196660_R1_H2_R1

-- Reduction oeis-a196660.R1.H2.R1.H2.R2 of step oeis-a196660.R1.H2.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a196660_R1_H2_R1_H2_R2

/-!
Source: https://oeis.org/A196660. Write S and T for the von Mangoldt sums
over n < x < n² in the classes -1 and +1 modulo n, respectively.
In S, x = n-1 is excluded, as required by the positive-index convention.

The two open estimates concern the symmetric mass and the signed bias.
They would imply S ≥ n/2. The rest is unconditional: proper prime powers
in S have total weight < n/2, with an explicit power saving.
For each base at most one exponent fits.
Exponents ≥ 3 are handled together by Chebyshev's theta bound. For squares
we inject the roots of -1 in the standard interval into the divisors of n.
-/

open Finset
open scoped ArithmeticFunction.vonMangoldt

/-- Lower bound for the total of the two residue classes. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n →
    let S := ∑ x ∈ Ioo n (n^2) with n ∣ x+1, Λ x
    let T := ∑ x ∈ Ioo n (n^2) with n ∣ x-1, Λ x
    3 * (n : ℝ)^2 ≤ 2 * (n.totient : ℝ) * (T + S)

/-- One-sided bound for the bias in favour of the positive class. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n →
    let S := ∑ x ∈ Ioo n (n^2) with n ∣ x+1, Λ x
    let T := ∑ x ∈ Ioo n (n^2) with n ∣ x-1, Λ x
    2 * (n.totient : ℝ) * (T - S) ≤ (n : ℝ)^2

/-- Two powers with the same base in the negative class would have
ratio congruent to one. The window is too short for a ratio above one. -/
lemma pow_unique {n p e f : ℕ} (hp : p.Prime) (h₁ : n < p^e)
    (h₂ : p^f < n^2) (a : n ∣ p^e + 1) (b : n ∣ p^f + 1) (hef : e ≤ f) :
    e = f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hef
  by_contra h
  have hk : 0 < k := by omega
  have hk' : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  rw [pow_add] at b h₂
  have hd := Nat.dvd_sub (dvd_mul_of_dvd_left a (p^k)) b
  rw [add_mul, one_mul, Nat.add_sub_add_left] at hd
  have := Nat.le_of_dvd (by omega : 0 < p^k-1) hd
  exact h₂.not_ge (by rw [sq]; exact Nat.mul_le_mul h₁.le (by omega))

lemma no_four {r : ℕ} : ¬ 4 ∣ r^2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have h := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases r % 4 <;> decide

/-- Split n at the gcd of n and the sum of two roots. The complementary
factor divides their difference, and the two factors are coprime. -/
lemma split_root {n r s : ℕ} (hn : 0 < n) (hr : n ∣ r^2+1) (hs : n ∣ s^2+1)
    (hrs : r ≤ s) :
    let d := Nat.gcd n (s+r)
    n/d ∣ s-r ∧ Nat.Coprime d (n/d) := by
  let d := Nat.gcd n (s+r)
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have ds : d ∣ s+r := Nat.gcd_dvd_right _ _
  have dp := Nat.pos_of_dvd_of_pos dn hn
  have hprod : n ∣ (s-r)*(s+r) := by
    have h := Nat.dvd_sub hs hr
    rw [Nat.add_sub_add_right] at h
    rw [show (s-r)*(s+r) = s^2-r^2 by
      have hh : (s-r)*(s+r) + r^2 = s^2 := by
        have ht := congrArg (fun t : ℕ => t*(s+r)) (Nat.sub_add_cancel hrs)
        nlinarith [ht]
      omega]
    exact h
  have he : n/d ∣ s-r := by
    apply (Nat.coprime_div_gcd_div_gcd dp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right dp
    rw [Nat.div_mul_cancel dn, mul_assoc, Nat.div_mul_cancel ds]
    exact hprod
  refine ⟨he, Nat.coprime_of_dvd ?_⟩
  intro p hp hpd hpe
  have h2r : p ∣ 2*r := by
    have h := Nat.dvd_sub (dvd_trans hpd ds) (dvd_trans hpe he)
    rwa [show s+r-(s-r) = 2*r by omega] at h
  have pn := dvd_trans hpd dn
  have pr : ¬p ∣ r := by
    intro h
    have v := Nat.dvd_sub (dvd_trans pn hr) (dvd_pow h (by decide : 2 ≠ 0))
    rw [Nat.add_sub_cancel_left] at v
    exact hp.not_dvd_one v
  have pt := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((hp.dvd_mul.mp h2r).resolve_right pr)
  subst p
  have h4 : 4 ∣ n := by
    have h := mul_dvd_mul hpd hpe
    rw [Nat.mul_div_cancel' dn] at h
    exact h
  exact no_four (dvd_trans h4 hr)

/-- Fixing the least root r, send s to gcd(n,s+r). Equal divisors force
equal residues modulo both complementary coprime factors. -/
lemma root_card {n : ℕ} (hn : 0 < n) :
    ((range n).filter fun s => n ∣ s^2+1).card ≤ n.divisors.card := by
  let R := (range n).filter fun s => n ∣ s^2+1
  change R.card ≤ _
  by_cases h : R.Nonempty
  · let r := R.min' h
    have hr := mem_filter.mp (show r ∈ R from min'_mem R h)
    have unique (s t : ℕ) (hs : s ∈ R) (ht : t ∈ R) (hst : s ≤ t)
        (eq : n.gcd (s+r) = n.gcd (t+r)) : s = t := by
      let d := n.gcd (s+r)
      have rs : r ≤ s := min'_le R s hs
      have rt := rs.trans hst
      obtain ⟨es, cp⟩ := split_root hn hr.2 (mem_filter.mp hs).2 rs
      have et : n/d ∣ t-r := by
        unfold d
        rw [eq]
        exact (split_root hn hr.2 (mem_filter.mp ht).2 rt).1
      have dt : d ∣ t+r := by
        unfold d
        rw [eq]
        exact Nat.gcd_dvd_right _ _
      have left : d ∣ t-s := by
        simpa only [Nat.add_sub_add_right] using Nat.dvd_sub dt
          (show d ∣ s+r from Nat.gcd_dvd_right _ _)
      have right : n/d ∣ t-s := by
        have hd := Nat.dvd_sub et es
        rwa [show t-r-(s-r) = t-s by omega] at hd
      have hd : n ∣ t-s := by
        have dvd := cp.mul_dvd_of_dvd_of_dvd left right
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at dvd
        exact dvd
      have lt := mem_range.mp (mem_filter.mp ht).1
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    apply card_le_card_of_injOn (fun s => n.gcd (s+r))
    · intro s _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn.ne'⟩
    · intro s hs t ht eq
      rcases le_total s t with hst | hts
      · exact unique s t hs ht hst eq
      · exact (unique t s ht hs hts eq.symm).symm
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0536c3e79227dd0a739005fe0486adfe6c912dd8/proofs/erdos-1151.lean#L1135-L1166 (via LTS Wiki)
private lemma card_divisors_le_two_mul_sqrt (D : ℕ) :
    (D.divisors.card : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
  by_cases hD : D = 0
  · subst hD; simp
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  set s := Nat.sqrt D
  have hsub : D.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun d => D / d) := by
    intro d hd
    have hmem := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hmem.1 hDpos
    by_cases hds : d ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hds⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨D / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.div_div_self hmem.1 hD⟩
      · exact Nat.div_pos (Nat.le_of_dvd hDpos hmem.1) hdpos
      · have hmul : d * (D / d) = D := Nat.mul_div_cancel' hmem.1
        have hs1 : s + 1 ≤ d := by omega
        have hsq : D < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D
        have : (D / d) < s + 1 := by nlinarith
        omega
  have hcard : D.divisors.card ≤ 2 * s := by
    calc D.divisors.card
        ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun d => D / d)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun d => D / d)).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * s := by simp [Nat.card_Icc]; omega
  have hs_le : (s : ℝ) ≤ Real.sqrt (D : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le D
  have hcardR : (D.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  linarith

/-- In a fixed window, different prime powers give different prime bases. -/
lemma base_inj {n : ℕ} :
    Set.InjOn Nat.minFac ↑((Ioo n (n^2)).filter fun x => n ∣ x+1 ∧ IsPrimePow x) := by
  intro x hx y hy eq
  obtain ⟨ax, dx, px⟩ := mem_filter.mp hx
  obtain ⟨ay, dy, py⟩ := mem_filter.mp hy
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff x).mp px
  obtain ⟨q,f,hq,hf,rfl⟩ := (isPrimePow_nat_iff y).mp py
  rw [hp.pow_minFac he.ne', hq.pow_minFac hf.ne'] at eq
  subst q
  obtain ⟨lo,hi⟩ := mem_Ioo.mp ax
  obtain ⟨lo',hi'⟩ := mem_Ioo.mp ay
  rcases le_total e f with h|h
  · rw [pow_unique hp lo hi' dx dy h]
  · rw [pow_unique hp lo' hi dy dx h]

/-- Bound the proper-power part for any integer cutoff L with (L+1)^3 ≥ n².
The theta term counts each small base once, irrespective of its exponent. -/
lemma proper_mass_le {n L : ℕ} (hn : 2 ≤ n) (hL : n^2 ≤ (L+1)^3) :
    (∑ x ∈ Ioo n (n^2) with n ∣ x+1 ∧ ¬x.Prime, Λ x) ≤
      Chebyshev.theta L + 2 * Real.sqrt n * Real.log n := by
  classical
  let W := (Ioo n (n^2)).filter fun x => n ∣ x+1 ∧ ¬x.Prime
  let B := W.filter IsPrimePow
  let R := (range n).filter fun s => n ∣ s^2+1
  let f := fun p : ℕ => Real.log p
  have incl : B.image Nat.minFac ⊆ L.primesLE ∪ R := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hw, hpow⟩ := mem_filter.mp hx
    obtain ⟨hi, hd, hnp⟩ := mem_filter.mp hw
    obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff x).mp hpow
    rw [hq.pow_minFac hk.ne']
    have lt := (mem_Ioo.mp hi).2
    have ne : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hq)
    apply mem_union.mpr
    by_cases sq : k = 2
    · subst k
      have l : q < n := by
        by_contra! h
        exact lt.not_ge (Nat.pow_le_pow_left h 2)
      exact Or.inr (mem_filter.mpr ⟨mem_range.mpr l, hd⟩)
    · left
      refine Nat.mem_primesLE.mpr ⟨?_, hq⟩
      by_contra! h
      exact lt.not_ge (hL.trans ((Nat.pow_le_pow_left h 3).trans
        (Nat.pow_le_pow_right hq.pos (by omega : 3 ≤ k))))
  have inj : Set.InjOn Nat.minFac ↑B := by
    apply (base_inj (n := n)).mono
    intro x hx
    obtain ⟨hw, hpow⟩ := mem_filter.mp hx
    obtain ⟨hi, hd, _⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hi,hd,hpow⟩
  have small : (∑ p ∈ L.primesLE, f p) = Chebyshev.theta L :=
    (Chebyshev.theta_eq_sum_primesLE_log L).symm
  have sqmass : (∑ p ∈ R, f p) ≤ 2 * Real.sqrt n * Real.log n := by
    have count : (R.card : ℝ) ≤ 2 * Real.sqrt n := by
      have hc := root_card (n := n) (by omega)
      exact (Nat.cast_le.mpr hc).trans (card_divisors_le_two_mul_sqrt n)
    calc
      _ ≤ ∑ _p ∈ R, Real.log n := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, hd⟩ := mem_filter.mp hp
        have pos : 0 < p := by
          by_contra! h
          rw [show p = 0 by omega] at hd
          norm_num at hd
          omega
        exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast (mem_range.mp hr).le)
      _ = (R.card : ℝ) * Real.log n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count (Real.log_natCast_nonneg n)
  have nn (p : ℕ) : 0 ≤ f p := Real.log_natCast_nonneg p
  change (∑ x ∈ W, Λ x) ≤ _
  calc
    _ = ∑ x ∈ B, Λ x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx h
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        (fun hpow => h (mem_filter.mpr ⟨hx,hpow⟩))
    _ = ∑ p ∈ B.image Nat.minFac, f p := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro x hx
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (mem_filter.mp hx).2]
    _ ≤ ∑ p ∈ L.primesLE ∪ R, f p :=
      sum_le_sum_of_subset_of_nonneg incl (fun p _ _ => nn p)
    _ ≤ (∑ p ∈ L.primesLE, f p) + ∑ p ∈ R, f p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun p _ => nn p))
    _ ≤ _ := add_le_add small.le sqmass

/-- The tangent at 8/3 gives a simple strict bound valid for all u > 0. -/
lemma log_linear {u : ℝ} (hu : 0 < u) : Real.log u < 3*u/8 := by
  have h : Real.log (8/3) < 1 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 8/3)).mpr
    linarith [Real.exp_one_gt_d9]
  have v := Real.log_le_sub_one_of_pos (show 0 < u/(8/3) by positivity)
  rw [Real.log_div hu.ne' (by norm_num)] at v
  linarith

lemma scaled_root_mass {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : c^3 ≤ x) :
    c * (2 * Real.sqrt x * Real.log x) < 9*x/2 := by
  let s := Real.sqrt x
  have sp : 0 < s := Real.sqrt_pos_of_pos hx
  have sq : s^2 = x := Real.sq_sqrt hx.le
  have hu : s ≤ (s/c)^3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      _ ≤ s*x := mul_le_mul_of_nonneg_left h sp.le
      _ = s^3 := by rw [← sq]; ring
  have hl := Real.log_le_log sp hu
  rw [Real.log_pow, show Real.log s = Real.log x / 2 from Real.log_sqrt hx.le] at hl
  norm_num at hl
  have hb : Real.log x < 9*(s/c)/4 := by
    linarith [log_linear (div_pos sp hc)]
  change c * (2 * s * Real.log x) < _
  calc
    _ < c * (2 * s * (9*(s/c)/4)) := by gcongr
    _ = 9*x/2 := by
      rw [← sq]
      field_simp
      ring

/-- Uniform power saving. With C the integer cube root of n, the bound
is of order n^(2/3). Neither of the two distribution estimates is used. -/
lemma proper_mass_scaled {n C : ℕ} (hn : 2 ≤ n) (hc : 0 < C) (h : C^3 ≤ n) :
    (C : ℝ) * (∑ x ∈ Ioo n (n^2) with n ∣ x+1 ∧ ¬x.Prime, Λ x) < 6 * n := by
  let L := n/C
  have hL : n^2 ≤ (L+1)^3 := by
    have hu : n ≤ C * (L+1) := by
      rw [mul_comm]
      exact ((Nat.div_lt_iff_lt_mul hc).mp (show n/C < L+1 from Nat.lt_succ_self _)).le
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C^3 by positivity)
    calc
      C^3 * n^2 ≤ n * n^2 := Nat.mul_le_mul_right _ h
      _ = n^3 := by ring
      _ ≤ (C * (L+1))^3 := Nat.pow_le_pow_left hu 3
      _ = C^3 * (L+1)^3 := mul_pow _ _ _
  have cp : (0 : ℝ) < C := by exact_mod_cast hc
  have hcl : (C : ℝ) * L ≤ n := by exact_mod_cast Nat.mul_div_le n C
  have log4 : Real.log 4 < 3/2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have small : (C : ℝ) * Chebyshev.theta L ≤ 3 * n / 2 := by
    calc
      _ ≤ (C : ℝ) * (Real.log 4 * L) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) cp.le
      _ ≤ (C : ℝ) * (3/2 * L) := by gcongr
      _ ≤ 3 * n / 2 := by linarith
  have large := scaled_root_mass (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n))
    cp (by exact_mod_cast h)
  have bound := mul_le_mul_of_nonneg_left (proper_mass_le hn hL) cp.le
  rw [mul_add] at bound
  linarith

lemma proper_mass_lt_half {n : ℕ} (hn : 3000 < n) :
    (∑ x ∈ Ioo n (n^2) with n ∣ x+1 ∧ ¬x.Prime, Λ x) < (n : ℝ)/2 := by
  have h := proper_mass_scaled (by omega : 2 ≤ n) (by decide : 0 < 12) (by omega)
  norm_num at h
  linarith

/-- An analytic lower bound on the negative class alone now suffices. -/
lemma witness_of_mass {n : ℕ} (hn : 3000 < n)
    (hs : (n : ℝ)/2 ≤ ∑ x ∈ Ioo n (n^2) with n ∣ x+1, Λ x) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n + (n-1)) := by
  obtain ⟨x, hx, ha, hd, hp⟩ :
      ∃ x : ℕ, n < x ∧ x < n^2 ∧ n ∣ x+1 ∧ x.Prime := by
    by_contra! none
    have eq : ((Ioo n (n^2)).filter fun x => n ∣ x+1) =
        ((Ioo n (n^2)).filter fun x => n ∣ x+1 ∧ ¬ x.Prime) := by
      ext x
      simp only [mem_filter, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2, none x h.1.1 h.1.2 h.2⟩, fun h => ⟨h.1,h.2.1⟩⟩
    rw [eq] at hs
    exact (proper_mass_lt_half hn).not_ge hs
  obtain ⟨j,hj⟩ := hd
  have hnj : n*1 < n*j := by rw [← hj, mul_one]; omega
  have lo := Nat.lt_of_mul_lt_mul_left hnj
  have hi : j ≤ n := Nat.le_of_mul_le_mul_left (by rw [← hj, ← sq]; omega) (by omega)
  refine ⟨j-1, by omega, by omega, ?_⟩
  rwa [Nat.sub_mul, one_mul, Nat.mul_comm j n, ← hj, show x+1-n+(n-1) = x by omega]

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R1.H2 := by
  intro total bias n _ _ hn
  apply witness_of_mass hn
  let S := ∑ x ∈ Ioo n (n^2) with n ∣ x+1, Λ x
  let T := ∑ x ∈ Ioo n (n^2) with n ∣ x-1, Λ x
  have A : 3 * (n : ℝ)^2 ≤ 2 * (n.totient : ℝ) * (T + S) := total n hn
  have D : 2 * (n.totient : ℝ) * (T - S) ≤ (n : ℝ)^2 := bias n hn
  have h : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hp : 0 < (n.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < n by omega))
  change (n : ℝ)/2 ≤ S
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]

end OMA.R_oeis_a196660_R1_H2_R1_H2_R2
