import OMAStatements.S_oeis_a335024_c2
import Mathlib

namespace OMA.P_oeis_a335024_c2

open OMA.S_oeis_a335024_c2 Finset

/-! ### The criterion -/

lemma g_mul_den (n : ℕ) : g n * (harmonic n).den = n.factorial := by
  set x := harmonic n with hx
  have hS : ((∑ i ∈ Finset.Icc 1 n, n.factorial / i : ℕ) : ℚ) = n.factorial * x := by
    rw [hx, harmonic_eq_sum_Icc, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [Nat.cast_div (Nat.dvd_factorial (by omega) hi.2)
      (Nat.cast_ne_zero.2 (by omega)), div_eq_mul_inv]
  unfold g
  generalize ∑ i ∈ Finset.Icc 1 n, n.factorial / i = S at hS ⊢
  obtain ⟨c, hc⟩ : x.den ∣ n.factorial := by
    have := Rat.den_dvd S n.factorial
    rw [Rat.divInt_eq_div] at this
    push_cast at this
    rw [hS, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)] at this
    exact_mod_cast this
  have h4 : (S : ℤ) = c * x.num := by
    have : (S : ℚ) = c * x.num := by
      rw [hS, hc, Nat.cast_mul, ← x.den_mul_eq_num]; ring
    exact_mod_cast this
  rw [← Int.natAbs_natCast S, h4, Int.natAbs_mul, Int.natAbs_natCast, hc, mul_comm x.den,
    Nat.gcd_mul_left, Nat.gcd_comm, x.reduced.gcd_eq_one, mul_one]

lemma crit (n : ℕ) : a n = 1 ↔ Nat.Coprime (n + 1) (harmonic n).den := by
  set x := harmonic n with hx
  set y := harmonic (n + 1) with hy
  obtain ⟨z, hz, hxy⟩ : ∃ z : ℚ, z.den = n + 1 ∧ y = x + z :=
    ⟨_, Rat.inv_natCast_den_of_pos n.succ_pos, harmonic_succ n⟩
  have hdv : y.den ∣ x.den.lcm (n + 1) := by rw [hxy, ← hz]; exact Rat.add_den_dvd_lcm _ _
  have hdv' := hdv.trans (Nat.lcm_dvd_mul _ _)
  have hg : 0 < g n := Nat.gcd_pos_of_pos_left _ n.factorial_pos
  have h4 : a n = x.den * (n + 1) / y.den := by
    unfold a
    rw [← Nat.mul_div_mul_left _ y.den hg, ← mul_assoc, g_mul_den, mul_comm n.factorial,
      ← Nat.factorial_succ, ← g_mul_den (n + 1), Nat.mul_div_mul_right _ _ y.den_pos]
  rw [h4]
  constructor
  · intro h
    rw [Nat.eq_of_dvd_of_div_eq_one hdv' h] at hdv
    exact Nat.Coprime.symm (((Nat.lcm_eq_mul_iff.1 (Nat.dvd_antisymm (Nat.lcm_dvd_mul _ _)
      hdv)).resolve_left x.den_nz).resolve_left n.succ_ne_zero)
  · intro h
    have h1 : x.den ∣ y.den := by
      have := Rat.sub_den_dvd y z
      rw [sub_eq_of_eq_add hxy, hz] at this
      exact h.symm.dvd_of_dvd_mul_right this
    have h2 := Rat.sub_den_dvd_lcm y x
    rw [sub_eq_of_eq_add' hxy, hz, Nat.lcm_eq_left h1] at h2
    rw [← Nat.dvd_antisymm hdv' (h.symm.mul_dvd_of_dvd_of_dvd h1 h2)]
    exact Nat.div_self y.den_pos

/-! ### Divisibility of rational numbers by powers of p -/

section pad
variable (p : ℕ) [hp : Fact p.Prime]

/-- `x` is divisible by `p^j` among the rationals with denominator prime to `p`. -/
def D (j : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-j)

variable {p}

lemma pq : (0 : ℚ) < p := by exact_mod_cast hp.out.pos

lemma D.mono {i j : ℤ} {x : ℚ} (h : D p j x) (hij : i ≤ j) : D p i x :=
  h.trans (zpow_le_zpow_right₀ (Nat.one_le_cast.2 hp.out.one_le) (by omega))

lemma D.add {j : ℤ} {x y : ℚ} (hx : D p j x) (hy : D p j y) : D p j (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

lemma D.sub {j : ℤ} {x y : ℚ} (hx : D p j x) (hy : D p j y) : D p j (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

lemma D.sum {ι : Type} {s : Finset ι} {f : ι → ℚ} {j : ℤ} (h : ∀ i ∈ s, D p j (f i)) : D p j (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_nonneg pq.le _)

lemma D.mul {i j : ℤ} {x y : ℚ} (hx : D p i x) (hy : D p j y) : D p (i + j) (x * y) := by
  unfold D
  rw [padicNorm.mul, neg_add, zpow_add₀ pq.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_nonneg pq.le _)

lemma D_nat (z : ℕ) : D p 0 z := by simpa [D] using padicNorm.of_nat z

lemma D_ppow (k : ℕ) : D p k ((p : ℚ) ^ k) := by
  unfold D; exact_mod_cast padicNorm.dvd_iff_norm_le.1 (dvd_refl ((p : ℤ) ^ k))

lemma D_p : D p 1 (p : ℚ) := by simpa using D_ppow (p := p) 1

lemma D_pinv : D p (-1) ((p : ℚ)⁻¹) := by
  simp [D, IsAbsoluteValue.abv_inv (padicNorm p), padicNorm.padicNorm_p_of_prime]

lemma D_inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  simp [D, IsAbsoluteValue.abv_inv (padicNorm p), (padicNorm.nat_eq_one_iff u).2 hu]

lemma ne0 {u : ℕ} (hu : ¬ p ∣ u) : (u : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => hu (h ▸ dvd_zero p)

lemma D_cancel {u : ℕ} (hu : ¬ p ∣ u) {j : ℤ} {x : ℚ} (h : D p j (u * x)) : D p j x := by
  have := (D_inv hu).mul h
  rwa [zero_add, inv_mul_cancel_left₀ (ne0 hu)] at this

lemma D_den (x : ℚ) : D p 0 x ↔ ¬ p ∣ x.den := by
  rw [← Rat.padicValuation_le_one_iff, ← Padic.norm_rat_le_one_iff_padicValuation_le_one,
    Padic.eq_padicNorm]
  simp [D]; norm_cast

lemma D_num {x : ℚ} (hx : ¬ p ∣ x.den) (j : ℕ) : D p j x ↔ (p : ℤ) ^ j ∣ x.num := by
  have h := padicNorm.dvd_iff_norm_le (p := p) (n := j) (z := x.num)
  push_cast at h
  rw [h, ← Rat.mul_den_eq_num x, padicNorm.mul, (padicNorm.nat_eq_one_iff x.den).2 hx, mul_one]; rfl

/-! ### Harmonic numbers at prime powers -/

variable (p) in
/-- Sum of the inverses of the numbers below `p^i` that are prime to `p`. -/
def S (i : ℕ) : ℚ := ∑ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹

variable (p) in
def h (k : ℕ) : ℚ := harmonic (p ^ k - 1)

lemma h_eq (k : ℕ) : h p k = ∑ u ∈ range (p ^ k), (u : ℚ)⁻¹ := by
  have h1 : p ^ k = p ^ k - 1 + 1 := (Nat.succ_pred_eq_of_pos (pow_pos hp.out.pos k)).symm
  rw [h1, Finset.sum_range_succ']
  simp [h, harmonic]

lemma h_succ (k : ℕ) : h p (k + 1) = S p (k + 1) + (p : ℚ)⁻¹ * h p k := by
  have : (range (p ^ (k + 1))).filter (fun u => ¬ ¬ p ∣ u) = (range (p ^ k)).image (p * ·) := by
    ext u
    simp only [mem_filter, mem_range, mem_image, not_not, pow_succ']
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, v, rfl⟩; exact ⟨v, Nat.lt_of_mul_lt_mul_left h1, rfl⟩
    · rintro ⟨v, h1, rfl⟩; exact ⟨Nat.mul_lt_mul_of_pos_left h1 hp.out.pos, dvd_mul_right _ _⟩
  rw [h_eq, h_eq, ← Finset.sum_filter_add_sum_filter_not (range (p ^ (k + 1))) (fun u => ¬ p ∣ u), this,
    Finset.sum_image fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.out.pos e, Finset.mul_sum]
  simp [S, mul_comm]

lemma S_zero (i : ℕ) : D p 0 (S p i) := D.sum fun u hu => D_inv (mem_filter.1 hu).2

lemma nd_sub {i u : ℕ} (hi : 1 ≤ i) (hu : u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u)) : ¬ p ∣ p ^ i - u := by
  rw [mem_filter, mem_range] at hu
  exact (Nat.dvd_sub_iff_right hu.1.le (dvd_pow_self p (by omega))).not.2 hu.2

lemma two_S (i : ℕ) (hi : 1 ≤ i) : 2 * S p i =
    (p : ℚ) ^ i * ∑ u ∈ (range (p ^ i)).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹ * ((p ^ i - u : ℕ) : ℚ)⁻¹ := by
  set s := (range (p ^ i)).filter (fun u => ¬ p ∣ u) with hs
  have h3 : ∀ u ∈ s, p ^ i - (p ^ i - u) = u := fun u hu =>
    Nat.sub_sub_self (mem_range.1 (mem_filter.1 hu).1).le
  have h2 : ∀ u ∈ s, p ^ i - u ∈ s := fun u hu => by
    have h4 := nd_sub hi hu
    have : u ≠ 0 := by rintro rfl; simp [s] at hu
    rw [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, h4⟩
  have h1 : S p i = ∑ u ∈ s, ((p ^ i - u : ℕ) : ℚ)⁻¹ :=
    Finset.sum_nbij' (p ^ i - ·) (p ^ i - ·) h2 h2 h3 h3 fun u hu => by simp only [h3 u hu]
  rw [two_mul]
  nth_rewrite 2 [h1]
  unfold S
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h6 := ne0 (nd_sub hi hu)
  rw [mem_filter, mem_range] at hu
  have h7 := ne0 hu.2
  have h5 : (p : ℚ) ^ i = u + ((p ^ i - u : ℕ) : ℚ) := by rw [Nat.cast_sub hu.1.le]; push_cast; ring
  rw [h5]; field_simp; ring

lemma nd_two (h2 : p ≠ 2) : ¬ p ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)

lemma S_D (h2 : p ≠ 2) (i : ℕ) (hi : 1 ≤ i) : D p i (S p i) := by
  refine D_cancel (nd_two h2) ?_
  push_cast
  rw [two_S i hi, ← add_zero (i : ℤ)]
  exact (D_ppow i).mul (D.sum fun u hu => (D_inv (mem_filter.1 hu).2).mul (D_inv (nd_sub hi hu)))

lemma sq_sum (h2 : p ≠ 2) (h3 : p ≠ 3) :
    D p 1 (∑ u ∈ (range p).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹ * (u : ℚ)⁻¹) := by
  set A := (range p).filter (fun u => ¬ p ∣ u) with hA
  set T := ∑ u ∈ A, (u : ℚ)⁻¹ * (u : ℚ)⁻¹ with hT
  have hm : ∀ u ∈ A, 2 * u % p ∈ A := by
    intro u hu
    rw [hA, mem_filter, mem_range] at hu ⊢
    refine ⟨Nat.mod_lt _ hp.out.pos, fun h => ?_⟩
    rcases (Nat.Prime.dvd_mul hp.out).1 ((Nat.dvd_mod_iff dvd_rfl).1 h) with h | h
    · exact nd_two h2 h
    · exact hu.2 h
  have hinj : Set.InjOn (fun u => 2 * u % p) A := fun u hu v hv huv => by
    rw [mem_coe, hA, mem_filter, mem_range] at hu hv
    have := Nat.ModEq.cancel_left_of_coprime (c := 2) ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (nd_two h2)) huv
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hu.1, Nat.mod_eq_of_lt hv.1] at this
  have himg : A.image (fun u => 2 * u % p) = A :=
    Finset.eq_of_subset_of_card_le (image_subset_iff.2 hm) (card_image_of_injOn hinj).ge
  have h5 : D p 1 (((2 * 2 : ℕ) : ℚ) * T - T) := by
    have h4 : T = ∑ u ∈ A, ((2 * u % p : ℕ) : ℚ)⁻¹ * ((2 * u % p : ℕ) : ℚ)⁻¹ := by
      rw [hT]; nth_rewrite 1 [← himg]; rw [Finset.sum_image hinj]
    nth_rewrite 1 [h4]
    rw [Finset.mul_sum, hT, ← Finset.sum_sub_distrib]
    refine D.sum fun u hu => ?_
    have hx := hm u hu
    rw [hA, mem_filter, mem_range] at hu hx
    set x := 2 * u % p with hxd
    set t := 2 * u / p
    have h6 : (2 * u : ℚ) = p * t + x := by exact_mod_cast (Nat.div_add_mod (2 * u) p).symm
    have hu0 := ne0 hu.2
    have hx0 := ne0 hx.2
    have h7 : ((2 * 2 : ℕ) : ℚ) * ((x : ℚ)⁻¹ * (x : ℚ)⁻¹) - (u : ℚ)⁻¹ * (u : ℚ)⁻¹ =
        p * ((((t * (2 * u + x) : ℕ) : ℚ)) * (((x : ℚ)⁻¹ * (x : ℚ)⁻¹) * ((u : ℚ)⁻¹ * (u : ℚ)⁻¹))) := by
      have h8 : (p : ℚ) * t = 2 * u - x := by linarith
      push_cast
      field_simp
      linear_combination (-(2 * (u : ℚ) + x)) * h8
    rw [h7]
    have i1 := (D_inv hx.2).mul (D_inv hx.2)
    have i2 := (D_inv hu.2).mul (D_inv hu.2)
    have := D_p.mul ((D_nat (p := p) (t * (2 * u + x))).mul (i1.mul i2))
    exact this.mono (by norm_num)
  have h9 : ((2 * 2 : ℕ) : ℚ) * T - T = ((3 : ℕ) : ℚ) * T := by push_cast; ring
  rw [h9] at h5
  exact D_cancel (fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h)) h5

/-- Wolstenholme's theorem. -/
lemma S_one (h2 : p ≠ 2) (h3 : p ≠ 3) : D p 2 (S p 1) := by
  refine D_cancel (nd_two h2) ?_
  push_cast
  rw [two_S 1 le_rfl]
  simp only [pow_one]
  refine D_p.mul (j := 1) ?_
  have h4 : D p 1 (∑ u ∈ (range p).filter (fun u => ¬ p ∣ u),
      ((u : ℚ)⁻¹ * ((p - u : ℕ) : ℚ)⁻¹ + (u : ℚ)⁻¹ * (u : ℚ)⁻¹)) := by
    refine D.sum fun u hu => ?_
    rw [mem_filter, mem_range] at hu
    have hv := (Nat.dvd_sub_iff_right hu.1.le dvd_rfl).not.2 hu.2
    have hu0 := ne0 hu.2
    have hv0 := ne0 hv
    have h5 : (p : ℚ) = u + ((p - u : ℕ) : ℚ) := by rw [Nat.cast_sub hu.1.le]; ring
    have h6 : (u : ℚ)⁻¹ * ((p - u : ℕ) : ℚ)⁻¹ + (u : ℚ)⁻¹ * (u : ℚ)⁻¹ =
        p * (((u : ℚ)⁻¹ * (u : ℚ)⁻¹) * ((p - u : ℕ) : ℚ)⁻¹) := by
      rw [h5]; field_simp
    rw [h6]
    exact (D_p.mul (((D_inv hu.2).mul (D_inv hu.2)).mul (D_inv hv))).mono (by norm_num)
  have h7 := h4.sub (sq_sum h2 h3)
  rwa [Finset.sum_add_distrib, add_sub_cancel_right] at h7

/-- One step down. -/
lemma step (k : ℕ) (j : ℤ) (hS : D p j (S p (k + 1))) : D p j (h p (k + 1)) ↔ D p (j + 1) (h p k) := by
  rw [h_succ]
  refine ⟨fun h1 => ?_, fun h1 => hS.add ((D_pinv.mul h1).mono (by omega))⟩
  have h2 := D_p.mul (h1.sub hS)
  rwa [add_sub_cancel_left, mul_inv_cancel_left₀ pq.ne', add_comm] at h2

lemma h_zero : h p 0 = 0 := by simp [h]

lemma h_one : h p 1 = S p 1 := by rw [h_succ, h_zero, mul_zero, add_zero]

lemma h_int : D p 0 (h p 1) := by rw [h_one]; exact S_zero 1

lemma a_iff (k : ℕ) (hk : 1 ≤ k) : a (p ^ k - 1) = 1 ↔ D p 0 (h p k) := by
  rw [crit, Nat.sub_add_cancel (pow_pos hp.out.pos k), D_den, ← Nat.Prime.coprime_iff_not_dvd hp.out]
  exact Nat.coprime_pow_left_iff (by omega) _ _

lemma wol : D p 3 (h p 1) ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  simpa [h] using D_num ((D_den _).1 (h_int (p := p))) 3

lemma D_zero_down (k : ℕ) (h1 : D p 0 (h p (k + 1))) : D p 0 (h p k) :=
  ((step k 0 (S_zero _)).1 h1).mono (by norm_num)

lemma chain (h2 : p ≠ 2) (k : ℕ) : D p 0 (h p (k + 4)) ↔ D p 2 (h p (k + 2)) := by
  rw [step (k + 3) 0 (S_zero _), step (k + 2) (0 + 1) ((S_D h2 (k + 3) (by omega)).mono (by push_cast; omega))]
  norm_num

lemma bottom (h2 : p ≠ 2) : D p 2 (h p 2) ↔ D p 3 (h p 1) := by
  rw [step 1 2 ((S_D h2 2 (by omega)).mono (by norm_num))]; norm_num

lemma down (h2 : p ≠ 2) (k : ℕ) (h1 : D p 2 (h p (k + 2))) : D p 2 (h p 2) := by
  induction k with
  | zero => exact h1
  | succ k ih =>
    exact ih (((step (k + 2) 2 ((S_D h2 (k + 3) (by omega)).mono (by push_cast; omega))).1 h1).mono (by norm_num))

end pad

lemma two_bad (k : ℕ) (hk : 2 ≤ k) : ¬ D 2 0 (h 2 k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [D_den, show (h 2 2).den = 6 by norm_num [h, harmonic, sum_range_succ]]; norm_num
  | succ k _ ih => exact mt (D_zero_down k) ih

theorem partB (p k : ℕ) (hp : p.Prime) (h1 : 1 ≤ k) (h3 : k ≤ 3) : a (p ^ k - 1) = 1 ↔ k < p := by
  have : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  rw [a_iff k h1]
  by_cases h2 : p = 2
  · subst h2
    refine ⟨fun h => by_contra fun h4 => two_bad k (by omega) h, fun _ => ?_⟩
    obtain rfl : k = 1 := by omega
    exact h_int
  have k2 : D p 0 (h p 2) := (step 1 0 (S_zero _)).2 (by rw [h_one]; exact S_D h2 1 le_rfl)
  have k3 : D p 0 (h p 3) ↔ D p 2 (h p 1) := by
    rw [step 2 0 (S_zero _), step 1 (0 + 1) ((S_D h2 2 (by omega)).mono (by norm_num))]; norm_num
  by_cases h4 : p = 3
  · subst h4
    interval_cases k
    · exact iff_of_true h_int (by norm_num)
    · exact iff_of_true k2 (by norm_num)
    · refine iff_of_false (fun h6 => ?_) (by norm_num)
      have h5 := (D_num ((D_den _).1 h_int) 2).1 (by exact_mod_cast k3.1 h6)
      rw [show (h 3 1).num = 3 by norm_num [h, harmonic, sum_range_succ]] at h5; norm_num at h5
  · refine iff_of_true ?_ (by omega)
    interval_cases k
    · exact h_int
    · exact k2
    · exact k3.2 (by rw [h_one]; exact S_one h2 h4)

theorem partD (p k : ℕ) (hp : p.Prime) (h4 : 4 ≤ k) (h1 : a (p ^ k - 1) = 1) :
    (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  have : Fact p.Prime := ⟨hp⟩
  rw [a_iff k (by omega)] at h1
  by_cases h2 : p = 2
  · subst h2; exact absurd h1 (two_bad k (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h4
  exact wol.1 ((bottom h2).1 (down h2 k ((chain h2 k).1 h1)))

theorem partC (p : ℕ) (hp : p.Prime) : a (p ^ 4 - 1) = 1 ↔ (p : ℤ) ^ 3 ∣ (harmonic (p - 1)).num := by
  refine ⟨partD p 4 hp le_rfl, fun h1 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p = 2
  · subst h2; norm_num [harmonic, Finset.sum_range_succ] at h1
  rw [a_iff 4 (by omega)]
  exact (chain h2 0).2 ((bottom h2).2 (wol.2 h1))

theorem partE : ¬ (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ k < p ∧ n + 1 = p ^ k)) := by
  intro h1
  have h3 := partD 5 4 (by norm_num) le_rfl ((h1 624 (by norm_num)).2 ⟨5, 4, by norm_num⟩)
  norm_num [harmonic, Finset.sum_range_succ] at h3

end OMA.P_oeis_a335024_c2

open OMA.P_oeis_a335024_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335024_c2.main :=
  ⟨fun n _ => crit n, partB, partC, partD, partE⟩
