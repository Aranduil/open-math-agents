import OMAStatements.S_arxiv_2212_03571_c2
import Mathlib

-- Part P14
section
/-! Lane 2, part 14: trigonometric sums and the real inequality behind the chain upper bound. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Finset

lemma tele_cos (α β : ℝ) (L : ℕ) :
    2 * sin (β / 2) * ∑ i ∈ range L, cos (α + i * β) =
      sin (α + (L - 1 / 2) * β) - sin (α - β / 2) := by
  induction L with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero]
    rw [show α + (0 - 1 / 2) * β = α - β / 2 by ring, sub_self]
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih, two_mul_sin_mul_cos]
    have h1 : β / 2 - (α + (L:ℝ) * β) = -(α + ((L:ℝ) - 1/2) * β) := by ring
    have h2 : β / 2 + (α + (L:ℝ) * β) = α + (((L+1:ℕ):ℝ) - 1/2) * β := by push_cast; ring
    rw [h1, h2, sin_neg]; ring

lemma sin_pi_div_pos (L : ℕ) (hL : 2 ≤ L) : 0 < sin (π / L) := by
  have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hLp]; nlinarith [pi_pos]

lemma sum_cos_two (L : ℕ) (hL : 2 ≤ L) : ∑ i ∈ range L, cos (i * (2 * π / L)) = 0 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hs := sin_pi_div_pos L hL
  have h := tele_cos 0 (2 * π / L) L
  simp only [zero_add, zero_sub] at h
  rw [show 2 * π / L / 2 = π / L by ring,
    show ((L:ℝ) - 1/2) * (2 * π / L) = 2 * π - π / L by field_simp,
    sin_two_pi_sub, sin_neg, show -sin (π / L) - -sin (π / L) = 0 by ring] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

lemma sum_cos_odd (L : ℕ) (hL : 2 ≤ L) :
    ∑ i ∈ range L, cos (π / L + i * (2 * π / L)) = 0 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hs := sin_pi_div_pos L hL
  have h := tele_cos (π / L) (2 * π / L) L
  rw [show 2 * π / L / 2 = π / L by ring,
    show π / L + ((L:ℝ) - 1/2) * (2 * π / L) = 2 * π by field_simp; ring,
    sub_self, sin_two_pi, sin_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

lemma sum_cos_sq (L : ℕ) (hL : 2 ≤ L) :
    ∑ i ∈ range (L+1), cos (i * π / L) ^ 2 = (L + 2) / 2 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simp_rw [cos_sq]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, sum_range_succ]
  have h1 : ∑ i ∈ range L, cos (2 * ((i:ℝ) * π / L)) = 0 := by
    rw [← sum_cos_two L hL]; refine sum_congr rfl fun i _ => ?_; congr 1; ring
  have h2 : cos (2 * ((L:ℝ) * π / L)) = 1 := by
    rw [show 2 * ((L:ℝ) * π / L) = 2 * π by field_simp]; exact cos_two_pi
  rw [h1, h2]; push_cast; ring

lemma sum_cos_zero (L : ℕ) (hL : 1 ≤ L) : ∑ i ∈ range (L+1), cos (i * π / L) = 0 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have h := sum_range_reflect (fun i : ℕ => cos (i * π / L)) (L+1)
  have h2 : ∑ j ∈ range (L+1), cos (((L + 1 - 1 - j : ℕ) : ℝ) * π / L) =
      - ∑ i ∈ range (L+1), cos (i * π / L) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ L := by rw [mem_range] at hj; omega
    rw [show L + 1 - 1 - j = L - j by omega, Nat.cast_sub hj',
      show ((L:ℝ) - j) * π / L = π - j * π / L by field_simp, cos_pi_sub]
  linarith

lemma sum_dcos_sq (L : ℕ) (hL : 2 ≤ L) :
    ∑ i ∈ range L, (cos (i * π / L) - cos ((i+1:ℕ) * π / L)) ^ 2 = L * (1 - cos (π / L)) := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have e : ∀ i : ℕ, (cos (i * π / L) - cos ((i+1:ℕ) * π / L)) ^ 2 =
      cos (i * π / L) ^ 2 + cos ((i+1:ℕ) * π / L) ^ 2 - cos (π / L)
        - cos (π / L + i * (2 * π / L)) := by
    intro i
    have := two_mul_cos_mul_cos ((i:ℝ) * π / L) (((i+1:ℕ):ℝ) * π / L)
    rw [show (i:ℝ) * π / L - ((i+1:ℕ):ℝ) * π / L = -(π/L) by push_cast; ring, cos_neg,
        show (i:ℝ) * π / L + ((i+1:ℕ):ℝ) * π / L = π / L + i * (2 * π / L) by
          push_cast; ring] at this
    linear_combination -this
  rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, sum_cos_odd L hL]
  have hA := sum_cos_sq L hL
  rw [sum_range_succ] at hA
  have hB := sum_cos_sq L hL
  rw [sum_range_succ'] at hB
  have c1 : cos ((L:ℝ) * π / L) = -1 := by
    rw [show (L:ℝ) * π / L = π by field_simp]; exact cos_pi
  rw [c1] at hA
  simp only [Nat.cast_zero, zero_mul, zero_div, cos_zero] at hB
  nlinarith

lemma sin_scale (y K : ℝ) (hK : 1 ≤ K) (hy0 : 0 ≤ y) (hy : y ≤ π) :
    sin y ≤ K * sin (y / K) := by
  have hK0 : 0 < K := by linarith
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show y ∈ Set.Icc 0 π from ⟨hy0, hy⟩)
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show (0:ℝ) ≤ 1 / K by positivity)
    (show (0:ℝ) ≤ 1 - 1 / K by rw [sub_nonneg, div_le_one hK0]; exact hK)
    (show 1 / K + (1 - 1 / K) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at h
  rw [show 1 / K * y = y / K by ring] at h
  have h2 := mul_le_mul_of_nonneg_left h hK0.le
  rw [show K * (1 / K * sin y) = sin y by field_simp] at h2
  exact h2

lemma one_sub_cos_eq (y : ℝ) : 1 - cos y = 2 * sin (y / 2) ^ 2 := by
  have h := cos_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring] at h
  have h2 := sin_sq_add_cos_sq (y / 2)
  linarith

lemma one_sub_cos_scale (y K : ℝ) (hK : 1 ≤ K) (hy0 : 0 ≤ y) (hy : y ≤ π) :
    1 - cos y ≤ K ^ 2 * (1 - cos (y / K)) := by
  have hK0 : 0 < K := by linarith
  have hs := sin_scale (y / 2) K hK (by linarith) (by linarith [pi_pos])
  have hs0 : 0 ≤ sin (y / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hsq := pow_le_pow_left₀ hs0 hs 2
  rw [one_sub_cos_eq, one_sub_cos_eq, show y / K / 2 = y / 2 / K by ring]
  nlinarith

/-! Trial values. Levels 0..L with L = a + 1; potential at level i is -cos(iπ/L). -/

noncomputable def Pc (L i : ℕ) : ℝ := -cos (i * π / L)
noncomputable def ev (L j : ℕ) : ℝ := Pc L (j+1)
noncomputable def mv (D L j : ℕ) : ℝ := Pc L (j+1) + (Pc L (j+2) - Pc L (j+1)) / D
noncomputable def tv (D L j : ℕ) : ℝ := Pc L (j+1) + 2 * (Pc L (j+2) - Pc L (j+1)) / D

lemma Pc_zero (L : ℕ) : Pc L 0 = -1 := by simp [Pc]

lemma Pc_top (L : ℕ) (hL : 1 ≤ L) : Pc L L = 1 := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simp only [Pc]; rw [show (L:ℝ) * π / L = π by field_simp, cos_pi]; ring

lemma Pc_le (L i : ℕ) : Pc L i ≤ 1 := by simp only [Pc]; linarith [neg_one_le_cos (i * π / L)]
lemma Pc_ge (L i : ℕ) : -1 ≤ Pc L i := by simp only [Pc]; linarith [cos_le_one (i * π / L)]

lemma dPc_nonneg (L i : ℕ) (hi : i < L) : 0 ≤ Pc L (i+1) - Pc L i := by
  have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  simp only [Pc]
  have : cos (((i+1:ℕ):ℝ) * π / L) ≤ cos ((i:ℝ) * π / L) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hLp]
      have : ((i+1:ℕ):ℝ) ≤ L := by exact_mod_cast hi
      nlinarith [pi_pos]
    · gcongr; exact_mod_cast Nat.le_succ i
  linarith

lemma sum_dPc (L : ℕ) (hL : 1 ≤ L) : ∑ i ∈ range L, (Pc L (i+1) - Pc L i) = 2 := by
  rw [sum_range_sub (fun i => Pc L i), Pc_top L hL, Pc_zero]; norm_num

lemma sum_dPc_sq (L : ℕ) (hL : 2 ≤ L) :
    ∑ i ∈ range L, (Pc L (i+1) - Pc L i) ^ 2 = L * (1 - cos (π / L)) := by
  rw [← sum_dcos_sq L hL]; refine sum_congr rfl fun i _ => ?_; simp only [Pc]; ring

lemma sum_Pc_sq (L : ℕ) (hL : 2 ≤ L) : ∑ i ∈ range (L+1), Pc L i ^ 2 = (L + 2) / 2 := by
  rw [← sum_cos_sq L hL]; refine sum_congr rfl fun i _ => ?_; simp only [Pc]; ring

lemma sum_Pc (L : ℕ) (hL : 1 ≤ L) : ∑ i ∈ range (L+1), Pc L i = 0 := by
  simp only [Pc, sum_neg_distrib, sum_cos_zero L hL, neg_zero]

lemma dPc_zero (L : ℕ) : Pc L 1 - Pc L 0 = 1 - cos (π / L) := by
  simp [Pc]; ring

end OMA.P_arxiv_2212_03571_c2
end

-- Part P15
section
/-! Lane 2, part 15: the real inequality behind the chain upper bound. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Finset

lemma blk_energy (D L j : ℕ) (hD : 0 < D) :
    ((D:ℝ) - 2) * ((ev L j - mv D L j) ^ 2 + (mv D L j - tv D L j) ^ 2)
      + (tv D L j - Pc L (j+2)) ^ 2
      = ((D:ℝ) - 2) / D * (Pc L (j+2) - Pc L (j+1)) ^ 2 := by
  have : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [ev, mv, tv]; field_simp; ring

lemma blk_mass (D L j : ℕ) (hD : 0 < D) :
    ev L j ^ 2 + ((D:ℝ) - 2) * mv D L j ^ 2 + tv D L j ^ 2 =
      D * Pc L (j+1) ^ 2 + 2 * Pc L (j+1) * (Pc L (j+2) - Pc L (j+1))
        + (D + 2) / D ^ 2 * (Pc L (j+2) - Pc L (j+1)) ^ 2 := by
  have : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [ev, mv, tv]; field_simp; ring

lemma blk_sum (D L j : ℕ) (hD : 0 < D) :
    ev L j + ((D:ℝ) - 2) * mv D L j + tv D L j
      = D * Pc L (j+1) + (Pc L (j+2) - Pc L (j+1)) := by
  have : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [ev, mv, tv]; field_simp; ring

lemma poly_key (L : ℝ) (hL : 14 ≤ L) :
    (L + 3) * ((L + 3) ^ 2 * (L ^ 3 + 5) - (L - 1) * L ^ 4) ≤ 80 * ((L - 1) * L ^ 4) := by
  have p1 : 14 * L ^ 4 ≤ L ^ 5 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 4]
  have p2 : 14 * L ^ 3 ≤ L ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 3]
  have p3 : 14 * L ^ 2 ≤ L ^ 3 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 2]
  have p4 : 14 * L ≤ L ^ 2 := by nlinarith
  nlinarith


lemma key_poly (D n Lr : ℝ) (hD : 4 ≤ D) (hL : 14 ≤ Lr) (hn0 : 0 < n)
    (hnup : n ≤ D * (Lr + 3)) :
    n ^ 2 * (Lr ^ 3 + 5) / (D * Lr ^ 4) ≤ (1 + 20 * D ^ 2 / n) * D * (Lr - 1) := by
  have hLpos : 0 < Lr := by linarith
  have hD0 : 0 < D := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (1 + 20 * D ^ 2 / n) * D * (Lr - 1) * (D * Lr ^ 4)
      = (n * D ^ 2 * (Lr - 1) * Lr ^ 4 + 20 * D ^ 4 * (Lr - 1) * Lr ^ 4) / n := by
    field_simp
  rw [e, le_div_iff₀ hn0]
  have h4 := pow_pos hLpos 4
  have hQ : 0 ≤ (Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4 := by
    have : (Lr - 1) * Lr ^ 4 ≤ Lr ^ 5 := by nlinarith
    have : Lr ^ 5 ≤ (Lr + 3) ^ 2 * (Lr ^ 3 + 5) := by
      have h3 := pow_pos hLpos 3
      have : Lr ^ 5 = Lr ^ 2 * Lr ^ 3 := by ring
      nlinarith [sq_nonneg Lr]
    linarith
  have hpk := poly_key Lr hL
  have hn2 : n ^ 2 ≤ (D * (Lr + 3)) ^ 2 := pow_le_pow_left₀ hn0.le hnup 2
  have s1' : n ^ 2 * (Lr ^ 3 + 5) * n ≤ (D * (Lr + 3)) ^ 2 * (Lr ^ 3 + 5) * n := by
    apply mul_le_mul_of_nonneg_right _ hn0.le
    exact mul_le_mul_of_nonneg_right hn2 (by positivity)
  have s2' : n * D ^ 2 * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4)
      ≤ D * (Lr + 3) * D ^ 2 * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4) := by
    apply mul_le_mul_of_nonneg_right _ hQ
    exact mul_le_mul_of_nonneg_right hnup (by positivity)
  have s3' : D ^ 3 * ((Lr + 3) * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4))
      ≤ D ^ 3 * (80 * ((Lr - 1) * Lr ^ 4)) :=
    mul_le_mul_of_nonneg_left hpk (by positivity)
  have s4 : D ^ 3 * (80 * ((Lr - 1) * Lr ^ 4)) ≤ 20 * D ^ 4 * (Lr - 1) * Lr ^ 4 := by
    have h1 : 0 ≤ (Lr - 1) * Lr ^ 4 := by apply mul_nonneg <;> linarith
    have h2 : 0 ≤ D ^ 3 * ((Lr - 1) * Lr ^ 4) := mul_nonneg (by positivity) h1
    have : D ^ 3 * (80 * ((Lr - 1) * Lr ^ 4)) = 80 * (D ^ 3 * ((Lr - 1) * Lr ^ 4)) := by ring
    have : 20 * D ^ 4 * (Lr - 1) * Lr ^ 4 = 20 * D * (D ^ 3 * ((Lr - 1) * Lr ^ 4)) := by ring
    nlinarith
  have e1 : (D * (Lr + 3)) ^ 2 * (Lr ^ 3 + 5) * n
      = n * D ^ 2 * (Lr - 1) * Lr ^ 4 + n * D ^ 2 * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4) := by
    ring
  have e2 : D * (Lr + 3) * D ^ 2 * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4)
      = D ^ 3 * ((Lr + 3) * ((Lr + 3) ^ 2 * (Lr ^ 3 + 5) - (Lr - 1) * Lr ^ 4)) := by ring
  linarith

lemma energy_bound (D Lr n Δ0 c : ℝ) (hD : 4 ≤ D) (hL : 0 < Lr) (hΔ0n : 0 ≤ Δ0)
    (h5 : Δ0 ≤ 5 / Lr ^ 2) (hΔc : Δ0 ≤ (n / Lr) ^ 2 * c) :
    2 / D * Δ0 ^ 2 + (D - 2) / D * (Lr * Δ0)
      ≤ (D - 2) / D * ((n / Lr) ^ 2 * c) * (Lr + 5 / Lr ^ 2) := by
  have hD0 : 0 < D := by linarith
  have hk : 0 ≤ (D - 2) / D := by apply div_nonneg <;> linarith
  have e1 : 2 / D * Δ0 ^ 2 ≤ (D - 2) / D * (Δ0 * (5 / Lr ^ 2)) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hD0.le
    have : Δ0 ^ 2 ≤ Δ0 * (5 / Lr ^ 2) := by rw [sq]; exact mul_le_mul_of_nonneg_left h5 hΔ0n
    have h5' : 0 ≤ Δ0 * (5 / Lr ^ 2) := by positivity
    nlinarith
  have e3 : (D - 2) / D * Δ0 * (Lr + 5 / Lr ^ 2)
      ≤ (D - 2) / D * ((n / Lr) ^ 2 * c) * (Lr + 5 / Lr ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hΔc hk
  have e2 : (D - 2) / D * (Δ0 * (5 / Lr ^ 2)) + (D - 2) / D * (Lr * Δ0)
      = (D - 2) / D * Δ0 * (Lr + 5 / Lr ^ 2) := by ring
  linarith

lemma delta_small (L : ℝ) (hL : 0 < L) : 1 - cos (π / L) ≤ 5 / L ^ 2 := by
  have := one_sub_sq_div_two_le_cos (x := π / L)
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  calc 1 - cos (π / L) ≤ (π / L) ^ 2 / 2 := by linarith
    _ = π ^ 2 / L ^ 2 / 2 := by ring
    _ ≤ 10 / L ^ 2 / 2 := by gcongr
    _ = 5 / L ^ 2 := by ring

lemma delta_scale (L n : ℝ) (hL : 1 ≤ L) (hn : L ≤ n) :
    1 - cos (π / L) ≤ (n / L) ^ 2 * (1 - cos (π / n)) := by
  have hL0 : 0 < L := by linarith
  have hK : 1 ≤ n / L := by rw [le_div_iff₀ hL0]; linarith
  have := one_sub_cos_scale (π / L) (n / L) hK (by positivity)
    (by rw [div_le_iff₀ hL0]; nlinarith [pi_pos])
  rw [show π / L / (n / L) = π / n by field_simp] at this
  exact this

theorem chain_real (D a n s1 s2 : ℕ) (hD : 4 ≤ D) (ha : D + 9 ≤ a)
    (hs1 : D ≤ s1) (hs1' : s1 ≤ 2 * D) (hs2 : D ≤ s2) (hs2' : s2 ≤ 2 * D)
    (hn : n = s1 + s2 + D * a) (μ X Δ0 : ℝ) (hΔ0 : Δ0 = 1 - cos (π / ((a+1:ℕ):ℝ)))
    (hX : (D:ℝ) * ((((a+1:ℕ):ℝ) + 2) / 2 - 2) - 2 * (2 - Δ0) ≤ X)
    (h : μ * ((s1:ℝ) + s2 + X - (-(s1:ℝ) + s2 + (2 - Δ0)) ^ 2 / n)
       ≤ 2 / D * Δ0 ^ 2 + ((D:ℝ) - 2) / D * (((a+1:ℕ):ℝ) * Δ0)) :
    μ ≤ (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) := by
  have hDr : (4:ℝ) ≤ D := by exact_mod_cast hD
  set Lr : ℝ := ((a+1:ℕ):ℝ) with hLr
  have har : (a:ℝ) = Lr - 1 := by rw [hLr]; push_cast; ring
  have haD : (D:ℝ) + 9 ≤ a := by exact_mod_cast ha
  have hLr14 : (14:ℝ) ≤ Lr := by linarith
  have hLpos : 0 < Lr := by linarith
  have hnr : (n:ℝ) = s1 + s2 + D * a := by rw [hn]; push_cast; ring
  have hs1r : (D:ℝ) ≤ s1 := by exact_mod_cast hs1
  have hs1r' : (s1:ℝ) ≤ 2 * D := by exact_mod_cast hs1'
  have hs2r : (D:ℝ) ≤ s2 := by exact_mod_cast hs2
  have hs2r' : (s2:ℝ) ≤ 2 * D := by exact_mod_cast hs2'
  have hDa : (D:ℝ) * (D + 9) ≤ D * a := mul_le_mul_of_nonneg_left haD (by positivity)
  have hnpos : (0:ℝ) < n := by
    rw [hnr]; have : (0:ℝ) ≤ D * a := by positivity
    linarith
  have hnup : (n:ℝ) ≤ D * (Lr + 3) := by rw [hnr, har]; linarith
  have hnlo : (D:ℝ) * Lr ≤ n := by rw [hnr, har]; linarith
  have hnD : ((D:ℝ) + 2) ^ 2 ≤ n := by
    rw [hnr]; have : ((D:ℝ) + 2) ^ 2 = D * (D + 9) - 5 * D + 4 := by ring
    linarith
  have hΔ0n : 0 ≤ Δ0 := by rw [hΔ0]; linarith [cos_le_one (π / Lr)]
  have hΔ0le : Δ0 ≤ 2 := by rw [hΔ0]; linarith [neg_one_le_cos (π / Lr)]
  have hSq : (-(s1:ℝ) + s2 + (2 - Δ0)) ^ 2 / n ≤ 1 := by
    rw [div_le_one hnpos]
    have u1 : -(D:ℝ) ≤ -(s1:ℝ) + s2 + (2 - Δ0) := by linarith
    have u2 : -(s1:ℝ) + s2 + (2 - Δ0) ≤ D + 2 := by linarith
    have : (-(s1:ℝ) + s2 + (2 - Δ0)) ^ 2 ≤ ((D:ℝ) + 2) ^ 2 := by nlinarith
    linarith
  have hGm : (D:ℝ) * a / 2 ≤ (s1:ℝ) + s2 + X - (-(s1:ℝ) + s2 + (2 - Δ0)) ^ 2 / n := by
    rw [har]; linarith
  set c := 1 - cos (π / n) with hc
  have h5 : Δ0 ≤ 5 / Lr ^ 2 := by rw [hΔ0]; exact delta_small Lr hLpos
  have hΔc : Δ0 ≤ (n / Lr) ^ 2 * c := by
    rw [hΔ0, hc]
    exact delta_scale Lr n (by linarith) (le_trans (le_mul_of_one_le_left hLpos.le (by linarith)) hnlo)
  have hEb := energy_bound D Lr n Δ0 c hDr hLpos hΔ0n h5 hΔc
  have hkey := key_poly D n Lr hDr hLr14 hnpos hnup
  rw [← har] at hkey
  have hR0 : 0 ≤ (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) := by
    have : 0 ≤ 2 - 2 * cos (π / n) := by linarith [cos_le_one (π / n)]
    have : (0:ℝ) ≤ D - 2 := by linarith
    positivity
  by_cases hμ : μ ≤ 0
  · linarith
  push Not at hμ
  have hA : μ * ((D:ℝ) * a / 2) ≤ ((D:ℝ) - 2) / D * ((n / Lr) ^ 2 * c) * (Lr + 5 / Lr ^ 2) := by
    have := mul_le_mul_of_nonneg_left hGm hμ.le
    linarith
  have hB : ((D:ℝ) - 2) / D * ((n / Lr) ^ 2 * c) * (Lr + 5 / Lr ^ 2)
      ≤ (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) * ((D:ℝ) * a / 2) := by
    have hD0 : (D:ℝ) ≠ 0 := by positivity
    have e1 : ((D:ℝ) - 2) / D * ((n / Lr) ^ 2 * c) * (Lr + 5 / Lr ^ 2)
        = ((D:ℝ) - 2) * c * ((n:ℝ) ^ 2 * (Lr ^ 3 + 5) / (D * Lr ^ 4)) := by
      field_simp
    have e2 : (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) * ((D:ℝ) * a / 2)
        = ((D:ℝ) - 2) * c * ((1 + 20 * (D:ℝ) ^ 2 / n) * D * a) := by rw [hc]; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left hkey
    have : (0:ℝ) ≤ D - 2 := by linarith
    exact mul_nonneg this (by rw [hc]; linarith [cos_le_one (π / n)])
  have hpos : (0:ℝ) < D * a / 2 := by
    have : (0:ℝ) < a := by linarith
    positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

theorem chain_sums (D a : ℕ) (hD : 4 ≤ D) (ha : 1 ≤ a) :
    ((Pc (a+1) 0 - ev (a+1) 0) ^ 2 + ∑ j ∈ range a, (((D:ℝ) - 2) *
          ((ev (a+1) j - mv D (a+1) j) ^ 2 + (mv D (a+1) j - tv D (a+1) j) ^ 2)
          + (tv D (a+1) j - Pc (a+1) (j+2)) ^ 2)
      = 2 / D * (1 - cos (π / ((a+1:ℕ):ℝ))) ^ 2
        + ((D:ℝ) - 2) / D * (((a+1:ℕ):ℝ) * (1 - cos (π / ((a+1:ℕ):ℝ))))) ∧
    ((D:ℝ) * ((((a+1:ℕ):ℝ) + 2) / 2 - 2) - 2 * (2 - (1 - cos (π / ((a+1:ℕ):ℝ)))) ≤
      ∑ j ∈ range a, (ev (a+1) j ^ 2 + ((D:ℝ) - 2) * mv D (a+1) j ^ 2 + tv D (a+1) j ^ 2)) ∧
    (∑ j ∈ range a, (ev (a+1) j + ((D:ℝ) - 2) * mv D (a+1) j + tv D (a+1) j)
      = 2 - (1 - cos (π / ((a+1:ℕ):ℝ)))) := by
  have hD0 : 0 < D := by omega
  have hL2 : 2 ≤ a + 1 := by omega
  set Δ0 := 1 - cos (π / ((a+1:ℕ):ℝ)) with hΔ0
  have hP2 := sum_Pc_sq (a+1) hL2
  rw [sum_range_succ, sum_range_succ', Pc_zero, Pc_top (a+1) (by omega)] at hP2
  have hP1 := sum_Pc (a+1) (by omega)
  rw [sum_range_succ, sum_range_succ', Pc_zero, Pc_top (a+1) (by omega)] at hP1
  have hdP := sum_dPc (a+1) (by omega)
  rw [sum_range_succ', dPc_zero] at hdP
  have hdP2 := sum_dPc_sq (a+1) hL2
  rw [sum_range_succ', dPc_zero] at hdP2
  have eA : ∑ j ∈ range a, (Pc (a+1) (j+2) - Pc (a+1) (j+1)) =
      ∑ i ∈ range a, (Pc (a+1) (i+1+1) - Pc (a+1) (i+1)) := rfl
  have eB : ∑ j ∈ range a, (Pc (a+1) (j+2) - Pc (a+1) (j+1)) ^ 2 =
      ∑ i ∈ range a, (Pc (a+1) (i+1+1) - Pc (a+1) (i+1)) ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_congr rfl fun j _ => blk_energy D (a+1) j hD0, ← mul_sum, eB]
    have : (Pc (a+1) 0 - ev (a+1) 0) ^ 2 = Δ0 ^ 2 := by
      rw [hΔ0, ← dPc_zero]; simp only [ev]; ring
    rw [this]
    have hDne : (D:ℝ) ≠ 0 := by exact_mod_cast hD0.ne'
    have hs : ∑ i ∈ range a, (Pc (a+1) (i+1+1) - Pc (a+1) (i+1)) ^ 2
        = ((a+1:ℕ):ℝ) * Δ0 - Δ0 ^ 2 := by linarith
    rw [hs]; field_simp; ring
  · have hsq : ∑ i ∈ range a, Pc (a+1) (i+1) ^ 2 = (((a+1:ℕ):ℝ) + 2) / 2 - 2 := by
      norm_num at hP2; push_cast; linarith
    have hd : ∑ j ∈ range a, (Pc (a+1) (j+2) - Pc (a+1) (j+1)) = 2 - Δ0 := by
      rw [eA]; linarith
    rw [← hsq, ← hd, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro j hj
    rw [mem_range] at hj
    rw [blk_mass D (a+1) j hD0]
    have h1 : 0 ≤ Pc (a+1) (j+2) - Pc (a+1) (j+1) := dPc_nonneg (a+1) (j+1) (by omega)
    have h2 := Pc_ge (a+1) (j+1)
    have h3 : 0 ≤ ((D:ℝ) + 2) / D ^ 2 * (Pc (a+1) (j+2) - Pc (a+1) (j+1)) ^ 2 := by positivity
    have h4 := mul_nonneg (by linarith : 0 ≤ Pc (a+1) (j+1) + 1) h1
    linarith
  · rw [sum_congr rfl fun j _ => blk_sum D (a+1) j hD0, sum_add_distrib, ← mul_sum, eA]
    have : ∑ i ∈ range a, Pc (a+1) (i+1) = 0 := by linarith
    rw [this]; linarith

theorem chain_alg (D a n s1 s2 : ℕ) (hD : 4 ≤ D) (ha : D + 9 ≤ a)
    (hs1 : D ≤ s1) (hs1' : s1 ≤ 2 * D) (hs2 : D ≤ s2) (hs2' : s2 ≤ 2 * D)
    (hn : n = s1 + s2 + D * a) (μ : ℝ)
    (h : μ * (((s1:ℝ) + s2 + ∑ j ∈ range a,
          (ev (a+1) j ^ 2 + ((D:ℝ) - 2) * mv D (a+1) j ^ 2 + tv D (a+1) j ^ 2))
       - (-(s1:ℝ) + s2 + ∑ j ∈ range a,
          (ev (a+1) j + ((D:ℝ) - 2) * mv D (a+1) j + tv D (a+1) j)) ^ 2 / n)
       ≤ (Pc (a+1) 0 - ev (a+1) 0) ^ 2 + ∑ j ∈ range a, (((D:ℝ) - 2) *
          ((ev (a+1) j - mv D (a+1) j) ^ 2 + (mv D (a+1) j - tv D (a+1) j) ^ 2)
          + (tv D (a+1) j - Pc (a+1) (j+2)) ^ 2)) :
    μ ≤ (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) := by
  obtain ⟨hE, hM, hS⟩ := chain_sums D a hD (by omega)
  rw [hE, hS] at h
  exact chain_real D a n s1 s2 hD ha hs1 hs1' hs2 hs2' hn μ _ _ rfl hM (by rw [add_sub_assoc] at h ⊢; linarith)

end OMA.P_arxiv_2212_03571_c2
end

-- Part P16
section
/-! Lane 2, part 16: the chain graph and its neighbourhood sums. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Finset Classical

abbrev CT (V1 V2 : Type) (a k : ℕ) := V1 ⊕ ((Fin a × Option (Option (Fin k))) ⊕ V2)

def bAdj {k : ℕ} : Option (Option (Fin k)) → Option (Option (Fin k)) → Prop
  | none, none => False
  | none, some none => False
  | none, some (some _) => True
  | some none, none => False
  | some none, some none => False
  | some none, some (some _) => True
  | some (some _), none => True
  | some (some _), some none => True
  | some (some i), some (some j) => i ≠ j

lemma bAdj_symm {k : ℕ} (o o' : Option (Option (Fin k))) (h : bAdj o o') : bAdj o' o := by
  rcases o with _ | _ | i <;> rcases o' with _ | _ | j <;> simp only [bAdj] at h ⊢
  exact Ne.symm h

lemma bAdj_irrefl {k : ℕ} (o : Option (Option (Fin k))) : ¬ bAdj o o := by
  rcases o with _ | _ | i <;> simp [bAdj]

section chain
variable {V1 V2 : Type} [Fintype V1] [Fintype V2]

def cAdj (Γ1 : SimpleGraph V1) (p1 : V1) (Γ2 : SimpleGraph V2) (p2 : V2) (a k : ℕ) :
    CT V1 V2 a k → CT V1 V2 a k → Prop
  | .inl u, .inl v => Γ1.Adj u v
  | .inl u, .inr (.inl (j, o)) => u = p1 ∧ j.val = 0 ∧ o = none
  | .inl _, .inr (.inr _) => False
  | .inr (.inl (j, o)), .inl u => u = p1 ∧ j.val = 0 ∧ o = none
  | .inr (.inl (j, o)), .inr (.inl (j', o')) => (j = j' ∧ bAdj o o') ∨
      (j.val + 1 = j'.val ∧ o = some none ∧ o' = none) ∨
      (j'.val + 1 = j.val ∧ o' = some none ∧ o = none)
  | .inr (.inl (j, o)), .inr (.inr v) => v = p2 ∧ j.val + 1 = a ∧ o = some none
  | .inr (.inr _), .inl _ => False
  | .inr (.inr v), .inr (.inl (j, o)) => v = p2 ∧ j.val + 1 = a ∧ o = some none
  | .inr (.inr u), .inr (.inr v) => Γ2.Adj u v

def chainG (Γ1 : SimpleGraph V1) (p1 : V1) (Γ2 : SimpleGraph V2) (p2 : V2) (a k : ℕ) :
    SimpleGraph (CT V1 V2 a k) where
  Adj := cAdj Γ1 p1 Γ2 p2 a k
  symm := ⟨by
    intro u v h
    rcases u with u | (⟨j, o⟩ | u) <;> rcases v with v | (⟨j', o'⟩ | v) <;>
      simp only [cAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨rfl, h⟩ | h | h
      · exact Or.inl ⟨rfl, bAdj_symm _ _ h⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    rcases u with u | (⟨j, o⟩ | u) <;> simp only [cAdj] at h
    · exact Γ1.irrefl h
    · rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact bAdj_irrefl o h
      · omega
      · omega
    · exact Γ2.irrefl h⟩

variable (Γ1 : SimpleGraph V1) (p1 : V1) (Γ2 : SimpleGraph V2) (p2 : V2) (a k : ℕ)

lemma sum_fin_val_eq {a : ℕ} (m : ℕ) (hm : m < a) (G : Fin a → ℝ) :
    (∑ x : Fin a, if (x:ℕ) = m then G x else 0) = G ⟨m, hm⟩ := by
  rw [Fintype.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro x hx; rw [if_neg]; intro h; exact hx (Fin.ext h)

lemma ite_sum_congr {α : Type} [Fintype α] (P : α → Prop) (f : α → ℝ) (i1 i2 : DecidablePred P) :
    (@Finset.sum α ℝ _ univ fun v => @ite ℝ (P v) (i1 v) (f v) 0) =
      (@Finset.sum α ℝ _ univ fun v => @ite ℝ (P v) (i2 v) (f v) 0) := by
  congr 1; funext v; congr 1

lemma inner_inl (w : V1) (ha : 0 < a) (F : CT V1 V2 a k → ℝ) :
    ∑ v, (if (chainG Γ1 p1 Γ2 p2 a k).Adj (.inl w) v then F v else 0) =
      ∑ v, (if Γ1.Adj w v then F (.inl v) else 0) +
        (if w = p1 then F (.inr (.inl (⟨0, ha⟩, none))) else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainG, cAdj, Fintype.sum_option]
  simp
  by_cases hw : w = p1
  · simp only [hw, true_and, if_true, sum_fin_val_eq 0 ha]
  · simp only [hw, false_and, if_false, add_zero, sum_const_zero]
    congr 1

lemma inner_entry (j : Fin a) (F : CT V1 V2 a k → ℝ) :
    ∑ v, (if (chainG Γ1 p1 Γ2 p2 a k).Adj (.inr (.inl (j, none))) v then F v else 0) =
      (if (j:ℕ) = 0 then F (.inl p1) else 0) +
      ∑ x : Fin a, (if (x:ℕ) + 1 = j then F (.inr (.inl (x, some none))) else 0) +
      ∑ i, F (.inr (.inl (j, some (some i)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainG, cAdj, Fintype.sum_option, bAdj]
  simp [sum_add_distrib]
  by_cases hj : (j:ℕ) = 0
  · simp only [hj, and_true]; simp
  · simp [hj]

lemma inner_mid (j : Fin a) (i : Fin k) (F : CT V1 V2 a k → ℝ) :
    ∑ v, (if (chainG Γ1 p1 Γ2 p2 a k).Adj (.inr (.inl (j, some (some i)))) v then F v else 0) =
      F (.inr (.inl (j, none))) + F (.inr (.inl (j, some none))) +
      ∑ i', (if i = i' then 0 else F (.inr (.inl (j, some (some i'))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainG, cAdj, Fintype.sum_option, bAdj]
  simp [sum_add_distrib]
  rw [Fintype.sum_eq_single j]
  · simp only [true_and, if_true]
    ring_nf
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i = i' <;> simp [h]
  · intro x hx
    have : ¬ j = x := fun h => hx h.symm
    simp [this]

lemma inner_exit (j : Fin a) (F : CT V1 V2 a k → ℝ) :
    ∑ v, (if (chainG Γ1 p1 Γ2 p2 a k).Adj (.inr (.inl (j, some none))) v then F v else 0) =
      ∑ x : Fin a, (if (j:ℕ) + 1 = x then F (.inr (.inl (x, none))) else 0) +
      (if (j:ℕ) + 1 = a then F (.inr (.inr p2)) else 0) +
      ∑ i, F (.inr (.inl (j, some (some i)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainG, cAdj, Fintype.sum_option, bAdj]
  simp [sum_add_distrib]
  by_cases hj : (j:ℕ) + 1 = a
  · simp only [hj, and_true]; simp; ring
  · simp [hj]

lemma inner_inr (w : V2) (F : CT V1 V2 a k → ℝ) :
    ∑ v, (if (chainG Γ1 p1 Γ2 p2 a k).Adj (.inr (.inr w)) v then F v else 0) =
      (if w = p2 then ∑ x : Fin a, (if (x:ℕ) + 1 = a then F (.inr (.inl (x, some none))) else 0)
        else 0) +
      ∑ v, (if Γ2.Adj w v then F (.inr (.inr v)) else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainG, cAdj, Fintype.sum_option]
  simp
  by_cases hw : w = p2
  · simp only [hw, true_and, if_true]
  · simp only [hw, false_and, if_false, zero_add]
    simp only [sum_const_zero, zero_add]
    congr 1

lemma sum_fin_succ_eq {a : ℕ} (x : ℕ) (G : Fin a → ℝ) :
    (∑ j : Fin a, if x + 1 = (j:ℕ) then G j else 0) =
      if h : x + 1 < a then G ⟨x + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨x + 1, h⟩]
    · simp
    · intro j hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
  · apply Finset.sum_eq_zero; intro j _; rw [if_neg]; intro e; have := j.isLt; omega

/-- The trial vector: constant on the end gadgets, interpolated on the blocks. -/
noncomputable def xv (D a : ℕ) : CT V1 V2 a (D - 2) → ℝ
  | .inl _ => Pc (a+1) 0
  | .inr (.inl (j, none)) => ev (a+1) j
  | .inr (.inl (j, some none)) => tv D (a+1) j
  | .inr (.inl (j, some (some _))) => mv D (a+1) j
  | .inr (.inr _) => Pc (a+1) (a+1)

theorem chain_energy (D a : ℕ) (hD : 4 ≤ D) (ha : 0 < a) :
    ∑ u, ∑ v, (if (chainG Γ1 p1 Γ2 p2 a (D-2)).Adj u v then (xv D a u - xv D a v) ^ 2 else 0)
      = 2 * ((Pc (a+1) 0 - ev (a+1) 0) ^ 2 + ∑ j ∈ range a, (((D:ℝ) - 2) *
          ((ev (a+1) j - mv D (a+1) j) ^ 2 + (mv D (a+1) j - tv D (a+1) j) ^ 2)
          + (tv D (a+1) j - Pc (a+1) (j+2)) ^ 2)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [inner_inl Γ1 p1 Γ2 p2 a (D-2) _ ha, inner_inr, Fintype.sum_option, inner_entry,
    inner_exit, inner_mid, xv, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ite_self, sum_const_zero, zero_add, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 2 ≤ D), Nat.cast_ofNat]
  simp only [Finset.sum_ite_eq', mem_univ, if_true, sum_add_distrib, sum_fin_val_eq 0 ha,
    sum_fin_succ_eq]
  have hB : (∑ x : Fin a, ∑ x_1 : Fin a, if (x_1:ℕ) + 1 = ↑x then
      (ev (a + 1) ↑x - tv D (a + 1) ↑x_1) ^ 2 else 0) =
      ∑ x : Fin a, if h : (x:ℕ) + 1 < a then (tv D (a + 1) ↑x - ev (a + 1) (↑x + 1)) ^ 2 else 0 := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_fin_succ_eq]; split_ifs <;> simp; ring
  have hAB : (∑ x : Fin a, if h : (x:ℕ) + 1 < a then (tv D (a + 1) ↑x - ev (a + 1) (↑x + 1)) ^ 2 else 0)
      + (∑ x : Fin a, if (x:ℕ) + 1 = a then (tv D (a + 1) ↑x - Pc (a + 1) (a + 1)) ^ 2 else 0)
      = ∑ j ∈ range a, (tv D (a + 1) j - Pc (a + 1) (j + 2)) ^ 2 := by
    rw [← sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun j => (tv D (a + 1) j - Pc (a + 1) (j + 2)) ^ 2)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : (x:ℕ) + 1 < a
    · rw [dif_pos h, if_neg (by omega)]; simp only [ev]; ring_nf
    · have h' : (x:ℕ) + 1 = a := by have := x.isLt; omega
      have : Pc (a+1) (a+1) = Pc (a+1) ((x:ℕ)+2) := by congr 1; omega
      rw [dif_neg h, if_pos h', this, zero_add]
  have hAC : (∑ x : Fin a, if h : (x:ℕ) + 1 < a then (tv D (a + 1) ↑x - ev (a + 1) (↑x + 1)) ^ 2 else 0)
      + (∑ x : Fin a, if (x:ℕ) + 1 = a then (Pc (a + 1) (a + 1) - tv D (a + 1) ↑x) ^ 2 else 0)
      = ∑ j ∈ range a, (tv D (a + 1) j - Pc (a + 1) (j + 2)) ^ 2 := by
    rw [← hAB]; congr 1; refine sum_congr rfl fun x _ => ?_; split_ifs <;> ring
  have hM : (∑ x : Fin a, ((D:ℝ) - 2) * (ev (a + 1) ↑x - mv D (a + 1) ↑x) ^ 2)
      + (∑ x : Fin a, ((D:ℝ) - 2) * (tv D (a + 1) ↑x - mv D (a + 1) ↑x) ^ 2)
      + (∑ x : Fin a, ((D:ℝ) - 2) * ((mv D (a + 1) ↑x - ev (a + 1) ↑x) ^ 2
          + (mv D (a + 1) ↑x - tv D (a + 1) ↑x) ^ 2))
      = 2 * ∑ j ∈ range a, ((D:ℝ) - 2) * ((ev (a + 1) j - mv D (a + 1) j) ^ 2
          + (mv D (a + 1) j - tv D (a + 1) j) ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => 2 * (((D:ℝ) - 2) * ((ev (a + 1) j - mv D (a + 1) j) ^ 2
          + (mv D (a + 1) j - tv D (a + 1) j) ^ 2)))]
    refine sum_congr rfl fun x _ => ?_; ring
  rw [hB]
  have e0 : (ev (a + 1) 0 - Pc (a + 1) 0) ^ 2 = (Pc (a + 1) 0 - ev (a + 1) 0) ^ 2 := by ring
  linarith

theorem chain_mass (D a : ℕ) (hD : 2 ≤ D) :
    ∑ u, xv (V1 := V1) (V2 := V2) D a u ^ 2 = (Fintype.card V1 : ℝ) + Fintype.card V2 +
      ∑ j ∈ range a, (ev (a+1) j ^ 2 + ((D:ℝ) - 2) * mv D (a+1) j ^ 2 + tv D (a+1) j ^ 2) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [xv, Fintype.sum_option, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pc_zero, Pc_top (a+1) (by omega)]
  rw [Nat.cast_sub hD, Nat.cast_ofNat,
    ← Fin.sum_univ_eq_sum_range (fun j => ev (a+1) j ^ 2 + ((D:ℝ) - 2) * mv D (a+1) j ^ 2
      + tv D (a+1) j ^ 2)]
  have : ∑ x : Fin a, (ev (a + 1) ↑x ^ 2 + (tv D (a + 1) ↑x ^ 2 + ((D:ℝ) - 2) * mv D (a + 1) ↑x ^ 2))
      = ∑ x : Fin a, (ev (a + 1) ↑x ^ 2 + ((D:ℝ) - 2) * mv D (a + 1) ↑x ^ 2 + tv D (a + 1) ↑x ^ 2) :=
    sum_congr rfl fun x _ => by ring
  rw [this]; ring

theorem chain_sum (D a : ℕ) (hD : 2 ≤ D) :
    ∑ u, xv (V1 := V1) (V2 := V2) D a u = -(Fintype.card V1 : ℝ) + Fintype.card V2 +
      ∑ j ∈ range a, (ev (a+1) j + ((D:ℝ) - 2) * mv D (a+1) j + tv D (a+1) j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [xv, Fintype.sum_option, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pc_zero, Pc_top (a+1) (by omega)]
  rw [Nat.cast_sub hD, Nat.cast_ofNat,
    ← Fin.sum_univ_eq_sum_range (fun j => ev (a+1) j + ((D:ℝ) - 2) * mv D (a+1) j
      + tv D (a+1) j)]
  have : ∑ x : Fin a, (ev (a + 1) ↑x + (tv D (a + 1) ↑x + ((D:ℝ) - 2) * mv D (a + 1) ↑x))
      = ∑ x : Fin a, (ev (a + 1) ↑x + ((D:ℝ) - 2) * mv D (a + 1) ↑x + tv D (a + 1) ↑x) :=
    sum_congr rfl fun x _ => by ring
  rw [this]; ring

lemma deg_real {W : Type} [Fintype W] (G : SimpleGraph W) (u : W) :
    (G.degree u : ℝ) = ∑ v, (if G.Adj u v then (1:ℝ) else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  push_cast
  exact ite_sum_congr _ _ _ _

lemma deg_entry (j : Fin a) :
    ((chainG Γ1 p1 Γ2 p2 a k).degree (.inr (.inl (j, none))) : ℝ) = k + 1 := by
  rw [deg_real, inner_entry]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  by_cases hj : (j:ℕ) = 0
  · rw [if_pos hj, sum_eq_zero]; · ring
    intro x _; rw [if_neg]; omega
  · rw [if_neg hj, Fintype.sum_eq_single ⟨(j:ℕ) - 1, by omega⟩]
    · rw [if_pos (by simp; omega)]; ring
    · intro x hx; rw [if_neg]; intro e; apply hx; ext; simp; omega

lemma deg_exit (j : Fin a) :
    ((chainG Γ1 p1 Γ2 p2 a k).degree (.inr (.inl (j, some none))) : ℝ) = k + 1 := by
  rw [deg_real, inner_exit, sum_fin_succ_eq]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  by_cases hj : (j:ℕ) + 1 < a
  · rw [dif_pos hj, if_neg (by omega)]; ring
  · rw [dif_neg hj, if_pos (by have := j.isLt; omega)]; ring

lemma deg_mid (j : Fin a) (i : Fin k) :
    ((chainG Γ1 p1 Γ2 p2 a k).degree (.inr (.inl (j, some (some i)))) : ℝ) = k + 1 := by
  rw [deg_real, inner_mid]
  have : ∑ i' : Fin k, (if i = i' then (0:ℝ) else 1) =
      ∑ i' : Fin k, (1 - if i = i' then (1:ℝ) else 0) :=
    sum_congr rfl (fun i' _ => by split_ifs <;> ring)
  rw [this, sum_sub_distrib, Fintype.sum_ite_eq]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

lemma deg_inl (w : V1) (ha : 0 < a) :
    ((chainG Γ1 p1 Γ2 p2 a k).degree (.inl w) : ℝ) = Γ1.degree w + (if w = p1 then 1 else 0) := by
  rw [deg_real, inner_inl _ _ _ _ _ _ w ha, deg_real]

lemma deg_inr (w : V2) (ha : 0 < a) :
    ((chainG Γ1 p1 Γ2 p2 a k).degree (.inr (.inr w)) : ℝ) = Γ2.degree w + (if w = p2 then 1 else 0) := by
  rw [deg_real, inner_inr, deg_real]
  have : ∑ x : Fin a, (if (x:ℕ) + 1 = a then (1:ℝ) else 0) = 1 := by
    rw [Fintype.sum_eq_single ⟨a - 1, by omega⟩]
    · simp only [Fin.val_mk]; rw [if_pos (by omega)]
    · intro x hx; rw [if_neg]; intro e; apply hx; ext; simp; omega
  rw [this]; ring

theorem chain_connected (hk : 0 < k) (ha : 0 < a) (h1 : Γ1.Connected) (h2 : Γ2.Connected) :
    (chainG Γ1 p1 Γ2 p2 a k).Connected := by
  set H := chainG Γ1 p1 Γ2 p2 a k
  let f1 : Γ1 →g H := ⟨Sum.inl, fun h => h⟩
  let f2 : Γ2 →g H := ⟨fun v => Sum.inr (Sum.inr v), fun h => h⟩
  have blk : ∀ (j : Fin a), H.Reachable (.inl p1) (.inr (.inl (j, none))) →
      ∀ o, H.Reachable (.inl p1) (.inr (.inl (j, o))) := by
    intro j hj o
    have hm : ∀ i, H.Reachable (.inl p1) (.inr (.inl (j, some (some i)))) := fun i =>
      hj.trans (SimpleGraph.Adj.reachable (by simp [H, chainG, cAdj, bAdj]))
    rcases o with _ | _ | i
    · exact hj
    · exact (hm ⟨0, hk⟩).trans (SimpleGraph.Adj.reachable (by simp [H, chainG, cAdj, bAdj]))
    · exact hm i
  have ent : ∀ (m : ℕ) (hm : m < a), H.Reachable (.inl p1) (.inr (.inl (⟨m, hm⟩, none))) := by
    intro m
    induction m with
    | zero => intro hm; exact SimpleGraph.Adj.reachable (by simp [H, chainG, cAdj])
    | succ m ih =>
      intro hm
      have := blk ⟨m, by omega⟩ (ih (by omega)) (some none)
      exact this.trans (SimpleGraph.Adj.reachable (by simp [H, chainG, cAdj]))
  have all : ∀ u, H.Reachable (.inl p1) u := by
    intro u
    rcases u with w | (⟨j, o⟩ | w)
    · exact ((h1.preconnected p1 w).map f1)
    · exact blk j (ent j.val j.isLt) o
    · have hp : H.Reachable (.inl p1) (.inr (.inr p2)) :=
        (blk ⟨a - 1, by omega⟩ (ent _ _) (some none)).trans
          (SimpleGraph.Adj.reachable (by simp [H, chainG, cAdj]; omega))
      exact hp.trans ((h2.preconnected p2 w).map f2)
  exact (SimpleGraph.connected_iff_exists_forall_reachable H).mpr ⟨.inl p1, all⟩

end chain
end OMA.P_arxiv_2212_03571_c2
end

-- Part PL05
section
namespace OMA.S_arxiv_2212_03571_c2

open Classical

open Finset

open Matrix

lemma spectralData {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hg : G.Connected) :
    (0 < mu G ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 ∧
      (G.lapMatrix ℝ) *ᵥ x = mu G • x) ∧
    ∀ x : Fin n → ℝ, (∑ i, x i = 0) →
      mu G * (∑ i, x i ^ 2) ≤
        (∑ i, ∑ j, if G.Adj i j then (x i - x j)^2 else 0) / 2 := by
  let A := G.lapMatrix ℝ
  let H := G.isHermitian_lapMatrix ℝ
  let I := Fin (Fintype.card (Fin n))
  let e : I ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let B := H.eigenvectorBasis.reindex e.symm
  let v (i : I) := ⇑(B i)
  let L := H.eigenvalues₀
  let k : I := ⟨n-2, by rw [Fintype.card_fin]; omega⟩
  let z : I := ⟨n-1, by rw [Fintype.card_fin]; omega⟩
  have hk : mu G = L k := by rw [mu, dif_pos hn]
  have hz : ∀ i : I, i ≤ z := by
    intro i
    have h : i.val < n := lt_of_lt_of_eq i.isLt (Fintype.card_fin n)
    rw [Fin.le_iff_val_le_val]
    show i.val ≤ n-1
    omega
  have kz : k ≠ z := by
    intro h
    have : n-2 = n-1 := congrArg Fin.val h
    omega
  have eqL (i : I) : H.eigenvalues (e i) = L i := by
    change H.eigenvalues₀ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have eig (i : I) : A *ᵥ v i = L i • v i := by
    dsimp [v, B]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, H.mulVec_eigenvectorBasis, eqL]
  have nn (i : I) : 0 ≤ L i := by
    rw [← eqL]
    exact (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg _
  have ortho (i j : I) : v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have h := (orthonormal_iff_ite.mp B.orthonormal) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    show (B i).ofLp ⬝ᵥ (B j).ofLp = _
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at h
      rw [if_pos rfl]
      exact h
    · rw [if_neg (Ne.symm hij)] at h
      rw [if_neg hij]
      exact h
  have nz (i : I) : v i ≠ 0 := by
    intro h
    simpa [h] using ortho i i
  have nonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have zero : L z = 0 := by
    have h := G.det_lapMatrix_eq_zero
    rw [H.det_eq_prod_eigenvalues] at h
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h
    have h1 := H.eigenvalues₀_antitone (hz (e.symm j))
    have h2 : L (e.symm j) = 0 := by rw [← eqL, Equiv.apply_symm_apply]; exact hj
    exact le_antisymm (h1.trans (le_of_eq h2)) (nn z)
  have const (i : I) (h : L i = 0) : ∀ u, v i u = v i ⟨0, by omega⟩ := by
    have hz' : A *ᵥ v i = 0 := by rw [eig, h, zero_smul]
    exact fun u => G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hz' u _ (hg u _)
  have dotZero (i : I) (h : L i = 0) (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
      x ⬝ᵥ v i = 0 := by
    simp only [dotProduct, const i h, ← sum_mul, hx, zero_mul]
  have pos : 0 < L k := by
    refine (nn k).lt_of_ne ?_
    intro h
    have vk : v k ⬝ᵥ v k = 1 := by simp [ortho]
    have vzero : ∑ i, v k i = 0 := by
      have h0 := ortho k z
      rw [if_neg kz] at h0
      have hnz : v z ⟨0, by omega⟩ ≠ 0 := by
        intro hz'
        apply nz z
        funext i
        exact (const z zero i).trans hz'
      simp only [dotProduct, const z zero, ← sum_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right hnz
    exact one_ne_zero (vk.symm.trans (dotZero k h.symm _ vzero))
  have sym (x y : Fin n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    have h := dotProduct_transpose_mulVec A x y
    rw [(G.isSymm_lapMatrix ℝ).eq] at h
    exact h
  constructor
  · rw [hk]
    refine ⟨pos, v k, nz k, ?_, eig k⟩
    have h := sym (fun _ => 1) (v k)
    rw [eig, G.lapMatrix_mulVec_const_eq_zero, dotProduct_zero, dotProduct_smul] at h
    simpa [dotProduct] using (mul_eq_zero.mp h).resolve_left pos.ne'
  · intro x hx
    have expn (y : Fin n → ℝ) : ∑ i : I, (x ⬝ᵥ v i) * (y ⬝ᵥ v i) = x ⬝ᵥ y := by
      have h := B.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] at h
      simpa only [v, dotProduct_comm] using h
    rw [hk, ← G.lapMatrix_toLinearMap₂' ℝ, Matrix.toLinearMap₂'_apply',
      ← expn (A *ᵥ x), show (∑ i, x i ^ 2) = x ⬝ᵥ x by simp [dotProduct, pow_two],
      ← expn x, mul_sum]
    apply sum_le_sum
    intro i _
    rw [dotProduct_comm (A *ᵥ x), sym, eig, dotProduct_smul, smul_eq_mul]
    by_cases hi : i = z
    · subst i
      rw [dotZero z zero x hx]
      simp
    have ik : i ≤ k := by
      have hi' := (lt_of_le_of_ne (hz i) hi)
      exact Fin.le_iff_val_le_val.mpr (show i.val ≤ n-2 by
        have : i.val < n-1 := hi'
        omega)
    rw [mul_left_comm (x ⬝ᵥ v i)]
    exact mul_le_mul_of_nonneg_right (H.eigenvalues₀_antitone ik) (mul_self_nonneg _)

lemma eigData {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hg : G.Connected) :
    0 < mu G ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∑ i, x i = 0 ∧
      (G.lapMatrix ℝ) *ᵥ x = mu G • x := (spectralData G hn hg).1

lemma rayleigh {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hg : G.Connected) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    mu G * (∑ i, x i ^ 2) ≤
      (∑ i, ∑ j, if G.Adj i j then (x i - x j)^2 else 0) / 2 :=
  (spectralData G hn hg).2 x hx

end OMA.S_arxiv_2212_03571_c2
end

-- Part P17
section
/-! Lane 2, part 17: from the chain on its own vertex type to a graph on Fin n; S14a. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Finset Classical

theorem chain_mu {V1 V2 : Type} [Fintype V1] [Fintype V2] (Γ1 : SimpleGraph V1) (p1 : V1)
    (Γ2 : SimpleGraph V2) (p2 : V2) (h1 : Γ1.Connected) (h2 : Γ2.Connected) (D a n : ℕ)
    (hD : 4 ≤ D) (ha : D + 9 ≤ a)
    (hs1 : D ≤ Fintype.card V1) (hs1' : Fintype.card V1 ≤ 2 * D)
    (hs2 : D ≤ Fintype.card V2) (hs2' : Fintype.card V2 ≤ 2 * D)
    (hn : n = Fintype.card V1 + Fintype.card V2 + D * a) (e : CT V1 V2 a (D-2) ≃ Fin n) :
    OMA.S_arxiv_2212_03571_c2.mu ((chainG Γ1 p1 Γ2 p2 a (D-2)).comap e.symm) ≤
      (1 + 20 * (D:ℝ) ^ 2 / n) * (((D:ℝ) - 2) * (2 - 2 * cos (π / n))) := by
  set H := chainG Γ1 p1 Γ2 p2 a (D-2) with hH
  set G := H.comap e.symm with hG
  have hHc : H.Connected := chain_connected Γ1 p1 Γ2 p2 a (D-2) (by omega) (by omega) h1 h2
  have hGc : G.Connected := (SimpleGraph.Iso.comap e.symm H).connected_iff.mpr hHc
  have hn2 : 2 ≤ n := by omega
  have hcard : Fintype.card (CT V1 V2 a (D-2)) = n := by
    simpa using (Fintype.card_congr e)
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set S := ∑ u, xv (V1 := V1) (V2 := V2) D a u with hS
  set y : Fin n → ℝ := fun i => xv D a (e.symm i) - S / n with hy
  have hy0 : ∑ i, y i = 0 := by
    rw [hy, ← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, sum_sub_distrib, sum_const, card_univ, hcard,
      nsmul_eq_mul]
    field_simp; ring
  have hr := OMA.S_arxiv_2212_03571_c2.rayleigh G hn2 hGc y hy0
  have hE : (∑ i, ∑ j, if G.Adj i j then (y i - y j) ^ 2 else 0) =
      ∑ u, ∑ v, (if H.Adj u v then (xv D a u - xv D a v) ^ 2 else 0) := by
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun v _ => ?_
    have hadj : G.Adj (e u) (e v) ↔ H.Adj u v := by
      simp [hG]
    by_cases h : H.Adj u v
    · rw [if_pos (hadj.mpr h), if_pos h]; simp [hy]
    · rw [if_neg (fun h' => h (hadj.mp h')), if_neg h]
  have hM : ∑ i, y i ^ 2 = ∑ u, xv (V1 := V1) (V2 := V2) D a u ^ 2 - S ^ 2 / n := by
    rw [hy, ← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, hcard, nsmul_eq_mul, ← sum_mul, ← mul_sum]
    rw [← hS]; field_simp; ring
  have hr2 : OMA.S_arxiv_2212_03571_c2.mu G * ∑ i, y i ^ 2 ≤
      (∑ u, ∑ v, (if H.Adj u v then (xv D a u - xv D a v) ^ 2 else 0)) / 2 := by
    rw [← hE]; convert hr
  rw [chain_energy Γ1 p1 Γ2 p2 D a hD (by omega), hM, chain_mass D a (by omega), hS,
    chain_sum D a (by omega)] at hr2
  apply chain_alg D a n _ _ hD ha hs1 hs1' hs2 hs2' hn
  linarith

lemma top_degree_ge (s : ℕ) (w : Fin s) [Fintype ((⊤ : SimpleGraph (Fin s)).neighborSet w)] :
    ((⊤ : SimpleGraph (Fin s)).degree w : ℝ) = (s:ℝ) - 1 := by
  have := SimpleGraph.IsRegularOfDegree.top (V := Fin s) w
  have hs : 1 ≤ s := by have := w.isLt; omega
  rw [Fintype.card_fin] at this
  have h2 : ((⊤ : SimpleGraph (Fin s)).degree w) = s - 1 := by convert this
  rw [h2, Nat.cast_sub hs]; simp

theorem chain_mindeg (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), G ∈ OMA.S_arxiv_2212_03571_c2.family d false n ∧
      OMA.S_arxiv_2212_03571_c2.mu G ≤
        (1 + C / n) * (((d : ℝ) - 1) * (2 - 2 * Real.cos (Real.pi / n))) := by
  refine ⟨20 * ((d:ℝ) + 1) ^ 2, by positivity, (d + 1) * (d + 12), fun n hn => ?_⟩
  set D := d + 1 with hDdef
  have hD : 4 ≤ D := by omega
  have hDpos : 0 < D := by omega
  set r := n % D with hr
  set q := n / D with hq
  have hrD : r < D := Nat.mod_lt _ hDpos
  have hnqr : n = D * q + r := (Nat.div_add_mod n D).symm
  have hq11 : D + 11 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hDpos]; nlinarith
  set a := q - 2 with ha
  have hn' : n = Fintype.card (Fin (D + r)) + Fintype.card (Fin D) + D * a := by
    simp only [Fintype.card_fin]
    rw [hnqr, ha, Nat.mul_sub, mul_comm D 2]
    have : 2 * D ≤ D * q := by nlinarith
    omega
  have hcard : Fintype.card (CT (Fin (D + r)) (Fin D) a (D - 2)) = n := by
    simp only [CT, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [hn']; simp only [Fintype.card_fin]
    have : D - 2 + 1 + 1 = D := by omega
    rw [this]; ring
  let e := Fintype.equivFinOfCardEq hcard
  let p1 : Fin (D + r) := ⟨0, by omega⟩
  let p2 : Fin D := ⟨0, by omega⟩
  set H := chainG (⊤ : SimpleGraph (Fin (D + r))) p1 (⊤ : SimpleGraph (Fin D)) p2 a (D - 2) with hH
  set G := H.comap e.symm with hG
  have hHc : H.Connected :=
    chain_connected _ p1 _ p2 a (D - 2) (by omega) (by omega)
      (SimpleGraph.connected_top) (SimpleGraph.connected_top)
  have hGc : G.Connected := (SimpleGraph.Iso.comap e.symm H).connected_iff.mpr hHc
  have hHmin : H.minDegree = d := by
    apply le_antisymm
    · have hm := deg_mid (⊤ : SimpleGraph (Fin (D + r))) p1 (⊤ : SimpleGraph (Fin D)) p2 a (D - 2)
        ⟨0, by omega⟩ ⟨0, by omega⟩
      have : H.degree (.inr (.inl (⟨0, by omega⟩, some (some ⟨0, by omega⟩)))) = d := by
        have h' : ((H.degree (.inr (.inl (⟨0, by omega⟩, some (some ⟨0, by omega⟩))))) : ℝ)
            = ((d:ℕ):ℝ) := by
          rw [hH, hm]; push_cast [Nat.cast_sub (by omega : 2 ≤ D)]; rw [hDdef]; push_cast; ring
        exact_mod_cast h'
      rw [← this]; exact SimpleGraph.minDegree_le_degree _ _
    · apply SimpleGraph.le_minDegree_of_forall_le_degree
      intro u
      have key : (d:ℝ) ≤ H.degree u := by
        rcases u with w | (⟨j, o⟩ | w)
        · rw [hH, deg_inl _ _ _ _ _ _ w (by omega), top_degree_ge]
          have hDr : (D:ℝ) = d + 1 := by rw [hDdef]; push_cast; ring
          push_cast; split_ifs <;> linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
        · rcases o with _ | _ | i
          · rw [hH, deg_entry]; push_cast [Nat.cast_sub (by omega : 2 ≤ D)]; rw [hDdef]; push_cast
            linarith
          · rw [hH, deg_exit]; push_cast [Nat.cast_sub (by omega : 2 ≤ D)]; rw [hDdef]; push_cast
            linarith
          · rw [hH, deg_mid]; push_cast [Nat.cast_sub (by omega : 2 ≤ D)]; rw [hDdef]; push_cast
            linarith
        · rw [hH, deg_inr _ _ _ _ _ _ w (by omega), top_degree_ge]
          have hDr : (D:ℝ) = d + 1 := by rw [hDdef]; push_cast; ring
          split_ifs <;> linarith
      exact_mod_cast key
  have hGmin : G.minDegree = d := by
    rw [← hHmin]; exact (SimpleGraph.Iso.comap e.symm H).minDegree_eq
  refine ⟨G, ⟨hGc, by convert hGmin, fun h => absurd h (by simp)⟩, ?_⟩
  have hmu := chain_mu (⊤ : SimpleGraph (Fin (D + r))) p1 (⊤ : SimpleGraph (Fin D)) p2
    (SimpleGraph.connected_top) (SimpleGraph.connected_top) D a n hD (by omega)
    (by simp) (by simp; omega) (by simp) (by simp; omega) hn' e
  have e1 : ((D:ℝ) - 2) = (d:ℝ) - 1 := by rw [hDdef]; push_cast; ring
  have e2 : (20 * (D:ℝ) ^ 2) = 20 * ((d:ℝ) + 1) ^ 2 := by rw [hDdef]; push_cast; ring
  rw [e1, e2] at hmu
  exact hmu

end OMA.P_arxiv_2212_03571_c2
end

-- Part P18
section
/-! Lane 2, part 18: an odd end gadget, d-regular except one port of degree d-1. -/

namespace OMA.P_arxiv_2212_03571_c2
open Finset Classical

/-- Jump set: residues 1..h and N-h..N-1. -/
def jmp (h N x : ℕ) : Prop := (1 ≤ x ∧ x ≤ h) ∨ (N - h ≤ x ∧ x < N)

lemma fin_sub_val {N : ℕ} [NeZero N] (u v : Fin N) :
    ((v - u : Fin N) : ℕ) = if (u:ℕ) ≤ v then (v:ℕ) - u else N + v - u := by
  rw [Fin.sub_def]
  simp only
  have hu := u.isLt; have hv := v.isLt
  split_ifs with h
  · rw [show N - (u:ℕ) + v = (v - u) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma fin_add_val {N : ℕ} [NeZero N] (u w : Fin N) (h : (u:ℕ) + w < N) :
    ((u + w : Fin N) : ℕ) = u + w := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

/-- The matching partner of a non-port vertex. -/
def sig (m : ℕ) (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if (u:ℕ) ≤ m then u + ⟨m, by omega⟩ else u - ⟨m, by omega⟩

lemma sig_val (m : ℕ) (u : Fin (2 * m + 1)) :
    ((sig m u : Fin (2*m+1)) : ℕ) = if (u:ℕ) ≤ m then (u:ℕ) + m else (u:ℕ) - m := by
  unfold sig
  split_ifs with h
  · exact fin_add_val _ _ (by simp; omega)
  · rw [fin_sub_val]; simp; omega

def gadget (h m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := u ≠ v ∧ (jmp h (2*m+1) ((v - u : Fin (2*m+1)) : ℕ) ∨ (u ≠ 0 ∧ v = sig m u))
  symm := ⟨by
    intro u v ⟨hne, hj⟩
    refine ⟨hne.symm, ?_⟩
    have hu := u.isLt; have hv := v.isLt
    have hne' : (u:ℕ) ≠ v := fun e => hne (Fin.ext e)
    rcases hj with hj | ⟨hu0, rfl⟩
    · left
      rw [fin_sub_val] at hj ⊢
      unfold jmp at hj ⊢
      split_ifs at hj ⊢ <;> omega
    · right
      have hs := sig_val m u
      constructor
      · intro e; rw [e] at hs; simp at hs
        have : (u:ℕ) ≠ 0 := fun e' => hu0 (Fin.ext e')
        split_ifs at hs <;> omega
      · apply Fin.ext
        rw [sig_val, hs]
        have : (u:ℕ) ≠ 0 := fun e' => hu0 (Fin.ext e')
        split_ifs <;> omega⟩
  loopless := ⟨fun u h => h.1 rfl⟩

variable (h m : ℕ)

lemma jmp_count (hh : h < m) :
    ∑ i ∈ range (2 * m + 1), (if jmp h (2*m+1) i then (1:ℝ) else 0) = 2 * h := by
  rw [Finset.sum_boole]
  have : (range (2 * m + 1)).filter (jmp h (2*m+1)) = Icc 1 h ∪ Ico (2*m+1-h) (2*m+1) := by
    ext i; simp [jmp]; omega
  have hd : Disjoint (Icc 1 h) (Ico (2*m+1-h) (2*m+1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
  rw [this, card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Ico]
  have e : (h + 1 - 1) + (2*m+1 - (2*m+1-h)) = 2 * h := by omega
  rw [e]; push_cast; ring

lemma sig_diff (u : Fin (2 * m + 1)) :
    ((sig m u - u : Fin (2*m+1)) : ℕ) = if (u:ℕ) ≤ m then m else m + 1 := by
  rw [fin_sub_val, sig_val]
  have := u.isLt
  split_ifs <;> omega

lemma sig_not_jmp (hh : h < m) (u : Fin (2 * m + 1)) :
    ¬ jmp h (2*m+1) ((sig m u - u : Fin (2*m+1)) : ℕ) := by
  rw [sig_diff]; unfold jmp; split_ifs <;> omega

lemma sig_ne (hm : 0 < m) (u : Fin (2 * m + 1)) : sig m u ≠ u := by
  intro e
  have hs := sig_val m u
  rw [e] at hs
  have hu := u.isLt
  split_ifs at hs <;> omega

lemma gadget_deg (hh : h < m) (u : Fin (2 * m + 1)) :
    ((gadget h m).degree u : ℝ) = 2 * h + (if u = 0 then 0 else 1) := by
  rw [deg_real]
  have hm : 0 < m := by omega
  have pw : ∀ v, (if (gadget h m).Adj u v then (1:ℝ) else 0) =
      (if jmp h (2*m+1) ((v - u : Fin (2*m+1)) : ℕ) then 1 else 0) +
        (if v = sig m u then (if u = 0 then 0 else 1) else 0) := by
    intro v
    by_cases hv : v = sig m u
    · have hJ := sig_not_jmp h m hh u
      rw [← hv] at hJ
      have hne : u ≠ v := by rw [hv]; exact (sig_ne m hm u).symm
      by_cases hu : u = 0
      · have : ¬ (gadget h m).Adj u v := by
          rintro ⟨_, hJ' | ⟨hu', _⟩⟩
          · exact hJ hJ'
          · exact hu' hu
        rw [if_neg this, if_neg hJ, if_pos hv, if_pos hu]; ring
      · have : (gadget h m).Adj u v := ⟨hne, Or.inr ⟨hu, hv⟩⟩
        rw [if_pos this, if_neg hJ, if_pos hv, if_neg hu]; ring
    · by_cases hJ : jmp h (2*m+1) ((v - u : Fin (2*m+1)) : ℕ)
      · have hne : u ≠ v := by
          rintro rfl; simp [jmp] at hJ; omega
        have : (gadget h m).Adj u v := ⟨hne, Or.inl hJ⟩
        rw [if_pos this, if_pos hJ, if_neg hv]; ring
      · have : ¬ (gadget h m).Adj u v := by
          rintro ⟨_, hJ' | ⟨_, hv'⟩⟩
          · exact hJ hJ'
          · exact hv hv'
        rw [if_neg this, if_neg hJ, if_neg hv]; ring
  rw [sum_congr rfl fun v _ => pw v, sum_add_distrib, Fintype.sum_ite_eq']
  have hre : ∑ v : Fin (2*m+1), (if jmp h (2*m+1) ((v - u : Fin (2*m+1)) : ℕ) then (1:ℝ) else 0)
      = ∑ w : Fin (2*m+1), (if jmp h (2*m+1) (w : ℕ) then (1:ℝ) else 0) := by
    refine (Fintype.sum_equiv (Equiv.addLeft u)
      (fun w => if jmp h (2*m+1) (w : ℕ) then (1:ℝ) else 0)
      (fun v => if jmp h (2*m+1) ((v - u : Fin (2*m+1)) : ℕ) then (1:ℝ) else 0) ?_).symm
    intro w; simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [hre, Fin.sum_univ_eq_sum_range (fun i => if jmp h (2*m+1) i then (1:ℝ) else 0),
    jmp_count h m hh]

lemma gadget_connected (h1 : 1 ≤ h) (hh : h < m) : (gadget h m).Connected := by
  have step : ∀ k (hk : k + 1 < 2 * m + 1),
      (gadget h m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    refine ⟨fun e => by simp [Fin.ext_iff] at e, Or.inl ?_⟩
    rw [fin_sub_val]; simp only [Fin.val_mk]; unfold jmp
    split_ifs <;> omega
  have all : ∀ k (hk : k < 2 * m + 1), (gadget h m).Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (step k hk).reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨0, fun v => all v.val v.isLt⟩

end OMA.P_arxiv_2212_03571_c2
end

-- Part P19
section
/-! Lane 2, part 19: S14b, chains for odd regular degree. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Finset Classical

theorem chain_oddreg (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → Even (n * d) →
    ∃ G : SimpleGraph (Fin n), G ∈ OMA.S_arxiv_2212_03571_c2.family d true n ∧
      OMA.S_arxiv_2212_03571_c2.mu G ≤
        (1 + C / n) * (((d : ℝ) - 1) * (2 - 2 * Real.cos (Real.pi / n))) := by
  refine ⟨20 * ((d:ℝ) + 1) ^ 2, by positivity, (d + 1) * (d + 13), fun n hn hev => ?_⟩
  obtain ⟨h, rfl⟩ := hodd
  have hh1 : 1 ≤ h := by omega
  set D := 2 * h + 1 + 1 with hDdef
  have hD : 4 ≤ D := by omega
  have hDpos : 0 < D := by omega
  have hnev : Even n := by
    rcases Nat.even_mul.mp hev with h' | h'
    · exact h'
    · exact absurd h' (by rw [Nat.not_even_iff_odd]; exact ⟨h, rfl⟩)
  obtain ⟨k, hk⟩ := hnev
  have hn2 : 2 * D + 2 ≤ n := by nlinarith
  set n' := n - (2 * D + 2) with hn'
  set r := n' % D with hr
  set q := n' / D with hq
  have hrD : r < D := Nat.mod_lt _ hDpos
  have hnqr : n' = D * q + r := (Nat.div_add_mod n' D).symm
  have hDq : D * q = 2 * ((h + 1) * q) := by rw [hDdef]; ring
  have hreven : r % 2 = 0 := by omega
  have hq9 : D + 9 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hDpos]
    have h1 : D * (D + 12) ≤ n := by
      calc D * (D + 12) = (2 * h + 1 + 1) * (2 * h + 1 + 13) := by rw [hDdef]
        _ ≤ n := hn
    have h2 : n' + (2 * D + 2) = n := by omega
    nlinarith
  set m1 := h + 1 + r / 2 with hm1
  set m2 := h + 1 with hm2
  have hc1 : Fintype.card (Fin (2 * m1 + 1)) = D + 1 + r := by simp; omega
  have hc2 : Fintype.card (Fin (2 * m2 + 1)) = D + 1 := by simp; omega
  have hn'' : n = Fintype.card (Fin (2 * m1 + 1)) + Fintype.card (Fin (2 * m2 + 1)) + D * q := by
    rw [hc1, hc2]; omega
  have hcard : Fintype.card (CT (Fin (2 * m1 + 1)) (Fin (2 * m2 + 1)) q (D - 2)) = n := by
    simp only [CT, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [hn'']; simp only [Fintype.card_fin]
    have : D - 2 + 1 + 1 = D := by omega
    rw [this]; ring
  let e := Fintype.equivFinOfCardEq hcard
  set H := chainG (gadget h m1) 0 (gadget h m2) 0 q (D - 2) with hH
  set G := H.comap e.symm with hG
  have hHc : H.Connected :=
    chain_connected _ 0 _ 0 q (D - 2) (by omega) (by omega)
      (gadget_connected h m1 hh1 (by omega)) (gadget_connected h m2 hh1 (by omega))
  have hGc : G.Connected := (SimpleGraph.Iso.comap e.symm H).connected_iff.mpr hHc
  have hHreg : ∀ u, H.degree u = 2 * h + 1 := by
    intro u
    have key : (H.degree u : ℝ) = 2 * h + 1 := by
      rcases u with w | (⟨j, o⟩ | w)
      · rw [hH, deg_inl _ _ _ _ _ _ w (by omega), gadget_deg h m1 (by omega)]
        split_ifs <;> ring
      · have hD2 : ((D - 2 : ℕ) : ℝ) = 2 * h := by
          rw [Nat.cast_sub (by omega), hDdef]; push_cast; ring
        rcases o with _ | _ | i
        · rw [hH, deg_entry, hD2]
        · rw [hH, deg_exit, hD2]
        · rw [hH, deg_mid, hD2]
      · rw [hH, deg_inr _ _ _ _ _ _ w (by omega), gadget_deg h m2 (by omega)]
        split_ifs <;> ring
    exact_mod_cast key
  have hGreg : G.IsRegularOfDegree (2 * h + 1) := by
    intro i
    rw [← (SimpleGraph.Iso.comap e.symm H).degree_eq i]
    exact hHreg _
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hGmin : G.minDegree = 2 * h + 1 := hGreg.minDegree_eq
  refine ⟨G, ⟨hGc, by convert hGmin, fun _ => by convert hGreg⟩, ?_⟩
  have hmu := chain_mu (gadget h m1) 0 (gadget h m2) 0
    (gadget_connected h m1 hh1 (by omega)) (gadget_connected h m2 hh1 (by omega)) D q n hD hq9
    (by rw [hc1]; omega) (by rw [hc1]; omega) (by rw [hc2]; omega) (by rw [hc2]; omega) hn'' e
  have e1 : ((D:ℝ) - 2) = ((2 * h + 1 : ℕ) : ℝ) - 1 := by rw [hDdef]; push_cast; ring
  have e2 : (20 * (D:ℝ) ^ 2) = 20 * (((2 * h + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    rw [hDdef]; push_cast; ring
  rw [e1, e2] at hmu
  exact hmu

end OMA.P_arxiv_2212_03571_c2
end

-- Part P1
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Rank data: an ordered eigenvector `x` of a graph whose vertices are the ranks `0, ..., n-1`. -/
structure RD where
  n : ℕ
  adj : ℕ → ℕ → Prop
  x : ℕ → ℝ
  μ : ℝ
  symm : ∀ u v, adj u v → adj v u
  irr : ∀ u, ¬ adj u u
  rng : ∀ u v, adj u v → u < n ∧ v < n
  mono : ∀ u v, u ≤ v → v < n → x u ≤ x v
  eig : ∀ u < n, ∑ v ∈ range n, (if adj u v then x u - x v else 0) = μ * x u
  sum0 : ∑ u ∈ range n, x u = 0

namespace RD

variable (R : RD)

/-- Number of ordered adjacent pairs `(u, v)` with `P u` and `Q v`. -/
noncomputable def E (P Q : ℕ → Prop) : ℝ :=
  ∑ u ∈ range R.n, ∑ v ∈ range R.n, if R.adj u v ∧ P u ∧ Q v then (1 : ℝ) else 0

/-- Cut size of the cut before rank `i`. -/
noncomputable def q (i : ℕ) : ℝ := R.E (fun u => u < i) (fun v => i ≤ v)

/-- Cut kernel. -/
noncomputable def K (i j : ℕ) : ℝ := R.E (fun u => u < min i j) (fun v => max i j ≤ v)

/-- Negative prefix sums. -/
noncomputable def V (i : ℕ) : ℝ := -∑ j ∈ range i, R.x j

/-- Gaps. -/
noncomputable def y (j : ℕ) : ℝ := R.x j - R.x (j - 1)

/-- Degree. -/
noncomputable def deg (w : ℕ) : ℝ := ∑ v ∈ range R.n, if R.adj w v then (1 : ℝ) else 0

lemma E_nonneg (P Q : ℕ → Prop) : 0 ≤ R.E P Q := by
  unfold E; apply sum_nonneg; intro u _; apply sum_nonneg; intro v _; split_ifs <;> norm_num

lemma E_mono (P Q P' Q' : ℕ → Prop) (hP : ∀ u, P u → P' u) (hQ : ∀ v, Q v → Q' v) :
    R.E P Q ≤ R.E P' Q' := by
  unfold E; apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
  by_cases h : R.adj u v ∧ P u ∧ Q v
  · rw [if_pos h, if_pos ⟨h.1, hP _ h.2.1, hQ _ h.2.2⟩]
  · rw [if_neg h]; split_ifs <;> norm_num

lemma E_symm (P Q : ℕ → Prop) : R.E P Q = R.E Q P := by
  unfold E; rw [sum_comm]; apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : R.adj v u ∧ P v ∧ Q u
  · rw [if_pos h, if_pos ⟨R.symm _ _ h.1, h.2.2, h.2.1⟩]
  · rw [if_neg h, if_neg]; intro h'; exact h ⟨R.symm _ _ h'.1, h'.2.2, h'.2.1⟩

lemma y_nonneg {j : ℕ} (hj : 1 ≤ j) (hjn : j < R.n) : 0 ≤ R.y j := by
  unfold y; have := R.mono (j - 1) j (by omega) hjn; linarith

lemma K_nonneg (i j : ℕ) : 0 ≤ R.K i j := R.E_nonneg _ _

lemma K_symm (i j : ℕ) : R.K i j = R.K j i := by
  unfold K; rw [min_comm, max_comm]

lemma K_diag (i : ℕ) : R.K i i = R.q i := by
  unfold K q; simp

lemma V_zero : R.V 0 = 0 := by simp [V]

lemma V_n : R.V R.n = 0 := by simp [V, R.sum0]

lemma V_succ (i : ℕ) : R.V (i + 1) = R.V i - R.x i := by
  simp [V, sum_range_succ]; ring

/-- Telescoping of gaps. -/
lemma sub_eq_sum_y {u v : ℕ} (huv : u ≤ v) :
    R.x v - R.x u = ∑ j ∈ Ico (u + 1) (v + 1), R.y j := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    rw [sum_Ico_succ_top (by omega), ← ih]; simp [y]

lemma sum_lt_split (i : ℕ) (f : ℕ → ℕ → ℝ) (hi : i ≤ R.n) :
    ∑ v ∈ range R.n, f i v = ∑ v ∈ range i, f i v + ∑ v ∈ Ico i R.n, f i v := by
  rw [sum_range_add_sum_Ico _ hi]

/-- The flux identity: the kernel applied to the gaps is `μ V`. -/
lemma flux (i : ℕ) (hi : i ≤ R.n) :
    ∑ j ∈ Ico 1 R.n, R.K i j * R.y j = R.μ * R.V i := by
  set F : ℕ → ℕ → ℝ := fun u v =>
    if R.adj u v ∧ u < i ∧ i ≤ v then R.x v - R.x u else 0 with hF
  -- Claim B
  have hB : ∑ u ∈ range R.n, ∑ v ∈ range R.n, F u v = ∑ j ∈ Ico 1 R.n, R.K i j * R.y j := by
    have hpt : ∀ u ∈ range R.n, ∀ v ∈ range R.n, F u v = ∑ j ∈ Ico 1 R.n,
        (if R.adj u v ∧ u < min i j ∧ max i j ≤ v then R.y j else 0) := by
      intro u hu v hv
      simp only [mem_range] at hu hv
      simp only [hF]
      by_cases h : R.adj u v ∧ u < i ∧ i ≤ v
      · rw [if_pos h, R.sub_eq_sum_y (by omega), ← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext j; simp only [mem_Ico, mem_filter, lt_min_iff, max_le_iff]
        constructor
        · intro hj; exact ⟨⟨by omega, by omega⟩, h.1, ⟨by omega, by omega⟩, by omega, by omega⟩
        · intro hj; omega
      · rw [if_neg h]; symm; apply sum_eq_zero; intro j _; rw [if_neg]
        intro h'; apply h; refine ⟨h'.1, lt_of_lt_of_le h'.2.1 (min_le_left _ _),
          le_trans (le_max_left _ _) h'.2.2⟩
    rw [sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => hpt u hu v hv))]
    rw [sum_congr rfl (fun u _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    unfold K E; rw [sum_mul]; apply sum_congr rfl; intro u _; rw [sum_mul]
    apply sum_congr rfl; intro v _; split_ifs <;> simp
  -- Claim A
  have hA : ∑ u ∈ range R.n, ∑ v ∈ range R.n, F u v = R.μ * R.V i := by
    have h1 : ∑ u ∈ range R.n, (if u < i then (1:ℝ) else 0) *
        ∑ v ∈ range R.n, (if R.adj u v then R.x u - R.x v else 0) = - (R.μ * R.V i) := by
      rw [sum_congr rfl (fun u hu => by rw [R.eig u (by simpa using hu)])]
      have : (range R.n).filter (fun u => u < i) = range i := by
        ext u; simp only [mem_filter, mem_range]; omega
      simp only [V, mul_neg, neg_neg, mul_sum]
      rw [← this, sum_filter]; apply sum_congr rfl; intro u _; split_ifs <;> ring
    set G : ℕ → ℕ → ℝ := fun u v =>
      if R.adj u v ∧ u < i ∧ v < i then R.x u - R.x v else 0 with hG
    have h2 : ∀ u, (if u < i then (1:ℝ) else 0) *
        ∑ v ∈ range R.n, (if R.adj u v then R.x u - R.x v else 0) =
        ∑ v ∈ range R.n, (G u v - F u v) := by
      intro u; rw [mul_sum]; apply sum_congr rfl; intro v _
      simp only [hG, hF]
      by_cases hu : u < i <;> by_cases hv : v < i <;> by_cases ha : R.adj u v
      all_goals first
        | (have hv2 : ¬ i ≤ v := by omega
           simp [hu, hv, ha, hv2])
        | (have hv2 : i ≤ v := by omega
           simp [hu, hv, ha, hv2]; try ring)
    have h3 : ∑ u ∈ range R.n, ∑ v ∈ range R.n, G u v = 0 := by
      have hs : ∑ u ∈ range R.n, ∑ v ∈ range R.n, G u v =
          -∑ u ∈ range R.n, ∑ v ∈ range R.n, G u v := by
        conv_lhs => rw [sum_comm]
        rw [← sum_neg_distrib]; apply sum_congr rfl; intro u _
        rw [← sum_neg_distrib]; apply sum_congr rfl; intro v _
        simp only [hG]
        by_cases h : R.adj v u ∧ v < i ∧ u < i
        · rw [if_pos h, if_pos ⟨R.symm _ _ h.1, h.2.2, h.2.1⟩]; ring
        · rw [if_neg h, if_neg]; · ring
          intro h'; exact h ⟨R.symm _ _ h'.1, h'.2.2, h'.2.1⟩
      linarith
    simp_rw [h2, sum_sub_distrib] at h1
    linarith
  rw [← hB, hA]

/-- `∑ x² = ∑ V y`. -/
lemma norm_eq (hn : 1 ≤ R.n) :
    ∑ i ∈ range R.n, R.x i ^ 2 = ∑ j ∈ Ico 1 R.n, R.V j * R.y j := by
  have key : ∀ m, 1 ≤ m → ∑ j ∈ Ico 1 m, R.V j * R.y j =
      ∑ i ∈ range m, R.x i ^ 2 + R.V m * R.x (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [V]; ring
    | succ m hm ih =>
      rw [sum_Ico_succ_top (by omega), ih, sum_range_succ]
      simp only [y, Nat.add_sub_cancel]
      rw [R.V_succ]; ring
  rw [key R.n hn, R.V_n]; ring

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P2
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Averages of the first terms of a nonincreasing sequence decrease. -/
lemma chord (D : ℕ → ℝ) (q : ℕ) (hD : ∀ i j, i ≤ j → j < q → D j ≤ D i) {i : ℕ} (hi : i ≤ q) :
    (i : ℝ) * ∑ j ∈ range q, D j ≤ (q : ℝ) * ∑ j ∈ range i, D j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  have hsplit : ∑ j ∈ range q, D j = ∑ j ∈ range i, D j + ∑ j ∈ Ico i q, D j :=
    (sum_range_add_sum_Ico _ hi).symm
  rcases eq_or_lt_of_le hi with rfl | hiq
  · rfl
  have h1 : ∑ j ∈ Ico i q, D j ≤ ((q : ℝ) - i) * D i := by
    have : ∑ j ∈ Ico i q, D j ≤ ∑ j ∈ Ico i q, D i := by
      apply sum_le_sum; intro j hj; simp only [mem_Ico] at hj; exact hD i j hj.1 hj.2
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hi] at this; exact this
  have h2 : (i : ℝ) * D i ≤ ∑ j ∈ range i, D j := by
    have : ∑ j ∈ range i, D i ≤ ∑ j ∈ range i, D j := by
      apply sum_le_sum; intro j hj; simp only [mem_range] at hj; exact hD j i hj.le hiq
    rw [sum_const, card_range, nsmul_eq_mul] at this; exact this
  rw [hsplit]
  have hqi : (0 : ℝ) ≤ (q : ℝ) - i := by
    have : (i : ℝ) ≤ q := by exact_mod_cast hi
    linarith
  have hi' : (0 : ℝ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi', mul_le_mul_of_nonneg_left h2 hqi]

namespace RD

variable (R : RD)

lemma V_eq_tail (i : ℕ) (hi : i ≤ R.n) : R.V i = ∑ j ∈ Ico i R.n, R.x j := by
  have := R.sum0
  rw [← sum_range_add_sum_Ico _ hi] at this
  simp only [V]; linarith

/-- Existence of a peak of `V`. -/
lemma exists_peak : ∃ p, p ≤ R.n ∧ ∀ i, i ≤ R.n → R.V i ≤ R.V p := by
  obtain ⟨p, hp, hmax⟩ := exists_max_image (range (R.n + 1)) R.V ⟨0, by simp⟩
  exact ⟨p, by simpa [Nat.lt_succ_iff] using hp,
    fun i hi => hmax i (by simpa [Nat.lt_succ_iff] using hi)⟩

/-- Lower bound of `V` from concavity. -/
lemma V_lower {p : ℕ} (hp : p ≤ R.n) (hmax : ∀ i, i ≤ R.n → R.V i ≤ R.V p)
    {i : ℕ} (hi : i ≤ R.n) :
    R.V p * (min i (R.n - i) : ℕ) ≤ (R.n : ℝ) * R.V i := by
  have hP0 : 0 ≤ R.V p := by have := hmax 0 (Nat.zero_le _); rw [R.V_zero] at this; exact this
  rcases le_total i p with hip | hpi
  · -- left side: V i = ∑_{j<i} (-x j)
    have hc := chord (fun j => -R.x j) p
      (fun a b hab hb => by have := R.mono a b hab (by omega); linarith) hip
    have hVi : R.V i = ∑ j ∈ range i, -R.x j := by simp [V]
    have hVp : R.V p = ∑ j ∈ range p, -R.x j := by simp [V]
    rw [← hVi, ← hVp] at hc
    have hm : ((min i (R.n - i) : ℕ) : ℝ) ≤ i := by exact_mod_cast min_le_left _ _
    have hpn : (p : ℝ) ≤ R.n := by exact_mod_cast hp
    have hVi0 : 0 ≤ R.V i := by
      rcases Nat.eq_zero_or_pos p with h0 | hpos
      · subst h0; have : i = 0 := by omega
        subst this; simp [V]
      · have hp' : (0:ℝ) < p := by exact_mod_cast hpos
        have : 0 ≤ (p : ℝ) * R.V i := by nlinarith [mul_nonneg (Nat.cast_nonneg i) hP0]
        exact le_of_mul_le_mul_left (by linarith) hp'
    nlinarith [mul_le_mul_of_nonneg_left hm hP0, mul_le_mul_of_nonneg_right hpn hVi0]
  · -- right side: use the tail sums
    have hc := chord (fun k => R.x (R.n - 1 - k)) (R.n - p)
      (fun a b hab hb => R.mono _ _ (by omega) (by omega)) (show R.n - i ≤ R.n - p by omega)
    have htail : ∀ m, m ≤ R.n → R.V m = ∑ k ∈ range (R.n - m), R.x (R.n - 1 - k) := by
      intro m hm
      rw [R.V_eq_tail m hm]
      rw [← sum_range_reflect]
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl; intro k hk; simp only [mem_range] at hk
      congr 1; omega
    rw [← htail i hi, ← htail p hp] at hc
    have hm : ((min i (R.n - i) : ℕ) : ℝ) ≤ (R.n - i : ℕ) := by exact_mod_cast min_le_right _ _
    have hpn : ((R.n - p : ℕ) : ℝ) ≤ R.n := by exact_mod_cast Nat.sub_le _ _
    have hVi0 : 0 ≤ R.V i := by
      rcases Nat.eq_zero_or_pos (R.n - p) with h0 | hpos
      · have : i = R.n := by omega
        subst this; rw [R.V_n]
      · have hp' : (0:ℝ) < ((R.n - p : ℕ) : ℝ) := by exact_mod_cast hpos
        have : 0 ≤ ((R.n - p : ℕ) : ℝ) * R.V i := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (R.n - i)) hP0]
        exact le_of_mul_le_mul_left (by linarith) hp'
    nlinarith [mul_le_mul_of_nonneg_left hm hP0, mul_le_mul_of_nonneg_right hpn hVi0]

/-- The total variation of `V` is at most twice its peak. -/
lemma sum_abs_x {p : ℕ} (_hp : p ≤ R.n) (hmax : ∀ i, i ≤ R.n → R.V i ≤ R.V p) :
    ∑ j ∈ range R.n, |R.x j| ≤ 2 * R.V p := by
  -- the first index with a nonnegative value
  by_cases hex : ∃ j, j < R.n ∧ 0 ≤ R.x j
  · let s := Nat.find hex
    have hs : s < R.n ∧ 0 ≤ R.x s := Nat.find_spec hex
    have hneg : ∀ j < s, R.x j < 0 := by
      intro j hj; by_contra h; push Not at h
      exact Nat.find_min hex hj ⟨by omega, h⟩
    have hpos : ∀ j, s ≤ j → j < R.n → 0 ≤ R.x j := fun j hj hjn =>
      le_trans hs.2 (R.mono s j hj hjn)
    rw [← sum_range_add_sum_Ico _ hs.1.le]
    have h1 : ∑ j ∈ range s, |R.x j| = R.V s := by
      simp only [V, ← sum_neg_distrib]; apply sum_congr rfl; intro j hj
      exact abs_of_neg (hneg j (by simpa using hj))
    have h2 : ∑ j ∈ Ico s R.n, |R.x j| = R.V s := by
      rw [R.V_eq_tail s hs.1.le]; apply sum_congr rfl; intro j hj
      simp only [mem_Ico] at hj; exact abs_of_nonneg (hpos j hj.1 hj.2)
    rw [h1, h2]; have := hmax s hs.1.le; linarith
  · push Not at hex
    have h1 : ∑ j ∈ range R.n, |R.x j| = R.V R.n := by
      simp only [V, ← sum_neg_distrib]; apply sum_congr rfl; intro j hj
      exact abs_of_neg (hex j (by simpa using hj))
    rw [h1, R.V_n]; have := hmax 0 (Nat.zero_le _); rw [R.V_zero] at this; linarith

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P3
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Codex's L01: the Dirichlet sine bound for the path. -/
lemma edgeBound (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ b/a*x^2 + a/b*y^2 := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    _ ≤ (b*x)^2 + (a*y)^2 := by nlinarith [sq_nonneg (b*x-a*y)]
    _ = _ := by field_simp

lemma sineBound (n : ℕ) (hn : 2 ≤ n) (v : ℕ → ℝ)
    (h0 : v 0 = 0) (hn' : v n = 0) :
    (2 - 2 * Real.cos (Real.pi / n)) * (∑ i ∈ range n, v i ^ 2) ≤
      ∑ i ∈ range n, (v (i+1) - v i)^2 := by
  let t := Real.pi / n
  let s (i : ℕ) := Real.sin (i*t)
  let q (i : ℕ) := v i ^ 2 / s i
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have sp (i : ℕ) (hi : 0 < i) (hj : i < n) : 0 < s i := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have ip : 0 < (i:ℝ) := by exact_mod_cast hi
      dsimp [t]
      positivity
    · dsimp [t]
      rw [← mul_div_assoc, div_lt_iff₀ np, mul_comm Real.pi]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hj) Real.pi_pos
  have cross : ∑ i ∈ range n, 2 * v i * v (i+1) ≤
      ∑ i ∈ range n, (s (i+1) * q i + s i * q (i+1)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    by_cases h1 : i = 0
    · subst i
      simp [h0, q, s]
    by_cases h2 : i+1 = n
    · rw [h2]
      simp [hn', q, s, t, mul_div_cancel₀ _ np.ne']
    have a := sp i (by omega) h
    have b := sp (i+1) (by omega) (by omega)
    apply (edgeBound (s i) (s (i+1)) (v i) (v (i+1)) a b).trans
    apply le_of_eq
    dsimp [q]
    ring
  have shift (f : ℕ → ℝ) (hf : f n = f 0) :
      ∑ i ∈ range n, f (i+1) = ∑ i ∈ range n, f i := by
    have h := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
    rw [hf] at h
    exact add_right_cancel h
  have step := shift (fun i => s (i-1) * q i) (by simp [q, h0, hn'])
  simp only [Nat.add_sub_cancel] at step
  rw [sum_add_distrib, step, ← sum_add_distrib] at cross
  have response : ∑ i ∈ range n, (s (i+1) * q i + s (i-1) * q i) =
      2 * Real.cos t * ∑ i ∈ range n, v i ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    by_cases hz : i = 0
    · subst i
      simp [q, h0]
    have h := sp i (by omega) (mem_range.mp hi)
    have hs : s (i+1) + s (i-1) = 2 * Real.cos t * s i := by
      dsimp [s]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one,
        add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
      ring
    rw [← add_mul, hs]
    dsimp [q]
    field_simp
  rw [response] at cross
  have normStep := shift (fun i => v i ^ 2) (by rw [h0, hn'])
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, normStep]
  rw [show (∑ i ∈ range n, 2 * v (i+1) * v i) = ∑ i ∈ range n, 2 * v i * v (i+1) by
    apply sum_congr rfl; intros; ring]
  dsimp [t] at cross
  linarith

/-- Sums over consecutive blocks. -/
lemma sum_blocks (b : ℕ → ℕ) (m : ℕ) (hinc : ∀ k < m, b k ≤ b (k + 1)) (f : ℕ → ℝ) :
    ∑ j ∈ Ico (b 0) (b m), f j = ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih (fun k hk => hinc k (by omega))]
    have hmono : ∀ k ≤ m, b 0 ≤ b k := by
      intro k hk
      induction k with
      | zero => exact le_refl _
      | succ k ihk => exact le_trans (ihk (by omega)) (hinc k (by omega))
    rw [sum_Ico_consecutive _ (hmono m le_rfl) (hinc m (by omega))]

namespace RD

variable (R : RD)

lemma V_diff (a b : ℕ) (hab : a ≤ b) : R.V a - R.V b = ∑ i ∈ Ico a b, R.x i := by
  simp only [V]; rw [← sum_range_add_sum_Ico _ hab]; ring

lemma V_osc {l r a b : ℕ} (hla : l ≤ a) (hlb : l ≤ b) (ha : a < r) (hb : b < r) :
    |R.V a - R.V b| ≤ ∑ i ∈ Ico l r, |R.x i| := by
  rcases le_total a b with hab | hba
  · rw [R.V_diff a b hab]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intros; positivity
  · rw [abs_sub_comm, R.V_diff b a hba]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intros; positivity

set_option maxHeartbeats 1000000 in
/-- The assembly of block estimates into a global comparison with the path. -/
theorem assemble (hn : 3 ≤ R.n) (hμ : 0 < R.μ) (hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2)
    (c κ : ℝ) (hc : 0 < c) (hκ : 0 ≤ κ) (L : ℕ) (b : ℕ → ℕ) (m : ℕ) (St : ℕ → Prop)
    (ρ : ℕ → ℝ) (hb0 : b 0 = 1) (hbm : b m = R.n) (hinc : ∀ k < m, b k < b (k + 1))
    (hlen : ∀ k < m, b (k + 1) ≤ b k + L)
    (hρ : ∀ k < m, ρ k ≤ ((b (k + 1) - b k : ℕ) : ℝ) / c - (if St k then κ else 0))
    (hblk : ∀ k < m, ∀ M, (∀ j ∈ Ico (b k) (b (k + 1)), R.μ * R.V j ≤ M) →
      ∑ j ∈ Ico (b k) (b (k + 1)), R.y j ≤ ρ k * M) :
    c * (2 - 2 * Real.cos (Real.pi / R.n)) ≤ R.μ * (1 + 128 * L / (R.n - 2)) ∧
    ∀ θ : ℝ, 0 ≤ θ →
      R.μ * κ * θ ^ 2 * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
        (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) ≤
        R.n * (R.μ * (1 + 128 * L / (R.n - 2)) / c - (2 - 2 * Real.cos (Real.pi / R.n))) := by
  obtain ⟨p, hp, hmax⟩ := R.exists_peak
  set P := R.V p with hPdef
  have hP0 : 0 ≤ P := by have := hmax 0 (Nat.zero_le _); rw [R.V_zero] at this; exact this
  have hnR : (3 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hVnn : ∀ i, i ≤ R.n → 0 ≤ R.V i := by
    intro i hi
    have h := R.V_lower hp hmax hi
    have : 0 ≤ P * ((min i (R.n - i) : ℕ) : ℝ) := mul_nonneg hP0 (Nat.cast_nonneg _)
    nlinarith
  -- block maxima
  have hex : ∀ k < m, ∃ j ∈ Ico (b k) (b (k + 1)), ∀ j' ∈ Ico (b k) (b (k + 1)),
      R.V j' ≤ R.V j := by
    intro k hk
    obtain ⟨j, hj, h⟩ := exists_max_image (Ico (b k) (b (k + 1))) R.V
      ⟨b k, by simp [hinc k hk]⟩
    exact ⟨j, hj, h⟩
  choose! J hJ hJmax using hex
  have hbmono : ∀ k ≤ m, b k ≤ R.n ∧ 1 ≤ b k := by
    have up : ∀ k ≤ m, b k ≤ b m := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact le_refl _
      | of_succ k hk ih => exact le_trans (hinc k hk).le ih
    have lo : ∀ k ≤ m, b 0 ≤ b k := by
      intro k hk
      induction k with
      | zero => exact le_refl _
      | succ k ihk => exact le_trans (ihk (by omega)) (hinc k (by omega)).le
    intro k hk; exact ⟨hbm ▸ up k hk, hb0 ▸ lo k hk⟩
  have hJrange : ∀ k < m, J k < R.n := by
    intro k hk; have := hJ k hk; simp only [mem_Ico] at this
    have := (hbmono (k + 1) (by omega)).1; omega
  set M : ℕ → ℝ := fun k => R.V (J k) with hM
  have hMnn : ∀ k < m, 0 ≤ M k := fun k hk => hVnn _ (hJrange k hk).le
  have hMP : ∀ k < m, M k ≤ P := fun k hk => hmax _ (hJrange k hk).le
  -- Step 1-2
  have hX1 : ∑ i ∈ range R.n, R.x i ^ 2 ≤ R.μ * ∑ k ∈ range m, ρ k * M k ^ 2 := by
    rw [R.norm_eq (by omega)]
    have : Ico 1 R.n = Ico (b 0) (b m) := by rw [hb0, hbm]
    rw [this, sum_blocks b m (fun k hk => (hinc k hk).le), mul_sum]
    apply sum_le_sum; intro k hk; simp only [mem_range] at hk
    have hyb : ∑ j ∈ Ico (b k) (b (k + 1)), R.y j ≤ ρ k * (R.μ * M k) := by
      apply hblk k hk; intro j hj
      exact mul_le_mul_of_nonneg_left (hJmax k hk j hj) hμ.le
    calc ∑ j ∈ Ico (b k) (b (k + 1)), R.V j * R.y j
        ≤ ∑ j ∈ Ico (b k) (b (k + 1)), M k * R.y j := by
          apply sum_le_sum; intro j hj
          have hj' := hj; simp only [mem_Ico] at hj'
          have hjn : j < R.n := by have := (hbmono (k + 1) (by omega)).1; omega
          apply mul_le_mul_of_nonneg_right (hJmax k hk j hj)
          exact R.y_nonneg (by have := (hbmono k (by omega)).2; omega) hjn
      _ = M k * ∑ j ∈ Ico (b k) (b (k + 1)), R.y j := by rw [mul_sum]
      _ ≤ M k * (ρ k * (R.μ * M k)) := mul_le_mul_of_nonneg_left hyb (hMnn k hk)
      _ = R.μ * (ρ k * M k ^ 2) := by ring
  -- Step 3-4
  set s := ∑ j ∈ Ico 1 R.n, R.V j ^ 2 with hs
  set T := ∑ k ∈ (range m).filter St, M k ^ 2 with hT
  have hxabs := R.sum_abs_x hp hmax
  have hA : ∀ k < m, ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 ≤
      ∑ j ∈ Ico (b k) (b (k + 1)), R.V j ^ 2 +
        2 * P * L * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by
    intro k hk
    have hcard : ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 =
        ∑ j ∈ Ico (b k) (b (k + 1)), M k ^ 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hcard]
    have hsub : ∑ j ∈ Ico (b k) (b (k + 1)), (M k ^ 2 - R.V j ^ 2) ≤
        ∑ j ∈ Ico (b k) (b (k + 1)), 2 * P * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by
      apply sum_le_sum; intro j hj
      have hj' := hj; simp only [mem_Ico] at hj'
      have hjn : j < R.n := by have := (hbmono (k + 1) (by omega)).1; omega
      have hJk := hJ k hk; simp only [mem_Ico] at hJk
      have hosc := R.V_osc (l := b k) (r := b (k + 1)) (a := J k) (b := j)
        hJk.1 hj'.1 hJk.2 hj'.2
      have h1 : M k - R.V j ≤ ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| :=
        le_trans (le_abs_self _) hosc
      have h2 : M k + R.V j ≤ 2 * P := by
        have := hmax j hjn.le; have := hMP k hk; linarith
      have h3 : 0 ≤ M k - R.V j := by have := hJmax k hk j hj; simp only [hM]; linarith
      have h4 : 0 ≤ M k + R.V j := by have := hMnn k hk; have := hVnn j hjn.le; linarith
      calc M k ^ 2 - R.V j ^ 2 = (M k - R.V j) * (M k + R.V j) := by ring
        _ ≤ (∑ i ∈ Ico (b k) (b (k + 1)), |R.x i|) * (2 * P) := by
          apply mul_le_mul h1 h2 h4; exact le_trans h3 h1
        _ = _ := by ring
    rw [sum_sub_distrib] at hsub
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsub
    have hlenk : ((b (k + 1) - b k : ℕ) : ℝ) ≤ L := by
      have := hlen k hk; exact_mod_cast (by omega : b (k + 1) - b k ≤ L)
    have hnn : 0 ≤ 2 * P * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by positivity
    have h5 := mul_le_mul_of_nonneg_right hlenk hnn
    have h6 : ∑ j ∈ Ico (b k) (b (k + 1)), M k ^ 2 = ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [h6]; nlinarith
  have hAll : ∑ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 ≤ s + 4 * L * P ^ 2 := by
    have h1 := sum_le_sum (s := range m) (fun k hk => hA k (mem_range.mp hk))
    rw [sum_add_distrib, ← mul_sum] at h1
    have h2 : ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)), R.V j ^ 2 = s := by
      rw [hs, ← sum_blocks b m (fun k hk => (hinc k hk).le), hb0, hbm]
    have h3 : ∑ k ∈ range m, ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| ≤ 2 * P := by
      rw [← sum_blocks b m (fun k hk => (hinc k hk).le), hb0, hbm]
      refine le_trans ?_ hxabs
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      · intros; positivity
    rw [h2] at h1
    have : 0 ≤ 2 * P * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  have hρsum : ∑ k ∈ range m, ρ k * M k ^ 2 ≤ (s + 4 * L * P ^ 2) / c - κ * T := by
    have h1 : ∑ k ∈ range m, ρ k * M k ^ 2 ≤ ∑ k ∈ range m,
        (((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 / c - (if St k then κ * M k ^ 2 else 0)) := by
      apply sum_le_sum; intro k hk; simp only [mem_range] at hk
      have := mul_le_mul_of_nonneg_right (hρ k hk) (sq_nonneg (M k))
      split_ifs at this ⊢ with hS
      · calc ρ k * M k ^ 2 ≤ _ := this
          _ = _ := by ring
      · calc ρ k * M k ^ 2 ≤ _ := this
          _ = _ := by ring
    rw [sum_sub_distrib, ← sum_div, ← sum_filter] at h1
    have h2 : ∑ k ∈ (range m).filter St, κ * M k ^ 2 = κ * T := by rw [hT, mul_sum]
    rw [h2] at h1
    have := div_le_div_of_nonneg_right hAll hc.le
    linarith
  -- Step 5: path comparison
  have hsine := sineBound R.n (by omega) R.V R.V_zero R.V_n
  have hsV : ∑ i ∈ range R.n, R.V i ^ 2 = s := by
    rw [hs, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), R.V_zero]; simp
  have hsx : ∑ i ∈ range R.n, (R.V (i + 1) - R.V i) ^ 2 = ∑ i ∈ range R.n, R.x i ^ 2 := by
    apply sum_congr rfl; intro i _; rw [R.V_succ]; ring
  rw [hsV, hsx] at hsine
  set lam := 2 - 2 * Real.cos (Real.pi / R.n) with hlam
  -- Step 6: the peak is controlled by s
  have hPs : P ^ 2 * (R.n - 2) ≤ 32 * s := by
    set a := R.n / 4 + 1
    set bb := R.n - R.n / 4
    have hsub : ∑ j ∈ Ico a bb, R.V j ^ 2 ≤ s := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intros; positivity
    have hlow : ∀ j ∈ Ico a bb, P / 4 ≤ R.V j := by
      intro j hj; simp only [mem_Ico] at hj
      have h := R.V_lower hp hmax (i := j) (by omega)
      have hmin : (R.n : ℝ) ≤ 4 * ((min j (R.n - j) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R.n ≤ 4 * min j (R.n - j))
      have hnpos : (0 : ℝ) < R.n := by linarith
      have : P * R.n ≤ 4 * (R.n * R.V j) := by nlinarith
      nlinarith
    have hsq : ∑ j ∈ Ico a bb, (P / 4) ^ 2 ≤ ∑ j ∈ Ico a bb, R.V j ^ 2 := by
      apply sum_le_sum; intro j hj
      have := hlow j hj
      have : 0 ≤ P / 4 := by positivity
      nlinarith
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsq
    have hcnt : ((R.n : ℝ) - 2) / 2 ≤ ((bb - a : ℕ) : ℝ) := by
      have : R.n - 2 ≤ 2 * (bb - a) := by omega
      have h' : ((R.n - 2 : ℕ) : ℝ) ≤ 2 * ((bb - a : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    have : ((R.n : ℝ) - 2) / 2 * (P / 4) ^ 2 ≤ ((bb - a : ℕ) : ℝ) * (P / 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
    nlinarith
  have hn2 : (0 : ℝ) < R.n - 2 := by linarith
  have hP2 : P ^ 2 ≤ 32 * s / (R.n - 2) := by rw [le_div_iff₀ hn2]; linarith
  have hTnn : 0 ≤ T := by rw [hT]; apply sum_nonneg; intros; positivity
  -- combine
  have hmain : lam * s ≤ R.μ * (s * (1 + 128 * L / (R.n - 2)) / c - κ * T) := by
    have h1 : (s + 4 * L * P ^ 2) / c ≤ s * (1 + 128 * L / (R.n - 2)) / c := by
      apply div_le_div_of_nonneg_right _ hc.le
      have : 4 * (L : ℝ) * P ^ 2 ≤ 4 * L * (32 * s / (R.n - 2)) :=
        mul_le_mul_of_nonneg_left hP2 (by positivity)
      have : s * (1 + 128 * L / (R.n - 2)) = s + 4 * L * (32 * s / (R.n - 2)) := by
        field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left (le_trans hρsum (by linarith : (s + 4 * L * P ^ 2) / c -
      κ * T ≤ s * (1 + 128 * L / (R.n - 2)) / c - κ * T)) hμ.le
    linarith
  have hspos : 0 < s := by
    by_contra hneg; push Not at hneg
    have hs0 : s = 0 := le_antisymm hneg (by rw [hs]; positivity)
    have hPz : P = 0 := by
      have : P ^ 2 ≤ 0 := by rw [hs0] at hP2; simpa using hP2
      nlinarith
    have hM0 : ∀ k ∈ range m, ρ k * M k ^ 2 = 0 := by
      intro k hk; simp only [mem_range] at hk
      have h1 := hMnn k hk; have h2 := hMP k hk; rw [hPz] at h2
      have : M k = 0 := le_antisymm h2 h1
      rw [this]; ring
    rw [sum_eq_zero hM0, mul_zero] at hX1; linarith
  set e := 128 * (L : ℝ) / (R.n - 2) with he
  set A := R.μ * (1 + e) / c with hAdef
  have e1 : R.μ * (s * (1 + e) / c - κ * T) = A * s - R.μ * κ * T := by rw [hAdef]; ring
  rw [e1] at hmain
  have hμκT : 0 ≤ R.μ * κ * T := by positivity
  have hlamA : lam ≤ A := by
    have : (lam - A) * s ≤ 0 := by linarith [show (lam - A) * s = lam * s - A * s by ring]
    by_contra h; push Not at h; have := mul_pos (sub_pos.mpr h) hspos; linarith
  refine ⟨?_, ?_⟩
  · rw [hAdef, le_div_iff₀ hc] at hlamA; linarith
  · intro θ hθ
    set N := (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
        (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) with hN
    -- T ≥ N P² θ²
    have hTlow : N * (P * θ) ^ 2 ≤ T := by
      rw [hN, hT]
      have hsub : (range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧ (b k : ℝ) + θ * R.n ≤ R.n)
          ⊆ (range m).filter St := by
        intro k hk; simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro k hk; simp only [mem_filter, mem_range] at hk
      have hbk := hbmono k hk.1.le
      have hl := R.V_lower hp hmax (i := b k) hbk.1
      have hmin : θ * R.n ≤ ((min (b k) (R.n - b k) : ℕ) : ℝ) := by
        rcases le_total (b k) (R.n - b k) with h | h
        · rw [min_eq_left h]; exact hk.2.2.1
        · rw [min_eq_right h, Nat.cast_sub hbk.1]; linarith [hk.2.2.2]
      have hnpos : (0 : ℝ) < R.n := by linarith
      have hVb : P * θ ≤ R.V (b k) := by
        have : P * (θ * R.n) ≤ R.n * R.V (b k) := le_trans (mul_le_mul_of_nonneg_left hmin hP0) hl
        have h' : (P * θ) * R.n ≤ R.V (b k) * R.n := by linarith [show P * (θ * R.n) = (P * θ) * R.n by ring, show (R.n:ℝ) * R.V (b k) = R.V (b k) * R.n by ring]
        exact le_of_mul_le_mul_right h' hnpos
      have hJk := hJ k hk.1; simp only [mem_Ico] at hJk
      have hbJ : R.V (b k) ≤ M k := hJmax k hk.1 (b k) (by simp [hinc k hk.1])
      have : 0 ≤ P * θ := by positivity
      have hle : P * θ ≤ M k := le_trans hVb hbJ
      calc (P * θ) ^ 2 = (P * θ) * (P * θ) := by ring
        _ ≤ M k * M k := mul_le_mul hle hle this (le_trans this hle)
        _ = M k ^ 2 := by ring
    have hsP : s ≤ R.n * P ^ 2 := by
      rw [hs]
      calc ∑ j ∈ Ico 1 R.n, R.V j ^ 2 ≤ ∑ j ∈ Ico 1 R.n, P ^ 2 := by
            apply sum_le_sum; intro j hj; simp only [mem_Ico] at hj
            have := hmax j hj.2.le; have := hVnn j hj.2.le; nlinarith
        _ = ((R.n - 1 : ℕ) : ℝ) * P ^ 2 := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ R.n * P ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast Nat.sub_le _ _
    have hPpos : 0 < P ^ 2 := by
      rcases (sq_nonneg P).lt_or_eq with h | h
      · exact h
      · exfalso; have := hsP; rw [← h] at this; linarith
    have hbr : 0 ≤ A - lam := by linarith
    have h1 : R.μ * κ * T ≤ s * (A - lam) := by
      linarith [show s * (A - lam) = A * s - lam * s by ring]
    have h2 : s * (A - lam) ≤ R.n * P ^ 2 * (A - lam) := mul_le_mul_of_nonneg_right hsP hbr
    have h3 : R.μ * κ * (N * (P * θ) ^ 2) ≤ R.μ * κ * T :=
      mul_le_mul_of_nonneg_left hTlow (by positivity)
    have : (R.μ * κ * θ ^ 2 * N) * P ^ 2 ≤ (R.n * (A - lam)) * P ^ 2 := by
      calc (R.μ * κ * θ ^ 2 * N) * P ^ 2 = R.μ * κ * (N * (P * θ) ^ 2) := by ring
        _ ≤ R.μ * κ * T := h3
        _ ≤ s * (A - lam) := h1
        _ ≤ R.n * P ^ 2 * (A - lam) := h2
        _ = _ := by ring
    have := le_of_mul_le_mul_right this hPpos
    rw [hAdef, he] at this; exact this

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P4
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

lemma V_nonneg {i : ℕ} (hi : i ≤ R.n) : 0 ≤ R.V i := by
  obtain ⟨p, hp, hmax⟩ := R.exists_peak
  have h := R.V_lower hp hmax hi
  have hP0 : 0 ≤ R.V p := by have := hmax 0 (Nat.zero_le _); rwa [R.V_zero] at this
  rcases Nat.eq_zero_or_pos R.n with h0 | hpos
  · have : i = 0 := by omega
    subst this; simp [V]
  · by_contra hc
    push Not at hc
    have h1 : (R.n : ℝ) * R.V i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hc
    have h2 : 0 ≤ R.V p * ((min i (R.n - i) : ℕ) : ℝ) := mul_nonneg hP0 (by positivity)
    linarith

/-- A block estimate on the gap indices `l, ..., r - 1`. -/
def Bnd (l r : ℕ) (ρ : ℝ) : Prop :=
  ∀ M, (∀ j ∈ Ico l r, R.μ * R.V j ≤ M) → ∑ j ∈ Ico l r, R.y j ≤ ρ * M

lemma Bnd.join {l m r : ℕ} {ρ₁ ρ₂ : ℝ} (hlm : l ≤ m) (hmr : m ≤ r)
    (h1 : R.Bnd l m ρ₁) (h2 : R.Bnd m r ρ₂) : R.Bnd l r (ρ₁ + ρ₂) := by
  intro M hM
  rw [← sum_Ico_consecutive _ hlm hmr, add_mul]
  exact add_le_add (h1 M (fun j hj => hM j (by simp only [mem_Ico] at hj ⊢; omega)))
    (h2 M (fun j hj => hM j (by simp only [mem_Ico] at hj ⊢; omega)))

lemma Bnd.mono {l r : ℕ} {ρ ρ' : ℝ} (hμ : 0 ≤ R.μ) (hlr : l < r) (hr : r ≤ R.n)
    (h : R.Bnd l r ρ) (hρ : ρ ≤ ρ') : R.Bnd l r ρ' := by
  intro M hM
  have hM0 : 0 ≤ M := le_trans (mul_nonneg hμ (R.V_nonneg (by omega : l ≤ R.n)))
    (hM l (by simp only [mem_Ico]; omega))
  exact (h M hM).trans (mul_le_mul_of_nonneg_right hρ hM0)

/-- Dual weights give a block estimate. -/
lemma Bnd_of_cert {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ R.n) (w : ℕ → ℝ)
    (hw : ∀ i ∈ Ico l r, 0 ≤ w i)
    (hcov : ∀ j ∈ Ico l r, 1 ≤ ∑ i ∈ Ico l r, R.K i j * w i) :
    R.Bnd l r (∑ i ∈ Ico l r, w i) := by
  intro M hM
  have hy : ∀ j ∈ Ico l r, 0 ≤ R.y j := fun j hj => by
    simp only [mem_Ico] at hj; exact R.y_nonneg (by omega) (by omega)
  calc ∑ j ∈ Ico l r, R.y j
      ≤ ∑ j ∈ Ico l r, (∑ i ∈ Ico l r, R.K i j * w i) * R.y j := by
        apply sum_le_sum; intro j hj
        have h1 := hcov j hj; have h2 := hy j hj; nlinarith
    _ = ∑ i ∈ Ico l r, w i * ∑ j ∈ Ico l r, R.K i j * R.y j := by
        simp_rw [sum_mul, mul_sum]; rw [sum_comm]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    _ ≤ ∑ i ∈ Ico l r, w i * (R.μ * R.V i) := by
        apply sum_le_sum; intro i hi; apply mul_le_mul_of_nonneg_left _ (hw i hi)
        simp only [mem_Ico] at hi
        rw [← R.flux i (by omega)]
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [mem_Ico] at hj ⊢; omega
        · intro j hj _; simp only [mem_Ico] at hj
          exact mul_nonneg (R.K_nonneg _ _) (R.y_nonneg (by omega) (by omega))
    _ ≤ ∑ i ∈ Ico l r, w i * M := by
        apply sum_le_sum; intro i hi; exact mul_le_mul_of_nonneg_left (hM i hi) (hw i hi)
    _ = (∑ i ∈ Ico l r, w i) * M := by rw [sum_mul]

/-! ### Neighbour counts -/

/-- Number of neighbours `v` of `w` with `Q v`. -/
noncomputable def nb (w : ℕ) (Q : ℕ → Prop) : ℝ :=
  ∑ v ∈ range R.n, if R.adj w v ∧ Q v then (1 : ℝ) else 0

lemma nb_nonneg (w : ℕ) (Q : ℕ → Prop) : 0 ≤ R.nb w Q := by
  unfold nb; apply sum_nonneg; intro v _; split_ifs <;> norm_num

lemma deg_eq_nb (w : ℕ) : R.deg w = R.nb w (fun _ => True) := by
  simp [deg, nb]

lemma nb_mono (w : ℕ) {Q Q' : ℕ → Prop} (h : ∀ v, Q v → Q' v) : R.nb w Q ≤ R.nb w Q' := by
  unfold nb; apply sum_le_sum; intro v _
  by_cases hv : R.adj w v ∧ Q v
  · rw [if_pos hv, if_pos ⟨hv.1, h _ hv.2⟩]
  · rw [if_neg hv]; split_ifs <;> norm_num

lemma nb_split (w : ℕ) (Q Q₁ Q₂ : ℕ → Prop) (h : ∀ v, Q v ↔ Q₁ v ∨ Q₂ v)
    (hd : ∀ v, ¬ (Q₁ v ∧ Q₂ v)) : R.nb w Q = R.nb w Q₁ + R.nb w Q₂ := by
  unfold nb; rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  have h1 := h v; have h2 := hd v
  by_cases ha : R.adj w v <;> by_cases hq1 : Q₁ v <;> by_cases hq2 : Q₂ v <;> simp_all

lemma nb_le_card (w : ℕ) (Q : ℕ → Prop) (S : Finset ℕ)
    (h : ∀ v, v < R.n → R.adj w v → Q v → v ∈ S) : R.nb w Q ≤ S.card := by
  unfold nb
  calc ∑ v ∈ range R.n, (if R.adj w v ∧ Q v then (1 : ℝ) else 0)
      ≤ ∑ v ∈ range R.n, (if v ∈ S then (1 : ℝ) else 0) := by
        apply sum_le_sum; intro v hv
        by_cases hq : R.adj w v ∧ Q v
        · rw [if_pos hq, if_pos (h v (by simpa using hv) hq.1 hq.2)]
        · rw [if_neg hq]; split_ifs <;> norm_num
    _ = (((range R.n).filter (fun v => v ∈ S)).card : ℝ) := by rw [sum_boole]
    _ ≤ (S.card : ℝ) := by
        exact_mod_cast card_le_card (fun v hv => (mem_filter.mp hv).2)

lemma nb_Ico_le {w l r : ℕ} (hl : l ≤ w) (hr : w < r) :
    R.nb w (fun v => l ≤ v ∧ v < r) ≤ ((r - l : ℕ) : ℝ) - 1 := by
  have h := R.nb_le_card w (fun v => l ≤ v ∧ v < r) ((Ico l r).erase w) (by
    intro v _ ha hq; simp only [mem_erase, mem_Ico]
    refine ⟨?_, hq.1, hq.2⟩; rintro rfl; exact R.irr _ ha)
  rw [card_erase_of_mem (by simp only [mem_Ico]; omega), Nat.card_Ico] at h
  have : ((r - l - 1 : ℕ) : ℝ) = ((r - l : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  linarith

lemma E_eq_nb (P Q : ℕ → Prop) :
    R.E P Q = ∑ u ∈ range R.n, if P u then R.nb u Q else 0 := by
  unfold E nb; apply sum_congr rfl; intro u _
  by_cases h : P u
  · rw [if_pos h]; apply sum_congr rfl; intro v _; simp only [h, true_and]
  · rw [if_neg h]; apply sum_eq_zero; intro v _; rw [if_neg]; tauto

lemma E_Ico (l r : ℕ) (hr : r ≤ R.n) (Q : ℕ → Prop) :
    R.E (fun w => l ≤ w ∧ w < r) Q = ∑ w ∈ Ico l r, R.nb w Q := by
  rw [E_eq_nb]
  have hs : Ico l r ⊆ range R.n := by intro u hu; simp only [mem_Ico, mem_range] at hu ⊢; omega
  rw [← sum_subset hs (fun u _ hnot => by
    rw [if_neg]; simp only [mem_Ico] at hnot; omega)]
  apply sum_congr rfl; intro u hu; simp only [mem_Ico] at hu; rw [if_pos hu]

lemma E_single {a : ℕ} (ha : a < R.n) (Q : ℕ → Prop) :
    R.E (fun w => w = a) Q = R.nb a Q := by
  rw [E_eq_nb, sum_eq_single a (fun b _ hb => by rw [if_neg hb])
    (fun h => by simp at h; omega)]
  simp

lemma E_split_left (P P₁ P₂ Q : ℕ → Prop) (h : ∀ u, P u ↔ P₁ u ∨ P₂ u)
    (hd : ∀ u, ¬ (P₁ u ∧ P₂ u)) : R.E P Q = R.E P₁ Q + R.E P₂ Q := by
  unfold E; rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro v _
  have h1 := h u; have h2 := hd u
  by_cases ha : R.adj u v <;> by_cases hq : Q v <;> by_cases hp1 : P₁ u <;>
    by_cases hp2 : P₂ u <;> simp_all

/-! ### Counting from the minimum degree -/

section deg

variable (d : ℝ) (hdeg : ∀ w < R.n, d ≤ R.deg w)
include hdeg

lemma count_up {l r s : ℕ} (_hlr : l ≤ r) (hrs : r ≤ s) (hr : r ≤ R.n) :
    ((r - l : ℕ) : ℝ) * (d + 1 - ((s - l : ℕ) : ℝ))
      - R.E (fun v => v < l) (fun w => l ≤ w ∧ w < r)
      ≤ R.E (fun w => l ≤ w ∧ w < r) (fun v => s ≤ v) := by
  have key : ∀ w ∈ Ico l r,
      d + 1 - ((s - l : ℕ) : ℝ) - R.nb w (fun v => v < l) ≤ R.nb w (fun v => s ≤ v) := by
    intro w hw
    simp only [mem_Ico] at hw
    have h1 := hdeg w (by omega)
    rw [R.deg_eq_nb, R.nb_split w _ (fun v => v < l) (fun v => l ≤ v) (fun v => by simp; omega)
      (fun v => by omega), R.nb_split w (fun v => l ≤ v) (fun v => l ≤ v ∧ v < s) (fun v => s ≤ v)
      (fun v => by omega) (fun v => by omega)] at h1
    have h2 := R.nb_Ico_le (w := w) (l := l) (r := s) (by omega) (by omega)
    linarith
  rw [E_symm, R.E_Ico l r hr, R.E_Ico l r hr]
  have := sum_le_sum key
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at this
  linarith

lemma count_down {s l r : ℕ} (hsl : s ≤ l) (_hlr : l ≤ r) (hr : r ≤ R.n) :
    ((r - l : ℕ) : ℝ) * (d + 1 - ((r - s : ℕ) : ℝ))
      - R.E (fun w => l ≤ w ∧ w < r) (fun v => r ≤ v)
      ≤ R.E (fun v => v < s) (fun w => l ≤ w ∧ w < r) := by
  have key : ∀ w ∈ Ico l r,
      d + 1 - ((r - s : ℕ) : ℝ) - R.nb w (fun v => r ≤ v) ≤ R.nb w (fun v => v < s) := by
    intro w hw
    simp only [mem_Ico] at hw
    have h1 := hdeg w (by omega)
    rw [R.deg_eq_nb, R.nb_split w _ (fun v => v < s) (fun v => s ≤ v) (fun v => by simp; omega)
      (fun v => by omega), R.nb_split w (fun v => s ≤ v) (fun v => s ≤ v ∧ v < r) (fun v => r ≤ v)
      (fun v => by omega) (fun v => by omega)] at h1
    have h2 := R.nb_Ico_le (w := w) (l := s) (r := r) (by omega) (by omega)
    linarith
  rw [E_symm R (fun v => v < s), R.E_Ico l r hr, R.E_Ico l r hr]
  have := sum_le_sum key
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at this
  linarith

/-- Zhu's kernel bound (3.7), forward form. -/
lemma K_low {a t u : ℕ} (htu : t ≤ u) (hn : a + t ≤ R.n) :
    (t : ℝ) * (d + 1 - u) - R.q a ≤ R.K (a + t) (a + u) := by
  have h := R.count_up d hdeg (l := a) (r := a + t) (s := a + u) (by omega) (by omega) hn
  simp only [Nat.add_sub_cancel_left] at h
  have h1 : R.E (fun v => v < a) (fun w => a ≤ w ∧ w < a + t) ≤ R.q a :=
    R.E_mono _ _ _ _ (fun _ h => h) (fun _ h => h.1)
  have h2 : R.E (fun w => a ≤ w ∧ w < a + t) (fun v => a + u ≤ v) ≤ R.K (a + t) (a + u) := by
    unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
    exact R.E_mono _ _ _ _ (fun _ h => h.2) (fun _ h => h)
  linarith

/-- Zhu's kernel bound (3.7), mirrored form. -/
lemma K_low' {b t u : ℕ} (htu : t ≤ u) (hub : u ≤ b) (hb : b ≤ R.n) :
    (t : ℝ) * (d + 1 - u) - R.q b ≤ R.K (b - u) (b - t) := by
  have h := R.count_down d hdeg (s := b - u) (l := b - t) (r := b) (by omega) (by omega) hb
  have e1 : b - (b - t) = t := by omega
  have e2 : b - (b - u) = u := by omega
  rw [e1, e2] at h
  have h1 : R.E (fun w => b - t ≤ w ∧ w < b) (fun v => b ≤ v) ≤ R.q b :=
    R.E_mono _ _ _ _ (fun _ h => h.2) (fun _ h => h)
  have h2 : R.E (fun v => v < b - u) (fun w => b - t ≤ w ∧ w < b) ≤ R.K (b - u) (b - t) := by
    unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
    exact R.E_mono _ _ _ _ (fun _ h => h) (fun _ h => h.1)
  linarith

/-- Two consecutive cuts of size `d - 1` sharing no edge force a large next cut. -/
lemma q_two_step {a : ℕ} (ha : a + 1 < R.n) (hK : R.K a (a + 1) = 0)
    (hqa1 : R.q (a + 1) = d - 1) : 2 * d - 3 ≤ R.q (a + 2) := by
  -- q (a+1) = K a (a+1) + nb a (≥ a+1)
  have hs1 : R.q (a + 1) = R.K a (a + 1) + R.nb a (fun v => a + 1 ≤ v) := by
    unfold q
    rw [R.E_split_left _ (fun u => u < a) (fun u => u = a) _ (fun u => by omega) (fun u => by omega),
      R.E_single (by omega)]
    unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
  have hA : d - 1 ≤ R.nb a (fun v => a + 1 ≤ v) := by linarith
  have hA2 : R.nb a (fun v => a + 1 ≤ v) ≤ 1 + R.nb a (fun v => a + 2 ≤ v) := by
    rw [R.nb_split a (fun v => a + 1 ≤ v) (fun v => a + 1 ≤ v ∧ v < a + 2) (fun v => a + 2 ≤ v)
      (fun v => by omega) (fun v => by omega)]
    have := R.nb_Ico_le (w := a) (l := a) (r := a + 2) le_rfl (by omega)
    have h3 := R.nb_mono a (Q := fun v => a + 1 ≤ v ∧ v < a + 2) (Q' := fun v => a ≤ v ∧ v < a + 2)
      (fun v h => ⟨by omega, h.2⟩)
    simp only [Nat.add_sub_cancel_left] at this; push_cast at this; linarith
  -- vertex a+1
  have hB0 : R.nb (a + 1) (fun v => v < a) ≤ 0 := by
    rw [← R.E_single (a := a + 1) (by omega), E_symm]
    have : R.E (fun v => v < a) (fun w => w = a + 1) ≤ R.K a (a + 1) := by
      unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
      exact R.E_mono _ _ _ _ (fun _ h => h) (fun _ h => by omega)
    linarith
  have hB : d - 1 ≤ R.nb (a + 1) (fun v => a + 2 ≤ v) := by
    have h1 := hdeg (a + 1) ha
    rw [R.deg_eq_nb, R.nb_split _ _ (fun v => v < a) (fun v => a ≤ v) (fun v => by simp; omega)
      (fun v => by omega), R.nb_split _ (fun v => a ≤ v) (fun v => a ≤ v ∧ v < a + 2)
      (fun v => a + 2 ≤ v) (fun v => by omega) (fun v => by omega)] at h1
    have h2 := R.nb_Ico_le (w := a + 1) (l := a) (r := a + 2) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h2; push_cast at h2
    linarith
  have hC : R.nb a (fun v => a + 2 ≤ v) + R.nb (a + 1) (fun v => a + 2 ≤ v) ≤ R.q (a + 2) := by
    rw [← R.E_single (by omega), ← R.E_single (a := a + 1) ha,
      ← R.E_split_left (fun u => u = a ∨ u = a + 1) _ _ _ (fun u => Iff.rfl) (fun u => by omega)]
    exact R.E_mono _ _ _ _ (fun _ h => by omega) (fun _ h => h)
  linarith

end deg

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part PL09
section
namespace OMA.S_arxiv_2212_03571_c2

open Finset

def diagCut (ev : Bool) (d k i : ℕ) : ℕ :=
  if i = 0 then k else max (if ev then 4 else 0) (i*(d+1-i)-k)

def pairCut (ev : Bool) (d k i j : ℕ) : ℕ :=
  if i = j then 2 * diagCut ev d k i else
    max (2 * (min i j * (d+1-max i j) - k))
      (if ev then diagCut ev d k i + diagCut ev d k j - d * (max i j - min i j)
       else 0)

def rowTest (ev : Bool) (d k : ℕ) (w : List ℕ) (i : ℕ) : Bool :=
  decide (20000 ≤ ((List.range w.length).map
    (fun j => pairCut ev d k i j * w[j]?.getD 0)).sum)

/-- Dual weights (scale 10000) of the low-cut kernel A_(d,k), 4 ≤ d ≤ 20, 2 ≤ k ≤ d - 2. -/
def tableLow : List (ℕ × ℕ × List ℕ) := [
  (4, 2, [5000,5000,0,2500]),
  (5, 2, [5000,3334,0,0,1667]),
  (5, 3, [3334,4879,244,814,1464]),
  (6, 2, [5000,2500,0,0,0,1250]),
  (6, 3, [3334,3231,154,0,462,1077]),
  (6, 4, [2500,4795,411,685,0,1439]),
  (7, 2, [5000,2000,0,0,0,0,1000]),
  (7, 3, [3334,2420,108,0,0,303,864]),
  (7, 4, [2500,3158,264,0,395,0,1053]),
  (7, 5, [2000,4916,169,778,0,22,1303]),
  (8, 2, [5000,1667,0,0,0,0,0,834]),
  (8, 3, [3334,1936,81,0,0,0,216,726]),
  (8, 4, [2500,2360,188,0,0,263,0,843]),
  (8, 5, [2000,3224,111,108,359,0,13,971]),
  (8, 6, [1667,5000,0,834,0,0,0,1250]),
  (9, 2, [5000,1429,0,0,0,0,0,0,715]),
  (9, 3, [3334,1615,63,0,0,0,0,162,628]),
  (9, 4, [2500,1887,142,0,0,0,189,0,708]),
  (9, 5, [2000,2401,81,79,0,241,0,9,787]),
  (9, 6, [1667,3272,0,187,328,0,0,0,935]),
  (9, 7, [1429,4989,24,611,105,0,3,64,1049]),
  (10, 2, [5000,1250,0,0,0,0,0,0,0,625]),
  (10, 3, [3334,1386,51,0,0,0,0,0,126,555]),
  (10, 4, [2500,1574,112,0,0,0,0,144,0,613]),
  (10, 5, [2000,1915,62,61,0,0,175,0,6,667]),
  (10, 6, [1667,2431,0,139,0,221,0,0,0,760]),
  (10, 7, [1429,3306,2,80,380,0,0,1,8,869]),
  (10, 8, [1250,4988,25,469,169,0,0,5,86,930]),
  (11, 2, [5000,1112,0,0,0,0,0,0,0,0,556]),
  (11, 3, [3334,1214,42,0,0,0,0,0,0,102,497]),
  (11, 4, [2500,1352,91,0,0,0,0,0,113,0,541]),
  (11, 5, [2000,1594,50,49,0,0,0,133,0,5,581]),
  (11, 6, [1667,1936,0,108,0,0,162,0,0,0,646]),
  (11, 7, [1429,2455,1,60,60,205,0,0,1,6,714]),
  (11, 8, [1250,3334,0,0,417,0,0,0,0,0,834]),
  (11, 9, [1112,4992,18,446,68,68,0,2,2,117,806]),
  (12, 2, [5000,1000,0,0,0,0,0,0,0,0,0,500]),
  (12, 3, [3334,1081,35,0,0,0,0,0,0,0,84,451]),
  (12, 4, [2500,1185,75,0,0,0,0,0,0,92,0,485]),
  (12, 5, [2000,1366,41,40,0,0,0,0,106,0,4,516]),
  (12, 6, [1667,1609,0,87,0,0,0,124,0,0,0,564]),
  (12, 7, [1429,1953,1,48,47,0,151,0,0,1,4,611]),
  (12, 8, [1250,2474,0,0,106,191,0,0,0,0,0,688]),
  (12, 9, [1112,3329,5,6,314,58,0,0,1,1,26,743]),
  (12, 10, [1000,4988,25,398,5,117,0,0,4,31,62,760]),
  (13, 2, [5000,910,0,0,0,0,0,0,0,0,0,0,455]),
  (13, 3, [3334,974,30,0,0,0,0,0,0,0,0,70,412]),
  (13, 4, [2500,1056,63,0,0,0,0,0,0,0,76,0,440]),
  (13, 5, [2000,1196,34,34,0,0,0,0,0,86,0,3,464]),
  (13, 6, [1667,1378,0,72,0,0,0,0,99,0,0,0,501]),
  (13, 7, [1429,1622,1,39,39,0,0,116,0,0,1,3,536]),
  (13, 8, [1250,1967,0,0,85,0,141,0,0,0,0,0,590]),
  (13, 9, [1112,2489,0,1,47,225,0,0,0,0,0,4,649]),
  (13, 10, [1000,3327,8,6,241,98,0,0,0,2,1,36,684]),
  (13, 11, [910,4989,24,370,5,51,51,0,2,2,53,31,702]),
  (14, 2, [5000,834,0,0,0,0,0,0,0,0,0,0,0,417]),
  (14, 3, [3334,887,26,0,0,0,0,0,0,0,0,0,60,380]),
  (14, 4, [2500,952,54,0,0,0,0,0,0,0,0,64,0,403]),
  (14, 5, [2000,1064,29,29,0,0,0,0,0,0,71,0,2,423]),
  (14, 6, [1667,1205,0,61,0,0,0,0,0,81,0,0,0,452]),
  (14, 7, [1429,1388,1,33,32,0,0,0,93,0,0,1,3,479]),
  (14, 8, [1250,1633,0,0,70,0,0,109,0,0,0,0,0,520]),
  (14, 9, [1112,1978,0,1,38,38,132,0,0,0,0,0,3,561]),
  (14, 10, [1000,2500,0,0,0,250,0,0,0,0,0,0,0,625]),
  (14, 11, [910,3327,9,4,229,42,42,0,0,1,1,1,49,621]),
  (14, 12, [834,4991,19,352,0,0,89,0,0,3,0,71,0,664]),
  (15, 2, [5000,770,0,0,0,0,0,0,0,0,0,0,0,0,385]),
  (15, 3, [3334,814,23,0,0,0,0,0,0,0,0,0,0,51,353]),
  (15, 4, [2500,867,47,0,0,0,0,0,0,0,0,0,55,0,372]),
  (15, 5, [2000,959,25,25,0,0,0,0,0,0,0,60,0,2,389]),
  (15, 6, [1667,1072,0,52,0,0,0,0,0,0,67,0,0,0,412]),
  (15, 7, [1429,1213,1,28,28,0,0,0,0,76,0,0,1,2,434]),
  (15, 8, [1250,1396,0,0,59,0,0,0,88,0,0,0,0,0,466]),
  (15, 9, [1112,1641,0,1,31,31,0,103,0,0,0,0,0,3,496]),
  (15, 10, [1000,1987,0,0,0,68,125,0,0,0,0,0,0,0,542]),
  (15, 11, [910,2498,3,1,2,193,36,0,0,0,1,1,1,13,575]),
  (15, 12, [834,3328,10,0,219,0,73,0,0,0,2,0,0,55,577]),
  (15, 13, [770,4990,21,324,3,1,39,39,0,2,2,21,41,3,619]),
  (16, 2, [5000,715,0,0,0,0,0,0,0,0,0,0,0,0,0,358]),
  (16, 3, [3334,752,20,0,0,0,0,0,0,0,0,0,0,0,45,329]),
  (16, 4, [2500,797,41,0,0,0,0,0,0,0,0,0,0,47,0,345]),
  (16, 5, [2000,873,22,22,0,0,0,0,0,0,0,0,52,0,2,359]),
  (16, 6, [1667,965,0,45,0,0,0,0,0,0,0,57,0,0,0,379]),
  (16, 7, [1429,1078,1,24,24,0,0,0,0,0,64,0,0,1,2,397]),
  (16, 8, [1250,1219,0,0,50,0,0,0,0,72,0,0,0,0,0,422]),
  (16, 9, [1112,1403,0,1,27,27,0,0,83,0,0,0,0,0,2,447]),
  (16, 10, [1000,1648,0,0,0,57,0,97,0,0,0,0,0,0,0,481]),
  (16, 11, [910,1994,1,1,1,31,148,0,0,0,0,1,1,1,2,517]),
  (16, 12, [834,2497,4,0,4,147,64,0,0,0,0,1,0,0,19,540]),
  (16, 13, [770,3326,10,3,201,3,32,32,0,0,1,1,1,13,38,544]),
  (16, 14, [715,4991,20,305,3,1,0,70,0,0,3,0,36,19,1,588]),
  (17, 2, [5000,667,0,0,0,0,0,0,0,0,0,0,0,0,0,0,334]),
  (17, 3, [3334,699,18,0,0,0,0,0,0,0,0,0,0,0,0,39,309]),
  (17, 4, [2500,737,36,0,0,0,0,0,0,0,0,0,0,0,41,0,323]),
  (17, 5, [2000,801,19,19,0,0,0,0,0,0,0,0,0,45,0,2,335]),
  (17, 6, [1667,878,0,39,0,0,0,0,0,0,0,0,49,0,0,0,351]),
  (17, 7, [1429,970,1,21,21,0,0,0,0,0,0,54,0,0,1,2,366]),
  (17, 8, [1250,1083,0,0,43,0,0,0,0,0,61,0,0,0,0,0,387]),
  (17, 9, [1112,1225,0,1,23,23,0,0,0,69,0,0,0,0,0,2,407]),
  (17, 10, [1000,1408,0,0,0,49,0,0,79,0,0,0,0,0,0,0,434]),
  (17, 11, [910,1654,1,1,1,26,26,92,0,0,0,0,1,1,1,2,461]),
  (17, 12, [834,2000,0,0,0,0,167,0,0,0,0,0,0,0,0,0,500]),
  (17, 13, [770,2496,5,1,3,141,28,28,0,0,0,1,1,1,1,26,502]),
  (17, 14, [715,3326,11,3,189,3,0,58,0,0,0,2,0,1,22,22,520]),
  (17, 15, [667,4992,17,291,0,1,0,31,31,0,1,1,0,49,0,2,553]),
  (18, 2, [5000,625,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,313]),
  (18, 3, [3334,653,16,0,0,0,0,0,0,0,0,0,0,0,0,0,35,290]),
  (18, 4, [2500,685,32,0,0,0,0,0,0,0,0,0,0,0,0,37,0,303]),
  (18, 5, [2000,741,17,17,0,0,0,0,0,0,0,0,0,0,39,0,1,313]),
  (18, 6, [1667,805,0,35,0,0,0,0,0,0,0,0,0,43,0,0,0,327]),
  (18, 7, [1429,882,1,18,18,0,0,0,0,0,0,0,47,0,0,1,1,340]),
  (18, 8, [1250,974,0,0,38,0,0,0,0,0,0,52,0,0,0,0,0,358]),
  (18, 9, [1112,1087,0,1,20,20,0,0,0,0,58,0,0,0,0,0,2,374]),
  (18, 10, [1000,1230,0,0,0,42,0,0,0,65,0,0,0,0,0,0,0,396]),
  (18, 11, [910,1413,1,1,1,22,22,0,75,0,0,0,0,1,1,1,2,417]),
  (18, 12, [834,1659,0,0,0,0,48,88,0,0,0,0,0,0,0,0,0,447]),
  (18, 13, [770,1999,2,1,1,1,130,25,0,0,0,0,1,1,1,1,8,469]),
  (18, 14, [715,2496,6,1,2,135,0,50,0,0,0,0,1,0,1,1,29,474]),
  (18, 15, [667,3327,10,2,180,2,0,26,26,0,0,1,1,0,1,29,12,492]),
  (18, 16, [625,4992,17,272,2,0,0,0,56,0,0,2,0,15,29,1,0,528]),
  (19, 2, [5000,589,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,295]),
  (19, 3, [3334,613,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,274]),
  (19, 4, [2500,641,29,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,285]),
  (19, 5, [2000,688,15,15,0,0,0,0,0,0,0,0,0,0,0,35,0,1,294]),
  (19, 6, [1667,744,0,31,0,0,0,0,0,0,0,0,0,0,38,0,0,0,307]),
  (19, 7, [1429,809,1,16,16,0,0,0,0,0,0,0,0,41,0,0,1,1,318]),
  (19, 8, [1250,885,0,0,34,0,0,0,0,0,0,0,45,0,0,0,0,0,332]),
  (19, 9, [1112,978,0,1,18,18,0,0,0,0,0,49,0,0,0,0,0,1,346]),
  (19, 10, [1000,1091,0,0,0,37,0,0,0,0,55,0,0,0,0,0,0,0,364]),
  (19, 11, [910,1234,1,1,1,20,20,0,0,62,0,0,0,0,1,1,1,1,382]),
  (19, 12, [834,1418,0,0,0,0,41,0,71,0,0,0,0,0,0,0,0,0,405]),
  (19, 13, [770,1664,1,1,1,1,22,105,0,0,0,0,0,1,1,1,1,2,430]),
  (19, 14, [715,1998,3,1,1,2,100,45,0,0,0,0,0,1,0,1,1,11,446]),
  (19, 15, [667,2496,6,1,0,130,0,23,23,0,0,0,1,1,0,1,0,34,445]),
  (19, 16, [625,3327,10,0,174,0,0,0,48,0,0,0,1,0,0,0,35,0,472]),
  (19, 17, [589,4993,16,259,2,1,1,0,25,25,0,1,1,0,26,13,1,2,500]),
  (20, 2, [5000,556,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278]),
  (20, 3, [3334,577,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,260]),
  (20, 4, [2500,601,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,269]),
  (20, 5, [2000,643,14,14,0,0,0,0,0,0,0,0,0,0,0,0,31,0,1,277]),
  (20, 6, [1667,691,0,28,0,0,0,0,0,0,0,0,0,0,0,33,0,0,0,288]),
  (20, 7, [1429,747,1,15,15,0,0,0,0,0,0,0,0,0,36,0,0,1,1,298]),
  (20, 8, [1250,812,0,0,30,0,0,0,0,0,0,0,0,39,0,0,0,0,0,311]),
  (20, 9, [1112,889,0,1,16,16,0,0,0,0,0,0,43,0,0,0,0,0,1,322]),
  (20, 10, [1000,981,0,0,0,33,0,0,0,0,0,47,0,0,0,0,0,0,0,338]),
  (20, 11, [910,1095,1,1,1,17,17,0,0,0,53,0,0,0,0,1,1,1,1,352]),
  (20, 12, [834,1237,0,0,0,0,36,0,0,59,0,0,0,0,0,0,0,0,0,372]),
  (20, 13, [770,1421,1,1,1,1,19,19,68,0,0,0,0,0,1,1,1,1,1,391]),
  (20, 14, [715,1667,0,0,0,0,0,120,0,0,0,0,0,0,0,0,0,0,0,417]),
  (20, 15, [667,1998,3,1,0,3,96,21,21,0,0,0,0,1,1,0,1,0,16,421]),
  (20, 16, [625,2496,7,0,2,122,2,0,41,0,0,0,0,1,0,0,0,6,24,429]),
  (20, 17, [589,3327,10,2,163,2,1,0,22,22,0,0,1,1,0,1,8,24,2,450]),
  (20, 18, [556,4994,14,248,0,0,0,0,0,46,0,0,2,0,0,36,0,0,0,479])]

def lookupLow (d k : ℕ) : List ℕ :=
  ((tableLow.find? (fun c => c.1 == d && c.2.1 == k)).map (fun c => c.2.2)).getD []

/-- The weights add up to at most 10000 (d / (d - 1) - 1 / (100 d^3)). -/
def sumTest (d : ℕ) (w : List ℕ) : Bool :=
  decide (((List.range w.length).map (fun j => w[j]?.getD 0)).sum * ((d - 1) * (100 * d ^ 3)) ≤
    10000 * (100 * d ^ 4 - (d - 1)))

def goodLow (d k : ℕ) : Bool :=
  (lookupLow d k).length == d && (List.range d).all (rowTest false d k (lookupLow d k)) &&
    sumTest d (lookupLow d k)

theorem goodLow_all : (List.range 21).all (fun d => (List.range d).all (fun k =>
    !(decide (4 ≤ d) && decide (2 ≤ k) && decide (k + 2 ≤ d)) || goodLow d k)) = true := by
  decide +kernel


lemma dualBound {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (x w : ι → ℝ) (M : ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ i j, K i j = K j i)
    (hb : ∀ i, ∑ j, K i j * x j ≤ M)
    (hc : ∀ i, 1 ≤ ∑ j, K i j * w j) :
    ∑ i, x i ≤ M * ∑ i, w i := by
  calc
    _ ≤ ∑ i, (∑ j, K i j * w j) * x i := by
      apply sum_le_sum
      intro i _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc i) (hx i)
    _ = ∑ j, (∑ i, K j i * x i) * w j := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      rw [hK i j]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hw i)

lemma listSum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma goodLow_of {d k : ℕ} (hd : 4 ≤ d) (hd' : d ≤ 20) (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    goodLow d k = true := by
  have h := List.all_eq_true.mp goodLow_all d (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simpa [hd, hk, hkd] using h2

/-- The truncated kernel entry is below the true one. -/
lemma truncLow {d k : ℕ} {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hlow : ∀ t u, 1 ≤ t → t ≤ u → u < d → ((t * (d + 1 - u) : ℕ) : ℝ) - k ≤ K t u)
    (t u : ℕ) (htu : t ≤ u) (hu : u < d) : ((t * (d + 1 - u) - k : ℕ) : ℝ) ≤ K t u := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using hK 0 u
  rcases le_or_gt k (t * (d + 1 - u)) with h | h
  · rw [Nat.cast_sub h]
    exact hlow t u ht htu hu
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    exact hK t u

lemma pairCut_le {d k : ℕ} {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (hsym : ∀ i j, K i j = K j i) (h0 : (k : ℝ) ≤ K 0 0)
    (hlow : ∀ t u, 1 ≤ t → t ≤ u → u < d → ((t * (d + 1 - u) : ℕ) : ℝ) - k ≤ K t u)
    (i j : ℕ) (hi : i < d) (hj : j < d) : (pairCut false d k i j : ℝ) ≤ 2 * K i j := by
  unfold pairCut diagCut
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases h0' : i = 0
    · subst h0'
      rw [if_pos rfl]
      push_cast
      linarith
    · rw [if_neg h0']
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max,
        Nat.cast_zero]
      have := max_le (hK i i) (truncLow hK hlow i i le_rfl hi)
      linarith
  · rw [if_neg hij]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_zero]
    have hm : K i j = K (min i j) (max i j) := by
      rcases le_total i j with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, hsym]
    have h1 := truncLow hK hlow (min i j) (max i j) (min_le_max) (max_lt hi hj)
    have h2 := hK i j
    rw [max_le_iff]
    constructor <;> linarith

/-- Zhu's Lemma 3.5 for k ≥ 2 and d ≤ 20, from the kernel-checked dual weights. -/
lemma lowBlockSmall (d k : ℕ) (hd : 4 ≤ d) (hd' : d ≤ 20) (hk : 2 ≤ k) (hkd : k + 2 ≤ d)
    (K : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i)
    (h0 : (k : ℝ) ≤ K 0 0)
    (hlow : ∀ t u, 1 ≤ t → t ≤ u → u < d → ((t * (d + 1 - u) : ℕ) : ℝ) - k ≤ K t u)
    (hM : ∀ i < d, ∑ j ∈ Finset.range d, K i j * y j ≤ M) :
    ∑ j ∈ Finset.range d, y j ≤ M * ((d : ℝ) / (d - 1) - 1 / (100 * (d : ℝ) ^ 3)) := by
  have hg := goodLow_of hd hd' hk hkd
  set w := lookupLow d k with hw
  unfold goodLow at hg
  rw [← hw] at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨hlen, hrows⟩, hsum⟩ := hg
  let wr : ℕ → ℝ := fun j => ((w[j]?.getD 0 : ℕ) : ℝ) / 10000
  have wr0 : ∀ j, 0 ≤ wr j := fun j => by positivity
  -- rows
  have hrow : ∀ i < d, 1 ≤ ∑ j ∈ range d, K i j * wr j := by
    intro i hi
    have h := List.all_eq_true.mp hrows i (List.mem_range.mpr hi)
    unfold rowTest at h
    rw [decide_eq_true_eq, listSum_range, hlen] at h
    have hc : (20000 : ℝ) ≤ ∑ j ∈ range d, (pairCut false d k i j : ℝ) * ((w[j]?.getD 0 : ℕ) : ℝ) := by
      exact_mod_cast h
    have : ∑ j ∈ range d, (pairCut false d k i j : ℝ) * ((w[j]?.getD 0 : ℕ) : ℝ) ≤
        20000 * ∑ j ∈ range d, K i j * wr j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have := pairCut_le hK hsym h0 hlow i j hi (mem_range.mp hj)
      have hw0 : (0 : ℝ) ≤ ((w[j]?.getD 0 : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right this hw0
      simp only [wr]
      nlinarith
    linarith
  -- sum of weights
  have hS : ∑ j ∈ range d, wr j ≤ (d : ℝ) / (d - 1) - 1 / (100 * (d : ℝ) ^ 3) := by
    unfold sumTest at hsum
    rw [decide_eq_true_eq, listSum_range, hlen] at hsum
    have hd1 : (1 : ℕ) ≤ d := by omega
    have hle : d - 1 ≤ 100 * d ^ 4 := by
      have : d ≤ d ^ 4 := Nat.le_self_pow (by norm_num) d
      omega
    have hc : ((∑ j ∈ range d, (w[j]?.getD 0 : ℕ) : ℕ) : ℝ) * (((d : ℝ) - 1) * (100 * (d : ℝ) ^ 3)) ≤
        10000 * (100 * (d : ℝ) ^ 4 - ((d : ℝ) - 1)) := by
      have := (Nat.cast_le (α := ℝ)).mpr hsum
      push_cast [Nat.cast_sub hd1, Nat.cast_sub hle] at this
      push_cast
      linarith
    have hdr : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have e1 : ∑ j ∈ range d, wr j = ((∑ j ∈ range d, (w[j]?.getD 0 : ℕ) : ℕ) : ℝ) / 10000 := by
      simp only [wr]; push_cast; rw [sum_div]
    rw [e1]
    have hpos : 0 < ((d : ℝ) - 1) * (100 * (d : ℝ) ^ 3) :=
      mul_pos (by linarith) (by positivity)
    have hd1r : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    rw [div_sub_div _ _ hd1r (by positivity), div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  -- M is nonnegative
  have hM0 : 0 ≤ M := by
    have := hM 0 (by omega)
    have : 0 ≤ ∑ j ∈ range d, K 0 j * y j := sum_nonneg fun j _ => mul_nonneg (hK 0 j) (hy j)
    linarith
  -- dual bound on Fin d
  have hdual := dualBound (ι := Fin d) (fun i j => K i.val j.val) (fun i => y i.val)
    (fun i => wr i.val) M (fun i => hy _) (fun i => wr0 _) (fun i j => hsym _ _)
    (fun i => by
      have := hM i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * y j)] at this)
    (fun i => by
      have := hrow i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * wr j)] at this)
  rw [Fin.sum_univ_eq_sum_range (fun j => y j), Fin.sum_univ_eq_sum_range wr] at hdual
  exact hdual.trans (mul_le_mul_of_nonneg_left hS hM0)


lemma recipEnds {d k : ℕ} (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    1 / (k : ℝ) + 1 / ((d : ℝ) - k) ≤ 1 / 2 + 1 / ((d : ℝ) - 2) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd' : (k : ℝ) + 2 ≤ d := by exact_mod_cast hkd
  have a1 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have a2 : (d : ℝ) - k ≠ 0 := ne_of_gt (by linarith)
  have a3 : (d : ℝ) - 2 ≠ 0 := ne_of_gt (by linarith)
  rw [div_add_div _ _ a1 a2, div_add_div _ _ (by norm_num) a3,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by norm_num) (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (show (k : ℝ) ≤ d - 2 by linarith)),
    mul_nonneg (show (0 : ℝ) ≤ d by linarith)
      (mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (show (k : ℝ) ≤ d - 2 by linarith)))]

lemma pairSum (m : ℕ) : ∑ t ∈ range m, 1 / (((t : ℝ) + 1) * ((m : ℝ) - t)) =
    2 / ((m : ℝ) + 1) * ∑ t ∈ range m, 1 / ((t : ℝ) + 1) := by
  have hrefl : ∑ t ∈ range m, 1 / ((m : ℝ) - t) = ∑ t ∈ range m, 1 / ((t : ℝ) + 1) := by
    rw [← sum_range_reflect (fun t => 1 / ((t : ℝ) + 1)) m]
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hterm : ∀ t ∈ range m, 1 / (((t : ℝ) + 1) * ((m : ℝ) - t)) =
      1 / ((m : ℝ) + 1) * (1 / ((t : ℝ) + 1) + 1 / ((m : ℝ) - t)) := by
    intro t ht
    have := mem_range.mp ht
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) - t ≠ 0 := ne_of_gt (by
      have : (t : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith)
    have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, hrefl]
  ring

lemma logSqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x / Real.exp 1 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos 1))
  rw [Real.log_div hs.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hx.le]
  rw [h2]
  have : 2 * Real.sqrt x / Real.exp 1 = 2 * (Real.sqrt x / Real.exp 1) := by ring
  rw [this]
  linarith

lemma tailBound (m : ℕ) (hm : 19 ≤ m) :
    1 / 2 + 1 / (m : ℝ) + 2 / ((m : ℝ) + 1) * ∑ t ∈ range m, 1 / ((t : ℝ) + 1) ≤ 1 := by
  have hmr : (19 : ℝ) ≤ m := by exact_mod_cast hm
  have hH : ∑ t ∈ range m, 1 / ((t : ℝ) + 1) ≤ 1 + Real.log m := by
    have := harmonic_le_one_add_log m
    have e : ((harmonic m : ℚ) : ℝ) = ∑ t ∈ range m, 1 / ((t : ℝ) + 1) := by
      rw [harmonic]; push_cast; simp [one_div]
    rw [← e]; exact this
  have hL := logSqrt (show (0 : ℝ) < m by linarith)
  set s := Real.sqrt (m : ℝ) with hs
  have hs2 : s ^ 2 = m := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : (4.35 : ℝ) ≤ s := by nlinarith
  have he := Real.exp_one_gt_d9
  have hc : 2 * s / Real.exp 1 ≤ 0.736 * s := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  have hsum : ∑ t ∈ range m, 1 / ((t : ℝ) + 1) ≤ 1 + 0.736 * s := by linarith
  have hpos : (0 : ℝ) < 2 / ((m : ℝ) + 1) := by positivity
  have step : 2 / ((m : ℝ) + 1) * ∑ t ∈ range m, 1 / ((t : ℝ) + 1) ≤
      2 / ((m : ℝ) + 1) * (1 + 0.736 * s) := mul_le_mul_of_nonneg_left hsum hpos.le
  have key : 1 / (m : ℝ) + 2 / ((m : ℝ) + 1) * (1 + 0.736 * s) ≤ 1 / 2 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [show 1 / (m : ℝ) + 2 / ((m : ℝ) + 1) * (1 + 0.736 * s) =
        (2 * ((m : ℝ) + 1) + 4 * m * (1 + 0.736 * s)) / (2 * m * ((m : ℝ) + 1)) by
        field_simp; ring, div_le_iff₀ (by positivity)]
    rw [← hs2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hs0, mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hs0) hs0,
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hs0) hs0) hs0]
  linarith


lemma diagPos {d j : ℕ} (h1 : 1 ≤ j) (h2 : j < d) : d ≤ j * (d + 1 - j) := by
  obtain ⟨u, rfl⟩ : ∃ u, d = j + u := ⟨d - j, by omega⟩
  rw [show j + u + 1 - j = u + 1 by omega]
  nlinarith

/-- Zhu's Lemma 3.5 for k ≥ 2 and d ≥ 21, by the diagonal weights. -/
lemma lowBlockLarge (d k : ℕ) (hd : 21 ≤ d) (hk : 2 ≤ k) (hkd : k + 2 ≤ d)
    (K : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i)
    (h0 : (k : ℝ) ≤ K 0 0)
    (hlow : ∀ t u, 1 ≤ t → t ≤ u → u < d → ((t * (d + 1 - u) : ℕ) : ℝ) - k ≤ K t u)
    (hM : ∀ i < d, ∑ j ∈ Finset.range d, K i j * y j ≤ M) :
    ∑ j ∈ Finset.range d, y j ≤ M * ((d : ℝ) / (d - 1) - 1 / (100 * (d : ℝ) ^ 3)) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkdr : (k : ℝ) + 2 ≤ d := by exact_mod_cast hkd
  let D : ℕ → ℝ := fun j => if j = 0 then (k : ℝ) else ((j * (d + 1 - j) : ℕ) : ℝ) - k
  have hD : ∀ j < d, 2 ≤ D j := by
    intro j hj
    by_cases h : j = 0
    · simp only [D, h, if_true]; exact hkr
    · simp only [D, h, if_false]
      have := diagPos (Nat.one_le_iff_ne_zero.mpr h) hj
      have : (d : ℝ) ≤ ((j * (d + 1 - j) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
  have hKD : ∀ j < d, D j ≤ K j j := by
    intro j hj
    by_cases h : j = 0
    · subst h; simpa [D] using h0
    · simp only [D, h, if_false]
      exact hlow j j (Nat.one_le_iff_ne_zero.mpr h) le_rfl hj
  let w : ℕ → ℝ := fun j => 1 / D j
  have hw0 : ∀ j < d, 0 ≤ w j := fun j hj => by
    have := hD j hj; simp only [w]; positivity
  have hrow : ∀ i < d, 1 ≤ ∑ j ∈ range d, K i j * w j := by
    intro i hi
    have hsingle : K i i * w i ≤ ∑ j ∈ range d, K i j * w j :=
      single_le_sum (f := fun j => K i j * w j)
        (fun j hj => mul_nonneg (hK i j) (hw0 j (mem_range.mp hj))) (mem_range.mpr hi)
    have h2 := hD i hi
    have h3 := hKD i hi
    have : 1 ≤ K i i * w i := by
      simp only [w]
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      linarith
    linarith
  -- the sum of the weights
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hm : 19 ≤ m := by omega
  have hS : ∑ j ∈ range (m + 2), w j ≤ 1 := by
    rw [sum_range_succ', sum_range_succ']
    have hw00 : w 0 = 1 / (k : ℝ) := by simp [w, D]
    have hw1 : w (0 + 1) = 1 / (((m + 2 : ℕ) : ℝ) - k) := by
      simp only [w, D, zero_add, one_ne_zero, if_false, one_mul]
      congr 2
    have hwt : ∀ t ∈ range m, w (t + 1 + 1) ≤ 1 / (((t : ℝ) + 1) * ((m : ℝ) - t)) := by
      intro t ht
      have htm := mem_range.mp ht
      simp only [w, D, show t + 1 + 1 ≠ 0 by omega, if_false]
      have e : ((t + 1 + 1) * (m + 2 + 1 - (t + 1 + 1)) : ℕ) = (t + 2) * (m + 1 - t) := by
        rw [show m + 2 + 1 - (t + 1 + 1) = m + 1 - t by omega]
      rw [e]
      have hc : (((t + 2) * (m + 1 - t) : ℕ) : ℝ) = ((t : ℝ) + 2) * ((m : ℝ) + 1 - t) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have htr : (t : ℝ) + 1 ≤ m := by exact_mod_cast htm
      have hkm : (k : ℝ) ≤ m := by push_cast at hkdr; linarith
      have hp : 0 < ((t : ℝ) + 1) * ((m : ℝ) - t) := mul_pos (by positivity) (by linarith)
      apply one_div_le_one_div_of_le hp
      nlinarith
    have hpair := pairSum m
    have hends := recipEnds (d := m + 2) hk hkd
    have htail := tailBound m hm
    have hsumt := sum_le_sum hwt
    rw [hw00, hw1]
    push_cast at hends ⊢
    rw [show (m : ℝ) + 2 - 2 = m by ring] at hends
    linarith
  have hM0 : 0 ≤ M := by
    have := hM 0 (by omega)
    have : 0 ≤ ∑ j ∈ range (m + 2), K 0 j * y j :=
      sum_nonneg fun j _ => mul_nonneg (hK 0 j) (hy j)
    linarith
  have hdual := dualBound (ι := Fin (m + 2)) (fun i j => K i.val j.val) (fun i => y i.val)
    (fun i => w i.val) M (fun i => hy _) (fun i => hw0 _ i.isLt) (fun i j => hsym _ _)
    (fun i => by
      have := hM i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * y j)] at this)
    (fun i => by
      have := hrow i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * w j)] at this)
  rw [Fin.sum_univ_eq_sum_range (fun j => y j), Fin.sum_univ_eq_sum_range w] at hdual
  have hB : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1) - 1 / (100 * ((m + 2 : ℕ) : ℝ) ^ 3) := by
    push_cast
    have hmr : (19 : ℝ) ≤ m := by exact_mod_cast hm
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((m : ℝ) + 2) / ((m : ℝ) + 2 - 1) = 1 + 1 / ((m : ℝ) + 1) by
      rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, one_add_div hne]; congr 1; ring]
    have : 1 / (100 * ((m : ℝ) + 2) ^ 3) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
      have h2 : (m : ℝ) + 2 ≤ ((m : ℝ) + 2) ^ 3 := by nlinarith
      linarith
    linarith
  calc ∑ j ∈ range (m + 2), y j ≤ M * ∑ j ∈ range (m + 2), w j := hdual
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hS hM0
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hM0

/-- Zhu's Lemma 3.5 for a low cut of size k ≥ 2 (lane 2's interface), every d ≥ 4. -/
lemma lowBlock (d k : ℕ) (hd : 4 ≤ d) (hk : 2 ≤ k) (hkd : k + 2 ≤ d)
    (K : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i)
    (h0 : (k : ℝ) ≤ K 0 0)
    (hlow : ∀ t u, 1 ≤ t → t ≤ u → u < d → ((t * (d + 1 - u) : ℕ) : ℝ) - k ≤ K t u)
    (hM : ∀ i < d, ∑ j ∈ Finset.range d, K i j * y j ≤ M) :
    ∑ j ∈ Finset.range d, y j ≤ M * ((d : ℝ) / (d - 1) - 1 / (100 * (d : ℝ) ^ 3)) := by
  rcases le_or_gt d 20 with h | h
  · exact lowBlockSmall d k hd h hk hkd K y M hy hK hsym h0 hlow hM
  · exact lowBlockLarge d k (by omega) hk hkd K y M hy hK hsym h0 hlow hM

end OMA.S_arxiv_2212_03571_c2
end

-- Part P5
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

lemma sum_pt {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) (g : ℕ → ℝ) :
    ∑ i ∈ s, (if i = p then g i else 0) = g p := by
  rw [sum_eq_single p (fun b _ hb => if_neg hb) (fun h => absurd hp h), if_pos rfl]

namespace RD

variable (R : RD)

/-- Natural cut sizes. -/
noncomputable def qn (i : ℕ) : ℕ :=
  ((range R.n ×ˢ range R.n).filter (fun p => R.adj p.1 p.2 ∧ p.1 < i ∧ i ≤ p.2)).card

lemma q_eq_qn (i : ℕ) : R.q i = R.qn i := by
  unfold q E qn
  beta_reduce
  rw [card_eq_sum_ones, sum_filter]; push_cast
  rw [sum_product]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : R.adj u v ∧ u < i ∧ i ≤ v <;> simp [h]

lemma q_zero_of_ge {i : ℕ} (hi : R.n ≤ i) : R.q i = 0 := by
  unfold q E; apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v hv
  rw [if_neg]; simp only [mem_range] at hv; omega

lemma lt_of_q_pos {i : ℕ} (h : 0 < R.q i) : i < R.n := by
  by_contra hc; push Not at hc; rw [R.q_zero_of_ge hc] at h; exact lt_irrefl _ h

/-- The ranks `a, ..., e - 1` span a complete graph. -/
def cpl (a e : ℕ) : Prop :=
  ∀ v w, a ≤ v → v < e → a ≤ w → w < e → v ≠ w → R.adj v w

lemma K_complete {a t u e : ℕ} (hT : R.cpl a e) (htu : t ≤ u) (hue : a + u ≤ e)
    (he : e ≤ R.n) : (t : ℝ) * ((e : ℝ) - ((a + u : ℕ) : ℝ)) ≤ R.K (a + t) (a + u) := by
  unfold K E; rw [min_eq_left (by omega), max_eq_right (by omega)]
  beta_reduce
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico a (a + t)) ?_ ?_)
  · have hin : ∀ v ∈ Ico a (a + t), (e : ℝ) - ((a + u : ℕ) : ℝ) ≤
        ∑ w ∈ range R.n, (if R.adj v w ∧ v < a + t ∧ a + u ≤ w then (1 : ℝ) else 0) := by
      intro v hv
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ico (a + u) e) ?_ ?_)
      · simp only [mem_Ico] at hv
        rw [sum_congr rfl (fun w hw => by
          simp only [mem_Ico] at hw
          rw [if_pos ⟨hT v w (by omega) (by omega) (by omega) (by omega) (by omega), hv.2, hw.1⟩])]
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub hue]
      · intro w hw; simp only [mem_Ico, mem_range] at hw ⊢; omega
      · intros; split_ifs <;> norm_num
    calc (t : ℝ) * ((e : ℝ) - ((a + u : ℕ) : ℝ))
        = ∑ v ∈ Ico a (a + t), ((e : ℝ) - ((a + u : ℕ) : ℝ)) := by
          simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel_left]
      _ ≤ _ := by
          refine le_trans (sum_le_sum hin) (le_of_eq ?_)
          apply sum_congr rfl; intro v _; apply sum_congr rfl; intro w _
          split_ifs <;> rfl
  · intro v hv; simp only [mem_Ico, mem_range] at hv ⊢; omega
  · intros; exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

/-! ### Block certificates -/

lemma single_cert {a : ℕ} (ha : 1 ≤ a) (han : a < R.n) (hq : 0 < R.q a) :
    R.Bnd a (a + 1) (1 / R.q a) := by
  have h := R.Bnd_of_cert (r := a + 1) ha (by omega) (fun _ => 1 / R.q a)
    (fun _ _ => by positivity) (fun j hj => by
      rw [Nat.Ico_succ_singleton, mem_singleton] at hj; subst hj
      rw [Nat.Ico_succ_singleton, sum_singleton, R.K_diag]; field_simp; rfl)
  rwa [Nat.Ico_succ_singleton, sum_singleton] at h

lemma pair_cert (d : ℕ) (hd : 2 ≤ d) {a : ℕ} (ha : 1 ≤ a) (hn : a + 2 ≤ R.n)
    (hqa : R.q a = d - 1) (hqb : R.q (a + 1) = d - 1) (hK : 1 ≤ R.K a (a + 1)) :
    R.Bnd a (a + 2) (2 / d) := by
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have e2 : ∀ f : ℕ → ℝ, ∑ i ∈ Ico a (a + 2), f i = f a + f (a + 1) := by
    intro f; rw [sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton, sum_singleton]
  have h := R.Bnd_of_cert ha hn (fun _ => 1 / (d : ℝ)) (fun _ _ => by positivity) (fun j hj => by
    rw [e2]
    simp only [mem_Ico] at hj
    rcases (show j = a ∨ j = a + 1 by omega) with rfl | rfl
    · rw [R.K_diag, hqa, R.K_symm]
      rw [← add_mul, ← div_eq_mul_one_div, le_div_iff₀ hdp]; linarith
    · rw [R.K_diag, hqb]
      rw [← add_mul, ← div_eq_mul_one_div, le_div_iff₀ hdp]; linarith)
  rw [e2] at h; convert h using 1; ring

section deg

variable (d : ℕ) (hd : 3 ≤ d) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
include hd hdeg

/-- The bridge block. -/
lemma bridge_cert {a : ℕ} (ha : 1 ≤ a) (hn : a + d + 1 ≤ R.n) (hq : R.q a = 1) :
    R.Bnd a (a + d + 1) (1 + 2 / ((d : ℝ) - 1)) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set c : ℝ := (d : ℝ) - 1 with hcdef
  set w : ℕ → ℝ := fun i => (if i = a then 1 else 0) + (if i = a + 1 then 1 / c else 0) +
    (if i = a + d then 1 / c else 0) with hw
  have m1 : a ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have m2 : a + 1 ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have m3 : a + d ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Ico a (a + d + 1), g i * w i =
      g a + g (a + 1) / c + g (a + d) / c := by
    intro g
    simp only [hw, mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_pt m1, sum_pt m2, sum_pt m3]; ring
  have h := R.Bnd_of_cert ha hn w (fun i _ => by
      simp only [hw]; have : 0 < 1 / c := by positivity
      split_ifs <;> linarith) (fun j hj => by
    rw [hsum (fun i => R.K i j)]
    simp only [mem_Ico] at hj
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have k1 : 0 ≤ R.K (a + 1) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    have k2 : 0 ≤ R.K (a + d) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [add_zero] at k1 k2 ⊢; rw [R.K_diag, hq]; linarith
    · have l1 := R.K_low d hdeg (a := a) (t := 1) (u := u) (by omega) (by omega)
      have l2 := R.K_low d hdeg (a := a) (t := u) (u := d) (by omega) (by omega)
      rw [hq] at l1 l2
      rw [R.K_symm (a + d)]
      have hsum2 : c ≤ R.K (a + 1) (a + u) + R.K (a + u) (a + d) := by
        rw [hcdef]; push_cast at l1 l2; nlinarith
      have h3 : 1 ≤ (R.K (a + 1) (a + u) + R.K (a + u) (a + d)) / c := by
        rw [le_div_iff₀ hc]; linarith
      rw [add_div] at h3
      linarith [R.K_nonneg a (a + u)])
  have hs : ∑ i ∈ Ico a (a + d + 1), w i = 1 + 2 / c := by
    have := hsum (fun _ => 1); simp only [one_mul] at this; rw [this]; ring
  rwa [hs] at h

/-- The bridge block followed by a cut of size `d - 1` and a second bridge. -/
lemma bridge2_cert {a : ℕ} (ha : 1 ≤ a) (hn : a + d + 2 ≤ R.n) (hq : R.q a = 1)
    (hq1 : R.q (a + d + 1) = d - 1) (hq2 : R.q (a + d + 2) = 1) :
    R.Bnd a (a + d + 2) (1 + 2 / ((d : ℝ) - 1) + 1 / ((d : ℝ) - 1) ^ 2) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set c : ℝ := (d : ℝ) - 1 with hcdef
  set w : ℕ → ℝ := fun i => (if i = a then 1 else 0) + (if i = a + 1 then 1 / c else 0) +
    (if i = a + d then 1 / c else 0) + (if i = a + d + 1 then 1 / c ^ 2 else 0) with hw
  have m1 : a ∈ Ico a (a + d + 2) := by simp only [mem_Ico]; omega
  have m2 : a + 1 ∈ Ico a (a + d + 2) := by simp only [mem_Ico]; omega
  have m3 : a + d ∈ Ico a (a + d + 2) := by simp only [mem_Ico]; omega
  have m4 : a + d + 1 ∈ Ico a (a + d + 2) := by simp only [mem_Ico]; omega
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Ico a (a + d + 2), g i * w i =
      g a + g (a + 1) / c + g (a + d) / c + g (a + d + 1) / c ^ 2 := by
    intro g
    simp only [hw, mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_pt m1, sum_pt m2, sum_pt m3, sum_pt m4]; ring
  have h := R.Bnd_of_cert ha hn w (fun i _ => by
      simp only [hw]; have : 0 < 1 / c := by positivity
      have : 0 < 1 / c ^ 2 := by positivity
      split_ifs <;> linarith) (fun j hj => by
    rw [hsum (fun i => R.K i j)]
    simp only [mem_Ico] at hj
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have k1 : 0 ≤ R.K (a + 1) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    have k2 : 0 ≤ R.K (a + d) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    have k4 : 0 ≤ R.K (a + d + 1) (a + u) / c ^ 2 := div_nonneg (R.K_nonneg _ _) (by positivity)
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [add_zero] at k1 k2 k4 ⊢; rw [R.K_diag, hq]; linarith
    rcases (show u ≤ d ∨ u = d + 1 by omega) with hud | rfl
    · have l1 := R.K_low d hdeg (a := a) (t := 1) (u := u) (by omega) (by omega)
      have l2 := R.K_low d hdeg (a := a) (t := u) (u := d) (by omega) (by omega)
      rw [hq] at l1 l2
      rw [R.K_symm (a + d)]
      have hsum2 : c ≤ R.K (a + 1) (a + u) + R.K (a + u) (a + d) := by
        rw [hcdef]; push_cast at l1 l2; nlinarith
      have h3 : 1 ≤ (R.K (a + 1) (a + u) + R.K (a + u) (a + d)) / c := by
        rw [le_div_iff₀ hc]; linarith
      rw [add_div] at h3
      rw [R.K_symm (a + d)] at k2
      linarith [R.K_nonneg a (a + u)]
    · have l3 := R.K_low' d hdeg (b := a + d + 2) (t := 1) (u := 2) (by omega) (by omega) hn
      rw [hq2, show a + d + 2 - 2 = a + d by omega, show a + d + 2 - 1 = a + d + 1 by omega]
        at l3
      rw [show a + (d + 1) = a + d + 1 by omega, R.K_diag, hq1]
      have l4 : (d : ℝ) - 2 ≤ R.K (a + d) (a + d + 1) := by push_cast at l3; linarith
      have h5 : 1 ≤ R.K (a + d) (a + d + 1) / c + ((d : ℝ) - 1) / c ^ 2 := by
        rw [← hcdef, show c / c ^ 2 = 1 / c by field_simp, ← add_div, le_div_iff₀ hc]
        linarith
      have k1' : 0 ≤ R.K (a + 1) (a + d + 1) / c := div_nonneg (R.K_nonneg _ _) hc.le
      linarith [R.K_nonneg a (a + d + 1)])
  have hs : ∑ i ∈ Ico a (a + d + 2), w i = 1 + 2 / c + 1 / c ^ 2 := by
    have := hsum (fun _ => 1); simp only [one_mul] at this; rw [this]; ring
  rwa [hs] at h

omit hdeg in
/-- A complete bridge block. -/
lemma cbridge_cert {a : ℕ} (ha : 1 ≤ a) (hn : a + d + 1 ≤ R.n) (hq : 1 ≤ R.q a)
    (hT : R.cpl a (a + d + 1)) :
    R.Bnd a (a + d + 1) (1 + 2 / ((d : ℝ) + 1)) := by
  have hc : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set c : ℝ := (d : ℝ) + 1 with hcdef
  set w : ℕ → ℝ := fun i => (if i = a then 1 else 0) + (if i = a + 1 then 1 / c else 0) +
    (if i = a + d then 1 / c else 0) with hw
  have m1 : a ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have m2 : a + 1 ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have m3 : a + d ∈ Ico a (a + d + 1) := by simp only [mem_Ico]; omega
  have hsum : ∀ g : ℕ → ℝ, ∑ i ∈ Ico a (a + d + 1), g i * w i =
      g a + g (a + 1) / c + g (a + d) / c := by
    intro g
    simp only [hw, mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_pt m1, sum_pt m2, sum_pt m3]; ring
  have h := R.Bnd_of_cert ha hn w (fun i _ => by
      simp only [hw]; have : 0 < 1 / c := by positivity
      split_ifs <;> linarith) (fun j hj => by
    rw [hsum (fun i => R.K i j)]
    simp only [mem_Ico] at hj
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have k1 : 0 ≤ R.K (a + 1) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    have k2 : 0 ≤ R.K (a + d) (a + u) / c := div_nonneg (R.K_nonneg _ _) hc.le
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp only [add_zero] at k1 k2 ⊢; rw [R.K_diag]; linarith
    · have l1 := R.K_complete hT (t := 1) (u := u) (by omega) (by omega) hn
      have l2 := R.K_complete hT (t := u) (u := d) (by omega) (by omega) hn
      rw [R.K_symm (a + d)]
      have hsum2 : c ≤ R.K (a + 1) (a + u) + R.K (a + u) (a + d) := by
        rw [hcdef]; push_cast at l1 l2; nlinarith
      have h3 : 1 ≤ (R.K (a + 1) (a + u) + R.K (a + u) (a + d)) / c := by
        rw [le_div_iff₀ hc]; linarith
      rw [add_div] at h3
      linarith [R.K_nonneg a (a + u)])
  have hs : ∑ i ∈ Ico a (a + d + 1), w i = 1 + 2 / c := by
    have := hsum (fun _ => 1); simp only [one_mul] at this; rw [this]; ring
  rwa [hs] at h

/-- The low-cut block, from lane 1's `lowBlock`. -/
lemma low_cert (k : ℕ) (hk : 2 ≤ k) (hkd : k + 2 ≤ d) {a : ℕ} (ha : 1 ≤ a)
    (hn : a + d ≤ R.n) (hq : R.q a = k) :
    R.Bnd a (a + d) ((d : ℝ) / ((d : ℝ) - 1) - 1 / (100 * (d : ℝ) ^ 3)) := by
  intro M hM
  have hL := OMA.S_arxiv_2212_03571_c2.lowBlock d k (by omega) hk hkd
    (fun i j => R.K (a + i) (a + j)) (fun j => if j < d then R.y (a + j) else 0) M
    (fun i => by
      split_ifs with h
      · exact R.y_nonneg (by omega) (by omega)
      · exact le_rfl)
    (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _)
    (by simp only [add_zero]; rw [R.K_diag, hq])
    (fun t u ht htu hud => by
      have l := R.K_low d hdeg (a := a) (t := t) (u := u) htu (by omega)
      rw [hq] at l
      have : (((t * (d + 1 - u) : ℕ)) : ℝ) = (t : ℝ) * ((d : ℝ) + 1 - u) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact l)
    (fun i hi => by
      have e1 : ∑ j ∈ range d, R.K (a + i) (a + j) * (if j < d then R.y (a + j) else 0) =
          ∑ j ∈ Ico a (a + d), R.K (a + i) j * R.y j := by
        rw [sum_Ico_eq_sum_range, show a + d - a = d by omega]
        apply sum_congr rfl; intro j hj; rw [if_pos (mem_range.mp hj)]
      rw [e1]
      calc _ ≤ ∑ j ∈ Ico 1 R.n, R.K (a + i) j * R.y j := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [mem_Ico] at hj ⊢; omega
            · intro j hj _; simp only [mem_Ico] at hj
              exact mul_nonneg (R.K_nonneg _ _) (R.y_nonneg (by omega) (by omega))
        _ = R.μ * R.V (a + i) := R.flux _ (by omega)
        _ ≤ M := hM _ (by simp only [mem_Ico]; omega))
  have e2 : ∑ j ∈ range d, (if j < d then R.y (a + j) else 0) = ∑ j ∈ Ico a (a + d), R.y j := by
    rw [sum_Ico_eq_sum_range, show a + d - a = d by omega]
    apply sum_congr rfl; intro j hj; rw [if_pos (mem_range.mp hj)]
  rw [e2] at hL; linarith

end deg

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P6
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

lemma num1 (d : ℝ) (hd : 3 ≤ d) : 1 / d ≤ 1 / (d - 1) - 1 / (100 * d ^ 3) := by
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d := by linarith
  rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ h2 (by positivity)]
  nlinarith [pow_pos h2 3, pow_pos h2 2]

lemma num2 (d : ℝ) (hd : 3 ≤ d) : 2 / d ≤ 2 / (d - 1) - 1 / (100 * d ^ 3) := by
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d := by linarith
  rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ h2 (by positivity)]
  nlinarith [pow_pos h2 3, pow_pos h2 2]

lemma num3 (d : ℝ) (hd : 3 ≤ d) : 1 + 2 / (d + 1) ≤ (d + 1) / (d - 1) - 1 / (100 * d ^ 3) := by
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d := by linarith
  rw [div_sub_div _ _ h1.ne' (by positivity), one_add_div (by linarith),
    div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [pow_pos h2 3, pow_pos h2 2, pow_pos h2 4]

lemma num4 (d : ℝ) (hd : 3 ≤ d) :
    1 + 2 / (d - 1) + 1 / (d - 1) ^ 2 ≤ (d + 2) / (d - 1) - 1 / (100 * d ^ 3) := by
  have h1 : 0 < d - 1 := by linarith
  have h2 : 0 < d := by linarith
  have e : (d + 2) / (d - 1) - 1 / (100 * d ^ 3) - (1 + 2 / (d - 1) + 1 / (d - 1) ^ 2) =
      ((d - 2) * 100 * d ^ 3 - (d - 1) ^ 2) / ((d - 1) ^ 2 * (100 * d ^ 3)) := by
    field_simp; ring
  have : 0 ≤ ((d - 2) * 100 * d ^ 3 - (d - 1) ^ 2) / ((d - 1) ^ 2 * (100 * d ^ 3)) := by
    apply div_nonneg _ (by positivity); nlinarith [pow_pos h2 3, pow_pos h2 2]
  linarith

open Classical

namespace RD

variable (R : RD)

lemma E_nat (P Q : ℕ → Prop) : ∃ k : ℕ, R.E P Q = k := by
  refine ⟨∑ u ∈ range R.n, ∑ v ∈ range R.n, if R.adj u v ∧ P u ∧ Q v then 1 else 0, ?_⟩
  unfold E; push_cast; rfl

lemma K_eq_zero_of_lt_one {i j : ℕ} (h : R.K i j < 1) : R.K i j = 0 := by
  obtain ⟨k, hk⟩ := R.E_nat (fun u => u < min i j) (fun v => max i j ≤ v)
  have hk' : R.K i j = k := hk
  rw [hk'] at h ⊢
  have : k < 1 := by exact_mod_cast h
  have : k = 0 := by omega
  simp [this]

lemma q_zero : R.q 0 = 0 := by
  unfold q E; apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v _
  rw [if_neg]; omega

/-- The unique crossing pair of a bridge cut. -/
lemma uniq_pair {a : ℕ} (h : R.qn a = 1) :
    ∃ s t, R.adj s t ∧ s < a ∧ a ≤ t ∧
      ∀ u v, R.adj u v → u < a → a ≤ v → u = s ∧ v = t := by
  unfold qn at h
  obtain ⟨⟨s, t⟩, hst⟩ := card_eq_one.mp h
  have hm : (s, t) ∈ (range R.n ×ˢ range R.n).filter
      (fun p => R.adj p.1 p.2 ∧ p.1 < a ∧ a ≤ p.2) := by rw [hst]; exact mem_singleton_self _
  simp only [mem_filter] at hm
  refine ⟨s, t, hm.2.1, hm.2.2.1, hm.2.2.2, fun u v huv hu hv => ?_⟩
  have hm2 : (u, v) ∈ (range R.n ×ˢ range R.n).filter
      (fun p => R.adj p.1 p.2 ∧ p.1 < a ∧ a ≤ p.2) := by
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨(R.rng _ _ huv).1, (R.rng _ _ huv).2⟩, huv, hu, hv⟩
  rw [hst, mem_singleton, Prod.mk.injEq] at hm2
  exact hm2

section deg

variable (d : ℕ) (hd : 3 ≤ d) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
include hdeg

/-- A cut near the end is large. -/
lemma near_end {a : ℕ} (han : a < R.n) (h : R.n ≤ a + d) : (d : ℝ) ≤ R.q a := by
  have l := R.K_low' d hdeg (b := R.n) (t := R.n - a) (u := R.n - a) le_rfl (by omega) le_rfl
  rw [R.q_zero_of_ge le_rfl, show R.n - (R.n - a) = a by omega, R.K_diag] at l
  have h1 : (1 : ℝ) ≤ ((R.n - a : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ R.n - a by omega)
  have h2 : ((R.n - a : ℕ) : ℝ) ≤ d := by exact_mod_cast (show R.n - a ≤ d by omega)
  nlinarith

/-- The first cut is large. -/
lemma q_one (hn : 1 < R.n) : (d : ℝ) ≤ R.q 1 := by
  have l := R.K_low d hdeg (a := 0) (t := 1) (u := 1) le_rfl (by omega)
  rw [R.q_zero, zero_add, R.K_diag] at l
  push_cast at l; linarith

omit hdeg in
/-- A block of `d + 1` ranks whose vertices outside `X` have all their neighbours in the block,
and whose exceptional vertices are pairwise adjacent, is complete. -/
lemma cpl_of_exc (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w) {a : ℕ} (he : a + d + 1 ≤ R.n)
    (X : Finset ℕ)
    (h1 : ∀ v, a ≤ v → v < a + d + 1 → v ∉ X → ∀ x, R.adj v x → a ≤ x ∧ x < a + d + 1)
    (h2 : ∀ v ∈ X, ∀ w ∈ X, v ≠ w → R.adj v w) : R.cpl a (a + d + 1) := by
  have key : ∀ v w, a ≤ v → v < a + d + 1 → a ≤ w → w < a + d + 1 → v ≠ w → v ∉ X →
      R.adj v w := by
    intro v w hv1 hv2 hw1 hw2 hvw hvX
    by_contra hc
    have hle := R.nb_le_card v (fun _ => True) (((Ico a (a + d + 1)).erase v).erase w) (by
      intro x _ hx _
      have := h1 v hv1 hv2 hvX x hx
      simp only [mem_erase, mem_Ico]
      refine ⟨?_, ?_, this⟩
      · rintro rfl; exact hc hx
      · rintro rfl; exact R.irr _ hx)
    rw [card_erase_of_mem (by simp only [mem_erase, mem_Ico]; omega),
      card_erase_of_mem (by simp only [mem_Ico]; omega), Nat.card_Ico] at hle
    have := hdeg v (by omega)
    rw [R.deg_eq_nb] at this
    have e : ((a + d + 1 - a - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [show a + d + 1 - a - 1 - 1 = d - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [e] at hle; linarith
  intro v w hv1 hv2 hw1 hw2 hvw
  by_cases hvX : v ∈ X
  · by_cases hwX : w ∈ X
    · exact h2 v hvX w hwX hvw
    · exact R.symm _ _ (key w v hw1 hw2 hv1 hv2 (Ne.symm hvw) hwX)
  · exact key v w hv1 hv2 hw1 hw2 hvw hvX

/-- A bridge block that reaches the last rank is complete. -/
lemma cpl_end {a : ℕ} (hq : R.qn a = 1) (he : a + d + 1 = R.n) : R.cpl a (a + d + 1) := by
  obtain ⟨s, t, hst, hs, ht, huniq⟩ := R.uniq_pair hq
  apply R.cpl_of_exc d hdeg (by omega) {t}
  · intro v hv1 hv2 hvX x hx
    refine ⟨?_, by have := (R.rng _ _ hx).2; omega⟩
    by_contra hc; push Not at hc
    have := (huniq x v (R.symm _ _ hx) hc hv1).2
    exact hvX (by rw [this]; exact mem_singleton_self _)
  · intro v hv w hw hvw
    rw [mem_singleton] at hv hw; exact absurd (hv.trans hw.symm) hvw

/-- In a block between two bridges that is not complete, the entry and the exit vertex are
distinct and not adjacent. -/
lemma terminals {a : ℕ} (hq : R.qn a = 1) (hq' : R.qn (a + d + 1) = 1)
    (hT : ¬ R.cpl a (a + d + 1)) (he : a + d + 1 ≤ R.n) :
    ∃ s t s' t', R.adj s t ∧ s < a ∧ a ≤ t ∧ R.adj s' t' ∧ a ≤ s' ∧ s' < a + d + 1 ∧
      a + d + 1 ≤ t' ∧ t ≠ s' ∧ ¬ R.adj t s' ∧
      (∀ u v, R.adj u v → u < a → a ≤ v → u = s ∧ v = t) ∧
      (∀ u v, R.adj u v → u < a + d + 1 → a + d + 1 ≤ v → u = s' ∧ v = t') := by
  obtain ⟨s, t, hst, hs, ht, hu⟩ := R.uniq_pair hq
  obtain ⟨s', t', hst', hs', ht', hu'⟩ := R.uniq_pair hq'
  have h1 : ∀ v, a ≤ v → v < a + d + 1 → v ∉ ({t, s'} : Finset ℕ) →
      ∀ x, R.adj v x → a ≤ x ∧ x < a + d + 1 := by
    intro v hv1 hv2 hvX x hx
    simp only [mem_insert, mem_singleton, not_or] at hvX
    constructor
    · by_contra hc; push Not at hc
      exact hvX.1 (hu x v (R.symm _ _ hx) hc hv1).2
    · by_contra hc; push Not at hc
      exact hvX.2 (hu' v x hx hv2 hc).1
  have hcpl : (t = s' ∨ R.adj t s') → R.cpl a (a + d + 1) := by
    intro hor
    apply R.cpl_of_exc d hdeg he {t, s'} h1
    intro v hv w hw hvw
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hor with heq | hadj
    · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all
    · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl hvw
      · exact hadj
      · exact R.symm _ _ hadj
      · exact absurd rfl hvw
  have hts : t ≠ s' := fun h => hT (hcpl (Or.inl h))
  have hna : ¬ R.adj t s' := fun h => hT (hcpl (Or.inr h))
  have hs'a : a ≤ s' := by
    by_contra hc; push Not at hc
    have := hu s' t' hst' hc (by omega)
    exact hna (by rw [this.1]; exact R.symm _ _ hst)
  exact ⟨s, t, s', t', hst, hs, ht, hst', hs'a, hs', ht', hts, hna, hu, hu'⟩

end deg

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P7
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

/-- End of a strict block that starts at a cut other than a bridge. -/
noncomputable def sEnd (d a : ℕ) : ℕ :=
  if d ≤ R.qn a then a + 1
  else if 2 ≤ R.qn a ∧ R.qn a + 2 ≤ d then a + d
  else if R.qn (a + 1) = d - 1 then (if 1 ≤ R.K a (a + 1) then a + 2 else a + 3)
  else if d ≤ R.qn (a + 1) then a + 2
  else a + 1 + d

/-- End of the block that starts at `a`, before the extension step. -/
noncomputable def rEnd (d a : ℕ) : ℕ :=
  if R.qn a = 1 then
    (if R.cpl a (a + d + 1) then a + d + 1
     else if R.qn (a + d + 1) = 1 then a + d + 1
     else if R.qn (a + d + 1) = d - 1 ∧ R.qn (a + d + 2) = 1 then a + d + 2
     else R.sEnd d (a + d + 1))
  else R.sEnd d a

/-- A good block: a bridge, then `d + 1` ranks that do not form a complete graph,
then a bridge. -/
def good (d a : ℕ) : Prop := R.qn a = 1 ∧ ¬ R.cpl a (a + d + 1) ∧ R.qn (a + d + 1) = 1

/-- End of the block that starts at `a`. -/
noncomputable def nxt (d a : ℕ) : ℕ :=
  if R.qn (R.rEnd d a) = d - 1 ∧ R.qn (R.rEnd d a + 1) = 1 then R.rEnd d a + 1
  else R.rEnd d a

/-- Invariant at block starts. -/
def Inv (d a : ℕ) : Prop := ¬ (R.qn a = d - 1 ∧ R.qn (a + 1) = 1)

section rules

variable (d : ℕ) (hd : 3 ≤ d) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
  (hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i) (hμ : 0 ≤ R.μ)
include hd hdeg hconn hμ

lemma sEnd_spec {a : ℕ} (ha : 1 ≤ a) (han : a < R.n) (hq1 : R.qn a ≠ 1) (hinv : R.Inv d a) :
    a < R.sEnd d a ∧ R.sEnd d a ≤ R.n ∧ R.sEnd d a ≤ a + d + 1 ∧
    R.Bnd a (R.sEnd d a)
      (((R.sEnd d a - a : ℕ) : ℝ) / ((d : ℝ) - 1) - 1 / (100 * (d : ℝ) ^ 3)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hqa : 1 ≤ R.q a := hconn a ha han
  have hqn : ∀ i, R.q i = (R.qn i : ℝ) := R.q_eq_qn
  have hqa1 : 1 ≤ R.qn a := by rw [hqn] at hqa; exact_mod_cast hqa
  have n1 := num1 d hd3
  have n2 := num2 d hd3
  by_cases h1 : d ≤ R.qn a
  · have e : R.sEnd d a = a + 1 := by unfold sEnd; rw [if_pos h1]
    rw [e]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hb := R.single_cert ha han (by linarith)
    apply Bnd.mono R hμ (by omega) (by omega) hb
    rw [show a + 1 - a = 1 by omega]; push_cast
    have : (d : ℝ) ≤ R.q a := by rw [hqn]; exact_mod_cast h1
    have := one_div_le_one_div_of_le (by linarith) this
    linarith
  by_cases h2 : 2 ≤ R.qn a ∧ R.qn a + 2 ≤ d
  · have e : R.sEnd d a = a + d := by unfold sEnd; rw [if_neg h1, if_pos h2]
    rw [e]
    have hend : a + d ≤ R.n := by
      by_contra hc'; push Not at hc'
      have := R.near_end d hdeg han (by omega)
      rw [hqn] at this; have : d ≤ R.qn a := by exact_mod_cast this
      omega
    refine ⟨by omega, hend, by omega, ?_⟩
    have hb := R.low_cert d hd hdeg (R.qn a) h2.1 h2.2 ha hend (hqn a)
    rw [show a + d - a = d by omega]; exact hb
  have hqd : R.qn a = d - 1 := by omega
  have hqaR : R.q a = (d : ℝ) - 1 := by
    rw [hqn, hqd, Nat.cast_sub (by omega)]; simp
  have hsa := R.single_cert ha han (by linarith)
  rw [hqaR] at hsa
  by_cases h3 : R.qn (a + 1) = d - 1
  · have hqbR : R.q (a + 1) = (d : ℝ) - 1 := by
      rw [hqn, h3, Nat.cast_sub (by omega)]; simp
    have ha1 : a + 1 < R.n := R.lt_of_q_pos (by linarith)
    by_cases h4 : 1 ≤ R.K a (a + 1)
    · have e : R.sEnd d a = a + 2 := by unfold sEnd; rw [if_neg h1, if_neg h2, if_pos h3, if_pos h4]
      rw [e]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hb := R.pair_cert d (by omega) ha (by omega) hqaR hqbR h4
      apply Bnd.mono R hμ (by omega) (by omega) hb
      rw [show a + 2 - a = 2 by omega]; push_cast; linarith
    · have e : R.sEnd d a = a + 3 := by unfold sEnd; rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]
      rw [e]
      have hK0 : R.K a (a + 1) = 0 := R.K_eq_zero_of_lt_one (by push Not at h4; exact h4)
      have hq2 := R.q_two_step d hdeg ha1 hK0 hqbR
      have ha2 : a + 2 < R.n := R.lt_of_q_pos (by linarith)
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hsb := R.single_cert (a := a + 1) (by omega) ha1 (by linarith)
      have hsc := R.single_cert (a := a + 2) (by omega) ha2 (by linarith)
      rw [hqbR] at hsb
      have hsc : R.Bnd (a + 2) (a + 3) (1 / R.q (a + 2)) := R.single_cert (a := a + 2) (by omega) ha2 (by linarith)
      have hj := Bnd.join R (show a ≤ a + 1 by omega) (show a + 1 ≤ a + 3 by omega) hsa
        (Bnd.join R (show a + 1 ≤ a + 2 by omega) (show a + 2 ≤ a + 3 by omega) hsb hsc)
      apply Bnd.mono R hμ (by omega) (by omega) hj
      rw [show a + 3 - a = 3 by omega]; push_cast
      have h6 : 1 / R.q (a + 2) ≤ 1 / (d : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h7 : (3 : ℝ) / ((d : ℝ) - 1) = 1 / ((d : ℝ) - 1) + 1 / ((d : ℝ) - 1) + 1 / ((d : ℝ) - 1) := by ring
      linarith
  · by_cases h5 : d ≤ R.qn (a + 1)
    · have e : R.sEnd d a = a + 2 := by unfold sEnd; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h5]
      rw [e]
      have hq1R : (d : ℝ) ≤ R.q (a + 1) := by rw [hqn]; exact_mod_cast h5
      have ha1 : a + 1 < R.n := R.lt_of_q_pos (by linarith)
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hsb : R.Bnd (a + 1) (a + 2) (1 / R.q (a + 1)) := R.single_cert (a := a + 1) (by omega) ha1 (by linarith)
      have hj := Bnd.join R (show a ≤ a + 1 by omega) (show a + 1 ≤ a + 2 by omega) hsa hsb
      apply Bnd.mono R hμ (by omega) (by omega) hj
      rw [show a + 2 - a = 2 by omega]; push_cast
      have h6 : 1 / R.q (a + 1) ≤ 1 / (d : ℝ) :=
        one_div_le_one_div_of_le (by linarith) hq1R
      have h7 : (2 : ℝ) / ((d : ℝ) - 1) = 1 / ((d : ℝ) - 1) + 1 / ((d : ℝ) - 1) := by ring
      linarith
    · have e : R.sEnd d a = a + 1 + d := by unfold sEnd; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h5]
      rw [e]
      have ha1 : a + 1 < R.n := by
        by_contra hc'; push Not at hc'
        have := R.near_end d hdeg han (by omega)
        linarith
      have hq1' : 1 ≤ R.qn (a + 1) := by
        have := hconn (a + 1) (by omega) ha1; rw [hqn] at this; exact_mod_cast this
      have hq1n : R.qn (a + 1) ≠ 1 := fun h => hinv ⟨hqd, h⟩
      have hlowc : 2 ≤ R.qn (a + 1) ∧ R.qn (a + 1) + 2 ≤ d := by omega
      have hend : a + 1 + d ≤ R.n := by
        by_contra hc'; push Not at hc'
        have := R.near_end d hdeg ha1 (by omega)
        rw [hqn] at this; have : d ≤ R.qn (a + 1) := by exact_mod_cast this
        omega
      refine ⟨by omega, hend, by omega, ?_⟩
      have hb := R.low_cert d hd hdeg (R.qn (a + 1)) hlowc.1 hlowc.2 (a := a + 1) (by omega) hend (hqn _)
      have hj := Bnd.join R (show a ≤ a + 1 by omega) (show a + 1 ≤ a + 1 + d by omega) hsa hb
      apply Bnd.mono R hμ (by omega) hend hj
      rw [show a + 1 + d - a = d + 1 by omega]; push_cast
      have h7 : ((d : ℝ) + 1) / ((d : ℝ) - 1) = 1 / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) := by ring
      linarith

lemma rEnd_spec {a : ℕ} (ha : 1 ≤ a) (han : a < R.n) (hinv : R.Inv d a) :
    a < R.rEnd d a ∧ R.rEnd d a ≤ R.n ∧ R.rEnd d a ≤ a + 2 * d + 2 ∧
    R.Bnd a (R.rEnd d a) (((R.rEnd d a - a : ℕ) : ℝ) / ((d : ℝ) - 1) -
      (if R.good d a then 0 else 1 / (100 * (d : ℝ) ^ 3))) ∧
    (R.good d a → R.rEnd d a = a + d + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hqn : ∀ i, R.q i = (R.qn i : ℝ) := R.q_eq_qn
  by_cases h1 : R.qn a = 1
  · have hq : R.q a = 1 := by rw [hqn, h1]; simp
    have he : a + d + 1 ≤ R.n := by
      by_contra hc'; push Not at hc'
      have := R.near_end d hdeg han (by omega)
      linarith
    by_cases h2 : R.cpl a (a + d + 1)
    · have e : R.rEnd d a = a + d + 1 := by unfold rEnd; rw [if_pos h1, if_pos h2]
      have hg : ¬ R.good d a := fun h => h.2.1 h2
      rw [e, if_neg hg]
      refine ⟨by omega, he, by omega, ?_, fun h => absurd h hg⟩
      have hb := R.cbridge_cert d hd ha he (by linarith) h2
      apply Bnd.mono R hμ (by omega) he hb
      rw [show a + d + 1 - a = d + 1 by omega]; push_cast
      exact num3 d hd3
    by_cases h3 : R.qn (a + d + 1) = 1
    · have e : R.rEnd d a = a + d + 1 := by unfold rEnd; rw [if_pos h1, if_neg h2, if_pos h3]
      have hg : R.good d a := ⟨h1, h2, h3⟩
      rw [e, if_pos hg]
      refine ⟨by omega, he, by omega, ?_, fun _ => rfl⟩
      have hb := R.bridge_cert d hd hdeg ha he hq
      apply Bnd.mono R hμ (by omega) he hb
      rw [show a + d + 1 - a = d + 1 by omega]; push_cast
      apply le_of_eq; field_simp; ring
    have hg : ¬ R.good d a := fun h => h3 h.2.2
    by_cases h4 : R.qn (a + d + 1) = d - 1 ∧ R.qn (a + d + 2) = 1
    · have e : R.rEnd d a = a + d + 2 := by unfold rEnd; rw [if_pos h1, if_neg h2, if_neg h3, if_pos h4]
      rw [e, if_neg hg]
      have hq2 : R.q (a + d + 2) = 1 := by rw [hqn, h4.2]; simp
      have hq1 : R.q (a + d + 1) = (d : ℝ) - 1 := by
        rw [hqn, h4.1, Nat.cast_sub (by omega)]; simp
      have he2 : a + d + 2 < R.n := R.lt_of_q_pos (by linarith)
      refine ⟨by omega, by omega, by omega, ?_, fun h => absurd h hg⟩
      have hb := R.bridge2_cert d hd hdeg ha (by omega) hq hq1 hq2
      apply Bnd.mono R hμ (by omega) (by omega) hb
      rw [show a + d + 2 - a = d + 2 by omega]; push_cast
      exact num4 d hd3
    · have e : R.rEnd d a = R.sEnd d (a + d + 1) := by
        unfold rEnd; rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]
      rw [e, if_neg hg]
      have he' : a + d + 1 < R.n := by
        rcases lt_or_eq_of_le he with h | h
        · exact h
        · exact absurd (R.cpl_end d hdeg h1 h) h2
      have hinv' : R.Inv d (a + d + 1) := h4
      obtain ⟨s1, s2, s3, s4⟩ := R.sEnd_spec d hd hdeg hconn hμ (a := a + d + 1) (by omega) he' h3 hinv'
      refine ⟨by omega, s2, by omega, ?_, fun h => absurd h hg⟩
      have hb := R.bridge_cert d hd hdeg ha he hq
      have hj := Bnd.join R (show a ≤ a + d + 1 by omega) (by omega) hb s4
      apply Bnd.mono R hμ (by omega) s2 hj
      rw [show R.sEnd d (a + d + 1) - a = (d + 1) + (R.sEnd d (a + d + 1) - (a + d + 1)) by omega]
      push_cast
      apply le_of_eq; field_simp; ring
  · have e : R.rEnd d a = R.sEnd d a := by unfold rEnd; rw [if_neg h1]
    have hg : ¬ R.good d a := fun h => h1 h.1
    rw [e, if_neg hg]
    obtain ⟨s1, s2, s3, s4⟩ := R.sEnd_spec d hd hdeg hconn hμ ha han h1 hinv
    exact ⟨s1, s2, by omega, s4, fun h => absurd h hg⟩

lemma nxt_spec {a : ℕ} (ha : 1 ≤ a) (han : a < R.n) (hinv : R.Inv d a) :
    a < R.nxt d a ∧ R.nxt d a ≤ R.n ∧ R.nxt d a ≤ a + (2 * d + 3) ∧
    R.Bnd a (R.nxt d a) (((R.nxt d a - a : ℕ) : ℝ) / ((d : ℝ) - 1) -
      (if R.good d a then 0 else 1 / (100 * (d : ℝ) ^ 3))) ∧
    R.Inv d (R.nxt d a) ∧ (R.good d a → R.nxt d a = a + d + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hqn : ∀ i, R.q i = (R.qn i : ℝ) := R.q_eq_qn
  obtain ⟨r1, r2, r3, r4, r5⟩ := R.rEnd_spec d hd hdeg hconn hμ ha han hinv
  set e := R.rEnd d a with he
  by_cases hx : R.qn e = d - 1 ∧ R.qn (e + 1) = 1
  · have en : R.nxt d a = e + 1 := by unfold nxt; rw [← he, if_pos hx]
    have hg : ¬ R.good d a := by
      intro h; have := r5 h; rw [this] at hx; rw [h.2.2] at hx; omega
    rw [en]; rw [if_neg hg] at r4 ⊢
    have hq2 : R.q (e + 1) = 1 := by rw [hqn, hx.2]; simp
    have hq1 : R.q e = (d : ℝ) - 1 := by rw [hqn, hx.1, Nat.cast_sub (by omega)]; simp
    have he1 : e + 1 < R.n := R.lt_of_q_pos (by linarith)
    refine ⟨by omega, by omega, by omega, ?_, ?_, fun h => absurd h hg⟩
    · have hs := R.single_cert (a := e) (by omega) (by omega) (by linarith)
      rw [hq1] at hs
      have hj := Bnd.join R (show a ≤ e by omega) (show e ≤ e + 1 by omega) r4 hs
      apply Bnd.mono R hμ (by omega) (by omega) hj
      rw [show e + 1 - a = (e - a) + 1 by omega]; push_cast
      apply le_of_eq; field_simp; ring
    · intro h; rw [hx.2] at h; omega
  · have en : R.nxt d a = e := by unfold nxt; rw [← he, if_neg hx]
    rw [en]
    exact ⟨r1, r2, by omega, r4, hx, r5⟩

end rules



end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P8
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

lemma cnt_lt (n : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (((((Ico 1 n : Finset ℕ)).filter (fun i : ℕ => (i : ℝ) < X)).card : ℕ) : ℝ) ≤ X := by
  have hsub : (Ico 1 n : Finset ℕ).filter (fun i : ℕ => (i : ℝ) < X) ⊆ Ico 1 ⌈X⌉₊ := by
    intro i hi; simp only [mem_filter, mem_Ico] at hi ⊢
    exact ⟨hi.1.1, Nat.lt_ceil.mpr hi.2⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Ico] at h1
  have h2 : (((⌈X⌉₊ - 1 : ℕ)) : ℝ) ≤ X := by
    rcases Nat.eq_zero_or_pos ⌈X⌉₊ with h | h
    · rw [h]; simp [hX]
    · rw [Nat.cast_sub h]; have := Nat.ceil_lt_add_one hX; push_cast; linarith
  calc _ ≤ (((⌈X⌉₊ - 1 : ℕ)) : ℝ) := by exact_mod_cast h1
    _ ≤ X := h2

lemma cnt_gt (n : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (((((Ico 1 n : Finset ℕ)).filter (fun j : ℕ => (n : ℝ) < j + X)).card : ℕ) : ℝ) ≤ X := by
  have h : ((Ico 1 n : Finset ℕ).filter (fun j : ℕ => (n : ℝ) < j + X)).card ≤
      ((Ico 1 n : Finset ℕ).filter (fun i : ℕ => (i : ℝ) < X)).card := by
    apply card_le_card_of_injOn (fun j => n - j)
    · intro j hj
      simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj
      simp only [Finset.mem_coe, mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub (by omega)]; linarith [hj.2]
    · intro j1 hj1 j2 hj2 he
      simp only [Finset.mem_coe, mem_filter, mem_Ico] at hj1 hj2
      simp only at he; omega
  calc _ ≤ (((((Ico 1 n : Finset ℕ)).filter (fun i : ℕ => (i : ℝ) < X)).card : ℕ) : ℝ) := by
        exact_mod_cast h
    _ ≤ X := cnt_lt n X hX

namespace RD

variable (R : RD)

/-- The block starts. -/
noncomputable def bs (Q : RD) (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if bs Q d k < Q.n then Q.nxt d (bs Q d k) else bs Q d k

section seq

variable (d : ℕ) (hd : 3 ≤ d) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
  (hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i) (hμ : 0 ≤ R.μ)
include hd hdeg hconn hμ

lemma bs_spec (hn : 2 ≤ R.n) (k : ℕ) :
    1 ≤ R.bs d k ∧ R.bs d k ≤ R.n ∧ R.Inv d (R.bs d k) ∧ min R.n (k + 1) ≤ R.bs d k := by
  induction k with
  | zero =>
    simp only [bs]
    refine ⟨le_rfl, by omega, ?_, by omega⟩
    intro h
    have := R.q_one d hdeg (by omega)
    rw [R.q_eq_qn, h.1, Nat.cast_sub (by omega)] at this
    simp at this; linarith
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    by_cases hlt : R.bs d k < R.n
    · have e : R.bs d (k + 1) = R.nxt d (R.bs d k) := by simp [bs, hlt]
      rw [e]
      obtain ⟨n1, n2, _, _, n5, _⟩ := R.nxt_spec d hd hdeg hconn hμ h1 hlt h3
      exact ⟨by omega, n2, n5, by omega⟩
    · have e : R.bs d (k + 1) = R.bs d k := by simp [bs, hlt]
      rw [e]; exact ⟨h1, h2, h3, by omega⟩

lemma bs_ex (hn : 2 ≤ R.n) : ∃ k, R.bs d k = R.n :=
  ⟨R.n - 1, by
    have := R.bs_spec d hd hdeg hconn hμ hn (R.n - 1)
    have : min R.n (R.n - 1 + 1) = R.n := by omega
    omega⟩

end seq

/-- The lower bound and the good-block count for minimum degree `d`. -/
theorem dclass (d : ℕ) (hd : 3 ≤ d) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
    (hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i)
    (hn : 3 ≤ R.n) (hμ0 : 0 < R.μ) (hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2) :
    ∃ m : ℕ, ∃ b : ℕ → ℕ, b 0 = 1 ∧ b m = R.n ∧ (∀ k < m, b k < b (k + 1)) ∧
      (∀ k < m, R.good d (b k) → b (k + 1) = b k + d + 1) ∧
      ((d : ℝ) - 1) * (2 - 2 * Real.cos (Real.pi / R.n)) ≤
        R.μ * (1 + 128 * ((2 * d + 3 : ℕ) : ℝ) / (R.n - 2)) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        R.μ * (1 / (100 * (d : ℝ) ^ 3)) * θ ^ 2 *
          (((range m).filter (fun k => ¬ R.good d (b k) ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) ≤
          R.n * (R.μ * (1 + 128 * ((2 * d + 3 : ℕ) : ℝ) / (R.n - 2)) / ((d : ℝ) - 1) -
            (2 - 2 * Real.cos (Real.pi / R.n))) ∧
        (R.n : ℝ) - 1 ≤ ((d : ℝ) + 1) * (((range m).filter (fun k => R.good d (b k))).card : ℝ) +
          ((2 * d + 3 : ℕ) : ℝ) * (((range m).filter (fun k => ¬ R.good d (b k) ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) + 2 * θ * R.n + ((2 * d + 3 : ℕ) : ℝ) := by
  have hμ : 0 ≤ R.μ := hμ0.le
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hex := R.bs_ex d hd hdeg hconn hμ (by omega)
  set m := Nat.find hex with hm
  set b := R.bs d with hb
  have hbm : b m = R.n := Nat.find_spec hex
  have hlt : ∀ k < m, b k < R.n := by
    intro k hk
    have h1 : b k ≤ R.n := (R.bs_spec d hd hdeg hconn hμ (by omega) k).2.1
    have h2 : b k ≠ R.n := Nat.find_min hex hk
    omega
  have hstep : ∀ k < m, b (k + 1) = R.nxt d (b k) := by
    intro k hk; have := hlt k hk; simp only [hb] at this ⊢; simp [bs, this]
  have hspec : ∀ k < m, b k < b (k + 1) ∧ b (k + 1) ≤ R.n ∧ b (k + 1) ≤ b k + (2 * d + 3) ∧
      R.Bnd (b k) (b (k + 1)) (((b (k + 1) - b k : ℕ) : ℝ) / ((d : ℝ) - 1) -
        (if R.good d (b k) then 0 else 1 / (100 * (d : ℝ) ^ 3))) ∧
      (R.good d (b k) → b (k + 1) = b k + d + 1) := by
    intro k hk
    have hs := R.bs_spec d hd hdeg hconn hμ (by omega) k
    rw [hstep k hk]
    obtain ⟨n1, n2, n3, n4, _, n6⟩ := R.nxt_spec d hd hdeg hconn hμ hs.1 (hlt k hk) hs.2.2.1
    exact ⟨n1, n2, n3, n4, n6⟩
  have hb0 : b 0 = 1 := rfl
  have hA := R.assemble hn hμ0 hX ((d : ℝ) - 1) (1 / (100 * (d : ℝ) ^ 3)) hc (by positivity)
    (2 * d + 3) b m (fun k => ¬ R.good d (b k))
    (fun k => ((b (k + 1) - b k : ℕ) : ℝ) / ((d : ℝ) - 1) -
        (if R.good d (b k) then 0 else 1 / (100 * (d : ℝ) ^ 3)))
    hb0 hbm (fun k hk => (hspec k hk).1) (fun k hk => (hspec k hk).2.2.1)
    (fun k hk => by
      by_cases hg : R.good d (b k)
      · rw [if_pos hg, if_neg (not_not.mpr hg)]
      · rw [if_neg hg, if_pos hg])
    (fun k hk => ((hspec k hk).2.2).2.1)
  refine ⟨m, b, hb0, hbm, fun k hk => (hspec k hk).1, fun k hk => ((hspec k hk).2.2).2.2,
    hA.1, fun θ hθ => ⟨by convert hA.2 θ hθ, ?_⟩⟩
  -- counting the lengths
  set L : ℕ := 2 * d + 3 with hL
  have hinc : ∀ k < m, b k ≤ b (k + 1) := fun k hk => (hspec k hk).1.le
  have htot : ((R.n : ℝ) - 1) = ∑ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) := by
    have := sum_blocks b m hinc (fun _ => (1 : ℝ))
    rw [hb0, hbm] at this
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at this
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; rw [this]
  set mid : ℕ → Prop := fun k => θ * R.n ≤ b k ∧ (b k : ℝ) + θ * R.n ≤ R.n with hmid
  have hsplit : ∀ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) ≤
      (if R.good d (b k) then ((d : ℝ) + 1) else 0) +
      (if ¬ R.good d (b k) ∧ mid k then (L : ℝ) else 0) +
      ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨s1, s2, s3, s4, s5⟩ := hspec k hk
    have hnn : 0 ≤ ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) :=
      sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    by_cases hg : R.good d (b k)
    · have e : ((b (k + 1) - b k : ℕ) : ℝ) = (d : ℝ) + 1 := by
        rw [s5 hg, show b k + d + 1 - b k = d + 1 by omega]; push_cast; ring
      rw [if_pos hg, if_neg (fun h => h.1 hg), e]; linarith
    by_cases hmk : mid k
    · rw [if_neg hg, if_pos ⟨hg, hmk⟩]
      have : ((b (k + 1) - b k : ℕ) : ℝ) ≤ L := by exact_mod_cast (show b (k + 1) - b k ≤ L by omega)
      linarith
    · rw [if_neg hg, if_neg (fun h => hmk h.2)]
      have hcard : ((b (k + 1) - b k : ℕ) : ℝ) = ∑ j ∈ Ico (b k) (b (k + 1)), (1 : ℝ) := by
        simp
      rw [hcard, zero_add, zero_add]
      apply sum_le_sum; intro j hj
      simp only [mem_Ico] at hj
      simp only [hmid, not_and_or, not_le] at hmk
      rcases hmk with h | h
      · have : (j : ℝ) < θ * R.n + L := by
          have : (j : ℝ) < b k + L := by exact_mod_cast (show j < b k + L by omega)
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
      · have : (R.n : ℝ) < j + θ * R.n := by
          have : (b k : ℝ) ≤ j := by exact_mod_cast hj.1
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
  have hsum := sum_le_sum hsplit
  rw [sum_add_distrib, sum_add_distrib] at hsum
  -- the three parts
  have p1 : ∑ k ∈ range m, (if R.good d (b k) then ((d : ℝ) + 1) else 0) =
      ((d : ℝ) + 1) * (((range m).filter (fun k => R.good d (b k))).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p2 : ∑ k ∈ range m, (if ¬ R.good d (b k) ∧ mid k then (L : ℝ) else 0) =
      (L : ℝ) * (((range m).filter (fun k => ¬ R.good d (b k) ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p3 : ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)),
      ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) ≤ 2 * θ * R.n + L := by
    rw [← sum_blocks b m hinc, hb0, hbm, sum_add_distrib, sum_boole, sum_boole]
    have q1 := cnt_lt R.n (θ * R.n + L) (by positivity)
    have q2 := cnt_gt R.n (θ * R.n) (by positivity)
    linarith
  rw [p1, p2] at hsum
  rw [htot]; linarith

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part P9
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

section graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (R : RD) (σ : Fin n ≃ Fin n)
  (hadj : ∀ u v, G.Adj u v ↔ R.adj (σ u) (σ v))

lemma split_dist {u v x : Fin n} (p : G.Walk u v) (hx : x ∈ p.support) :
    G.dist u x + G.dist x v ≤ p.length := by
  calc G.dist u x + G.dist x v ≤ (p.takeUntil x hx).length + (p.dropUntil x hx).length :=
        add_le_add (SimpleGraph.dist_le _) (SimpleGraph.dist_le _)
    _ = p.length := by rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]

lemma cross {u v : Fin n} (p : G.Walk u v) (i : ℕ) (hu : (σ u : ℕ) < i) (hv : i ≤ (σ v : ℕ)) :
    ∃ x y, x ∈ p.support ∧ y ∈ p.support ∧ G.Adj x y ∧ (σ x : ℕ) < i ∧ i ≤ (σ y : ℕ) := by
  obtain ⟨dt, hdm, h1, h2⟩ := p.exists_boundary_dart {w | (σ w : ℕ) < i} hu
    (by simp only [Set.mem_ofPred_eq, not_lt]; exact hv)
  refine ⟨dt.fst, dt.snd, SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts _ hdm,
    SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts _ hdm, dt.adj, h1, ?_⟩
  simp only [Set.mem_ofPred_eq, not_lt] at h2; exact h2

include hG hadj

/-- A good block adds three to the distance from the first rank. -/
lemma jump (d : ℕ) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w) {a : ℕ} (ha : 1 ≤ a)
    (hg : R.good d a) (he : a + d + 1 ≤ R.n) (r0 : Fin n) (hr0 : (σ r0 : ℕ) = 0) (X : ℕ)
    (hX : ∀ w : Fin n, a ≤ (σ w : ℕ) → X ≤ G.dist r0 w) :
    ∀ v : Fin n, a + d + 1 ≤ (σ v : ℕ) → X + 3 ≤ G.dist r0 v := by
  obtain ⟨s, t, s', t', _, _, _, _, hs'a, _, _, hts, hna, hu, hu'⟩ :=
    R.terminals d hdeg hg.1 hg.2.2 hg.2.1 he
  intro v hv
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r0 v
  obtain ⟨x, y, hx, _, hxy, hx1, hy1⟩ := cross G σ p (a + d + 1) (by omega) hv
  have hxs : (σ x : ℕ) = s' := (hu' _ _ ((hadj x y).mp hxy) hx1 hy1).1
  have h1 := split_dist G p hx
  have hxv : x ≠ v := by intro h; rw [h] at hx1; omega
  have h2 := hG.pos_dist_of_ne hxv
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist r0 x
  obtain ⟨x', y', _, hy', hxy', hx'1, hy'1⟩ := cross G σ q a (by omega) (by omega)
  have hyt : (σ y' : ℕ) = t := (hu _ _ ((hadj _ _).mp hxy') hx'1 hy'1).2
  have h3 := split_dist G q hy'
  have h4 : X ≤ G.dist r0 y' := hX y' (by omega)
  have hy'x : y' ≠ x := by intro h; apply hts; rw [← hyt, ← hxs, h]
  have h5 : 2 ≤ G.dist y' x := by
    have hpos := hG.pos_dist_of_ne hy'x
    have hn1 : G.dist y' x ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; intro hadj'
      apply hna; rw [← hyt, ← hxs]; exact (hadj _ _).mp hadj'
    omega
  omega

/-- The diameter is at least three times the number of good blocks. -/
theorem diam_ge (hRn : R.n = n) (d : ℕ) (hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w)
    (m : ℕ) (b : ℕ → ℕ) (hb0 : b 0 = 1) (hbm : b m = R.n) (hinc : ∀ k < m, b k < b (k + 1))
    (hgood : ∀ k < m, R.good d (b k) → b (k + 1) = b k + d + 1) :
    3 * ((range m).filter (fun k => R.good d (b k))).card ≤ G.diam := by
  have hmono : ∀ i j, i ≤ j → j ≤ m → b i ≤ b j := by
    intro i j hij hjm
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans (ih (by omega)) (hinc j (by omega)).le
  set F := (range m).filter (fun k => R.good d (b k)) with hF
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, card_empty, mul_zero]; exact Nat.zero_le _
  have hm : 0 < m := by
    obtain ⟨k, hk⟩ := hFne; simp only [hF, mem_filter, mem_range] at hk; omega
  have hn2 : 1 < n := by
    have h1 := hinc 0 hm; simp only [zero_add] at h1
    have := hmono 1 m (by omega) le_rfl; omega
  set r0 : Fin n := σ.symm ⟨0, by omega⟩ with hr0def
  have hr0 : (σ r0 : ℕ) = 0 := by simp [hr0def]
  set g : ℕ → ℕ := fun k => ((range k).filter (fun k' => R.good d (b k'))).card with hg
  have claim : ∀ k ≤ m, ∀ w : Fin n, b k ≤ (σ w : ℕ) → 3 * g k ≤ G.dist r0 w := by
    intro k
    induction k with
    | zero => intro _ w _; simp [hg]
    | succ k ih =>
      intro hk w hw
      have hgs : g (k + 1) = g k + (if R.good d (b k) then 1 else 0) := by
        simp only [hg]
        rw [Finset.range_add_one, filter_insert]
        by_cases h : R.good d (b k)
        · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
        · rw [if_neg h, if_neg h, add_zero]
      by_cases hgk : R.good d (b k)
      · rw [hgs, if_pos hgk]
        have hbk : 1 ≤ b k := by rw [← hb0]; exact hmono 0 k (by omega) (by omega)
        have hb1 := hgood k (by omega) hgk
        have hle : b (k + 1) ≤ R.n := by rw [← hbm]; exact hmono (k + 1) m hk le_rfl
        have := jump G hG R σ hadj d hdeg hbk hgk (by omega) r0 hr0 (3 * g k)
          (fun w hw => ih (by omega) w hw) w (by omega)
        omega
      · rw [hgs, if_neg hgk, add_zero]
        exact ih (by omega) w (le_trans (hinc k (by omega)).le hw)
  set ks := F.max' hFne with hks
  have hksF : ks ∈ F := F.max'_mem hFne
  simp only [hF, mem_filter, mem_range] at hksF
  have hb1 := hgood ks hksF.1 hksF.2
  have hq : R.qn (b ks + d + 1) = 1 := hksF.2.2.2
  have hlt : b (ks + 1) < n := by
    rw [hb1, ← hRn]; apply R.lt_of_q_pos; rw [R.q_eq_qn, hq]; norm_num
  set w : Fin n := σ.symm ⟨b (ks + 1), hlt⟩ with hwdef
  have hw : (σ w : ℕ) = b (ks + 1) := by simp [hwdef]
  have hc := claim (ks + 1) (by omega) w (by omega)
  have hgF : g (ks + 1) = F.card := by
    simp only [hg, hF]; congr 1; ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : k ≤ ks := F.le_max' k (by simp only [hF, mem_filter, mem_range]; exact ⟨h1, h2⟩)
      exact ⟨by omega, h2⟩
  have : Nonempty (Fin n) := ⟨r0⟩
  have hdiam := SimpleGraph.dist_le_diam (G := G)
    (SimpleGraph.connected_iff_ediam_ne_top.mp hG) (u := r0) (v := w)
  rw [hgF] at hc; omega

end graph

end OMA.P_arxiv_2212_03571_c2
end

-- Part P10
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

section bridge

variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma eig_aux (x : Fin n → ℝ) (μ : ℝ)
    (heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w) (u : ℕ) (hu : u < n) :
    ∑ v ∈ range n, (if (∃ hi : u < n, ∃ hj : v < n,
        G.Adj (Tuple.sort x ⟨u, hi⟩) (Tuple.sort x ⟨v, hj⟩)) then
        (if h : u < n then x (Tuple.sort x ⟨u, h⟩) else 0) -
          (if h : v < n then x (Tuple.sort x ⟨v, h⟩) else 0) else 0) =
      μ * (if h : u < n then x (Tuple.sort x ⟨u, h⟩) else 0) := by
  rw [Finset.sum_range]
  set τ := Tuple.sort x
  have hv : ∀ v : Fin n, (if (∃ hi : u < n, ∃ hj : (v : ℕ) < n,
        G.Adj (τ ⟨u, hi⟩) (τ ⟨v, hj⟩)) then
        (if h : u < n then x (τ ⟨u, h⟩) else 0) -
          (if h : (v : ℕ) < n then x (τ ⟨v, h⟩) else 0) else 0) =
      (if G.Adj (τ ⟨u, hu⟩) (τ v) then x (τ ⟨u, hu⟩) - x (τ v) else 0) := by
    intro v
    have e : (∃ hi : u < n, ∃ hj : (v : ℕ) < n, G.Adj (τ ⟨u, hi⟩) (τ ⟨v, hj⟩)) ↔
        G.Adj (τ ⟨u, hu⟩) (τ v) := ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, v.isLt, h⟩⟩
    rw [dif_pos hu, dif_pos v.isLt]
    by_cases h : G.Adj (τ ⟨u, hu⟩) (τ v)
    · rw [if_pos (e.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]
  rw [sum_congr rfl (fun v _ => hv v), dif_pos hu]
  rw [Equiv.sum_comp τ (fun w => if G.Adj (τ ⟨u, hu⟩) w then x (τ ⟨u, hu⟩) - x w else 0)]
  rw [← sum_filter, ← heig]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

lemma sum0_aux (x : Fin n → ℝ) (hsum : ∑ i, x i = 0) :
    ∑ i ∈ range n, (if h : i < n then x (Tuple.sort x ⟨i, h⟩) else 0) = 0 := by
  rw [Finset.sum_range]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  rw [Equiv.sum_comp (Tuple.sort x) x]; exact hsum

/-- Rank data of a graph and a vector, ranked by the sorting permutation. -/
noncomputable def mkRD (x : Fin n → ℝ) (μ : ℝ)
    (heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w)
    (hsum : ∑ i, x i = 0) : RD where
  n := n
  adj i j := ∃ hi : i < n, ∃ hj : j < n, G.Adj (Tuple.sort x ⟨i, hi⟩) (Tuple.sort x ⟨j, hj⟩)
  x i := if h : i < n then x (Tuple.sort x ⟨i, h⟩) else 0
  μ := μ
  symm := by
    rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩
  irr := by
    rintro u ⟨hu, _, h⟩; exact G.irrefl h
  rng := by
    rintro u v ⟨hu, hv, _⟩; exact ⟨hu, hv⟩
  mono := by
    intro u v huv hv
    rw [dif_pos (by omega), dif_pos hv]
    exact Tuple.monotone_sort x (show (⟨u, by omega⟩ : Fin n) ≤ ⟨v, hv⟩ from huv)
  eig := fun u hu => by convert eig_aux G x μ heig u hu
  sum0 := sum0_aux x hsum

variable (x : Fin n → ℝ) (μ : ℝ)
    (heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w)
    (hsum : ∑ i, x i = 0)

lemma mkRD_adj (a b : Fin n) :
    G.Adj a b ↔ (mkRD G x μ heig hsum).adj ((Tuple.sort x).symm a) ((Tuple.sort x).symm b) := by
  show G.Adj a b ↔ ∃ hi : (((Tuple.sort x).symm a : Fin n) : ℕ) < n,
    ∃ hj : (((Tuple.sort x).symm b : Fin n) : ℕ) < n,
    G.Adj (Tuple.sort x ⟨_, hi⟩) (Tuple.sort x ⟨_, hj⟩)
  simp only [Fin.eta, Equiv.apply_symm_apply]
  exact ⟨fun h => ⟨Fin.is_lt _, Fin.is_lt _, h⟩, fun ⟨_, _, h⟩ => h⟩

lemma mkRD_deg (w : ℕ) (hw : w < n) :
    (mkRD G x μ heig hsum).deg w = G.degree (Tuple.sort x ⟨w, hw⟩) := by
  simp only [RD.deg, mkRD]
  rw [Finset.sum_range]
  have hv : ∀ v : Fin n, (if (∃ hi : w < n, ∃ hj : (v : ℕ) < n,
      G.Adj ((Tuple.sort x) ⟨w, hi⟩) ((Tuple.sort x) ⟨v, hj⟩)) then (1 : ℝ) else 0) =
      (if G.Adj ((Tuple.sort x) ⟨w, hw⟩) ((Tuple.sort x) v) then (1 : ℝ) else 0) := by
    intro v
    by_cases h : G.Adj ((Tuple.sort x) ⟨w, hw⟩) ((Tuple.sort x) v) <;> simp [h, hw]
  rw [sum_congr rfl (fun v _ => show _ = (if G.Adj ((Tuple.sort x) ⟨w, hw⟩) ((Tuple.sort x) v)
    then (1 : ℝ) else 0) by
      by_cases h : G.Adj ((Tuple.sort x) ⟨w, hw⟩) ((Tuple.sort x) v) <;> simp [h, hw])]
  rw [Equiv.sum_comp (Tuple.sort x) (fun u => if G.Adj ((Tuple.sort x) ⟨w, hw⟩) u then (1 : ℝ) else 0)]
  rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2; ext u; simp [SimpleGraph.mem_neighborFinset]

lemma mkRD_sq : ∑ i ∈ range n, (mkRD G x μ heig hsum).x i ^ 2 = ∑ v, x v ^ 2 := by
  show ∑ i ∈ range n, (if h : i < n then x (Tuple.sort x ⟨i, h⟩) else 0) ^ 2 = _
  rw [Finset.sum_range]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  exact Equiv.sum_comp (Tuple.sort x) (fun v => x v ^ 2)

end bridge

end OMA.P_arxiv_2212_03571_c2
end

-- Part P11
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- The lower bound and the diameter count for a connected graph of minimum degree at least `d`. -/
theorem dclass_graph {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (hd : 3 ≤ d) (hn : 3 ≤ n)
    (hG : G.Connected) (hmin : ∀ v, d ≤ G.degree v) :
    ((d : ℝ) - 1) * (2 - 2 * Real.cos (Real.pi / n)) ≤
      OMA.S_arxiv_2212_03571_c2.mu G * (1 + 128 * ((2 * d + 3 : ℕ) : ℝ) / (n - 2)) ∧
    ∀ θ : ℝ, 0 ≤ θ → ∃ N Gc : ℕ,
      OMA.S_arxiv_2212_03571_c2.mu G * (1 / (100 * (d : ℝ) ^ 3)) * θ ^ 2 * N ≤
        n * (OMA.S_arxiv_2212_03571_c2.mu G * (1 + 128 * ((2 * d + 3 : ℕ) : ℝ) / (n - 2)) /
          ((d : ℝ) - 1) - (2 - 2 * Real.cos (Real.pi / n))) ∧
      (n : ℝ) - 1 ≤ ((d : ℝ) + 1) * Gc + ((2 * d + 3 : ℕ) : ℝ) * N + 2 * θ * n +
        ((2 * d + 3 : ℕ) : ℝ) ∧
      3 * Gc ≤ G.diam := by
  obtain ⟨hμ, x, hx0, hsum, hL⟩ := OMA.S_arxiv_2212_03571_c2.eigData G (by omega) hG
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμdef
  have heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w := by
    intro w
    have h := congrFun hL w
    rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    linarith
  set R := mkRD G x μ heig hsum with hR
  have hRn : R.n = n := rfl
  have hdeg : ∀ w < R.n, (d : ℝ) ≤ R.deg w := by
    intro w hw
    rw [mkRD_deg G x μ heig hsum w hw]; exact_mod_cast hmin _
  have hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i := by
    intro i hi1 hi2
    set τ := Tuple.sort x
    have hn0 : 0 < n := by omega
    obtain ⟨p⟩ := hG.preconnected (τ ⟨0, hn0⟩) (τ ⟨i, hi2⟩)
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := cross G τ.symm p i (by simp; omega) (by simp)
    have hRab : R.adj (τ.symm a) (τ.symm b) := (mkRD_adj G x μ heig hsum a b).mp hab
    unfold RD.q RD.E
    beta_reduce
    have hσa : ((τ.symm a : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    have hσb : ((τ.symm b : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg (fun v _ => ?_)) hσa)
    · refine le_trans ?_ (single_le_sum (fun v _ => ?_) hσb)
      · rw [if_pos ⟨hRab, ha, hb⟩]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2 := by
    have h := mkRD_sq G x μ heig hsum; rw [← hR] at h; rw [hRn, h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    have hv2 : 0 < x v ^ 2 := by simp only [Pi.zero_apply] at hv; positivity
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨v, mem_univ _, hv2⟩
  obtain ⟨m, b, hb0, hbm, hinc, hgood, hA, hB⟩ := R.dclass d hd hdeg hconn hn hμ hX
  refine ⟨hA, fun θ hθ => ⟨_, _, (hB θ hθ).1, (hB θ hθ).2,
    diam_ge G hG R (Tuple.sort x).symm (mkRD_adj G x μ heig hsum) hRn d hdeg m b hb0 hbm hinc
      hgood⟩⟩

end OMA.P_arxiv_2212_03571_c2
end

-- Part P12
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

section diamup

variable {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
include hG

lemma dist_getVert {u w : Fin n} (p : G.Walk u w) (hp : p.length = G.dist u w) {i : ℕ}
    (hi : i ≤ p.length) : G.dist u (p.getVert i) = i := by
  apply le_antisymm
  · have := SimpleGraph.dist_le (p.take i)
    rw [SimpleGraph.Walk.take_length] at this; omega
  · have h1 := hG.dist_triangle (u := u) (v := p.getVert i) (w := w)
    have h2 := SimpleGraph.dist_le (p.drop i)
    rw [SimpleGraph.Walk.drop_length] at h2
    omega

/-- The classical diameter bound for minimum degree `d`. -/
theorem diam_upper (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hn : 0 < n) :
    (G.diam + 1) * (d + 1) ≤ 3 * n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, w, huw⟩ := G.exists_dist_eq_diam
  set D := G.diam with hD
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  set k := D / 3 with hk
  set W : ℕ → Finset (Fin n) := fun j =>
    univ.filter (fun v => 3 * j ≤ G.dist u v + 1 ∧ G.dist u v ≤ 3 * j + 1) with hW
  have hWc : ∀ j ≤ k, d + 1 ≤ (W j).card := by
    intro j hj
    have hj3 : 3 * j ≤ p.length := by omega
    set v := p.getVert (3 * j) with hv
    have hdv : G.dist u v = 3 * j := dist_getVert G hG p hp hj3
    have hsub : insert v (G.neighborFinset v) ⊆ W j := by
      intro x hx
      simp only [hW, mem_filter, mem_univ, true_and]
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · rw [SimpleGraph.mem_neighborFinset] at hx
        have h1 := hG.dist_triangle (u := u) (v := v) (w := x)
        have h2 := hG.dist_triangle (u := u) (v := x) (w := v)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hx] at h1
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hx.symm] at h2
        omega
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      SimpleGraph.card_neighborFinset_eq_degree] at this
    have := hmin v; omega
  have hdisj : ∀ i ∈ range (k + 1), ∀ j ∈ range (k + 1), i ≠ j → Disjoint (W i) (W j) := by
    intro i _ j _ hij
    rw [disjoint_left]
    intro v hvi hvj
    simp only [hW, mem_filter, mem_univ, true_and] at hvi hvj
    omega
  have hsum : ∑ j ∈ range (k + 1), (W j).card = ((range (k + 1)).biUnion W).card :=
    (card_biUnion hdisj).symm
  have hlow : (k + 1) * (d + 1) ≤ ∑ j ∈ range (k + 1), (W j).card := by
    have := sum_le_sum (s := range (k + 1)) (f := fun _ => d + 1) (g := fun j => (W j).card)
      (fun j hj => hWc j (by rw [mem_range] at hj; omega))
    simpa [mul_comm] using this
  by_cases hr : D % 3 = 2
  · have hwout : w ∉ (range (k + 1)).biUnion W := by
      simp only [mem_biUnion, mem_range, hW, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro j hj h1 h2; rw [huw] at h1 h2; omega
    have hc : ((range (k + 1)).biUnion W).card ≤ n - 1 := by
      have := card_le_card (show (range (k + 1)).biUnion W ⊆ univ.erase w from
        fun x hx => mem_erase.mpr ⟨fun h => hwout (h ▸ hx), mem_univ _⟩)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this; exact this
    have hD1 : D + 1 = 3 * (k + 1) := by omega
    rw [hD1]
    have : (k + 1) * (d + 1) ≤ n - 1 := by omega
    calc 3 * (k + 1) * (d + 1) = 3 * ((k + 1) * (d + 1)) := by ring
      _ ≤ 3 * (n - 1) := Nat.mul_le_mul_left 3 this
      _ ≤ 3 * n := by omega
  · have hc : ((range (k + 1)).biUnion W).card ≤ n := by
      have := card_le_card (subset_univ ((range (k + 1)).biUnion W))
      rw [card_univ, Fintype.card_fin] at this; exact this
    have hD1 : D + 1 ≤ 3 * (k + 1) := by omega
    calc (D + 1) * (d + 1) ≤ 3 * (k + 1) * (d + 1) := Nat.mul_le_mul_right _ hD1
      _ = 3 * ((k + 1) * (d + 1)) := by ring
      _ ≤ 3 * n := Nat.mul_le_mul_left 3 (by omega)

theorem diam_upper_real (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) (hn : 0 < n) :
    (G.diam : ℝ) ≤ 3 * (n : ℝ) / (d + 1 : ℝ) - 1 := by
  have h := diam_upper G hG d hmin hn
  have h' : ((G.diam : ℝ) + 1) * ((d : ℝ) + 1) ≤ 3 * n := by exact_mod_cast h
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith

end diamup

end OMA.P_arxiv_2212_03571_c2
end

-- Part P13
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

lemma lam_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 2 - 2 * Real.cos (Real.pi / n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |Real.pi / n| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h2 := Real.cos_le_one_sub_mul_cos_sq h1
  have h3 : 2 / Real.pi ^ 2 * (Real.pi / n) ^ 2 = 2 / (n : ℝ) ^ 2 := by
    field_simp
  rw [h3] at h2
  have : 0 < 2 / (n : ℝ) ^ 2 := by positivity
  linarith

lemma e1_aux (δ x y : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) (_hx0 : 0 ≤ x) (hx : x ≤ δ / 8)
    (hy1 : 1 ≤ y) (hy : y ≤ 1 + δ / 8) : (1 + δ) * (1 + x) * y ≤ 1 + 2 * δ := by
  have a1 : (1 + δ) * (1 + x) ≤ (1 + δ) * (1 + δ / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : (1 + δ) * (1 + x) * y ≤ (1 + δ) * (1 + δ / 8) * (1 + δ / 8) :=
    mul_le_mul a1 hy (by linarith) (by positivity)
  have hexp : (1 + δ) * (1 + δ / 8) * (1 + δ / 8) = 1 + 5 / 4 * δ + 17 / 64 * δ ^ 2 + 1 / 64 * δ ^ 3 := by
    ring
  have hd2 : δ ^ 2 ≤ δ := by nlinarith
  have hd3 : δ ^ 3 ≤ δ := by nlinarith
  linarith

lemma hup_aux (μ A c lam δ x : ℝ) (hc : 0 < c) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hμ : μ ≤ (1 + δ) * (1 + x) * (c * lam)) (he : (1 + δ) * (1 + x) * A ≤ 1 + 2 * δ) :
    μ * A / c - lam ≤ 2 * δ * lam := by
  have h1 : μ * A ≤ (1 + δ) * (1 + x) * (c * lam) * A := mul_le_mul_of_nonneg_right hμ hA
  have h2 : (1 + δ) * (1 + x) * (c * lam) * A = ((1 + δ) * (1 + x) * A) * (c * lam) := by ring
  have h3 : ((1 + δ) * (1 + x) * A) * (c * lam) ≤ (1 + 2 * δ) * (c * lam) :=
    mul_le_mul_of_nonneg_right he (by positivity)
  have h4 : μ * A / c ≤ (1 + 2 * δ) * lam := by
    rw [div_le_iff₀ hc]; linarith
  linarith

lemma hN_aux (μ c lam κ θ N n δ L ε : ℝ) (hc : 0 < c) (hlam : 0 < lam) (hκ : 0 < κ)
    (hθ : 0 < θ) (hN : 0 ≤ N) (hn : 0 ≤ n) (hL : 0 < L)
    (hμ : c * lam / 2 ≤ μ) (h1 : μ * κ * θ ^ 2 * N ≤ n * (2 * δ * lam))
    (hδ : δ * (12 * L) ≤ κ * θ ^ 2 * c * ε) : L * N ≤ n * ε / 3 := by
  have h2 : c * lam / 2 * (κ * θ ^ 2 * N) ≤ μ * (κ * θ ^ 2 * N) :=
    mul_le_mul_of_nonneg_right hμ (by positivity)
  have h3 : lam * (c * κ * θ ^ 2 * N) ≤ lam * (4 * δ * n) := by nlinarith
  have h4 : c * κ * θ ^ 2 * N ≤ 4 * δ * n := le_of_mul_le_mul_left h3 hlam
  have h5 : L * (c * κ * θ ^ 2 * N) ≤ L * (4 * δ * n) := mul_le_mul_of_nonneg_left h4 hL.le
  have h6 : (δ * (12 * L)) * n ≤ (κ * θ ^ 2 * c * ε) * n := mul_le_mul_of_nonneg_right hδ hn
  have hk : 0 < c * κ * θ ^ 2 := by positivity
  have h7 : (c * κ * θ ^ 2) * (L * N) ≤ (c * κ * θ ^ 2) * (n * ε / 3) := by nlinarith
  exact le_of_mul_le_mul_left h7 hk

/-- Stability for minimum degree at least `d`, given an upper bound on `mu`. -/
theorem stab_core (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      G.Connected → (∀ v, d ≤ G.degree v) →
      OMA.S_arxiv_2212_03571_c2.mu G ≤
        (1 + δ) * (1 + C / n) * (((d : ℝ) - 1) * (2 - 2 * Real.cos (Real.pi / n))) →
      (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set L : ℝ := ((2 * d + 3 : ℕ) : ℝ) with hL
  have hLpos : 0 < L := by rw [hL]; positivity
  set κ : ℝ := 1 / (100 * (d : ℝ) ^ 3) with hκ
  have hκpos : 0 < κ := by rw [hκ]; positivity
  set θ : ℝ := ε / 8 with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set δ : ℝ := min 1 (κ * θ ^ 2 * ((d : ℝ) - 1) * ε / (12 * L)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]; apply lt_min one_pos
    have : 0 < (d : ℝ) - 1 := by linarith
    positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ κ * θ ^ 2 * ((d : ℝ) - 1) * ε / (12 * L) := min_le_right _ _
  refine ⟨δ, hδpos, ⌈8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε⌉₊ + 3, by omega, ?_⟩
  intro n hn G hG hmin hμup
  have hN := Nat.le_ceil (8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε)
  have hnR : (⌈8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε⌉₊ : ℝ) + 3 ≤ n := by exact_mod_cast hn
  have hn3 : 3 ≤ n := by omega
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have t1 : 0 ≤ 8 * C / δ := by positivity
  have t2 : 0 ≤ 1024 * L / δ := by positivity
  have t3 : 0 ≤ 4 * (1 + L) / ε := by positivity
  -- consequences of n ≥ N
  have hCn : C / n ≤ δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * C / δ ≤ n := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hAn : 128 * L / ((n : ℝ) - 2) ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have : 1024 * L / δ ≤ (n : ℝ) - 2 := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hLn : (1 + L) / n ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (1 + L) / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  -- the key estimates
  obtain ⟨hA, hB⟩ := dclass_graph G d hd hn3 hG hmin
  obtain ⟨Nθ, Gc, hB1, hB2, hB3⟩ := hB θ hθpos.le
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμ
  set lam := 2 - 2 * Real.cos (Real.pi / n) with hlam
  have hlam : 0 < lam := lam_pos (by omega)
  set A := 1 + 128 * L / ((n : ℝ) - 2) with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 128 * L / ((n : ℝ) - 2) := div_nonneg (by positivity) (by linarith)
    linarith
  have hA2 : A ≤ 1 + δ / 8 := by linarith
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  -- lower bound on μ
  have hμlow : ((d : ℝ) - 1) * lam / 2 ≤ μ := by
    have h2 : A ≤ 2 := by linarith
    have hpos : 0 ≤ ((d : ℝ) - 1) * lam := by positivity
    have hμ0 : 0 ≤ μ := by
      by_contra h; push Not at h
      have : μ * A < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    have : μ * A ≤ μ * 2 := mul_le_mul_of_nonneg_left h2 hμ0
    linarith
  have hCn0 : 0 ≤ C / n := by positivity
  have he := e1_aux δ (C / n) A hδpos hδ1 hCn0 hCn hA1 hA2
  have hup := hup_aux μ A ((d : ℝ) - 1) lam δ (C / n) hc hlam (by linarith) hμup he
  have h1 : μ * κ * θ ^ 2 * Nθ ≤ n * (2 * δ * lam) :=
    le_trans hB1 (mul_le_mul_of_nonneg_left hup (by positivity))
  have h4 : δ * (12 * L) ≤ κ * θ ^ 2 * ((d : ℝ) - 1) * ε := by
    rw [le_div_iff₀ (by positivity)] at hδ2; linarith
  have hNθ := hN_aux μ ((d : ℝ) - 1) lam κ θ Nθ n δ L ε hc hlam hκpos hθpos (by positivity)
    (by positivity) hLpos hμlow h1 h4
  -- conclusion
  have hGc : (1 - ε) * (n : ℝ) ≤ ((d : ℝ) + 1) * Gc := by
    have h1 : (1 + L) ≤ ε / 4 * n := by
      rw [div_le_iff₀ (by positivity)] at hLn; linarith
    have h2 : 2 * θ * n = ε / 4 * n := by rw [hθ]; ring
    linarith
  have hdiam : (3 : ℝ) * Gc ≤ G.diam := by exact_mod_cast hB3
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have e : (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) = 3 * ((1 - ε) * n) / ((d : ℝ) + 1) := by ring
  rw [e, div_le_iff₀ hd1]
  have : ((d : ℝ) + 1) * (3 * Gc) ≤ ((d : ℝ) + 1) * G.diam :=
    mul_le_mul_of_nonneg_left hdiam hd1.le
  linarith

end OMA.P_arxiv_2212_03571_c2
end

-- Part P20
section
/-! Lane 2, part 20: assembly of `stability` from a chain bound and a stability core. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Classical
open OMA.S_arxiv_2212_03571_c2 (mu family stability)

lemma fam_deg {d n : ℕ} {b : Bool} {G : SimpleGraph (Fin n)} (hG : G ∈ family d b n) (v : Fin n) :
    d ≤ G.degree v := by
  calc d = G.minDegree := hG.2.1.symm
    _ ≤ G.degree v := by convert SimpleGraph.minDegree_le_degree G v

theorem stability_of (d : ℕ) (hd : 3 ≤ d) (b : Bool) (c : ℝ)
    (hchain : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (b = true → Even (n * d)) →
      ∃ G ∈ family d b n, mu G ≤ (1 + C / n) * (c * (2 - 2 * cos (π / n))))
    (hstab : ∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ G ∈ family d b n,
        mu G ≤ (1 + δ) * (1 + C / n) * (c * (2 - 2 * cos (π / n))) →
        (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ)) :
    stability d b := by
  intro ε hε
  obtain ⟨C, hC, N0, hN0⟩ := hchain
  obtain ⟨δ, hδ, N1, hN13, hN1⟩ := hstab C hC ε hε
  refine ⟨δ, hδ, max N0 N1, by omega, fun n hn hev => ?_⟩
  have hn0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : N1 ≤ n := le_of_max_le_right hn
  obtain ⟨G0, hG0, hmu0⟩ := hN0 n hn0 hev
  have hfin : (family d b n).Finite := Set.toFinite _
  have hne : (family d b n).Nonempty := ⟨G0, hG0⟩
  obtain ⟨Gm, hGm, hmin⟩ := Set.exists_min_image _ mu hfin hne
  obtain ⟨GM, hGM, hmax⟩ := Set.exists_max_image _ (fun G => (G.diam : ℝ)) hfin hne
  have hnpos : 0 < n := by omega
  have hDle : (GM.diam : ℝ) ≤ 3 * (n : ℝ) / (d + 1 : ℝ) := by
    have := diam_upper_real GM hGM.1 d (fam_deg hGM) hnpos
    linarith
  refine ⟨mu Gm, GM.diam, ⟨⟨Gm, hGm, rfl⟩, ?_⟩, ⟨⟨GM, hGM, rfl⟩, ?_⟩, ?_, hDle, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩; exact hmin G hG
  · rintro _ ⟨G, hG, rfl⟩; exact hmax G hG
  · exact (OMA.S_arxiv_2212_03571_c2.eigData Gm (by omega) hGm.1).1
  · intro G hG hmuG
    have h1 : mu G ≤ (1 + δ) * (1 + C / n) * (c * (2 - 2 * cos (π / n))) := by
      rw [mul_assoc]
      exact le_trans hmuG (mul_le_mul_of_nonneg_left (le_trans (hmin G0 hG0) hmu0) (by linarith))
    have hd1 := hN1 n hn1 G hG h1
    refine ⟨hd1, ?_⟩
    have hD0 : (0:ℝ) ≤ GM.diam := Nat.cast_nonneg _
    have hG0' : (0:ℝ) ≤ G.diam := Nat.cast_nonneg _
    by_cases hε1 : ε ≤ 1
    · have := mul_le_mul_of_nonneg_left hDle (by linarith : (0:ℝ) ≤ 1 - ε)
      linarith
    · have : (1 - ε) * (GM.diam : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hD0
      linarith

theorem stability_false (d : ℕ) (hd : 3 ≤ d) : stability d false := by
  apply stability_of d hd false ((d : ℝ) - 1)
  · obtain ⟨C, hC, N, hN⟩ := chain_mindeg d hd
    exact ⟨C, hC, N, fun n hn _ => by
      obtain ⟨G, hG, hmu⟩ := hN n hn
      exact ⟨G, hG, hmu⟩⟩
  · intro C hC ε hε
    obtain ⟨δ, hδ, N, hN3, hN⟩ := stab_core d hd C hC ε hε
    exact ⟨δ, hδ, N, hN3, fun n hn G hG hmu => hN n hn G hG.1 (fam_deg hG) hmu⟩

theorem stability_odd (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) : stability d true := by
  apply stability_of d hd true ((d : ℝ) - 1)
  · obtain ⟨C, hC, N, hN⟩ := chain_oddreg d hd hodd
    exact ⟨C, hC, N, fun n hn hev => by
      obtain ⟨G, hG, hmu⟩ := hN n hn (hev rfl)
      exact ⟨G, hG, hmu⟩⟩
  · intro C hC ε hε
    obtain ⟨δ, hδ, N, hN3, hN⟩ := stab_core d hd C hC ε hε
    exact ⟨δ, hδ, N, hN3, fun n hn G hG hmu => hN n hn G hG.1 (fam_deg hG) hmu⟩

/-- The even regular case, from lane 1's chains and lane 3's stability core. -/
theorem stability_even_of (d : ℕ) (hd : 4 ≤ d)
    (hchain : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ G : SimpleGraph (Fin n), G ∈ family d true n ∧
        mu G ≤ (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))))
    (hstab : ∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected → G.IsRegularOfDegree d →
        mu G ≤ (1 + δ) * (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) →
        (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ)) :
    stability d true := by
  apply stability_of d (by omega) true (2 * (d : ℝ) - 4)
  · obtain ⟨C, hC, N, hN⟩ := hchain
    exact ⟨C, hC, N, fun n hn _ => by
      obtain ⟨G, hG, hmu⟩ := hN n hn
      exact ⟨G, hG, hmu⟩⟩
  · intro C hC ε hε
    obtain ⟨δ, hδ, N, hN3, hN⟩ := hstab C hC ε hε
    exact ⟨δ, hδ, N, hN3, fun n hn G hG hmu => hN n hn G hG.1 (by convert hG.2.2 rfl) hmu⟩

end OMA.P_arxiv_2212_03571_c2
end

-- Part PL12
section
namespace OMA.S_arxiv_2212_03571_c2

open Finset

lemma dualBound12 {ι : Type*} [Fintype ι] (K : ι → ι → ℝ)
    (x w : ι → ℝ) (M : ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (hK : ∀ i j, K i j = K j i)
    (hb : ∀ i, ∑ j, K i j * x j ≤ M)
    (hc : ∀ i, 1 ≤ ∑ j, K i j * w j) :
    ∑ i, x i ≤ M * ∑ i, w i := by
  calc
    _ ≤ ∑ i, (∑ j, K i j * w j) * x i := by
      apply sum_le_sum
      intro i _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc i) (hx i)
    _ = ∑ j, (∑ i, K j i * x i) * w j := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      rw [hK i j]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hw i)


/-- Flux form of a resistance bound: weights w ≥ 0 with every row of K w at least 1. -/
lemma weightFlux (r : ℕ) (K : ℕ → ℕ → ℝ) (y w : ℕ → ℝ) (M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ t < r, 0 ≤ w t) (hsym : ∀ i j, K i j = K j i)
    (hrow : ∀ i < r, 1 ≤ ∑ j ∈ range r, K i j * w j)
    (hM : ∀ i < r, ∑ j ∈ range r, K i j * y j ≤ M) :
    ∑ j ∈ range r, y j ≤ M * ∑ j ∈ range r, w j := by
  have hdual := dualBound12 (ι := Fin r) (fun i j => K i.val j.val) (fun i => y i.val)
    (fun i => w i.val) M (fun i => hy _) (fun i => hw _ i.isLt) (fun i j => hsym _ _)
    (fun i => by
      have := hM i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * y j)] at this)
    (fun i => by
      have := hrow i.val i.isLt
      rwa [← Fin.sum_univ_eq_sum_range (fun j => K i.val j * w j)] at this)
  rwa [Fin.sum_univ_eq_sum_range (fun j => y j), Fin.sum_univ_eq_sum_range w] at hdual


/-- A tridiagonal lower kernel on the block Ico a (a + r) with weights w. -/
lemma triFlux (a r : ℕ) (K : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (M : ℝ) (D O w : ℕ → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i) (hy : ∀ j, 0 ≤ y j)
    (hD : ∀ t < r, D t ≤ K (a + t) (a + t))
    (hO : ∀ t, t + 1 < r → O t ≤ K (a + t) (a + t + 1))
    (hw : ∀ t < r, 0 ≤ w t)
    (hrow : ∀ t < r, 1 ≤ D t * w t + (if 0 < t then O (t - 1) * w (t - 1) else 0) +
      (if t + 1 < r then O t * w (t + 1) else 0))
    (hM : ∀ i ∈ Ico a (a + r), ∑ j ∈ Ico a (a + r), K i j * y j ≤ M) :
    ∑ j ∈ Ico a (a + r), y j ≤ M * ∑ t ∈ range r, w t := by
  have e1 : ∀ f : ℕ → ℝ, ∑ j ∈ Ico a (a + r), f j = ∑ t ∈ range r, f (a + t) := by
    intro f; rw [sum_Ico_eq_sum_range]; simp
  rw [e1]
  apply weightFlux r (fun i j => K (a + i) (a + j)) (fun j => y (a + j)) w M (fun j => hy _) hw
    (fun i j => hsym _ _) _ (fun i hi => by
      have := hM (a + i) (by simp only [mem_Ico]; omega)
      rwa [e1] at this)
  intro i hi
  let T : ℕ → ℕ → ℝ := fun i j => (if i = j then D i else 0) + (if j + 1 = i then O j else 0) +
    (if j = i + 1 then O i else 0)
  have hT : ∀ j ∈ range r, T i j * w j ≤ K (a + i) (a + j) * w j := by
    intro j hj
    have hj' := mem_range.mp hj
    apply mul_le_mul_of_nonneg_right _ (hw j hj')
    simp only [T]
    by_cases h1 : i = j
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ (i + 1 = i) by omega), if_neg (show ¬ (i = i + 1) by omega)]
      linarith [hD i hi]
    · rw [if_neg h1]
      by_cases h2 : j + 1 = i
      · subst h2
        rw [if_pos rfl, if_neg (show ¬ (j = j + 1 + 1) by omega), hsym]
        have := hO j hi
        rw [show a + j + 1 = a + (j + 1) by ring] at this
        linarith
      · rw [if_neg h2]
        by_cases h3 : j = i + 1
        · subst h3
          rw [if_pos rfl]
          have := hO i hj'
          rw [show a + i + 1 = a + (i + 1) by ring] at this
          linarith
        · rw [if_neg h3]
          linarith [hK (a + i) (a + j)]
  have hsumT : ∑ j ∈ range r, T i j * w j = D i * w i +
      (if 0 < i then O (i - 1) * w (i - 1) else 0) + (if i + 1 < r then O i * w (i + 1) else 0) := by
    simp only [T, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq (range r) i, if_pos (mem_range.mpr hi)]
    rw [sum_ite_eq' (range r) (i + 1) (fun x => O i * w x)]
    simp only [mem_range]
    congr 1
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq' (range r) i' (fun x => O x * w x), if_pos (mem_range.mpr (by omega)),
        if_pos (by omega)]
      simp
  have := sum_le_sum hT
  rw [hsumT] at this
  linarith [hrow i hi]


structure QHyp (n : ℕ) (q : ℕ → ℕ) (K : ℕ → ℕ → ℝ) : Prop where
  hK : ∀ i j, 0 ≤ K i j
  hsym : ∀ i j, K i j = K j i
  hdiag : ∀ i ∈ Ico 1 n, (q i : ℝ) ≤ K i i
  hadj : ∀ i, 1 ≤ i → i + 1 < n → ((q i : ℝ) + q (i + 1) - 4) / 2 ≤ K i (i + 1)

/-- A block of cut indices Ico a b with a resistance bound R (flux form), c = 4 for d = 4:
either strict by 1 / 10, or a regular block in the sense of Zhu's Lemma quartic-blocks. -/
def BlockOK (n : ℕ) (q : ℕ → ℕ) (K : ℕ → ℕ → ℝ) (a b : ℕ) (R : ℝ) : Prop :=
  a < b ∧ b ≤ a + 7 ∧ 0 < R ∧
  (∀ (M : ℝ) (y : ℕ → ℝ), (∀ j, 0 ≤ y j) →
    (∀ i ∈ Ico a b, ∑ j ∈ Ico a b, K i j * y j ≤ M) → ∑ j ∈ Ico a b, y j ≤ R * M) ∧
  R ≤ ((b - a : ℕ) : ℝ) / 4 ∧
  (R ≤ ((b - a : ℕ) : ℝ) / 4 - 1 / 10 ∨
    (b = a + 5 ∧ 2 ≤ a ∧ q (a - 1) = 2 ∧ q a = 2 ∧ q (b - 1) = 2))

variable {n : ℕ} {q : ℕ → ℕ} {K : ℕ → ℕ → ℝ}

lemma profFlux (H : QHyp n q K) (a : ℕ) (pl : List ℕ) (w : ℕ → ℝ) (ha : 1 ≤ a)
    (hb : a + pl.length ≤ n) (hq : ∀ t < pl.length, pl.getD t 0 ≤ q (a + t))
    (hw : ∀ t < pl.length, 0 ≤ w t)
    (hrow : ∀ t < pl.length, 1 ≤ (pl.getD t 0 : ℝ) * w t +
      (if 0 < t then (((pl.getD (t - 1) 0 : ℝ) + pl.getD (t - 1 + 1) 0 - 4) / 2) * w (t - 1) else 0) +
      (if t + 1 < pl.length then (((pl.getD t 0 : ℝ) + pl.getD (t + 1) 0 - 4) / 2) * w (t + 1) else 0))
    (M : ℝ) (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hM : ∀ i ∈ Ico a (a + pl.length), ∑ j ∈ Ico a (a + pl.length), K i j * y j ≤ M) :
    ∑ j ∈ Ico a (a + pl.length), y j ≤ M * ∑ t ∈ range pl.length, w t := by
  apply triFlux a pl.length K y M (fun t => (pl.getD t 0 : ℝ))
    (fun t => ((pl.getD t 0 : ℝ) + pl.getD (t + 1) 0 - 4) / 2) w H.hK H.hsym hy _ _ hw hrow hM
  · intro t ht
    have h1 := H.hdiag (a + t) (by simp only [mem_Ico]; omega)
    have h2 : (pl.getD t 0 : ℝ) ≤ q (a + t) := by exact_mod_cast hq t ht
    linarith
  · intro t ht
    have h1 := H.hadj (a + t) (by omega) (by omega)
    have h2 : (pl.getD t 0 : ℝ) ≤ q (a + t) := by exact_mod_cast hq t (by omega)
    have h3 : (pl.getD (t + 1) 0 : ℝ) ≤ q (a + t + 1) := by
      have := hq (t + 1) ht
      rw [show a + (t + 1) = a + t + 1 by ring] at this
      exact_mod_cast this
    linarith

lemma blk24442 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 5 ≤ n)
    (h2 : ∀ t < 5, 2 ≤ q (a + t)) (h4 : ∀ t < 5, ([2, 4, 4, 4, 2] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t))
    (hreg : 2 ≤ a ∧ q (a - 1) = 2 ∧ q a = 2 ∧ q (a + 4) = 2) :
    BlockOK n q K a (a + 5) (5 / 4 : ℝ) := by
  have hq : ∀ t < 5, ([2, 4, 4, 4, 2] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([2, 4, 4, 4, 2] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([2, 4, 4, 4, 2] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [2, 4, 4, 4, 2] (fun t => ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 5, ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0 = (5 / 4 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 5 - a = 5 by omega]; norm_num
  · rw [show a + 5 - a = 5 by omega]
    right
    refine ⟨rfl, hreg.1, hreg.2.1, hreg.2.2.1, ?_⟩
    simpa using hreg.2.2.2

lemma blk2444 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 4 ≤ n)
    (h2 : ∀ t < 4, 2 ≤ q (a + t)) (h4 : ∀ t < 4, ([2, 4, 4, 4] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 4) (11 / 13 : ℝ) := by
  have hq : ∀ t < 4, ([2, 4, 4, 4] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([2, 4, 4, 4] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([2, 4, 4, 4] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [2, 4, 4, 4] (fun t => ([(6 / 13 : ℝ), (1 / 13 : ℝ), (3 / 26 : ℝ), (5 / 26 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 4, ([(6 / 13 : ℝ), (1 / 13 : ℝ), (3 / 26 : ℝ), (5 / 26 : ℝ)] : List ℝ).getD t 0 = (11 / 13 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 4 - a = 4 by omega]; norm_num
  · rw [show a + 4 - a = 4 by omega]
    left
    norm_num

lemma blk4442 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 4 ≤ n)
    (h2 : ∀ t < 4, 2 ≤ q (a + t)) (h4 : ∀ t < 4, ([4, 4, 4, 2] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 4) (11 / 13 : ℝ) := by
  have hq : ∀ t < 4, ([4, 4, 4, 2] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([4, 4, 4, 2] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([4, 4, 4, 2] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [4, 4, 4, 2] (fun t => ([(5 / 26 : ℝ), (3 / 26 : ℝ), (1 / 13 : ℝ), (6 / 13 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 4, ([(5 / 26 : ℝ), (3 / 26 : ℝ), (1 / 13 : ℝ), (6 / 13 : ℝ)] : List ℝ).getD t 0 = (11 / 13 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 4 - a = 4 by omega]; norm_num
  · rw [show a + 4 - a = 4 by omega]
    left
    norm_num

lemma blk24444 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 5 ≤ n)
    (h2 : ∀ t < 5, 2 ≤ q (a + t)) (h4 : ∀ t < 5, ([2, 4, 4, 4, 4] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 5) (1 : ℝ) := by
  have hq : ∀ t < 5, ([2, 4, 4, 4, 4] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([2, 4, 4, 4, 4] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([2, 4, 4, 4, 4] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [2, 4, 4, 4, 4] (fun t => ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 5, ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)] : List ℝ).getD t 0 = (1 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 5 - a = 5 by omega]; norm_num
  · rw [show a + 5 - a = 5 by omega]
    left
    norm_num

lemma blk44442 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 5 ≤ n)
    (h2 : ∀ t < 5, 2 ≤ q (a + t)) (h4 : ∀ t < 5, ([4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 5) (1 : ℝ) := by
  have hq : ∀ t < 5, ([4, 4, 4, 4, 2] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([4, 4, 4, 4, 2] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [4, 4, 4, 4, 2] (fun t => ([(1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 5, ([(1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0 = (1 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 5 - a = 5 by omega]; norm_num
  · rw [show a + 5 - a = 5 by omega]
    left
    norm_num

lemma blk244442 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 6 ≤ n)
    (h2 : ∀ t < 6, 2 ≤ q (a + t)) (h4 : ∀ t < 6, ([2, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 6) (23 / 17 : ℝ) := by
  have hq : ∀ t < 6, ([2, 4, 4, 4, 4, 2] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([2, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([2, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [2, 4, 4, 4, 4, 2] (fun t => ([(8 / 17 : ℝ), (1 / 17 : ℝ), (5 / 34 : ℝ), (5 / 34 : ℝ), (1 / 17 : ℝ), (8 / 17 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 6, ([(8 / 17 : ℝ), (1 / 17 : ℝ), (5 / 34 : ℝ), (5 / 34 : ℝ), (1 / 17 : ℝ), (8 / 17 : ℝ)] : List ℝ).getD t 0 = (23 / 17 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 6 - a = 6 by omega]; norm_num
  · rw [show a + 6 - a = 6 by omega]
    left
    norm_num

lemma blk2444442 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 7 ≤ n)
    (h2 : ∀ t < 7, 2 ≤ q (a + t)) (h4 : ∀ t < 7, ([2, 4, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 7) (3 / 2 : ℝ) := by
  have hq : ∀ t < 7, ([2, 4, 4, 4, 4, 4, 2] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([2, 4, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([2, 4, 4, 4, 4, 4, 2] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [2, 4, 4, 4, 4, 4, 2] (fun t => ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 7, ([(1 / 2 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] : List ℝ).getD t 0 = (3 / 2 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 7 - a = 7 by omega]; norm_num
  · rw [show a + 7 - a = 7 by omega]
    left
    norm_num

lemma blk44 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 2 ≤ n)
    (h2 : ∀ t < 2, 2 ≤ q (a + t)) (h4 : ∀ t < 2, ([4, 4] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 2) (1 / 3 : ℝ) := by
  have hq : ∀ t < 2, ([4, 4] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([4, 4] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([4, 4] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [4, 4] (fun t => ([(1 / 6 : ℝ), (1 / 6 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 2, ([(1 / 6 : ℝ), (1 / 6 : ℝ)] : List ℝ).getD t 0 = (1 / 3 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 2 - a = 2 by omega]; norm_num
  · rw [show a + 2 - a = 2 by omega]
    left
    norm_num

lemma blk444 (H : QHyp n q K) (a : ℕ) (ha : 1 ≤ a) (hb : a + 3 ≤ n)
    (h2 : ∀ t < 3, 2 ≤ q (a + t)) (h4 : ∀ t < 3, ([4, 4, 4] : List ℕ).getD t 0 = 4 → 4 ≤ q (a + t)) :
    BlockOK n q K a (a + 3) (1 / 2 : ℝ) := by
  have hq : ∀ t < 3, ([4, 4, 4] : List ℕ).getD t 0 ≤ q (a + t) := by
    intro t ht
    by_cases hp : ([4, 4, 4] : List ℕ).getD t 0 = 4
    · rw [hp]; exact h4 t ht hp
    · have : ([4, 4, 4] : List ℕ).getD t 0 = 2 := by interval_cases t <;> simp_all
      rw [this]; exact h2 t ht
  have hf := profFlux H a [4, 4, 4] (fun t => ([(1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)] : List ℝ).getD t 0) ha hb hq
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
    (fun t ht => by simp only [List.length_cons, List.length_nil] at ht; interval_cases t <;> norm_num)
  have hs : ∑ t ∈ range 3, ([(1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)] : List ℝ).getD t 0 = (1 / 2 : ℝ) := by
    simp [sum_range_succ]; norm_num
  refine ⟨by omega, by omega, by norm_num, fun M y hy hM => ?_, ?_, ?_⟩
  · have := hf M y hy hM
    simp only [List.length_cons, List.length_nil] at this
    rw [hs] at this
    linarith
  · rw [show a + 3 - a = 3 by omega]; norm_num
  · rw [show a + 3 - a = 3 by omega]
    left
    norm_num

/-- A chain of good blocks from cut s to cut t. -/
def Chain (n : ℕ) (q : ℕ → ℕ) (K : ℕ → ℕ → ℝ) (s t : ℕ) : Prop :=
  ∃ (L : ℕ) (p : ℕ → ℕ) (R : ℕ → ℝ), p 0 = s ∧ p L = t ∧ ∀ k < L, BlockOK n q K (p k) (p (k + 1)) (R k)

lemma chain_one {a b : ℕ} {R : ℝ} (h : BlockOK n q K a b R) : Chain n q K a b :=
  ⟨1, fun k => if k = 0 then a else b, fun _ => R, by simp, by simp, by
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa using h⟩

lemma chain_trans {s t u : ℕ} (h1 : Chain n q K s t) (h2 : Chain n q K t u) : Chain n q K s u := by
  obtain ⟨L1, p1, R1, a1, b1, c1⟩ := h1
  obtain ⟨L2, p2, R2, a2, b2, c2⟩ := h2
  refine ⟨L1 + L2, fun k => if k ≤ L1 then p1 k else p2 (k - L1),
    fun k => if k < L1 then R1 k else R2 (k - L1), ?_, ?_, ?_⟩
  · simp [a1]
  · by_cases hL : L2 = 0
    · subst hL
      simp only [add_zero, le_refl, if_true]
      rw [b1, ← a2, b2]
    · simp only [show ¬ (L1 + L2 ≤ L1) by omega, if_false, show L1 + L2 - L1 = L2 by omega, b2]
  · intro k hk
    by_cases hk1 : k < L1
    · simp only [le_of_lt hk1, if_true, show k + 1 ≤ L1 by omega, hk1]
      exact c1 k hk1
    · have hc := c2 (k - L1) (by omega)
      simp only [hk1, if_false]
      by_cases hkL : k = L1
      · subst hkL
        simp only [le_refl, if_true, show ¬ (k + 1 ≤ k) by omega, if_false, Nat.sub_self,
          show k + 1 - k = 0 + 1 by omega]
        rw [b1, ← a2]
        simpa using hc
      · simp only [show ¬ (k ≤ L1) by omega, show ¬ (k + 1 ≤ L1) by omega, if_false,
          show k + 1 - L1 = k - L1 + 1 by omega]
        exact hc

lemma four_of (hq2 : ∀ i ∈ Ico 1 n, 2 ≤ q i) (hqe : ∀ i ∈ Ico 1 n, Even (q i)) {i : ℕ}
    (hi : 1 ≤ i) (hin : i < n) (hne : q i ≠ 2) : 4 ≤ q i := by
  have hm : i ∈ Ico 1 n := mem_Ico.mpr ⟨hi, hin⟩
  obtain ⟨m, hm'⟩ := hqe i hm
  have := hq2 i hm
  omega

/-- A run of h ≥ 2 cuts of size at least 4. -/
lemma fours (H : QHyp n q K) (hq2 : ∀ i ∈ Ico 1 n, 2 ≤ q i) :
    ∀ h u, 2 ≤ h → 1 ≤ u → u + h ≤ n → (∀ t < h, 4 ≤ q (u + t)) → Chain n q K u (u + h) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro u hh hu hb h4
    have H2 : ∀ t, u + t < n → 2 ≤ q (u + t) := fun t ht => hq2 _ (mem_Ico.mpr ⟨by omega, ht⟩)
    rcases (show h = 2 ∨ h = 3 ∨ 4 ≤ h by omega) with rfl | rfl | h4'
    · exact chain_one (blk44 H u hu hb (fun t ht => H2 t (by omega)) (fun t ht _ => h4 t ht))
    · exact chain_one (blk444 H u hu hb (fun t ht => H2 t (by omega)) (fun t ht _ => h4 t ht))
    · have c1 := chain_one (blk44 H u hu (by omega) (fun t ht => H2 t (by omega))
        (fun t ht _ => h4 t (by omega)))
      have c2 := ih (h - 2) (by omega) (u + 2) (by omega) (by omega) (by omega)
        (fun t ht => by have := h4 (t + 2) (by omega); rwa [show u + (t + 2) = u + 2 + t by ring] at this)
      rw [show u + 2 + (h - 2) = u + h by omega] at c2
      exact chain_trans c1 c2

section intervals
variable (H : QHyp n q K) (hq2 : ∀ i ∈ Ico 1 n, 2 ≤ q i)
include H hq2

/-- Interval (2, 4^h, 2) with h ≥ 3, starting at the second cut of a pair. -/
lemma intA (s e : ℕ) (hs : 2 ≤ s) (he : e + 1 ≤ n) (hse : s + 4 ≤ e) (hprev : q (s - 1) = 2)
    (hqs : q s = 2) (hqe2 : q e = 2) (hin : ∀ j, s < j → j < e → 4 ≤ q j) :
    Chain n q K s (e + 1) := by
  have H2 : ∀ a t, 1 ≤ a → a + t < n → 2 ≤ q (a + t) := fun a t ha ht => hq2 _ (mem_Ico.mpr ⟨by omega, ht⟩)
  rcases (show e = s + 4 ∨ e = s + 5 ∨ e = s + 6 ∨ e = s + 7 ∨ e = s + 8 ∨ s + 9 ≤ e by omega)
    with rfl | rfl | rfl | rfl | rfl | hbig
  · exact chain_one (blk24442 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega))
      ⟨hs, hprev, hqs, hqe2⟩)
  · exact chain_one (blk244442 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · exact chain_one (blk2444442 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · have c1 := chain_one (blk2444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    have c2 := chain_one (blk4442 H (s + 4) (by omega) (by omega) (fun t ht => H2 (s + 4) t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    rw [show s + 4 + 4 = s + 7 + 1 by ring] at c2
    exact chain_trans c1 c2
  · have c1 := chain_one (blk24444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    have c2 := chain_one (blk4442 H (s + 5) (by omega) (by omega) (fun t ht => H2 (s + 5) t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    rw [show s + 5 + 4 = s + 8 + 1 by ring] at c2
    exact chain_trans c1 c2
  · have c1 := chain_one (blk2444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    have c2 := fours H hq2 (e - 3 - (s + 4)) (s + 4) (by omega) (by omega) (by omega)
      (fun t ht => hin _ (by omega) (by omega))
    have c3 := chain_one (blk4442 H (e - 3) (by omega) (by omega) (fun t ht => H2 (e - 3) t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    rw [show s + 4 + (e - 3 - (s + 4)) = e - 3 by omega] at c2
    rw [show e - 3 + 4 = e + 1 by omega] at c3
    exact chain_trans c1 (chain_trans c2 c3)

/-- Interval (4^h, 2) with h ≥ 3. -/
lemma intB (s e : ℕ) (hs : 1 ≤ s) (he : e + 1 ≤ n) (hse : s + 3 ≤ e) (hqe2 : q e = 2)
    (hin : ∀ j, s ≤ j → j < e → 4 ≤ q j) : Chain n q K s (e + 1) := by
  have H2 : ∀ a t, 1 ≤ a → a + t < n → 2 ≤ q (a + t) := fun a t ha ht => hq2 _ (mem_Ico.mpr ⟨by omega, ht⟩)
  rcases (show e = s + 3 ∨ e = s + 4 ∨ s + 5 ≤ e by omega) with rfl | rfl | hbig
  · exact chain_one (blk4442 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · exact chain_one (blk44442 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · have c1 := fours H hq2 (e - 3 - s) s (by omega) (by omega) (by omega)
      (fun t ht => hin _ (by omega) (by omega))
    have c2 := chain_one (blk4442 H (e - 3) (by omega) (by omega) (fun t ht => H2 (e - 3) t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    rw [show s + (e - 3 - s) = e - 3 by omega] at c1
    rw [show e - 3 + 4 = e + 1 by omega] at c2
    exact chain_trans c1 c2

/-- Final interval (2, 4^h) with h ≥ 3. -/
lemma intC (s : ℕ) (hs : 1 ≤ s) (hsn : s + 4 ≤ n) (hqs : q s = 2)
    (hin : ∀ j, s < j → j < n → 4 ≤ q j) : Chain n q K s n := by
  have H2 : ∀ a t, 1 ≤ a → a + t < n → 2 ≤ q (a + t) := fun a t ha ht => hq2 _ (mem_Ico.mpr ⟨by omega, ht⟩)
  rcases (show n = s + 4 ∨ n = s + 5 ∨ s + 6 ≤ n by omega) with hn | hn | hbig
  · rw [hn]
    exact chain_one (blk2444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · rw [hn]
    exact chain_one (blk24444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
  · have c1 := chain_one (blk2444 H s (by omega) (by omega) (fun t ht => H2 s t (by omega) (by omega))
      (fun t ht hp => by interval_cases t <;> simp at hp <;> exact hin _ (by omega) (by omega)))
    have c2 := fours H hq2 (n - (s + 4)) (s + 4) (by omega) (by omega) (by omega)
      (fun t ht => hin _ (by omega) (by omega))
    rw [show s + 4 + (n - (s + 4)) = n by omega] at c2
    exact chain_trans c1 c2

end intervals

/-- Zhu's Lemma quartic-blocks (arXiv 2609.06818), on the cut sequence of a connected simple
quartic graph: the cuts 1 to n - 1 split into blocks of at most seven cuts, each with a flux
resistance bound at most its length over c = 4, strict by 1 / 10 except for the regular blocks
(2,4,4,4,2), which start at the second of two consecutive 2-cuts and end at the next 2-cut. -/
theorem quarticBlocks (n : ℕ) (hn : 5 ≤ n) (q : ℕ → ℕ) (K : ℕ → ℕ → ℝ)
    (hq2 : ∀ i ∈ Ico 1 n, 2 ≤ q i) (hqe : ∀ i ∈ Ico 1 n, Even (q i))
    (hgap : ∀ i j, 1 ≤ i → i < j → j < n → q i = 2 → q j = 2 → j - i ≠ 2 ∧ j - i ≠ 3)
    (hend : ∀ i, 1 ≤ i → i ≤ 4 → i * (5 - i) ≤ q i ∧ i * (5 - i) ≤ q (n - i))
    (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i)
    (hdiag : ∀ i ∈ Ico 1 n, (q i : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i + 1 < n → ((q i : ℝ) + q (i + 1) - 4) / 2 ≤ K i (i + 1)) :
    ∃ (L : ℕ) (p : ℕ → ℕ) (R : ℕ → ℝ),
      p 0 = 1 ∧ p L = n ∧ (∀ k < L, p k < p (k + 1) ∧ p (k + 1) ≤ p k + 7) ∧
      ∀ k < L, 0 < R k ∧
        (∀ (M : ℝ) (y : ℕ → ℝ), (∀ j, 0 ≤ y j) →
          (∀ i ∈ Ico (p k) (p (k + 1)), ∑ j ∈ Ico (p k) (p (k + 1)), K i j * y j ≤ M) →
          ∑ j ∈ Ico (p k) (p (k + 1)), y j ≤ R k * M) ∧
        R k ≤ ((p (k + 1) - p k : ℕ) : ℝ) / 4 ∧
        (R k ≤ ((p (k + 1) - p k : ℕ) : ℝ) / 4 - 1 / 10 ∨
          (p (k + 1) = p k + 5 ∧ 2 ≤ p k ∧ q (p k - 1) = 2 ∧ q (p k) = 2 ∧
            q (p (k + 1) - 1) = 2)) := by
  have H : QHyp n q K := ⟨hK, hsym, hdiag, hadj⟩
  have hrange : ∀ e, 1 ≤ e → e < n → q e = 2 → 5 ≤ e ∧ e + 5 ≤ n := by
    intro e he1 hen hqe2
    constructor
    · by_contra hlt
      have := (hend e he1 (by omega)).1
      rw [hqe2] at this
      interval_cases e <;> omega
    · by_contra hlt
      have hi1 : 1 ≤ n - e := by omega
      have hi4 : n - e ≤ 4 := by omega
      have := (hend (n - e) hi1 hi4).2
      rw [show n - (n - e) = e by omega, hqe2] at this
      generalize hi : n - e = i at hi1 hi4 this
      interval_cases i <;> omega
  have hfour : ∀ j, 1 ≤ j → j < n → q j ≠ 2 → 4 ≤ q j := fun j h1 h2 h3 => four_of hq2 hqe h1 h2 h3
  have key : ∀ m s, n - s = m → 1 ≤ s → s < n → (s = 1 ∨ q (s - 1) = 2) → Chain n q K s n := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hm hs hsn hstart
      have hs1 : s = 1 → q s ≠ 2 := by
        intro h1 h2; have := hrange s hs hsn h2; omega
      by_cases hex : ∃ e, s < e ∧ e < n ∧ q e = 2
      · obtain ⟨e, ⟨hse, hen, hqe2⟩, hmin⟩ :
            ∃ e, (s < e ∧ e < n ∧ q e = 2) ∧ ∀ j, s < j → j < e → q j ≠ 2 := by
          classical
          exact ⟨Nat.find hex, Nat.find_spec hex, fun j h1 h2 h3 =>
            Nat.find_min hex h2 ⟨h1, lt_trans h2 (Nat.find_spec hex).2.1, h3⟩⟩
        have hr := hrange e (by omega) hen hqe2
        have c2 := ih (n - (e + 1)) (by omega) (e + 1) rfl (by omega) (by omega)
          (Or.inr (by simpa using hqe2))
        by_cases hqs : q s = 2
        · have hs1' : s ≠ 1 := fun h => hs1 h hqs
          have hprev : q (s - 1) = 2 := hstart.resolve_left hs1'
          have hrs := hrange s hs hsn hqs
          have g1 := hgap s e hs hse hen hqs hqe2
          have he1 : e ≠ s + 1 := by
            intro h
            have := hgap (s - 1) e (by omega) (by omega) hen hprev hqe2
            omega
          have c1 := intA H hq2 s e (by omega) (by omega) (by omega) hprev hqs hqe2
            (fun j h1 h2 => hfour j (by omega) (by omega) (hmin j h1 h2))
          exact chain_trans c1 c2
        · have hse3 : s + 3 ≤ e := by
            by_cases hs1' : s = 1
            · omega
            · have hprev : q (s - 1) = 2 := hstart.resolve_left hs1'
              have := hgap (s - 1) e (by omega) (by omega) hen hprev hqe2
              omega
          have c1 := intB H hq2 s e hs (by omega) hse3 hqe2 (fun j h1 h2 => by
            rcases Nat.eq_or_lt_of_le h1 with h | h
            · subst h; exact hfour _ hs hsn hqs
            · exact hfour j (by omega) (by omega) (hmin j h h2))
          exact chain_trans c1 c2
      · push Not at hex
        by_cases hqs : q s = 2
        · have hrs := hrange s hs hsn hqs
          exact intC H hq2 s hs (by omega) hqs (fun j h1 h2 =>
            hfour j (by omega) h2 (fun h => hex j h1 h2 h))
        · have hlen : 2 ≤ n - s := by
            rcases hstart with h1 | hprev
            · subst h1; omega
            · by_cases hs1' : s = 1
              · subst hs1'; omega
              · have := hrange (s - 1) (by omega) (by omega) hprev
                omega
          have c := fours H hq2 (n - s) s hlen hs (by omega) (fun t ht => by
            rcases Nat.eq_zero_or_pos t with h0 | hpos
            · subst h0; simpa using hfour s hs hsn hqs
            · exact hfour _ (by omega) (by omega) (fun h => hex (s + t) (by omega) (by omega) h))
          rwa [show s + (n - s) = n by omega] at c
  obtain ⟨L, p, R, h0, hL, hb⟩ := key (n - 1) 1 rfl le_rfl (by omega) (Or.inl rfl)
  refine ⟨L, p, R, h0, hL, fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩, fun k hk => ?_⟩
  obtain ⟨_, _, h3, h4, h5, h6⟩ := hb k hk
  exact ⟨h3, h4, h5, h6⟩

end OMA.S_arxiv_2212_03571_c2
end

-- Part PW12
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

lemma E_split_right (P Q Q₁ Q₂ : ℕ → Prop) (h : ∀ v, Q v ↔ Q₁ v ∨ Q₂ v)
    (hd : ∀ v, ¬ (Q₁ v ∧ Q₂ v)) : R.E P Q = R.E P Q₁ + R.E P Q₂ := by
  rw [R.E_symm P Q, R.E_split_left Q Q₁ Q₂ P h hd, R.E_symm Q₁, R.E_symm Q₂]

lemma K_succ (i : ℕ) : R.K i (i + 1) = R.E (fun u => u < i) (fun v => i + 1 ≤ v) := by
  unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]

/-- Adjacent cuts: q_i + q_(i+1) ≤ 2 K_(i,i+1) + deg i. -/
lemma q_adj {i : ℕ} (hi : i < R.n) : R.q i + R.q (i + 1) ≤ 2 * R.K i (i + 1) + R.deg i := by
  have h1 : R.q i = R.K i (i + 1) + R.nb i (fun v => v < i) := by
    unfold q
    rw [R.E_split_right _ _ (fun v => i + 1 ≤ v) (fun v => v = i) (fun v => by omega)
      (fun v => by omega), R.K_succ, R.E_symm _ (fun v => v = i), R.E_single hi]
  have h2 : R.q (i + 1) = R.K i (i + 1) + R.nb i (fun v => i + 1 ≤ v) := by
    unfold q
    rw [R.E_split_left _ (fun u => u < i) (fun u => u = i) _ (fun u => by omega)
      (fun u => by omega), R.K_succ, R.E_single hi]
  have h3 : R.nb i (fun v => v < i ∨ i + 1 ≤ v) = R.nb i (fun v => v < i) + R.nb i (fun v => i + 1 ≤ v) :=
    R.nb_split i _ _ _ (fun v => Iff.rfl) (fun v => by omega)
  have h4 : R.nb i (fun v => v < i ∨ i + 1 ≤ v) ≤ R.deg i := by
    rw [R.deg_eq_nb]; exact R.nb_mono i (fun _ _ => trivial)
  linarith

lemma q_zero' : R.q 0 = 0 := by
  unfold q E; apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v _; simp

lemma q_n : R.q R.n = 0 := by
  unfold q E; apply sum_eq_zero; intro u _; apply sum_eq_zero; intro v hv
  rw [if_neg]; simp only [mem_range] at hv; omega

/-- Zhu's interval-cut bound for degree at least 4. -/
lemma cut_pair (hdeg : ∀ w < R.n, (4 : ℝ) ≤ R.deg w) {i t : ℕ} (h : i + t ≤ R.n) :
    (t : ℝ) * (5 - t) ≤ R.q i + R.q (i + t) := by
  have hc := R.count_up 4 hdeg (l := i) (r := i + t) (s := i + t) (by omega) le_rfl h
  simp only [Nat.add_sub_cancel_left] at hc
  have h1 : R.E (fun v => v < i) (fun w => i ≤ w ∧ w < i + t) ≤ R.q i :=
    R.E_mono _ _ _ _ (fun u hu => hu) (fun v hv => hv.1)
  have h2 : R.E (fun w => i ≤ w ∧ w < i + t) (fun v => i + t ≤ v) ≤ R.q (i + t) :=
    R.E_mono _ _ _ _ (fun u hu => hu.2) (fun v hv => hv)
  have : (t : ℝ) * (4 + 1 - t) = t * (5 - t) := by ring
  linarith

/-- Natural cut sizes (same as lane 2's qn in P5). -/
noncomputable def qN (i : ℕ) : ℕ :=
  ((range R.n ×ˢ range R.n).filter (fun p => R.adj p.1 p.2 ∧ p.1 < i ∧ i ≤ p.2)).card

lemma q_eq_qN (i : ℕ) : R.q i = R.qN i := by
  unfold q E qN
  beta_reduce
  rw [card_eq_sum_ones, sum_filter]; push_cast
  rw [sum_product]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : R.adj u v ∧ u < i ∧ i ≤ v <;> simp [h]

/-- Ordered adjacent pairs inside the prefix, counted once. -/
noncomputable def inN (i : ℕ) : ℕ :=
  ((range R.n ×ˢ range R.n).filter (fun p => R.adj p.1 p.2 ∧ p.1 < i ∧ p.2 < i ∧ p.1 < p.2)).card

lemma E_inside (i : ℕ) : R.E (fun u => u < i) (fun v => v < i) = 2 * (R.inN i : ℝ) := by
  have hX : (R.inN i : ℝ) = ∑ u ∈ range R.n, ∑ v ∈ range R.n,
      if R.adj u v ∧ u < i ∧ v < i ∧ u < v then (1 : ℝ) else 0 := by
    unfold inN
    rw [card_eq_sum_ones, sum_filter]; push_cast
    rw [sum_product]
  have hY : (R.inN i : ℝ) = ∑ u ∈ range R.n, ∑ v ∈ range R.n,
      if R.adj u v ∧ u < i ∧ v < i ∧ v < u then (1 : ℝ) else 0 := by
    rw [hX, sum_comm]
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases h : R.adj v u ∧ v < i ∧ u < i ∧ v < u
    · rw [if_pos h, if_pos ⟨R.symm _ _ h.1, h.2.2.1, h.2.1, h.2.2.2⟩]
    · rw [if_neg h, if_neg]
      intro h'; exact h ⟨R.symm _ _ h'.1, h'.2.2.1, h'.2.1, h'.2.2.2⟩
  have hE : R.E (fun u => u < i) (fun v => v < i) = ∑ u ∈ range R.n, ∑ v ∈ range R.n,
      ((if R.adj u v ∧ u < i ∧ v < i ∧ u < v then (1 : ℝ) else 0) +
        (if R.adj u v ∧ u < i ∧ v < i ∧ v < u then (1 : ℝ) else 0)) := by
    unfold E
    apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
    by_cases ha : R.adj u v
    · have hne : u ≠ v := fun h => R.irr u (h ▸ ha)
      by_cases hu : u < i <;> by_cases hv : v < i <;> rcases lt_or_gt_of_ne hne with h | h <;>
        simp [ha, hu, hv, h, not_lt.mpr h.le]
    · simp [ha]
  rw [hE]
  simp only [sum_add_distrib]
  rw [← hX, ← hY]; ring

/-- In a 4-regular graph every cut size is even. -/
lemma qN_even (hreg : ∀ w < R.n, R.deg w = 4) {i : ℕ} (hi : i ≤ R.n) : Even (R.qN i) := by
  have hall : R.E (fun u => u < i) (fun _ => True) = 4 * i := by
    have e1 : R.E (fun u => u < i) (fun _ => True) = R.E (fun w => 0 ≤ w ∧ w < i) (fun _ => True) := by
      congr 1; funext u; simp
    rw [e1, R.E_Ico 0 i hi]
    rw [sum_congr rfl (fun w hw => by
      rw [← R.deg_eq_nb, hreg w (by simp only [mem_Ico] at hw; omega)])]
    simp; ring
  have hsplit : R.E (fun u => u < i) (fun _ => True) =
      R.E (fun u => u < i) (fun v => v < i) + R.q i := by
    unfold q
    exact R.E_split_right _ _ _ _ (fun v => by simp; omega) (fun v => by omega)
  rw [R.E_inside, R.q_eq_qN, hall] at hsplit
  have h' : ((R.qN i + 2 * R.inN i : ℕ) : ℝ) = ((4 * i : ℕ) : ℝ) := by push_cast; linarith
  have : R.qN i + 2 * R.inN i = 4 * i := by exact_mod_cast h'
  exact ⟨2 * i - R.inN i, by omega⟩


lemma chain_bounds {L : ℕ} {p : ℕ → ℕ} (hinc : ∀ k < L, p k < p (k + 1)) :
    ∀ k ≤ L, p 0 ≤ p k ∧ p k ≤ p L := by
  have up : ∀ k ≤ L, p 0 ≤ p k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (ih (by omega)) (hinc k (by omega)).le
  have down : ∀ e, e ≤ L → p (L - e) ≤ p L := by
    intro e he
    induction e with
    | zero => simp
    | succ e ih =>
      have := hinc (L - (e + 1)) (by omega)
      rw [show L - (e + 1) + 1 = L - e by omega] at this
      exact le_trans this.le (ih (by omega))
  intro k hk
  exact ⟨up k hk, by have := down (L - k) (by omega); rwa [show L - (L - k) = k by omega] at this⟩

/-- Zhu's Lemma quartic-blocks in rank-data form, ready for lane 2's assemble with c = 4, L = 7,
κ = 1 / 10: blocks that are not strict (¬ St k) are the regular (2,4,4,4,2) blocks. -/
theorem quarticBlocksRD (hn : 5 ≤ R.n) (hreg : ∀ w < R.n, R.deg w = 4)
    (hconn : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i) :
    ∃ (m : ℕ) (b : ℕ → ℕ) (ρ : ℕ → ℝ) (St : ℕ → Prop),
      b 0 = 1 ∧ b m = R.n ∧ (∀ k < m, b k < b (k + 1)) ∧ (∀ k < m, b (k + 1) ≤ b k + 7) ∧
      (∀ k < m, ρ k ≤ ((b (k + 1) - b k : ℕ) : ℝ) / 4 - (if St k then 1 / 10 else 0)) ∧
      (∀ k < m, R.Bnd (b k) (b (k + 1)) (ρ k)) ∧
      (∀ k < m, ¬ St k → b (k + 1) = b k + 5 ∧ 2 ≤ b k ∧ R.q (b k - 1) = 2 ∧
        R.q (b k) = 2 ∧ R.q (b (k + 1) - 1) = 2) := by
  have hdeg4 : ∀ w < R.n, (4 : ℝ) ≤ R.deg w := fun w hw => (hreg w hw).ge
  have hq2 : ∀ i ∈ Ico 1 R.n, 2 ≤ R.qN i := by
    intro i hi
    have h1 := hconn i hi
    rw [R.q_eq_qN] at h1
    have h1' : 1 ≤ R.qN i := by exact_mod_cast h1
    obtain ⟨u, hu⟩ := R.qN_even hreg (i := i) (by simp only [mem_Ico] at hi; omega)
    omega
  have hgap : ∀ i j, 1 ≤ i → i < j → j < R.n → R.qN i = 2 → R.qN j = 2 → j - i ≠ 2 ∧ j - i ≠ 3 := by
    intro i j _ hij hj hqi hqj
    have hc := R.cut_pair hdeg4 (i := i) (t := j - i) (by omega)
    rw [show i + (j - i) = j by omega, R.q_eq_qN, R.q_eq_qN, hqi, hqj] at hc
    constructor
    · intro h; rw [h] at hc; norm_num at hc
    · intro h; rw [h] at hc; norm_num at hc
  have hend : ∀ i, 1 ≤ i → i ≤ 4 → i * (5 - i) ≤ R.qN i ∧ i * (5 - i) ≤ R.qN (R.n - i) := by
    intro i h1 h4
    have c1 := R.cut_pair hdeg4 (i := 0) (t := i) (by omega)
    have c2 := R.cut_pair hdeg4 (i := R.n - i) (t := i) (by omega)
    rw [zero_add, R.q_zero', zero_add, R.q_eq_qN] at c1
    rw [show R.n - i + i = R.n by omega, R.q_n, add_zero, R.q_eq_qN] at c2
    have e : ((i * (5 - i) : ℕ) : ℝ) = (i : ℝ) * (5 - i) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
    constructor
    · have : ((i * (5 - i) : ℕ) : ℝ) ≤ R.qN i := by rw [e]; exact c1
      exact_mod_cast this
    · have : ((i * (5 - i) : ℕ) : ℝ) ≤ R.qN (R.n - i) := by rw [e]; exact c2
      exact_mod_cast this
  obtain ⟨L, p, Rk, hp0, hpL, hord, hblk⟩ :=
    OMA.S_arxiv_2212_03571_c2.quarticBlocks R.n hn R.qN R.K hq2
      (fun i hi => R.qN_even hreg (by simp only [mem_Ico] at hi; omega)) hgap hend
      R.K_nonneg R.K_symm (fun i _ => by rw [R.K_diag, R.q_eq_qN])
      (fun i _ hi => by
        have := R.q_adj (i := i) (by omega)
        rw [hreg i (by omega), R.q_eq_qN, R.q_eq_qN] at this
        linarith)
  have hb := chain_bounds (fun k hk => (hord k hk).1)
  refine ⟨L, p, Rk, fun k => Rk k ≤ ((p (k + 1) - p k : ℕ) : ℝ) / 4 - 1 / 10, hp0, hpL,
    fun k hk => (hord k hk).1, fun k hk => (hord k hk).2, ?_, ?_, ?_⟩
  · intro k hk
    split_ifs with h
    · exact h
    · simpa using (hblk k hk).2.2.1
  · intro k hk M hM
    obtain ⟨_, hfl, _, _⟩ := hblk k hk
    have hlo := (hb k hk.le).1
    have hhi := (hb (k + 1) hk).2
    rw [hp0] at hlo
    rw [hpL] at hhi
    let y' : ℕ → ℝ := fun j => if 1 ≤ j ∧ j < R.n then R.y j else 0
    have hy' : ∀ j, 0 ≤ y' j := fun j => by
      simp only [y']; split_ifs with h
      · exact R.y_nonneg h.1 h.2
      · exact le_rfl
    have hin : ∀ j ∈ Ico (p k) (p (k + 1)), y' j = R.y j := fun j hj => by
      simp only [mem_Ico] at hj; simp only [y']; rw [if_pos ⟨by omega, by omega⟩]
    have key := hfl M y' hy' (fun i hi => by
      have hsub : ∑ j ∈ Ico (p k) (p (k + 1)), R.K i j * y' j ≤ ∑ j ∈ Ico 1 R.n, R.K i j * y' j :=
        sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [mem_Ico] at hj ⊢; omega)
          (fun j _ _ => mul_nonneg (R.K_nonneg _ _) (hy' j))
      have he : ∑ j ∈ Ico 1 R.n, R.K i j * y' j = ∑ j ∈ Ico 1 R.n, R.K i j * R.y j :=
        sum_congr rfl (fun j hj => by
          simp only [mem_Ico] at hj; simp only [y']; rw [if_pos hj])
      have hf := R.flux i (by simp only [mem_Ico] at hi; omega)
      have := hM i hi
      linarith)
    rwa [sum_congr rfl hin] at key
  · intro k hk hns
    rcases (hblk k hk).2.2.2 with h | h
    · exact absurd h hns
    · obtain ⟨e1, e2, e3, e4, e5⟩ := h
      refine ⟨e1, e2, ?_, ?_, ?_⟩ <;> rw [R.q_eq_qN] <;> simp [e3, e4, e5]

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part D4Q
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

lemma nb_congr' (w : ℕ) {Q Q' : ℕ → Prop} (h : ∀ v, R.adj w v → (Q v ↔ Q' v)) :
    R.nb w Q = R.nb w Q' := by
  unfold nb; apply sum_congr rfl; intro v _
  by_cases ha : R.adj w v
  · have := h v ha
    by_cases hq : Q v
    · rw [if_pos ⟨ha, hq⟩, if_pos ⟨ha, this.mp hq⟩]
    · rw [if_neg (fun h' => hq h'.2), if_neg (fun h' => hq (this.mpr h'.2))]
  · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => ha h'.1)]

lemma one_le_nb {w v : ℕ} {Q : ℕ → Prop} (hwv : R.adj w v) (hQ : Q v) : 1 ≤ R.nb w Q := by
  have hv := (R.rng w v hwv).2
  unfold nb
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_range.mpr hv))
  · rw [if_pos ⟨hwv, hQ⟩]
  · split_ifs <;> norm_num

lemma one_le_E {x y : ℕ} {P Q : ℕ → Prop} (hxy : R.adj x y) (hP : P x) (hQ : Q y) :
    1 ≤ R.E P Q := by
  have hx := (R.rng x y hxy).1
  rw [R.E_eq_nb]
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) (mem_range.mpr hx))
  · rw [if_pos hP]; exact R.one_le_nb hxy hQ
  · split_ifs
    · exact R.nb_nonneg _ _
    · exact le_rfl

/-- Degree split at the window `[l, r)` containing `w`. -/
lemma deg_three {w l r : ℕ} (hlw : l ≤ w) (hwr : w < r) :
    R.deg w = R.nb w (fun v => v < l) + R.nb w (fun v => l ≤ v ∧ v < r) +
      R.nb w (fun v => r ≤ v) := by
  rw [R.deg_eq_nb, R.nb_split w _ (fun v => v < l) (fun v => l ≤ v)
    (fun v => ⟨fun _ => Nat.lt_or_ge v l, fun _ => trivial⟩)
    (fun v => by beta_reduce; omega), R.nb_split w (fun v => l ≤ v) (fun v => l ≤ v ∧ v < r) (fun v => r ≤ v)
    (fun v => by beta_reduce; omega) (fun v => by beta_reduce; omega)]
  ring

/-- Two consecutive 2-cuts around a vertex of degree 4 leave no edge passing over it. -/
lemma no_pass (hreg : ∀ w < R.n, R.deg w = 4) {i : ℕ} (hi : i < R.n) (h1 : R.q i = 2)
    (h2 : R.q (i + 1) = 2) : R.E (fun u => u < i) (fun v => i + 1 ≤ v) = 0 := by
  have e1 : R.q i = R.K i (i + 1) + R.nb i (fun v => v < i) := by
    unfold q
    rw [R.E_split_right _ _ (fun v => i + 1 ≤ v) (fun v => v = i) (fun v => by omega)
      (fun v => by omega), R.K_succ, R.E_symm _ (fun v => v = i), R.E_single hi]
  have e2 : R.q (i + 1) = R.K i (i + 1) + R.nb i (fun v => i + 1 ≤ v) := by
    unfold q
    rw [R.E_split_left _ (fun u => u < i) (fun u => u = i) _ (fun u => by omega)
      (fun u => by omega), R.K_succ, R.E_single hi]
  have e3 : R.deg i = R.nb i (fun v => v < i) + R.nb i (fun v => i + 1 ≤ v) := by
    rw [R.deg_eq_nb, R.nb_congr' i (Q' := fun v => v < i ∨ i + 1 ≤ v)
      (fun v hv => by have := R.irr i; constructor <;> intro _ <;> [skip; trivial] <;>
        (rcases Nat.lt_or_ge v i with h | h; · exact Or.inl h
         · right; rcases Nat.eq_or_lt_of_le h with h' | h'
           · subst h'; exact absurd hv this
           · omega))]
    exact R.nb_split i _ _ _ (fun v => Iff.rfl) (fun v => by omega)
  have := hreg i hi
  rw [R.K_succ] at e1 e2
  have h0 := R.E_nonneg (fun u => u < i) (fun v => i + 1 ≤ v)
  linarith

/-- The regular quartic block of `quarticBlocksRD`: 2-cuts at `a - 1`, `a` and `a + 4`. -/
lemma quartic_gap (hreg : ∀ w < R.n, R.deg w = 4) {a : ℕ} (ha : 2 ≤ a) (han : a + 4 < R.n)
    (h1 : R.q (a - 1) = 2) (h2 : R.q a = 2) (h3 : R.q (a + 4) = 2) :
    (∀ x y, R.adj x y → x < a → a ≤ y → x = a - 1) ∧
    (∀ x y, R.adj x y → x < a → ¬ a + 4 ≤ y) ∧
    (∀ z y, R.adj (a - 1) z → R.adj z y → a ≤ z → z < a + 4 → ¬ a + 4 ≤ y) := by
  -- the vertex a - 1
  have hp := R.no_pass hreg (i := a - 1) (by omega) h1 (by rw [show a - 1 + 1 = a by omega]; exact h2)
  simp only [show a - 1 + 1 = a by omega] at hp
  have F1 : ∀ x y, R.adj x y → x < a → a ≤ y → x = a - 1 := by
    intro x y hxy hx hy
    by_contra hne
    have := R.one_le_E (P := fun u => u < a - 1) (Q := fun v => a ≤ v) hxy (by omega) hy
    linarith
  -- the window S = [a, a + 4)
  set S : ℕ → Prop := fun w => a ≤ w ∧ w < a + 4 with hS
  have q1 : R.q a = R.E (fun u => u < a) S + R.E (fun u => u < a) (fun v => a + 4 ≤ v) := by
    unfold q; exact R.E_split_right _ _ _ _ (fun v => by simp only [hS]; omega)
      (fun v => by simp only [hS]; omega)
  have q2 : R.q (a + 4) = R.E (fun u => u < a) (fun v => a + 4 ≤ v) + R.E S (fun v => a + 4 ≤ v) := by
    unfold q; exact R.E_split_left _ _ _ _ (fun u => by simp only [hS]; omega)
      (fun u => by simp only [hS]; omega)
  have hsum : ∑ z ∈ Ico a (a + 4), R.deg z = 16 := by
    rw [sum_congr rfl (fun z hz => hreg z (by simp at hz; omega))]; simp; norm_num
  have hsplit : ∑ z ∈ Ico a (a + 4), R.deg z = R.E S (fun v => v < a) + R.E S S +
      R.E S (fun v => a + 4 ≤ v) := by
    rw [R.E_Ico a (a + 4) (by omega), R.E_Ico a (a + 4) (by omega), R.E_Ico a (a + 4) (by omega),
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro z hz; simp only [mem_Ico] at hz
    exact R.deg_three hz.1 hz.2
  have hin : R.E S S ≤ 12 := by
    rw [R.E_Ico a (a + 4) (by omega)]
    calc ∑ z ∈ Ico a (a + 4), R.nb z S ≤ ∑ _z ∈ Ico a (a + 4), (3 : ℝ) := by
          apply sum_le_sum; intro z hz; simp only [mem_Ico] at hz
          have := R.nb_Ico_le (w := z) (l := a) (r := a + 4) hz.1 hz.2
          simp only [Nat.add_sub_cancel_left] at this; norm_num at this; exact this
      _ = 12 := by simp; norm_num
  have hsym : R.E S (fun v => v < a) = R.E (fun u => u < a) S := R.E_symm _ _
  have h00 := R.E_nonneg (fun u => u < a) (fun v => a + 4 ≤ v)
  have hzero : R.E (fun u => u < a) (fun v => a + 4 ≤ v) = 0 := by linarith
  have F2 : ∀ x y, R.adj x y → x < a → ¬ a + 4 ≤ y := by
    intro x y hxy hx hy
    have := R.one_le_E (P := fun u => u < a) (Q := fun v => a + 4 ≤ v) hxy hx hy
    linarith
  -- every vertex of S has exactly one edge leaving S
  have hext : ∑ z ∈ Ico a (a + 4), (R.nb z (fun v => v < a) + R.nb z (fun v => a + 4 ≤ v)) = 4 := by
    rw [sum_add_distrib, ← R.E_Ico a (a + 4) (by omega), ← R.E_Ico a (a + 4) (by omega), hsym]
    linarith
  have hge : ∀ z ∈ Ico a (a + 4), 1 ≤ R.nb z (fun v => v < a) + R.nb z (fun v => a + 4 ≤ v) := by
    intro z hz; simp only [mem_Ico] at hz
    have := R.deg_three (w := z) hz.1 hz.2
    have h4 := hreg z (by omega)
    have := R.nb_Ico_le (w := z) (l := a) (r := a + 4) hz.1 hz.2
    simp only [Nat.add_sub_cancel_left] at this; norm_num at this
    linarith
  have F3 : ∀ z y, R.adj (a - 1) z → R.adj z y → a ≤ z → z < a + 4 → ¬ a + 4 ≤ y := by
    intro z y hz hzy hza hzb hy
    have hzm : z ∈ Ico a (a + 4) := by simp; omega
    have e1 : 1 ≤ R.nb z (fun v => v < a) := R.one_le_nb (R.symm _ _ hz) (by omega)
    have e2 : 1 ≤ R.nb z (fun v => a + 4 ≤ v) := R.one_le_nb hzy hy
    have hrest : (3 : ℝ) ≤ ∑ w ∈ (Ico a (a + 4)).erase z,
        (R.nb w (fun v => v < a) + R.nb w (fun v => a + 4 ≤ v)) := by
      have hc : ((Ico a (a + 4)).erase z).card = 3 := by rw [card_erase_of_mem hzm]; simp
      calc (3 : ℝ) = ∑ _w ∈ (Ico a (a + 4)).erase z, (1 : ℝ) := by rw [sum_const, hc]; norm_num
        _ ≤ _ := sum_le_sum (fun w hw => hge w (mem_of_mem_erase hw))
    rw [← add_sum_erase _ _ hzm] at hext
    linarith
  exact ⟨F1, F2, F3⟩

end RD

section graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (R : RD) (σ : Fin n ≃ Fin n)
  (hadj : ∀ u v, G.Adj u v ↔ R.adj (σ u) (σ v))

include hG hadj

/-- A regular quartic block adds three to the distance from the first rank. -/
lemma jump_quartic (hreg : ∀ w < R.n, R.deg w = 4) {a : ℕ} (ha : 2 ≤ a) (han : a + 4 < R.n)
    (h1 : R.q (a - 1) = 2) (h2 : R.q a = 2) (h3 : R.q (a + 4) = 2) (r0 : Fin n)
    (hr0 : (σ r0 : ℕ) = 0) (X : ℕ) (hX : ∀ w : Fin n, a - 1 ≤ (σ w : ℕ) → X ≤ G.dist r0 w) :
    ∀ v : Fin n, a + 4 ≤ (σ v : ℕ) → X + 3 ≤ G.dist r0 v := by
  obtain ⟨F1, F2, F3⟩ := R.quartic_gap hreg ha han h1 h2 h3
  intro v hv
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r0 v
  obtain ⟨x, y, hx, _, hxy, hx1, hy1⟩ := cross G σ p a (by omega) (by omega)
  have hxs : (σ x : ℕ) = a - 1 := F1 _ _ ((hadj x y).mp hxy) hx1 hy1
  have h1' := split_dist G p hx
  have h4 : X ≤ G.dist r0 x := hX x (by omega)
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x v
  obtain ⟨x2, y2, hx2, _, hxy2, hx21, hy21⟩ := cross G σ q (a + 4) (by omega) hv
  have hx2a : a ≤ (σ x2 : ℕ) := by
    by_contra h
    exact F2 _ _ ((hadj x2 y2).mp hxy2) (by omega) hy21
  have h5 := split_dist G q hx2
  have hx2v : x2 ≠ v := by intro h; rw [h] at hx21; omega
  have h6 := hG.pos_dist_of_ne hx2v
  have hxx2 : x ≠ x2 := by intro h; rw [h] at hxs; omega
  have h7 : 2 ≤ G.dist x x2 := by
    have hpos := hG.pos_dist_of_ne hxx2
    have hn1 : G.dist x x2 ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; intro hadj'
      have := (hadj _ _).mp hadj'
      rw [hxs] at this
      exact F3 _ _ this ((hadj _ _).mp hxy2) hx2a hx21 hy21
    omega
  omega

/-- For 4-regular rank data, the diameter is at least three times the number of regular blocks
(the blocks of `quarticBlocksRD` with `¬ St k`). -/
theorem diam_ge_quartic (hRn : R.n = n) (hreg : ∀ w < R.n, R.deg w = 4)
    (m : ℕ) (b : ℕ → ℕ) (hb0 : b 0 = 1) (hbm : b m = R.n) (hinc : ∀ k < m, b k < b (k + 1))
    (Gp : ℕ → Prop) (hgood : ∀ k < m, Gp k → b (k + 1) = b k + 5 ∧ 2 ≤ b k ∧
      R.q (b k - 1) = 2 ∧ R.q (b k) = 2 ∧ R.q (b (k + 1) - 1) = 2) :
    3 * ((range m).filter Gp).card ≤ G.diam := by
  have hmono : ∀ i j, i ≤ j → j ≤ m → b i ≤ b j := by
    intro i j hij hjm
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans (ih (by omega)) (hinc j (by omega)).le
  rcases ((range m).filter Gp).eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, card_empty, mul_zero]; exact Nat.zero_le _
  have hm : 0 < m := by
    obtain ⟨k, hk⟩ := hFne; simp only [mem_filter, mem_range] at hk; omega
  have hn1 : 1 < n := by
    have h1 := hinc 0 hm; simp only [zero_add] at h1
    have := hmono 1 m (by omega) le_rfl; omega
  set r0 : Fin n := σ.symm ⟨0, by omega⟩ with hr0def
  have hr0 : (σ r0 : ℕ) = 0 := by simp [hr0def]
  set g : ℕ → ℕ := fun k => ((range k).filter Gp).card with hg
  have claim : ∀ k ≤ m, ∀ w : Fin n, b k - 1 ≤ (σ w : ℕ) → 3 * g k ≤ G.dist r0 w := by
    intro k
    induction k with
    | zero => intro _ w _; simp [hg]
    | succ k ih =>
      intro hk w hw
      have hgs : g (k + 1) = g k + (if Gp k then 1 else 0) := by
        simp only [hg]
        rw [Finset.range_add_one, filter_insert]
        by_cases h : Gp k
        · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
        · rw [if_neg h, if_neg h, add_zero]
      by_cases hgk : Gp k
      · rw [hgs, if_pos hgk]
        obtain ⟨hb5, hb2, hq1, hq2, hq3⟩ := hgood k (by omega) hgk
        have hle : b (k + 1) ≤ R.n := by rw [← hbm]; exact hmono (k + 1) m hk le_rfl
        rw [hb5, show b k + 5 - 1 = b k + 4 by omega] at hq3
        have := jump_quartic G hG R σ hadj hreg hb2 (by omega) hq1 hq2 hq3 r0 hr0 (3 * g k)
          (fun w hw => ih (by omega) w hw) w (by omega)
        omega
      · rw [hgs, if_neg hgk, add_zero]
        exact ih (by omega) w (by have := hinc k (by omega); omega)
  set w : Fin n := σ.symm ⟨n - 1, by omega⟩ with hwdef
  have hw : (σ w : ℕ) = n - 1 := by simp [hwdef]
  have hc := claim m le_rfl w (by rw [hw, hbm, hRn])
  have : Nonempty (Fin n) := ⟨r0⟩
  have hdiam := SimpleGraph.dist_le_diam (G := G)
    (SimpleGraph.connected_iff_ediam_ne_top.mp hG) (u := r0) (v := w)
  have hgm : g m = ((range m).filter Gp).card := rfl
  rw [hgm] at hc; omega

end graph

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15q
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

/-- The lower bound and the regular-block count for 4-regular rank data. -/
theorem quarticClass (hreg : ∀ w < R.n, R.deg w = 4)
    (hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i)
    (hn : 5 ≤ R.n) (hμ0 : 0 < R.μ) (hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2) :
    ∃ m : ℕ, ∃ b : ℕ → ℕ, ∃ St : ℕ → Prop, b 0 = 1 ∧ b m = R.n ∧ (∀ k < m, b k < b (k + 1)) ∧
      (∀ k < m, ¬ St k → b (k + 1) = b k + 5 ∧ 2 ≤ b k ∧ R.q (b k - 1) = 2 ∧ R.q (b k) = 2 ∧
        R.q (b (k + 1) - 1) = 2) ∧
      4 * (2 - 2 * Real.cos (Real.pi / R.n)) ≤ R.μ * (1 + 128 * ((7 : ℕ) : ℝ) / (R.n - 2)) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        R.μ * (1 / 10) * θ ^ 2 *
          (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) ≤
          R.n * (R.μ * (1 + 128 * ((7 : ℕ) : ℝ) / (R.n - 2)) / 4 -
            (2 - 2 * Real.cos (Real.pi / R.n))) ∧
        (R.n : ℝ) - 1 ≤ 5 * (((range m).filter (fun k => ¬ St k)).card : ℝ) +
          ((7 : ℕ) : ℝ) * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) + 2 * θ * R.n + ((7 : ℕ) : ℝ) := by
  obtain ⟨m, b, ρ, St, hb0, hbm, hinc0, hlen, hρ, hblk, hregb⟩ := R.quarticBlocksRD hn hreg
    (fun i hi => hconn i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have hA := R.assemble (by omega) hμ0 hX 4 (1 / 10) (by norm_num) (by norm_num) 7 b m St ρ
    hb0 hbm hinc0 hlen hρ hblk
  refine ⟨m, b, St, hb0, hbm, hinc0, hregb, by simpa using hA.1, fun θ hθ => ⟨by
    have := hA.2 θ hθ; simpa using this, ?_⟩⟩
  -- counting the lengths
  set L : ℕ := 7 with hL
  have hinc : ∀ k < m, b k ≤ b (k + 1) := fun k hk => (hinc0 k hk).le
  have htot : ((R.n : ℝ) - 1) = ∑ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) := by
    have := sum_blocks b m hinc (fun _ => (1 : ℝ))
    rw [hb0, hbm] at this
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at this
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; rw [this]
  set mid : ℕ → Prop := fun k => θ * R.n ≤ b k ∧ (b k : ℝ) + θ * R.n ≤ R.n with hmid
  have hsplit : ∀ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) ≤
      (if ¬ St k then (5 : ℝ) else 0) +
      (if St k ∧ mid k then (L : ℝ) else 0) +
      ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) := by
    intro k hk
    rw [mem_range] at hk
    have hnn : 0 ≤ ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) :=
      sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    by_cases hg : ¬ St k
    · have e : ((b (k + 1) - b k : ℕ) : ℝ) = 5 := by
        rw [(hregb k hk hg).1, show b k + 5 - b k = 5 by omega]; norm_num
      rw [if_pos hg, if_neg (fun h => hg h.1), e]; linarith
    push Not at hg
    by_cases hmk : mid k
    · rw [if_neg (not_not.mpr hg), if_pos ⟨hg, hmk⟩]
      have : ((b (k + 1) - b k : ℕ) : ℝ) ≤ L := by
        exact_mod_cast (show b (k + 1) - b k ≤ L by have := hlen k hk; omega)
      linarith
    · rw [if_neg (not_not.mpr hg), if_neg (fun h => hmk h.2)]
      have hcard : ((b (k + 1) - b k : ℕ) : ℝ) = ∑ j ∈ Ico (b k) (b (k + 1)), (1 : ℝ) := by
        simp
      rw [hcard, zero_add, zero_add]
      apply sum_le_sum; intro j hj
      simp only [mem_Ico] at hj
      simp only [hmid, not_and_or, not_le] at hmk
      rcases hmk with h | h
      · have : (j : ℝ) < θ * R.n + L := by
          have : (j : ℝ) < b k + L := by
            exact_mod_cast (show j < b k + L by have := hlen k hk; omega)
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
      · have : (R.n : ℝ) < j + θ * R.n := by
          have : (b k : ℝ) ≤ j := by exact_mod_cast hj.1
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
  have hsum := sum_le_sum hsplit
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have p1 : ∑ k ∈ range m, (if ¬ St k then (5 : ℝ) else 0) =
      5 * (((range m).filter (fun k => ¬ St k)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p2 : ∑ k ∈ range m, (if St k ∧ mid k then (L : ℝ) else 0) =
      (L : ℝ) * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p3 : ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)),
      ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) ≤ 2 * θ * R.n + L := by
    rw [← sum_blocks b m hinc, hb0, hbm, sum_add_distrib, sum_boole, sum_boole]
    have q1 := cnt_lt R.n (θ * R.n + L) (by positivity)
    have q2 := cnt_gt R.n (θ * R.n) (by positivity)
    linarith
  rw [p1, p2] at hsum
  rw [htot]; linarith

end RD

/-- Graph form: the lower bound and the diameter count for a connected 4-regular graph. -/
theorem quartic_graph {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 5 ≤ n) (hG : G.Connected)
    (hreg : G.IsRegularOfDegree 4) :
    4 * (2 - 2 * Real.cos (Real.pi / n)) ≤
      OMA.S_arxiv_2212_03571_c2.mu G * (1 + 128 * ((7 : ℕ) : ℝ) / (n - 2)) ∧
    ∀ θ : ℝ, 0 ≤ θ → ∃ N Gc : ℕ,
      OMA.S_arxiv_2212_03571_c2.mu G * (1 / 10) * θ ^ 2 * N ≤
        n * (OMA.S_arxiv_2212_03571_c2.mu G * (1 + 128 * ((7 : ℕ) : ℝ) / (n - 2)) / 4 -
          (2 - 2 * Real.cos (Real.pi / n))) ∧
      (n : ℝ) - 1 ≤ 5 * Gc + ((7 : ℕ) : ℝ) * N + 2 * θ * n + ((7 : ℕ) : ℝ) ∧
      3 * Gc ≤ G.diam := by
  obtain ⟨hμ, x, hx0, hsum, hL⟩ := OMA.S_arxiv_2212_03571_c2.eigData G (by omega) hG
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμdef
  have heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w := by
    intro w
    have h := congrFun hL w
    rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    linarith
  set R := mkRD G x μ heig hsum with hR
  have hRn : R.n = n := rfl
  have hdeg : ∀ w < R.n, R.deg w = 4 := by
    intro w hw
    rw [mkRD_deg G x μ heig hsum w hw, hreg]; norm_num
  have hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i := by
    intro i hi1 hi2
    set τ := Tuple.sort x
    have hn0 : 0 < n := by omega
    obtain ⟨p⟩ := hG.preconnected (τ ⟨0, hn0⟩) (τ ⟨i, hi2⟩)
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := cross G τ.symm p i (by simp; omega) (by simp)
    have hRab : R.adj (τ.symm a) (τ.symm b) := (mkRD_adj G x μ heig hsum a b).mp hab
    unfold RD.q RD.E
    beta_reduce
    have hσa : ((τ.symm a : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    have hσb : ((τ.symm b : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg (fun v _ => ?_)) hσa)
    · refine le_trans ?_ (single_le_sum (fun v _ => ?_) hσb)
      · rw [if_pos ⟨hRab, ha, hb⟩]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2 := by
    have h := mkRD_sq G x μ heig hsum; rw [← hR] at h; rw [hRn, h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    have hv2 : 0 < x v ^ 2 := by simp only [Pi.zero_apply] at hv; positivity
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨v, mem_univ _, hv2⟩
  obtain ⟨m, b, St, hb0, hbm, hinc, hregb, hA, hB⟩ := R.quarticClass hdeg hconn hn hμ hX
  refine ⟨hA, fun θ hθ => ⟨_, _, (hB θ hθ).1, (hB θ hθ).2, ?_⟩⟩
  convert diam_ge_quartic G hG R (Tuple.sort x).symm (mkRD_adj G x μ heig hsum) hRn hdeg m b hb0
    hbm hinc (fun k => ¬ St k) hregb using 3
  ext k; simp

set_option maxHeartbeats 1000000 in
/-- Stability at degree 4: the `d = 4` case of lane 3's `stab_even`, with the same statement. -/
theorem stab_quartic (d : ℕ) (hd4 : d = 4) (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      G.Connected → G.IsRegularOfDegree d →
      OMA.S_arxiv_2212_03571_c2.mu G ≤
        (1 + δ) * (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) →
      (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ) := by
  subst hd4
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((7 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; norm_num
  set κ : ℝ := 1 / 10 with hκ
  have hκpos : 0 < κ := by rw [hκ]; norm_num
  set θ : ℝ := ε / 8 with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set δ : ℝ := min 1 (κ * θ ^ 2 * 4 * ε / (12 * L)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; apply lt_min one_pos; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ κ * θ ^ 2 * 4 * ε / (12 * L) := min_le_right _ _
  refine ⟨δ, hδpos, ⌈8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε⌉₊ + 5, by omega, ?_⟩
  intro n hn G hG hreg hμup
  have hN := Nat.le_ceil (8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε)
  have hnR : (⌈8 * C / δ + 1024 * L / δ + 4 * (1 + L) / ε⌉₊ : ℝ) + 5 ≤ n := by exact_mod_cast hn
  have hn5 : 5 ≤ n := by omega
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have t1 : 0 ≤ 8 * C / δ := by positivity
  have t2 : 0 ≤ 1024 * L / δ := by positivity
  have t3 : 0 ≤ 4 * (1 + L) / ε := by positivity
  have hCn : C / n ≤ δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * C / δ ≤ n := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hAn : 128 * L / ((n : ℝ) - 2) ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have : 1024 * L / δ ≤ (n : ℝ) - 2 := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hLn : (1 + L) / n ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (1 + L) / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  obtain ⟨hA, hB⟩ := quartic_graph G hn5 hG hreg
  obtain ⟨Nθ, Gc, hB1, hB2, hB3⟩ := hB θ hθpos.le
  rw [← hL] at hA hB1 hB2
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμ
  set lam := 2 - 2 * Real.cos (Real.pi / n) with hlam
  have hlam : 0 < lam := lam_pos (by omega)
  set A := 1 + 128 * L / ((n : ℝ) - 2) with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 128 * L / ((n : ℝ) - 2) := div_nonneg (by positivity) (by linarith)
    linarith
  have hA2 : A ≤ 1 + δ / 8 := by linarith
  have hc : (0 : ℝ) < 4 := by norm_num
  have hμup' : μ ≤ (1 + δ) * (1 + C / n) * (4 * lam) := by
    have : (2 * ((4 : ℕ) : ℝ) - 4) = 4 := by norm_num
    rw [this] at hμup; exact hμup
  have hμlow : 4 * lam / 2 ≤ μ := by
    have h2 : A ≤ 2 := by linarith
    have hpos : 0 ≤ 4 * lam := by positivity
    have hμ0 : 0 ≤ μ := by
      by_contra h; push Not at h
      have : μ * A < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    have : μ * A ≤ μ * 2 := mul_le_mul_of_nonneg_left h2 hμ0
    linarith
  have hCn0 : 0 ≤ C / n := by positivity
  have he := e1_aux δ (C / n) A hδpos hδ1 hCn0 hCn hA1 hA2
  have hup := hup_aux μ A 4 lam δ (C / n) hc hlam (by linarith) hμup' he
  have h1 : μ * κ * θ ^ 2 * Nθ ≤ n * (2 * δ * lam) :=
    le_trans hB1 (mul_le_mul_of_nonneg_left hup (by positivity))
  have h4 : δ * (12 * L) ≤ κ * θ ^ 2 * 4 * ε := by
    rw [le_div_iff₀ (by positivity)] at hδ2; linarith
  have hNθ := hN_aux μ 4 lam κ θ Nθ n δ L ε hc hlam hκpos hθpos (by positivity)
    (by positivity) hLpos hμlow h1 h4
  have hGc : (1 - ε) * (n : ℝ) ≤ 5 * Gc := by
    have h1 : (1 + L) ≤ ε / 4 * n := by
      rw [div_le_iff₀ (by positivity)] at hLn; linarith
    have h2 : 2 * θ * n = ε / 4 * n := by rw [hθ]; ring
    linarith
  have hdiam : (3 : ℝ) * Gc ≤ G.diam := by exact_mod_cast hB3
  have e : (1 - ε) * (3 * (n : ℝ) / (((4 : ℕ) : ℝ) + 1 : ℝ)) = 3 * ((1 - ε) * n) / 5 := by
    norm_num; ring
  rw [e, div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
  linarith

end OMA.P_arxiv_2212_03571_c2
end

-- Part C14g
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

open Classical

/-- Circulant adjacency on `ZMod N`: steps `1, ..., h` in either direction. -/
def cadj (N h : ℕ) (i j : ZMod N) : Prop := ∃ k ∈ Icc 1 h, j = i + k ∨ i = j + k

/-- The end gadget: the circulant with the edge `{0, 1}` removed; `0` and `1` are its ports. -/
def gadj (N h : ℕ) (i j : ZMod N) : Prop :=
  cadj N h i j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)

lemma cast_inj_Icc {N h : ℕ} (hN : 2 * h + 1 ≤ N) {a b : ℕ} (ha : a ≤ h) (hb : b ≤ h)
    (hab : (a : ZMod N) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at hab
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab

lemma cast_ne_zero_of {N s : ℕ} (h1 : 1 ≤ s) (h2 : s < N) : (s : ZMod N) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

lemma cadj_filter {N h : ℕ} [NeZero N] (hN : 2 * h + 1 ≤ N) (i : ZMod N) :
    univ.filter (cadj N h i) =
      (Icc 1 h).image (fun k : ℕ => i + k) ∪ (Icc 1 h).image (fun k : ℕ => i - k) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, cadj, mem_union, mem_image]
  constructor
  · rintro ⟨k, hk, h1 | h1⟩
    · exact Or.inl ⟨k, hk, h1.symm⟩
    · exact Or.inr ⟨k, hk, by rw [h1]; ring⟩
  · rintro (⟨k, hk, h1⟩ | ⟨k, hk, h1⟩)
    · exact ⟨k, hk, Or.inl h1.symm⟩
    · exact ⟨k, hk, Or.inr (by rw [← h1]; ring)⟩

lemma cadj_card {N h : ℕ} [NeZero N] (hN : 2 * h + 1 ≤ N) (i : ZMod N) :
    (univ.filter (cadj N h i)).card = 2 * h := by
  rw [cadj_filter hN, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
  · simp; ring
  · intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    exact cast_inj_Icc hN ha.2 hb.2 (by simpa using hab)
  · intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    exact cast_inj_Icc hN ha.2 hb.2 (by simpa using hab)
  · rw [disjoint_left]
    intro j hj hj'
    simp only [mem_image, mem_Icc] at hj hj'
    obtain ⟨a, ha, rfl⟩ := hj
    obtain ⟨b, hb, hab⟩ := hj'
    have : ((a + b : ℕ) : ZMod N) = 0 := by
      push_cast; linear_combination -hab
    exact cast_ne_zero_of (s := a + b) (by omega) (by omega) this

lemma cadj_zero_one {N h : ℕ} (hh : 1 ≤ h) : cadj N h 0 1 := ⟨1, by simp [hh], Or.inl (by simp)⟩

lemma cadj_symm {N h : ℕ} {i j : ZMod N} (hij : cadj N h i j) : cadj N h j i := by
  obtain ⟨k, hk, h1 | h1⟩ := hij
  · exact ⟨k, hk, Or.inr h1⟩
  · exact ⟨k, hk, Or.inl h1⟩

lemma cadj_irrefl {N h : ℕ} (hN : 2 * h + 1 ≤ N) (i : ZMod N) : ¬ cadj N h i i := by
  rintro ⟨k, hk, h1 | h1⟩ <;>
  · simp only [mem_Icc] at hk
    exact cast_ne_zero_of (N := N) (s := k) hk.1 (by omega) (by linear_combination -h1)

lemma zero_ne_one' {N : ℕ} (hN : 2 ≤ N) : (0 : ZMod N) ≠ 1 := by
  intro h
  have := cast_ne_zero_of (N := N) (s := 1) le_rfl (by omega)
  exact this (by simpa using h.symm)

/-- Degree inside the gadget. -/
lemma gadj_card {N h : ℕ} [NeZero N] (hh : 1 ≤ h) (hN : 2 * h + 1 ≤ N) (i : ZMod N) :
    (univ.filter (gadj N h i)).card + (if i = 0 ∨ i = 1 then 1 else 0) = 2 * h := by
  have h01 := zero_ne_one' (N := N) (by omega)
  by_cases hi0 : i = 0
  · subst hi0
    have : univ.filter (gadj N h 0) = (univ.filter (cadj N h 0)).erase 1 := by
      ext j; simp only [gadj, mem_filter, mem_univ, true_and, mem_erase]
      have := h01; tauto
    rw [this, card_erase_of_mem (by simpa using cadj_zero_one hh), cadj_card hN, if_pos (Or.inl rfl)]
    omega
  by_cases hi1 : i = 1
  · subst hi1
    have : univ.filter (gadj N h 1) = (univ.filter (cadj N h 1)).erase 0 := by
      ext j; simp only [gadj, mem_filter, mem_univ, true_and, mem_erase]
      have := h01; have := Ne.symm h01; tauto
    rw [this, card_erase_of_mem (by simpa using cadj_symm (cadj_zero_one (N := N) hh)),
      cadj_card hN, if_pos (Or.inr rfl)]
    omega
  · have : univ.filter (gadj N h i) = univ.filter (cadj N h i) := by
      ext j; simp only [gadj, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hi0 h'.1, fun h' => hi1 h'.1⟩⟩
    rw [this, cadj_card hN, if_neg (by tauto)]; simp

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14v
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

open Classical

/-- Roles in a copy of `Q_d = K_(d+1)` minus a path on three vertices: the concentrated
terminal `inl ()`, the `d - 2` inner vertices `inr (inl o)`, the split terminals `inr (inr p)`. -/
abbrev Role (d : ℕ) := Unit ⊕ Fin (d - 2) ⊕ Fin 2

/-- Adjacency inside one copy of `Q_d`. -/
def inner {d : ℕ} : Role d → Role d → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl a), .inr (.inl b) => a ≠ b
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | .inr (.inr a), .inr (.inr b) => a ≠ b
  | _, _ => False

/-- Vertices: left gadget, `m` copies of `Q_d`, right gadget. -/
abbrev Vx (NL m d : ℕ) := ZMod NL ⊕ (Fin m × Role d) ⊕ ZMod (d + 1)

/-- The chain: the two split terminals of each copy go to the concentrated terminal of the next;
the left gadget's ports go to the first concentrated terminal, the last copy's split terminals
to the right gadget's ports. -/
def vadj (NL m d : ℕ) : Vx NL m d → Vx NL m d → Prop
  | .inl i, .inl j => gadj NL (d / 2) i j
  | .inl i, .inr (.inl (b, r)) => (i = 0 ∨ i = 1) ∧ b.val = 0 ∧ r = .inl ()
  | .inr (.inl (b, r)), .inl i => (i = 0 ∨ i = 1) ∧ b.val = 0 ∧ r = .inl ()
  | .inr (.inl (b, r)), .inr (.inl (b', r')) =>
      (b = b' ∧ inner r r') ∨ (b'.val = b.val + 1 ∧ (∃ p, r = .inr (.inr p)) ∧ r' = .inl ()) ∨
      (b.val = b'.val + 1 ∧ (∃ p, r' = .inr (.inr p)) ∧ r = .inl ())
  | .inr (.inl (b, r)), .inr (.inr i) =>
      b.val + 1 = m ∧ ∃ p : Fin 2, r = .inr (.inr p) ∧ i = (p.val : ZMod (d + 1))
  | .inr (.inr i), .inr (.inl (b, r)) =>
      b.val + 1 = m ∧ ∃ p : Fin 2, r = .inr (.inr p) ∧ i = (p.val : ZMod (d + 1))
  | .inr (.inr i), .inr (.inr j) => gadj (d + 1) (d / 2) i j
  | _, _ => False

lemma inner_symm {d : ℕ} (r r' : Role d) (h : inner r r') : inner r' r := by
  rcases r with _ | _ | _ <;> rcases r' with _ | _ | _ <;> simp_all [inner, eq_comm]

lemma inner_irrefl {d : ℕ} (r : Role d) : ¬ inner r r := by
  rcases r with _ | _ | _ <;> simp [inner]

lemma vadj_symm (NL m d : ℕ) (v w : Vx NL m d) (h : vadj NL m d v w) : vadj NL m d w v := by
  rcases v with i | ⟨b, r⟩ | i <;> rcases w with j | ⟨b', r'⟩ | j <;> simp only [vadj] at h ⊢ <;>
    first
    | exact h
    | exact ⟨cadj_symm h.1, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩
    | rcases h with ⟨h1, h2⟩ | h | h
      · exact Or.inl ⟨h1.symm, inner_symm _ _ h2⟩
      · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2⟩)
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩)

lemma vadj_irrefl (NL m d : ℕ) (hd : 4 ≤ d) (hNL : d + 1 ≤ NL) (v : Vx NL m d) :
    ¬ vadj NL m d v v := by
  rcases v with i | ⟨b, r⟩ | i <;> simp only [vadj]
  · exact fun h => cadj_irrefl (by omega) i h.1
  · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact inner_irrefl r h
    · omega
    · omega
  · exact fun h => cadj_irrefl (by omega) i h.1

/-- The chain graph. -/
def chainGraph (NL m d : ℕ) (hd : 4 ≤ d) (hNL : d + 1 ≤ NL) : SimpleGraph (Vx NL m d) where
  Adj := vadj NL m d
  symm := ⟨fun v w h => vadj_symm NL m d v w h⟩
  loopless := ⟨fun v h => vadj_irrefl NL m d hd hNL v h⟩

lemma sum_Vx {NL m d : ℕ} [NeZero NL] {M : Type*} [AddCommMonoid M] (g : Vx NL m d → M) :
    ∑ w, g w = ∑ i, g (.inl i) + ∑ b, ∑ r, g (.inr (.inl (b, r))) + ∑ i, g (.inr (.inr i)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

lemma sum_role {d : ℕ} {M : Type*} [AddCommMonoid M] (g : Role d → M) :
    ∑ r, g r = g (.inl ()) + ∑ o, g (.inr (.inl o)) + ∑ p, g (.inr (.inr p)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]

lemma sum_fin_val_eq {m : ℕ} (k : ℕ) :
    ∑ b : Fin m, (if b.val = k then (1 : ℕ) else 0) = if k < m then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = k then (1 : ℕ) else 0), sum_ite_eq']
  simp

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14d
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

open Classical

variable {NL m d : ℕ} [NeZero NL]

lemma card_ports {N : ℕ} [NeZero N] (hN : 2 ≤ N) (P : Prop) [Decidable P] :
    #{x : ZMod N | (x = 0 ∨ x = 1) ∧ P} = if P then 2 else 0 := by
  by_cases hP : P
  · simp only [hP, and_true, if_true]
    have : (univ.filter (fun x : ZMod N => x = 0 ∨ x = 1)) = {0, 1} := by
      ext x; simp
    rw [this, card_pair (zero_ne_one' hN)]
  · simp [hP]

lemma card_ne_fin {k : ℕ} (Q : Prop) [Decidable Q] (a : Fin k) :
    #{y : Fin k | Q ∧ ¬ a = y} = if Q then k - 1 else 0 := by
  by_cases hQ : Q
  · simp only [hQ, true_and, if_true]
    rw [filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · simp [hQ]

lemma card_eq_pt {N : ℕ} [NeZero N] (Q : Prop) [Decidable Q] (c : ZMod N) :
    #{x : ZMod N | Q ∧ x = c} = if Q then 1 else 0 := by
  by_cases hQ : Q
  · simp only [hQ, true_and, if_true]; rw [filter_eq' univ c]; simp
  · simp [hQ]

lemma sum_prev {k : ℕ} (b : Fin k) (c : ℕ) :
    ∑ x : Fin k, (if (b : ℕ) = x + 1 then c else 0) = if 1 ≤ (b : ℕ) then c else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if (b : ℕ) = i + 1 then c else 0)]
  split_ifs with h
  · rw [sum_eq_single ((b : ℕ) - 1)]
    · rw [if_pos (by omega)]
    · intro i _ hi; rw [if_neg (by omega)]
    · intro hi; simp at hi; omega
  · apply sum_eq_zero; intro i _; rw [if_neg (by omega)]

lemma sum_next {k : ℕ} (b : Fin k) (c : ℕ) :
    ∑ x : Fin k, (if (x : ℕ) = b + 1 then c else 0) = if (b : ℕ) + 1 < k then c else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = (b : ℕ) + 1 then c else 0), sum_ite_eq']
  simp

lemma deg_c (b : Fin m) (hd : 4 ≤ d) (hNL : 2 ≤ NL) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inl ()))) w then (1 : ℕ) else 0) = d := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role]
  simp
  rw [card_ports hNL, sum_add_distrib, sum_ite_eq, sum_prev]
  simp only [mem_univ, if_true]
  split_ifs <;> omega

lemma deg_o (b : Fin m) (o : Fin (d - 2)) (hd : 4 ≤ d) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inr (.inl o)))) w then (1 : ℕ) else 0) = d := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role]
  simp
  simp only [sum_add_distrib, card_ne_fin, sum_ite_eq, mem_univ, if_true, Fintype.card_fin]
  omega

lemma deg_s (b : Fin m) (p : Fin 2) (hd : 4 ≤ d) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inr (.inr p)))) w then (1 : ℕ) else 0) = d := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role]
  simp
  simp only [sum_add_distrib, card_ne_fin, sum_ite_eq, mem_univ, if_true, sum_next, card_eq_pt,
    Fintype.card_fin]
  have := b.isLt
  split_ifs <;> omega

lemma gadj_sum {N h : ℕ} [NeZero N] (hh : 1 ≤ h) (hN : 2 * h + 1 ≤ N) (i : ZMod N)
    [∀ j, Decidable (gadj N h i j)] [Decidable (i = 0 ∨ i = 1)] :
    (∑ j, if gadj N h i j then (1 : ℕ) else 0) + (if i = 0 ∨ i = 1 then 1 else 0) = 2 * h := by
  rw [sum_boole, Nat.cast_id]; convert gadj_card hh hN i

lemma card_first {k : ℕ} (hk : 1 ≤ k) (P : Prop) [Decidable P] :
    #{x : Fin k | P ∧ (x : ℕ) = 0} = if P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, if_true]
    rw [card_eq_one]; refine ⟨⟨0, hk⟩, ?_⟩; ext x; simp [Fin.ext_iff]
  · simp [hP]

lemma deg_L (i : ZMod NL) (hd : 4 ≤ d) (hde : Even d) (hNL : d + 1 ≤ NL) (hm : 1 ≤ m) :
    ∑ w, (if vadj NL m d (.inl i) w then (1 : ℕ) else 0) = d := by
  rw [sum_Vx]
  simp only [vadj, sum_role]
  simp
  have h2 : 2 * (d / 2) = d := Nat.two_mul_div_two_of_even hde
  rw [card_first hm]
  have hg := gadj_sum (N := NL) (h := d / 2) (by omega) (by omega) i
  convert hg.trans h2 using 3
  split_ifs <;> first | rfl | exact if_pos ‹_› | exact if_neg ‹_›

lemma deg_R (i : ZMod (d + 1)) (hd : 4 ≤ d) (hde : Even d) (hm : 1 ≤ m) :
    ∑ w, (if vadj NL m d (.inr (.inr i)) w then (1 : ℕ) else 0) = d := by
  rw [sum_Vx]
  simp only [vadj, sum_role]
  simp
  have h2 : 2 * (d / 2) = d := Nat.two_mul_div_two_of_even hde
  have hs : (∑ x : Fin m, #{p : Fin 2 | (x : ℕ) + 1 = m ∧ i = ((p : ℕ) : ZMod (d + 1))}) =
      if i = 0 ∨ i = 1 then 1 else 0 := by
    rw [sum_eq_single ⟨m - 1, by omega⟩]
    · simp only [show m - 1 + 1 = m by omega, true_and]
      rw [card_filter, Fin.sum_univ_two]
      have h01 := zero_ne_one' (N := d + 1) (by omega)
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      by_cases h0 : i = 0
      · subst h0; simp [h01]
      · by_cases h1 : i = 1
        · subst h1; simp [h01.symm]
        · simp [h0, h1]
    · intro b _ hb
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hp; apply hb; ext; simp; omega
    · simp
  rw [hs, add_comm]
  have hg := gadj_sum (N := d + 1) (h := d / 2) (by omega) (by omega) i
  convert hg.trans h2 using 3
  split_ifs <;> first | rfl | exact if_pos ‹_› | exact if_neg ‹_›

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14c
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

open Classical

variable {NL m d : ℕ} [NeZero NL]

lemma degree_eq (hd : 4 ≤ d) (hde : Even d) (hNL : d + 1 ≤ NL) (hm : 1 ≤ m)
    (v : Vx NL m d) : (chainGraph NL m d hd hNL).degree v = d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  rcases v with i | ⟨b, ⟨⟩ | o | p⟩ | i
  · exact deg_L i hd hde hNL hm
  · exact deg_c b hd (by omega)
  · exact deg_o b o hd
  · exact deg_s b p hd
  · exact deg_R i hd hde hm

/-- From the second port, every nonzero gadget vertex is reached by steps of one. -/
lemma gadget_reach {α : Type*} (G : SimpleGraph α) {N h : ℕ} [NeZero N] (hh : 1 ≤ h)
    (hN : 3 ≤ N) (φ : ZMod N → α) (hφ : ∀ i j, gadj N h i j → G.Adj (φ i) (φ j)) (z : α)
    (h1 : G.Reachable z (φ 1)) : ∀ i : ZMod N, i ≠ 0 → G.Reachable z (φ i) := by
  have step : ∀ k : ℕ, k + 1 < N → G.Reachable z (φ (1 + k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using h1
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (hφ _ _ ⟨⟨1, by simp [hh], ?_⟩, ?_, ?_⟩))
      · left; push_cast; ring
      · rintro ⟨h0, -⟩
        have : ((k + 1 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination h0
        exact cast_ne_zero_of (by omega) (by omega) this
      · rintro ⟨ha, hb⟩
        have hk0 : ((k : ℕ) : ZMod N) = 0 := by linear_combination ha
        have hk' : k = 0 := by
          by_contra hne
          exact cast_ne_zero_of (N := N) (s := k) (by omega) (by omega) hk0
        subst hk'
        have : ((2 : ℕ) : ZMod N) = 0 := by push_cast; linear_combination hb
        exact cast_ne_zero_of (by omega) (by omega) this
  intro i hi
  have hv : 1 ≤ i.val := by
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · exact absurd ((ZMod.val_eq_zero i).mp h0) hi
    · exact h0
  have := step (i.val - 1) (by have := ZMod.val_lt i; omega)
  convert this using 2
  rw [Nat.cast_sub hv, Nat.cast_one, ZMod.natCast_zmod_val]; ring

lemma connected (hd : 4 ≤ d) (hNL : d + 1 ≤ NL) (hm : 1 ≤ m) :
    (chainGraph NL m d hd hNL).Connected := by
  set G := chainGraph NL m d hd hNL
  have hh : 1 ≤ d / 2 := by omega
  let z : Vx NL m d := .inr (.inl (⟨0, hm⟩, .inl ()))
  let o0 : Fin (d - 2) := ⟨0, by omega⟩
  -- blocks
  have hblk : ∀ k (hk : k < m), G.Reachable z (.inr (.inl (⟨k, hk⟩, .inl ()))) := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have a1 : G.Adj (.inr (.inl (⟨k, by omega⟩, .inl ()))) (.inr (.inl (⟨k, by omega⟩, .inr (.inl o0)))) :=
        Or.inl ⟨rfl, trivial⟩
      have a2 : G.Adj (.inr (.inl (⟨k, by omega⟩, .inr (.inl o0)))) (.inr (.inl (⟨k, by omega⟩, .inr (.inr 0)))) :=
        Or.inl ⟨rfl, trivial⟩
      have a3 : G.Adj (.inr (.inl (⟨k, by omega⟩, .inr (.inr 0)))) (.inr (.inl (⟨k + 1, hk⟩, .inl ()))) :=
        Or.inr (Or.inl ⟨rfl, ⟨0, rfl⟩, rfl⟩)
      exact (ih (by omega)).trans (a1.reachable.trans (a2.reachable.trans a3.reachable))
  have hrole : ∀ (b : Fin m) (r : Role d), G.Reachable z (.inr (.inl (b, r))) := by
    intro b r
    have hc := hblk b.val b.isLt
    have a1 : G.Adj (.inr (.inl (b, .inl ()))) (.inr (.inl (b, .inr (.inl o0)))) := Or.inl ⟨rfl, trivial⟩
    rcases r with ⟨⟩ | o | p
    · exact hc
    · exact hc.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, trivial⟩))
    · exact hc.trans (a1.reachable.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, trivial⟩)))
  have hL : ∀ i : ZMod NL, G.Reachable z (.inl i) := by
    have p0 : G.Reachable z (.inl 0) :=
      (SimpleGraph.Adj.reachable (G := G) (u := .inl 0) (v := z) ⟨Or.inl rfl, rfl, rfl⟩).symm
    have p1 : G.Reachable z (.inl 1) :=
      (SimpleGraph.Adj.reachable (G := G) (u := .inl 1) (v := z) ⟨Or.inr rfl, rfl, rfl⟩).symm
    intro i
    by_cases hi : i = 0
    · rw [hi]; exact p0
    · exact gadget_reach G hh (by omega) (fun i => .inl i) (fun i j h => h) z p1 i hi
  have hR : ∀ i : ZMod (d + 1), G.Reachable z (.inr (.inr i)) := by
    have hl := hrole ⟨m - 1, by omega⟩ (.inr (.inr 0))
    have hl1 := hrole ⟨m - 1, by omega⟩ (.inr (.inr 1))
    have p0 : G.Reachable z (.inr (.inr 0)) := hl.trans (SimpleGraph.Adj.reachable
      (G := G) (u := .inr (.inl (⟨m - 1, by omega⟩, .inr (.inr 0)))) (v := .inr (.inr 0))
      ⟨by simp; omega, 0, rfl, by simp⟩)
    have p1 : G.Reachable z (.inr (.inr 1)) := hl1.trans (SimpleGraph.Adj.reachable
      (G := G) (u := .inr (.inl (⟨m - 1, by omega⟩, .inr (.inr 1)))) (v := .inr (.inr 1))
      ⟨by simp; omega, 1, rfl, by simp⟩)
    intro i
    by_cases hi : i = 0
    · rw [hi]; exact p0
    · exact gadget_reach G hh (by omega) (fun i => .inr (.inr i)) (fun i j h => h) z p1 i hi
  refine ⟨fun u v => ?_⟩
  have hu : ∀ w, G.Reachable z w := by
    rintro (i | ⟨b, r⟩ | i)
    · exact hL i
    · exact hrole b r
    · exact hR i
  exact (hu u).symm.trans (hu v)

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14e
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

open Classical

variable {NL m d : ℕ} [NeZero NL]

/-- Increment per unit inside block `b`. -/
noncomputable def dl (d : ℕ) (u : ℕ → ℝ) (b : ℕ) : ℝ := (u (b + 1) - u b) / (d + 1)

/-- The test vector: constant on the gadgets, the electrical potential inside each copy. -/
noncomputable def fv (NL m d : ℕ) (u : ℕ → ℝ) : Vx NL m d → ℝ
  | .inl _ => u 0
  | .inr (.inl (b, .inl _)) => u b
  | .inr (.inl (b, .inr (.inl _))) => u b + 2 * dl d u b
  | .inr (.inl (b, .inr (.inr _))) => u b + 3 * dl d u b
  | .inr (.inr _) => u m

lemma rsum_prev {k : ℕ} (b : Fin k) (g : ℕ → ℝ) :
    ∑ x : Fin k, (if (b : ℕ) = x + 1 then g x else 0) = if 1 ≤ (b : ℕ) then g (b - 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if (b : ℕ) = i + 1 then g i else 0)]
  split_ifs with h
  · rw [sum_eq_single ((b : ℕ) - 1)]
    · rw [if_pos (by omega)]
    · intro i _ hi; rw [if_neg (by omega)]
    · intro hi; simp at hi; omega
  · apply sum_eq_zero; intro i _; rw [if_neg (by omega)]

lemma rsum_next {k : ℕ} (b : Fin k) (g : ℕ → ℝ) :
    ∑ x : Fin k, (if (x : ℕ) = b + 1 then g x else 0) =
      if (b : ℕ) + 1 < k then g (b + 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = (b : ℕ) + 1 then g i else 0), sum_ite_eq']
  simp

lemma rsum_last {k : ℕ} (hk : 1 ≤ k) (P : Prop) [Decidable P] (g : ℕ → ℝ) :
    ∑ x : Fin k, (if (x : ℕ) + 1 = k ∧ P then g x else 0) = if P then g (k - 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 = k ∧ P then g i else 0)]
  rw [sum_eq_single (k - 1)]
  · by_cases hP : P <;> simp [hP] <;> omega
  · intro i _ hi; rw [if_neg (by omega)]
  · intro hi; simp at hi; omega

lemma rsum_ports {N : ℕ} [NeZero N] (hN : 2 ≤ N) (P : Prop) [Decidable P] (c : ℝ) :
    ∑ x : ZMod N, (if (x = 0 ∨ x = 1) ∧ P then c else 0) = if P then 2 * c else 0 := by
  by_cases hP : P
  · simp only [hP, and_true, if_true]
    rw [← sum_filter]
    have : (univ.filter (fun x : ZMod N => x = 0 ∨ x = 1)) = {0, 1} := by ext x; simp
    rw [this, sum_pair (zero_ne_one' hN)]; ring
  · simp [hP]

lemma rsum_pt {N : ℕ} [NeZero N] (Q : Prop) [Decidable Q] (a : ZMod N) (c : ℝ) :
    ∑ x : ZMod N, (if Q ∧ x = a then c else 0) = if Q then c else 0 := by
  by_cases hQ : Q <;> simp [hQ]

lemma en_c (u : ℕ → ℝ) (b : Fin m) (hd : 4 ≤ d) (hNL : 2 ≤ NL) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inl ()))) w then
      (fv NL m d u (.inr (.inl (b, .inl ()))) - fv NL m d u w) ^ 2 else 0) =
      ((d - 2 : ℕ) : ℝ) * (2 * dl d u b) ^ 2 +
        if 1 ≤ (b : ℕ) then 2 * (u b - (u (b - 1) + 3 * dl d u (b - 1))) ^ 2 else 0 := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role, fv]
  simp only [reduceCtorEq, and_false, if_false, sum_const_zero, add_zero, false_and, or_false,
    and_true, true_and, Sum.inr.injEq, Sum.inl.injEq, exists_false, false_or]
  simp
  rw [rsum_ports hNL, sum_add_distrib, sum_ite_eq,
    rsum_prev b (fun x : ℕ => 2 * (u b - (u x + 3 * dl d u x)) ^ 2)]
  simp only [mem_univ, if_true]
  have h0 : (if (b : ℕ) = 0 then 2 * (u b - u 0) ^ 2 else 0) = 0 := by
    split_ifs with h
    · rw [h]; ring
    · rfl
  rw [h0]; split_ifs <;> ring

lemma en_o (u : ℕ → ℝ) (b : Fin m) (o : Fin (d - 2)) (hd : 4 ≤ d) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inr (.inl o)))) w then
      (fv NL m d u (.inr (.inl (b, .inr (.inl o)))) - fv NL m d u w) ^ 2 else 0) =
      (2 * dl d u b) ^ 2 + 2 * (dl d u b) ^ 2 := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role, fv]
  simp
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq]
  have h0 : ∑ x : Fin m, ∑ x_1 : Fin (d - 2), (if b = x ∧ ¬o = x_1 then
      (u b + 2 * dl d u b - (u x + 2 * dl d u x)) ^ 2 else 0) = 0 := by
    apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
    split_ifs with h
    · rw [h.1]; ring
    · rfl
  rw [h0]; simp only [mem_univ, if_true]; ring

lemma en_s (u : ℕ → ℝ) (b : Fin m) (p : Fin 2) (hd : 4 ≤ d) :
    ∑ w, (if vadj NL m d (.inr (.inl (b, .inr (.inr p)))) w then
      (fv NL m d u (.inr (.inl (b, .inr (.inr p)))) - fv NL m d u w) ^ 2 else 0) =
      (if (b : ℕ) + 1 < m then (u b + 3 * dl d u b - u (b + 1)) ^ 2 else 0) +
        ((d - 2 : ℕ) : ℝ) * (dl d u b) ^ 2 +
        if (b : ℕ) + 1 = m then (u b + 3 * dl d u b - u m) ^ 2 else 0 := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role, fv]
  simp
  simp only [sum_add_distrib]
  rw [rsum_next b (fun x : ℕ => (u b + 3 * dl d u b - u x) ^ 2), sum_ite_eq, rsum_pt]
  have h0 : ∀ q : Fin 2, ∑ x : Fin m, (if b = x ∧ ¬p = q then
      (u b + 3 * dl d u b - (u x + 3 * dl d u x)) ^ 2 else 0) = 0 := by
    intro q
    apply sum_eq_zero; intro x _
    split_ifs with h
    · rw [h.1]; ring
    · rfl
  rw [h0, h0]; simp only [mem_univ, if_true]
  split_ifs <;> ring

lemma en_R (u : ℕ → ℝ) (i : ZMod (d + 1)) (hd : 4 ≤ d) (hm : 1 ≤ m) :
    ∑ w, (if vadj NL m d (.inr (.inr i)) w then
      (fv NL m d u (.inr (.inr i)) - fv NL m d u w) ^ 2 else 0) =
      if i = 0 ∨ i = 1 then (u m - (u (m - 1) + 3 * dl d u (m - 1))) ^ 2 else 0 := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role, fv]
  simp
  rw [sum_add_distrib, rsum_last hm (i = 0) (fun x : ℕ => (u m - (u x + 3 * dl d u x)) ^ 2),
    rsum_last hm (i = 1) (fun x : ℕ => (u m - (u x + 3 * dl d u x)) ^ 2)]
  have h01 := zero_ne_one' (N := d + 1) (by omega)
  by_cases h0 : i = 0
  · subst h0; simp [h01]
  · by_cases h1 : i = 1
    · subst h1; simp [h01.symm]
    · simp [h0, h1]

lemma en_L (u : ℕ → ℝ) (i : ZMod NL) (hd : 4 ≤ d) :
    ∑ w, (if vadj NL m d (.inl i) w then
      (fv NL m d u (.inl i) - fv NL m d u w) ^ 2 else 0) = 0 := by
  rw [sum_Vx]
  simp only [vadj, inner, sum_role, fv]
  simp
  apply sum_eq_zero; intro x _
  split_ifs with h
  · rw [h.2]; simp
  · rfl

lemma range_shift (m : ℕ) (hm : 1 ≤ m) (g : ℕ → ℝ) :
    ∑ b ∈ range m, (if 1 ≤ b then g (b - 1) else 0) + g (m - 1) = ∑ b ∈ range m, g b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ]
  simp

/-- The Laplacian energy of the test vector (ordered pairs). -/
lemma energy (u : ℕ → ℝ) (hd : 4 ≤ d) (hNL : 2 ≤ NL) (hm : 1 ≤ m) :
    ∑ v, ∑ w, (if vadj NL m d v w then (fv NL m d u v - fv NL m d u w) ^ 2 else 0) =
      4 * ((d : ℝ) - 2) * (d + 1) * ∑ b ∈ range m, (dl d u b) ^ 2 := by
  have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hu : ∀ b, u (b + 1) = u b + (d + 1) * dl d u b := by
    intro b; simp only [dl]; field_simp; ring
  rw [sum_Vx]
  simp only [en_L u _ hd, sum_const_zero, zero_add, sum_role, en_c u _ hd hNL, en_o u _ _ hd,
    en_s u _ _ hd, en_R u _ hd hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hR : ∑ i : ZMod (d + 1), (if i = 0 ∨ i = 1 then
      (u m - (u (m - 1) + 3 * dl d u (m - 1))) ^ 2 else 0) =
      2 * (((d : ℝ) - 2) ^ 2 * dl d u (m - 1) ^ 2) := by
    rw [← sum_filter]
    have : (univ.filter (fun x : ZMod (d + 1) => x = 0 ∨ x = 1)) = {0, 1} := by ext x; simp
    rw [this, sum_pair (zero_ne_one' (by omega))]
    have := hu (m - 1); rw [show m - 1 + 1 = m by omega] at this
    rw [this]; ring
  rw [hR]
  rw [Fin.sum_univ_eq_sum_range (fun b => ((d - 2 : ℕ) : ℝ) * (2 * dl d u b) ^ 2 +
      (if 1 ≤ b then 2 * (u b - (u (b - 1) + 3 * dl d u (b - 1))) ^ 2 else 0) +
      ((d - 2 : ℕ) : ℝ) * ((2 * dl d u b) ^ 2 + 2 * dl d u b ^ 2) +
      2 * ((if b + 1 < m then (u b + 3 * dl d u b - u (b + 1)) ^ 2 else 0) +
        ((d - 2 : ℕ) : ℝ) * dl d u b ^ 2 + if b + 1 = m then (u b + 3 * dl d u b - u m) ^ 2 else 0))]
  have key : ∀ b ∈ range m, ((d - 2 : ℕ) : ℝ) * (2 * dl d u b) ^ 2 +
      (if 1 ≤ b then 2 * (u b - (u (b - 1) + 3 * dl d u (b - 1))) ^ 2 else 0) +
      ((d - 2 : ℕ) : ℝ) * ((2 * dl d u b) ^ 2 + 2 * dl d u b ^ 2) +
      2 * ((if b + 1 < m then (u b + 3 * dl d u b - u (b + 1)) ^ 2 else 0) +
        ((d - 2 : ℕ) : ℝ) * dl d u b ^ 2 + if b + 1 = m then (u b + 3 * dl d u b - u m) ^ 2 else 0) =
      (12 * ((d : ℝ) - 2) + 2 * ((d : ℝ) - 2) ^ 2) * dl d u b ^ 2 +
        (if 1 ≤ b then 2 * ((d : ℝ) - 2) ^ 2 * dl d u (b - 1) ^ 2 else 0) := by
    intro b hb
    rw [mem_range] at hb
    rw [hc]
    have e1 : (if 1 ≤ b then 2 * (u b - (u (b - 1) + 3 * dl d u (b - 1))) ^ 2 else 0) =
        (if 1 ≤ b then 2 * ((d : ℝ) - 2) ^ 2 * dl d u (b - 1) ^ 2 else 0) := by
      split_ifs with h
      · have := hu (b - 1); rw [show b - 1 + 1 = b by omega] at this; rw [this]; ring
      · rfl
    have e2 : (if b + 1 < m then (u b + 3 * dl d u b - u (b + 1)) ^ 2 else 0) +
        (if b + 1 = m then (u b + 3 * dl d u b - u m) ^ 2 else 0) =
        ((d : ℝ) - 2) ^ 2 * dl d u b ^ 2 := by
      split_ifs with h1 h2 h2
      · omega
      · rw [hu]; ring
      · rw [← h2, hu]; ring
      · omega
    rw [e1]; linear_combination 2 * e2
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum]
  have hs := range_shift m hm (fun b => 2 * ((d : ℝ) - 2) ^ 2 * dl d u b ^ 2)
  have hs' : ∑ b ∈ range m, (if 1 ≤ b then 2 * ((d : ℝ) - 2) ^ 2 * dl d u (b - 1) ^ 2 else 0) =
      2 * ((d : ℝ) - 2) ^ 2 * ∑ b ∈ range m, dl d u b ^ 2 -
        2 * (((d : ℝ) - 2) ^ 2 * dl d u (m - 1) ^ 2) := by
    rw [mul_sum]; linarith
  rw [hs']; ring

/-- Sum of the test vector. -/
lemma total (u : ℕ → ℝ) :
    ∑ v, fv NL m d u v = NL * u 0 +
      ∑ b ∈ range m, (u b + ((d - 2 : ℕ) : ℝ) * (u b + 2 * dl d u b) + 2 * (u b + 3 * dl d u b)) +
      (d + 1) * u m := by
  rw [sum_Vx]
  simp only [fv, sum_role, sum_const, card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_unique, one_smul, Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun b => u b + ((d - 2 : ℕ) : ℝ) * (u b + 2 * dl d u b) +
    2 * (u b + 3 * dl d u b))]
  push_cast; ring

/-- Squared norm of the test vector. -/
lemma mass (u : ℕ → ℝ) :
    ∑ v, fv NL m d u v ^ 2 = NL * u 0 ^ 2 +
      ∑ b ∈ range m, (u b ^ 2 + ((d - 2 : ℕ) : ℝ) * (u b + 2 * dl d u b) ^ 2 +
        2 * (u b + 3 * dl d u b) ^ 2) + (d + 1) * u m ^ 2 := by
  rw [sum_Vx]
  simp only [fv, sum_role, sum_const, card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_unique, one_smul, Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun b => u b ^ 2 + ((d - 2 : ℕ) : ℝ) * (u b + 2 * dl d u b) ^ 2 +
    2 * (u b + 3 * dl d u b) ^ 2)]
  push_cast; ring

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14a
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2.Chain

/-- Summation by parts for a sequence with `u (b+1) + u (b-1) = 2 c u b`. -/
lemma sbp (u : ℕ → ℝ) (c : ℝ) (hrec : ∀ b, 1 ≤ b → u (b + 1) + u (b - 1) = 2 * c * u b) :
    ∀ m, 1 ≤ m → ∑ b ∈ range m, (u (b + 1) - u b) ^ 2 =
      (2 - 2 * c) * ∑ b ∈ Ico 1 m, u b ^ 2 + u 0 * (u 0 - u 1) + u m * (u m - u (m - 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp; ring
  | succ k hk ih =>
    rw [sum_range_succ, ih, sum_Ico_succ_top hk]
    have := hrec k hk
    simp only [Nat.add_sub_cancel]
    linear_combination (-u k) * this

lemma cosseq (m : ℕ) (hm : 2 ≤ m) :
    let u : ℕ → ℝ := fun b => Real.cos (Real.pi * b / m)
    u 0 = 1 ∧ u m = -1 ∧ u 1 = Real.cos (Real.pi / m) ∧ u (m - 1) = - Real.cos (Real.pi / m) ∧
    (∀ b, 1 ≤ b → u (b + 1) + u (b - 1) = 2 * Real.cos (Real.pi / m) * u b) ∧
    ∑ b ∈ range m, u b = 1 ∧
    ∑ b ∈ range m, (u (b + 1) - u b) ^ 2 =
      (2 - 2 * Real.cos (Real.pi / m)) * ∑ b ∈ range m, u b ^ 2 := by
  intro u
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h0 : u 0 = 1 := by simp [u]
  have hmm : u m = -1 := by simp only [u]; rw [mul_div_assoc, div_self hm0, mul_one, Real.cos_pi]
  have h1 : u 1 = Real.cos (Real.pi / m) := by simp [u]
  have hm1 : u (m - 1) = - Real.cos (Real.pi / m) := by
    simp only [u]; rw [Nat.cast_sub (by omega)]
    rw [show Real.pi * ((m : ℝ) - (1 : ℕ)) / m = Real.pi - Real.pi / m by field_simp; ring,
      Real.cos_pi_sub]
  have hrec : ∀ b, 1 ≤ b → u (b + 1) + u (b - 1) = 2 * Real.cos (Real.pi / m) * u b := by
    intro b hb
    simp only [u]
    rw [Nat.cast_sub hb]
    have e1 : Real.pi * ((b + 1 : ℕ) : ℝ) / m = Real.pi * b / m + Real.pi / m := by push_cast; ring
    have e2 : Real.pi * ((b : ℝ) - (1 : ℕ)) / m = Real.pi * b / m - Real.pi / m := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
  refine ⟨h0, hmm, h1, hm1, hrec, ?_, ?_⟩
  · have hrefl := sum_range_reflect u (m + 1)
    have hneg : ∀ j ∈ range (m + 1), u (m + 1 - 1 - j) = - u j := by
      intro j hj
      rw [mem_range] at hj
      simp only [u]
      rw [show m + 1 - 1 - j = m - j by omega, Nat.cast_sub (by omega)]
      rw [show Real.pi * ((m : ℝ) - j) / m = Real.pi - Real.pi * j / m by field_simp,
        Real.cos_pi_sub]
    rw [sum_congr rfl hneg, sum_neg_distrib] at hrefl
    have hz : ∑ j ∈ range (m + 1), u j = 0 := by linarith
    rw [sum_range_succ, hmm] at hz; linarith
  · rw [sbp u _ hrec m (by omega), h0, h1, hmm, hm1, sum_range_eq_add_Ico _ (by omega : 0 < m), h0]
    ring

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14f
section
namespace OMA.P_arxiv_2212_03571_c2.Chain

set_option maxHeartbeats 1000000 in
/-- The final comparison, free of graphs: `lm = 2 - 2 cos (π / m)`, `ln = 2 - 2 cos (π / n)`,
`p = π ^ 2`, `K = d + 1`, `K m` within `3 K` of `n`. -/
lemma final_ineq (K n m p mu lm ln : ℝ) (hK : 5 ≤ K) (hn : 300 * K ^ 2 ≤ n) (hp0 : 0 < p)
    (hp : p ≤ 10) (hX1 : n - 3 * K ≤ K * m) (hX2 : K * m ≤ n) (hlm0 : 0 ≤ lm)
    (hlm : lm * m ^ 2 ≤ p) (hln : p * (n ^ 2 - 2) ≤ ln * n ^ 4) (hmu : 0 < mu)
    (hrel : mu * (K * (K * n - 2 * lm * n - 4 * K ^ 2)) ≤ (2 * K - 6) * lm * n) :
    mu * n ≤ (n + 24 * K) * ((2 * K - 6) * ln) := by
  have hK0 : 0 < K := by linarith
  have hKn : 300 * K * K ≤ n := by nlinarith
  have hn0 : 0 < n := by nlinarith
  have hn1 : 1500 * K ≤ n := by nlinarith
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith
  have h2Km : n ≤ 2 * (K * m) := by linarith
  -- lm * n is small
  have hlmn2 : lm * n ^ 2 ≤ 40 * K ^ 2 := by
    have : lm * n ^ 2 ≤ lm * (2 * (K * m)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hlm0; nlinarith
    nlinarith
  have hlmn : lm * n ≤ 1 := by
    by_contra h; push Not at h
    have : n < lm * n * n := by nlinarith
    nlinarith
  set Q := K * n - 2 * lm * n - 4 * K ^ 2 with hQ
  have hQpos : K * n / 2 ≤ Q := by nlinarith
  have hQ0 : 0 < Q := by nlinarith
  -- K Q m^2 ≥ n (n^2 - 10 K n)
  have hKQm : n * (n ^ 2 - 10 * K * n) ≤ K * Q * m ^ 2 := by
    have e : K * Q * m ^ 2 = (K * m) ^ 2 * n - 2 * K * n * (lm * m ^ 2) - 4 * K * (K * m) ^ 2 := by
      rw [hQ]; ring
    have h1 : (n - 3 * K) ^ 2 ≤ (K * m) ^ 2 := by
      apply pow_le_pow_left₀ (by nlinarith) hX1
    have h2 : (K * m) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by nlinarith) hX2 2
    have h3 : 2 * K * n * (lm * m ^ 2) ≤ 20 * K * n := by
      have : lm * m ^ 2 ≤ 10 := by linarith
      nlinarith
    rw [e]; nlinarith
  -- the core: lm n^2 ≤ (n + 24 K) ln K Q
  have hcore : lm * n ^ 2 ≤ (n + 24 * K) * ln * (K * Q) := by
    have q2 : 0 ≤ n ^ 2 - 2 := by nlinarith
    have hln0 : 0 ≤ ln := by
      by_contra h; push Not at h
      have : ln * n ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      linarith [mul_nonneg hp0.le q2]
    have hpoly : n ^ 4 ≤ (n + 24 * K) * (n - 10 * K) * (n ^ 2 - 2) := by
      have q1 : n ^ 2 + 13 * K * n ≤ (n + 24 * K) * (n - 10 * K) := by
        have := mul_le_mul_of_nonneg_left hn1 hK0.le
        have e : (n + 24 * K) * (n - 10 * K) = n ^ 2 + 14 * K * n - 240 * K ^ 2 := by ring
        rw [e]; nlinarith
      have r1 : 26 * K ≤ 13 * K * n - 2 := by nlinarith
      have r2 : n ≤ n ^ 2 := by nlinarith
      have r3 : n * (26 * K) ≤ n ^ 2 * (13 * K * n - 2) :=
        mul_le_mul r2 r1 (by positivity) (by positivity)
      have q3 : n ^ 4 ≤ (n ^ 2 + 13 * K * n) * (n ^ 2 - 2) := by
        have e : (n ^ 2 + 13 * K * n) * (n ^ 2 - 2) = n ^ 4 + (n ^ 2 * (13 * K * n - 2) - n * (26 * K)) := by
          ring
        rw [e]; linarith
      exact q3.trans (mul_le_mul_of_nonneg_right q1 q2)
    -- multiply out by m^2 n^4 / p
    have hmn : 0 < m ^ 2 * n ^ 4 := by positivity
    have lhs : lm * n ^ 2 * (m ^ 2 * n ^ 4) ≤ p * n ^ 6 := by
      calc lm * n ^ 2 * (m ^ 2 * n ^ 4) = (lm * m ^ 2) * n ^ 6 := by ring
        _ ≤ p * n ^ 6 := mul_le_mul_of_nonneg_right hlm (by positivity)
    have rhs : p * n ^ 6 ≤ (n + 24 * K) * ln * (K * Q) * (m ^ 2 * n ^ 4) := by
      have a1 : p * n ^ 6 ≤ p * ((n + 24 * K) * (n ^ 2 - 2) * (n * (n ^ 2 - 10 * K * n))) := by
        apply mul_le_mul_of_nonneg_left _ hp0.le
        have : (n + 24 * K) * (n ^ 2 - 2) * (n * (n ^ 2 - 10 * K * n)) =
            n ^ 2 * ((n + 24 * K) * (n - 10 * K) * (n ^ 2 - 2)) := by ring
        rw [this]
        calc n ^ 6 = n ^ 2 * n ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (sq_nonneg n)
      have a2 : (n + 24 * K) * (n ^ 2 - 2) * (n * (n ^ 2 - 10 * K * n)) ≤
          (n + 24 * K) * (n ^ 2 - 2) * (K * Q * m ^ 2) := by
        exact mul_le_mul_of_nonneg_left hKQm (mul_nonneg (by linarith) q2)
      have a3 : p * ((n + 24 * K) * (n ^ 2 - 2) * (K * Q * m ^ 2)) ≤
          (n + 24 * K) * (ln * n ^ 4) * (K * Q * m ^ 2) := by
        have hAC : 0 ≤ (n + 24 * K) * (K * Q * m ^ 2) := by positivity
        calc p * ((n + 24 * K) * (n ^ 2 - 2) * (K * Q * m ^ 2))
            = (p * (n ^ 2 - 2)) * ((n + 24 * K) * (K * Q * m ^ 2)) := by ring
          _ ≤ (ln * n ^ 4) * ((n + 24 * K) * (K * Q * m ^ 2)) := mul_le_mul_of_nonneg_right hln hAC
          _ = (n + 24 * K) * (ln * n ^ 4) * (K * Q * m ^ 2) := by ring
      calc p * n ^ 6 ≤ p * ((n + 24 * K) * (n ^ 2 - 2) * (K * Q * m ^ 2)) :=
            a1.trans (mul_le_mul_of_nonneg_left a2 hp0.le)
        _ ≤ (n + 24 * K) * (ln * n ^ 4) * (K * Q * m ^ 2) := a3
        _ = (n + 24 * K) * ln * (K * Q) * (m ^ 2 * n ^ 4) := by ring
    exact le_of_mul_le_mul_right (lhs.trans rhs) hmn
  -- conclude
  have hKQ : 0 < K * Q := by positivity
  have h6 : 0 ≤ 2 * K - 6 := by linarith
  have : mu * n * (K * Q) ≤ (n + 24 * K) * ((2 * K - 6) * ln) * (K * Q) := by
    have h1 : mu * n * (K * Q) = n * (mu * (K * Q)) := by ring
    rw [h1]
    calc n * (mu * (K * Q)) ≤ n * ((2 * K - 6) * lm * n) :=
          mul_le_mul_of_nonneg_left hrel hn0.le
      _ = (2 * K - 6) * (lm * n ^ 2) := by ring
      _ ≤ (2 * K - 6) * ((n + 24 * K) * ln * (K * Q)) := mul_le_mul_of_nonneg_left hcore h6
      _ = (n + 24 * K) * ((2 * K - 6) * ln) * (K * Q) := by ring
  exact le_of_mul_le_mul_right this hKQ

end OMA.P_arxiv_2212_03571_c2.Chain
end

-- Part C14m
section
open Finset

namespace OMA.S_arxiv_2212_03571_c2

open Classical
open OMA.P_arxiv_2212_03571_c2.Chain

set_option maxHeartbeats 4000000 in
/-- Explicit even regular chains reach the minimum algebraic connectivity `2 (d - 2) λ(P_n)`
up to a factor `1 + O(1/n)`: copies of `K_(d+1)` minus a path on three vertices, the two split
terminals of each copy joined to the concentrated terminal of the next, closed by two circulant
end gadgets (Zhu, arXiv 2609.06818v2, Section 3.7). -/
theorem chain_evenreg (d : ℕ) (hd : 4 ≤ d) (hev : Even d) : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n →
    ∃ G : SimpleGraph (Fin n), G ∈ family d true n ∧
      mu G ≤ (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) := by
  refine ⟨24 * ((d : ℝ) + 1), by positivity, 300 * (d + 1) ^ 2, ?_⟩
  intro n hn
  set K := d + 1 with hK
  have hK5 : 5 ≤ K := by omega
  have hnK : 300 * K ≤ n := by nlinarith
  set NL := K + n % K with hNL
  set m := n / K - 2 with hm
  have hmod := Nat.mod_lt n (show 0 < K by omega)
  have hdiv := Nat.div_add_mod n K
  have hq : 300 ≤ n / K := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hn_eq : n = NL + m * K + K := by
    rw [hNL, hm]
    have : n / K = (n / K - 2) + 2 := by omega
    nlinarith
  haveI : NeZero NL := ⟨by omega⟩
  have hNLd : d + 1 ≤ NL := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  set H := chainGraph NL m d hd hNLd with hH
  have hcard : Fintype.card (Vx NL m d) = n := by
    simp only [Vx, Role, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin,
      Fintype.card_unit]
    rw [hn_eq]
    have : 1 + (d - 2 + 2) = K := by omega
    rw [this]; ring
  set e : Vx NL m d ≃ Fin n := Fintype.equivFinOfCardEq hcard with he
  set G : SimpleGraph (Fin n) := H.comap e.symm with hG
  have iso : G ≃g H := SimpleGraph.Iso.comap e.symm H
  have hHc : H.Connected := connected hd hNLd hm1
  have hGc : G.Connected := iso.connected_iff.mpr hHc
  have hreg : G.IsRegularOfDegree d := by
    intro v
    rw [← iso.degree_eq v]
    exact degree_eq hd hev hNLd hm1 _
  have hn2 : 2 ≤ n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨G, ⟨hGc, hreg.minDegree_eq, fun _ => hreg⟩, ?_⟩
  -- the test vector
  set u : ℕ → ℝ := fun b => Real.cos (Real.pi * b / m) with hu
  obtain ⟨hu0, hum, hu1, hum1, hrec, hsum, hE⟩ : u 0 = 1 ∧ u m = -1 ∧
      u 1 = Real.cos (Real.pi / m) ∧ u (m - 1) = - Real.cos (Real.pi / m) ∧
      (∀ b, 1 ≤ b → u (b + 1) + u (b - 1) = 2 * Real.cos (Real.pi / m) * u b) ∧
      ∑ b ∈ range m, u b = 1 ∧
      ∑ b ∈ range m, (u (b + 1) - u b) ^ 2 =
        (2 - 2 * Real.cos (Real.pi / m)) * ∑ b ∈ range m, u b ^ 2 := cosseq m hm2
  set f := fv NL m d u with hf
  set S := ∑ v, f v with hS
  set M := ∑ v, f v ^ 2 with hM
  set x : Fin n → ℝ := fun i => f (e.symm i) - S / n with hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : ∑ i, x i = 0 := by
    simp only [hx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Equiv.sum_comp e.symm f]; field_simp; ring
  have hx2 : ∑ i, x i ^ 2 = M - S ^ 2 / n := by
    have : ∀ i, x i ^ 2 = f (e.symm i) ^ 2 - 2 * (S / n) * f (e.symm i) + (S / n) ^ 2 := by
      intro i; simp only [hx]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Equiv.sum_comp e.symm (fun v => f v ^ 2), Equiv.sum_comp e.symm f]
    field_simp; ring
  have hen : (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) =
      4 * ((d : ℝ) - 2) * (d + 1) * ∑ b ∈ range m, (dl d u b) ^ 2 := by
    have : ∀ i j, (if G.Adj i j then (x i - x j) ^ 2 else 0) =
        (fun v w => if vadj NL m d v w then (f v - f w) ^ 2 else 0) (e.symm i) (e.symm j) := by
      intro i j
      simp only [hx]
      have hadj : G.Adj i j ↔ vadj NL m d (e.symm i) (e.symm j) := Iff.rfl
      by_cases h : G.Adj i j
      · rw [if_pos h, if_pos (hadj.mp h)]; ring
      · rw [if_neg h, if_neg (fun h' => h (hadj.mpr h'))]
    simp only [this]
    rw [Equiv.sum_comp e.symm (fun v => ∑ j, (fun v w => if vadj NL m d v w then
      (f v - f w) ^ 2 else 0) v (e.symm j))]
    simp only [Equiv.sum_comp e.symm (fun w => _)]
    have := energy (NL := NL) (m := m) (d := d) u hd (by omega) hm1
    convert this using 3
    rw [Equiv.sum_comp e.symm (fun w => if vadj NL m d _ w then (f _ - f w) ^ 2 else 0)]
  have hray0 := rayleigh G hn2 hGc x hx0
  have hray : mu G * (M - S ^ 2 / n) ≤
      (4 * ((d : ℝ) - 2) * (d + 1) * ∑ b ∈ range m, (dl d u b) ^ 2) / 2 := by
    rw [← hx2]; convert hray0 using 2; exact hen.symm
  have hmu : 0 < mu G := (spectralData G hn2 hGc).1.1
  have hc : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hK0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set lm := 2 - 2 * Real.cos (Real.pi / m) with hlm
  set U := ∑ b ∈ range m, u b ^ 2 with hU
  set E := ∑ b ∈ range m, (u (b + 1) - u b) ^ 2 with hEdef
  have hEU : E = lm * U := hE
  have hU1 : 1 ≤ U := by
    rw [hU, sum_range_eq_add_Ico _ (by omega : 0 < m), hu0]
    have : 0 ≤ ∑ b ∈ Ico 1 m, u b ^ 2 := sum_nonneg (fun b _ => sq_nonneg _)
    linarith
  have hA2 : ∑ b ∈ range m, (dl d u b) ^ 2 = E / ((d : ℝ) + 1) ^ 2 := by
    rw [hEdef, sum_div]; apply sum_congr rfl; intro b _; simp only [dl]; field_simp
  -- the sum of the test vector
  have hdiff : ∑ b ∈ range m, (u (b + 1) - u b) = u m - u 0 := sum_range_sub u m
  have hSv : S = (NL : ℝ) - 4 := by
    rw [hS, hf, total u, hc]
    have : ∀ b ∈ range m, u b + ((d : ℝ) - 2) * (u b + 2 * dl d u b) + 2 * (u b + 3 * dl d u b) =
        ((d : ℝ) + 1) * u b + 2 * (u (b + 1) - u b) := by
      intro b _; simp only [dl]; field_simp; ring
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hdiff, hsum, hu0, hum]
    ring
  have hS2 : S ^ 2 ≤ 4 * ((d : ℝ) + 1) ^ 2 := by
    rw [hSv]
    have h1 : (d : ℝ) + 1 ≤ NL := by exact_mod_cast hNLd
    have h2 : (NL : ℝ) ≤ 2 * ((d : ℝ) + 1) := by
      have : NL ≤ 2 * (d + 1) := by omega
      exact_mod_cast this
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  -- the squared norm
  have hcross : ∑ b ∈ range m, u b * (u (b + 1) - u b) = - E / 2 := by
    have h1 : ∀ b ∈ range m, u b * (u (b + 1) - u b) =
        ((u (b + 1) ^ 2 - u b ^ 2) - (u (b + 1) - u b) ^ 2) / 2 := by intro b _; ring
    rw [sum_congr rfl h1, ← sum_div, sum_sub_distrib, sum_range_sub (fun b => u b ^ 2), hum, hu0]
    ring
  have hMge : ((d : ℝ) + 1) * U - 2 * E ≤ M := by
    rw [hM, hf, mass u, hc, hu0, hum]
    have hblk : ∀ b ∈ range m, ((d : ℝ) + 1) * u b ^ 2 + 4 * (u b * (u (b + 1) - u b)) ≤
        u b ^ 2 + ((d : ℝ) - 2) * (u b + 2 * dl d u b) ^ 2 + 2 * (u b + 3 * dl d u b) ^ 2 := by
      intro b _
      have e : u (b + 1) - u b = ((d : ℝ) + 1) * dl d u b := by simp only [dl]; field_simp
      rw [e]
      have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      nlinarith [sq_nonneg (dl d u b), mul_nonneg hd2 (sq_nonneg (dl d u b))]
    have := sum_le_sum hblk
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hcross] at this
    have hNL0 : (0 : ℝ) ≤ NL := by positivity
    simp only [one_pow, neg_one_sq, mul_one]
    linarith
  -- the relation for final_ineq
  have hlm0 : 0 ≤ lm := by
    have := Real.cos_le_one (Real.pi / m); rw [hlm]; linarith
  have hnR : (n : ℝ) = NL + m * ((d : ℝ) + 1) + ((d : ℝ) + 1) := by
    rw [hn_eq, hK]; push_cast; ring
  have hrel : mu G * (((d : ℝ) + 1) * (((d : ℝ) + 1) * n - 2 * lm * n - 4 * ((d : ℝ) + 1) ^ 2)) ≤
      (2 * ((d : ℝ) + 1) - 6) * lm * n := by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    -- mu (M - S^2/n) ≤ 2 (d - 2) E / (d + 1)
    have h1 : mu G * (M - S ^ 2 / n) ≤ 2 * ((d : ℝ) - 2) * E / ((d : ℝ) + 1) := by
      have : 4 * ((d : ℝ) - 2) * (d + 1) * (E / ((d : ℝ) + 1) ^ 2) / 2 =
          2 * ((d : ℝ) - 2) * E / ((d : ℝ) + 1) := by field_simp; ring
      rw [hA2, this] at hray; exact hray
    have h2 : U * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n) ≤ M - S ^ 2 / n := by
      have hS2n : S ^ 2 / n ≤ 4 * ((d : ℝ) + 1) ^ 2 / n * U := by
        have : S ^ 2 / n ≤ 4 * ((d : ℝ) + 1) ^ 2 / n := div_le_div_of_nonneg_right hS2 hn0.le
        have h0 : 0 ≤ 4 * ((d : ℝ) + 1) ^ 2 / n := by positivity
        nlinarith
      rw [hEU] at hMge; nlinarith
    have h3 : mu G * (U * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n)) ≤
        2 * ((d : ℝ) - 2) * (lm * U) / ((d : ℝ) + 1) := by
      rw [← hEU]; exact (mul_le_mul_of_nonneg_left h2 hmu.le).trans h1
    have hU0 : 0 < U := by linarith
    have h4 : mu G * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n) ≤
        2 * ((d : ℝ) - 2) * lm / ((d : ℝ) + 1) := by
      have e1 : mu G * (U * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n)) =
          U * (mu G * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n)) := by ring
      have e2 : 2 * ((d : ℝ) - 2) * (lm * U) / ((d : ℝ) + 1) =
          U * (2 * ((d : ℝ) - 2) * lm / ((d : ℝ) + 1)) := by ring
      rw [e1, e2] at h3
      exact le_of_mul_le_mul_left h3 hU0
    have e3 : mu G * (((d : ℝ) + 1) * (((d : ℝ) + 1) * n - 2 * lm * n - 4 * ((d : ℝ) + 1) ^ 2)) =
        (((d : ℝ) + 1) * n) * (mu G * (((d : ℝ) + 1) - 2 * lm - 4 * ((d : ℝ) + 1) ^ 2 / n)) := by
      field_simp
    have e4 : (2 * ((d : ℝ) + 1) - 6) * lm * n =
        (((d : ℝ) + 1) * n) * (2 * ((d : ℝ) - 2) * lm / ((d : ℝ) + 1)) := by
      field_simp; ring
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  -- cosine bounds
  have hpi2 : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
  have hpi0 : 0 < Real.pi ^ 2 := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlmb : lm * (m : ℝ) ^ 2 ≤ Real.pi ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / m)
    have h : lm ≤ (Real.pi / m) ^ 2 := by rw [hlm]; linarith
    calc lm * (m : ℝ) ^ 2 ≤ (Real.pi / m) ^ 2 * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.pi ^ 2 := by field_simp
  have hlnb : Real.pi ^ 2 * ((n : ℝ) ^ 2 - 2) ≤
      (2 - 2 * Real.cos (Real.pi / n)) * (n : ℝ) ^ 4 := by
    have ht : |Real.pi / n| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hn0]
      have : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
      linarith [Real.pi_lt_four]
    have hb := Real.cos_bound ht
    rw [abs_of_pos (by positivity : 0 < Real.pi / n)] at hb
    have hb' : Real.cos (Real.pi / n) ≤ 1 - (Real.pi / n) ^ 2 / 2 + (Real.pi / n) ^ 4 * (5 / 96) :=
      by linarith [le_abs_self (Real.cos (Real.pi / n) - (1 - (Real.pi / n) ^ 2 / 2))]
    have e : (2 - 2 * Real.cos (Real.pi / n)) * (n : ℝ) ^ 4 ≥
        ((Real.pi / n) ^ 2 - (Real.pi / n) ^ 4 * (5 / 48)) * (n : ℝ) ^ 4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    have e2 : ((Real.pi / n) ^ 2 - (Real.pi / n) ^ 4 * (5 / 48)) * (n : ℝ) ^ 4 =
        Real.pi ^ 2 * (n : ℝ) ^ 2 - Real.pi ^ 4 * (5 / 48) := by field_simp
    rw [e2] at e
    nlinarith
  have hfin := final_ineq ((d : ℝ) + 1) n m (Real.pi ^ 2) (mu G) lm
    (2 - 2 * Real.cos (Real.pi / n))
    (by have : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    (by have : 300 * (d + 1) ^ 2 ≤ n := hn
        exact_mod_cast this)
    hpi0 hpi2
    (by have : (NL : ℝ) ≤ 2 * ((d : ℝ) + 1) := by
          have : NL ≤ 2 * (d + 1) := by omega
          exact_mod_cast this
        rw [hnR]; nlinarith)
    (by rw [hnR]; have : (0 : ℝ) ≤ NL := by positivity
        nlinarith)
    hlm0 hlmb hlnb hmu hrel
  have e5 : (1 + 24 * ((d : ℝ) + 1) / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) =
      ((n + 24 * ((d : ℝ) + 1)) * ((2 * ((d : ℝ) + 1) - 6) * (2 - 2 * Real.cos (Real.pi / n)))) / n := by
    field_simp; ring
  rw [e5, le_div_iff₀ hn0]
  linarith

end OMA.S_arxiv_2212_03571_c2
end

-- Part P21
section
/-! Lane 2, part 21: the statement, given the even regular stability core. -/

namespace OMA.P_arxiv_2212_03571_c2
open Real Classical
open OMA.S_arxiv_2212_03571_c2 (mu family stability)

theorem stability_four : stability 4 true :=
  stability_even_of 4 le_rfl (OMA.S_arxiv_2212_03571_c2.chain_evenreg 4 le_rfl ⟨2, rfl⟩)
    (fun C hC ε hε => stab_quartic 4 rfl C hC ε hε)

/-- `hstab` is lane 3's `stab_even` (the even regular stability core). -/
theorem all_of_stab_even
    (hstab : ∀ d : ℕ, 4 ≤ d → Even d → ∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
        G.Connected → G.IsRegularOfDegree d →
        mu G ≤ (1 + δ) * (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) →
        (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ)) :
    ∀ d : ℕ, 3 ≤ d → stability d false ∧ stability d true := by
  intro d hd
  refine ⟨stability_false d hd, ?_⟩
  rcases Nat.even_or_odd d with hev | hodd
  · have hd4 : 4 ≤ d := by obtain ⟨k, rfl⟩ := hev; omega
    exact stability_even_of d hd4 (OMA.S_arxiv_2212_03571_c2.chain_evenreg d hd4 hev)
      (hstab d hd4 hev)
  · exact stability_odd d hd hodd

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15b
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

/-- No edge passes over rank `u`. -/
def Sep (R : RD) (u : ℕ) : Prop := ∀ x y, R.adj x y → x < u → ¬ u < y

/-- A standard gap at `a`: separating ranks `a - 1` and `a + d` at distance at least three. -/
def gapAt (R : RD) (d a : ℕ) : Prop :=
  2 ≤ a ∧ a + d + 1 < R.n ∧ R.Sep (a - 1) ∧ R.Sep (a + d) ∧ ¬ R.adj (a - 1) (a + d) ∧
    ∀ z, ¬ (R.adj (a - 1) z ∧ R.adj z (a + d))

end RD

section graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (R : RD) (σ : Fin n ≃ Fin n)
  (hadj : ∀ u v, G.Adj u v ↔ R.adj (σ u) (σ v))

include hG hadj

/-- A standard gap adds three to the distance from the first rank. -/
lemma jump_even (d : ℕ) {a : ℕ} (hg : R.gapAt d a) (r0 : Fin n) (hr0 : (σ r0 : ℕ) = 0) (X : ℕ)
    (hX : ∀ w : Fin n, a ≤ (σ w : ℕ) → X ≤ G.dist r0 w) :
    ∀ v : Fin n, a + d + 1 ≤ (σ v : ℕ) → X + 3 ≤ G.dist r0 v := by
  obtain ⟨ha2, _, hsu, hsv, hna, hnc⟩ := hg
  intro v hv
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r0 v
  obtain ⟨x, y, hx, _, hxy, hx1, hy1⟩ := cross G σ p (a + d + 1) (by omega) hv
  have hxs : (σ x : ℕ) = a + d := by
    by_contra hne
    exact hsv _ _ ((hadj x y).mp hxy) (by omega) (by omega)
  have h1 := split_dist G p hx
  have hxv : x ≠ v := by intro h; rw [h] at hx1; omega
  have h2 := hG.pos_dist_of_ne hxv
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist r0 x
  obtain ⟨x', y', _, hy', hxy', hx'1, hy'1⟩ := cross G σ q a (by omega) (by omega)
  have hx's : (σ x' : ℕ) = a - 1 := by
    by_contra hne
    exact hsu _ _ ((hadj x' y').mp hxy') (by omega) (by omega)
  have h3 := split_dist G q hy'
  have h4 : X ≤ G.dist r0 y' := hX y' hy'1
  have hy'x : y' ≠ x := by
    intro h; apply hna; rw [← hx's, ← hxs, ← h]; exact (hadj _ _).mp hxy'
  have h5 : 2 ≤ G.dist y' x := by
    have hpos := hG.pos_dist_of_ne hy'x
    have hn1 : G.dist y' x ≠ 1 := by
      rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; intro hadj'
      apply hnc (σ y'); rw [← hx's, ← hxs]
      exact ⟨(hadj _ _).mp hxy', (hadj _ _).mp hadj'⟩
    omega
  omega

/-- The diameter is at least three times the number of good blocks. -/
theorem diam_ge_even (hRn : R.n = n) (d : ℕ)
    (m : ℕ) (b : ℕ → ℕ) (hb0 : b 0 = 1) (hbm : b m = R.n) (hinc : ∀ k < m, b k < b (k + 1))
    (Gp : ℕ → Prop) (hgood : ∀ k < m, Gp k → R.gapAt d (b k) ∧ b (k + 1) = b k + d + 1) :
    3 * ((range m).filter Gp).card ≤ G.diam := by
  have hmono : ∀ i j, i ≤ j → j ≤ m → b i ≤ b j := by
    intro i j hij hjm
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact le_trans (ih (by omega)) (hinc j (by omega)).le
  set F := (range m).filter (Gp) with hF
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, card_empty, mul_zero]; exact Nat.zero_le _
  have hm : 0 < m := by
    obtain ⟨k, hk⟩ := hFne; simp only [hF, mem_filter, mem_range] at hk; omega
  have hn2 : 1 < n := by
    have h1 := hinc 0 hm; simp only [zero_add] at h1
    have := hmono 1 m (by omega) le_rfl; omega
  set r0 : Fin n := σ.symm ⟨0, by omega⟩ with hr0def
  have hr0 : (σ r0 : ℕ) = 0 := by simp [hr0def]
  set g : ℕ → ℕ := fun k => ((range k).filter (Gp)).card with hg
  have claim : ∀ k ≤ m, ∀ w : Fin n, b k ≤ (σ w : ℕ) → 3 * g k ≤ G.dist r0 w := by
    intro k
    induction k with
    | zero => intro _ w _; simp [hg]
    | succ k ih =>
      intro hk w hw
      have hgs : g (k + 1) = g k + (if Gp k then 1 else 0) := by
        simp only [hg]
        rw [Finset.range_add_one, filter_insert]
        by_cases h : Gp k
        · rw [if_pos h, if_pos h, card_insert_of_notMem (by simp)]
        · rw [if_neg h, if_neg h, add_zero]
      by_cases hgk : Gp k
      · rw [hgs, if_pos hgk]
        have hbk : 1 ≤ b k := by rw [← hb0]; exact hmono 0 k (by omega) (by omega)
        obtain ⟨hga, hb1⟩ := hgood k (by omega) hgk
        have := jump_even G hG R σ hadj d hga r0 hr0 (3 * g k)
          (fun w hw => ih (by omega) w hw) w (by omega)
        omega
      · rw [hgs, if_neg hgk, add_zero]
        exact ih (by omega) w (le_trans (hinc k (by omega)).le hw)
  set ks := F.max' hFne with hks
  have hksF : ks ∈ F := F.max'_mem hFne
  simp only [hF, mem_filter, mem_range] at hksF
  obtain ⟨hga, hb1⟩ := hgood ks hksF.1 hksF.2
  have hlt : b (ks + 1) < n := by
    rw [hb1, ← hRn]; exact hga.2.1
  set w : Fin n := σ.symm ⟨b (ks + 1), hlt⟩ with hwdef
  have hw : (σ w : ℕ) = b (ks + 1) := by simp [hwdef]
  have hc := claim (ks + 1) (by omega) w (by omega)
  have hgF : g (ks + 1) = F.card := by
    simp only [hg, hF]; congr 1; ext k
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      have : k ≤ ks := F.le_max' k (by simp only [hF, mem_filter, mem_range]; exact ⟨h1, h2⟩)
      exact ⟨by omega, h2⟩
  have : Nonempty (Fin n) := ⟨r0⟩
  have hdiam := SimpleGraph.dist_le_diam (G := G)
    (SimpleGraph.connected_iff_ediam_ne_top.mp hG) (u := r0) (v := w)
  rw [hgF] at hc; omega

end graph

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15c
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

/-! ### Cut facts for a regular graph (Abdi–Ghorbani 2609.26700, §3) -/

lemma nb_self_zero (w : ℕ) : R.nb w (fun v => v = w) = 0 := by
  unfold nb; apply sum_eq_zero; intro v _
  rw [if_neg]; rintro ⟨h1, h2⟩; subst h2; exact R.irr _ h1

/-- Adjacent cuts, exact form. -/
lemma q_adj_eq {i : ℕ} (hi : i < R.n) : R.q i + R.q (i + 1) = 2 * R.K i (i + 1) + R.deg i := by
  have h1 : R.q i = R.K i (i + 1) + R.nb i (fun v => v < i) := by
    unfold q
    rw [R.E_split_right _ _ (fun v => i + 1 ≤ v) (fun v => v = i) (fun v => by omega)
      (fun v => by omega), R.K_succ, R.E_symm _ (fun v => v = i), R.E_single hi]
  have h2 : R.q (i + 1) = R.K i (i + 1) + R.nb i (fun v => i + 1 ≤ v) := by
    unfold q
    rw [R.E_split_left _ (fun u => u < i) (fun u => u = i) _ (fun u => by omega)
      (fun u => by omega), R.K_succ, R.E_single hi]
  have h3 : R.deg i = R.nb i (fun v => v < i) + R.nb i (fun v => i + 1 ≤ v) + R.nb i (fun v => v = i) := by
    rw [R.deg_eq_nb, R.nb_split i _ (fun v => v < i ∨ i + 1 ≤ v) (fun v => v = i) (fun v => by simp; omega)
      (fun v => by omega), R.nb_split i (fun v => v < i ∨ i + 1 ≤ v) _ _ (fun v => Iff.rfl)
      (fun v => by omega)]
  rw [R.nb_self_zero] at h3
  linarith

variable (d : ℕ) (hreg : ∀ w < R.n, R.deg w = d)
include hreg

lemma hdeg_of_reg : ∀ w < R.n, (d : ℝ) ≤ R.deg w := fun w hw => (hreg w hw).ge

/-- (W): two cuts and the vertices between them. -/
lemma K_two {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.n) :
    R.q i + R.q j ≤ 2 * R.K i j + (d : ℝ) * ((j - i : ℕ) : ℝ) := by
  have hK : R.K i j = R.E (fun u => u < i) (fun v => j ≤ v) := by
    unfold K; rw [min_eq_left hij, max_eq_right hij]
  have h1 : R.q i = R.E (fun u => u < i) (fun v => i ≤ v ∧ v < j) + R.K i j := by
    rw [hK]; unfold q
    exact R.E_split_right _ _ _ _ (fun v => by omega) (fun v => by omega)
  have h2 : R.q j = R.K i j + R.E (fun u => i ≤ u ∧ u < j) (fun v => j ≤ v) := by
    rw [hK]; unfold q
    exact R.E_split_left _ _ _ _ (fun u => by omega) (fun u => by omega)
  have h3 : R.E (fun u => u < i) (fun v => i ≤ v ∧ v < j) + R.E (fun u => i ≤ u ∧ u < j) (fun v => j ≤ v)
      ≤ (d : ℝ) * ((j - i : ℕ) : ℝ) := by
    rw [R.E_symm (fun u => u < i), R.E_Ico i j hj, R.E_Ico i j hj, ← sum_add_distrib]
    calc ∑ w ∈ Ico i j, (R.nb w (fun u => u < i) + R.nb w (fun v => j ≤ v))
        ≤ ∑ w ∈ Ico i j, (d : ℝ) := by
          apply sum_le_sum; intro w hw; simp only [mem_Ico] at hw
          rw [← hreg w (by omega), R.deg_eq_nb]
          rw [← R.nb_split w (fun v => v < i ∨ j ≤ v) _ _ (fun v => Iff.rfl) (fun v => by omega)]
          exact R.nb_mono w (fun _ _ => trivial)
      _ = (d : ℝ) * ((j - i : ℕ) : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  linarith

/-- (C): the cut inequality. -/
lemma cut_ineq {c t : ℕ} (h : c + t ≤ R.n) :
    (t : ℝ) * ((d : ℝ) + 1 - t) ≤ R.q c + R.q (c + t) := by
  have hc := R.count_up d (R.hdeg_of_reg d hreg) (l := c) (r := c + t) (s := c + t) (by omega) le_rfl h
  simp only [Nat.add_sub_cancel_left] at hc
  have h1 : R.E (fun v => v < c) (fun w => c ≤ w ∧ w < c + t) ≤ R.q c :=
    R.E_mono _ _ _ _ (fun u hu => hu) (fun v hv => hv.1)
  have h2 : R.E (fun w => c ≤ w ∧ w < c + t) (fun v => c + t ≤ v) ≤ R.q (c + t) :=
    R.E_mono _ _ _ _ (fun u hu => hu.2) (fun v hv => hv)
  linarith

/-- (O) forward, from lane 2's K_low. -/
lemma overlap {a s t : ℕ} (hst : s ≤ t) (hn : a + s ≤ R.n) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - R.q a ≤ R.K (a + s) (a + t) :=
  R.K_low d (R.hdeg_of_reg d hreg) hst hn

/-- (O) reversed, from lane 2's K_low'. -/
lemma overlap' {b s t : ℕ} (hst : s ≤ t) (htb : t ≤ b) (hb : b ≤ R.n) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - R.q b ≤ R.K (b - t) (b - s) :=
  R.K_low' d (R.hdeg_of_reg d hreg) hst htb hb

omit hreg in
lemma nb_left_zero_of_sep {u w : ℕ} (hs : R.Sep u) (hw : u < w) : R.nb w (fun v => v < u) = 0 := by
  unfold nb; apply sum_eq_zero; intro v _
  rw [if_neg]; rintro ⟨h1, h2⟩; exact hs v w (R.symm _ _ h1) h2 hw

omit hreg in
lemma nb_right_zero_of_sep {u w : ℕ} (hs : R.Sep u) (hw : w < u) : R.nb w (fun v => u < v) = 0 := by
  unfold nb; apply sum_eq_zero; intro v _
  rw [if_neg]; rintro ⟨h1, h2⟩; exact hs w v h1 hw h2

/-- (J) forward: cuts after a separating rank `u`. -/
lemma sep_fwd {u s t : ℕ} (hs : R.Sep u) (hu : u < R.n) (hst : s ≤ t) (hn : u + 1 + t ≤ R.n) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - R.nb u (fun v => u + 1 ≤ v ∧ v < u + 1 + s)
      + R.nb u (fun v => u + 1 + t ≤ v) ≤ R.K (u + 1 + s) (u + 1 + t) := by
  have hK : R.K (u + 1 + s) (u + 1 + t) = R.E (fun x => x < u + 1 + s) (fun v => u + 1 + t ≤ v) := by
    unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
  have hsplit : R.E (fun x => x < u + 1 + s) (fun v => u + 1 + t ≤ v) =
      R.E (fun x => x < u) (fun v => u + 1 + t ≤ v) + R.E (fun x => x = u) (fun v => u + 1 + t ≤ v) +
      R.E (fun x => u + 1 ≤ x ∧ x < u + 1 + s) (fun v => u + 1 + t ≤ v) := by
    rw [R.E_split_left _ (fun x => x < u ∨ x = u) (fun x => u + 1 ≤ x ∧ x < u + 1 + s) _
      (fun x => by omega) (fun x => by omega),
      R.E_split_left (fun x => x < u ∨ x = u) (fun x => x < u) (fun x => x = u) _ (fun x => Iff.rfl)
      (fun x => by omega)]
  have h0 := R.E_nonneg (fun x => x < u) (fun v => u + 1 + t ≤ v)
  rw [R.E_single hu] at hsplit
  have hS : R.E (fun x => u + 1 ≤ x ∧ x < u + 1 + s) (fun v => u + 1 + t ≤ v) =
      ∑ w ∈ Ico (u + 1) (u + 1 + s), R.nb w (fun v => u + 1 + t ≤ v) := R.E_Ico _ _ (by omega) _
  have hrow : ∀ w ∈ Ico (u + 1) (u + 1 + s),
      (d : ℝ) + 1 - t - R.nb w (fun v => v = u) ≤ R.nb w (fun v => u + 1 + t ≤ v) := by
    intro w hw; simp only [mem_Ico] at hw
    have hd := hreg w (by omega)
    rw [R.deg_eq_nb, R.nb_split w _ (fun v => v < u + 1) (fun v => u + 1 ≤ v) (fun v => by simp; omega)
      (fun v => by omega), R.nb_split w (fun v => v < u + 1) (fun v => v < u) (fun v => v = u)
      (fun v => by omega) (fun v => by omega), R.nb_split w (fun v => u + 1 ≤ v)
      (fun v => u + 1 ≤ v ∧ v < u + 1 + t) (fun v => u + 1 + t ≤ v) (fun v => by omega)
      (fun v => by omega), R.nb_left_zero_of_sep hs (by omega)] at hd
    have h2 := R.nb_Ico_le (w := w) (l := u + 1) (r := u + 1 + t) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h2
    linarith
  have hsum := sum_le_sum hrow
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  simp only [Nat.add_sub_cancel_left] at hsum
  have hE : ∑ w ∈ Ico (u + 1) (u + 1 + s), R.nb w (fun v => v = u) =
      R.nb u (fun v => u + 1 ≤ v ∧ v < u + 1 + s) := by
    rw [← R.E_Ico _ _ (by omega), R.E_symm, R.E_single hu]
  rw [hE] at hsum
  rw [hK, hsplit, hS]
  have : (s : ℝ) * ((d : ℝ) + 1 - t) = (s : ℝ) * ((d : ℝ) + 1 - t) := rfl
  nlinarith

/-- (J) reversed: cuts before a separating rank `v` (cut `v` is just before `v`). -/
lemma sep_rev {v s t : ℕ} (hs : R.Sep v) (hv : v < R.n) (hst : s ≤ t) (htv : t ≤ v) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - R.nb v (fun x => v - s ≤ x ∧ x < v)
      + R.nb v (fun x => x < v - t) ≤ R.K (v - t) (v - s) := by
  have hK : R.K (v - t) (v - s) = R.E (fun x => x < v - t) (fun y => v - s ≤ y) := by
    unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
  have hsplit : R.E (fun x => x < v - t) (fun y => v - s ≤ y) =
      R.E (fun x => x < v - t) (fun y => v - s ≤ y ∧ y < v) + R.E (fun x => x < v - t) (fun y => y = v) +
      R.E (fun x => x < v - t) (fun y => v < y) := by
    rw [R.E_split_right _ _ (fun y => v - s ≤ y ∧ y < v ∨ y = v) (fun y => v < y)
      (fun y => by omega) (fun y => by omega),
      R.E_split_right _ (fun y => v - s ≤ y ∧ y < v ∨ y = v) _ (fun y => y = v) (fun y => Iff.rfl)
      (fun y => by omega)]
  have h0 := R.E_nonneg (fun x => x < v - t) (fun y => v < y)
  rw [R.E_symm (fun x => x < v - t) (fun y => y = v), R.E_single hv] at hsplit
  have hS : R.E (fun x => x < v - t) (fun y => v - s ≤ y ∧ y < v) =
      ∑ w ∈ Ico (v - s) v, R.nb w (fun x => x < v - t) := by
    rw [R.E_symm]; exact R.E_Ico _ _ (by omega) _
  have hrow : ∀ w ∈ Ico (v - s) v,
      (d : ℝ) + 1 - t - R.nb w (fun x => x = v) ≤ R.nb w (fun x => x < v - t) := by
    intro w hw; simp only [mem_Ico] at hw
    have hd := hreg w (by omega)
    rw [R.deg_eq_nb, R.nb_split w _ (fun x => x < v - t) (fun x => v - t ≤ x) (fun x => by simp; omega)
      (fun x => by omega), R.nb_split w (fun x => v - t ≤ x) (fun x => v - t ≤ x ∧ x < v)
      (fun x => v ≤ x) (fun x => by omega) (fun x => by omega),
      R.nb_split w (fun x => v ≤ x) (fun x => x = v) (fun x => v < x) (fun x => by omega)
      (fun x => by omega), R.nb_right_zero_of_sep hs (by omega)] at hd
    have h2 := R.nb_Ico_le (w := w) (l := v - t) (r := v) (by omega) (by omega)
    have e : ((v - (v - t) : ℕ) : ℝ) = t := by rw [show v - (v - t) = t by omega]
    rw [e] at h2
    linarith
  have hsum := sum_le_sum hrow
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  rw [show v - (v - s) = s by omega] at hsum
  have hE : ∑ w ∈ Ico (v - s) v, R.nb w (fun x => x = v) =
      R.nb v (fun x => v - s ≤ x ∧ x < v) := by
    rw [← R.E_Ico _ _ (by omega), R.E_symm, R.E_single hv]
  rw [hE] at hsum
  rw [hK, hsplit, hS]
  nlinarith

/-- A cut of size two after a high cut: the last rank before it has at most one edge across. -/
lemma single_two_nb {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ R.n) :
    R.q (c - 1) + 2 * R.nb (c - 1) (fun v => c ≤ v) = R.q c + d := by
  have h := R.q_adj_eq (i := c - 1) (by omega)
  rw [show c - 1 + 1 = c by omega, hreg (c - 1) (by omega)] at h
  have h2 : R.q c = R.K (c - 1) c + R.nb (c - 1) (fun v => c ≤ v) := by
    have := R.K_succ (c - 1); rw [show c - 1 + 1 = c by omega] at this
    unfold q
    rw [R.E_split_left _ (fun u => u < c - 1) (fun u => u = c - 1) _ (fun u => by omega)
      (fun u => by omega), this, R.E_single (by omega)]
  linarith

lemma single_two_K {c j : ℕ} (hc : 1 ≤ c) (hcn : c ≤ R.n) (hj : 1 ≤ j) (hjc : j ≤ c) :
    (d : ℝ) - R.nb (c - 1) (fun v => c ≤ v) - ((j : ℝ) - 1) ≤ R.K (c - j) (c - 1) := by
  have hK : R.nb (c - 1) (fun v => v < c - j) ≤ R.K (c - j) (c - 1) := by
    have : R.K (c - j) (c - 1) = R.E (fun x => x < c - j) (fun y => c - 1 ≤ y) := by
      unfold K; rw [min_eq_left (by omega), max_eq_right (by omega)]
    rw [this, ← R.E_single (a := c - 1) (by omega), R.E_symm]
    exact R.E_mono _ _ _ _ (fun x hx => hx) (fun y hy => by omega)
  have hd := hreg (c - 1) (by omega)
  rw [R.deg_eq_nb, R.nb_split _ _ (fun v => v < c - j) (fun v => c - j ≤ v) (fun v => by simp; omega)
    (fun v => by omega), R.nb_split _ (fun v => c - j ≤ v) (fun v => c - j ≤ v ∧ v < c - 1)
    (fun v => c - 1 ≤ v) (fun v => by omega) (fun v => by omega),
    R.nb_split _ (fun v => c - 1 ≤ v) (fun v => v = c - 1) (fun v => c ≤ v) (fun v => by omega)
    (fun v => by omega), R.nb_self_zero] at hd
  have hcard := R.nb_le_card (c - 1) (fun v => c - j ≤ v ∧ v < c - 1) (Ico (c - j) (c - 1))
    (fun v _ _ hv => by simp only [mem_Ico]; exact hv)
  rw [Nat.card_Ico, show c - 1 - (c - j) = j - 1 by omega, Nat.cast_sub hj] at hcard
  push_cast at hcard
  linarith

/-- Every cut of an even regular graph is even. -/
lemma q_even {i : ℕ} (hi : i ≤ R.n) (hev : Even d) : Even (R.qN i) := by
  have hall : R.E (fun u => u < i) (fun _ => True) = d * i := by
    have e1 : R.E (fun u => u < i) (fun _ => True) = R.E (fun w => 0 ≤ w ∧ w < i) (fun _ => True) := by
      congr 1; funext u; simp
    rw [e1, R.E_Ico 0 i hi]
    rw [sum_congr rfl (fun w hw => by
      rw [← R.deg_eq_nb, hreg w (by simp only [mem_Ico] at hw; omega)])]
    simp; ring
  have hsplit : R.E (fun u => u < i) (fun _ => True) =
      R.E (fun u => u < i) (fun v => v < i) + R.q i := by
    unfold q
    exact R.E_split_right _ _ _ _ (fun v => by simp; omega) (fun v => by omega)
  rw [R.E_inside, R.q_eq_qN, hall] at hsplit
  have h' : ((R.qN i + 2 * R.inN i : ℕ) : ℝ) = ((d * i : ℕ) : ℝ) := by push_cast; linarith
  have : R.qN i + 2 * R.inN i = d * i := by exact_mod_cast h'
  have hE : Even (R.qN i + 2 * R.inN i) := by rw [this]; exact hev.mul_right i
  exact (Nat.even_add.mp hE).mpr (even_two_mul _)

omit hreg in
/-- An adjacent pair of cuts of total size `d` makes the rank between them separating. -/
lemma sep_of_pair {i : ℕ} (hi : i < R.n) (hdi : R.deg i = d) (h : R.q i + R.q (i + 1) = d) :
    R.Sep i := by
  have h1 := R.q_adj_eq hi
  have hK0 : R.K i (i + 1) = 0 := by linarith
  intro x y hxy hx hy
  have hpos : 1 ≤ R.K i (i + 1) := by
    rw [R.K_succ]
    unfold E
    have hxn := (R.rng _ _ hxy).1; have hyn := (R.rng _ _ hxy).2
    have hx' : x ∈ range R.n := mem_range.mpr hxn
    have hy' : y ∈ range R.n := mem_range.mpr hyn
    refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg (fun v _ => ?_)) hx')
    · refine le_trans ?_ (single_le_sum (fun v _ => ?_) hy')
      · rw [if_pos ⟨hxy, hx, by omega⟩]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  linarith

/-- Separating ranks `a - 1` and `a + d` with cuts `q a + q (a + d) = d` between them: the `d`
ranks between form a clique, so the two ends are at distance at least three. -/
lemma gap_of_sep {a : ℕ} (ha : 1 ≤ a) (han : a + d < R.n) (hsu : R.Sep (a - 1))
    (hsv : R.Sep (a + d)) (hsum : R.q a + R.q (a + d) = d) :
    ¬ R.adj (a - 1) (a + d) ∧ ∀ z, ¬ (R.adj (a - 1) z ∧ R.adj z (a + d)) := by
  set u := a - 1 with hu
  set v := a + d with hv
  -- the two boundary cuts
  have hqa : R.q a = R.nb u (fun x => a ≤ x) := by
    unfold q
    rw [R.E_split_left _ (fun x => x < u) (fun x => x = u) _ (fun x => by omega) (fun x => by omega),
      R.E_single (by omega)]
    have : R.E (fun x => x < u) (fun y => a ≤ y) = 0 := by
      unfold E; apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rw [if_neg]; rintro ⟨h1, h2, h3⟩; exact hsu x y h1 h2 (by omega)
    rw [this, zero_add]
  have hqv : R.q v = R.nb v (fun x => x < v) := by
    unfold q
    rw [R.E_split_right _ _ (fun y => y = v) (fun y => v < y) (fun y => by omega) (fun y => by omega),
      R.E_symm _ (fun y => y = v), R.E_single (by omega)]
    have : R.E (fun x => x < v) (fun y => v < y) = 0 := by
      unfold E; apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
      rw [if_neg]; rintro ⟨h1, h2, h3⟩; exact hsv x y h1 h2 h3
    rw [this, add_zero]
  set e0 := R.nb u (fun x => x = v) with he0
  have hu1 : R.nb u (fun x => a ≤ x ∧ x < v) + e0 ≤ R.nb u (fun x => a ≤ x) := by
    rw [R.nb_split u (fun x => a ≤ x) (fun x => (a ≤ x ∧ x < v) ∨ x = v) (fun x => v < x)
      (fun x => by omega) (fun x => by omega), R.nb_split u (fun x => (a ≤ x ∧ x < v) ∨ x = v)
      _ _ (fun x => Iff.rfl) (fun x => by omega)]
    linarith [R.nb_nonneg u (fun x => v < x)]
  have he0' : e0 = R.nb v (fun x => x = u) := by
    rw [he0, ← R.E_single (a := u) (by omega), ← R.E_single (a := v) (by omega), R.E_symm]
  have hv1 : R.nb v (fun x => a ≤ x ∧ x < v) + e0 ≤ R.nb v (fun x => x < v) := by
    rw [he0', R.nb_split v (fun x => x < v) (fun x => (a ≤ x ∧ x < v) ∨ x = u) (fun x => x < u)
      (fun x => by omega) (fun x => by omega), R.nb_split v (fun x => (a ≤ x ∧ x < v) ∨ x = u)
      _ _ (fun x => Iff.rfl) (fun x => by omega)]
    linarith [R.nb_nonneg v (fun x => x < u)]
  -- degrees inside
  have hdegT : ∀ w ∈ Ico a v, R.nb w (fun x => a ≤ x ∧ x < v) + R.nb w (fun x => x = u) +
      R.nb w (fun x => x = v) = d := by
    intro w hw; simp only [mem_Ico] at hw
    rw [← hreg w (by omega), R.deg_eq_nb]
    have hl : R.nb w (fun x => x < u) = 0 := R.nb_left_zero_of_sep hsu (by omega)
    have hr : R.nb w (fun x => v < x) = 0 := R.nb_right_zero_of_sep hsv (by omega)
    have hau : u + 1 = a := by omega
    rw [R.nb_split w _ (fun x => (a ≤ x ∧ x < v) ∨ x = u ∨ x = v ∨ x < u ∨ v < x)
      (fun x => False) (fun x => iff_of_true trivial (Or.inl (by omega))) (fun x => by simp),
      R.nb_split w (fun x => (a ≤ x ∧ x < v) ∨ x = u ∨ x = v ∨ x < u ∨ v < x)
      (fun x => a ≤ x ∧ x < v) (fun x => x = u ∨ x = v ∨ x < u ∨ v < x) (fun x => Iff.rfl)
      (fun x => by omega),
      R.nb_split w (fun x => x = u ∨ x = v ∨ x < u ∨ v < x) (fun x => x = u)
      (fun x => x = v ∨ x < u ∨ v < x) (fun x => Iff.rfl) (fun x => by omega),
      R.nb_split w (fun x => x = v ∨ x < u ∨ v < x) (fun x => x = v)
      (fun x => x < u ∨ v < x) (fun x => Iff.rfl) (fun x => by omega),
      R.nb_split w (fun x => x < u ∨ v < x) (fun x => x < u) (fun x => v < x) (fun x => Iff.rfl)
      (fun x => by omega), hl, hr]
    have : R.nb w (fun _ => False) = 0 := by unfold nb; simp
    linarith
  have hsumT := sum_congr rfl hdegT
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsumT
  have hEu : ∑ w ∈ Ico a v, R.nb w (fun x => x = u) = R.nb u (fun x => a ≤ x ∧ x < v) := by
    rw [← R.E_Ico _ _ (by omega), R.E_symm, R.E_single (by omega)]
  have hEv : ∑ w ∈ Ico a v, R.nb w (fun x => x = v) = R.nb v (fun x => a ≤ x ∧ x < v) := by
    rw [← R.E_Ico _ _ (by omega), R.E_symm, R.E_single (by omega)]
  rw [hEu, hEv, show v - a = d by omega] at hsumT
  have hin : ∀ w ∈ Ico a v, R.nb w (fun x => a ≤ x ∧ x < v) ≤ (d : ℝ) - 1 := by
    intro w hw; simp only [mem_Ico] at hw
    have := R.nb_Ico_le (w := w) (l := a) (r := v) hw.1 hw.2
    rwa [show v - a = d by omega] at this
  have hinsum : ∑ w ∈ Ico a v, R.nb w (fun x => a ≤ x ∧ x < v) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
    calc _ ≤ ∑ w ∈ Ico a v, ((d : ℝ) - 1) := sum_le_sum hin
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show v - a = d by omega]
  have he0nn : 0 ≤ e0 := R.nb_nonneg _ _
  have he0z : e0 = 0 := by
    have : (d : ℝ) * d ≤ d * (d - 1) + (R.q a - e0) + (R.q v - e0) := by
      rw [hqa, hqv]; linarith
    linarith
  refine ⟨fun hadj => ?_, fun z ⟨hz1, hz2⟩ => ?_⟩
  · have : 1 ≤ e0 := by
      rw [he0]; unfold nb
      have hv' : v ∈ range R.n := mem_range.mpr (by omega)
      refine le_trans ?_ (single_le_sum (fun x _ => ?_) hv')
      · rw [if_pos ⟨hadj, rfl⟩]
      · split_ifs <;> norm_num
    linarith
  · have hzu : u < z := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with h | h
      · exact hsu z v (hz2) h (by omega)
      · rw [h] at hz1; exact R.irr _ hz1
    have hzv : z < v := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with h | h
      · exact hsv u z hz1 (by omega) h
      · rw [← h] at hz2; exact R.irr _ hz2
    have hzT : z ∈ Ico a v := by simp only [mem_Ico]; omega
    have h1 : 1 ≤ R.nb z (fun x => x = u) := by
      unfold nb
      have hu' : u ∈ range R.n := mem_range.mpr (by omega)
      refine le_trans ?_ (single_le_sum (fun x _ => ?_) hu')
      · rw [if_pos ⟨R.symm _ _ hz1, rfl⟩]
      · split_ifs <;> norm_num
    have h2 : 1 ≤ R.nb z (fun x => x = v) := by
      unfold nb
      have hv' : v ∈ range R.n := mem_range.mpr (by omega)
      refine le_trans ?_ (single_le_sum (fun x _ => ?_) hv')
      · rw [if_pos ⟨hz2, rfl⟩]
      · split_ifs <;> norm_num
    have hz := hdegT z hzT
    have hzin : R.nb z (fun x => a ≤ x ∧ x < v) ≤ (d : ℝ) - 2 := by linarith
    have hsplitT : ∑ w ∈ Ico a v, R.nb w (fun x => a ≤ x ∧ x < v) ≤ (d : ℝ) * ((d : ℝ) - 1) - 1 := by
      rw [← add_sum_erase _ _ hzT]
      have : ∑ w ∈ (Ico a v).erase z, R.nb w (fun x => a ≤ x ∧ x < v) ≤
          ((d : ℝ) - 1) * ((d : ℝ) - 1) := by
        calc _ ≤ ∑ w ∈ (Ico a v).erase z, ((d : ℝ) - 1) :=
              sum_le_sum (fun w hw => hin w (mem_of_mem_erase hw))
          _ = _ := by
              rw [sum_const, card_erase_of_mem hzT, Nat.card_Ico, show v - a = d by omega,
                nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
      nlinarith
    have : (d : ℝ) * d ≤ d * (d - 1) - 1 + (R.q a - e0) + (R.q v - e0) := by
      rw [hqa, hqv]; linarith
    linarith

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15d
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-! ### Dual-weight certificates on relative indices -/

/-- Weights on `0, ..., r - 1` covering every row of `K` with total at most `W`. -/
def Cov (K : ℕ → ℕ → ℝ) (r : ℕ) (W : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, (∀ i < r, 0 ≤ w i) ∧ ∑ i ∈ range r, w i ≤ W ∧
    ∀ j < r, 1 ≤ ∑ i ∈ range r, K i j * w i

lemma Cov.mono {K : ℕ → ℕ → ℝ} {r : ℕ} {W W' : ℝ} (h : Cov K r W) (hW : W ≤ W') : Cov K r W' := by
  obtain ⟨w, h1, h2, h3⟩ := h; exact ⟨w, h1, h2.trans hW, h3⟩

/-- Two consecutive pieces. -/
lemma Cov.glue {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) {r₁ r₂ : ℕ} {W₁ W₂ : ℝ}
    (h₁ : Cov K r₁ W₁) (h₂ : Cov (fun i j => K (r₁ + i) (r₁ + j)) r₂ W₂) :
    Cov K (r₁ + r₂) (W₁ + W₂) := by
  obtain ⟨w₁, a₁, b₁, c₁⟩ := h₁
  obtain ⟨w₂, a₂, b₂, c₂⟩ := h₂
  refine ⟨fun i => if i < r₁ then w₁ i else w₂ (i - r₁), ?_, ?_, ?_⟩
  · intro i hi; dsimp only; split_ifs with h
    · exact a₁ i h
    · exact a₂ _ (by omega)
  · rw [sum_range_add]
    have e1 : ∑ i ∈ range r₁, (if i < r₁ then w₁ i else w₂ (i - r₁)) = ∑ i ∈ range r₁, w₁ i :=
      sum_congr rfl (fun i hi => by rw [if_pos (mem_range.mp hi)])
    have e2 : ∑ i ∈ range r₂, (if r₁ + i < r₁ then w₁ (r₁ + i) else w₂ (r₁ + i - r₁)) =
        ∑ i ∈ range r₂, w₂ i := sum_congr rfl (fun i _ => by rw [if_neg (by omega)]; congr 1; omega)
    rw [e1, e2]; linarith
  · intro j hj
    rw [sum_range_add]
    have e1 : ∑ i ∈ range r₁, K i j * (if i < r₁ then w₁ i else w₂ (i - r₁)) =
        ∑ i ∈ range r₁, K i j * w₁ i :=
      sum_congr rfl (fun i hi => by rw [if_pos (mem_range.mp hi)])
    have e2 : ∑ i ∈ range r₂, K (r₁ + i) j * (if r₁ + i < r₁ then w₁ (r₁ + i) else w₂ (r₁ + i - r₁)) =
        ∑ i ∈ range r₂, K (r₁ + i) j * w₂ i :=
      sum_congr rfl (fun i _ => by rw [if_neg (by omega)]; congr 2; omega)
    rw [e1, e2]
    have n1 : 0 ≤ ∑ i ∈ range r₁, K i j * w₁ i :=
      sum_nonneg (fun i hi => mul_nonneg (hK _ _) (a₁ i (mem_range.mp hi)))
    have n2 : 0 ≤ ∑ i ∈ range r₂, K (r₁ + i) j * w₂ i :=
      sum_nonneg (fun i hi => mul_nonneg (hK _ _) (a₂ i (mem_range.mp hi)))
    by_cases hj1 : j < r₁
    · have := c₁ j hj1; linarith
    · have := c₂ (j - r₁) (by omega)
      simp only [show r₁ + (j - r₁) = j by omega] at this
      linarith

/-- One index. -/
lemma Cov.single {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : c ≤ K 0 0) : Cov K 1 (1 / c) := by
  refine ⟨fun _ => 1 / c, fun _ _ => by positivity, by simp, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst this; simp only [range_one, sum_singleton]
  calc (1 : ℝ) = c * (1 / c) := by field_simp
    _ ≤ K 0 0 * (1 / c) := by apply mul_le_mul_of_nonneg_right h; positivity

/-- A row sum is at least any one of its terms. -/
lemma row_ge_one {f : ℕ → ℝ} {r a : ℕ} (hf : ∀ i < r, 0 ≤ f i) (ha : a < r) :
    f a ≤ ∑ i ∈ range r, f i :=
  single_le_sum (fun i hi => hf i (mem_range.mp hi)) (mem_range.mpr ha)

lemma row_ge_two {f : ℕ → ℝ} {r a b : ℕ} (hf : ∀ i < r, 0 ≤ f i) (ha : a < r) (hb : b < r)
    (hab : a ≠ b) : f a + f b ≤ ∑ i ∈ range r, f i := by
  have : ∑ i ∈ ({a, b} : Finset ℕ), f i ≤ ∑ i ∈ range r, f i :=
    sum_le_sum_of_subset_of_nonneg (by intro i hi; simp at hi; rcases hi with h | h <;> simp [h, *])
      (fun i hi _ => hf i (mem_range.mp hi))
  rwa [sum_pair hab] at this

/-- A run of high cuts with free ends: weights `3/(4d)` at the ends and `1/(2d)` inside. -/
lemma Cov.high {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hdiag : ∀ i < u, (d : ℝ) ≤ K i i)
    (hadj : ∀ i, i + 1 < u → (d : ℝ) ≤ 2 * K i (i + 1)) :
    Cov K u (((u : ℝ) + 1) / (2 * d)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.lt_or_ge u 2 with hu1 | hu2
  · have : u = 1 := by omega
    subst this
    have := Cov.single (K := K) hdR (hdiag 0 (by omega))
    refine this.mono (le_of_eq ?_); push_cast; field_simp; ring
  set w : ℕ → ℝ := fun i => 1 / (2 * d) + ((if i = 0 then (1 : ℝ) / (4 * d) else 0) +
    (if i = u - 1 then (1 : ℝ) / (4 * d) else 0)) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> positivity
  have hwl : ∀ i, 1 / (2 * d) ≤ w i := fun i => by
    simp only [hw]; have : (0 : ℝ) ≤ (if i = 0 then (1 : ℝ) / (4 * d) else 0) +
      (if i = u - 1 then (1 : ℝ) / (4 * d) else 0) := by split_ifs <;> positivity
    linarith
  have hwe : ∀ i, (i = 0 ∨ i = u - 1) → 3 / (4 * d) ≤ w i := fun i hi => by
    simp only [hw]
    rcases hi with h | h
    · rw [if_pos h]
      have : (0 : ℝ) ≤ (if i = u - 1 then (1 : ℝ) / (4 * d) else 0) := by split_ifs <;> positivity
      have e : (3 : ℝ) / (4 * d) = 1 / (2 * d) + 1 / (4 * d) := by field_simp; ring
      linarith
    · rw [if_pos h]
      have : (0 : ℝ) ≤ (if i = 0 then (1 : ℝ) / (4 * d) else 0) := by split_ifs <;> positivity
      have e : (3 : ℝ) / (4 * d) = 1 / (2 * d) + 1 / (4 * d) := by field_simp; ring
      linarith
  refine ⟨w, fun i _ => hw0 i, le_of_eq ?_, ?_⟩
  · simp only [hw]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_ite_eq' (range u) 0, sum_ite_eq' (range u) (u - 1), if_pos (by simp; omega),
      if_pos (by simp; omega)]
    field_simp; ring
  · intro j hj
    have hf : ∀ i < u, 0 ≤ K i j * w i := fun i _ => mul_nonneg (hK _ _) (hw0 i)
    by_cases hend : j = 0 ∨ j = u - 1
    · -- an end row: its own weight 3/(4d) and one neighbour 1/(2d)
      have hown : 3 / 4 ≤ K j j * w j := by
        have := hdiag j hj
        calc (3 : ℝ) / 4 = d * (3 / (4 * d)) := by field_simp
          _ ≤ _ := mul_le_mul this (hwe j hend) (by positivity) (hK _ _)
      rcases hend with h0 | h1
      · subst h0
        have hn : 1 / 4 ≤ K 1 0 * w 1 := by
          rw [hs]; have := hadj 0 (by omega); have := hwl 1
          have hk := hK 0 1
          calc (1 : ℝ) / 4 = (d / 2) * (1 / (2 * d)) := by field_simp; ring
            _ ≤ K 0 1 * w 1 := by apply mul_le_mul (by linarith) (hwl 1) (by positivity) hk
        have := row_ge_two hf (a := 0) (b := 1) (by omega) (by omega) (by omega)
        linarith
      · have hn : 1 / 4 ≤ K (j - 1) j * w (j - 1) := by
          have := hadj (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this
          have hk := hK (j - 1) j
          calc (1 : ℝ) / 4 = (d / 2) * (1 / (2 * d)) := by field_simp; ring
            _ ≤ _ := by apply mul_le_mul (by linarith) (hwl _) (by positivity) hk
        have := row_ge_two hf (a := j) (b := j - 1) hj (by omega) (by omega)
        linarith
    · push Not at hend
      have hown : 1 / 2 ≤ K j j * w j := by
        have := hdiag j hj
        calc (1 : ℝ) / 2 = d * (1 / (2 * d)) := by field_simp
          _ ≤ _ := mul_le_mul this (hwl j) (by positivity) (hK _ _)
      have hl : 1 / 4 ≤ K (j - 1) j * w (j - 1) := by
        have := hadj (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this
        calc (1 : ℝ) / 4 = (d / 2) * (1 / (2 * d)) := by field_simp; ring
          _ ≤ _ := by apply mul_le_mul (by linarith) (hwl _) (by positivity) (hK _ _)
      have hr : 1 / 4 ≤ K (j + 1) j * w (j + 1) := by
        have := hadj j (by omega); rw [hs]
        calc (1 : ℝ) / 4 = (d / 2) * (1 / (2 * d)) := by field_simp; ring
          _ ≤ _ := by apply mul_le_mul (by linarith) (hwl _) (by positivity) (hK _ _)
      have h3 : K (j - 1) j * w (j - 1) + K j j * w j + K (j + 1) j * w (j + 1) ≤
          ∑ i ∈ range u, K i j * w i := by
        have : ∑ i ∈ ({j - 1, j, j + 1} : Finset ℕ), K i j * w i ≤ ∑ i ∈ range u, K i j * w i :=
          sum_le_sum_of_subset_of_nonneg (by
            intro i hi; simp only [mem_insert, mem_singleton] at hi; simp only [mem_range]; omega)
            (fun i hi _ => hf i (mem_range.mp hi))
        rwa [sum_insert (by simp; omega), sum_pair (by omega), ← add_assoc] at this
      linarith

/-! ### Initial weights (Abdi–Ghorbani, initial weights lemma) -/

/-- `w0` at index `0` and `1/d` at the indices `i` of `[1, t)` with `t - i` odd. -/
noncomputable def iw (d t : ℕ) (w0 : ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then w0 else 0) + (if 1 ≤ i ∧ i < t ∧ (t - i) % 2 = 1 then (1 : ℝ) / d else 0)

lemma card_odd_gap (t : ℕ) :
    ((range t).filter (fun i => 1 ≤ i ∧ i < t ∧ (t - i) % 2 = 1)).card = t / 2 := by
  have : (range t).filter (fun i => 1 ≤ i ∧ i < t ∧ (t - i) % 2 = 1) =
      (range (t / 2)).image (fun j => t - 1 - 2 * j) := by
    ext i; simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, h1, h2, h3⟩; exact ⟨(t - 1 - i) / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [this, card_image_of_injOn (by intro a ha b hb h; simp only [coe_range, Set.mem_Iio] at ha hb h; omega),
    card_range]

lemma iw_nonneg {d t : ℕ} {w0 : ℝ} (hw0 : 0 ≤ w0) (i : ℕ) : 0 ≤ iw d t w0 i := by
  unfold iw; split_ifs <;> positivity

lemma iw_zero_of_ge {d t : ℕ} {w0 : ℝ} {i : ℕ} (hi : t ≤ i) (hi0 : i ≠ 0) : iw d t w0 i = 0 := by
  unfold iw; rw [if_neg hi0, if_neg (by omega)]; ring

lemma iw_sum {d t r : ℕ} {w0 : ℝ} (htr : t ≤ r) (hr : 1 ≤ r) :
    ∑ i ∈ range r, iw d t w0 i = w0 + ((t / 2 : ℕ) : ℝ) / d := by
  unfold iw
  rw [sum_add_distrib, sum_ite_eq' (range r) 0, if_pos (by simp; omega)]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (range r).filter (fun i => 1 ≤ i ∧ i < t ∧ (t - i) % 2 = 1) =
      (range t).filter (fun i => 1 ≤ i ∧ i < t ∧ (t - i) % 2 = 1) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_odd_gap]; ring

/-- The rows covered by the initial weights. -/
lemma iw_rows {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (ht : 1 ≤ t) (htr : t < r)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    {w0 : ℝ} (hw0 : w0 = 1 / k ∨ (t % 2 = 0 ∧ w0 = 1 / k - 1 / (2 * d))) :
    (∀ j < t, 1 ≤ ∑ i ∈ range r, K i j * iw d t w0 i) ∧
      1 / 2 ≤ ∑ i ∈ range r, K i t * iw d t w0 i := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hw0nn : 0 ≤ w0 := by
    rcases hw0 with h | ⟨_, h⟩
    · rw [h]; positivity
    · rw [h, sub_nonneg, div_le_div_iff₀ (by positivity) hkR]; linarith
  have hf : ∀ j, ∀ i < r, 0 ≤ K i j * iw d t w0 i := fun j i _ => mul_nonneg (hK _ _) (iw_nonneg hw0nn i)
  have hsel : ∀ i, 1 ≤ i → i < t → (t - i) % 2 = 1 → iw d t w0 i = 1 / d := by
    intro i h1 h2 h3; unfold iw; rw [if_neg (by omega), if_pos ⟨h1, h2, h3⟩]; ring
  have hzero : iw d t w0 0 = w0 := by unfold iw; rw [if_pos rfl, if_neg (by omega)]; ring
  -- a selected neighbour gives one half
  have half : ∀ i j, 1 ≤ i → i < t → (t - i) % 2 = 1 → (d : ℝ) ≤ 2 * K i j →
      1 / 2 ≤ K i j * iw d t w0 i := by
    intro i j h1 h2 h3 hK2
    rw [hsel i h1 h2 h3]
    calc (1 : ℝ) / 2 = (d / 2) * (1 / d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- index 0 gives one half when `w0 = 1/k`
  have half0 : w0 = 1 / k → 1 / 2 ≤ K 0 1 * iw d t w0 0 := by
    intro h; rw [hzero, h]
    calc (1 : ℝ) / 2 = (k / 2) * (1 / k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rcases hw0 with h | ⟨hte, h⟩
      · have : 1 ≤ K 0 0 * iw d t w0 0 := by
          rw [hzero, h]
          calc (1 : ℝ) = k * (1 / k) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right h00 (by positivity)
        exact this.trans (row_ge_one (hf 0) (by omega))
      · have ht2 : 2 ≤ t := by omega
        have h2 : (k : ℝ) * w0 ≤ K 0 0 * iw d t w0 0 := by
          rw [hzero]; exact mul_le_mul_of_nonneg_right h00 hw0nn
        have h1' : (k : ℝ) / (2 * d) ≤ K 1 0 * iw d t w0 1 := by
          rw [hsel 1 le_rfl (by omega) (by omega), hs]
          calc (k : ℝ) / (2 * d) = (k / 2) * (1 / d) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have := row_ge_two (hf 0) (a := 0) (b := 1) (by omega) (by omega) (by omega)
        have e : (k : ℝ) * w0 + k / (2 * d) = 1 := by rw [h]; field_simp; ring
        linarith
    · by_cases hodd : (t - j) % 2 = 1
      · have : 1 ≤ K j j * iw d t w0 j := by
          rw [hsel j hj0 hj hodd]
          calc (1 : ℝ) = d * (1 / d) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (hdiag j hj0 hj) (by positivity)
        exact this.trans (row_ge_one (hf j) (by omega))
      · have hr : 1 / 2 ≤ K (j + 1) j * iw d t w0 (j + 1) :=
          half (j + 1) j (by omega) (by omega) (by omega) (by rw [hs]; exact hadj j hj0 hj)
        rcases Nat.lt_or_ge 1 j with hj1 | hj1
        · have hl : 1 / 2 ≤ K (j - 1) j * iw d t w0 (j - 1) :=
            half (j - 1) j (by omega) (by omega) (by omega)
              (by have := hadj (j - 1) (by omega) (by omega); rwa [show j - 1 + 1 = j by omega] at this)
          have := row_ge_two (hf j) (a := j + 1) (b := j - 1) (by omega) (by omega) (by omega)
          linarith
        · have hj1' : j = 1 := by omega
          subst hj1'
          have hw : w0 = 1 / k := by
            rcases hw0 with h | ⟨hte, _⟩
            · exact h
            · omega
          have hl := half0 hw
          have := row_ge_two (hf 1) (a := 2) (b := 0) (by omega) (by omega) (by omega)
          linarith
  · rcases Nat.lt_or_ge 1 t with ht1 | ht1
    · have := half (t - 1) t (by omega) (by omega) (by omega)
        (by have := hadj (t - 1) (by omega) (by omega); rwa [show t - 1 + 1 = t by omega] at this)
      exact this.trans (row_ge_one (hf t) (by omega))
    · have ht1' : t = 1 := by omega
      subst ht1'
      have hw : w0 = 1 / k := by
        rcases hw0 with h | ⟨hte, _⟩
        · exact h
        · omega
      exact (half0 hw).trans (row_ge_one (hf 1) (by omega))

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15e
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- A point mass. -/
noncomputable def pm (p : ℕ) (c : ℝ) (i : ℕ) : ℝ := if i = p then c else 0

lemma pm_sum {r p : ℕ} (hp : p < r) (c : ℝ) : ∑ i ∈ range r, pm p c i = c := by
  unfold pm; rw [sum_ite_eq' (range r) p, if_pos (mem_range.mpr hp)]

lemma pm_row {r p : ℕ} (hp : p < r) (c : ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ range r, f i * pm p c i = f p * c := by
  unfold pm
  rw [sum_congr rfl (fun i _ => by rw [mul_ite, mul_zero]), sum_ite_eq' (range r) p,
    if_pos (mem_range.mpr hp)]

lemma pm_nonneg {p : ℕ} {c : ℝ} (hc : 0 ≤ c) (i : ℕ) : 0 ≤ pm p c i := by
  unfold pm; split_ifs <;> linarith

/-- Row sums of initial weights plus three point masses. -/
lemma row3 {r : ℕ} (f g : ℕ → ℝ) {p₁ p₂ p₃ : ℕ} (h₁ : p₁ < r) (h₂ : p₂ < r) (h₃ : p₃ < r)
    (c₁ c₂ c₃ : ℝ) :
    ∑ i ∈ range r, f i * (g i + pm p₁ c₁ i + pm p₂ c₂ i + pm p₃ c₃ i) =
      ∑ i ∈ range r, f i * g i + f p₁ * c₁ + f p₂ * c₂ + f p₃ * c₃ := by
  simp only [mul_add, sum_add_distrib, pm_row h₁, pm_row h₂, pm_row h₃]

lemma lin_interp {a b s p : ℝ} (h1 : 1 ≤ a + b) (hp : 1 ≤ a + b * p) (hs1 : 1 ≤ s) (hsp : s ≤ p) :
    1 ≤ a + b * s := by
  rcases le_total 0 b with hb | hb
  · nlinarith
  · nlinarith

/-- Abdi–Ghorbani, longer interval ending at a separating rank: relative indices `0, ..., d + t`,
right type `(g, p)`, initial weights plus `A, B, 1/g` at `t + 1, t + p, t + d`. -/
lemma Cov.longSep {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t p : ℕ} (hd : 6 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d) (ht : 1 ≤ t) (hp : 2 ≤ p) (hpd : p + 2 ≤ d)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    (hT : (d : ℝ) + p - 2 ≤ 2 * K t (t + 1))
    (hA1 : ∀ s, 1 ≤ s → s ≤ p → (d : ℝ) + p - 2 * s ≤ K (t + 1) (t + s))
    (hB1 : ∀ s, 1 ≤ s → s ≤ p → ((d : ℝ) - p) * s ≤ K (t + p) (t + s))
    (hA2 : ∀ s, p ≤ s → s ≤ d → (d : ℝ) - s ≤ K (t + 1) (t + s))
    (hB2 : ∀ s, p ≤ s → s ≤ d → (p : ℝ) * (d - s) ≤ K (t + p) (t + s))
    (hC2 : ∀ s, p ≤ s → s ≤ d → (s : ℝ) - p ≤ K (t + d) (t + s)) :
    Cov K (d + 1 + t) ((1 : ℝ) / k + ((t : ℝ) - 1) / (2 * d) + 1 / (d + p - 2) +
      (1 / ((d : ℝ) - p) - 1 / (d + p - 2)) / p + 1 / ((d : ℝ) - p)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpdR : (p : ℝ) + 2 ≤ d := by exact_mod_cast hpd
  set A : ℝ := 1 / (d + p - 2) with hA
  set g : ℝ := (d : ℝ) - p with hg
  set B : ℝ := (1 / g - A) / p with hB
  set w0 : ℝ := if t % 2 = 0 then 1 / k - 1 / (2 * d) else 1 / k with hw0
  have hgpos : 0 < g := by rw [hg]; linarith
  have hApos : 0 < A := by rw [hA]; apply div_pos one_pos; linarith
  have hAm0 : ((d : ℝ) + p - 2) * A = 1 := by rw [hA, mul_one_div, div_self (by linarith)]
  have hAg : A ≤ 1 / g := by
    rw [hA, div_le_div_iff₀ (by linarith) hgpos]; rw [hg]; linarith
  have hBnn : 0 ≤ B := by rw [hB]; apply div_nonneg (by linarith) (by linarith)
  have hw0c : w0 = 1 / k ∨ (t % 2 = 0 ∧ w0 = 1 / k - 1 / (2 * d)) := by
    rw [hw0]; split_ifs with h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl rfl
  have hw0nn : 0 ≤ w0 := by
    rw [hw0]; split_ifs
    · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (k : ℝ) ≤ d := by exact_mod_cast hkd
      linarith
    · positivity
  set r := d + 1 + t with hr
  set w : ℕ → ℝ := fun i => iw d t w0 i + pm (t + 1) A i + pm (t + p) B i + pm (t + d) (1 / g) i
    with hw
  have hwnn : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    have := iw_nonneg (d := d) (t := t) hw0nn i
    have := pm_nonneg (p := t + 1) hApos.le i
    have := pm_nonneg (p := t + p) hBnn i
    have := pm_nonneg (p := t + d) (c := 1 / g) (by positivity) i
    linarith
  have hrow : ∀ j, ∑ i ∈ range r, K i j * w i = ∑ i ∈ range r, K i j * iw d t w0 i +
      K (t + 1) j * A + K (t + p) j * B + K (t + d) j * (1 / g) := by
    intro j; simp only [hw]
    exact row3 (fun i => K i j) (iw d t w0) (by omega) (by omega) (by omega) A B (1 / g)
  have hinit := iw_rows (K := K) hK hs (d := d) (k := k) (t := t) (r := r) (by omega) (by omega) hkd ht
    (by omega) h00 h01 hdiag hadj hw0c
  have hiwnn : ∀ j, 0 ≤ ∑ i ∈ range r, K i j * iw d t w0 i := fun j =>
    sum_nonneg (fun i _ => mul_nonneg (hK _ _) (iw_nonneg hw0nn i))
  refine ⟨w, fun i _ => hwnn i, le_of_eq ?_, ?_⟩
  · simp only [hw, sum_add_distrib]
    rw [iw_sum (by omega) (by omega), pm_sum (by omega), pm_sum (by omega), pm_sum (by omega)]
    rw [hw0]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [if_pos h]
      have : ((t / 2 : ℕ) : ℝ) = (t : ℝ) / 2 := by
        rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by norm_num)]; norm_num
      rw [this]; field_simp; try ring
    · rw [if_neg (by omega)]
      have : ((t / 2 : ℕ) : ℝ) = ((t : ℝ) - 1) / 2 := by
        have h2 : t = 2 * (t / 2) + 1 := by omega
        have : (t : ℝ) = 2 * ((t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        linarith
      rw [this]; field_simp; try ring
  · intro j hj
    rw [hrow j]
    have hKA := hK (t + 1) j; have hKB := hK (t + p) j; have hKC := hK (t + d) j
    have nA : 0 ≤ K (t + 1) j * A := mul_nonneg hKA hApos.le
    have nB : 0 ≤ K (t + p) j * B := mul_nonneg hKB hBnn
    have nC : 0 ≤ K (t + d) j * (1 / g) := mul_nonneg hKC (by positivity)
    rcases Nat.lt_or_ge j t with hjt | hjt
    · have := hinit.1 j hjt; linarith
    rcases hjt.lt_or_eq with hjt | hjt
    · -- tail rows j = t + s
      obtain ⟨s, rfl⟩ : ∃ s, j = t + s := ⟨j - t, by omega⟩
      have hs1 : 1 ≤ s := by omega
      have hsd : s ≤ d := by omega
      have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      have hsdR : (s : ℝ) ≤ d := by exact_mod_cast hsd
      have h0 := hiwnn (t + s)
      rcases le_total s p with hsp | hsp
      · have hsp' : (s : ℝ) ≤ p := by exact_mod_cast hsp
        have e1 := hA1 s hs1 hsp
        have e2 := hB1 s hs1 hsp
        have t1 : ((d : ℝ) + p - 2 * s) * A ≤ K (t + 1) (t + s) * A :=
          mul_le_mul_of_nonneg_right e1 hApos.le
        have t2 : (((d : ℝ) - p) * s) * B ≤ K (t + p) (t + s) * B :=
          mul_le_mul_of_nonneg_right e2 hBnn
        -- the linear function of s is at least one at both ends
        have key : 1 ≤ ((d : ℝ) + p) * A + (g * B - 2 * A) * s := by
          apply lin_interp (p := (p : ℝ)) _ _ hsR hsp'
          · have : ((d : ℝ) + p) * A + (g * B - 2 * A) = (d + p - 2) * A + g * B := by ring
            have hAm : ((d : ℝ) + p - 2) * A = 1 := by rw [hA, mul_one_div, div_self (by linarith)]
            rw [this, hAm]; nlinarith [mul_nonneg hgpos.le hBnn]
          · have e : ((d : ℝ) + p) * A + (g * B - 2 * A) * p = (d - p) * A + g * B * p := by ring
            rw [e, hB]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have : g * ((1 / g - A) / p) * p = 1 - g * A := by field_simp
            rw [this, ← hg]; nlinarith
        have : ((d : ℝ) + p - 2 * s) * A + (((d : ℝ) - p) * s) * B =
            ((d : ℝ) + p) * A + (g * B - 2 * A) * s := by rw [hg]; ring
        rw [hs (t + 1), hs (t + p)] at *
        linarith
      · have hsp' : (p : ℝ) ≤ s := by exact_mod_cast hsp
        have e1 := hA2 s hsp hsd
        have e2 := hB2 s hsp hsd
        have e3 := hC2 s hsp hsd
        have t1 : ((d : ℝ) - s) * A ≤ K (t + 1) (t + s) * A := mul_le_mul_of_nonneg_right e1 hApos.le
        have t2 : ((p : ℝ) * (d - s)) * B ≤ K (t + p) (t + s) * B := mul_le_mul_of_nonneg_right e2 hBnn
        have t3 : ((s : ℝ) - p) * (1 / g) ≤ K (t + d) (t + s) * (1 / g) :=
          mul_le_mul_of_nonneg_right e3 (by positivity)
        have key : ((d : ℝ) - s) * A + ((p : ℝ) * (d - s)) * B + ((s : ℝ) - p) * (1 / g) = 1 := by
          rw [hB]; have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hg0 : g ≠ 0 := hgpos.ne'
          field_simp; rw [hg]; ring
        rw [hs (t + 1), hs (t + p), hs (t + d)] at *
        linarith
    · -- row t: half from the initial weights, half from A
      subst hjt
      have h1 := hinit.2
      have : 1 / 2 ≤ K (t + 1) t * A := by
        rw [hs]; nlinarith [hApos]
      linarith

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15f
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Rows of the initial weights, including the empty case `t = 0`. -/
lemma iw_rows' {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (htr : t < r)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : 1 ≤ t → (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    {w0 : ℝ} (hw0 : w0 = if t % 2 = 0 then (1 : ℝ) / k - 1 / (2 * d) else (1 : ℝ) / k) :
    (∀ j < t, 1 ≤ ∑ i ∈ range r, K i j * iw d t w0 i) ∧
      1 / 2 ≤ ∑ i ∈ range r, K i t * iw d t w0 i := by
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    have hz : ∀ i ∈ range r, K i 0 * iw d 0 w0 i = if i = 0 then K 0 0 * w0 else 0 := by
      intro i _; unfold iw; split_ifs with h1 h2 <;> first | omega | (subst h1; ring) | ring
    rw [sum_congr rfl hz, sum_ite_eq' (range r) 0, if_pos (by simp; omega)]
    rw [hw0, if_pos (by norm_num)]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
    have e : K 0 0 * (1 / k - 1 / (2 * d)) = K 0 0 / k * (1 - k / (2 * d)) := by
      field_simp
    rw [e]
    have h1 : 1 ≤ K 0 0 / k := by rw [le_div_iff₀ hkR]; linarith
    have h2 : 1 / 2 ≤ 1 - (k : ℝ) / (2 * d) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have : (k : ℝ) / (2 * d) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    nlinarith
  · apply iw_rows hK hs hd hk hkd ht htr h00 (h01 ht) hdiag hadj
    rw [hw0]; split_ifs with h
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl rfl

lemma iw_total {d k t r : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (htr : t ≤ r) (hr : 1 ≤ r) {w0 : ℝ}
    (hw0 : w0 = if t % 2 = 0 then (1 : ℝ) / k - 1 / (2 * d) else (1 : ℝ) / k) :
    ∑ i ∈ range r, iw d t w0 i = 1 / k + ((t : ℝ) - 1) / (2 * d) := by
  rw [iw_sum htr hr, hw0]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [if_pos h]
    have : ((t / 2 : ℕ) : ℝ) = (t : ℝ) / 2 := by
      rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by norm_num)]; norm_num
    rw [this]; field_simp; try ring
  · rw [if_neg (by omega)]
    have : ((t / 2 : ℕ) : ℝ) = ((t : ℝ) - 1) / 2 := by
      have h2 : t = 2 * (t / 2) + 1 := by omega
      have : (t : ℝ) = 2 * ((t / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      linarith
    rw [this]; field_simp; try ring

lemma iw_w0_nonneg {d k t : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) {w0 : ℝ}
    (hw0 : w0 = if t % 2 = 0 then (1 : ℝ) / k - 1 / (2 * d) else (1 : ℝ) / k) : 0 ≤ w0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  rw [hw0]; split_ifs
  · rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · positivity

/-- Initial weights followed by three point masses at `t + 1`, `t + e₂`, `t + e₃`. -/
lemma Cov.tail3 {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t r e₂ e₃ : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (htr : t + 1 < r)
    (he₂ : t + e₂ < r) (he₃ : t + e₃ < r)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : 1 ≤ t → (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hhalf : (if t = 0 then (k : ℝ) / (2 * d) else 1 / 2) ≤ c₁ * K (t + 1) t)
    (hrow : ∀ s, 1 ≤ s → t + s < r →
      1 ≤ c₁ * K (t + 1) (t + s) + c₂ * K (t + e₂) (t + s) + c₃ * K (t + e₃) (t + s)) :
    Cov K r (1 / k + ((t : ℝ) - 1) / (2 * d) + c₁ + c₂ + c₃) := by
  set w0 : ℝ := if t % 2 = 0 then (1 : ℝ) / k - 1 / (2 * d) else (1 : ℝ) / k with hw0
  have hw0nn := iw_w0_nonneg (t := t) hd hk hkd hw0
  set w : ℕ → ℝ := fun i => iw d t w0 i + pm (t + 1) c₁ i + pm (t + e₂) c₂ i + pm (t + e₃) c₃ i
    with hw
  have hwnn : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    have := iw_nonneg (d := d) (t := t) hw0nn i
    have := pm_nonneg (p := t + 1) hc₁ i
    have := pm_nonneg (p := t + e₂) hc₂ i
    have := pm_nonneg (p := t + e₃) hc₃ i
    linarith
  have hrow' : ∀ j, ∑ i ∈ range r, K i j * w i = ∑ i ∈ range r, K i j * iw d t w0 i +
      K (t + 1) j * c₁ + K (t + e₂) j * c₂ + K (t + e₃) j * c₃ := by
    intro j; simp only [hw]
    exact row3 (fun i => K i j) (iw d t w0) htr he₂ he₃ c₁ c₂ c₃
  have hinit := iw_rows' (K := K) hK hs (d := d) (k := k) (t := t) (r := r) hd hk hkd (by omega)
    h00 h01 hdiag hadj hw0
  have hiwnn : ∀ j, 0 ≤ ∑ i ∈ range r, K i j * iw d t w0 i := fun j =>
    sum_nonneg (fun i _ => mul_nonneg (hK _ _) (iw_nonneg hw0nn i))
  refine ⟨w, fun i _ => hwnn i, le_of_eq ?_, ?_⟩
  · simp only [hw, sum_add_distrib]
    rw [iw_total hd hk (by omega) (by omega) hw0, pm_sum htr, pm_sum he₂, pm_sum he₃]
  · intro j hj
    rw [hrow' j]
    have nA : 0 ≤ K (t + 1) j * c₁ := mul_nonneg (hK _ _) hc₁
    have nB : 0 ≤ K (t + e₂) j * c₂ := mul_nonneg (hK _ _) hc₂
    have nC : 0 ≤ K (t + e₃) j * c₃ := mul_nonneg (hK _ _) hc₃
    rcases Nat.lt_or_ge j t with hjt | hjt
    · have := hinit.1 j hjt; linarith
    rcases hjt.lt_or_eq with hjt | hjt
    · obtain ⟨s, rfl⟩ : ∃ s, j = t + s := ⟨j - t, by omega⟩
      have := hrow s (by omega) hj
      have := hiwnn (t + s)
      linarith
    · subst hjt
      rcases Nat.eq_zero_or_pos t with hj0 | hj0
      · subst hj0
        rw [if_pos rfl] at hhalf
        have hz : ∀ i ∈ range r, K i 0 * iw d 0 w0 i = if i = 0 then K 0 0 * w0 else 0 := by
          intro i _; unfold iw; split_ifs with h1 h2 <;> first | omega | (subst h1; ring) | ring
        rw [sum_congr rfl hz, sum_ite_eq' (range r) 0, if_pos (by simp; omega)]
        rw [hw0, if_pos (by norm_num)]
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk
        have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
        have e : K 0 0 * (1 / k - 1 / (2 * d)) = K 0 0 / k * (1 - k / (2 * d)) := by
          field_simp
        have h1 : 1 ≤ K 0 0 / k := by rw [le_div_iff₀ hkR]; linarith
        have h2 : 0 ≤ 1 - (k : ℝ) / (2 * d) := by
          have : (k : ℝ) / (2 * d) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have : 1 - (k : ℝ) / (2 * d) ≤ K 0 0 / k * (1 - k / (2 * d)) := by nlinarith
        simp only [Nat.zero_add] at nA hhalf
        rw [e]; nlinarith
      · rw [if_neg (by omega)] at hhalf
        have := hinit.2
        linarith

end OMA.P_arxiv_2212_03571_c2

namespace OMA.P_arxiv_2212_03571_c2.RD

open Finset Classical

variable (R : RD)

/-- A covering certificate on the cut indices `a, ..., a + r - 1` gives a block estimate
(the slack `W - ∑ w` is put on the first cut, so no sign of `μ` is needed). -/
lemma Bnd_of_Cov {a r : ℕ} {W : ℝ} (ha : 1 ≤ a) (hr : a + r ≤ R.n) (hr0 : 0 < r)
    (h : Cov (fun i j => R.K (a + i) (a + j)) r W) : R.Bnd a (a + r) W := by
  obtain ⟨w, hw, hsum, hcov⟩ := h
  set w' : ℕ → ℝ := fun i => w i + pm 0 (W - ∑ i ∈ range r, w i) i with hw'
  have e : ∀ f : ℕ → ℝ, ∑ i ∈ Ico a (a + r), f i = ∑ i ∈ range r, f (a + i) := by
    intro f; rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hpm : ∀ i, 0 ≤ pm 0 (W - ∑ i ∈ range r, w i) i := fun i => pm_nonneg (by linarith) i
  have hb := R.Bnd_of_cert ha hr (fun i => w' (i - a))
    (fun i hi => by
      simp only [mem_Ico] at hi; simp only [hw']
      have := hw _ (by omega : i - a < r); have := hpm (i - a); linarith)
    (fun j hj => by
      simp only [mem_Ico] at hj
      rw [e]
      have := hcov (j - a) (by omega)
      simp only [Nat.add_sub_cancel_left]
      have hj' : a + (j - a) = j := by omega
      simp only [hj'] at this
      have hle : ∑ i ∈ range r, R.K (a + i) j * w i ≤ ∑ i ∈ range r, R.K (a + i) j * w' i := by
        apply sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (R.K_nonneg _ _)
        simp only [hw']; linarith [hpm i]
      linarith)
  have hs : ∑ i ∈ Ico a (a + r), w' (i - a) = W := by
    rw [e]; simp only [Nat.add_sub_cancel_left, hw', sum_add_distrib]
    rw [pm_sum hr0]; ring
  rw [hs] at hb; exact hb

end OMA.P_arxiv_2212_03571_c2.RD
end

-- Part S15g
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Abdi–Ghorbani interval ending at a single small cut of size `l ≥ 4`: relative cuts
`0, ..., t + d - 1`, the right recorded cut `t + d` lies outside. -/
lemma Cov.singleL {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t l : ℕ} (hd : 6 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hl : 4 ≤ l) (hld : l + 2 ≤ d)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : 1 ≤ t → (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    (ha : ∀ s, 1 ≤ s → s + 3 ≤ d → 2 * ((d : ℝ) - s) - l ≤ K (t + 1) (t + s))
    (hb : ∀ s, 1 ≤ s → s + 3 ≤ d → 2 * (1 + (s : ℝ)) - l ≤ K (t + (d - 2)) (t + s))
    (hc : 2 * (d : ℝ) - 2 - l ≤ K (t + (d - 2)) (t + (d - 2)))
    (hd' : 2 * (d : ℝ) - 2 - l ≤ 2 * K (t + (d - 2)) (t + (d - 1)))
    (he : (d : ℝ) ≤ K (t + (d - 1)) (t + (d - 1)))
    (hhalf : (if t = 0 then (k : ℝ) / (2 * d) else 1 / 2) ≤
      1 / (2 * ((d : ℝ) - l + 1)) * K (t + 1) t) :
    Cov K (t + d) (1 / k + ((t : ℝ) - 1) / (2 * d) + 1 / (2 * ((d : ℝ) - l + 1)) +
      1 / (2 * ((d : ℝ) - l + 1)) + 1 / (2 * d)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hlR : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hldR : (l : ℝ) + 2 ≤ d := by exact_mod_cast hld
  set H : ℝ := 2 * ((d : ℝ) - l + 1) with hH
  have hHpos : 0 < H := by rw [hH]; linarith
  have hc1 : 0 ≤ 1 / H := by positivity
  have hc3 : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
  refine Cov.tail3 (e₂ := d - 2) (e₃ := d - 1) hK hs (by omega) hk hkd (by omega) (by omega)
    (by omega) h00 h01 hdiag hadj hc1 hc1 hc3 ?_ ?_
  · exact hhalf
  · intro s hs1 hsr
    have n1 := mul_nonneg hc1 (hK (t + 1) (t + s))
    have n2 := mul_nonneg hc1 (hK (t + (d - 2)) (t + s))
    have n3 := mul_nonneg hc3 (hK (t + (d - 1)) (t + s))
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    rcases Nat.lt_or_ge (s + 3) (d + 1) with hs3 | hs3
    · -- s ≤ d - 3
      have a1 := mul_le_mul_of_nonneg_left (ha s hs1 (by omega)) hc1
      have hsd : (s : ℝ) + 3 ≤ d := by exact_mod_cast (show s + 3 ≤ d by omega)
      by_cases hcase : (l : ℝ) ≤ 2 * (1 + (s : ℝ))
      · have a2 := mul_le_mul_of_nonneg_left (hb s hs1 (by omega)) hc1
        have : 1 / H * (2 * ((d : ℝ) - s) - l) + 1 / H * (2 * (1 + (s : ℝ)) - l) = 1 := by
          rw [← mul_add, one_div_mul_eq_div, div_eq_one_iff_eq hHpos.ne', hH]; ring
        linarith
      · replace hcase := not_le.mp hcase
        have : 1 ≤ 1 / H * (2 * ((d : ℝ) - s) - l) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hHpos, hH]; linarith
        linarith
    · rcases Nat.lt_or_ge (s + 2) (d + 1) with hs2 | hs2
      · -- s = d - 2
        have hsd : s = d - 2 := by omega
        subst hsd
        have a2 := mul_le_mul_of_nonneg_left hc hc1
        have : 1 ≤ 1 / H * (2 * (d : ℝ) - 2 - l) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hHpos, hH]; linarith
        linarith
      · -- s = d - 1
        have hsd : s = d - 1 := by omega
        subst hsd
        have a2 := mul_le_mul_of_nonneg_left hd' hc1
        have a3 := mul_le_mul_of_nonneg_left he hc3
        have h3 : 1 / (2 * (d : ℝ)) * d = 1 / 2 := by field_simp
        have h2 : 1 / 2 ≤ 1 / H * K (t + (d - 2)) (t + (d - 1)) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hHpos, hH]; linarith
        linarith

/-- Abdi–Ghorbani interval ending at a single small cut of size two. -/
lemma Cov.singleTwo {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t : ℕ} (hd : 6 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : 1 ≤ t → (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    (ha : ∀ s, 1 ≤ s → s + 2 ≤ d → 2 * ((d : ℝ) - s) - 2 ≤ K (t + 1) (t + s))
    (hb : ∀ s, 1 ≤ s → s + 2 ≤ d → 2 * (s : ℝ) ≤ K (t + (d - 2)) (t + s))
    (hc : ∀ s, 1 ≤ s → s + 2 ≤ d → (s : ℝ) ≤ K (t + (d - 1)) (t + s))
    (hd' : 1 ≤ K (t + 1) (t + (d - 1)))
    (he : (d : ℝ) - 2 ≤ K (t + (d - 2)) (t + (d - 1)))
    (hf : (d : ℝ) ≤ K (t + (d - 1)) (t + (d - 1)))
    (hhalf : (if t = 0 then (k : ℝ) / (2 * d) else 1 / 2) ≤
      1 / (2 * ((d : ℝ) - 2)) * K (t + 1) t) :
    Cov K (t + d) (1 / k + ((t : ℝ) - 1) / (2 * d) + 1 / (2 * ((d : ℝ) - 2)) +
      5 / (2 * ((d : ℝ) - 2) * (d + 2)) + ((d : ℝ) - 3) / (((d : ℝ) - 2) * (d + 2))) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hd2' : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hc1 : 0 ≤ 1 / (2 * ((d : ℝ) - 2)) := by positivity
  have hc2 : 0 ≤ 5 / (2 * ((d : ℝ) - 2) * (d + 2)) := by positivity
  have hc3 : 0 ≤ ((d : ℝ) - 3) / (((d : ℝ) - 2) * (d + 2)) := by
    apply div_nonneg (by linarith) (by positivity)
  refine Cov.tail3 (e₂ := d - 2) (e₃ := d - 1) hK hs (by omega) hk hkd (by omega) (by omega)
    (by omega) h00 h01 hdiag hadj hc1 hc2 hc3 ?_ ?_
  · exact hhalf
  · intro s hs1 hsr
    have n1 := mul_nonneg hc1 (hK (t + 1) (t + s))
    have n2 := mul_nonneg hc2 (hK (t + (d - 2)) (t + s))
    have n3 := mul_nonneg hc3 (hK (t + (d - 1)) (t + s))
    rcases Nat.lt_or_ge (s + 2) (d + 1) with hs2 | hs2
    · have a1 := mul_le_mul_of_nonneg_left (ha s hs1 (by omega)) hc1
      have a2 := mul_le_mul_of_nonneg_left (hb s hs1 (by omega)) hc2
      have a3 := mul_le_mul_of_nonneg_left (hc s hs1 (by omega)) hc3
      have e : 1 / (2 * ((d : ℝ) - 2)) * (2 * ((d : ℝ) - s) - 2) +
          5 / (2 * ((d : ℝ) - 2) * (d + 2)) * (2 * (s : ℝ)) +
          ((d : ℝ) - 3) / (((d : ℝ) - 2) * (d + 2)) * (s : ℝ) = 1 + 1 / ((d : ℝ) - 2) := by
        field_simp; ring
      have : 0 ≤ 1 / ((d : ℝ) - 2) := by positivity
      linarith
    · have hsd : s = d - 1 := by omega
      subst hsd
      have a1 := mul_le_mul_of_nonneg_left hd' hc1
      have a2 := mul_le_mul_of_nonneg_left he hc2
      have a3 := mul_le_mul_of_nonneg_left hf hc3
      have e : 1 / (2 * ((d : ℝ) - 2)) * 1 + 5 / (2 * ((d : ℝ) - 2) * (d + 2)) * ((d : ℝ) - 2) +
          ((d : ℝ) - 3) / (((d : ℝ) - 2) * (d + 2)) * d = 1 := by
        field_simp; ring
      linarith

/-- Abdi–Ghorbani interval ending at a pair of small cuts `g, l` with `g + l ≥ d + 2`:
relative cuts `0, ..., t + d`; the cut `t + d` has size `g`, the outside cut `t + d + 1`
has size `l`. -/
lemma Cov.pairNS {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    {d k t g l : ℕ} (hd : 6 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hg : 2 ≤ g) (hl : 2 ≤ l)
    (hgd : g + 2 ≤ d) (hld : l + 2 ≤ d) (hgl : d + 2 ≤ g + l)
    (h00 : (k : ℝ) ≤ K 0 0) (h01 : 1 ≤ t → (k : ℝ) ≤ 2 * K 0 1)
    (hdiag : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ K i i)
    (hadj : ∀ i, 1 ≤ i → i < t → (d : ℝ) ≤ 2 * K i (i + 1))
    (ha : ∀ s, 1 ≤ s → s + 1 ≤ d → 2 * ((d : ℝ) - s) - g ≤ K (t + 1) (t + s))
    (hb : ∀ s, 1 ≤ s → s + 1 ≤ d → 2 * (s : ℝ) - l ≤ K (t + (d - 1)) (t + s))
    (hc : (d : ℝ) - 2 - l + g ≤ 2 * K (t + (d - 1)) (t + d))
    (hd' : (g : ℝ) ≤ K (t + d) (t + d))
    (hhalf : (if t = 0 then (k : ℝ) / (2 * d) else 1 / 2) ≤
      1 / (2 * (d : ℝ) - g - l) * K (t + 1) t) :
    Cov K (t + d + 1) (1 / k + ((t : ℝ) - 1) / (2 * d) + 1 / (2 * (d : ℝ) - g - l) +
      1 / (2 * (d : ℝ) - g - l) + ((d : ℝ) - g) / (g * (2 * (d : ℝ) - g - l))) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hgdR : (g : ℝ) + 2 ≤ d := by exact_mod_cast hgd
  have hldR : (l : ℝ) + 2 ≤ d := by exact_mod_cast hld
  have hglR : (d : ℝ) + 2 ≤ g + l := by exact_mod_cast hgl
  set H : ℝ := 2 * (d : ℝ) - g - l with hH
  have hHpos : 0 < H := by rw [hH]; linarith
  have hc1 : 0 ≤ 1 / H := by positivity
  have hc3 : 0 ≤ ((d : ℝ) - g) / (g * H) := by
    apply div_nonneg (by linarith) (by positivity)
  refine Cov.tail3 (e₂ := d - 1) (e₃ := d) hK hs (by omega) hk hkd (by omega) (by omega)
    (by omega) h00 h01 hdiag hadj hc1 hc1 hc3 ?_ ?_
  · exact hhalf
  · intro s hs1 hsr
    have n1 := mul_nonneg hc1 (hK (t + 1) (t + s))
    have n2 := mul_nonneg hc1 (hK (t + (d - 1)) (t + s))
    have n3 := mul_nonneg hc3 (hK (t + d) (t + s))
    rcases Nat.lt_or_ge (s + 1) (d + 1) with hs2 | hs2
    · have a1 := mul_le_mul_of_nonneg_left (ha s hs1 (by omega)) hc1
      by_cases hcase : (l : ℝ) ≤ 2 * (s : ℝ)
      · have a2 := mul_le_mul_of_nonneg_left (hb s hs1 (by omega)) hc1
        have : 1 / H * (2 * ((d : ℝ) - s) - g) + 1 / H * (2 * (s : ℝ) - l) = 1 := by
          rw [← mul_add, one_div_mul_eq_div, div_eq_one_iff_eq hHpos.ne', hH]; ring
        linarith
      · replace hcase := not_le.mp hcase
        have : 1 ≤ 1 / H * (2 * ((d : ℝ) - s) - g) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hHpos, hH]; linarith
        linarith
    · have hsd : s = d := by omega
      subst s
      have a2 := mul_le_mul_of_nonneg_left hc hc1
      have a3 := mul_le_mul_of_nonneg_left hd' hc3
      have e3 : ((d : ℝ) - g) / (g * H) * g = ((d : ℝ) - g) / H := by
        field_simp
      have h2 : ((d : ℝ) - l) ≤ K (t + (d - 1)) (t + d) := by linarith
      have a2' := mul_le_mul_of_nonneg_left h2 hc1
      have e : 1 / H * ((d : ℝ) - l) + ((d : ℝ) - g) / H = 1 := by
        rw [one_div_mul_eq_div, ← add_div, div_eq_one_iff_eq hHpos.ne', hH]; ring
      linarith

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15h
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- Four point masses. -/
lemma Cov.pts4 {K : ℕ → ℕ → ℝ} {r e₁ e₂ e₃ e₄ : ℕ} (h₁ : e₁ < r) (h₂ : e₂ < r) (h₃ : e₃ < r)
    (h₄ : e₄ < r) {c₁ c₂ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hrow : ∀ j < r, 1 ≤ c₁ * K e₁ j + c₂ * K e₂ j + c₃ * K e₃ j + c₄ * K e₄ j) :
    Cov K r (c₁ + c₂ + c₃ + c₄) := by
  refine ⟨fun i => pm e₁ c₁ i + pm e₂ c₂ i + pm e₃ c₃ i + pm e₄ c₄ i, fun i _ => ?_, ?_, ?_⟩
  · have := pm_nonneg (p := e₁) hc₁ i; have := pm_nonneg (p := e₂) hc₂ i
    have := pm_nonneg (p := e₃) hc₃ i; have := pm_nonneg (p := e₄) hc₄ i
    linarith
  · simp only [sum_add_distrib]; rw [pm_sum h₁, pm_sum h₂, pm_sum h₃, pm_sum h₄]
  · intro j hj
    have e := row3 (fun i => K i j) (pm e₁ c₁) h₂ h₃ h₄ c₂ c₃ c₄
    rw [e, pm_row h₁]
    have := hrow j hj
    linarith

/-- Shortest separator interval, weights `w0, 1/(p g), 1/g` at `0, p, d` (`g + p = d`). -/
lemma Cov.sepGen {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {d p : ℕ} (hp : 2 ≤ p) (hpd : p + 2 ≤ d) {w0 : ℝ} (hw0 : 0 ≤ w0)
    (h0 : 1 ≤ K 0 0 * w0)
    (hlow : ∀ j, 1 ≤ j → j < p → 1 - (j : ℝ) / p ≤ K 0 j * w0)
    (hP1 : ∀ j, 1 ≤ j → j ≤ p → ((d : ℝ) - p) * j ≤ K p j)
    (hP2 : ∀ j, p ≤ j → j ≤ d → (p : ℝ) * (d - j) ≤ K p j)
    (hD : ∀ j, p ≤ j → j ≤ d → (j : ℝ) - p ≤ K d j) :
    Cov K (d + 1) (w0 + 1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p) + 0) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpdR : (p : ℝ) + 2 ≤ d := by exact_mod_cast hpd
  have hg : (0 : ℝ) < (d : ℝ) - p := by linarith
  have hc2 : 0 ≤ 1 / (p * ((d : ℝ) - p)) := by positivity
  have hc3 : 0 ≤ 1 / ((d : ℝ) - p) := by positivity
  apply Cov.pts4 (e₁ := 0) (e₂ := p) (e₃ := d) (e₄ := 0) (by omega) (by omega) (by omega)
    (by omega) hw0 hc2 hc3 le_rfl
  intro j hj
  have n1 := mul_nonneg hw0 (hK 0 j)
  have n2 := mul_nonneg hc2 (hK p j)
  have n3 := mul_nonneg hc3 (hK d j)
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0; nlinarith
  rcases Nat.lt_or_ge j p with hjp | hjp
  · have a1 := hlow j hj0 hjp
    have a2 := mul_le_mul_of_nonneg_left (hP1 j hj0 hjp.le) hc2
    have e : 1 / (p * ((d : ℝ) - p)) * (((d : ℝ) - p) * j) = (j : ℝ) / p := by
      field_simp
    nlinarith
  · have a2 := mul_le_mul_of_nonneg_left (hP2 j hjp (by omega)) hc2
    have a3 := mul_le_mul_of_nonneg_left (hD j hjp (by omega)) hc3
    have e : 1 / (p * ((d : ℝ) - p)) * ((p : ℝ) * (d - j)) + 1 / ((d : ℝ) - p) * ((j : ℝ) - p)
        = 1 := by
      field_simp; ring
    nlinarith

/-- Shortest separator interval with `4 ≤ p ≤ d - 4` and a left cut `k ≥ p`: weights
`1/k, δ (p - 1)/(k p g), 1/(p g), 1/g` at `0, 1, p, d` with `δ = k - p`. -/
lemma Cov.sepCodex {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {d p k : ℕ} (hp : 4 ≤ p) (hpd : p + 4 ≤ d) (hkp : p ≤ k) (hkd : k ≤ d)
    (h00 : (k : ℝ) ≤ K 0 0)
    (hlow : ∀ j, 1 ≤ j → j < p → (p : ℝ) - j ≤ K 0 j)
    (hone : ∀ j, 1 ≤ j → j < p → (d : ℝ) - 2 * j + p ≤ K 1 j)
    (hP1 : ∀ j, 1 ≤ j → j ≤ p → ((d : ℝ) - p) * j ≤ K p j)
    (hP2 : ∀ j, p ≤ j → j ≤ d → (p : ℝ) * (d - j) ≤ K p j)
    (hD : ∀ j, p ≤ j → j ≤ d → (j : ℝ) - p ≤ K d j) :
    Cov K (d + 1) (1 / k + ((k : ℝ) - p) * (p - 1) / (k * p * ((d : ℝ) - p)) +
      1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p)) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hpdR : (p : ℝ) + 4 ≤ d := by exact_mod_cast hpd
  have hkpR : (p : ℝ) ≤ k := by exact_mod_cast hkp
  have hk0 : (0 : ℝ) < k := by linarith
  have hg : (0 : ℝ) < (d : ℝ) - p := by linarith
  have hc1 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hc2 : 0 ≤ ((k : ℝ) - p) * (p - 1) / (k * p * ((d : ℝ) - p)) := by
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hc3 : 0 ≤ 1 / (p * ((d : ℝ) - p)) := by positivity
  have hc4 : 0 ≤ 1 / ((d : ℝ) - p) := by positivity
  apply Cov.pts4 (e₁ := 0) (e₂ := 1) (e₃ := p) (e₄ := d) (by omega) (by omega) (by omega)
    (by omega) hc1 hc2 hc3 hc4
  intro j hj
  have n1 := mul_nonneg hc1 (hK 0 j)
  have n2 := mul_nonneg hc2 (hK 1 j)
  have n3 := mul_nonneg hc3 (hK p j)
  have n4 := mul_nonneg hc4 (hK d j)
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    have := mul_le_mul_of_nonneg_left h00 hc1
    have e : 1 / (k : ℝ) * k = 1 := by field_simp
    linarith
  rcases Nat.lt_or_ge j p with hjp | hjp
  · have a1 := mul_le_mul_of_nonneg_left (hlow j hj0 hjp) hc1
    have a2 := mul_le_mul_of_nonneg_left (hone j hj0 hjp) hc2
    have a3 := mul_le_mul_of_nonneg_left (hP1 j hj0 hjp.le) hc3
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have hjpR : (j : ℝ) + 1 ≤ p := by exact_mod_cast hjp
    -- (d - 2 j + p)(p - 1) ≥ (p - j)(d - p) on 1 ≤ j ≤ p - 1
    have key : ((p : ℝ) - j) * ((d : ℝ) - p) ≤ ((d : ℝ) - 2 * j + p) * (p - 1) := by
      nlinarith
    have hsum : 1 ≤ 1 / (k : ℝ) * ((p : ℝ) - j) +
        ((k : ℝ) - p) * (p - 1) / (k * p * ((d : ℝ) - p)) * ((d : ℝ) - 2 * j + p) +
        1 / (p * ((d : ℝ) - p)) * (((d : ℝ) - p) * j) := by
      have e : 1 / (k : ℝ) * ((p : ℝ) - j) +
          ((k : ℝ) - p) * (p - 1) / (k * p * ((d : ℝ) - p)) * ((d : ℝ) - 2 * j + p) +
          1 / (p * ((d : ℝ) - p)) * (((d : ℝ) - p) * j) - 1 =
          ((k : ℝ) - p) * (((d : ℝ) - 2 * j + p) * (p - 1) - ((p : ℝ) - j) * ((d : ℝ) - p)) /
            (k * p * ((d : ℝ) - p)) := by
        field_simp; ring
      have : 0 ≤ ((k : ℝ) - p) * (((d : ℝ) - 2 * j + p) * (p - 1) - ((p : ℝ) - j) * ((d : ℝ) - p)) /
          (k * p * ((d : ℝ) - p)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    linarith
  · have a3 := mul_le_mul_of_nonneg_left (hP2 j hjp (by omega)) hc3
    have a4 := mul_le_mul_of_nonneg_left (hD j hjp (by omega)) hc4
    have e : 1 / (p * ((d : ℝ) - p)) * ((p : ℝ) * (d - j)) + 1 / ((d : ℝ) - p) * ((j : ℝ) - p)
        = 1 := by
      field_simp; ring
    linarith

/-- Shortest separator interval between a left separator pair `(2, d - 2)` and a right
separator pair `(d - 2, 2)`. -/
lemma Cov.sepMixed {K : ℕ → ℕ → ℝ} (hK : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) {d : ℕ} (hd : 6 ≤ d)
    (h00 : (d : ℝ) - 2 ≤ K 0 0) (h01 : (d : ℝ) - 3 ≤ K 0 1)
    (hL0 : ∀ j, 2 ≤ j → j + 2 ≤ d → (d : ℝ) - 2 - j ≤ K 0 j)
    (hL1 : ∀ j, 2 ≤ j → j + 2 ≤ d → 2 * (d : ℝ) - 2 - 2 * j ≤ K 1 j)
    (h11 : 2 * (d : ℝ) - 4 ≤ K 1 1) (h1r : 1 ≤ K (d - 1) 1)
    (hR1 : ∀ j, 2 ≤ j → j + 2 ≤ d → 2 * (j : ℝ) - 2 ≤ K (d - 1) j)
    (hR0 : ∀ j, 2 ≤ j → j + 2 ≤ d → (j : ℝ) - 2 ≤ K d j)
    (hdd : (d : ℝ) - 2 ≤ K d d) (hd1 : (d : ℝ) - 3 ≤ K (d - 1) d)
    (hee : 2 * (d : ℝ) - 4 ≤ K (d - 1) (d - 1)) (hl1 : 1 ≤ K 1 (d - 1)) :
    Cov K (d + 1) (((d : ℝ) - 1) / ((d : ℝ) ^ 2 - d - 4) + 2 / ((d : ℝ) ^ 2 - d - 4) +
      2 / ((d : ℝ) ^ 2 - d - 4) + ((d : ℝ) - 1) / ((d : ℝ) ^ 2 - d - 4)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  set Q : ℝ := (d : ℝ) ^ 2 - d - 4 with hQ
  have hQpos : 0 < Q := by rw [hQ]; nlinarith
  have hcA : 0 ≤ ((d : ℝ) - 1) / Q := div_nonneg (by linarith) hQpos.le
  have hcB : 0 ≤ 2 / Q := by positivity
  apply Cov.pts4 (e₁ := 0) (e₂ := 1) (e₃ := d - 1) (e₄ := d) (by omega) (by omega) (by omega)
    (by omega) hcA hcB hcB hcA
  intro j hj
  have n1 := mul_nonneg hcA (hK 0 j)
  have n2 := mul_nonneg hcB (hK 1 j)
  have n3 := mul_nonneg hcB (hK (d - 1) j)
  have n4 := mul_nonneg hcA (hK d j)
  -- every row: the four bounds sum to at least Q
  have fin : ∀ x₁ x₂ x₃ x₄ : ℝ, x₁ ≤ K 0 j → x₂ ≤ K 1 j → x₃ ≤ K (d - 1) j → x₄ ≤ K d j →
      Q ≤ ((d : ℝ) - 1) * x₁ + 2 * x₂ + 2 * x₃ + ((d : ℝ) - 1) * x₄ →
      1 ≤ ((d : ℝ) - 1) / Q * K 0 j + 2 / Q * K 1 j + 2 / Q * K (d - 1) j +
        ((d : ℝ) - 1) / Q * K d j := by
    intro x₁ x₂ x₃ x₄ b₁ b₂ b₃ b₄ hsum
    have e : ((d : ℝ) - 1) / Q * K 0 j + 2 / Q * K 1 j + 2 / Q * K (d - 1) j +
        ((d : ℝ) - 1) / Q * K d j =
        (((d : ℝ) - 1) * K 0 j + 2 * K 1 j + 2 * K (d - 1) j + ((d : ℝ) - 1) * K d j) / Q := by
      field_simp
    rw [e, le_div_iff₀ hQpos, one_mul]
    have : ((d : ℝ) - 1) * x₁ ≤ ((d : ℝ) - 1) * K 0 j := mul_le_mul_of_nonneg_left b₁ (by linarith)
    have : ((d : ℝ) - 1) * x₄ ≤ ((d : ℝ) - 1) * K d j := mul_le_mul_of_nonneg_left b₄ (by linarith)
    linarith
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · refine fin ((d : ℝ) - 2) ((d : ℝ) - 3) 0 0 h00 (by linarith [hs 1 0]) (hK _ _) (hK _ _) ?_
      rw [hQ]; nlinarith
    · exact fin _ _ _ 0 h01 h11 h1r (hK _ _) (by rw [hQ]; nlinarith)
  rcases Nat.lt_or_ge (j + 2) (d + 1) with hjd | hjd
  · have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    exact fin _ _ _ _ (hL0 j hj2 (by omega)) (hL1 j hj2 (by omega)) (hR1 j hj2 (by omega))
      (hR0 j hj2 (by omega)) (by rw [hQ]; nlinarith)
  · rcases Nat.lt_or_ge j d with hjd' | hjd'
    · have hjv : j = d - 1 := by omega
      subst hjv
      exact fin 0 1 (2 * (d : ℝ) - 4) ((d : ℝ) - 3) (hK _ _) hl1 hee (by linarith [hs d (d - 1)]) (by rw [hQ]; nlinarith)
    · have hjv : j = d := by omega
      subst hjv
      exact fin 0 0 _ _ (hK _ _) (hK _ _) hd1 hdd (by rw [hQ]; nlinarith)

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15i
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD) (d : ℕ) (hreg : ∀ w < R.n, R.deg w = d)
include hreg

/-! ### Graph side of the interval certificates -/

lemma adjK {i : ℕ} (hi : i < R.n) : 2 * R.K i (i + 1) = R.q i + R.q (i + 1) - d := by
  have h := R.q_adj_eq hi; rw [hreg i hi] at h; linarith

lemma cutI {c t : ℕ} (h : c + t ≤ R.n) : (t : ℝ) * ((d : ℝ) + 1 - t) ≤ R.q c + R.q (c + t) :=
  R.cut_ineq d hreg h

/-- Overlap from a cut `b` on its left, at relative positions. -/
lemma ovr {b s t : ℕ} (hst : s ≤ t) (htb : t ≤ b) (hb : b ≤ R.n) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - R.q b ≤ R.K (b - t) (b - s) :=
  R.overlap' d hreg hst htb hb


/-- Interval ending at a single small cut `l ≥ 4` at `c + t + d`. -/
lemma blkSingleL {c t l k : ℕ} (hd : 6 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hkq : (k : ℝ) ≤ R.q c)
    (hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i))
    (hl4 : 4 ≤ l) (hld : l + 2 ≤ d) (hql : R.q (c + t + d) = l)
    (hqr : (d : ℝ) ≤ R.q (c + t + d - 1)) (hn : c + t + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (t + d) (1 / k + ((t : ℝ) - 1) / (2 * d) +
      1 / (2 * ((d : ℝ) - l + 1)) + 1 / (2 * ((d : ℝ) - l + 1)) + 1 / (2 * d)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hlR : (4 : ℝ) ≤ l := by exact_mod_cast hl4
  have hldR : (l : ℝ) + 2 ≤ d := by exact_mod_cast hld
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  set b := c + t + d with hb
  apply Cov.singleL (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd hk1 hkd hl4 hld
  · simp only [Nat.add_zero, R.K_diag]; exact hkq
  · intro ht
    have := R.adjK d hreg (i := c) (by omega)
    have := hhigh 1 le_rfl ht
    simp only [Nat.add_zero]; linarith
  · intro i hi1 hit; simp only [R.K_diag]; exact hhigh i hi1 hit.le
  · intro i hi1 hit
    have := R.adjK d hreg (i := c + i) (by omega)
    have := hhigh i hi1 hit.le; have := hhigh (i + 1) (by omega) hit
    simp only [← add_assoc] at *; linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b) (s := d - s) (t := d - 1) (by omega) (by omega) hn.le
    rw [show b - (d - 1) = c + (t + 1) by omega, show b - (d - s) = c + (t + s) by omega,
      hql, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b) (s := 2) (t := d - s) (by omega) (by omega) hn.le
    rw [show b - (d - s) = c + (t + s) by omega, show b - 2 = c + (t + (d - 2)) by omega,
      hql, Nat.cast_sub (by omega), R.K_symm] at h
    simp only [Nat.cast_ofNat] at h
    linarith
  · have h := R.cutI d hreg (c := b - 2) (t := 2) (by omega)
    rw [show b - 2 + 2 = b by omega, hql] at h
    simp only [R.K_diag, show c + (t + (d - 2)) = b - 2 by omega]
    push_cast at h; linarith
  · have h := R.cutI d hreg (c := b - 2) (t := 2) (by omega)
    rw [show b - 2 + 2 = b by omega, hql] at h
    have h2 := R.adjK d hreg (i := b - 2) (by omega)
    rw [show b - 2 + 1 = b - 1 by omega] at h2
    simp only [show c + (t + (d - 2)) = b - 2 by omega, show c + (t + (d - 1)) = b - 1 by omega]
    push_cast at h; linarith
  · simp only [R.K_diag, show c + (t + (d - 1)) = b - 1 by omega]; exact hqr
  · -- the half row
    have hH : (0 : ℝ) < 2 * ((d : ℝ) - l + 1) := by linarith
    have h1 := R.cutI d hreg (c := c + t + 1) (t := d - 1) (by omega)
    rw [show c + t + 1 + (d - 1) = b by omega, hql, Nat.cast_sub (by omega)] at h1
    simp only [Nat.cast_one] at h1
    have h2 := R.adjK d hreg (i := c + t) (by omega)
    have hK : R.K (c + (t + 1)) (c + t) = R.K (c + t) (c + t + 1) := by
      rw [R.K_symm]; congr 1
    rw [hK]
    have hq : (if t = 0 then (k : ℝ) else d) ≤ R.q (c + t) := by
      split_ifs with h0
      · subst h0; simpa using hkq
      · exact hhigh t (by omega) le_rfl
    have hY : (if t = 0 then (k : ℝ) else d) + d - 2 - l ≤ 2 * R.K (c + t) (c + t + 1) := by
      nlinarith
    have hKnn := R.K_nonneg (c + t) (c + t + 1)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hH]
    split_ifs with h0
    · rw [if_pos h0] at hY
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [if_neg h0] at hY
      linarith

/-- Interval ending at a single small cut of size two at `c + t + d`. -/
lemma blkSingleTwo {c t k : ℕ} (hd : 6 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hkq : (k : ℝ) ≤ R.q c)
    (hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i))
    (hq2 : R.q (c + t + d) = 2) (hqr : (d : ℝ) ≤ R.q (c + t + d - 1)) (hn : c + t + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (t + d) (1 / k + ((t : ℝ) - 1) / (2 * d) +
      1 / (2 * ((d : ℝ) - 2)) + 5 / (2 * ((d : ℝ) - 2) * (d + 2)) +
      ((d : ℝ) - 3) / (((d : ℝ) - 2) * (d + 2))) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  set b := c + t + d with hb
  have hnb : R.nb (b - 1) (fun v => b ≤ v) ≤ 1 := by
    have h := R.single_two_nb d hreg (c := b) (by omega) hn.le
    rw [hq2] at h; linarith
  apply Cov.singleTwo (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd hk1 hkd
  · simp only [Nat.add_zero, R.K_diag]; exact hkq
  · intro ht
    have := R.adjK d hreg (i := c) (by omega)
    have := hhigh 1 le_rfl ht
    simp only [Nat.add_zero]; linarith
  · intro i hi1 hit; simp only [R.K_diag]; exact hhigh i hi1 hit.le
  · intro i hi1 hit
    have := R.adjK d hreg (i := c + i) (by omega)
    have := hhigh i hi1 hit.le; have := hhigh (i + 1) (by omega) hit
    simp only [← add_assoc] at *; linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b) (s := d - s) (t := d - 1) (by omega) (by omega) hn.le
    rw [show b - (d - 1) = c + (t + 1) by omega, show b - (d - s) = c + (t + s) by omega,
      hq2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b) (s := 2) (t := d - s) (by omega) (by omega) hn.le
    rw [show b - (d - s) = c + (t + s) by omega, show b - 2 = c + (t + (d - 2)) by omega,
      hq2, Nat.cast_sub (by omega), R.K_symm] at h
    simp only [Nat.cast_ofNat] at h
    linarith
  · intro s hs1 hs3
    have h := R.single_two_K d hreg (c := b) (j := d - s) (by omega) hn.le (by omega) (by omega)
    rw [show b - (d - s) = c + (t + s) by omega, show b - 1 = c + (t + (d - 1)) by omega,
      Nat.cast_sub (by omega), R.K_symm] at h
    rw [show b - 1 = c + (t + (d - 1)) by omega] at hnb
    linarith
  · have h := R.single_two_K d hreg (c := b) (j := d - 1) (by omega) hn.le (by omega) (by omega)
    rw [show b - (d - 1) = c + (t + 1) by omega, show b - 1 = c + (t + (d - 1)) by omega,
      Nat.cast_sub (by omega)] at h
    rw [show b - 1 = c + (t + (d - 1)) by omega] at hnb
    simp only [Nat.cast_one] at h
    linarith
  · have h := R.cutI d hreg (c := b - 2) (t := 2) (by omega)
    rw [show b - 2 + 2 = b by omega, hq2] at h
    have h2 := R.adjK d hreg (i := b - 2) (by omega)
    rw [show b - 2 + 1 = b - 1 by omega] at h2
    simp only [show c + (t + (d - 2)) = b - 2 by omega, show c + (t + (d - 1)) = b - 1 by omega]
    push_cast at h; linarith
  · simp only [R.K_diag, show c + (t + (d - 1)) = b - 1 by omega]; exact hqr
  · have hH : (0 : ℝ) < 2 * ((d : ℝ) - 2) := by linarith
    have h1 := R.cutI d hreg (c := c + t + 1) (t := d - 1) (by omega)
    rw [show c + t + 1 + (d - 1) = b by omega, hq2, Nat.cast_sub (by omega)] at h1
    simp only [Nat.cast_one] at h1
    have h2 := R.adjK d hreg (i := c + t) (by omega)
    have hK : R.K (c + (t + 1)) (c + t) = R.K (c + t) (c + t + 1) := by
      rw [R.K_symm]; congr 1
    rw [hK]
    have hq : (if t = 0 then (k : ℝ) else d) ≤ R.q (c + t) := by
      split_ifs with h0
      · subst h0; simpa using hkq
      · exact hhigh t (by omega) le_rfl
    have hY : (if t = 0 then (k : ℝ) else d) + d - 4 ≤ 2 * R.K (c + t) (c + t + 1) := by
      nlinarith
    have hKnn := R.K_nonneg (c + t) (c + t + 1)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hH]
    split_ifs with h0
    · rw [if_pos h0] at hY
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [if_neg h0] at hY
      linarith

/-- Interval ending at a pair of small cuts `g, l` (at `c + t + d`, `c + t + d + 1`) with
`g + l ≥ d + 2`. -/
lemma blkPairNS {c t g l k : ℕ} (hd : 6 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) (hkq : (k : ℝ) ≤ R.q c)
    (hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i))
    (hg : 2 ≤ g) (hl : 2 ≤ l) (hgd : g + 2 ≤ d) (hld : l + 2 ≤ d) (hgl : d + 2 ≤ g + l)
    (hqg : R.q (c + t + d) = g) (hql : R.q (c + t + d + 1) = l) (hn : c + t + d + 1 < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (t + d + 1) (1 / k + ((t : ℝ) - 1) / (2 * d) +
      1 / (2 * (d : ℝ) - g - l) + 1 / (2 * (d : ℝ) - g - l) +
      ((d : ℝ) - g) / (g * (2 * (d : ℝ) - g - l))) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hgdR : (g : ℝ) + 2 ≤ d := by exact_mod_cast hgd
  have hldR : (l : ℝ) + 2 ≤ d := by exact_mod_cast hld
  have hglR : (d : ℝ) + 2 ≤ g + l := by exact_mod_cast hgl
  set b := c + t + d with hb
  apply Cov.pairNS (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd hk1 hkd hg hl hgd hld hgl
  · simp only [Nat.add_zero, R.K_diag]; exact hkq
  · intro ht
    have := R.adjK d hreg (i := c) (by omega)
    have := hhigh 1 le_rfl ht
    simp only [Nat.add_zero]; linarith
  · intro i hi1 hit; simp only [R.K_diag]; exact hhigh i hi1 hit.le
  · intro i hi1 hit
    have := R.adjK d hreg (i := c + i) (by omega)
    have := hhigh i hi1 hit.le; have := hhigh (i + 1) (by omega) hit
    simp only [← add_assoc] at *; linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b) (s := d - s) (t := d - 1) (by omega) (by omega) (by omega)
    rw [show b - (d - 1) = c + (t + 1) by omega, show b - (d - s) = c + (t + s) by omega,
      hqg, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    linarith
  · intro s hs1 hs3
    have h := R.ovr d hreg (b := b + 1) (s := 2) (t := d + 1 - s) (by omega) (by omega) hn.le
    rw [show b + 1 - (d + 1 - s) = c + (t + s) by omega, show b + 1 - 2 = c + (t + (d - 1)) by omega,
      hql, Nat.cast_sub (by omega), R.K_symm] at h
    push_cast at h
    linarith
  · have h := R.cutI d hreg (c := b - 1) (t := 2) (by omega)
    rw [show b - 1 + 2 = b + 1 by omega, hql] at h
    have h2 := R.adjK d hreg (i := b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega, hqg] at h2
    simp only [show c + (t + (d - 1)) = b - 1 by omega, show c + (t + d) = b by omega]
    push_cast at h; linarith
  · simp only [R.K_diag, show c + (t + d) = b by omega]; rw [hqg]
  · have hH : (0 : ℝ) < 2 * (d : ℝ) - g - l := by linarith
    have h1 := R.cutI d hreg (c := c + t + 1) (t := d - 1) (by omega)
    rw [show c + t + 1 + (d - 1) = b by omega, hqg, Nat.cast_sub (by omega)] at h1
    simp only [Nat.cast_one] at h1
    have h2 := R.adjK d hreg (i := c + t) (by omega)
    have hK : R.K (c + (t + 1)) (c + t) = R.K (c + t) (c + t + 1) := by
      rw [R.K_symm]; congr 1
    rw [hK]
    have hq : (if t = 0 then (k : ℝ) else d) ≤ R.q (c + t) := by
      split_ifs with h0
      · subst h0; simpa using hkq
      · exact hhigh t (by omega) le_rfl
    have hY : (if t = 0 then (k : ℝ) else d) + d - 2 - g ≤ 2 * R.K (c + t) (c + t + 1) := by
      nlinarith
    have hKnn := R.K_nonneg (c + t) (c + t + 1)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hH]
    split_ifs with h0
    · rw [if_pos h0] at hY
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [if_neg h0] at hY
      linarith

omit hreg in
lemma sep_q_right {v : ℕ} (hs : R.Sep v) (hv : v < R.n) :
    R.q v = R.nb v (fun x => x < v) := by
  unfold q
  rw [R.E_split_right _ _ (fun y => y = v) (fun y => v < y) (fun y => by omega) (fun y => by omega),
    R.E_symm _ (fun y => y = v), R.E_single hv]
  have : R.E (fun u => u < v) (fun y => v < y) = 0 := by
    unfold E; apply sum_eq_zero; intro u _; apply sum_eq_zero; intro w _
    rw [if_neg]; rintro ⟨ha, h1, h2⟩; exact hs _ _ ha h1 h2
  rw [this, add_zero]

omit hreg in
lemma sep_q_left {u : ℕ} (hs : R.Sep u) (hu : u < R.n) :
    R.q (u + 1) = R.nb u (fun x => u + 1 ≤ x) := by
  unfold q
  rw [R.E_split_left _ (fun x => x < u) (fun x => x = u) _ (fun x => by omega) (fun x => by omega),
    R.E_single hu]
  have : R.E (fun x => x < u) (fun y => u + 1 ≤ y) = 0 := by
    unfold E; apply sum_eq_zero; intro a _; apply sum_eq_zero; intro w _
    rw [if_neg]; rintro ⟨ha, h1, h2⟩; exact hs _ _ ha h1 (by omega)
  rw [this, zero_add]

omit hreg in
lemma nb_Ico_card (w l r : ℕ) : R.nb w (fun v => l ≤ v ∧ v < r) ≤ ((r - l : ℕ) : ℝ) := by
  have h := R.nb_le_card w (fun v => l ≤ v ∧ v < r) (Ico l r) (by
    intro v _ _ hq; simp only [mem_Ico]; exact hq)
  rwa [Nat.card_Ico] at h

/-- (J) reversed at a separating rank `v`, with the two neighbour counts replaced by bounds. -/
lemma sepJr {v s t : ℕ} (hs : R.Sep v) (hv : v < R.n) (hst : s ≤ t) (htv : t ≤ v) {X Y : ℝ}
    (hX : (s : ℝ) ≤ X ∨ R.q v ≤ X) (hY : Y ≤ 0 ∨ Y ≤ R.q v - t) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - X + Y ≤ R.K (v - t) (v - s) := by
  have h := R.sep_rev d hreg hs hv hst htv
  have hq := R.sep_q_right hs hv
  have h1 : R.nb v (fun x => v - s ≤ x ∧ x < v) ≤ X := by
    rcases hX with hX | hX
    · have := R.nb_Ico_card v (v - s) v
      rw [show v - (v - s) = s by omega] at this; linarith
    · have := R.nb_mono v (Q := fun x => v - s ≤ x ∧ x < v) (Q' := fun x => x < v)
        (fun x hx => hx.2)
      linarith
  have h2 : Y ≤ R.nb v (fun x => x < v - t) := by
    rcases hY with hY | hY
    · have := R.nb_nonneg v (fun x => x < v - t); linarith
    · have e := R.nb_split v (fun x => x < v) (fun x => x < v - t) (fun x => v - t ≤ x ∧ x < v)
        (fun x => by omega) (fun x => by omega)
      have := R.nb_Ico_card v (v - t) v
      rw [show v - (v - t) = t by omega] at this
      linarith
  linarith

/-- (J) forward after a separating rank `u`. -/
lemma sepJf {u s t : ℕ} (hs : R.Sep u) (hu : u < R.n) (hst : s ≤ t) (hn : u + 1 + t ≤ R.n) {X Y : ℝ}
    (hX : (s : ℝ) ≤ X ∨ R.q (u + 1) ≤ X) (hY : Y ≤ 0 ∨ Y ≤ R.q (u + 1) - t) :
    (s : ℝ) * ((d : ℝ) + 1 - t) - X + Y ≤ R.K (u + 1 + s) (u + 1 + t) := by
  have h := R.sep_fwd d hreg hs hu hst hn
  have hq := R.sep_q_left hs hu
  have h1 : R.nb u (fun v => u + 1 ≤ v ∧ v < u + 1 + s) ≤ X := by
    rcases hX with hX | hX
    · have := R.nb_Ico_card u (u + 1) (u + 1 + s)
      rw [show u + 1 + s - (u + 1) = s by omega] at this; linarith
    · have := R.nb_mono u (Q := fun v => u + 1 ≤ v ∧ v < u + 1 + s) (Q' := fun v => u + 1 ≤ v)
        (fun x hx => hx.1)
      linarith
  have h2 : Y ≤ R.nb u (fun v => u + 1 + t ≤ v) := by
    rcases hY with hY | hY
    · have := R.nb_nonneg u (fun v => u + 1 + t ≤ v); linarith
    · have e := R.nb_split u (fun v => u + 1 ≤ v) (fun v => u + 1 ≤ v ∧ v < u + 1 + t)
        (fun v => u + 1 + t ≤ v) (fun x => by omega) (fun x => by omega)
      have := R.nb_Ico_card u (u + 1) (u + 1 + t)
      rw [show u + 1 + t - (u + 1) = t by omega] at this
      linarith
  linarith

/-- Longer interval ending at a separating pair `(d - p, p)` at `c + t + d`, `c + t + d + 1`. -/
lemma blkLongSep {c t p k : ℕ} (hd : 6 ≤ d) (hk : 2 ≤ k) (hkd : k ≤ d) (hkq : (k : ℝ) ≤ R.q c)
    (ht : 1 ≤ t) (hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i))
    (hp : 2 ≤ p) (hpd : p + 2 ≤ d) (hsep : R.Sep (c + t + d))
    (hqg : R.q (c + t + d) = (d : ℝ) - p) (hn : c + t + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1 + t) ((1 : ℝ) / k + ((t : ℝ) - 1) / (2 * d) +
      1 / (d + p - 2) + (1 / ((d : ℝ) - p) - 1 / (d + p - 2)) / p + 1 / ((d : ℝ) - p)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpdR : (p : ℝ) + 2 ≤ d := by exact_mod_cast hpd
  set v := c + t + d with hv
  apply Cov.longSep (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd hk hkd ht hp hpd
  · simp only [Nat.add_zero, R.K_diag]; exact hkq
  · have := R.adjK d hreg (i := c) (by omega)
    have := hhigh 1 le_rfl ht
    simp only [Nat.add_zero]; linarith
  · intro i hi1 hit; simp only [R.K_diag]; exact hhigh i hi1 hit.le
  · intro i hi1 hit
    have := R.adjK d hreg (i := c + i) (by omega)
    have := hhigh i hi1 hit.le; have := hhigh (i + 1) (by omega) hit
    simp only [← add_assoc] at *; linarith
  · -- hT
    have h := R.sepJr d hreg (v := v) (s := d - 1) (t := d - 1) hsep hn le_rfl (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + t + 1 by omega, R.K_diag, Nat.cast_sub (by omega)] at h
    have h2 := R.adjK d hreg (i := c + t) (by omega)
    have := hhigh t ht le_rfl
    simp only [Nat.cast_one] at h
    show _ ≤ 2 * R.K (c + t) (c + (t + 1))
    rw [show c + (t + 1) = c + t + 1 by omega]
    nlinarith
  · intro s hs1 hsp
    have h := R.sepJr d hreg (v := v) (s := d - s) (t := d - 1) hsep hn (by omega) (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + (t + 1) by omega, show v - (d - s) = c + (t + s) by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    linarith
  · intro s hs1 hsp
    have h := R.sepJr d hreg (v := v) (s := d - p) (t := d - s) hsep hn (by omega) (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - s) = c + (t + s) by omega, show v - (d - p) = c + (t + p) by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), R.K_symm] at h
    nlinarith
  · intro s hps hsd
    have h := R.sepJr d hreg (v := v) (s := d - s) (t := d - 1) hsep hn (by omega) (by omega)
      (X := ((d - s : ℕ) : ℝ)) (Y := 0) (Or.inl le_rfl) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + (t + 1) by omega, show v - (d - s) = c + (t + s) by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    nlinarith
  · intro s hps hsd
    have h := R.sepJr d hreg (v := v) (s := d - s) (t := d - p) hsep hn (by omega) (by omega)
      (X := ((d - s : ℕ) : ℝ)) (Y := 0) (Or.inl le_rfl) (Or.inl le_rfl)
    rw [show v - (d - p) = c + (t + p) by omega, show v - (d - s) = c + (t + s) by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    nlinarith
  · intro s hps hsd
    have h := R.sepJr d hreg (v := v) (s := 0) (t := d - s) hsep hn (by omega) (by omega)
      (X := 0) (Y := (s : ℝ) - p) (Or.inl (by simp)) (Or.inr (by rw [hqg, Nat.cast_sub (by omega)]; linarith))
    rw [show v - (d - s) = c + (t + s) by omega, show v - 0 = c + (t + d) by omega, R.K_symm] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at h
    linarith

/-- Shortest separator interval, generic weights, right side. -/
lemma blkSepGen {c p : ℕ} {w0 : ℝ} (hd : 6 ≤ d) (hp : 2 ≤ p) (hpd : p + 2 ≤ d) (hw0 : 0 ≤ w0)
    (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - p) (hn : c + d < R.n)
    (h0 : 1 ≤ R.q c * w0) (hlow : ∀ j, 1 ≤ j → j < p → 1 - (j : ℝ) / p ≤ R.K c (c + j) * w0) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1)
      (w0 + 1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p) + 0) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hpdR : (p : ℝ) + 2 ≤ d := by exact_mod_cast hpd
  set v := c + d with hv
  apply Cov.sepGen (fun i j => R.K_nonneg _ _) hp hpd hw0
  · simp only [Nat.add_zero, R.K_diag]; exact h0
  · intro j h1 h2; exact hlow j h1 h2
  · intro j hj1 hjp
    have h := R.sepJr d hreg (v := v) (s := d - p) (t := d - j) hsep hn (by omega) (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - j) = c + j by omega, show v - (d - p) = c + p by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), R.K_symm] at h
    nlinarith
  · intro j hpj hjd
    have h := R.sepJr d hreg (v := v) (s := d - j) (t := d - p) hsep hn (by omega) (by omega)
      (X := ((d - j : ℕ) : ℝ)) (Y := 0) (Or.inl le_rfl) (Or.inl le_rfl)
    rw [show v - (d - p) = c + p by omega, show v - (d - j) = c + j by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    nlinarith
  · intro j hpj hjd
    have h := R.sepJr d hreg (v := v) (s := 0) (t := d - j) hsep hn (by omega) (by omega)
      (X := 0) (Y := (j : ℝ) - p) (Or.inl (by simp))
      (Or.inr (by rw [hqg, Nat.cast_sub (by omega)]; linarith))
    rw [show v - (d - j) = c + j by omega, show v - 0 = c + d by omega, R.K_symm] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at h
    linarith

/-- `K (c, c + j) ≥ p - j` before a separating pair `(d - p, p)` at distance `d`. -/
lemma sep_low {c p j : ℕ} (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - p)
    (hn : c + d < R.n) (hpd : p ≤ d) (hj : j ≤ d) :
    (p : ℝ) - j ≤ R.K c (c + j) := by
  have h := R.sepJr d hreg (v := c + d) (s := d - j) (t := d) hsep hn (by omega) (by omega)
    (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
  rw [show c + d - d = c by omega, show c + d - (d - j) = c + j by omega,
    Nat.cast_sub (by omega)] at h
  linarith

/-- Shortest separator interval with right pair `(d - 2, 2)` after a small cut `k`. -/
lemma blkSepA {c k : ℕ} (hd : 6 ≤ d) (hk1 : 1 ≤ k) (hkq : (k : ℝ) ≤ R.q c)
    (hhi : (d : ℝ) ≤ R.q (c + 1))
    (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - 2) (hn : c + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1)
      (1 / (k : ℝ) + 1 / ((2 : ℕ) * ((d : ℝ) - (2 : ℕ))) + 1 / ((d : ℝ) - (2 : ℕ)) + 0) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  apply R.blkSepGen d hreg hd le_rfl (by omega) (by positivity) hsep (by simpa using hqg) hn
  · rw [mul_one_div, le_div_iff₀ hk0]; linarith
  · intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    have h2 := R.adjK d hreg (i := c) (by omega)
    rw [mul_one_div, le_div_iff₀ hk0]
    push_cast; linarith

/-- Shortest separator interval with weight `1/p` on the left cut. -/
lemma blkSepB {c p : ℕ} (hd : 6 ≤ d) (hp : 2 ≤ p) (hpd : p + 2 ≤ d) (hpq : (p : ℝ) ≤ R.q c)
    (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - p) (hn : c + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1)
      (1 / (p : ℝ) + 1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p) + 0) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  apply R.blkSepGen d hreg hd hp hpd (by positivity) hsep hqg hn
  · rw [mul_one_div, le_div_iff₀ hp0]; linarith
  · intro j hj1 hj2
    have h := R.sep_low d hreg (j := j) hsep hqg hn (by omega) (by omega)
    rw [mul_one_div, le_div_iff₀ hp0, sub_mul, div_mul_cancel₀ _ hp0.ne', one_mul]
    linarith

/-- Shortest separator interval at the start of the order (`c = 1`). -/
lemma blkSepStart {p : ℕ} (hd : 6 ≤ d) (hp : 2 ≤ p) (hpd : p + 2 ≤ d)
    (hsep : R.Sep (1 + d)) (hqg : R.q (1 + d) = (d : ℝ) - p) (hn : 1 + d < R.n) :
    Cov (fun i j => R.K (1 + i) (1 + j)) (d + 1)
      (1 / (d : ℝ) + 1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p) + 0) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpdR : (p : ℝ) + 2 ≤ d := by exact_mod_cast hpd
  apply R.blkSepGen d hreg hd hp hpd (by positivity) hsep hqg hn
  · have h := R.cutI d hreg (c := 0) (t := 1) (by omega)
    rw [R.q_zero'] at h; simp only [Nat.cast_one, zero_add] at h
    rw [mul_one_div, le_div_iff₀ hd0]; linarith
  · intro j hj1 hj2
    have h := R.overlap d hreg (a := 0) (s := 1) (t := 1 + j) (by omega) (by omega)
    rw [R.q_zero', show 0 + 1 = 1 by omega, show 0 + (1 + j) = 1 + j by omega] at h
    push_cast at h
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjp : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj2
    rw [mul_one_div, le_div_iff₀ hd0]
    have : (1 - (j : ℝ) / p) * d ≤ d - j := by
      have e : (1 - (j : ℝ) / p) * d = d - j * d / p := by field_simp
      rw [e]
      have : (j : ℝ) ≤ j * d / p := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    linarith

/-- Shortest separator interval, codex weights (`4 ≤ p ≤ d - 4`, left cut `k ≥ p`). -/
lemma blkSepCodex {c p k : ℕ} (hd : 6 ≤ d) (hp : 4 ≤ p) (hpd : p + 4 ≤ d) (hkp : p ≤ k)
    (hkd : k ≤ d) (hkq : (k : ℝ) ≤ R.q c)
    (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - p) (hn : c + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1) (1 / k + ((k : ℝ) - p) * (p - 1) /
      (k * p * ((d : ℝ) - p)) + 1 / (p * ((d : ℝ) - p)) + 1 / ((d : ℝ) - p)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hpdR : (p : ℝ) + 4 ≤ d := by exact_mod_cast hpd
  set v := c + d with hv
  apply Cov.sepCodex (fun i j => R.K_nonneg _ _) hp hpd hkp hkd
  · simp only [Nat.add_zero, R.K_diag]; exact hkq
  · intro j hj1 hjp
    have h := R.sep_low d hreg (j := j) hsep hqg hn (by omega) (by omega)
    simpa using h
  · intro j hj1 hjp
    have h := R.sepJr d hreg (v := v) (s := d - j) (t := d - 1) hsep hn (by omega) (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + 1 by omega, show v - (d - j) = c + j by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    simp only [Nat.cast_one] at h
    linarith
  · intro j hj1 hjp
    have h := R.sepJr d hreg (v := v) (s := d - p) (t := d - j) hsep hn (by omega) (by omega)
      (X := (d : ℝ) - p) (Y := 0) (Or.inr hqg.le) (Or.inl le_rfl)
    rw [show v - (d - j) = c + j by omega, show v - (d - p) = c + p by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), R.K_symm] at h
    nlinarith
  · intro j hpj hjd
    have h := R.sepJr d hreg (v := v) (s := d - j) (t := d - p) hsep hn (by omega) (by omega)
      (X := ((d - j : ℕ) : ℝ)) (Y := 0) (Or.inl le_rfl) (Or.inl le_rfl)
    rw [show v - (d - p) = c + p by omega, show v - (d - j) = c + j by omega,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    nlinarith
  · intro j hpj hjd
    have h := R.sepJr d hreg (v := v) (s := 0) (t := d - j) hsep hn (by omega) (by omega)
      (X := 0) (Y := (j : ℝ) - p) (Or.inl (by simp))
      (Or.inr (by rw [hqg, Nat.cast_sub (by omega)]; linarith))
    rw [show v - (d - j) = c + j by omega, show v - 0 = c + d by omega, R.K_symm] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at h
    linarith

/-- Shortest separator interval between separating pairs `(2, d - 2)` and `(d - 2, 2)`. -/
lemma blkSepMixed {c : ℕ} (hd : 6 ≤ d) (hc1 : 1 ≤ c) (hsl : R.Sep (c - 1))
    (hqc : R.q c = (d : ℝ) - 2) (hsep : R.Sep (c + d)) (hqg : R.q (c + d) = (d : ℝ) - 2)
    (hn : c + d < R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) (d + 1) (((d : ℝ) - 1) / ((d : ℝ) ^ 2 - d - 4) +
      2 / ((d : ℝ) ^ 2 - d - 4) + 2 / ((d : ℝ) ^ 2 - d - 4) + ((d : ℝ) - 1) / ((d : ℝ) ^ 2 - d - 4)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  set v := c + d with hv
  set u := c - 1 with hu
  have hu1 : u + 1 = c := by omega
  have hqc' : R.q (u + 1) = (d : ℝ) - 2 := by rw [hu1]; exact hqc
  have hun : u < R.n := by omega
  apply Cov.sepMixed (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd
  · simp only [Nat.add_zero, R.K_diag]; rw [hqc]
  · have h := R.sepJf d hreg (u := u) (s := 0) (t := 1) hsl hun (by omega) (by omega)
      (X := 0) (Y := (d : ℝ) - 3) (Or.inl (by simp)) (Or.inr (by rw [hqc']; push_cast; linarith))
    rw [hu1] at h; simp only [Nat.add_zero] at h ⊢
    push_cast at h; linarith
  · intro j hj2 hjd
    have h := R.sepJf d hreg (u := u) (s := 0) (t := j) hsl hun (by omega) (by omega)
      (X := 0) (Y := (d : ℝ) - 2 - j) (Or.inl (by simp)) (Or.inr (by rw [hqc']))
    rw [hu1] at h; simp only [Nat.add_zero] at h ⊢
    push_cast at h; linarith
  · intro j hj2 hjd
    have h := R.sepJf d hreg (u := u) (s := 1) (t := j) hsl hun (by omega) (by omega)
      (X := 1) (Y := (d : ℝ) - 2 - j) (Or.inl (by simp)) (Or.inr (by rw [hqc']))
    rw [hu1] at h
    push_cast at h; linarith
  · have h := R.sepJf d hreg (u := u) (s := 1) (t := 1) hsl hun (by omega) (by omega)
      (X := 1) (Y := (d : ℝ) - 3) (Or.inl (by simp)) (Or.inr (by rw [hqc']; push_cast; linarith))
    rw [hu1] at h
    push_cast at h; linarith
  · have h := R.sepJr d hreg (v := v) (s := 1) (t := d - 1) hsep hn (by omega) (by omega)
      (X := 1) (Y := 0) (Or.inl (by simp)) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + 1 by omega, show v - 1 = c + (d - 1) by omega,
      Nat.cast_sub (by omega), R.K_symm] at h
    push_cast at h; linarith
  · intro j hj2 hjd
    have h := R.sepJr d hreg (v := v) (s := 1) (t := d - j) hsep hn (by omega) (by omega)
      (X := 1) (Y := (j : ℝ) - 2) (Or.inl (by simp))
      (Or.inr (by rw [hqg, Nat.cast_sub (by omega)]; linarith))
    rw [show v - (d - j) = c + j by omega, show v - 1 = c + (d - 1) by omega,
      Nat.cast_sub (by omega), R.K_symm] at h
    push_cast at h; linarith
  · intro j hj2 hjd
    have h := R.sepJr d hreg (v := v) (s := 0) (t := d - j) hsep hn (by omega) (by omega)
      (X := 0) (Y := (j : ℝ) - 2) (Or.inl (by simp))
      (Or.inr (by rw [hqg, Nat.cast_sub (by omega)]; linarith))
    rw [show v - (d - j) = c + j by omega, show v - 0 = c + d by omega, R.K_symm] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at h
    linarith
  · simp only [R.K_diag]; rw [hqg]
  · have h := R.sepJr d hreg (v := v) (s := 0) (t := 1) hsep hn (by omega) (by omega)
      (X := 0) (Y := (d : ℝ) - 3) (Or.inl (by simp)) (Or.inr (by rw [hqg]; push_cast; linarith))
    rw [show v - 1 = c + (d - 1) by omega, show v - 0 = c + d by omega] at h
    push_cast at h; linarith
  · have h := R.sepJr d hreg (v := v) (s := 1) (t := 1) hsep hn (by omega) (by omega)
      (X := 1) (Y := (d : ℝ) - 3) (Or.inl (by simp)) (Or.inr (by rw [hqg]; push_cast; linarith))
    rw [show v - 1 = c + (d - 1) by omega] at h
    push_cast at h; linarith
  · have h := R.sepJr d hreg (v := v) (s := 1) (t := d - 1) hsep hn (by omega) (by omega)
      (X := 1) (Y := 0) (Or.inl (by simp)) (Or.inl le_rfl)
    rw [show v - (d - 1) = c + 1 by omega, show v - 1 = c + (d - 1) by omega,
      Nat.cast_sub (by omega)] at h
    push_cast at h; linarith

/-- A run of high cuts. -/
lemma blkHigh {c u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) (hhigh : ∀ i < u, (d : ℝ) ≤ R.q (c + i))
    (hn : c + u ≤ R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) u (((u : ℝ) + 1) / (2 * d)) := by
  apply Cov.high (fun i j => R.K_nonneg _ _) (fun i j => R.K_symm _ _) hd hu
  · intro i hi; simp only [R.K_diag]; exact hhigh i hi
  · intro i hi
    have := R.adjK d hreg (i := c + i) (by omega)
    have := hhigh i (by omega); have := hhigh (i + 1) hi
    simp only [← add_assoc] at *; linarith

/-- A small cut followed by a run of high cuts. -/
lemma blkSH {c u k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hkq : (k : ℝ) ≤ R.q c) (hu : 2 ≤ u)
    (hhigh : ∀ i, 1 ≤ i → i < u → (d : ℝ) ≤ R.q (c + i)) (hn : c + u ≤ R.n) :
    Cov (fun i j => R.K (c + i) (c + j)) u (1 / (k : ℝ) + (((u - 1 : ℕ) : ℝ) + 1) / (2 * d)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Cov (fun i j => R.K (c + i) (c + j)) 1 (1 / (k : ℝ)) :=
    Cov.single hkR (by simp only [Nat.add_zero, R.K_diag]; exact hkq)
  have h2 : Cov (fun i j => R.K (c + (1 + i)) (c + (1 + j))) (u - 1)
      ((((u - 1 : ℕ) : ℝ) + 1) / (2 * d)) := by
    have := R.blkHigh d hreg (c := c + 1) (u := u - 1) hd (by omega)
      (fun i hi => by rw [show c + 1 + i = c + (1 + i) by omega]; exact hhigh (1 + i) (by omega) (by omega))
      (by omega)
    simpa only [← add_assoc] using this
  have := Cov.glue (fun i j => R.K_nonneg _ _) h1 h2
  rwa [show 1 + (u - 1) = u by omega] at this

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15j
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD) (d : ℕ)

/-! ### Small cuts of an even regular graph and recorded positions -/

/-- A small cut. -/
def Sm (i : ℕ) : Prop := 1 ≤ i ∧ i < R.n ∧ R.qN i < d

/-- A recorded position: the last cut of a group of small cuts. -/
def RP (i : ℕ) : Prop := R.Sm d i ∧ ¬ R.Sm d (i + 1)

/-- A recorded position whose group is a separating pair. -/
def SepRP (i : ℕ) : Prop := R.RP d i ∧ R.Sm d (i - 1) ∧ R.qN (i - 1) + R.qN i = d

variable (hreg : ∀ w < R.n, R.deg w = d) (hd : 6 ≤ d) (hev : Even d)
  (hconn : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i)

include hreg hev in
lemma qN_two {i : ℕ} (hconn : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i) (h1 : 1 ≤ i) (h2 : i < R.n) :
    2 ≤ R.qN i := by
  have h := hconn i (by simp only [mem_Ico]; omega)
  rw [R.q_eq_qN] at h
  have h' : 1 ≤ R.qN i := by exact_mod_cast h
  obtain ⟨r, hr⟩ := R.q_even d hreg (i := i) h2.le hev
  omega

include hreg hev in
lemma sm_le {i : ℕ} (h : R.Sm d i) : R.qN i + 2 ≤ d := by
  obtain ⟨r, hr⟩ := R.q_even d hreg (i := i) h.2.1.le hev
  obtain ⟨s, hs⟩ := hev
  have := h.2.2; omega

include hreg in
lemma high_of {i : ℕ} (h1 : 1 ≤ i) (h2 : i < R.n) (h : ¬ R.Sm d i) : (d : ℝ) ≤ R.q i := by
  have : d ≤ R.qN i := by
    by_contra hc; exact h ⟨h1, h2, by omega⟩
  rw [R.q_eq_qN]; exact_mod_cast this

include hreg hev hd in
/-- Two small cuts are adjacent or at distance at least `d`. -/
lemma sm_sep {i j : ℕ} (hi : R.Sm d i) (hj : R.Sm d j) (hij : i < j) : j = i + 1 ∨ i + d ≤ j := by
  by_contra hc; push Not at hc
  have h := R.cutI d hreg (c := i) (t := j - i) (by have := hj.2.1; omega)
  rw [show i + (j - i) = j by omega, R.q_eq_qN, R.q_eq_qN, Nat.cast_sub hij.le] at h
  have a1 := R.sm_le d hreg hev hi; have a2 := R.sm_le d hreg hev hj
  have b1 : ((R.qN i : ℕ) : ℝ) + 2 ≤ d := by exact_mod_cast a1
  have b2 : ((R.qN j : ℕ) : ℝ) + 2 ≤ d := by exact_mod_cast a2
  have c1 : (2 : ℝ) ≤ (j : ℝ) - i := by
    have : i + 2 ≤ j := by omega
    have : ((i + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
    push_cast at this; linarith
  have c2 : (j : ℝ) - i ≤ d - 1 := by
    have : j + 1 ≤ i + d := by omega
    have : ((j + 1 : ℕ) : ℝ) ≤ ((i + d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c2)]

include hreg hev hd in
/-- Small cuts lie at distance more than `d` from both ends. -/
lemma sm_inner {i : ℕ} (hi : R.Sm d i) : d + 1 ≤ i ∧ i + d + 1 ≤ R.n := by
  have a1 := R.sm_le d hreg hev hi
  have b1 : ((R.qN i : ℕ) : ℝ) + 2 ≤ d := by exact_mod_cast a1
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hi1, hin, _⟩ := hi
  constructor
  · by_contra hc; push Not at hc
    have h := R.cutI d hreg (c := 0) (t := i) (by omega)
    rw [R.q_zero'] at h; simp only [zero_add] at h; rw [R.q_eq_qN] at h
    have c1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have c2 : (i : ℝ) ≤ d := by exact_mod_cast (show i ≤ d by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c2)]
  · by_contra hc; push Not at hc
    have h := R.cutI d hreg (c := i) (t := R.n - i) (by omega)
    rw [show i + (R.n - i) = R.n by omega, R.q_n, add_zero, R.q_eq_qN, Nat.cast_sub hin.le] at h
    have c1 : (1 : ℝ) ≤ (R.n : ℝ) - i := by
      have : ((i + 1 : ℕ) : ℝ) ≤ R.n := by exact_mod_cast hin
      push_cast at this; linarith
    have c2 : (R.n : ℝ) - i ≤ d := by
      have : ((R.n : ℕ) : ℝ) ≤ ((i + d : ℕ) : ℝ) := by exact_mod_cast (show R.n ≤ i + d by omega)
      push_cast at this; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c2)]

include hreg hev hd in
lemma sm_rp {i : ℕ} (hi : R.Sm d i) : R.RP d i ∨ R.RP d (i + 1) := by
  by_cases h : R.Sm d (i + 1)
  · right; refine ⟨h, fun h2 => ?_⟩
    rcases R.sm_sep d hreg hd hev hi h2 (by omega) with h3 | h3 <;> omega
  · left; exact ⟨hi, h⟩

include hreg hev hd in
lemma pair_sum {i : ℕ} (hi : R.Sm d i) (hi1 : R.Sm d (i + 1)) : d ≤ R.qN i + R.qN (i + 1) := by
  have h := R.cutI d hreg (c := i) (t := 1) (by have := hi1.2.1; omega)
  rw [R.q_eq_qN, R.q_eq_qN] at h
  have : (d : ℝ) ≤ (R.qN i : ℝ) + (R.qN (i + 1) : ℝ) := by push_cast at h; linarith
  exact_mod_cast this

/-- The first recorded position after `c` (or `n`). -/
noncomputable def nextRP (c : ℕ) : ℕ :=
  if h : ∃ i, c < i ∧ i < R.n ∧ R.RP d i then Nat.find h else R.n

lemma nextRP_spec (c : ℕ) (hc : c < R.n) :
    c < R.nextRP d c ∧ R.nextRP d c ≤ R.n ∧ (R.nextRP d c < R.n → R.RP d (R.nextRP d c)) ∧
      ∀ j, c < j → j < R.nextRP d c → ¬ R.RP d j := by
  unfold nextRP
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    refine ⟨h1, h2.le, fun _ => h3, fun j hj1 hj2 hj3 => ?_⟩
    exact Nat.find_min h hj2 ⟨hj1, (hj3.1.2).1, hj3⟩
  · push Not at h
    refine ⟨hc, le_rfl, fun h' => absurd h' (lt_irrefl _), fun j hj1 hj2 hj3 => ?_⟩
    exact h j hj1 hj2 hj3

include hreg hev hd in
/-- A small cut after `c` lies at or after the cut before the next recorded position. -/
lemma sm_after {c i : ℕ} (hc : c < R.n) (hci : c < i) (hi : R.Sm d i) : R.nextRP d c ≤ i + 1 := by
  obtain ⟨_, _, _, hmin⟩ := R.nextRP_spec d c hc
  by_contra hlt; push Not at hlt
  rcases R.sm_rp d hreg hd hev hi with h | h
  · exact hmin i hci (by omega) h
  · exact hmin (i + 1) (by omega) hlt h

include hreg hev hd in
/-- Cuts strictly between `c` and the cut before the next recorded position are high. -/
lemma high_between {c i : ℕ} (hc : c < R.n) (hci : c < i) (hi : i + 1 < R.nextRP d c) :
    (d : ℝ) ≤ R.q i := by
  obtain ⟨_, hle, _, _⟩ := R.nextRP_spec d c hc
  apply R.high_of d hreg (by omega) (by omega)
  intro hs; have := R.sm_after d hreg hd hev hc hci hs; omega

lemma nextRP_ge_n (c : ℕ) (hc : R.n ≤ c) : R.nextRP d c = R.n := by
  unfold nextRP; rw [dif_neg]; rintro ⟨i, h1, h2, _⟩; omega

lemma nextRP_eq {c c' : ℕ} (hc : c < R.n) (hcc : c < c') (h : c' < R.nextRP d c) :
    R.nextRP d c' = R.nextRP d c := by
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  obtain ⟨b1, b2, b3, b4⟩ := R.nextRP_spec d c' (by omega)
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    rcases Nat.lt_or_ge (R.nextRP d c) R.n with h1 | h1
    · exact b4 _ h hlt (a3 h1)
    · omega
  · by_contra hlt; push Not at hlt
    exact a4 _ (by omega) hlt (b3 (by omega))

/-- One step of the partition (before merging). -/
noncomputable def nxtE (c : ℕ) : ℕ :=
  if R.nextRP d c ≤ c + 3 * d ^ 2 then R.nextRP d c else if R.RP d c then c + d ^ 2 else c + d

/-- The merge condition: a shortest separator interval after a non-separating group. -/
def MC (y : ℕ) : Prop :=
  R.RP d y ∧ ¬ R.SepRP d y ∧ R.nxtE d y = y + d + 1 ∧ R.SepRP d (y + d + 1)

/-- One step of the partition. -/
noncomputable def nxt2E (c : ℕ) : ℕ := if R.MC d (R.nxtE d c) then R.nxtE d (R.nxtE d c) else R.nxtE d c

/-- The block boundaries. -/
noncomputable def bb (k : ℕ) : ℕ := (R.nxt2E d)^[k] 1

/-- Admissible left ends of a block. -/
def LeftOK (c : ℕ) : Prop := c = 1 ∨ R.RP d c ∨ (¬ R.Sm d c ∧ 2 ≤ c ∧ c + 2 * d ^ 2 < R.nextRP d c)

include hd in
lemma nxtE_spec {c : ℕ} (hc : c < R.n) :
    c < R.nxtE d c ∧ R.nxtE d c ≤ R.n ∧ R.nxtE d c ≤ c + 3 * d ^ 2 := by
  obtain ⟨a1, a2, _, _⟩ := R.nextRP_spec d c hc
  have hd2 : d ≤ d ^ 2 := by nlinarith
  unfold nxtE
  split_ifs with h1 h2
  · exact ⟨a1, a2, h1⟩
  · refine ⟨by nlinarith, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega⟩

lemma nxtE_ge {c : ℕ} (hc : R.n ≤ c) : R.nxtE d c = R.n := by
  unfold nxtE; rw [R.nextRP_ge_n d c hc, if_pos (by omega)]

include hd in
lemma nxt2E_spec {c : ℕ} (hc : c < R.n) :
    c < R.nxt2E d c ∧ R.nxt2E d c ≤ R.n ∧ R.nxt2E d c ≤ c + 6 * d ^ 2 := by
  obtain ⟨a1, a2, a3⟩ := R.nxtE_spec d hd hc
  unfold nxt2E
  split_ifs with h
  · rcases Nat.lt_or_ge (R.nxtE d c) R.n with h1 | h1
    · obtain ⟨b1, b2, b3⟩ := R.nxtE_spec d hd h1
      exact ⟨by omega, b2, by omega⟩
    · rw [R.nxtE_ge d h1]; omega
  · exact ⟨a1, a2, by nlinarith⟩

lemma nxt2E_ge {c : ℕ} (hc : R.n ≤ c) : R.nxt2E d c = R.n := by
  unfold nxt2E; rw [R.nxtE_ge d hc]; split_ifs <;> first | rfl | exact R.nxtE_ge d le_rfl

include hreg hev hd in
lemma leftOK_nxtE {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (h : R.nxtE d c < R.n) :
    R.LeftOK d (R.nxtE d c) := by
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hd1 : 1 ≤ d ^ 2 := by nlinarith
  unfold nxtE at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact Or.inr (Or.inl (a3 h))
  · right; right
    refine ⟨fun hs => ?_, by omega, ?_⟩
    · have := R.sm_after d hreg hd hev hc (by omega) hs; omega
    · rw [R.nextRP_eq d hc (by omega) (by omega)]; omega
  · right; right
    refine ⟨fun hs => ?_, ?_, ?_⟩
    · have := R.sm_after d hreg hd hev hc (by omega) hs; omega
    · rcases hL with hL | hL | hL
      · omega
      · exact absurd hL h2
      · omega
    · rw [R.nextRP_eq d hc (by omega) (by omega)]; omega

include hreg hev hd in
lemma leftOK_nxt2E {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (h : R.nxt2E d c < R.n) :
    R.LeftOK d (R.nxt2E d c) := by
  unfold nxt2E at h ⊢
  split_ifs at h ⊢ with hm
  · have h1 : R.nxtE d c < R.n := by
      by_contra h2; push Not at h2; rw [R.nxtE_ge d h2] at h; omega
    exact R.leftOK_nxtE d hreg hd hev h1 (Or.inr (Or.inl hm.1)) h
  · exact R.leftOK_nxtE d hreg hd hev hc hL h

lemma not_MC_nxt2E (c : ℕ) : ¬ R.MC d (R.nxt2E d c) := by
  unfold nxt2E
  split_ifs with hm
  · rw [hm.2.2.1]; intro h; exact h.2.1 hm.2.2.2
  · exact hm

include hreg hev hd in
lemma not_MC_one : ¬ R.MC d 1 := by
  intro h; have := R.sm_inner d hreg hd hev h.1.1; omega

include hreg hev hd in
lemma bb_props (hn : 2 ≤ R.n) (k : ℕ) :
    R.bb d k ≤ R.n ∧ (R.bb d k = R.n ∨ k + 1 ≤ R.bb d k) ∧ (R.bb d k < R.n → R.LeftOK d (R.bb d k)) ∧
      ¬ R.MC d (R.bb d k) := by
  induction k with
  | zero =>
    simp only [bb, Function.iterate_zero, id]
    exact ⟨by omega, Or.inr le_rfl, fun _ => Or.inl rfl, R.not_MC_one d hreg hd hev⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, _⟩ := ih
    have e : R.bb d (k + 1) = R.nxt2E d (R.bb d k) := by
      simp only [bb]; rw [Function.iterate_succ_apply']
    rw [e]
    refine ⟨?_, ?_, ?_, R.not_MC_nxt2E d _⟩
    · rcases Nat.lt_or_ge (R.bb d k) R.n with h4 | h4
      · exact (R.nxt2E_spec d hd h4).2.1
      · rw [R.nxt2E_ge d h4]
    · rcases Nat.lt_or_ge (R.bb d k) R.n with h4 | h4
      · have := (R.nxt2E_spec d hd h4).1
        rcases h2 with h2 | h2
        · omega
        · by_cases h5 : R.nxt2E d (R.bb d k) = R.n
          · exact Or.inl h5
          · right; omega
      · left; rw [R.nxt2E_ge d h4]
    · intro h5
      have h4 : R.bb d k < R.n := by
        by_contra h6; push Not at h6; rw [R.nxt2E_ge d h6] at h5; omega
      exact R.leftOK_nxt2E d hreg hd hev h4 (h3 h4) h5

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15m
section
namespace OMA.P_arxiv_2212_03571_c2

theorem mgS2_l1 (d : ℕ) (hd : 6 ≤ d) (p t : ℕ) (hp : 2 ≤ p) (hpd : p + 2 ≤ d) (ht : 1 ≤ t) :
    1 / (d:ℝ)^6 ≤
  ((t:ℝ) + d + 1) / (2 * (d:ℝ) - 4) - ((t:ℝ) - 1) / (2 * d) - (1 / ((d:ℝ) + p - 2) +
  (1 / ((d:ℝ) - p) - 1 / ((d:ℝ) + p - 2)) / p + 1 / ((d:ℝ) - p)) - (d:ℝ) / (4 * ((d:ℝ) - 2)) -
  (1 / (p:ℝ) - 1 / ((d:ℝ) - p)) / 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 + a := ⟨p - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 4 + a + b := ⟨d - 4 - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, t = 1 + c := ⟨t - 1, by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS3_l1 (d : ℕ) (hd : 6 ≤ d) (t : ℕ) :
    1 / (d:ℝ)^6 ≤
    ((t:ℝ) + d) / (2 * (d:ℝ) - 4) - ((t:ℝ) - 1) / (2 * d) - (1 / (2 * ((d:ℝ) - 2)) + 5 / (2 * ((d:ℝ) - 2) * (d + 2)) + ((d:ℝ) - 3) / (((d:ℝ) - 2) * (d + 2))) - (d:ℝ) / (4 * ((d:ℝ) - 2)) - (1 / (2:ℝ) - 1 / ((d:ℝ) - (2:ℝ))) / 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS4_l1 (d : ℕ) (hd : 6 ≤ d) (l t : ℕ) (hl : 4 ≤ l) (hld : l + 2 ≤ d) :
    1 / (d:ℝ)^6 ≤
    ((t:ℝ) + d) / (2 * (d:ℝ) - 4) - ((t:ℝ) - 1) / (2 * d) - (1 / (2 * ((d:ℝ) - l + 1)) + 1 / (2 * ((d:ℝ) - l + 1)) + 1 / (2 * d)) - (d:ℝ) / (4 * ((d:ℝ) - 2)) - (1 / (l:ℝ) - 1 / ((d:ℝ) - (l:ℝ))) / 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, l = 4 + a := ⟨l - (4 + 0), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 6 + a + b := ⟨d - (6 + a + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mgS5_l1 (d : ℕ) (hd : 6 ≤ d) (g l t : ℕ) (hg : 2 ≤ g) (hl : 2 ≤ l) (hgd : g + 2 ≤ d) (hld : l + 2 ≤ d) (hgl : d + 2 ≤ g + l) :
    1 / (d:ℝ)^6 ≤
    ((t:ℝ) + d + 1) / (2 * (d:ℝ) - 4) - ((t:ℝ) - 1) / (2 * d) - (1 / (2 * (d:ℝ) - g - l) + 1 / (2 * (d:ℝ) - g - l) + ((d:ℝ) - g) / (g * (2 * (d:ℝ) - g - l))) - (d:ℝ) / (4 * ((d:ℝ) - 2)) - (1 / (l:ℝ) - 1 / ((d:ℝ) - (l:ℝ))) / 2 := by
  obtain ⟨u, v, w, rfl, rfl, rfl⟩ : ∃ u v w, g = 4 + v + w ∧ l = 4 + u + w ∧ d = 6 + u + v + w :=
    ⟨d - g - 2, d - l - 2, g + l - d - 2, by omega, by omega, by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS1a_l1 (d : ℕ) (hd : 6 ≤ d) (k : ℕ) (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    0 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + (1 / (k:ℝ) - 1 / ((d:ℝ) - (k:ℝ))) / 2 - (1 / (2:ℝ) - 1 / ((d:ℝ) - (2:ℝ))) / 2 - (1 / (k:ℝ) + 1 / (2 * ((d:ℝ) - 2)) + 1 / ((d:ℝ) - 2) + 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = 2 + a := ⟨k - (2 + 0), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 4 + a + b := ⟨d - (4 + a + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS1aS_l1 (d : ℕ) (hd : 6 ≤ d) (k : ℕ) (hk : 4 ≤ k) (hkd : k + 4 ≤ d) :
    1 / (d:ℝ)^6 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + (1 / (k:ℝ) - 1 / ((d:ℝ) - (k:ℝ))) / 2 - (1 / (2:ℝ) - 1 / ((d:ℝ) - (2:ℝ))) / 2 - (1 / (k:ℝ) + 1 / (2 * ((d:ℝ) - 2)) + 1 / ((d:ℝ) - 2) + 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = 4 + a := ⟨k - (4 + 0), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 8 + a + b := ⟨d - (8 + a + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS1b_l1 (d : ℕ) (hd : 6 ≤ d)  :
    0 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + (1 / ((d:ℝ) - 2) - 1 / ((d:ℝ) - ((d:ℝ) - 2))) / 2 - (1 / ((d:ℝ) - 2) - 1 / ((d:ℝ) - ((d:ℝ) - 2))) / 2 - (1 / ((d:ℝ) - 2) + 1 / (((d:ℝ) - 2) * ((d:ℝ) - ((d:ℝ) - 2))) + 1 / ((d:ℝ) - ((d:ℝ) - 2)) + 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mgS1c_l1 (d : ℕ) (hd : 6 ≤ d) (p k : ℕ) (hp : 4 ≤ p) (hpd : p + 4 ≤ d) (hkp : p ≤ k) (hkd : k + 2 ≤ d) :
    1 / (d:ℝ)^6 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + (1 / (k:ℝ) - 1 / ((d:ℝ) - (k:ℝ))) / 2 - (1 / (p:ℝ) - 1 / ((d:ℝ) - (p:ℝ))) / 2 - (1 / (k:ℝ) + ((k:ℝ) - p) * (p - 1) / (k * p * ((d:ℝ) - p)) + 1 / (p * ((d:ℝ) - p)) + 1 / ((d:ℝ) - p)) := by
  rcases (show p + 2 ≤ k ∨ k = p ∨ k = p + 1 by omega) with h | h | h
  · obtain ⟨a, x, e, rfl, rfl, rfl⟩ : ∃ a x e, p = 4 + a ∧ k = 4 + a + 2 + x ∧ d = 4 + a + 4 + x + e :=
      ⟨p - 4, k - p - 2, d - k - 2, by omega, by omega, by omega⟩
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  · obtain ⟨a, y, rfl, rfl, rfl⟩ : ∃ a y, p = 4 + a ∧ k = 4 + a ∧ d = 4 + a + 4 + y :=
      ⟨p - 4, d - p - 4, by omega, by omega, by omega⟩
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  · obtain ⟨a, y, rfl, rfl, rfl⟩ : ∃ a y, p = 4 + a ∧ k = 4 + a + 1 ∧ d = 4 + a + 4 + y :=
      ⟨p - 4, d - p - 4, by omega, by omega, by omega⟩
    push_cast
    rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

theorem mgS1d_l1 (d : ℕ) (hd : 6 ≤ d)  :
    1 / (d:ℝ)^6 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + (1 / ((d:ℝ) - 2) - 1 / ((d:ℝ) - ((d:ℝ) - 2))) / 2 - (1 / (2:ℝ) - 1 / ((d:ℝ) - (2:ℝ))) / 2 - (((d:ℝ) - 1) / ((d:ℝ)^2 - d - 4) + 2 / ((d:ℝ)^2 - d - 4) + 2 / ((d:ℝ)^2 - d - 4) + ((d:ℝ) - 1) / ((d:ℝ)^2 - d - 4)) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgS1st_l1 (d : ℕ) (hd : 6 ≤ d) (p : ℕ) (hp : 2 ≤ p) (hpd : p + 2 ≤ d) :
    1 / (d:ℝ)^6 ≤
    ((d:ℝ) + 1) / (2 * (d:ℝ) - 4) + 0 - (1 / (p:ℝ) - 1 / ((d:ℝ) - (p:ℝ))) / 2 - (1 / (d:ℝ) + 1 / (p * ((d:ℝ) - p)) + 1 / ((d:ℝ) - p) + 0) := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 + a := ⟨p - (2 + 0), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 4 + a + b := ⟨d - (4 + a + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgEnd_l1 (d : ℕ) (hd : 6 ≤ d) (r : ℕ) (hr : d + 1 ≤ r) :
    1 / (d:ℝ)^6 ≤
    (r:ℝ) / (2 * (d:ℝ) - 4) - (d:ℝ) / (4 * ((d:ℝ) - 2)) + 1 / 4 - (((r - 1 : ℕ) : ℝ) + 1) / (2 * d) := by
  obtain ⟨c, rfl⟩ : ∃ c, r = d + 1 + c := ⟨r - (d + 1 + 0), by omega⟩
  rw [show d + 1 + c - 1 = d + c by omega]
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgH_l1 (d : ℕ) (hd : 6 ≤ d) (u : ℕ) (hu : d ≤ u) :
    1 / (d:ℝ)^6 ≤
    (u:ℝ) / (2 * (d:ℝ) - 4) - ((u:ℝ) + 1) / (2 * d) := by
  obtain ⟨c, rfl⟩ : ∃ c, u = d + c := ⟨u - (d + 0), by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem mgLeft_l1 (d : ℕ) (hd : 6 ≤ d)  :
    1 / (d:ℝ)^6 ≤
    ((d ^ 2 : ℕ) : ℝ) / (2 * (d:ℝ) - 4) - (d:ℝ) / (4 * ((d:ℝ) - 2)) - (((d ^ 2 - 1 : ℕ) : ℝ) + 1) / (2 * d) := by
  have e : ((d ^ 2 - 1 : ℕ) : ℝ) + 1 = (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
  rw [e]
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem lamRP_l1 (d : ℕ) (hd : 6 ≤ d) (k : ℕ) (hk : 2 ≤ k) (hkd : k + 2 ≤ d) :
    -((d:ℝ) / (4 * ((d:ℝ) - 2))) ≤
    (1 / (k:ℝ) - 1 / ((d:ℝ) - (k:ℝ))) / 2 - 1 / (k:ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = 2 + a := ⟨k - (2 + 0), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 4 + a + b := ⟨d - (4 + a + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem lamFree_l1 (d : ℕ) (hd : 6 ≤ d)  :
    -((d:ℝ) / (4 * ((d:ℝ) - 2))) ≤
    0 - 1 / (d:ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = 6 + a := ⟨d - (6 + 0), by omega⟩
  push_cast
  rw [← sub_nonneg]
  ring_nf
  field_simp
  ring_nf
  positivity

theorem phiAbs_l1 (d : ℕ) (hd : 6 ≤ d) (l : ℕ) (hl : 2 ≤ l) (hld : l + 2 ≤ d) :
    |(1 / (l:ℝ) - 1 / ((d:ℝ) - (l:ℝ))) / 2| ≤ 1 / 4 := by
  obtain ⟨a, rfl⟩ : ∃ a, l = 2 + a := ⟨l - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, d = 4 + a + b := ⟨d - 4 - a, by omega⟩
  push_cast
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity
  · rw [← sub_nonneg]
    ring_nf
    field_simp
    ring_nf
    positivity

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15k
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD) (d : ℕ)

/-- The potential at a block end. -/
noncomputable def PsE (c : ℕ) : ℝ :=
  if c = R.n then -(1 / 4) else if R.RP d c then
    (1 / (R.qN c : ℝ) - 1 / ((d : ℝ) - (R.qN c : ℝ))) / 2 else 0

/-- The left datum of a block. -/
noncomputable def kLE (c : ℕ) : ℕ := if R.RP d c then R.qN c else d

/-- The target of a block. -/
noncomputable def TE (c e : ℕ) : ℝ := ((e - c : ℕ) : ℝ) / (2 * (d : ℝ) - 4) + R.PsE d c - R.PsE d e

lemma PsE_n : R.PsE d R.n = -(1 / 4) := by unfold PsE; rw [if_pos rfl]

lemma PsE_rp {e : ℕ} (he : R.RP d e) :
    R.PsE d e = (1 / (R.qN e : ℝ) - 1 / ((d : ℝ) - (R.qN e : ℝ))) / 2 := by
  unfold PsE; rw [if_neg (by have := he.1.2.1; omega), if_pos he]

lemma PsE_free {e : ℕ} (hn : e ≠ R.n) (he : ¬ R.RP d e) : R.PsE d e = 0 := by
  unfold PsE; rw [if_neg hn, if_neg he]

/-- A covering certificate gives the block bound at any larger value. -/
lemma bnd_of {c e r : ℕ} {W T : ℝ} (hc : 1 ≤ c) (hr : e - c = r) (hce : c < e) (he : e ≤ R.n)
    (h : Cov (fun i j => R.K (c + i) (c + j)) r W) (hW : W ≤ T) : R.Bnd c e T := by
  have := R.Bnd_of_Cov (a := c) (r := e - c) hc (by omega) (by omega) (by rw [hr]; exact h.mono hW)
  rwa [show c + (e - c) = e by omega] at this

/-- A block bound at every value above `T`. -/
def BU (c e : ℕ) (T : ℝ) : Prop := ∀ T', T ≤ T' → R.Bnd c e T'

lemma bu_of {c e r : ℕ} {W T : ℝ} (hc : 1 ≤ c) (hr : e - c = r) (hce : c < e) (he : e ≤ R.n)
    (h : Cov (fun i j => R.K (c + i) (c + j)) r W) (hW : W ≤ T) : R.BU c e T :=
  fun _ hT => R.bnd_of hc hr hce he h (hW.trans hT)

lemma BU.mono {c e : ℕ} {T T' : ℝ} (h : R.BU c e T) (hT : T ≤ T') : R.BU c e T' :=
  fun T'' h2 => h T'' (hT.trans h2)

variable (hreg : ∀ w < R.n, R.deg w = d) (hd : 6 ≤ d) (hev : Even d)
  (hconn : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i)

include hreg hd hev hconn in
lemma left_datum {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) :
    1 ≤ c ∧ 2 ≤ R.kLE d c ∧ R.kLE d c ≤ d ∧ ((R.kLE d c : ℕ) : ℝ) ≤ R.q c ∧
    1 / ((R.kLE d c : ℕ) : ℝ) - R.PsE d c ≤ (d : ℝ) / (4 * ((d : ℝ) - 2)) ∧
    (¬ R.RP d c → (d : ℝ) ≤ R.q c ∧ R.PsE d c = 0 ∧ R.kLE d c = d) := by
  by_cases hr : R.RP d c
  · have e1 : R.kLE d c = R.qN c := by unfold kLE; rw [if_pos hr]
    have h1 := hr.1.1
    have h2 := R.qN_two d hreg hev hconn h1 hc
    have h3 := R.sm_le d hreg hev hr.1
    have h4 := lamRP_l1 d hd (R.qN c) h2 h3
    rw [e1, R.PsE_rp d hr]
    refine ⟨h1, h2, by omega, by rw [R.q_eq_qN], by linarith, fun h => absurd hr h⟩
  · have e1 : R.kLE d c = d := by unfold kLE; rw [if_neg hr]
    have hns : ¬ R.Sm d c := by
      rcases hL with hL | hL | hL
      · intro hs; have := R.sm_inner d hreg hd hev hs; omega
      · exact absurd hL hr
      · exact hL.1
    have hc1 : 1 ≤ c := by
      rcases hL with hL | hL | hL
      · omega
      · exact absurd hL hr
      · omega
    have hq := R.high_of d hreg hc1 hc hns
    have h0 := R.PsE_free d (by omega) hr
    have h4 := lamFree_l1 d hd
    rw [e1, h0]
    refine ⟨hc1, by omega, le_rfl, hq, by linarith, fun _ => ⟨hq, rfl, rfl⟩⟩

include hreg hd hev hconn in
/-- The end piece. -/
lemma blk_end {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hn : 2 * d + 2 ≤ R.n)
    (ha : R.nextRP d c = R.n) : R.BU c R.n (R.TE d c R.n - 1 / (d : ℝ) ^ 6) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  have hd2 : d + 1 ≤ 2 * d ^ 2 := by nlinarith
  have hr : d + 1 ≤ R.n - c := by
    by_cases hrc : R.RP d c
    · have := R.sm_inner d hreg hd hev hrc.1; omega
    · rcases hL with hL | hL | hL
      · omega
      · exact absurd hL hrc
      · omega
  have hhigh : ∀ i, 1 ≤ i → i < R.n - c → (d : ℝ) ≤ R.q (c + i) := by
    intro i hi1 hi2
    apply R.high_of d hreg (by omega) (by omega)
    intro hs
    have h1 := R.sm_after d hreg hd hev hc (show c < c + i by omega) hs
    have h2 := R.sm_inner d hreg hd hev hs
    omega
  have cov := R.blkSH d hreg (by omega : 1 ≤ d) (by omega : 1 ≤ R.kLE d c) hkq (u := R.n - c)
    (by omega) hhigh (by omega)
  apply R.bu_of hc1 rfl hc le_rfl cov
  unfold TE; rw [R.PsE_n d]
  have m := mgEnd_l1 d hd (R.n - c) hr
  linarith

include hreg hd hev hconn in
/-- Blocks far from the next recorded position. -/
lemma blk_far {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (h1 : ¬ R.nextRP d c ≤ c + 3 * d ^ 2) :
    R.BU c (R.nxtE d c) (R.TE d c (R.nxtE d c) - 1 / (d : ℝ) ^ 6) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  unfold nxtE
  rw [if_neg h1]
  by_cases hrc : R.RP d c
  · rw [if_pos hrc]
    have hhigh : ∀ i, 1 ≤ i → i < d ^ 2 → (d : ℝ) ≤ R.q (c + i) := fun i h1 h2 =>
      R.high_between d hreg hd hev hc (by omega) (by omega)
    have cov := R.blkSH d hreg (by omega : 1 ≤ d) (by omega : 1 ≤ R.kLE d c) hkq (u := d ^ 2)
      (by nlinarith) hhigh (by omega)
    apply R.bu_of hc1 (by omega) (by nlinarith) (by omega) cov
    unfold TE
    rw [R.PsE_free d (e := c + d ^ 2) (by omega) (a4 _ (by nlinarith) (by omega)),
      show c + d ^ 2 - c = d ^ 2 by omega]
    have m := mgLeft_l1 d hd
    linarith
  · rw [if_neg hrc]
    obtain ⟨hq0, hp0, hk0⟩ := hnr hrc
    have hhigh : ∀ i < d, (d : ℝ) ≤ R.q (c + i) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simpa using hq0
      · exact R.high_between d hreg hd hev hc (by omega) (by omega)
    have cov := R.blkHigh d hreg (c := c) (u := d) (by omega) (by omega) hhigh (by omega)
    apply R.bu_of hc1 (by omega) (by omega) (by omega) cov
    unfold TE
    rw [hp0, R.PsE_free d (e := c + d) (by omega) (a4 _ (by omega) (by omega)),
      show c + d - c = d by omega]
    have m := mgH_l1 d hd d le_rfl
    linarith

include hreg hd hev hconn in
/-- The interval ends at a single small cut. -/
lemma blk_single {c t : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hat : R.nextRP d c = c + t + d)
    (han : c + t + d < R.n) (hns : ¬ R.Sm d (c + t + d - 1)) :
    R.BU c (c + t + d) (R.TE d c (c + t + d) - 1 / (d : ℝ) ^ 6) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hrp : R.RP d (c + t + d) := by rw [← hat]; exact a3 (by omega)
  have hl2 := R.qN_two d hreg hev hconn (i := c + t + d) (by omega) han
  have hld := R.sm_le d hreg hev hrp.1
  obtain ⟨x, hx⟩ := R.q_even d hreg (i := c + t + d) han.le hev
  have hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i) := fun i h1 h2 =>
    R.high_between d hreg hd hev hc (by omega) (by omega)
  have hqr : (d : ℝ) ≤ R.q (c + t + d - 1) := R.high_of d hreg (by omega) (by omega) hns
  have hr : c + t + d - c = t + d := by omega
  by_cases h2 : R.qN (c + t + d) = 2
  · have hq2 : R.q (c + t + d) = 2 := by rw [R.q_eq_qN, h2]; norm_num
    have cov := R.blkSingleTwo d hreg hd (by omega : 1 ≤ R.kLE d c) (by omega) hkq hhigh hq2 hqr han
    apply R.bu_of hc1 hr (by omega) han.le cov
    unfold TE
    rw [R.PsE_rp d hrp, h2, hr]
    have m := mgS3_l1 d hd t
    push_cast at m ⊢
    linarith
  · have hl4 : 4 ≤ R.qN (c + t + d) := by omega
    have cov := R.blkSingleL d hreg hd (by omega : 1 ≤ R.kLE d c) (by omega) hkq hhigh hl4 hld
      (R.q_eq_qN _) hqr han
    apply R.bu_of hc1 hr (by omega) han.le cov
    unfold TE
    rw [R.PsE_rp d hrp, hr]
    have m := mgS4_l1 d hd (R.qN (c + t + d)) t hl4 hld
    push_cast at m ⊢
    linarith

include hreg hd hev hconn in
/-- The interval ends at a non-separating pair of small cuts. -/
lemma blk_pair {c t : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hat : R.nextRP d c = c + t + d + 1)
    (han : c + t + d + 1 < R.n) (hs : R.Sm d (c + t + d))
    (hsum : R.qN (c + t + d) + R.qN (c + t + d + 1) ≠ d) :
    R.BU c (c + t + d + 1) (R.TE d c (c + t + d + 1) - 1 / (d : ℝ) ^ 6) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hrp : R.RP d (c + t + d + 1) := by rw [← hat]; exact a3 (by omega)
  have hl2 := R.qN_two d hreg hev hconn (i := c + t + d + 1) (by omega) han
  have hld := R.sm_le d hreg hev hrp.1
  have hg2 := R.qN_two d hreg hev hconn (i := c + t + d) (by omega) (by omega)
  have hgd := R.sm_le d hreg hev hs
  have hps := R.pair_sum d hreg hd hev hs hrp.1
  obtain ⟨x, hx⟩ := R.q_even d hreg (i := c + t + d + 1) han.le hev
  obtain ⟨y, hy⟩ := R.q_even d hreg (i := c + t + d) (by omega) hev
  obtain ⟨z, hz⟩ := hev
  have hgl : d + 2 ≤ R.qN (c + t + d) + R.qN (c + t + d + 1) := by omega
  have hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i) := fun i h1 h2 =>
    R.high_between d hreg hd ⟨z, hz⟩ hc (by omega) (by omega)
  have cov := R.blkPairNS d hreg hd (by omega : 1 ≤ R.kLE d c) hkd hkq hhigh hg2 hl2 hgd hld hgl
    (R.q_eq_qN _) (R.q_eq_qN _) han
  apply R.bu_of hc1 (show c + t + d + 1 - c = t + d + 1 by omega) (by omega) han.le cov
  unfold TE
  rw [R.PsE_rp d hrp, show c + t + d + 1 - c = t + d + 1 by omega]
  have m := mgS5_l1 d hd (R.qN (c + t + d)) (R.qN (c + t + d + 1)) t hg2 hl2 hgd hld hgl
  push_cast at m ⊢
  linarith

include hreg in
lemma sep_pair_at {i : ℕ} (hi : i + 1 < R.n) (h : R.qN i + R.qN (i + 1) = d) : R.Sep i := by
  apply R.sep_of_pair d (by omega) (hreg _ (by omega))
  rw [R.q_eq_qN, R.q_eq_qN]; exact_mod_cast h

include hreg hd hev hconn in
/-- The interval ends at a separating pair, at distance more than `d + 1`. -/
lemma blk_long {c t : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (ht1 : 1 ≤ t)
    (hat : R.nextRP d c = c + t + d + 1) (han : c + t + d + 1 < R.n) (hs : R.Sm d (c + t + d))
    (hsum : R.qN (c + t + d) + R.qN (c + t + d + 1) = d) :
    R.BU c (c + t + d + 1) (R.TE d c (c + t + d + 1) - 1 / (d : ℝ) ^ 6) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hrp : R.RP d (c + t + d + 1) := by rw [← hat]; exact a3 (by omega)
  have hl2 := R.qN_two d hreg hev hconn (i := c + t + d + 1) (by omega) han
  have hld := R.sm_le d hreg hev hrp.1
  have hsep := R.sep_pair_at d hreg (i := c + t + d) han hsum
  have hqg : R.q (c + t + d) = (d : ℝ) - (R.qN (c + t + d + 1) : ℕ) := by
    have : ((R.qN (c + t + d) : ℕ) : ℝ) + ((R.qN (c + t + d + 1) : ℕ) : ℝ) = d := by
      exact_mod_cast hsum
    rw [R.q_eq_qN]; linarith
  have hhigh : ∀ i, 1 ≤ i → i ≤ t → (d : ℝ) ≤ R.q (c + i) := fun i h1 h2 =>
    R.high_between d hreg hd hev hc (by omega) (by omega)
  have cov := R.blkLongSep d hreg hd hk2 hkd hkq ht1 hhigh hl2 hld hsep hqg (by omega)
  apply R.bu_of hc1 (show c + t + d + 1 - c = d + 1 + t by omega) (by omega) han.le cov
  unfold TE
  rw [R.PsE_rp d hrp, show c + t + d + 1 - c = t + d + 1 by omega]
  have m := mgS2_l1 d hd (R.qN (c + t + d + 1)) t hl2 hld ht1
  push_cast at m ⊢
  linarith

include hreg hd hev in
lemma gap_mk {c : ℕ} (hrc : R.SepRP d c) (hsep : R.Sep (c + d)) (han : c + d + 1 < R.n)
    (hsum : R.q c + R.q (c + d) = d) : R.gapAt d c := by
  have hi := R.sm_inner d hreg hd hev hrc.1.1
  have sepL : R.Sep (c - 1) :=
    R.sep_pair_at d hreg (i := c - 1) (by omega) (by rw [show c - 1 + 1 = c by omega]; exact hrc.2.2)
  exact ⟨by omega, han, sepL, hsep, R.gap_of_sep d hreg (by omega) (by omega) sepL hsep hsum⟩

include hreg hd hev hconn in
/-- The shortest interval ending at a separating pair. -/
lemma blk_S1 {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hat : R.nextRP d c = c + d + 1)
    (han : c + d + 1 < R.n) (hs : R.Sm d (c + d)) (hsum : R.qN (c + d) + R.qN (c + d + 1) = d) :
    R.BU c (c + d + 1) (R.TE d c (c + d + 1)) ∧
      (R.BU c (c + d + 1) (R.TE d c (c + d + 1) - 1 / (d : ℝ) ^ 6) ∨
        (R.RP d c ∧ ¬ R.SepRP d c) ∨ R.gapAt d c) := by
  obtain ⟨hc1, hk2, hkd, hkq, hlam, hnr⟩ := R.left_datum d hreg hd hev hconn hc hL
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : (0 : ℝ) < 1 / (d : ℝ) ^ 6 := by positivity
  have hrp : R.RP d (c + d + 1) := by rw [← hat]; exact a3 (by omega)
  have hl2 := R.qN_two d hreg hev hconn (i := c + d + 1) (by omega) han
  have hld := R.sm_le d hreg hev hrp.1
  have hsep := R.sep_pair_at d hreg (i := c + d) han hsum
  have hsumR : ((R.qN (c + d) : ℕ) : ℝ) + ((R.qN (c + d + 1) : ℕ) : ℝ) = d := by exact_mod_cast hsum
  have hqg : R.q (c + d) = (d : ℝ) - (R.qN (c + d + 1) : ℕ) := by rw [R.q_eq_qN]; linarith
  have hr : c + d + 1 - c = d + 1 := by omega
  by_cases hrc : R.RP d c
  · have e1 : R.kLE d c = R.qN c := by unfold kLE; rw [if_pos hrc]
    rw [e1] at hkq hk2 hkd
    have hkd2 := R.sm_le d hreg hev hrc.1
    have hpk : R.qN (c + d + 1) ≤ R.qN c := by
      have h := R.sep_low d hreg (c := c) (p := R.qN (c + d + 1)) (j := 0) hsep hqg (by omega)
        (by omega) (by omega)
      simp only [Nat.add_zero, R.K_diag, Nat.cast_zero, sub_zero] at h
      rw [R.q_eq_qN] at h; exact_mod_cast h
    have hhi : (d : ℝ) ≤ R.q (c + 1) := R.high_of d hreg (by omega) (by omega) hrc.2
    obtain ⟨x, hx⟩ := R.q_even d hreg (i := c + d + 1) han.le hev
    obtain ⟨y, hy⟩ := R.q_even d hreg (i := c) hc.le hev
    obtain ⟨z, hz⟩ := hev
    have hcases : R.qN (c + d + 1) = 2 ∨ (4 ≤ R.qN (c + d + 1) ∧ R.qN (c + d + 1) + 4 ≤ d) ∨
        R.qN (c + d + 1) + 2 = d := by omega
    rcases hcases with hp2 | ⟨hp4, hpd4⟩ | hpd
    · -- right separator (d - 2, 2)
      have hp2R : ((R.qN (c + d + 1) : ℕ) : ℝ) = 2 := by exact_mod_cast hp2
      have hqg2 : R.q (c + d) = (d : ℝ) - 2 := by rw [hqg, hp2R]
      have covA := R.blkSepA d hreg hd (k := R.qN c) (by omega) hkq hhi hsep hqg2 (by omega)
      simp only [Nat.cast_ofNat] at covA
      have hT : R.TE d c (c + d + 1) = ((d : ℝ) + 1) / (2 * (d : ℝ) - 4) +
          (1 / (R.qN c : ℝ) - 1 / ((d : ℝ) - (R.qN c : ℝ))) / 2 -
          (1 / (2 : ℝ) - 1 / ((d : ℝ) - (2 : ℝ))) / 2 := by
        unfold TE; rw [R.PsE_rp d hrc, R.PsE_rp d hrp, hp2R, hr]; push_cast; ring
      refine ⟨R.bu_of hc1 hr (by omega) han.le covA ?_, ?_⟩
      · rw [hT]; have m := mgS1a_l1 d hd (R.qN c) hk2 hkd2; linarith
      by_cases h44 : 4 ≤ R.qN c ∧ R.qN c + 4 ≤ d
      · left
        apply R.bu_of hc1 hr (by omega) han.le covA
        rw [hT]; have m := mgS1aS_l1 d hd (R.qN c) h44.1 h44.2; linarith
      by_cases hsr : R.SepRP d c
      swap
      · exact Or.inr (Or.inl ⟨hrc, hsr⟩)
      have hk : R.qN c = 2 ∨ R.qN c + 2 = d := by omega
      rcases hk with hk | hk
      · right; right
        apply R.gap_mk d hreg hd ⟨z, hz⟩ hsr hsep han
        rw [hqg2, R.q_eq_qN, hk]; push_cast; ring
      · left
        have hkR : ((R.qN c : ℕ) : ℝ) = (d : ℝ) - 2 := by
          rw [show R.qN c = d - 2 by omega, Nat.cast_sub (by omega)]; norm_num
        have sepL : R.Sep (c - 1) := R.sep_pair_at d hreg (i := c - 1) (by omega)
          (by rw [show c - 1 + 1 = c by omega]; exact hsr.2.2)
        have covM := R.blkSepMixed d hreg hd hc1 sepL (by rw [R.q_eq_qN, hkR]) hsep hqg2 (by omega)
        apply R.bu_of hc1 hr (by omega) han.le covM
        rw [hT, hkR]; have m := mgS1d_l1 d hd; linarith
    · -- right separator (d - p, p), 4 ≤ p ≤ d - 4
      have covC := R.blkSepCodex d hreg hd hp4 hpd4 hpk (by omega) hkq hsep hqg (by omega)
      have hstr : R.BU c (c + d + 1) (R.TE d c (c + d + 1) - 1 / (d : ℝ) ^ 6) := by
        apply R.bu_of hc1 hr (by omega) han.le covC
        unfold TE; rw [R.PsE_rp d hrc, R.PsE_rp d hrp, hr]; push_cast
        have m := mgS1c_l1 d hd (R.qN (c + d + 1)) (R.qN c) hp4 hpd4 hpk hkd2; linarith
      exact ⟨BU.mono R hstr (by linarith), Or.inl hstr⟩
    · -- right separator (2, d - 2)
      have hk : R.qN c = d - 2 := by omega
      have hpR : ((R.qN (c + d + 1) : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [show R.qN (c + d + 1) = d - 2 by omega, Nat.cast_sub (by omega)]; norm_num
      have hkR : ((R.qN c : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [hk, Nat.cast_sub (by omega)]; norm_num
      have covB := R.blkSepB d hreg hd (p := R.qN (c + d + 1)) hl2 hld
        (by rw [R.q_eq_qN]; exact_mod_cast hpk) hsep hqg (by omega)
      rw [hpR] at covB
      refine ⟨R.bu_of hc1 hr (by omega) han.le covB ?_, ?_⟩
      · unfold TE; rw [R.PsE_rp d hrc, R.PsE_rp d hrp, hr, hpR, hkR]; push_cast
        have m := mgS1b_l1 d hd; linarith
      by_cases hsr : R.SepRP d c
      · right; right
        apply R.gap_mk d hreg hd ⟨z, hz⟩ hsr hsep han
        rw [hqg, R.q_eq_qN, hpR, hkR]; ring
      · exact Or.inr (Or.inl ⟨hrc, hsr⟩)
  · obtain ⟨hq0, hp0, hk0⟩ := hnr hrc
    have hc1' : c = 1 := by
      have hd2 : d + 1 ≤ 2 * d ^ 2 := by nlinarith
      rcases hL with hL | hL | hL
      · exact hL
      · exact absurd hL hrc
      · omega
    subst hc1'
    have covS := R.blkSepStart d hreg hd hl2 hld hsep hqg (by omega)
    have hstr : R.BU 1 (1 + d + 1) (R.TE d 1 (1 + d + 1) - 1 / (d : ℝ) ^ 6) := by
      apply R.bu_of hc1 hr (by omega) han.le covS
      unfold TE; rw [hp0, R.PsE_rp d hrp, hr]; push_cast
      have m := mgS1st_l1 d hd (R.qN (1 + d + 1)) hl2 hld; linarith
    exact ⟨BU.mono R hstr (by linarith), Or.inl hstr⟩

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15a
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD)

set_option maxHeartbeats 1000000 in
/-- The assembly of block estimates into a global comparison with the path. -/
theorem assemble_t (hn : 3 ≤ R.n) (hμ : 0 < R.μ) (hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2)
    (c κ : ℝ) (hc : 0 < c) (hκ : 0 ≤ κ) (L : ℕ) (b : ℕ → ℕ) (m : ℕ) (St : ℕ → Prop)
    (ρ ψ : ℕ → ℝ) (hψ : ∀ k ≤ m, |ψ k| ≤ 1 / 4) (hb0 : b 0 = 1) (hbm : b m = R.n) (hinc : ∀ k < m, b k < b (k + 1))
    (hlen : ∀ k < m, b (k + 1) ≤ b k + L)
    (hρ : ∀ k < m, ρ k ≤ ((b (k + 1) - b k : ℕ) : ℝ) / c + ψ k - ψ (k + 1) - (if St k then κ else 0))
    (hblk : ∀ k < m, ∀ M, (∀ j ∈ Ico (b k) (b (k + 1)), R.μ * R.V j ≤ M) →
      ∑ j ∈ Ico (b k) (b (k + 1)), R.y j ≤ ρ k * M) :
    c * (2 - 2 * Real.cos (Real.pi / R.n)) ≤ R.μ * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) ∧
    ∀ θ : ℝ, 0 ≤ θ →
      R.μ * κ * θ ^ 2 * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
        (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) ≤
        R.n * (R.μ * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) / c - (2 - 2 * Real.cos (Real.pi / R.n))) := by
  obtain ⟨p, hp, hmax⟩ := R.exists_peak
  set P := R.V p with hPdef
  have hP0 : 0 ≤ P := by have := hmax 0 (Nat.zero_le _); rw [R.V_zero] at this; exact this
  have hnR : (3 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hVnn : ∀ i, i ≤ R.n → 0 ≤ R.V i := by
    intro i hi
    have h := R.V_lower hp hmax hi
    have : 0 ≤ P * ((min i (R.n - i) : ℕ) : ℝ) := mul_nonneg hP0 (Nat.cast_nonneg _)
    nlinarith
  -- block maxima
  have hex : ∀ k < m, ∃ j ∈ Ico (b k) (b (k + 1)), ∀ j' ∈ Ico (b k) (b (k + 1)),
      R.V j' ≤ R.V j := by
    intro k hk
    obtain ⟨j, hj, h⟩ := exists_max_image (Ico (b k) (b (k + 1))) R.V
      ⟨b k, by simp [hinc k hk]⟩
    exact ⟨j, hj, h⟩
  choose! J hJ hJmax using hex
  have hbmono : ∀ k ≤ m, b k ≤ R.n ∧ 1 ≤ b k := by
    have up : ∀ k ≤ m, b k ≤ b m := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact le_refl _
      | of_succ k hk ih => exact le_trans (hinc k hk).le ih
    have lo : ∀ k ≤ m, b 0 ≤ b k := by
      intro k hk
      induction k with
      | zero => exact le_refl _
      | succ k ihk => exact le_trans (ihk (by omega)) (hinc k (by omega)).le
    intro k hk; exact ⟨hbm ▸ up k hk, hb0 ▸ lo k hk⟩
  have hJrange : ∀ k < m, J k < R.n := by
    intro k hk; have := hJ k hk; simp only [mem_Ico] at this
    have := (hbmono (k + 1) (by omega)).1; omega
  set M : ℕ → ℝ := fun k => R.V (J k) with hM
  have hMnn : ∀ k < m, 0 ≤ M k := fun k hk => hVnn _ (hJrange k hk).le
  have hMP : ∀ k < m, M k ≤ P := fun k hk => hmax _ (hJrange k hk).le
  -- Step 1-2
  have hX1 : ∑ i ∈ range R.n, R.x i ^ 2 ≤ R.μ * ∑ k ∈ range m, ρ k * M k ^ 2 := by
    rw [R.norm_eq (by omega)]
    have : Ico 1 R.n = Ico (b 0) (b m) := by rw [hb0, hbm]
    rw [this, sum_blocks b m (fun k hk => (hinc k hk).le), mul_sum]
    apply sum_le_sum; intro k hk; simp only [mem_range] at hk
    have hyb : ∑ j ∈ Ico (b k) (b (k + 1)), R.y j ≤ ρ k * (R.μ * M k) := by
      apply hblk k hk; intro j hj
      exact mul_le_mul_of_nonneg_left (hJmax k hk j hj) hμ.le
    calc ∑ j ∈ Ico (b k) (b (k + 1)), R.V j * R.y j
        ≤ ∑ j ∈ Ico (b k) (b (k + 1)), M k * R.y j := by
          apply sum_le_sum; intro j hj
          have hj' := hj; simp only [mem_Ico] at hj'
          have hjn : j < R.n := by have := (hbmono (k + 1) (by omega)).1; omega
          apply mul_le_mul_of_nonneg_right (hJmax k hk j hj)
          exact R.y_nonneg (by have := (hbmono k (by omega)).2; omega) hjn
      _ = M k * ∑ j ∈ Ico (b k) (b (k + 1)), R.y j := by rw [mul_sum]
      _ ≤ M k * (ρ k * (R.μ * M k)) := mul_le_mul_of_nonneg_left hyb (hMnn k hk)
      _ = R.μ * (ρ k * M k ^ 2) := by ring
  -- Step 3-4
  set s := ∑ j ∈ Ico 1 R.n, R.V j ^ 2 with hs
  set T := ∑ k ∈ (range m).filter St, M k ^ 2 with hT
  have hxabs := R.sum_abs_x hp hmax
  have hA : ∀ k < m, ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 ≤
      ∑ j ∈ Ico (b k) (b (k + 1)), R.V j ^ 2 +
        2 * P * L * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by
    intro k hk
    have hcard : ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 =
        ∑ j ∈ Ico (b k) (b (k + 1)), M k ^ 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hcard]
    have hsub : ∑ j ∈ Ico (b k) (b (k + 1)), (M k ^ 2 - R.V j ^ 2) ≤
        ∑ j ∈ Ico (b k) (b (k + 1)), 2 * P * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by
      apply sum_le_sum; intro j hj
      have hj' := hj; simp only [mem_Ico] at hj'
      have hjn : j < R.n := by have := (hbmono (k + 1) (by omega)).1; omega
      have hJk := hJ k hk; simp only [mem_Ico] at hJk
      have hosc := R.V_osc (l := b k) (r := b (k + 1)) (a := J k) (b := j)
        hJk.1 hj'.1 hJk.2 hj'.2
      have h1 : M k - R.V j ≤ ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| :=
        le_trans (le_abs_self _) hosc
      have h2 : M k + R.V j ≤ 2 * P := by
        have := hmax j hjn.le; have := hMP k hk; linarith
      have h3 : 0 ≤ M k - R.V j := by have := hJmax k hk j hj; simp only [hM]; linarith
      have h4 : 0 ≤ M k + R.V j := by have := hMnn k hk; have := hVnn j hjn.le; linarith
      calc M k ^ 2 - R.V j ^ 2 = (M k - R.V j) * (M k + R.V j) := by ring
        _ ≤ (∑ i ∈ Ico (b k) (b (k + 1)), |R.x i|) * (2 * P) := by
          apply mul_le_mul h1 h2 h4; exact le_trans h3 h1
        _ = _ := by ring
    rw [sum_sub_distrib] at hsub
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsub
    have hlenk : ((b (k + 1) - b k : ℕ) : ℝ) ≤ L := by
      have := hlen k hk; exact_mod_cast (by omega : b (k + 1) - b k ≤ L)
    have hnn : 0 ≤ 2 * P * ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| := by positivity
    have h5 := mul_le_mul_of_nonneg_right hlenk hnn
    have h6 : ∑ j ∈ Ico (b k) (b (k + 1)), M k ^ 2 = ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [h6]; nlinarith
  have hAll : ∑ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 ≤ s + 4 * L * P ^ 2 := by
    have h1 := sum_le_sum (s := range m) (fun k hk => hA k (mem_range.mp hk))
    rw [sum_add_distrib, ← mul_sum] at h1
    have h2 : ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)), R.V j ^ 2 = s := by
      rw [hs, ← sum_blocks b m (fun k hk => (hinc k hk).le), hb0, hbm]
    have h3 : ∑ k ∈ range m, ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| ≤ 2 * P := by
      rw [← sum_blocks b m (fun k hk => (hinc k hk).le), hb0, hbm]
      refine le_trans ?_ hxabs
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      · intros; positivity
    rw [h2] at h1
    have : 0 ≤ 2 * P * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  have hρsum : ∑ k ∈ range m, ρ k * M k ^ 2 ≤ (s + 4 * ((L : ℝ) + c) * P ^ 2) / c - κ * T := by
    have h1 : ∑ k ∈ range m, ρ k * M k ^ 2 ≤ ∑ k ∈ range m,
        ((((b (k + 1) - b k : ℕ) : ℝ) * M k ^ 2 / c - (if St k then κ * M k ^ 2 else 0)) +
          (ψ k - ψ (k + 1)) * M k ^ 2) := by
      apply sum_le_sum; intro k hk; simp only [mem_range] at hk
      have := mul_le_mul_of_nonneg_right (hρ k hk) (sq_nonneg (M k))
      split_ifs at this ⊢ with hS
      · calc ρ k * M k ^ 2 ≤ _ := this
          _ = _ := by ring
      · calc ρ k * M k ^ 2 ≤ _ := this
          _ = _ := by ring
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_filter] at h1
    have h2 : ∑ k ∈ (range m).filter St, κ * M k ^ 2 = κ * T := by rw [hT, mul_sum]
    rw [h2] at h1
    -- the telescoping boundary term
    set S : ℕ → ℝ := fun k => ∑ i ∈ Ico (b k) (b (k + 1)), |R.x i| with hSdef
    have hS0 : ∀ k, 0 ≤ S k := fun k => sum_nonneg (fun _ _ => abs_nonneg _)
    have hSsum : ∑ k ∈ range m, S k ≤ 2 * P := by
      simp only [hSdef]
      rw [← sum_blocks b m (fun k hk => (hinc k hk).le), hb0, hbm]
      refine le_trans ?_ hxabs
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [mem_Ico, mem_range] at hi ⊢; omega
      · intros; positivity
    have hm1 : 1 ≤ m := by
      by_contra h; push Not at h
      have : m = 0 := by omega
      rw [this, hb0] at hbm; omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hid : ∀ k, (ψ k - ψ (k + 1)) * M k ^ 2 =
        ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2) - (ψ (k + 1) * M (k + 1) ^ 2 - ψ k * M k ^ 2) := by
      intro k; ring
    have htel0 : ∑ k ∈ range (m' + 1), (ψ k - ψ (k + 1)) * M k ^ 2 =
        ∑ k ∈ range m', ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2) + ψ 0 * M 0 ^ 2 -
          ψ (m' + 1) * M m' ^ 2 := by
      rw [sum_range_succ, sum_congr rfl (fun k _ => hid k), sum_sub_distrib,
        sum_range_sub (fun k => ψ k * M k ^ 2) m']
      ring
    have hterm : ∀ k < m', ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2) ≤ P / 2 * (S k + S (k + 1)) := by
      intro k hk1'
      have hk : k < m' + 1 := by omega
      have hk1 : k + 1 < m' + 1 := by omega
      have hJk := hJ k hk; have hJk1 := hJ (k + 1) hk1
      simp only [mem_Ico] at hJk hJk1
      have hosc := R.V_osc (l := b k) (r := b (k + 1 + 1)) (a := J (k + 1)) (b := J k)
        (by have := hinc k hk; omega) hJk.1 hJk1.2 (by have := hinc (k + 1) hk1; omega)
      have hsplit : ∑ i ∈ Ico (b k) (b (k + 1 + 1)), |R.x i| = S k + S (k + 1) := by
        simp only [hSdef]
        rw [sum_Ico_consecutive _ (hinc k hk).le (hinc (k + 1) hk1).le]
      rw [hsplit] at hosc
      have hψk := hψ (k + 1) (by omega)
      have hm1 := hMnn k hk; have hm2 := hMnn (k + 1) hk1
      have hp1 := hMP k hk; have hp2 := hMP (k + 1) hk1
      have hab : |M (k + 1) ^ 2 - M k ^ 2| ≤ 2 * P * (S k + S (k + 1)) := by
        rw [show M (k + 1) ^ 2 - M k ^ 2 = (M (k + 1) - M k) * (M (k + 1) + M k) by ring,
          abs_mul, abs_of_nonneg (by linarith : 0 ≤ M (k + 1) + M k)]
        have : |M (k + 1) - M k| ≤ S k + S (k + 1) := hosc
        have h0 : 0 ≤ S k + S (k + 1) := add_nonneg (hS0 _) (hS0 _)
        nlinarith [abs_nonneg (M (k + 1) - M k)]
      calc ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2)
          ≤ |ψ (k + 1)| * |M (k + 1) ^ 2 - M k ^ 2| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ 1 / 4 * (2 * P * (S k + S (k + 1))) :=
            mul_le_mul hψk hab (abs_nonneg _) (by norm_num)
        _ = P / 2 * (S k + S (k + 1)) := by ring
    have hs1 : ∑ k ∈ range m', S k ≤ 2 * P := by
      have := sum_range_succ S m'; have := hS0 m'; linarith
    have hs2 : ∑ k ∈ range m', S (k + 1) ≤ 2 * P := by
      have := sum_range_succ' S m'; have := hS0 0; linarith
    have hend : ψ 0 * M 0 ^ 2 - ψ (m' + 1) * M m' ^ 2 ≤ P ^ 2 / 2 := by
      have a1 := hψ 0 (by omega); have a2 := hψ (m' + 1) le_rfl
      have b1 := hMnn 0 (by omega); have b2 := hMP 0 (by omega)
      have b3 := hMnn m' (by omega); have b4 := hMP m' (by omega)
      have c1 : M 0 ^ 2 ≤ P ^ 2 := by nlinarith
      have c2 : M m' ^ 2 ≤ P ^ 2 := by nlinarith
      have d1 : ψ 0 * M 0 ^ 2 ≤ 1 / 4 * P ^ 2 := by
        have := le_abs_self (ψ 0)
        nlinarith [sq_nonneg (M 0)]
      have d2 : -(ψ (m' + 1) * M m' ^ 2) ≤ 1 / 4 * P ^ 2 := by
        have := neg_abs_le (ψ (m' + 1))
        nlinarith [sq_nonneg (M m')]
      linarith
    have htel : ∑ k ∈ range (m' + 1), (ψ k - ψ (k + 1)) * M k ^ 2 ≤ 3 * P ^ 2 := by
      rw [htel0]
      have : ∑ k ∈ range m', ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2) ≤ 2 * P ^ 2 :=
        calc ∑ k ∈ range m', ψ (k + 1) * (M (k + 1) ^ 2 - M k ^ 2)
            ≤ ∑ k ∈ range m', P / 2 * (S k + S (k + 1)) :=
              sum_le_sum (fun k hk => hterm k (mem_range.mp hk))
          _ = P / 2 * (∑ k ∈ range m', S k + ∑ k ∈ range m', S (k + 1)) := by
              rw [← mul_sum, sum_add_distrib]
          _ ≤ P / 2 * (2 * P + 2 * P) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
          _ = 2 * P ^ 2 := by ring
      nlinarith [sq_nonneg P]
    have := div_le_div_of_nonneg_right hAll hc.le
    have e : (s + 4 * ((L : ℝ) + c) * P ^ 2) / c = (s + 4 * L * P ^ 2) / c + 4 * P ^ 2 := by
      field_simp; ring
    rw [e]; nlinarith [sq_nonneg P]
  -- Step 5: path comparison
  have hsine := sineBound R.n (by omega) R.V R.V_zero R.V_n
  have hsV : ∑ i ∈ range R.n, R.V i ^ 2 = s := by
    rw [hs, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), R.V_zero]; simp
  have hsx : ∑ i ∈ range R.n, (R.V (i + 1) - R.V i) ^ 2 = ∑ i ∈ range R.n, R.x i ^ 2 := by
    apply sum_congr rfl; intro i _; rw [R.V_succ]; ring
  rw [hsV, hsx] at hsine
  set lam := 2 - 2 * Real.cos (Real.pi / R.n) with hlam
  -- Step 6: the peak is controlled by s
  have hPs : P ^ 2 * (R.n - 2) ≤ 32 * s := by
    set a := R.n / 4 + 1
    set bb := R.n - R.n / 4
    have hsub : ∑ j ∈ Ico a bb, R.V j ^ 2 ≤ s := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intros; positivity
    have hlow : ∀ j ∈ Ico a bb, P / 4 ≤ R.V j := by
      intro j hj; simp only [mem_Ico] at hj
      have h := R.V_lower hp hmax (i := j) (by omega)
      have hmin : (R.n : ℝ) ≤ 4 * ((min j (R.n - j) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : R.n ≤ 4 * min j (R.n - j))
      have hnpos : (0 : ℝ) < R.n := by linarith
      have : P * R.n ≤ 4 * (R.n * R.V j) := by nlinarith
      nlinarith
    have hsq : ∑ j ∈ Ico a bb, (P / 4) ^ 2 ≤ ∑ j ∈ Ico a bb, R.V j ^ 2 := by
      apply sum_le_sum; intro j hj
      have := hlow j hj
      have : 0 ≤ P / 4 := by positivity
      nlinarith
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsq
    have hcnt : ((R.n : ℝ) - 2) / 2 ≤ ((bb - a : ℕ) : ℝ) := by
      have : R.n - 2 ≤ 2 * (bb - a) := by omega
      have h' : ((R.n - 2 : ℕ) : ℝ) ≤ 2 * ((bb - a : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    have : ((R.n : ℝ) - 2) / 2 * (P / 4) ^ 2 ≤ ((bb - a : ℕ) : ℝ) * (P / 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hcnt (sq_nonneg _)
    nlinarith
  have hn2 : (0 : ℝ) < R.n - 2 := by linarith
  have hP2 : P ^ 2 ≤ 32 * s / (R.n - 2) := by rw [le_div_iff₀ hn2]; linarith
  have hTnn : 0 ≤ T := by rw [hT]; apply sum_nonneg; intros; positivity
  -- combine
  have hmain : lam * s ≤ R.μ * (s * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) / c - κ * T) := by
    have h1 : (s + 4 * ((L : ℝ) + c) * P ^ 2) / c ≤ s * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) / c := by
      apply div_le_div_of_nonneg_right _ hc.le
      have : 4 * ((L : ℝ) + c) * P ^ 2 ≤ 4 * ((L : ℝ) + c) * (32 * s / (R.n - 2)) :=
        mul_le_mul_of_nonneg_left hP2 (by have := hc.le; positivity)
      have : s * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) = s + 4 * ((L : ℝ) + c) * (32 * s / (R.n - 2)) := by
        field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left (le_trans hρsum (by linarith : (s + 4 * ((L : ℝ) + c) * P ^ 2) / c -
      κ * T ≤ s * (1 + 128 * ((L : ℝ) + c) / (R.n - 2)) / c - κ * T)) hμ.le
    linarith
  have hspos : 0 < s := by
    by_contra hneg; push Not at hneg
    have hs0 : s = 0 := le_antisymm hneg (by rw [hs]; positivity)
    have hPz : P = 0 := by
      have : P ^ 2 ≤ 0 := by rw [hs0] at hP2; simpa using hP2
      nlinarith
    have hM0 : ∀ k ∈ range m, ρ k * M k ^ 2 = 0 := by
      intro k hk; simp only [mem_range] at hk
      have h1 := hMnn k hk; have h2 := hMP k hk; rw [hPz] at h2
      have : M k = 0 := le_antisymm h2 h1
      rw [this]; ring
    rw [sum_eq_zero hM0, mul_zero] at hX1; linarith
  set e := 128 * ((L : ℝ) + c) / (R.n - 2) with he
  set A := R.μ * (1 + e) / c with hAdef
  have e1 : R.μ * (s * (1 + e) / c - κ * T) = A * s - R.μ * κ * T := by rw [hAdef]; ring
  rw [e1] at hmain
  have hμκT : 0 ≤ R.μ * κ * T := by positivity
  have hlamA : lam ≤ A := by
    have : (lam - A) * s ≤ 0 := by linarith [show (lam - A) * s = lam * s - A * s by ring]
    by_contra h; push Not at h; have := mul_pos (sub_pos.mpr h) hspos; linarith
  refine ⟨?_, ?_⟩
  · rw [hAdef, le_div_iff₀ hc] at hlamA; linarith
  · intro θ hθ
    set N := (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
        (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) with hN
    -- T ≥ N P² θ²
    have hTlow : N * (P * θ) ^ 2 ≤ T := by
      rw [hN, hT]
      have hsub : (range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧ (b k : ℝ) + θ * R.n ≤ R.n)
          ⊆ (range m).filter St := by
        intro k hk; simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum; intro k hk; simp only [mem_filter, mem_range] at hk
      have hbk := hbmono k hk.1.le
      have hl := R.V_lower hp hmax (i := b k) hbk.1
      have hmin : θ * R.n ≤ ((min (b k) (R.n - b k) : ℕ) : ℝ) := by
        rcases le_total (b k) (R.n - b k) with h | h
        · rw [min_eq_left h]; exact hk.2.2.1
        · rw [min_eq_right h, Nat.cast_sub hbk.1]; linarith [hk.2.2.2]
      have hnpos : (0 : ℝ) < R.n := by linarith
      have hVb : P * θ ≤ R.V (b k) := by
        have : P * (θ * R.n) ≤ R.n * R.V (b k) := le_trans (mul_le_mul_of_nonneg_left hmin hP0) hl
        have h' : (P * θ) * R.n ≤ R.V (b k) * R.n := by linarith [show P * (θ * R.n) = (P * θ) * R.n by ring, show (R.n:ℝ) * R.V (b k) = R.V (b k) * R.n by ring]
        exact le_of_mul_le_mul_right h' hnpos
      have hJk := hJ k hk.1; simp only [mem_Ico] at hJk
      have hbJ : R.V (b k) ≤ M k := hJmax k hk.1 (b k) (by simp [hinc k hk.1])
      have : 0 ≤ P * θ := by positivity
      have hle : P * θ ≤ M k := le_trans hVb hbJ
      calc (P * θ) ^ 2 = (P * θ) * (P * θ) := by ring
        _ ≤ M k * M k := mul_le_mul hle hle this (le_trans this hle)
        _ = M k ^ 2 := by ring
    have hsP : s ≤ R.n * P ^ 2 := by
      rw [hs]
      calc ∑ j ∈ Ico 1 R.n, R.V j ^ 2 ≤ ∑ j ∈ Ico 1 R.n, P ^ 2 := by
            apply sum_le_sum; intro j hj; simp only [mem_Ico] at hj
            have := hmax j hj.2.le; have := hVnn j hj.2.le; nlinarith
        _ = ((R.n - 1 : ℕ) : ℝ) * P ^ 2 := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ R.n * P ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast Nat.sub_le _ _
    have hPpos : 0 < P ^ 2 := by
      rcases (sq_nonneg P).lt_or_eq with h | h
      · exact h
      · exfalso; have := hsP; rw [← h] at this; linarith
    have hbr : 0 ≤ A - lam := by linarith
    have h1 : R.μ * κ * T ≤ s * (A - lam) := by
      linarith [show s * (A - lam) = A * s - lam * s by ring]
    have h2 : s * (A - lam) ≤ R.n * P ^ 2 * (A - lam) := mul_le_mul_of_nonneg_right hsP hbr
    have h3 : R.μ * κ * (N * (P * θ) ^ 2) ≤ R.μ * κ * T :=
      mul_le_mul_of_nonneg_left hTlow (by positivity)
    have : (R.μ * κ * θ ^ 2 * N) * P ^ 2 ≤ (R.n * (A - lam)) * P ^ 2 := by
      calc (R.μ * κ * θ ^ 2 * N) * P ^ 2 = R.μ * κ * (N * (P * θ) ^ 2) := by ring
        _ ≤ R.μ * κ * T := h3
        _ ≤ s * (A - lam) := h1
        _ ≤ R.n * P ^ 2 * (A - lam) := h2
        _ = _ := by ring
    have := le_of_mul_le_mul_right this hPpos
    rw [hAdef, he] at this; exact this

end RD

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15r
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

/-- What the block lemma for even regular degree `d ≥ 6` gives at rank level: the analog of
`quarticBlocksRD` in the telescoping form of `assemble_t`, with standard gaps as regular blocks. -/
def EvenBlocks (d L : ℕ) (κ : ℝ) : Prop := ∀ R : RD, L ≤ R.n → (∀ w < R.n, R.deg w = d) →
  (∀ i ∈ Ico 1 R.n, 1 ≤ R.q i) → ∃ (m : ℕ) (b : ℕ → ℕ) (ρ ψ : ℕ → ℝ) (St : ℕ → Prop),
    (∀ k ≤ m, |ψ k| ≤ 1 / 4) ∧
    b 0 = 1 ∧ b m = R.n ∧ (∀ k < m, b k < b (k + 1)) ∧ (∀ k < m, b (k + 1) ≤ b k + L) ∧
    (∀ k < m, ρ k ≤ ((b (k + 1) - b k : ℕ) : ℝ) / (2 * (d : ℝ) - 4) + ψ k - ψ (k + 1) -
      (if St k then κ else 0)) ∧
    (∀ k < m, R.Bnd (b k) (b (k + 1)) (ρ k)) ∧
    (∀ k < m, ¬ St k → R.gapAt d (b k) ∧ b (k + 1) = b k + d + 1)

namespace RD

variable (R : RD)

/-- The lower bound and the regular-block count for `d`-regular rank data, from `EvenBlocks`. -/
theorem evenClass (d L : ℕ) (hd : 6 ≤ d) (κ : ℝ) (hκ : 0 < κ) (hB : EvenBlocks d L κ)
    (hreg : ∀ w < R.n, R.deg w = d)
    (hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i)
    (hn : d + 1 ≤ R.n) (hnL : L ≤ R.n) (hμ0 : 0 < R.μ) (hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2) :
    ∃ m : ℕ, ∃ b : ℕ → ℕ, ∃ St : ℕ → Prop, b 0 = 1 ∧ b m = R.n ∧ (∀ k < m, b k < b (k + 1)) ∧
      (∀ k < m, ¬ St k → R.gapAt d (b k) ∧ b (k + 1) = b k + d + 1) ∧
      (2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / R.n)) ≤
        R.μ * (1 + 128 * (((L + 1 : ℕ) : ℝ) + (2 * (d : ℝ) - 4)) / (R.n - 2)) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        R.μ * κ * θ ^ 2 *
          (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) ≤
          R.n * (R.μ * (1 + 128 * (((L + 1 : ℕ) : ℝ) + (2 * (d : ℝ) - 4)) / (R.n - 2)) /
            (2 * (d : ℝ) - 4) - (2 - 2 * Real.cos (Real.pi / R.n))) ∧
        (R.n : ℝ) - 1 ≤ ((d : ℝ) + 1) * (((range m).filter (fun k => ¬ St k)).card : ℝ) +
          ((L + 1 : ℕ) : ℝ) * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) + 2 * θ * R.n + ((L + 1 : ℕ) : ℝ) := by
  obtain ⟨m, b, ρ, ψ, St, hψ, hb0, hbm, hinc0, hlen0, hρ, hblk, hregb⟩ :=
    hB R hnL hreg (fun i hi => hconn i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have hlen : ∀ k < m, b (k + 1) ≤ b k + (L + 1) := fun k hk => by have := hlen0 k hk; omega
  have hc : (0 : ℝ) < 2 * (d : ℝ) - 4 := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hA := R.assemble_t (by omega) hμ0 hX (2 * (d : ℝ) - 4) κ hc hκ.le (L + 1) b m St ρ ψ
    hψ hb0 hbm hinc0 hlen hρ (fun k hk => hblk k hk)
  refine ⟨m, b, St, hb0, hbm, hinc0, hregb, hA.1, fun θ hθ => ⟨hA.2 θ hθ, ?_⟩⟩
  set L : ℕ := L + 1 with hL
  -- counting the lengths
  have hinc : ∀ k < m, b k ≤ b (k + 1) := fun k hk => (hinc0 k hk).le
  have htot : ((R.n : ℝ) - 1) = ∑ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) := by
    have := sum_blocks b m hinc (fun _ => (1 : ℝ))
    rw [hb0, hbm] at this
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at this
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; rw [this]
  set mid : ℕ → Prop := fun k => θ * R.n ≤ b k ∧ (b k : ℝ) + θ * R.n ≤ R.n with hmid
  have hsplit : ∀ k ∈ range m, ((b (k + 1) - b k : ℕ) : ℝ) ≤
      (if ¬ St k then ((d : ℝ) + 1) else 0) +
      (if St k ∧ mid k then (L : ℝ) else 0) +
      ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) := by
    intro k hk
    rw [mem_range] at hk
    have hnn : 0 ≤ ∑ j ∈ Ico (b k) (b (k + 1)), ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) :=
      sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    by_cases hg : ¬ St k
    · have e : ((b (k + 1) - b k : ℕ) : ℝ) = (d : ℝ) + 1 := by
        rw [(hregb k hk hg).2, show b k + d + 1 - b k = d + 1 by omega]; push_cast; ring
      rw [if_pos hg, if_neg (fun h => hg h.1), e]; linarith
    push Not at hg
    by_cases hmk : mid k
    · rw [if_neg (not_not.mpr hg), if_pos ⟨hg, hmk⟩]
      have : ((b (k + 1) - b k : ℕ) : ℝ) ≤ L := by
        exact_mod_cast (show b (k + 1) - b k ≤ L by have := hlen k hk; omega)
      linarith
    · rw [if_neg (not_not.mpr hg), if_neg (fun h => hmk h.2)]
      have hcard : ((b (k + 1) - b k : ℕ) : ℝ) = ∑ j ∈ Ico (b k) (b (k + 1)), (1 : ℝ) := by
        simp
      rw [hcard, zero_add, zero_add]
      apply sum_le_sum; intro j hj
      simp only [mem_Ico] at hj
      simp only [hmid, not_and_or, not_le] at hmk
      rcases hmk with h | h
      · have : (j : ℝ) < θ * R.n + L := by
          have : (j : ℝ) < b k + L := by
            exact_mod_cast (show j < b k + L by have := hlen k hk; omega)
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
      · have : (R.n : ℝ) < j + θ * R.n := by
          have : (b k : ℝ) ≤ j := by exact_mod_cast hj.1
          linarith
        rw [if_pos this]; split_ifs <;> norm_num
  have hsum := sum_le_sum hsplit
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have p1 : ∑ k ∈ range m, (if ¬ St k then ((d : ℝ) + 1) else 0) =
      ((d : ℝ) + 1) * (((range m).filter (fun k => ¬ St k)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p2 : ∑ k ∈ range m, (if St k ∧ mid k then (L : ℝ) else 0) =
      (L : ℝ) * (((range m).filter (fun k => St k ∧ θ * R.n ≤ b k ∧
            (b k : ℝ) + θ * R.n ≤ R.n)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have p3 : ∑ k ∈ range m, ∑ j ∈ Ico (b k) (b (k + 1)),
      ((if (j : ℝ) < θ * R.n + L then (1 : ℝ) else 0) +
        (if (R.n : ℝ) < j + θ * R.n then (1 : ℝ) else 0)) ≤ 2 * θ * R.n + L := by
    rw [← sum_blocks b m hinc, hb0, hbm, sum_add_distrib, sum_boole, sum_boole]
    have q1 := cnt_lt R.n (θ * R.n + L) (by positivity)
    have q2 := cnt_gt R.n (θ * R.n) (by positivity)
    linarith
  rw [p1, p2] at hsum
  rw [htot]; linarith

end RD

/-- Graph form: the lower bound and the diameter count for a connected `d`-regular graph. -/
theorem even_graph (d L : ℕ) (hd : 6 ≤ d) (κ : ℝ) (hκ : 0 < κ) (hB : EvenBlocks d L κ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : d + 1 + L ≤ n) (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) :
    (2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n)) ≤
      OMA.S_arxiv_2212_03571_c2.mu G * (1 + 128 * (((L + 1 : ℕ) : ℝ) + (2 * (d : ℝ) - 4)) / (n - 2)) ∧
    ∀ θ : ℝ, 0 ≤ θ → ∃ N Gc : ℕ,
      OMA.S_arxiv_2212_03571_c2.mu G * κ * θ ^ 2 * N ≤
        n * (OMA.S_arxiv_2212_03571_c2.mu G *
          (1 + 128 * (((L + 1 : ℕ) : ℝ) + (2 * (d : ℝ) - 4)) / (n - 2)) / (2 * (d : ℝ) - 4) -
          (2 - 2 * Real.cos (Real.pi / n))) ∧
      (n : ℝ) - 1 ≤ ((d : ℝ) + 1) * Gc + ((L + 1 : ℕ) : ℝ) * N + 2 * θ * n + ((L + 1 : ℕ) : ℝ) ∧
      3 * Gc ≤ G.diam := by
  obtain ⟨hμ, x, hx0, hsum, hL⟩ := OMA.S_arxiv_2212_03571_c2.eigData G (by omega) hG
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμdef
  have heig : ∀ w, (∑ u ∈ G.neighborFinset w, (x w - x u)) = μ * x w := by
    intro w
    have h := congrFun hL w
    rw [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    linarith
  set R := mkRD G x μ heig hsum with hR
  have hRn : R.n = n := rfl
  have hdeg : ∀ w < R.n, R.deg w = d := by
    intro w hw
    rw [mkRD_deg G x μ heig hsum w hw, hreg]
  have hconn : ∀ i, 1 ≤ i → i < R.n → 1 ≤ R.q i := by
    intro i hi1 hi2
    set τ := Tuple.sort x
    have hn0 : 0 < n := by omega
    obtain ⟨p⟩ := hG.preconnected (τ ⟨0, hn0⟩) (τ ⟨i, hi2⟩)
    obtain ⟨a, b, _, _, hab, ha, hb⟩ := cross G τ.symm p i (by simp; omega) (by simp)
    have hRab : R.adj (τ.symm a) (τ.symm b) := (mkRD_adj G x μ heig hsum a b).mp hab
    unfold RD.q RD.E
    beta_reduce
    have hσa : ((τ.symm a : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    have hσb : ((τ.symm b : Fin n) : ℕ) ∈ range R.n := by simp [hRn]
    refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg (fun v _ => ?_)) hσa)
    · refine le_trans ?_ (single_le_sum (fun v _ => ?_) hσb)
      · rw [if_pos ⟨hRab, ha, hb⟩]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hX : 0 < ∑ i ∈ range R.n, R.x i ^ 2 := by
    have h := mkRD_sq G x μ heig hsum; rw [← hR] at h; rw [hRn, h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    have hv2 : 0 < x v ^ 2 := by simp only [Pi.zero_apply] at hv; positivity
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨v, mem_univ _, hv2⟩
  obtain ⟨m, b, St, hb0, hbm, hinc, hregb, hA, hB⟩ := R.evenClass d L hd κ hκ hB hdeg hconn (by omega) (by omega) hμ hX
  refine ⟨hA, fun θ hθ => ⟨_, _, (hB θ hθ).1, (hB θ hθ).2, ?_⟩⟩
  convert diam_ge_even G hG R (Tuple.sort x).symm (mkRD_adj G x μ heig hsum) hRn d m b hb0
    hbm hinc (fun k => ¬ St k) hregb using 3
  ext k; simp

set_option maxHeartbeats 1000000 in
/-- Stability for even regular degree `d ≥ 6` from the block lemma: lane 3's `stab_even` statement
for this `d`, given `EvenBlocks d L κ`. -/
theorem stab_even_of_blocks (d : ℕ) (hd : 6 ≤ d) (L : ℕ) (κ : ℝ) (hκ : 0 < κ)
    (hB : EvenBlocks d L κ) (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      G.Connected → G.IsRegularOfDegree d →
      OMA.S_arxiv_2212_03571_c2.mu G ≤
        (1 + δ) * (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) →
      (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ) := by
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 2 * (d : ℝ) - 4 := ⟨_, rfl⟩
  have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < c := by rw [hcd]; linarith
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℝ, Lb = ((L + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLbpos : 0 < Lb := by rw [hLb]; positivity
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = Lb + c := ⟨_, rfl⟩
  have hLrpos : 0 < Lr := by rw [hLr]; linarith
  set θ : ℝ := ε / 8 with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set δ : ℝ := min 1 (κ * θ ^ 2 * c * ε / (12 * Lb)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; apply lt_min one_pos; positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ κ * θ ^ 2 * c * ε / (12 * Lb) := min_le_right _ _
  refine ⟨δ, hδpos, ⌈8 * C / δ + 1024 * Lr / δ + 4 * (1 + Lb) / ε⌉₊ + (d + 1 + L), by omega, ?_⟩
  intro n hn G hG hreg hμup
  have hN := Nat.le_ceil (8 * C / δ + 1024 * Lr / δ + 4 * (1 + Lb) / ε)
  have hnR : (⌈8 * C / δ + 1024 * Lr / δ + 4 * (1 + Lb) / ε⌉₊ : ℝ) + ((d : ℝ) + 1) ≤ n := by
    exact_mod_cast (show ⌈8 * C / δ + 1024 * Lr / δ + 4 * (1 + Lb) / ε⌉₊ + (d + 1) ≤ n by omega)
  have hnd : d + 1 + L ≤ n := by omega
  have hn3R : (3 : ℝ) ≤ n := by linarith
  have t1 : 0 ≤ 8 * C / δ := by positivity
  have t2 : 0 ≤ 1024 * Lr / δ := by positivity
  have t3 : 0 ≤ 4 * (1 + Lb) / ε := by positivity
  have hCn : C / n ≤ δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * C / δ ≤ n := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hAn : 128 * Lr / ((n : ℝ) - 2) ≤ δ / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have : 1024 * Lr / δ ≤ (n : ℝ) - 2 := by linarith
    rw [div_le_iff₀ hδpos] at this; linarith
  have hLn : (1 + Lb) / n ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (1 + Lb) / ε ≤ n := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  obtain ⟨hA, hB'⟩ := even_graph d L hd κ hκ hB G hnd hG hreg
  obtain ⟨Nθ, Gc, hB1, hB2, hB3⟩ := hB' θ hθpos.le
  rw [← hLb, ← hcd, ← hLr] at hA hB1
  rw [← hLb] at hB2
  set μ := OMA.S_arxiv_2212_03571_c2.mu G with hμ
  set lam := 2 - 2 * Real.cos (Real.pi / n) with hlam
  have hlam : 0 < lam := lam_pos (by omega)
  set A := 1 + 128 * Lr / ((n : ℝ) - 2) with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ 128 * Lr / ((n : ℝ) - 2) := div_nonneg (by positivity) (by linarith)
    linarith
  have hA2 : A ≤ 1 + δ / 8 := by linarith
  have hμup' : μ ≤ (1 + δ) * (1 + C / n) * (c * lam) := by rw [hcd]; exact hμup
  have hμlow : c * lam / 2 ≤ μ := by
    have h2 : A ≤ 2 := by linarith
    have hpos : 0 ≤ c * lam := by positivity
    have hμ0 : 0 ≤ μ := by
      by_contra h; push Not at h
      have : μ * A < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    have : μ * A ≤ μ * 2 := mul_le_mul_of_nonneg_left h2 hμ0
    linarith
  have hCn0 : 0 ≤ C / n := by positivity
  have he := e1_aux δ (C / n) A hδpos hδ1 hCn0 hCn hA1 hA2
  have hup := hup_aux μ A c lam δ (C / n) hc hlam (by linarith) hμup' he
  have h1 : μ * κ * θ ^ 2 * Nθ ≤ n * (2 * δ * lam) :=
    le_trans hB1 (mul_le_mul_of_nonneg_left hup (by positivity))
  have h4 : δ * (12 * Lb) ≤ κ * θ ^ 2 * c * ε := by
    rw [le_div_iff₀ (by positivity)] at hδ2; linarith
  have hNθ := hN_aux μ c lam κ θ Nθ n δ Lb ε hc hlam hκ hθpos (by positivity)
    (by positivity) hLbpos hμlow h1 h4
  have hGc : (1 - ε) * (n : ℝ) ≤ ((d : ℝ) + 1) * Gc := by
    have h1 : (1 + Lb) ≤ ε / 4 * n := by
      rw [div_le_iff₀ (by positivity)] at hLn; linarith
    have h2 : 2 * θ * n = ε / 4 * n := by rw [hθ]; ring
    linarith
  have hdiam : (3 : ℝ) * Gc ≤ G.diam := by exact_mod_cast hB3
  rw [show (1 - ε) * (3 * (n : ℝ) / ((d : ℝ) + 1)) = 3 * ((1 - ε) * n) / ((d : ℝ) + 1) by ring,
    div_le_iff₀ (by positivity)]
  nlinarith

end OMA.P_arxiv_2212_03571_c2
end

-- Part S15l
section
open Finset

namespace OMA.P_arxiv_2212_03571_c2

open Classical

namespace RD

variable (R : RD) (d : ℕ)

lemma TE_add {c y z : ℕ} (h1 : c ≤ y) (h2 : y ≤ z) :
    R.TE d c y + R.TE d y z = R.TE d c z := by
  unfold TE
  rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub (h1.trans h2)]
  ring

variable (hreg : ∀ w < R.n, R.deg w = d) (hd : 6 ≤ d) (hev : Even d)
  (hconn : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i)

include hd in
lemma PsE_abs (c : ℕ) (hconn' : ∀ i ∈ Ico 1 R.n, 1 ≤ R.q i) (hreg' : ∀ w < R.n, R.deg w = d)
    (hev' : Even d) : |R.PsE d c| ≤ 1 / 4 := by
  unfold PsE
  split_ifs with h1 h2
  · rw [abs_neg, abs_of_pos (by norm_num)]
  · exact phiAbs_l1 d hd _ (R.qN_two d hreg' hev' hconn' h2.1.1 (h2.1.2).1) (R.sm_le d hreg' hev' h2.1)
  · simp

include hreg hd hev hconn in
/-- One step of the partition, before merging. -/
lemma blockE {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hn : 2 * d + 2 ≤ R.n) :
    R.BU c (R.nxtE d c) (R.TE d c (R.nxtE d c)) ∧
      (R.BU c (R.nxtE d c) (R.TE d c (R.nxtE d c) - 1 / (d : ℝ) ^ 6) ∨ R.MC d c ∨
        (R.gapAt d c ∧ R.nxtE d c = c + d + 1 ∧ R.SepRP d (c + d + 1))) := by
  obtain ⟨a1, a2, a3, a4⟩ := R.nextRP_spec d c hc
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : (0 : ℝ) < 1 / (d : ℝ) ^ 6 := by positivity
  have hd2 : d + 1 ≤ 2 * d ^ 2 := by nlinarith
  have strict : ∀ {e : ℕ}, R.BU c e (R.TE d c e - 1 / (d : ℝ) ^ 6) →
      R.BU c e (R.TE d c e) ∧ (R.BU c e (R.TE d c e - 1 / (d : ℝ) ^ 6) ∨ R.MC d c ∨
        (R.gapAt d c ∧ e = c + d + 1 ∧ R.SepRP d (c + d + 1))) :=
    fun h => ⟨BU.mono R h (by linarith), Or.inl h⟩
  by_cases h1 : R.nextRP d c ≤ c + 3 * d ^ 2
  · have e : R.nxtE d c = R.nextRP d c := by unfold nxtE; rw [if_pos h1]
    rw [e]
    by_cases ha : R.nextRP d c = R.n
    · rw [ha]; exact strict (R.blk_end d hreg hd hev hconn hc hL hn ha)
    have han : R.nextRP d c < R.n := by omega
    have hrp := a3 han
    by_cases hs : R.Sm d (R.nextRP d c - 1)
    · have hcd : c + d + 1 ≤ R.nextRP d c := by
        by_cases hrc : R.RP d c
        · have hne : c ≠ R.nextRP d c - 1 := by
            intro h; apply hrc.2; rw [show c + 1 = R.nextRP d c by omega]; exact hrp.1
          rcases R.sm_sep d hreg hd hev hrc.1 hs (by omega) with h | h
          · exfalso; apply hrc.2; rw [← h]; exact hs
          · omega
        · rcases hL with hL | hL | hL
          · have := R.sm_inner d hreg hd hev hs; omega
          · exact absurd hL hrc
          · omega
      obtain ⟨t, ht⟩ : ∃ t, R.nextRP d c = c + t + d + 1 := ⟨R.nextRP d c - (c + d + 1), by omega⟩
      rw [ht] at hs han ⊢
      rw [show c + t + d + 1 - 1 = c + t + d by omega] at hs
      by_cases hsum : R.qN (c + t + d) + R.qN (c + t + d + 1) = d
      · rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0
          simp only [Nat.add_zero] at ht hs han hsum ⊢
          obtain ⟨A, B⟩ := R.blk_S1 d hreg hd hev hconn hc hL ht han hs hsum
          have hsr : R.SepRP d (c + d + 1) := by
            refine ⟨by rw [← ht]; exact a3 (by omega), ?_, ?_⟩
            · rw [show c + d + 1 - 1 = c + d by omega]; exact hs
            · rw [show c + d + 1 - 1 = c + d by omega]; exact hsum
          refine ⟨A, ?_⟩
          rcases B with B | ⟨B1, B2⟩ | B
          · exact Or.inl B
          · right; left
            refine ⟨B1, B2, ?_, hsr⟩
            unfold nxtE; rw [if_pos (by omega), ht]
          · exact Or.inr (Or.inr ⟨B, by simp, hsr⟩)
        · exact strict (R.blk_long d hreg hd hev hconn hc hL h0 ht han hs hsum)
      · exact strict (R.blk_pair d hreg hd hev hconn hc hL ht han hs hsum)
    · have hcd : c + d ≤ R.nextRP d c := by
        by_cases hrc : R.RP d c
        · rcases R.sm_sep d hreg hd hev hrc.1 hrp.1 a1 with h | h
          · exfalso; apply hrc.2; rw [← h]; exact hrp.1
          · omega
        · rcases hL with hL | hL | hL
          · have := R.sm_inner d hreg hd hev hrp.1; omega
          · exact absurd hL hrc
          · omega
      obtain ⟨t, ht⟩ : ∃ t, R.nextRP d c = c + t + d := ⟨R.nextRP d c - (c + d), by omega⟩
      rw [ht] at hs han ⊢
      exact strict (R.blk_single d hreg hd hev hconn hc hL ht han hs)
  · exact strict (R.blk_far d hreg hd hev hconn hc hL h1)

include hreg hd hev hconn in
/-- One block of the partition. -/
lemma blockE2 {c : ℕ} (hc : c < R.n) (hL : R.LeftOK d c) (hn : 2 * d + 2 ≤ R.n)
    (hmc : ¬ R.MC d c) :
    R.Bnd c (R.nxt2E d c) (R.TE d c (R.nxt2E d c)) ∧
      (R.Bnd c (R.nxt2E d c) (R.TE d c (R.nxt2E d c) - 1 / (d : ℝ) ^ 6) ∨
        (R.gapAt d c ∧ R.nxt2E d c = c + d + 1)) := by
  have hdR : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : (0 : ℝ) < 1 / (d : ℝ) ^ 6 := by positivity
  obtain ⟨A, B⟩ := R.blockE d hreg hd hev hconn hc hL hn
  obtain ⟨s1, s2, _⟩ := R.nxtE_spec d hd hc
  unfold nxt2E
  split_ifs with hm
  · have hstr : R.BU c (R.nxtE d c) (R.TE d c (R.nxtE d c) - 1 / (d : ℝ) ^ 6) := by
      rcases B with B | B | ⟨_, B2, B3⟩
      · exact B
      · exact absurd B hmc
      · exact absurd (by rw [B2]; exact B3) hm.2.1
    have hy : R.nxtE d c < R.n := (hm.1.1).2.1
    obtain ⟨A', _⟩ := R.blockE d hreg hd hev hconn hy (Or.inr (Or.inl hm.1)) hn
    obtain ⟨t1, t2, _⟩ := R.nxtE_spec d hd hy
    have tele := R.TE_add d (c := c) (y := R.nxtE d c) (z := R.nxtE d (R.nxtE d c)) s1.le t1.le
    have j1 := Bnd.join R s1.le t1.le (hstr _ le_rfl) (A' _ le_rfl)
    have j2 := Bnd.join R s1.le t1.le (hstr _ (by linarith : _ ≤ R.TE d c (R.nxtE d c)))
      (A' _ le_rfl)
    rw [tele] at j2
    rw [show R.TE d c (R.nxtE d c) - 1 / (d : ℝ) ^ 6 + R.TE d (R.nxtE d c) (R.nxtE d (R.nxtE d c)) =
      R.TE d c (R.nxtE d (R.nxtE d c)) - 1 / (d : ℝ) ^ 6 by linarith] at j1
    exact ⟨j2, Or.inl j1⟩
  · refine ⟨A _ le_rfl, ?_⟩
    rcases B with B | B | ⟨B1, B2, _⟩
    · exact Or.inl (B _ le_rfl)
    · exact absurd B hmc
    · exact Or.inr ⟨B1, B2⟩

end RD

/-- The block lemma for even regular degree `d ≥ 6`. -/
theorem evenBlocks_E (d : ℕ) (hd : 6 ≤ d) (hev : Even d) :
    EvenBlocks d (6 * d ^ 2) (1 / (d : ℝ) ^ 6) := by
  intro R hL hreg hconn
  have hd2 : 2 * d + 2 ≤ 6 * d ^ 2 := by nlinarith
  have hn2 : 2 ≤ R.n := by omega
  have hP := R.bb_props d hreg hd hev hn2
  have hex : ∃ k, R.bb d k = R.n := by
    refine ⟨R.n, ?_⟩
    obtain ⟨h1, h2, _, _⟩ := hP R.n
    omega
  have hlt : ∀ k < Nat.find hex, R.bb d k < R.n := by
    intro k hk
    have h1 := (hP k).1
    have h2 := Nat.find_min hex hk
    omega
  have hsucc : ∀ k, R.bb d (k + 1) = R.nxt2E d (R.bb d k) := by
    intro k; simp only [RD.bb]; rw [Function.iterate_succ_apply']
  refine ⟨Nat.find hex, R.bb d,
    fun k => if R.Bnd (R.bb d k) (R.bb d (k + 1))
      (R.TE d (R.bb d k) (R.bb d (k + 1)) - 1 / (d : ℝ) ^ 6) then
      R.TE d (R.bb d k) (R.bb d (k + 1)) - 1 / (d : ℝ) ^ 6 else R.TE d (R.bb d k) (R.bb d (k + 1)),
    fun k => R.PsE d (R.bb d k),
    fun k => R.Bnd (R.bb d k) (R.bb d (k + 1)) (R.TE d (R.bb d k) (R.bb d (k + 1)) - 1 / (d : ℝ) ^ 6),
    fun k _ => R.PsE_abs d hd _ hconn hreg hev, ?_, Nat.find_spec hex, ?_, ?_, ?_, ?_, ?_⟩
  · simp [RD.bb]
  · intro k hk
    rw [hsucc]; exact (R.nxt2E_spec d hd (hlt k hk)).1
  · intro k hk
    rw [hsucc]; exact (R.nxt2E_spec d hd (hlt k hk)).2.2
  · intro k _
    simp only
    unfold RD.TE
    split_ifs <;> simp
  · intro k hk
    have hb := hlt k hk
    obtain ⟨_, _, h3, h4⟩ := hP k
    obtain ⟨A, _⟩ := R.blockE2 d hreg hd hev hconn hb (h3 hb) (by omega) h4
    simp only
    rw [hsucc]
    split_ifs with h
    · exact h
    · exact A
  · intro k hk hst
    simp only at hst
    have hb := hlt k hk
    obtain ⟨_, _, h3, h4⟩ := hP k
    obtain ⟨_, B⟩ := R.blockE2 d hreg hd hev hconn hb (h3 hb) (by omega) h4
    rw [hsucc] at hst ⊢
    rcases B with B | B
    · exact absurd B hst
    · exact B

/-- Lane 3's part of S15: the block lemma for every even degree `d ≥ 6`. -/
theorem evenBlocks_all : ∀ d ≥ 6, Even d → ∃ L κ, 0 < κ ∧ EvenBlocks d L κ := by
  intro d hd hev
  refine ⟨6 * d ^ 2, 1 / (d : ℝ) ^ 6, by positivity, evenBlocks_E d hd hev⟩

end OMA.P_arxiv_2212_03571_c2
end

-- Part P22
section
namespace OMA.P_arxiv_2212_03571_c2
open OMA.S_arxiv_2212_03571_c2 (mu)

open Classical

/-- Stability for every even regular degree `d ≥ 4`: lane 1's `stab_quartic` at `d = 4`, and lane 1's
`stab_even_of_blocks` with lane 3's `evenBlocks_all` for `d ≥ 6`. -/
theorem stab_even_all : ∀ d : ℕ, 4 ≤ d → Even d → ∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
        G.Connected → G.IsRegularOfDegree d →
        mu G ≤ (1 + δ) * (1 + C / n) * ((2 * (d : ℝ) - 4) * (2 - 2 * Real.cos (Real.pi / n))) →
        (1 - ε) * (3 * (n : ℝ) / (d + 1 : ℝ)) ≤ (G.diam : ℝ) := by
  intro d hd hev C hC ε hε
  rcases Nat.lt_or_ge d 6 with h6 | h6
  · have hd4 : d = 4 := by
      obtain ⟨k, hk⟩ := hev
      omega
    exact stab_quartic d hd4 C hC ε hε
  · obtain ⟨L, κ, hκ, hB⟩ := evenBlocks_all d h6 hev
    exact stab_even_of_blocks d h6 L κ hκ hB C hC ε hε

end OMA.P_arxiv_2212_03571_c2

namespace OMA.P_arxiv_2212_03571_c2
theorem all_classes : ∀ d : ℕ, 3 ≤ d →
    OMA.S_arxiv_2212_03571_c2.stability d false ∧ OMA.S_arxiv_2212_03571_c2.stability d true :=
  all_of_stab_even stab_even_all
end OMA.P_arxiv_2212_03571_c2
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_03571_c2.main :=
  OMA.P_arxiv_2212_03571_c2.all_classes
