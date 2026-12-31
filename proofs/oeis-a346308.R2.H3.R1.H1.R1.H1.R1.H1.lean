import OMAReductions.R_oeis_a346308_R2_H3_R1_H1_R1_H1_R1

-- Credit: @sashaMSU
-- Interpolate first along radial lines to isolate the homogeneous component.
-- Then interpolate on the product grid of the target exponents. Each
-- competing monomial of that degree falls short in some coordinate.
namespace BoxInterpolation
noncomputable section
lemma fact_pow (n : ℕ) : (n : ℝ)^n ≤ 4^n * n.factorial := by
  have h : n ^ n ≤ 4 ^ n * n.factorial := by
    calc
      n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) _
      _ ≤ (n + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial _ _
      _ = n.centralBinom * n.factorial := by
        rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.centralBinom_eq_two_mul_choose,
          two_mul, Nat.mul_comm]
      _ ≤ 4 ^ n * n.factorial := Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow n)
  exact_mod_cast h
open Finset

noncomputable def node (n i : ℕ) : ℝ := 2 * i / n - 1

lemma node_abs (n i : ℕ) (hi : i ≤ n) : |node n i| ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    norm_num [node]
  have pos : 0 < (n : ℝ) := by positivity
  have cmp : (i : ℝ) ≤ n := by exact_mod_cast hi
  have bound : 2 * (i : ℝ) / n ≤ 2 :=
    (div_le_iff₀ pos).mpr (mul_le_mul_of_nonneg_left cmp (by norm_num))
  have lo : 0 ≤ 2 * (i : ℝ) / n := by positivity
  unfold node
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma node_inj (n : ℕ) : Set.InjOn (node n) (↑(range (n+1)) : Set ℕ) := by
  intro i hi j hj he
  by_cases hn : n = 0
  · have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  have pos : (n : ℝ) ≠ 0 := by positivity
  unfold node at he
  have h := (div_left_inj' pos).mp (sub_left_inj.mp he)
  exact_mod_cast (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)

private lemma grid_distances (n i : ℕ) (hi : i ≤ n) :
    (∏ j ∈ (range (n+1)).erase i, |(i : ℝ) - j|) =
      (i.factorial : ℝ) * (n-i).factorial := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, ← Nat.descFactorial_self i, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have h := (mem_range.mp hj).le
    rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  | succ n h ih =>
    have ne : n+1 ≠ i := by omega
    have out : n+1 ∉ (range (n+1)).erase i :=
      fun hm => notMem_range_self (mem_erase.mp hm).2
    have dist : |(i : ℝ) - ↑(n+1)| = ((n+1-i : ℕ) : ℝ) := by
      rw [abs_sub_comm, Nat.cast_sub (by omega), abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast (show i ≤ n+1 by omega))
    rw [range_add_one, erase_insert_of_ne ne, prod_insert out, ih, dist,
      show n + 1 - i = n - i + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    ring

lemma node_den (n i : ℕ) (hi : i ≤ n) :
    |(∏ j ∈ (range (n+1)).erase i, (node n i - node n j))⁻¹| ≤
      (↑(n.choose i) : ℝ) * 2^n := by
  have hd (j : ℕ) : |node n i - node n j| = 2 * |(i : ℝ) - j| / n := by
    have h : node n i - node n j = 2 * ((i : ℝ) - j) / n := by
      unfold node
      ring
    rw [h, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc : ((range (n+1)).erase i).card = n := by
    rw [card_erase_of_mem (mem_range.mpr (by omega : i < n+1)), card_range]
    omega
  rw [abs_inv, Finset.abs_prod]
  simp_rw [hd]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, hc,
    grid_distances n i hi, inv_div]
  have fp : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have gp : (0 : ℝ) < (n-i).factorial := by exact_mod_cast Nat.factorial_pos (n-i)
  apply (div_le_iff₀ (by positivity)).mpr
  refine (fact_pow n).trans_eq ?_
  have eq : (n.factorial : ℝ) =
      (n.choose i : ℝ) * i.factorial * (n-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  rw [eq, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  ring
open Finset Polynomial

lemma num_bound (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, |x i| ≤ 1) (k : ℕ) :
    |(∏ j ∈ s, (X - C (x j))).coeff k| ≤ (2 : ℝ)^s.card := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    have prev := ih (fun j hj => hx j (mem_insert_of_mem hj))
    rw [prod_insert hi, sub_mul, coeff_sub, coeff_C_mul, card_insert_of_notMem hi,
      pow_succ, mul_two, sub_eq_add_neg]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · cases k with
      | zero =>
        rw [coeff_X_mul_zero, abs_zero]
        exact pow_nonneg (by exact zero_le_two) _
      | succ k =>
        rw [coeff_X_mul]
        exact prev k
    · rw [abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i (mem_insert_self _ _))).trans (prev k)

-- Interpolation on an equally spaced grid in [-1,1].
noncomputable def weight (n k i : ℕ) : ℝ :=
  (Lagrange.basis (range (n+1)) (node n) i).coeff k

lemma extract (n k l : ℕ) (hl : l ≤ n) :
    ∑ i ∈ range (n+1), weight n k i * node n i ^ l = if l = k then 1 else 0 := by
  have hd : (X ^ l : ℝ[X]).degree < ↑(range (n+1)).card := by
    rw [degree_X_pow, card_range]
    exact_mod_cast Nat.lt_succ_of_le hl
  have H := congrArg (fun p : ℝ[X] => p.coeff k) (Lagrange.eq_interpolate (node_inj n) hd)
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X] at H
  simp only [eq_comm (a := l) (b := k), H]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma weight_norm (n k : ℕ) : ∑ i ∈ range (n+1), |weight n k i| ≤ 8^n := by
  have aux (i : ℕ) (hi : i ∈ range (n+1)) :
      |weight n k i| ≤ (n.choose i : ℝ) * 2^n * 2^n := by
    unfold weight Lagrange.basis Lagrange.basisDivisor
    rw [prod_mul_distrib, ← map_prod, prod_inv_distrib, coeff_C_mul, abs_mul]
    apply mul_le_mul (node_den n i (Nat.le_of_lt_succ (mem_range.mp hi))) _
      (abs_nonneg _) (by positivity)
    have h := num_bound ((range (n+1)).erase i) (node n)
      (fun j hj => node_abs n j (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2))) k
    rw [card_erase_of_mem hi, card_range, Nat.add_sub_cancel] at h
    exact h
  apply (sum_le_sum aux).trans
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ← mul_pow]
  norm_num
section
variable (w : ℕ → ℕ → ℕ → ℝ)
variable (hw : ∀ n k l : ℕ, l ≤ n →
    ∑ i ∈ range (n+1), w n k i * node n i ^ l = if l = k then 1 else 0)
variable (hb : ∀ n k : ℕ, ∑ i ∈ range (n+1), |w n k i| ≤ 8^n)
variable (ha : ∀ n i : ℕ, i ≤ n → |node n i| ≤ 1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

include hw in
lemma tensor_id (e d : ι →₀ ℕ) (h : ∑ i, d i = ∑ i, e i) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      (∏ i, w (e i) (e i) (x i)) * ∏ i, node (e i) (x i) ^ d i) =
    if d = e then 1 else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← prod_univ_sum (fun i => range (e i+1))
    (fun i j => w (e i) (e i) j * node (e i) j ^ d i)]
  split
  next he =>
    subst d
    exact prod_eq_one fun i _ => by rw [hw _ _ _ le_rfl, if_pos rfl]
  next he =>
    have : ∃ i, d i < e i := by
      by_contra! hle
      have hh : ∃ i, e i < d i := by
        by_contra! hge
        exact he (Finsupp.ext fun i => le_antisymm (hge i) (hle i))
      obtain ⟨i, hi⟩ := hh
      exact (sum_lt_sum (fun j (_ : j ∈ univ) => hle j) ⟨i, mem_univ i, hi⟩).ne h.symm
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by rw [hw _ _ _ hi.le, if_neg hi.ne])

include hb in
lemma tensor_norm (e : ι →₀ ℕ) :
    (∑ x ∈ Fintype.piFinset (fun i => range (e i+1)),
      |∏ i, w (e i) (e i) (x i)|) ≤ 8 ^ (∑ i, e i) := by
  simp_rw [abs_prod]
  rw [← prod_univ_sum (fun i => range (e i+1)) (fun i j => |w (e i) (e i) j|),
      ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ _ => hb _ _)

lemma weighted {α : Type} (s : Finset α) (a f : α → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, |f i| ≤ B) (hc : ∑ i ∈ s, |a i| ≤ C) :
    |∑ i ∈ s, a i * f i| ≤ C * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hB)
  rw [sum_mul]
  exact sum_le_sum fun i hi => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

include hw hb ha in
lemma box (S : ℕ) (D : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → ℝ)
    (hd : ∀ d ∈ D, ∑ i, d i ≤ S) (B : ℝ) (hp : 0 ≤ B)
    (H : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) → |∑ d ∈ D, a d * ∏ i, z i ^ d i| ≤ B)
    (e : ι →₀ ℕ) (he : e ∈ D) : |a e| ≤ 2^(6*S)*B := by
  let k := ∑ i, e i
  let A := D.filter (fun d => ∑ i, d i = k)
  have heA : e ∈ A := mem_filter.mpr ⟨he, rfl⟩
  have hom (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) :
      |∑ d ∈ A, a d * ∏ i, z i ^ d i| ≤ 8^S * B := by
    let g := fun j => ∑ d ∈ D, a d * ∏ i, (node S j * z i) ^ d i
    have hg : ∀ j ∈ range (S+1), |g j| ≤ B := by
      intro j hj
      apply H
      intro i
      rw [abs_mul]
      exact mul_le_one₀ (ha _ _ (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _) (hz i)
    have h := weighted _ (w S k) g hp hg (hb _ _)
    unfold g at h
    simp_rw [mul_sum] at h
    rw [sum_comm] at h
    suffices hEq : (∑ d ∈ D, ∑ j ∈ range (S+1),
        w S k j * (a d * ∏ i, (node S j * z i) ^ d i)) =
        ∑ d ∈ A, a d * ∏ i, z i ^ d i by rw [← hEq]; exact h
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun d hd' => ?_
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← show (∑ j ∈ range (S+1), w S k j * node S j ^ (∑ i, d i)) *
        (a d * ∏ i, z i ^ d i) = (if ∑ i, d i = k then a d * ∏ i, z i ^ d i else 0) by
          rw [hw _ _ _ (hd d hd'), ite_mul, one_mul, zero_mul], sum_mul]
    exact sum_congr rfl fun j _ => by ring
  let grid := Fintype.piFinset (fun i => range (e i+1))
  let wt := fun x : ι → ℕ => ∏ i, w (e i) (e i) (x i)
  let g := fun x : ι → ℕ => ∑ d ∈ A, a d * ∏ i, node (e i) (x i) ^ d i
  have hg : ∀ x ∈ grid, |g x| ≤ 8^S * B :=
    fun x hx => hom _ fun i => ha _ _ (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hx i)))
  have h := weighted grid wt g (by positivity) hg (tensor_norm w hb e)
  have hEq : (∑ x ∈ grid, wt x * g x) = a e := by
    unfold g
    simp_rw [mul_sum]
    rw [sum_comm]
    have aux (d) (hd' : d ∈ A) :
        (∑ x ∈ grid, wt x * (a d * ∏ i, node (e i) (x i) ^ d i)) =
        (if d = e then 1 else 0) * a d := by
      rw [← tensor_id w hw e d (mem_filter.mp hd').2, sum_mul]
      exact sum_congr rfl fun x _ => by unfold wt; ring
    rw [sum_congr rfl aux]
    simp [ite_mul, heA]
  rw [hEq] at h
  apply h.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  calc
    _ ≤ (8:ℝ)^S * 8^S := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd e he)) (by positivity)
    _ = _ := by rw [← mul_pow, pow_mul]; norm_num

open MvPolynomial
include hw hb ha in
lemma scaled : OMA.R_oeis_a346308_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro m S P r B hd hr h e he
  let R := fun i : Fin m × Fin 3 => if i.2 = 2 then r i.1 else (1:ℝ)
  let a := fun d : (Fin m × Fin 3) →₀ ℕ => (↑(P.coeff d : ℤ) : ℝ) * ∏ i, R i ^ d i
  have hp : 0 ≤ B := (abs_nonneg _).trans (h (fun _ => 0) fun i => by simp [(hr i).le])
  have deg : ∀ d ∈ P.support, ∑ i, d i ≤ S := by
    intro d hmem
    have H := (le_totalDegree hmem).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at H
    exact H
  have bound : ∀ z : Fin m × Fin 3 → ℝ, (∀ i, |z i| ≤ 1) →
      |∑ d ∈ P.support, a d * ∏ i, z i ^ d i| ≤ B := by
    intro z hz
    have hz' : ∀ i, |R (i,0) * z (i,0)| ≤ 1 ∧ |R (i,1) * z (i,1)| ≤ 1 ∧
        |R (i,2) * z (i,2)| ≤ r i := by
      intro i
      simp only [R, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        if_false, if_true, one_mul]
      refine ⟨hz _, hz _, ?_⟩
      rw [abs_mul, abs_of_pos (hr i)]
      exact mul_le_of_le_one_right (hr i).le (hz _)
    have H := h (fun i => R i * z i) hz'
    change |P.eval₂ (algebraMap ℤ ℝ) (fun i => R i * z i)| ≤ B at H
    rw [eval₂_eq'] at H
    simpa only [a, mul_pow, prod_mul_distrib, mul_assoc, algebraMap_int_eq, Int.coe_castRingHom] using H
  have H := box w hw hb ha S P.support a deg B hp bound e he
  apply le_trans _ H
  unfold a
  rw [abs_mul, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, R, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, one_pow, one_mul]
  have hc : 1 ≤ |(↑(P.coeff e : ℤ) : ℝ)| := by
    have hi := MvPolynomial.mem_support_iff.mp he
    exact_mod_cast (show (1:ℤ) ≤ |P.coeff e| by have := abs_pos.mpr hi; omega)
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hc)

end
end
end BoxInterpolation

open BoxInterpolation in
theorem OMA.solution : OMA.R_oeis_a346308_R2_H3_R1_H1_R1_H1_R1.H1 :=
  scaled weight extract weight_norm node_abs
