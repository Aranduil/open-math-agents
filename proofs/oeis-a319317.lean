import OMAStatements.S_oeis_a319317
open OMA.S_oeis_a319317

open Filter renaming atTop → topF, Tendsto → limF, eventually_ge_atTop → geTopF
namespace A319317

open Finset renaming sum_le_sum_of_subset_of_nonneg → sumSub, sum_range_succ → srsF
open Nat renaming factorial → factN, factorial_ne_zero → fnzN, lt_pow_succ_log_self → logLt, pow_le_pow_right → pwRN, pow_log_le_self → pwL, digits → digsN, Prime → prN

open Finset

/-! ### Digit sums and their generating function -/

/-- Sum of the base `b` digits of `k`. -/
def ds (b k : ℕ) : ℕ := (digsN b k).sum

lemma dsS (b k : ℕ) (hb : 1 < b) : ds b k = k % b + ds b (k / b) := by
  unfold ds
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  · rw [Nat.digits_def' hb h, List.sum_cons]

lemma dsA (b q r : ℕ) (hb : 1 < b) (hr : r < b) : ds b (b * q + r) = r + ds b q := by
  rw [dsS b _ hb,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt hr,add_zero]

lemma srm (F : ℕ → ℝ) (b M : ℕ) :
    ∑ k ∈ range (b * M), F k = ∑ q ∈ range M, ∑ r ∈ range b, F (b * q + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih, srsF]

lemma gen (b : ℕ) (hb : 1 < b) (x : ℝ) (m : ℕ) :
    ∑ k ∈ range (b ^ m), x ^ ds b k = (∑ r ∈ range b, x ^ r) ^ m := by
  induction m with
  | zero => simp [ds]
  | succ m ih =>
    rw [pow_succ' b m, srm, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [dsA b q r hb (mem_range.1 hr), pow_add, mul_comm]

/-! ### The two exponents in terms of digit sums (Legendre) -/

lemma e3_eq (k : ℕ) : e3 k = padicValNat 3 (factN k) := by
  unfold e3
  have : Fact (prN 3) := ⟨Nat.prime_three⟩
  exact (padicValNat_def (fnzN k)).symm

lemma e4_eq (k : ℕ) : e4 k = padicValNat 2 (factN k) / 2 := by
  unfold e4
  have : Fact (prN 2) := ⟨Nat.prime_two⟩
  have hne := fnzN k
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  apply multiplicity_eq_of_dvd_of_not_dvd <;> rw [h4, ← pow_mul, padicValNat_dvd_iff_le hne] <;> omega

lemma goodD (k : ℕ) (h : ds 2 k + 2 ≤ ds 3 k) :
    e3 k < e4 k := by
  rw [e3_eq, e4_eq]
  have : Fact (prN 2) := ⟨Nat.prime_two⟩
  have : Fact (prN 3) := ⟨Nat.prime_three⟩
  have h2 : 1 * padicValNat 2 (factN k) = k - (digsN 2 k).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) k
  have h3 : 2 * padicValNat 3 (factN k) = k - (digsN 3 k).sum :=
    sub_one_mul_padicValNat_factorial (p := 3) k
  have l2 : (digsN 2 k).sum ≤ k := Nat.digit_sum_le 2 k
  have l3 : (digsN 3 k).sum ≤ k := Nat.digit_sum_le 3 k
  unfold ds at h
  omega

/-! ### Counting the exceptional integers -/

/-- The exceptional set: the digit sum in base 3 does not exceed the one in base 2 by 2. -/
def bad (N : ℕ) : Finset ℕ := (Icc 1 N).filter (λ k ↦ ds 3 k < ds 2 k + 2)

lemma sizeB (N : ℕ) :
    ((bad N).card : ℝ)
      ≤ (9 / 8) * ∑ k ∈ range (N + 1), (9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k := by
  unfold bad
  rw [card_filter]
  push_cast
  rw [mul_sum]
  have hsub : Icc 1 N ⊆ range (N + 1) := by
    exact λ _ h ↦ mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 h).2)
  refine le_trans ?_ (sumSub hsub ?_)
  · apply sum_le_sum
    intro k _
    split_ifs with h
    · rw [show (8 / 9 : ℝ) = (9 / 8 : ℝ)⁻¹ by norm_num, inv_pow, ← mul_assoc,
        ← div_eq_mul_inv, ← pow_succ', le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
  · intro k _ _
    positivity

lemma cauchyB (N m m' : ℕ) (h2 : N + 1 ≤ 2 ^ m) (h3 : N + 1 ≤ 3 ^ m') :
    (∑ k ∈ range (N + 1), (9 / 8 : ℝ) ^ ds 2 k * (8 / 9 : ℝ) ^ ds 3 k) ^ 2
      ≤ (145 / 64 : ℝ) ^ m * (15841 / 6561 : ℝ) ^ m' := by
  have H {b j : ℕ} (x : ℝ) (hb : 1 < b) (h : N + 1 ≤ b ^ j) :
      ∑ k ∈ range (N + 1), (x ^ ds b k) ^ 2 ≤ (∑ r ∈ range b, (x ^ 2) ^ r) ^ j := by
    rw [← gen b hb]
    refine le_trans ?_ (sumSub (range_mono h) (λ _ _ _ ↦ by positivity))
    apply sum_le_sum
    intro k _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine (sum_mul_sq_le_sq_mul_sq _ (λ k ↦ (9 / 8 : ℝ) ^ ds 2 k)
    (λ k ↦ (8 / 9 : ℝ) ^ ds 3 k)).trans ?_
  have g := mul_le_mul (H (9 / 8) (by decide) h2) (H (8 / 9) (by decide) h3)
    (by positivity) (by positivity)
  norm_num [srsF] at g ⊢
  exact g

lemma bsQ (N : ℕ) (hN : 1 ≤ N) :
    (((bad N).card : ℝ) / N) ^ 2
      ≤ (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
        * ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ (Nat.log 2 N / 8) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set L := Nat.log 2 N
  let L3 := Nat.log 3 N
  generalize hq : L / 8 = q
  have a1 : N < 2 ^ (L+1) := logLt (by decide) N
  have a2 : 2 ^ L ≤ N := pwL 2 hN0
  have b1 : N < 3 ^ (L3+1) := logLt (by decide) N
  have b2 : 3 ^ L3 ≤ N := pwL 3 hN0
  have hq8 : 8 * q ≤ L := by omega
  have hq8' : L + 1 ≤ 8 + 8 * q := by omega
  have hq5 : 5 * q ≤ L3 + 1 := by
    by_contra hcon
    have h1 : 3 ^ (L3 + 1) ≤ 3 ^ (5 * q) := pwRN (by norm_num) (by omega)
    have h2 : (3 : ℕ) ^ (5 * q) ≤ 2 ^ (8 * q) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) q
    have h3 : 2 ^ (8 * q) ≤ 2 ^ L := pwRN (by norm_num) hq8
    omega
  have c1 := sizeB N
  have c2 := cauchyB N (L + 1) (L3 + 1) (Nat.succ_le_of_lt a1) (Nat.succ_le_of_lt b1)
  have u2 : (145 / 128 : ℝ) ^ (L + 1) ≤ (145 / 128 : ℝ) ^ 8 * ((145 / 128 : ℝ) ^ 8) ^ q := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hq8'
  have u3 : (15841 / 19683 : ℝ) ^ (L3 + 1) ≤ ((15841 / 19683 : ℝ) ^ 5) ^ q := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hq5
  have t {b j : ℕ} {x y : ℝ} (h : b ^ j ≤ N) (hx : 0 ≤ x) (u : x ^ (j+1) ≤ y) :
      (x * b) ^ (j+1) ≤ y * (b * N) := by
    rw [mul_pow, pow_succ (b : ℝ), mul_comm (b : ℝ) (N : ℝ)]
    have hy := (pow_nonneg hx (j+1)).trans u
    gcongr
    exact_mod_cast h
  have v := mul_le_mul (t a2 (by norm_num) u2) (t b2 (by norm_num) u3) (by positivity) (by positivity)
  norm_num at v
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (by positivity) c1 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (c2.trans v) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow (a := (145 / 128 : ℝ) ^ 8)]
  ring

lemma limD :
    limF (λ N : ℕ => Nat.log 2 N / 8) topF topF := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨2 ^ (8 * M), λ N hN ↦ ?_⟩
  have h1 : Nat.log 2 (2 ^ (8 * M)) ≤ Nat.log 2 N := Nat.log_mono_right hN
  rw [Nat.log_pow (by norm_num)] at h1
  omega

lemma limB :
    limF (λ N : ℕ => ((bad N).card : ℝ) / N) topF (nhds 0) := by
  have h1 : limF (λ n : ℕ => ((145 / 128) ^ 8 * (15841 / 19683) ^ 5 : ℝ) ^ n)
      topF (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h2 := (h1.comp limD).const_mul (81 / 64 * 6 * (145 / 128) ^ 8 : ℝ)
  rw [mul_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
  · exact Filter.Eventually.of_forall (λ N ↦ by positivity)
  · filter_upwards [geTopF 1] with N hN
    exact Real.le_sqrt_of_sq_le (bsQ N hN)

end A319317

open Finset A319317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319317.main := by
  have small (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, p k → ¬ e3 k < e4 k) :
      limF (λ N : ℕ => (((Icc 1 N).filter p).card : ℝ) / N)
        topF (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limB
      (λ N ↦ by positivity) λ N ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.2 (card_le_card ?_)) (Nat.cast_nonneg N)
    intro k hk
    rw [mem_filter] at hk
    refine mem_filter.2 ⟨hk.1, ?_⟩
    by_contra h
    exact hp k hk.2 (goodD k (by omega))
  refine ⟨?_, small _ (by intros; omega), small _ (by intros; omega)⟩
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (small (λ k ↦ ¬ e3 k < e4 k) λ _ ↦ id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [geTopF 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := card_filter_add_card_filter_not (s := Icc 1 N) (λ k ↦ e3 k < e4 k)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [eq_div_iff hn.ne', sub_mul, div_mul_cancel₀ _ hn.ne', one_mul, sub_eq_iff_eq_add]
  exact_mod_cast hc.symm
