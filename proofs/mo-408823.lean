import OMAStatements.S_mo_408823

/-!
Fix $p=4$ and $q=4/3$. In a block with $16^H$ coordinates, use Hadamard rows on
groups of size $16^h$ for each $h<H$. A constant multiplier of norm one gives an
image norm sum of $H 2^H$, while every subset sum has norm at most $2\sqrt{H} 2^H$.
-/

open Finset Matrix
open scoped ENNReal Kronecker

namespace OMA.Mo408823

private lemma existsHadamard (m : ℕ) :
    ∃ A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ, A.IsHadamard := by
  have h₂ : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [Unitary.mem_iff_eq_one_or_eq_neg_one]
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  induction m with
  | zero =>
    change ∃ A : Matrix (Fin 1) (Fin 1) ℝ, A.IsHadamard
    exact ⟨1, by
      refine ⟨?_, by simp, by simp⟩
      intro i j
      have : i = j := Subsingleton.elim _ _
      subst j
      change ((1 : Matrix (Fin 1) (Fin 1) ℝ) i i) ∈ unitary ℝ
      rw [Matrix.one_apply_eq]
      exact one_mem _⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih
    let e : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)
    exact ⟨_, (hA.kronecker h₂).reindex e e⟩

private lemma hadamardAbs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHadamard) (i j : Fin n) : |A i j| = 1 := by
  rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hA.apply_mem i j) with h | h <;> simp [h]

/-- Dividing the sum of any subset of the rows by the matrix order gives a vector with
squared $\ell^2$ norm at most one. -/
private lemma hadamardAverage_sq {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHadamard) (s : Finset (Fin n)) :
    ∑ j, ((∑ i ∈ s, A i j) / (n : ℝ)) ^ 2 ≤ 1 := by
  let c (i : Fin n) : ℝ := if i ∈ s then 1 else 0
  have hc (j) : (c ᵥ* A) j = ∑ i ∈ s, A i j := by
    simp [Matrix.vecMul, dotProduct, c]
  have hdot : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = (n : ℝ) * (s.card : ℝ) := calc
    _ = (c ᵥ* A) ⬝ᵥ (Aᵀ *ᵥ c) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = (c ᵥ* (A * Aᵀ)) ⬝ᵥ c := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = _ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.mul_conjTranspose,
        Matrix.vecMul_smul, Matrix.vecMul_one]
      simp [dotProduct, c, mul_comm]
  simp_rw [← hc, div_pow]
  rw [← Finset.sum_div]
  have hsquares : (∑ j, ((c ᵥ* A) j) ^ 2) = (c ᵥ* A) ⬝ᵥ (c ᵥ* A) := by
    simp [dotProduct, pow_two]
  rw [hsquares, hdot]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (s.card : ℝ) ≤ n := by
    exact_mod_cast (show s.card ≤ n by simpa using Finset.card_le_univ s)
  apply (div_le_one (by positivity)).2
  simpa [pow_two] using mul_le_mul_of_nonneg_left hs hn'.le

/-- Geometrically increasing bounds on the summands give a weighted bound for the square
of their sum. -/
private lemma geometricSquare {H : ℕ} (u : Fin H → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ (2 : ℝ) ^ i.val) :
    (∑ i, u i) ^ 2 ≤ 4 * (∑ i, (2 : ℝ) ^ i.val * u i) := by
  have hgeom (k : ℕ) : (∑ i : Fin k, (2 : ℝ) ^ i.val) ≤ 2 ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i)]
    have h := geom_sum_mul_add (1 : ℝ) k
    norm_num at h
    linarith
  induction H with
  | zero => simp
  | succ m ih =>
    have hprev : (∑ i : Fin m, u i.castSucc) ≤ (2 : ℝ) ^ m :=
      (Finset.sum_le_sum fun i _ => (hu i.castSucc).2).trans (hgeom m)
    obtain ⟨hlast₀, hlast⟩ := hu (Fin.last m)
    change u (Fin.last m) ≤ (2 : ℝ) ^ m at hlast
    specialize ih (fun i => u i.castSucc) (fun i => hu i.castSucc)
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    nlinarith only [ih, mul_le_mul_of_nonneg_right hprev hlast₀,
      mul_le_mul_of_nonneg_right hlast hlast₀,
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) hlast₀]

private lemma fourthMoment {J : Type*} [Fintype J] {H : ℕ}
    (f : Fin H → J → ℝ) (hmax : ∀ i j, |f i j| ≤ (2 : ℝ) ^ i.val)
    (hsq : ∀ i, (∑ j, ((2 : ℝ) ^ i.val * f i j) ^ 2) ≤ (Fintype.card J : ℝ)) :
    (∑ j, |∑ i, f i j| ^ 4) ≤ 16 * (H : ℝ) ^ 2 * Fintype.card J := by
  calc
    _ ≤ ∑ j, 16 * (∑ i, (2 : ℝ) ^ i.val * |f i j|) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := geometricSquare (fun i => |f i j|) (fun i => ⟨abs_nonneg _, hmax i j⟩)
      have h' := (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans h
      simpa only [← pow_mul, mul_pow, show (2 * 2 : ℕ) = 4 by decide,
        show (4 : ℝ) ^ 2 = 16 by norm_num] using pow_le_pow_left₀ (sq_nonneg _) h' 2
    _ ≤ ∑ j, 16 * ((H : ℝ) * ∑ i, ((2 : ℝ) ^ i.val * f i j) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [mul_pow, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin H => (1 : ℝ))
          (fun i => (2 : ℝ) ^ i.val * |f i j|)
    _ = 16 * (H : ℝ) * ∑ i, ∑ j, ((2 : ℝ) ^ i.val * f i j) ^ 2 := by
      simp only [← mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin H))) => hsq i
      simp at h
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 * (H : ℝ))).trans_eq ?_
      ring

private abbrev Coordinates (H : ℕ) := Fin (16 ^ H)
private abbrev Groups {H : ℕ} (h : Fin H) := Coordinates (H - h.val)
private abbrev Rows (H : ℕ) := Σ h : Fin H, Groups h × Coordinates h.val
private abbrev Matrices (H : ℕ) :=
  ∀ h : Fin H, Matrix (Coordinates h.val) (Coordinates h.val) ℝ

private def splitCoordinate {H : ℕ} (h : Fin H) :
    Coordinates H ≃ Groups h × Coordinates h.val :=
  (finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.sub_add_cancel h.isLt.le]))).symm

private noncomputable def entry {H : ℕ} (A : Matrices H) (r : Rows H) (j : Coordinates H) : ℝ :=
  if (splitCoordinate r.1 j).1 = r.2.1 then
    ((8 : ℝ) ^ r.1.val)⁻¹ * A r.1 r.2.2 (splitCoordinate r.1 j).2
  else 0

private lemma scale_eq (h : ℕ) : ((8 : ℝ) ^ h)⁻¹ = (2 : ℝ) ^ h / (16 : ℝ) ^ h := by
  rw [← inv_pow, ← div_pow]
  norm_num

/-- At each scale the Hadamard rows decompose into disjoint coordinate blocks. -/
private lemma entryFourthMoment {H : ℕ} (A : Matrices H) (hA : ∀ i, (A i).IsHadamard)
    (s : Finset (Rows H)) :
    (∑ j : Coordinates H, |∑ r ∈ s, entry A r j| ^ 4) ≤
      16 * (H : ℝ) ^ 2 * (16 : ℝ) ^ H := by
  classical
  let chosen (i : Fin H) (b : Groups i) : Finset (Coordinates i.val) :=
    univ.filter fun k => (⟨i, (b, k)⟩ : Rows H) ∈ s
  let avg (i : Fin H) (b : Groups i) (j : Coordinates i.val) : ℝ :=
    (∑ k ∈ chosen i b, A i k j) / (16 : ℝ) ^ i.val
  let f (i : Fin H) (j : Coordinates H) : ℝ :=
    (2 : ℝ) ^ i.val * avg i (splitCoordinate i j).1 (splitCoordinate i j).2
  have hf (j : Coordinates H) : (∑ r ∈ s, entry A r j) = ∑ i, f i j := by
    rw [← Fintype.sum_extend_by_zero s, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (splitCoordinate i j).1]
    · simp only [entry, if_true, f, avg, chosen]
      rw [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs
      · rw [scale_eq]
        ring
      · ring
    · intro b _ hb
      simp [entry, Ne.symm hb]
    · simp
  have havg (i : Fin H) (b : Groups i) : (∑ j, (avg i b j) ^ 2) ≤ 1 := by
    simpa [avg, Nat.cast_pow] using
      hadamardAverage_sq (by positivity : 0 < 16 ^ i.val) (hA i) (chosen i b)
  have hmax (i : Fin H) (j : Coordinates H) : |f i j| ≤ (2 : ℝ) ^ i.val := by
    let b := (splitCoordinate i j).1
    let k := (splitCoordinate i j).2
    have hs : (avg i b k) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun l => (avg i b l) ^ 2)
        (fun l _ => sq_nonneg _) (mem_univ k)).trans (havg i b)
    have h : |avg i b k| ≤ 1 :=
      le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by simpa [sq_abs] using hs)
    change |(2 : ℝ) ^ i.val * avg i b k| ≤ (2 : ℝ) ^ i.val
    rw [abs_mul, abs_of_nonneg (by positivity)]
    simpa using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ i.val)
  have hsq (i : Fin H) :
      (∑ j, ((2 : ℝ) ^ i.val * f i j) ^ 2) ≤ (Fintype.card (Coordinates H) : ℝ) := by
    rw [← (splitCoordinate i).symm.sum_comp (fun j => ((2 : ℝ) ^ i.val * f i j) ^ 2),
      Fintype.sum_prod_type]
    calc
      _ = ∑ b : Groups i, (16 : ℝ) ^ i.val * ∑ k, (avg i b k) ^ 2 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [f, Equiv.apply_symm_apply]
        rw [← mul_assoc, mul_pow, ← pow_two ((2 : ℝ) ^ i.val), ← pow_mul, ← pow_mul,
          Nat.mul_comm i.val, pow_mul]
        norm_num
      _ ≤ ∑ _ : Groups i, (16 : ℝ) ^ i.val := by
        apply Finset.sum_le_sum
        intro b _
        simpa using mul_le_mul_of_nonneg_left (havg i b) (by positivity : 0 ≤ (16 : ℝ) ^ i.val)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel i.isLt.le]
  simp only [hf]
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using fourthMoment f hmax hsq

open S_mo_408823 (mulOp)

private abbrev p : ℝ≥0∞ := 4
private noncomputable abbrev q : ℝ≥0∞ := 4 / 3

private lemma q_ne_top : q ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)

private lemma q_toReal : q.toReal = (4 / 3 : ℝ) := by
  norm_num [q, ENNReal.toReal_div]

private lemma one_lt_q : 1 < q := by
  apply (ENNReal.toReal_lt_toReal ENNReal.one_ne_top q_ne_top).mp
  rw [ENNReal.toReal_one, q_toReal]
  norm_num

private instance : Fact (1 ≤ p) := ⟨by norm_num [p]⟩
private instance : Fact (1 ≤ q) := ⟨one_lt_q.le⟩

private abbrev X := lp (fun _ : ℕ => ℝ) p
private noncomputable abbrev Y := lp (fun _ : ℕ => ℝ) q

private noncomputable def pad (r : ℝ≥0∞) {N : ℕ} (f : Fin N → ℝ) :
    lp (fun _ : ℕ => ℝ) r :=
  ⟨fun n => if hn : n < N then f ⟨n, hn⟩ else 0, by
    refine (memℓp_zero (f := fun n => if hn : n < N then f ⟨n, hn⟩ else 0) ?_).of_exponent_ge
      (by simp : (0 : ℝ≥0∞) ≤ r)
    refine (Finset.range N).finite_toSet.subset ?_
    intro n hn
    by_contra h
    exact hn (dif_neg (by simpa using h))⟩

private lemma pad_fin (r : ℝ≥0∞) {N : ℕ} (f : Fin N → ℝ) (j : Fin N) :
    pad r f j = f j := dif_pos j.isLt

private lemma pad_out (r : ℝ≥0∞) {N : ℕ} (f : Fin N → ℝ) {j : ℕ} (hj : N ≤ j) :
    pad r f j = 0 := dif_neg (not_lt.mpr hj)

private lemma lp_norm_rpow_fin {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 0 < r.toReal)
    {N : ℕ} (x : lp (fun _ : ℕ => ℝ) r) (hx : ∀ j ≥ N, x j = 0) :
    ‖x‖ ^ r.toReal = ∑ j : Fin N, ‖x j‖ ^ r.toReal := by
  rw [lp.norm_rpow_eq_tsum hr, tsum_eq_sum (s := Finset.range N)]
  · exact (Fin.sum_univ_eq_sum_range (fun j => ‖x j‖ ^ r.toReal) N).symm
  · intro j hj
    rw [hx j (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))), norm_zero,
      Real.zero_rpow hr.ne']

private lemma p_toReal : p.toReal = 4 := by norm_num [p]

private lemma normRows_pow {H : ℕ} (A : Matrices H) (hA : ∀ i, (A i).IsHadamard)
    (s : Finset (Rows H)) :
    ‖∑ r ∈ s, pad p (entry A r)‖ ^ (4 : ℕ) ≤ 16 * (H : ℝ) ^ 2 * (16 : ℝ) ^ H := by
  have hsupp (j : ℕ) (hj : 16 ^ H ≤ j) : (∑ r ∈ s, pad p (entry A r) : X) j = 0 := by
    simp only [lp.coeFn_sum, Finset.sum_apply, pad_out _ _ hj, Finset.sum_const_zero]
  have h := lp_norm_rpow_fin (r := p) (by rw [p_toReal]; norm_num) _ hsupp
  have hp : p.toReal = ((4 : ℕ) : ℝ) := by norm_num [p]
  simp only [hp, Real.rpow_natCast] at h
  rw [h]
  simpa only [Real.norm_eq_abs, lp.coeFn_sum, Finset.sum_apply, pad_fin] using
    entryFourthMoment A hA s

private lemma eightPow_rpow (m : ℕ) : ((8 : ℝ) ^ m) ^ (4 / 3 : ℝ) = (16 : ℝ) ^ m := by
  have h : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := calc
    _ = ((2 : ℝ) ^ (3 : ℕ)) ^ (4 / 3 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((3 : ℝ) * (4 / 3)) := by
      simpa only [Nat.cast_ofNat] using
        (Real.rpow_natCast_mul (x := 2) (by norm_num) 3 (4 / 3)).symm
    _ = _ := by
      rw [show (3 : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num), h]

private noncomputable def weight (H : ℕ) : Y :=
  pad q (fun _ : Coordinates H => ((8 : ℝ) ^ H)⁻¹)

private lemma weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  by_cases hj : j < 16 ^ H
  · have h := pad_fin q (fun _ : Coordinates H => ((8 : ℝ) ^ H)⁻¹) ⟨j, hj⟩
    exact h.symm ▸ (by positivity)
  · simp [weight, pad_out, Nat.le_of_not_gt hj]

private lemma weight_norm (H : ℕ) : ‖weight H‖ = 1 := by
  rw [← Real.rpow_left_inj (norm_nonneg _) zero_le_one (show (4 / 3 : ℝ) ≠ 0 by norm_num),
    Real.one_rpow, ← q_toReal]
  have h := lp_norm_rpow_fin (r := q) (by rw [q_toReal]; norm_num) (weight H)
    (fun j hj => pad_out _ _ hj)
  rw [h, q_toReal]
  simp only [weight, pad_fin, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((8 : ℝ) ^ H)⁻¹),
    Real.inv_rpow (by positivity : 0 ≤ (8 : ℝ) ^ H), eightPow_rpow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

private lemma mulOp_apply (z : Y) (x : X) (j : ℕ) : mulOp p q z x j = z j * x j := rfl

private lemma normImageRow {H : ℕ} (A : Matrices H) (hA : ∀ i, (A i).IsHadamard) (r : Rows H) :
    ‖mulOp p q (weight H) (pad p (entry A r))‖ = ((8 : ℝ) ^ H)⁻¹ := by
  rw [← Real.rpow_left_inj (norm_nonneg _) (by positivity) (show (4 / 3 : ℝ) ≠ 0 by norm_num),
    ← q_toReal]
  have h := lp_norm_rpow_fin (r := q) (by rw [q_toReal]; norm_num)
    (mulOp p q (weight H) (pad p (entry A r)))
    (fun j hj => by rw [mulOp_apply, pad_out _ _ hj, mul_zero])
  rw [h, q_toReal]
  simp only [mulOp_apply, weight, pad_fin]
  rw [← (splitCoordinate r.1).symm.sum_comp
    (fun j => ‖((8 : ℝ) ^ H)⁻¹ * entry A r j‖ ^ (4 / 3 : ℝ)), Fintype.sum_prod_type,
    Finset.sum_eq_single r.2.1]
  · simp only [entry, Equiv.apply_symm_apply, if_true, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((8 : ℝ) ^ H)⁻¹),
      abs_of_nonneg (by positivity : 0 ≤ ((8 : ℝ) ^ r.1.val)⁻¹),
      hadamardAbs (hA r.1), mul_one]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    simp only [Real.inv_rpow (by positivity : 0 ≤ (8 : ℝ) ^ H),
      Real.inv_rpow (by positivity : 0 ≤ (8 : ℝ) ^ r.1.val), eightPow_rpow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  · intro b _ hb
    simp [entry, hb, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · simp

private lemma sumImageRows {H : ℕ} (A : Matrices H) (hA : ∀ i, (A i).IsHadamard) :
    (∑ r : Rows H, ‖mulOp p q (weight H) (pad p (entry A r))‖) = (H : ℝ) * (2 : ℝ) ^ H := by
  simp only [normImageRow A hA]
  rw [Fintype.sum_sigma]
  have hc (i : Fin H) : Fintype.card (Groups i × Coordinates i.val) = 16 ^ H := by
    simpa using Fintype.card_congr (splitCoordinate i).symm
  simp only [Finset.sum_const, Finset.card_univ, hc, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← div_eq_mul_inv, ← div_pow]
  norm_num

/-- Normalizing the image norm sum to one leaves an arbitrarily small bound on subset sums. -/
private lemma smallRows (ε : ℝ) (hε : 0 < ε) :
    ∃ (H : ℕ) (u : Rows H → X), (∀ s : Finset (Rows H), ‖∑ r ∈ s, u r‖ ≤ ε) ∧
      (∑ r, ‖mulOp p q (weight H) (u r)‖) = 1 := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hmpos : 0 < (m : ℝ) := (by positivity : 0 < 2 / ε).trans hm
  let H := m ^ 2
  have hH : (H : ℝ) = (m : ℝ) ^ 2 := by simp [H]
  have hmatrix (i : Fin H) :
      ∃ A : Matrix (Coordinates i.val) (Coordinates i.val) ℝ, A.IsHadamard := by
    have hsize : 2 ^ (4 * i.val) = 16 ^ i.val := by
      rw [pow_mul]
      rfl
    have h := existsHadamard (4 * i.val)
    rw [hsize] at h
    exact h
  choose A hA using hmatrix
  let L : ℝ := (H : ℝ) * (2 : ℝ) ^ H
  have hL : 0 < L := by
    dsimp [L]
    rw [hH]
    positivity
  have hLinv : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  refine ⟨H, fun r => L⁻¹ • pad p (entry A r), fun s => ?_, ?_⟩
  · have hnorm : ‖∑ r ∈ s, pad p (entry A r)‖ ≤ 2 * (m : ℝ) * (2 : ℝ) ^ H := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
      refine (normRows_pow A hA s).trans_eq ?_
      have hp : ((2 : ℝ) ^ H) ^ 4 = (16 : ℝ) ^ H := by
        rw [← pow_mul, Nat.mul_comm H, pow_mul]
        norm_num
      rw [hH, mul_pow, mul_pow, hp]
      ring
    rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hLinv]
    calc
      _ ≤ L⁻¹ * (2 * (m : ℝ) * (2 : ℝ) ^ H) := mul_le_mul_of_nonneg_left hnorm hLinv
      _ = 2 / (m : ℝ) := by
        dsimp [L]
        rw [hH]
        field_simp
      _ ≤ ε := (div_le_iff₀ hmpos).mpr (by
        linarith only [(div_lt_iff₀ hε).mp hm])
  · simp_rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hLinv]
    rw [← Finset.mul_sum, sumImageRows A hA]
    exact inv_mul_cancel₀ hL.ne'

/-- Summable bounds on the subset sums of finite blocks give unconditional convergence. -/
private lemma summableBlocks {I : ℕ → Type*} [∀ n, Fintype (I n)] {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {b : ℕ → ℝ} (hb : Summable b)
    {x : (Σ n, I n) → E}
    (hx : ∀ n (s : Finset (I n)), ‖∑ i ∈ s, x ⟨n, i⟩‖ ≤ b n) :
    Summable x := by
  classical
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hb ε hε
  refine ⟨s.sigma (fun _ => univ), fun t ht => ?_⟩
  let u := t.image Sigma.fst
  have hd : Disjoint u s := by
    apply Finset.disjoint_left.mpr
    intro n hn hns
    rcases Finset.mem_image.mp hn with ⟨⟨n', i⟩, hi, rfl⟩
    exact (Finset.disjoint_left.mp ht) hi (Finset.mem_sigma.mpr ⟨hns, mem_univ _⟩)
  let fiber (n : ℕ) := (univ : Finset (I n)).filter fun i => (⟨n, i⟩ : Sigma I) ∈ t
  have heq : u.sigma fiber = t := by
    ext ⟨n, i⟩
    simp only [Finset.mem_sigma, fiber, Finset.mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨Finset.mem_image_of_mem Sigma.fst hi, hi⟩⟩
  have hnorm : ‖∑ r ∈ t, x r‖ ≤ ∑ n ∈ u, b n := by
    rw [← heq, Finset.sum_sigma]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hx n (fiber n))
  exact hnorm.trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hs u hd))

/-- The nonnegative multiplier is a geometric sum of the finite multipliers, so it
dominates the scaled multiplier for every block. -/
private lemma existsNotAbsolutelySumming :
    ∃ z : Y, ¬ S_mo_408823.IsAbsolutelySumming (mulOp p q z) := by
  classical
  let a (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hsa : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose H u hu hu' using fun n => smallRows (a n ^ 2) (sq_pos_of_pos (ha n))
  let w (n : ℕ) : Y := a n • weight (H n)
  have hw : Summable w := by
    refine Summable.of_norm_bounded hsa fun n => ?_
    change ‖a n • weight (H n)‖ ≤ a n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha n), weight_norm, mul_one]
  let z : Y := ∑' n, w n
  have hz (n j : ℕ) : a n * weight (H n) j ≤ z j := by
    let ev := lp.evalCLM ℝ (fun _ : ℕ => ℝ) q j
    change ev (w n) ≤ ev (∑' k, w k)
    rw [ev.map_tsum hw]
    exact (ev.summable hw).le_tsum n fun k _ => mul_nonneg (ha k).le (weight_nonneg _ j)
  let x (r : Σ n, Rows (H n)) : X := (a r.1)⁻¹ • u r.1 r.2
  have hx : Summable x := by
    apply summableBlocks hsa
    intro n s
    change ‖∑ i ∈ s, (a n)⁻¹ • u n i‖ ≤ a n
    rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hu n s) (inv_nonneg.mpr (ha n).le)).trans_eq ?_
    field_simp [(ha n).ne']
  have himage (n : ℕ) (i : Rows (H n)) :
      ‖mulOp p q (weight (H n)) (u n i)‖ ≤ ‖mulOp p q z (x ⟨n, i⟩)‖ := by
    refine lp.norm_mono (zero_lt_one.trans one_lt_q).ne' fun j => ?_
    have hscaled : weight (H n) j ≤ z j * (a n)⁻¹ := calc
      _ = a n * weight (H n) j * (a n)⁻¹ := by field_simp [(ha n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hz n j) (inv_nonneg.mpr (ha n).le)
    have hz0 : 0 ≤ z j := (mul_nonneg (ha n).le (weight_nonneg _ j)).trans (hz n j)
    change |weight (H n) j * u n i j| ≤ |z j * ((a n)⁻¹ * u n i j)|
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg (weight_nonneg _ j),
      abs_of_nonneg (mul_nonneg hz0 (inv_nonneg.mpr (ha n).le))]
    exact mul_le_mul_of_nonneg_right hscaled (abs_nonneg _)
  refine ⟨z, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_injective_nat (Σ n, Rows (H n))
  have hs := (h (Function.extend e x 0) ((summable_extend_zero he).mpr hx)).comp_injective he
  have hs' : Summable (fun r => ‖mulOp p q z (x r)‖) := by
    simpa only [Function.comp_def, he.extend_apply] using hs
  have hsum (n : ℕ) : 1 ≤ ∑' i : Rows (H n), ‖mulOp p q z (x ⟨n, i⟩)‖ := by
    rw [tsum_fintype, ← hu' n]
    exact Finset.sum_le_sum fun i _ => himage n i
  have hc : Summable (fun _ : ℕ => (1 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => zero_le_one) hsum hs'.sigma
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hc)

end OMA.Mo408823

open OMA.Mo408823 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408823.main) := by
  intro h
  obtain ⟨z, hz⟩ := existsNotAbsolutelySumming
  exact hz (h p q (by norm_num [p]) (by norm_num [p]) one_lt_q q_ne_top.lt_top
    (by rw [p_toReal, q_toReal]; norm_num) z)
