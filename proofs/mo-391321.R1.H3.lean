import OMAReductions.R_mo_391321_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_391321_R1_H3

open Topology Matrix MeasureTheory

-- Part 1: Euclidean squared norm and Minkowski's theorem

def sqNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, (x i) ^ 2

lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sqNorm x = x ⬝ᵥ x := by
  simp only [sqNorm, dotProduct, sq]

lemma mulVec_dotProduct_eq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sqNorm_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < sqNorm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

lemma sqNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma abs_le_sqrt_sqNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Real.sqrt (sqNorm x) := by
  have h1 : (x i) ^ 2 ≤ sqNorm x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  calc |x i| = Real.sqrt ((x i) ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
    _ ≤ Real.sqrt (sqNorm x) := Real.sqrt_le_sqrt h1

lemma dotProduct_sq_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ sqNorm x * sqNorm y := by
  simpa only [sqNorm, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Minkowski's convex body theorem for an invertible real `n × n` matrix (`n > 0`). -/
lemma minkowski_matrix {n : ℕ} (hn : 0 < n) (b : Matrix (Fin n) (Fin n) ℝ) (hb : b.det ≠ 0) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ i, |(b *ᵥ fun j => (v j : ℝ)) i| < |b.det| + 1 := by
  let e : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let L : AddSubgroup (Fin n → ℝ) := (Submodule.span ℤ (Set.range e)).toAddSubgroup
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain e) volume :=
    ZSpan.isAddFundamentalDomain' e volume
  have hvolF : volume (ZSpan.fundamentalDomain e) = 1 := by
    rw [ZSpan.volume_fundamentalDomain e]
    have hm : Matrix.of (e : Fin n → Fin n → ℝ) = 1 := by
      ext i j
      simp [e, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hm, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' b
  have hdetf : LinearMap.det f ≠ 0 := by
    simpa [f, LinearMap.det_toLin'] using hb
  let R : ℝ := |b.det| + 1
  have hR : 0 < R := by positivity
  let s : Set (Fin n → ℝ) := f ⁻¹' Metric.ball (0 : Fin n → ℝ) R
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_neg, norm_neg] at hx ⊢
    exact hx
  have hconv : Convex ℝ s := (convex_ball (0 : Fin n → ℝ) R).linear_preimage f
  have hvols : volume s = ENNReal.ofReal (|b.det|⁻¹ * (2 * R) ^ n) := by
    change volume (f ⁻¹' Metric.ball (0 : Fin n → ℝ) R) = _
    rw [Measure.addHaar_preimage_linearMap volume hdetf, Real.volume_pi_ball _ hR,
      Fintype.card_fin, LinearMap.det_toLin', abs_inv,
      ← ENNReal.ofReal_mul (by positivity)]
  have hpow : |b.det| < R ^ n := by
    have hR1 : 1 ≤ R := by linarith [abs_nonneg b.det]
    have hRn : R ≤ R ^ n := by
      simpa using (pow_le_pow_right₀ hR1 hn)
    linarith
  have hineq : volume (ZSpan.fundamentalDomain e) * 2 ^ Module.finrank ℝ (Fin n → ℝ) < volume s := by
    rw [hvolF, one_mul, hvols, Module.finrank_fin_fun]
    have h2 : (2 : ENNReal) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    rw [h2]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hdet_pos : 0 < |b.det| := abs_pos.mpr hb
    rw [mul_pow, ← mul_assoc]
    have hlt : 1 < |b.det|⁻¹ * R ^ n := by
      rw [one_lt_inv_mul₀ hdet_pos]
      exact hpow
    calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ < (|b.det|⁻¹ * R ^ n) * (2 : ℝ) ^ n := by gcongr
      _ = |b.det|⁻¹ * 2 ^ n * R ^ n := by ring
  have : Countable L := by
    refine Function.Injective.countable
      (f := fun x : L => fun i : Fin n => Int.floor ((x : Fin n → ℝ) i)) ?_
    intro x y hxy
    apply Subtype.ext
    funext i
    have hx : (x : Fin n → ℝ) ∈ Submodule.span ℤ (Set.range e) := x.property
    have hy : (y : Fin n → ℝ) ∈ Submodule.span ℤ (Set.range e) := y.property
    rw [Module.Basis.mem_span_iff_repr_mem] at hx hy
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    simp only [e, Pi.basisFun_repr, eq_intCast] at ha hb
    have hfl : ⌊(x : Fin n → ℝ) i⌋ = ⌊(y : Fin n → ℝ) i⌋ := congrFun hxy i
    rw [← ha, ← hb, Int.floor_intCast, Int.floor_intCast] at hfl
    rw [← ha, ← hb, hfl]
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    hfund hsymm hconv hineq
  have hxL : (x : Fin n → ℝ) ∈ Submodule.span ℤ (Set.range e) := x.property
  rw [Module.Basis.mem_span_iff_repr_mem] at hxL
  choose v hv using hxL
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    apply hx0
    apply Subtype.ext
    funext i
    have hvi := hv i
    simpa [e, Pi.basisFun_repr, hv0] using hvi.symm
  · intro i
    have hxe : (x : Fin n → ℝ) = fun j => (v j : ℝ) := by
      funext j
      have hvj := hv j
      simpa [e, Pi.basisFun_repr] using hvj.symm
    have hmem : f (fun j => (v j : ℝ)) ∈ Metric.ball (0 : Fin n → ℝ) R := by
      simpa [s, hxe] using hxs
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hi : ‖f (fun j => (v j : ℝ)) i‖ ≤ ‖f (fun j => (v j : ℝ))‖ := norm_le_pi_norm _ i
    rw [Real.norm_eq_abs] at hi
    simpa [f, Matrix.toLin'_apply] using lt_of_le_of_lt hi hmem

-- Part 2: Primitive integer vector completion and Householder reflections

/-- An elementary transvection matrix in `GL_m(ℤ)`. -/
def elemMat {m : ℕ} (j i : Fin m) (hji : j ≠ i) (q : ℤ) : (Matrix (Fin m) (Fin m) ℤ)ˣ :=
  let E (c : ℤ) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a b => if a = j ∧ b = i then c else 0
  have hmul : ∀ c : ℤ, (1 + E c) * (1 + E (-c)) = 1 := by
    intro c
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    ext a b
    simp only [E, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hzero : ∑ k : Fin m, (if a = j ∧ k = i then c else 0) *
        (if k = j ∧ b = i then -c else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.2.symm.trans h2.1) hji.symm
      · simp
      · simp
      · simp
    rw [hzero]
    split_ifs <;> ring
  ⟨1 + E q, 1 + E (-q), hmul q, by simpa using hmul (-q)⟩

lemma elemMat_mulVec {m : ℕ} (j i : Fin m) (hji : j ≠ i) (q : ℤ) (v : Fin m → ℤ) (k : Fin m) :
    ((elemMat j i hji q).val *ᵥ v) k = v k + if k = j then q * v i else 0 := by
  simp only [elemMat, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ l : Fin m, (if k = l then (1 : ℤ) else 0) * v l = v k := by simp
  have h2 : ∑ l : Fin m, (if k = j ∧ l = i then q else 0) * v l =
      if k = j then q * v i else 0 := by
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [h1, h2]

/-- A swap matrix in `GL_(m+1)(ℤ)` swapping rows/columns `0` and `k` and scaling by `s ∈ {±1}`. -/
def swapSignMat {m : ℕ} (k : Fin (m + 1)) (s : ℤ) (hs : s * s = 1) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ :=
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun a b => if a = σ b then (if b = 0 ∨ b = k then s else 1) else 0
  have hM : M * M = 1 := by
    ext a b
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ b)]
    · have hσ : σ (σ b) = b := Equiv.swap_apply_self 0 k b
      have hmem : (σ b = 0 ∨ σ b = k) ↔ (b = 0 ∨ b = k) := by
        by_cases hb0 : b = 0
        · subst hb0; simp [σ]
        · by_cases hbk : b = k
          · subst hbk; simp [σ]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hb0 hbk, hb0, hbk]
      rw [hσ]
      by_cases hab : a = b
      · subst hab; simp only [ite_true, hmem]; split_ifs <;> simp [hs]
      · simp [hab]
    · intro x _ hx; simp [hx]
    · simp
  ⟨M, M, hM, hM⟩

/-- Any primitive nonzero vector in `ℤ^(m+1)` is the first column of a matrix in `GL_(m+1)(ℤ)`. -/
lemma exists_gl_int_first_col {m : ℕ} (v : Fin (m + 1) → ℤ)
    (hprim : ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ v i) (hv : v ≠ 0) :
    ∃ γ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ, ∀ i, γ.val i 0 = v i := by
  suffices h : ∀ N : ℕ, ∀ v : Fin (m + 1) → ℤ,
      (∑ i, (v i).natAbs) = N →
      (∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ v i) → v ≠ 0 →
      ∃ γ : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)ˣ, ∀ i, γ.val i 0 = v i by
    exact h _ v rfl hprim hv
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro v hN hprim hv
    by_cases htwo : ∃ i j : Fin (m + 1), i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0
    · obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
      obtain ⟨i, j, hne, hi, hj, hle⟩ : ∃ i j : Fin (m + 1),
          i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧ (v i).natAbs ≤ (v j).natAbs := by
        by_cases hcmp : (v i0).natAbs ≤ (v j0).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, hcmp⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      let s : ℤ := if (0 < v i ∧ 0 < v j) ∨ (v i < 0 ∧ v j < 0) then 1 else -1
      have hlt : (v j - s * v i).natAbs < (v j).natAbs := by
        dsimp only [s]
        split_ifs <;> omega
      let E := elemMat j i hne.symm (-s)
      let v' : Fin (m + 1) → ℤ := E.val *ᵥ v
      have hv'j : v' j = v j - s * v i := by
        simp only [v', E, elemMat_mulVec, ite_true]
        ring
      have hv'ne : ∀ k, k ≠ j → v' k = v k := by
        intro k hk
        simp [v', E, elemMat_mulVec, hk]
      have hsum : (∑ k, (v' k).natAbs) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hkj : k = j
          · subst hkj; rw [hv'j]; omega
          · rw [hv'ne k hkj]
        · rw [hv'j]; exact hlt
      have hv'0 : v' ≠ 0 := by
        intro h0
        have := congrFun h0 i
        rw [hv'ne i hne] at this
        exact hi this
      have hprim' : ∀ d : ℕ, 1 < d → ¬ ∀ k, (d : ℤ) ∣ v' k := by
        intro d hd hdiv
        apply hprim d hd
        intro k
        have hv_eq : v = E.inv *ᵥ v' := by
          simp [v', Matrix.mulVec_mulVec, E.inv_val]
        rw [hv_eq]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hdiv l) _
      obtain ⟨γ', hγ'⟩ := ih _ hsum v' rfl hprim' hv'0
      refine ⟨E⁻¹ * γ', fun k => ?_⟩
      change (E.inv * γ'.val) k 0 = v k
      have hcol : (E.inv * γ'.val) k 0 = (E.inv *ᵥ fun l => γ'.val l 0) k := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol]
      have heq : (fun l => γ'.val l 0) = v' := funext hγ'
      rw [heq]
      simp [v', Matrix.mulVec_mulVec, E.inv_val]
    · push_neg at htwo
      obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      have hzero : ∀ i, i ≠ k → v i = 0 := by
        intro i hi
        by_contra hvi
        exact hk (htwo i k hi hvi)
      have habs : (v k).natAbs = 1 := by
        have hpos : 0 < (v k).natAbs := Int.natAbs_pos.mpr hk
        by_contra hne1
        have hgt : 1 < (v k).natAbs := by omega
        apply hprim (v k).natAbs hgt
        intro i
        by_cases hik : i = k
        · subst hik; exact Int.natAbs_dvd.mpr dvd_rfl
        · rw [hzero i hik]; exact dvd_zero _
      have hsq : v k * v k = 1 := by
        have hpm : v k = 1 ∨ v k = -1 := by omega
        rcases hpm with h | h <;> simp [h]
      refine ⟨swapSignMat k (v k) hsq, fun i => ?_⟩
      simp only [swapSignMat, Matrix.of_apply, Equiv.swap_apply_left, true_or, ite_true]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, hzero i hik]

/-- Householder orthogonal matrix mapping `e_0` to unit vector `u`. -/
noncomputable def householder {m : ℕ} (u : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let e0 : Fin (m + 1) → ℝ := fun i => if i = 0 then 1 else 0
  if u 0 ≤ 0 then
    1 - (2 / sqNorm (u - e0)) • Matrix.vecMulVec (u - e0) (u - e0)
  else
    -(1 - (2 / sqNorm (u + e0)) • Matrix.vecMulVec (u + e0) (u + e0))

lemma householder_transpose {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (householder u)ᵀ = householder u := by
  unfold householder
  split_ifs <;>
  · ext i j
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]

lemma householder_mul_self {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : sqNorm u = 1) :
    householder u * householder u = 1 := by
  let e0 : Fin (m + 1) → ℝ := fun i => if i = 0 then 1 else 0
  have he0 : sqNorm e0 = 1 := by simp [sqNorm, e0]
  have hdot : u ⬝ᵥ e0 = u 0 := by simp [dotProduct, e0]
  have href : ∀ w : Fin (m + 1) → ℝ, sqNorm w ≠ 0 →
      (1 - (2 / sqNorm w) • Matrix.vecMulVec w w) *
      (1 - (2 / sqNorm w) • Matrix.vecMulVec w w) = 1 := by
    intro w hw
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hww : (Matrix.vecMulVec w w * Matrix.vecMulVec w w) i j =
        sqNorm w * Matrix.vecMulVec w w i j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, sqNorm, sq]
      calc ∑ k : Fin (m + 1), (w i * w k) * (w k * w j)
          = (∑ k : Fin (m + 1), w k * w k) * (w i * w j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = _ := rfl
    rw [hww]
    field_simp [hw]
    ring
  unfold householder
  split_ifs with h0
  · apply href
    have : sqNorm (u - e0) = 2 * (1 - u 0) := by
      rw [sqNorm_eq_dotProduct, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        ← sqNorm_eq_dotProduct, ← sqNorm_eq_dotProduct, hu, he0, dotProduct_comm e0 u, hdot]
      ring
    linarith
  · rw [neg_mul_neg]
    apply href
    have : sqNorm (u + e0) = 2 * (1 + u 0) := by
      rw [sqNorm_eq_dotProduct, dotProduct_add, add_dotProduct, add_dotProduct,
        ← sqNorm_eq_dotProduct, ← sqNorm_eq_dotProduct, hu, he0, dotProduct_comm e0 u, hdot]
      ring
    linarith

lemma householder_mulVec_e0 {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : sqNorm u = 1) :
    householder u *ᵥ (fun i : Fin (m + 1) => if i = 0 then (1 : ℝ) else 0) = u := by
  let e0 : Fin (m + 1) → ℝ := fun i => if i = 0 then 1 else 0
  have he0 : sqNorm e0 = 1 := by simp [sqNorm, e0]
  have hdot : u ⬝ᵥ e0 = u 0 := by simp [dotProduct, e0]
  have hvec : ∀ w : Fin (m + 1) → ℝ, (Matrix.vecMulVec w w) *ᵥ e0 = (w ⬝ᵥ e0) • w := by
    intro w
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, e0, mul_comm]
  change (if u 0 ≤ 0 then
    1 - (2 / sqNorm (u - e0)) • Matrix.vecMulVec (u - e0) (u - e0)
  else
    -(1 - (2 / sqNorm (u + e0)) • Matrix.vecMulVec (u + e0) (u + e0))) *ᵥ e0 = u
  split_ifs with h0
  · have hnw : sqNorm (u - e0) = 2 * (1 - u 0) := by
      rw [sqNorm_eq_dotProduct, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        ← sqNorm_eq_dotProduct, ← sqNorm_eq_dotProduct, hu, he0, dotProduct_comm e0 u, hdot]
      ring
    have hwe : (u - e0) ⬝ᵥ e0 = u 0 - 1 := by
      rw [sub_dotProduct, hdot, ← sqNorm_eq_dotProduct, he0]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvec, hwe, hnw]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hne : 1 - u 0 ≠ 0 := by linarith
    field_simp [hne]
    ring
  · have hnw : sqNorm (u + e0) = 2 * (1 + u 0) := by
      rw [sqNorm_eq_dotProduct, dotProduct_add, add_dotProduct, add_dotProduct,
        ← sqNorm_eq_dotProduct, ← sqNorm_eq_dotProduct, hu, he0, dotProduct_comm e0 u, hdot]
      ring
    have hwe : (u + e0) ⬝ᵥ e0 = u 0 + 1 := by
      rw [add_dotProduct, hdot, ← sqNorm_eq_dotProduct, he0]
    rw [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hvec, hwe, hnw]
    ext i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : 1 + u 0 ≠ 0 := by linarith
    field_simp [hne]
    ring

lemma orth_sqNorm {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (x : Fin m → ℝ) :
    sqNorm (Q *ᵥ x) = sqNorm x := by
  rw [sqNorm_eq_dotProduct, sqNorm_eq_dotProduct, mulVec_dotProduct_eq,
    Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma orth_entry_le_one {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1)
    (i j : Fin m) : |Q i j| ≤ 1 := by
  have hcol : ∑ k : Fin m, (Q k j) ^ 2 = 1 := by
    have := congrFun (congrFun hQ j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true, sq] using this
  have hle : (Q i j) ^ 2 ≤ 1 := by
    rw [← hcol]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (Q k j)) (Finset.mem_univ i)
  nlinarith [sq_abs (Q i j), abs_nonneg (Q i j)]

-- Part 3: HKZ reduction (bounded lattice basis theorem)

/-- Block-diagonal lift of `GL_n(ℤ)` to `GL_(n+1)(ℤ)` fixing coordinate `0`. -/
def liftGL {n : ℕ} (γ : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ where
  val := Matrix.of fun a b =>
    Fin.cases (Fin.cases 1 (fun _ => 0) b)
      (fun a' => Fin.cases 0 (fun b' => γ.val a' b') b) a
  inv := Matrix.of fun a b =>
    Fin.cases (Fin.cases 1 (fun _ => 0) b)
      (fun a' => Fin.cases 0 (fun b' => γ.inv a' b') b) a
  val_inv := by
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero b')]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · have := congrFun (congrFun γ.val_inv a') b'
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this
  inv_val := by
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero b')]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · have := congrFun (congrFun γ.inv_val a') b'
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using this

/-- Upper-unitriangular matrix in `GL_(n+1)(ℤ)` adding `k j` times col `0` to col `j+1`. -/
def topRowUnit {n : ℕ} (k : Fin n → ℤ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ where
  val := Matrix.of fun a b =>
    if a = b then 1 else Fin.cases (Fin.cases 0 k b) (fun _ => 0) a
  inv := Matrix.of fun a b =>
    if a = b then 1 else Fin.cases (Fin.cases 0 (fun j => -k j) b) (fun _ => 0) a
  val_inv := by
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero b')]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  inv_val := by
    ext a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero b')]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

lemma abs_det_map_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : (Matrix ι ι ℤ)ˣ) :
    |(γ.val.map (Int.castRingHom ℝ)).det| = 1 := by
  have h1 : γ.val.det * γ.inv.det = 1 := by
    rw [← Matrix.det_mul, γ.val_inv, Matrix.det_one]
  have hdetZ : γ.val.det = 1 ∨ γ.val.det = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1).imp And.left And.left
  have hmap : (γ.val.map (Int.castRingHom ℝ)).det = (γ.val.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det γ.val).symm
  rw [hmap]
  rcases hdetZ with h | h <;> simp [h]

/-- HKZ reduction: any invertible `n × n` real matrix with bounded determinant and uniform
    shortest-vector lower bound has a unimodular integer change of basis with uniformly
    bounded entries. -/
theorem exists_bounded_basis : ∀ (n : ℕ) (Δ c : ℝ), 0 < Δ → 0 < c →
    ∃ R : ℝ, 0 ≤ R ∧
    ∀ (b : Matrix (Fin n) (Fin n) ℝ), b.det ≠ 0 → |b.det| ≤ Δ →
      (∀ v : Fin n → ℤ, v ≠ 0 → c ≤ sqNorm (b *ᵥ fun i => (v i : ℝ))) →
      ∃ γ : (Matrix (Fin n) (Fin n) ℤ)ˣ,
        ∀ i j, |(b * γ.val.map (Int.castRingHom ℝ)) i j| ≤ R
  | 0, _, _, _, _ => ⟨0, le_rfl, fun _ _ _ _ => ⟨1, fun i => Fin.elim0 i⟩⟩
  | n + 1, Δ, c, hΔ, hc => by
    let Δ' : ℝ := max 1 (Δ / Real.sqrt c)
    have hΔ' : 0 < Δ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hc' : 0 < (3 / 4 : ℝ) * c := by positivity
    obtain ⟨R', hR'0, hIH⟩ := exists_bounded_basis n Δ' ((3 / 4) * c) hΔ' hc'
    let Lmax : ℝ := Real.sqrt ((n + 1 : ℝ) * (Δ + 1) ^ 2)
    let R : ℝ := ((n + 1 : ℕ) : ℝ) * max Lmax R'
    refine ⟨R, by positivity, fun b hbdet hbΔ hshort => ?_⟩
    obtain ⟨v0, hv0ne, hv0lt⟩ := minkowski_matrix (Nat.succ_pos n) b hbdet
    have hv0sq : sqNorm (b *ᵥ fun j => (v0 j : ℝ)) ≤ (n + 1 : ℝ) * (|b.det| + 1) ^ 2 := by
      unfold sqNorm
      calc ∑ i : Fin (n + 1), ((b *ᵥ fun j => (v0 j : ℝ)) i) ^ 2
          ≤ ∑ _i : Fin (n + 1), (|b.det| + 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := le_of_lt (hv0lt i)
            nlinarith [sq_abs ((b *ᵥ fun j => (v0 j : ℝ)) i),
              abs_nonneg ((b *ᵥ fun j => (v0 j : ℝ)) i)]
        _ = (n + 1 : ℝ) * (|b.det| + 1) ^ 2 := by simp
    let Bnd : ℝ := (n + 1 : ℝ) * (|b.det| + 1) ^ 2
    let binv := b⁻¹
    have hbinv_mul : binv * b = 1 := Matrix.nonsing_inv_mul b (isUnit_iff_ne_zero.mpr hbdet)
    let M_inv : ℝ := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |binv i j|
    let K : ℤ := ⌈M_inv * Real.sqrt Bnd⌉ + 1
    let box : Finset (Fin (n + 1) → ℤ) :=
      Fintype.piFinset fun _ => Finset.Icc (-K) K
    let S : Finset (Fin (n + 1) → ℤ) :=
      box.filter fun v => v ≠ 0 ∧ sqNorm (b *ᵥ fun j => (v j : ℝ)) ≤ Bnd
    have hmem_box : ∀ v : Fin (n + 1) → ℤ, sqNorm (b *ᵥ fun j => (v j : ℝ)) ≤ Bnd → v ∈ box := by
      intro v hv
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hv_rec : (v i : ℝ) = (binv *ᵥ (b *ᵥ fun j => (v j : ℝ))) i := by
        rw [Matrix.mulVec_mulVec, hbinv_mul, Matrix.one_mulVec]
      have habs : |(v i : ℝ)| ≤ M_inv * Real.sqrt Bnd := by
        rw [hv_rec, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin (n + 1), binv i j * (b *ᵥ fun l => (v l : ℝ)) j|
            ≤ ∑ j : Fin (n + 1), |binv i j * (b *ᵥ fun l => (v l : ℝ)) j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (n + 1), |binv i j| * |(b *ᵥ fun l => (v l : ℝ)) j| := by
              simp_rw [abs_mul]
          _ ≤ ∑ j : Fin (n + 1), |binv i j| * Real.sqrt Bnd := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj := le_trans (abs_le_sqrt_sqNorm (b *ᵥ fun l => (v l : ℝ)) j)
                (Real.sqrt_le_sqrt hv)
              exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
          _ = (∑ j : Fin (n + 1), |binv i j|) * Real.sqrt Bnd := (Finset.sum_mul _ _ _).symm
          _ ≤ M_inv * Real.sqrt Bnd := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              exact Finset.single_le_sum (f := fun i' => ∑ j' : Fin (n + 1), |binv i' j'|)
                (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i)
      have hK_ge : M_inv * Real.sqrt Bnd ≤ (K : ℝ) := by
        have := Int.le_ceil (M_inv * Real.sqrt Bnd)
        push_cast [K]
        linarith
      have h1 : |(v i : ℝ)| ≤ (K : ℝ) := le_trans habs hK_ge
      rw [abs_le] at h1
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hSne : S.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨hmem_box v0 hv0sq, hv0ne, hv0sq⟩⟩
    obtain ⟨u1, hu1S, hu1min⟩ := Finset.exists_min_image S
      (fun v => sqNorm (b *ᵥ fun j => (v j : ℝ))) hSne
    have hu1_prop := Finset.mem_filter.mp hu1S
    have hu1ne : u1 ≠ 0 := hu1_prop.2.1
    have hu1Bnd : sqNorm (b *ᵥ fun j => (u1 j : ℝ)) ≤ Bnd := hu1_prop.2.2
    have hu1_global_min : ∀ v : Fin (n + 1) → ℤ, v ≠ 0 →
        sqNorm (b *ᵥ fun j => (u1 j : ℝ)) ≤ sqNorm (b *ᵥ fun j => (v j : ℝ)) := by
      intro v hvne
      by_cases hle : sqNorm (b *ᵥ fun j => (v j : ℝ)) ≤ Bnd
      · exact hu1min v (Finset.mem_filter.mpr ⟨hmem_box v hle, hvne, hle⟩)
      · linarith
    have hu1_prim : ∀ d : ℕ, 1 < d → ¬ ∀ i, (d : ℤ) ∣ u1 i := by
      intro d hd hdiv
      choose w hw using hdiv
      have hwne : w ≠ 0 := by
        intro hw0
        apply hu1ne
        funext i
        rw [hw i, hw0, Pi.zero_apply, mul_zero]
      have hscale : (fun i => (u1 i : ℝ)) = (d : ℝ) • (fun i => (w i : ℝ)) := by
        funext i
        simp [hw i]
      have hnorm : sqNorm (b *ᵥ fun i => (u1 i : ℝ)) =
          (d : ℝ) ^ 2 * sqNorm (b *ᵥ fun i => (w i : ℝ)) := by
        rw [hscale, Matrix.mulVec_smul, sqNorm_smul]
      have hmin := hu1_global_min w hwne
      have hpos : 0 < sqNorm (b *ᵥ fun i => (w i : ℝ)) := lt_of_lt_of_le hc (hshort w hwne)
      have hd2 : (1 : ℝ) < (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        nlinarith
      nlinarith
    obtain ⟨γ1, hγ1⟩ := exists_gl_int_first_col u1 hu1_prim hu1ne
    let w1 : Fin (n + 1) → ℝ := b *ᵥ fun j => (u1 j : ℝ)
    let lam : ℝ := Real.sqrt (sqNorm w1)
    have hlam_sq : lam ^ 2 = sqNorm w1 := Real.sq_sqrt (sqNorm_nonneg w1)
    have hlam_ge_sqrtc : Real.sqrt c ≤ lam := Real.sqrt_le_sqrt (hshort u1 hu1ne)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.sqrt_pos.mpr hc) hlam_ge_sqrtc
    have hlam_le_Lmax : lam ≤ Lmax := by
      apply Real.sqrt_le_sqrt
      calc sqNorm w1 ≤ (n + 1 : ℝ) * (|b.det| + 1) ^ 2 := hu1Bnd
        _ ≤ (n + 1 : ℝ) * (Δ + 1) ^ 2 := by gcongr
    let u_unit : Fin (n + 1) → ℝ := lam⁻¹ • w1
    have hu_unit : sqNorm u_unit = 1 := by
      rw [sqNorm_smul, ← hlam_sq]
      field_simp [hlam_pos.ne']
    let Q := householder u_unit
    have hQ_tr : Qᵀ = Q := householder_transpose u_unit
    have hQ_mul : Q * Q = 1 := householder_mul_self hu_unit
    have hQ_orth : Qᵀ * Q = 1 := by rw [hQ_tr, hQ_mul]
    have hQ_det : |Q.det| = 1 := by
      have h1 : Q.det * Q.det = 1 := by
        have := congrArg Matrix.det hQ_mul
        simpa [Matrix.det_mul, Matrix.det_one] using this
      nlinarith [sq_abs Q.det, abs_nonneg Q.det]
    let γ1R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := γ1.val.map (Int.castRingHom ℝ)
    have hγ1R_det : |γ1R.det| = 1 := abs_det_map_unit γ1
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Qᵀ * (b * γ1R)
    have hA_col0 : ∀ i : Fin (n + 1), A i 0 = if i = 0 then lam else 0 := by
      have hcol_bγ : (fun i => (b * γ1R) i 0) = w1 := by
        ext i
        simp [w1, γ1R, Matrix.mul_apply, Matrix.mulVec, dotProduct, hγ1]
      have hmul : (fun i => A i 0) = Qᵀ *ᵥ w1 := by
        ext i
        simp only [A, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hcol_bγ]
        rfl
      have hw1_eq : w1 = lam • u_unit := by
        simp [u_unit, smul_smul, mul_inv_cancel₀ hlam_pos.ne']
      have hQe0 : Qᵀ *ᵥ u_unit = fun i => if i = 0 then (1 : ℝ) else 0 := by
        rw [← householder_mulVec_e0 hu_unit, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
      intro i
      have hi := congrFun hmul i
      rw [hi, hw1_eq, Matrix.mulVec_smul, hQe0]
      simp
    let B' : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.succ Fin.succ
    have hAdet : A.det = lam * B'.det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [hA_col0, B', Fin.succAbove_zero]
      · intro i _ hi0
        simp [hA_col0 i, hi0]
      · simp
    have hA_absdet : |A.det| = |b.det| := by
      simp [A, Matrix.det_mul, Matrix.det_transpose, abs_mul, hQ_det, hγ1R_det]
    have hB'det : B'.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hAdet
      have : |b.det| = 0 := by rw [← hA_absdet, hAdet, abs_zero]
      exact hbdet (abs_eq_zero.mp this)
    have hB'Δ : |B'.det| ≤ Δ' := by
      have h1 : |b.det| = lam * |B'.det| := by
        rw [← hA_absdet, hAdet, abs_mul, abs_of_pos hlam_pos]
      have h2 : |B'.det| ≤ Δ / Real.sqrt c := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
        calc |B'.det| * Real.sqrt c ≤ |B'.det| * lam :=
              mul_le_mul_of_nonneg_left hlam_ge_sqrtc (abs_nonneg _)
          _ = |b.det| := by linarith
          _ ≤ Δ := hbΔ
      exact le_trans h2 (le_max_right _ _)
    have hB'short : ∀ w : Fin n → ℤ, w ≠ 0 →
        (3 / 4 : ℝ) * c ≤ sqNorm (B' *ᵥ fun j => (w j : ℝ)) := by
      intro w hw
      let s : ℝ := ∑ j : Fin n, A 0 (Fin.succ j) * (w j : ℝ)
      let k : ℤ := -round (s / lam)
      let z : Fin (n + 1) → ℤ := Fin.cons k w
      have hzne : z ≠ 0 := by
        intro hz0
        apply hw
        funext j
        have := congrFun hz0 (Fin.succ j)
        simpa [z] using this
      let v : Fin (n + 1) → ℤ := γ1.val *ᵥ z
      have hvne : v ≠ 0 := by
        intro hv0
        apply hzne
        have : z = γ1.inv *ᵥ v := by simp [v, Matrix.mulVec_mulVec]
        rw [this, hv0, Matrix.mulVec_zero]
      have hmin := hu1_global_min v hvne
      have hAv : sqNorm (A *ᵥ fun j => (z j : ℝ)) = sqNorm (b *ᵥ fun j => (v j : ℝ)) := by
        have h1 : (fun j => (v j : ℝ)) = γ1R *ᵥ fun j => (z j : ℝ) := by
          ext i
          simp [v, γ1R, Matrix.mulVec, dotProduct]
        rw [h1, Matrix.mulVec_mulVec]
        have h2 : A *ᵥ (fun j => (z j : ℝ)) = Qᵀ *ᵥ ((b * γ1R) *ᵥ fun j => (z j : ℝ)) := by
          simp [A, Matrix.mulVec_mulVec]
        rw [h2]
        have hQtQ : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose, hQ_tr, hQ_mul]
        exact orth_sqNorm hQtQ _
      have hAz_split : sqNorm (A *ᵥ fun j => (z j : ℝ)) =
          (lam * (k : ℝ) + s) ^ 2 + sqNorm (B' *ᵥ fun j => (w j : ℝ)) := by
        unfold sqNorm
        rw [Fin.sum_univ_succ]
        congr 1
        · congr 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
            hA_col0 0, ite_true, s]
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
            hA_col0 (Fin.succ i), Fin.succ_ne_zero, ite_false, zero_mul, zero_add, B',
            Matrix.submatrix_apply]
      have htop : |lam * (k : ℝ) + s| ≤ lam / 2 := by
        have hround : |s / lam - (round (s / lam) : ℝ)| ≤ 1 / 2 := abs_sub_round (s / lam)
        have heq : lam * (k : ℝ) + s = lam * (s / lam - (round (s / lam) : ℝ)) := by
          simp only [k, Int.cast_neg]
          field_simp [hlam_pos.ne']
          ring
        rw [heq, abs_mul, abs_of_pos hlam_pos]
        calc lam * |s / lam - (round (s / lam) : ℝ)| ≤ lam * (1 / 2) :=
              mul_le_mul_of_nonneg_left hround hlam_pos.le
          _ = lam / 2 := by ring
      have htop_sq : (lam * (k : ℝ) + s) ^ 2 ≤ lam ^ 2 / 4 := by
        rw [← sq_abs]
        calc |lam * (k : ℝ) + s| ^ 2 ≤ (lam / 2) ^ 2 := by
              exact pow_le_pow_left₀ (abs_nonneg _) htop 2
          _ = lam ^ 2 / 4 := by ring
      have hc_le : c ≤ lam ^ 2 := by rw [hlam_sq]; exact hshort u1 hu1ne
      linarith [hmin, hAv, hAz_split, hlam_sq, htop_sq, hc_le]
    obtain ⟨γ', hγ'⟩ := hIH B' hB'det hB'Δ hB'short
    let γ2 := liftGL γ'
    let γ2R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := γ2.val.map (Int.castRingHom ℝ)
    let A1 := A * γ2R
    let kvec : Fin n → ℤ := fun j => -round (A1 0 (Fin.succ j) / lam)
    let U := topRowUnit kvec
    let UR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U.val.map (Int.castRingHom ℝ)
    let A2 := A1 * UR
    have hA1_col0 : ∀ i : Fin (n + 1), A1 i 0 = if i = 0 then lam else 0 := by
      intro i
      simp only [A1, Matrix.mul_apply, Fin.sum_univ_succ, γ2R, γ2, liftGL, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Int.cast_one,
        Int.cast_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      exact hA_col0 i
    have hA1_sub : ∀ i j : Fin n, A1 (Fin.succ i) (Fin.succ j) =
        (B' * γ'.val.map (Int.castRingHom ℝ)) i j := by
      intro i j
      simp only [A1, Matrix.mul_apply, Fin.sum_univ_succ, γ2R, γ2, liftGL, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Int.cast_zero,
        mul_zero, zero_add, B', Matrix.submatrix_apply]
    have hA2_bound : ∀ i j : Fin (n + 1), |A2 i j| ≤ max Lmax R' := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · have hval : A2 0 0 = lam := by
          simp only [A2, Matrix.mul_apply, Fin.sum_univ_succ, UR, U, topRowUnit, Matrix.map_apply,
            Int.coe_castRingHom, Matrix.of_apply, ite_true, Fin.succ_ne_zero, ite_false,
            Fin.cases_succ, Int.cast_one, Int.cast_zero, mul_one, mul_zero, Finset.sum_const_zero,
            add_zero]
          exact hA1_col0 0
        rw [hval, abs_of_pos hlam_pos]
        exact le_trans hlam_le_Lmax (le_max_left _ _)
      · have hval : A2 0 (Fin.succ j') = A1 0 (Fin.succ j') + lam * (kvec j' : ℝ) := by
          simp only [A2, Matrix.mul_apply, Fin.sum_univ_succ, UR, U, topRowUnit, Matrix.map_apply,
            Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            Int.cast_ite, Int.cast_one, Int.cast_zero]
          have h0 : A1 0 0 = lam := by simpa using hA1_col0 0
          rw [h0, if_neg (Fin.succ_ne_zero j').symm]
          have hsum : ∑ x : Fin n, A1 0 (Fin.succ x) *
              (if Fin.succ x = Fin.succ j' then (1 : ℝ) else 0) = A1 0 (Fin.succ j') := by
            rw [Finset.sum_eq_single j']
            · simp
            · intro x _ hxj; simp [Fin.succ_inj, hxj]
            · simp
          rw [hsum]; ring
        rw [hval]
        have hround : |A1 0 (Fin.succ j') / lam - (round (A1 0 (Fin.succ j') / lam) : ℝ)| ≤ 1 / 2 :=
          abs_sub_round _
        have heq : A1 0 (Fin.succ j') + lam * (kvec j' : ℝ) =
            lam * (A1 0 (Fin.succ j') / lam - (round (A1 0 (Fin.succ j') / lam) : ℝ)) := by
          simp only [kvec, Int.cast_neg]
          field_simp [hlam_pos.ne']
          ring
        rw [heq, abs_mul, abs_of_pos hlam_pos]
        have hhalf : lam * |A1 0 (Fin.succ j') / lam - (round (A1 0 (Fin.succ j') / lam) : ℝ)| ≤ lam := by
          calc lam * |A1 0 (Fin.succ j') / lam - (round (A1 0 (Fin.succ j') / lam) : ℝ)|
              ≤ lam * (1 / 2) := mul_le_mul_of_nonneg_left hround hlam_pos.le
            _ ≤ lam := by linarith
        exact le_trans hhalf (le_trans hlam_le_Lmax (le_max_left _ _))
      · have hval : A2 (Fin.succ i') 0 = 0 := by
          simp only [A2, Matrix.mul_apply, Fin.sum_univ_succ, UR, U, topRowUnit, Matrix.map_apply,
            Int.coe_castRingHom, Matrix.of_apply, ite_true, Fin.succ_ne_zero, ite_false,
            Fin.cases_succ, Int.cast_one, Int.cast_zero, mul_one, mul_zero, Finset.sum_const_zero,
            add_zero]
          simpa using hA1_col0 (Fin.succ i')
        rw [hval, abs_zero]
        exact le_trans hR'0 (le_max_right _ _)
      · have hval : A2 (Fin.succ i') (Fin.succ j') = A1 (Fin.succ i') (Fin.succ j') := by
          simp only [A2, Matrix.mul_apply, Fin.sum_univ_succ, UR, U, topRowUnit, Matrix.map_apply,
            Int.coe_castRingHom, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
          have h0 : A1 (Fin.succ i') 0 = 0 := by simpa using hA1_col0 (Fin.succ i')
          rw [h0, zero_mul, zero_add]
          rw [Finset.sum_eq_single j']
          · simp
          · intro x _ hxj; simp [Fin.succ_inj, hxj]
          · simp
        rw [hval, hA1_sub]
        exact le_trans (hγ' i' j') (le_max_right _ _)
    refine ⟨γ1 * γ2 * U, fun i j => ?_⟩
    have hmap_mul : ((γ1 * γ2 * U).val.map (Int.castRingHom ℝ)) = γ1R * γ2R * UR := by
      change ((γ1.val * γ2.val * U.val).map (Int.castRingHom ℝ)) = γ1R * γ2R * UR
      simp only [Matrix.map_mul, γ1R, γ2R, UR]
    have hprod : b * ((γ1 * γ2 * U).val.map (Int.castRingHom ℝ)) = Q * A2 := by
      rw [hmap_mul]
      calc b * (γ1R * γ2R * UR) = (Q * Qᵀ) * (b * γ1R * γ2R * UR) := by
              rw [hQ_tr, hQ_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = Q * (Qᵀ * (b * γ1R) * γ2R * UR) := by simp only [Matrix.mul_assoc]
        _ = Q * A2 := rfl
    rw [hprod, Matrix.mul_apply]
    calc |∑ k : Fin (n + 1), Q i k * A2 k j|
        ≤ ∑ k : Fin (n + 1), |Q i k * A2 k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (n + 1), |Q i k| * |A2 k j| := by simp_rw [abs_mul]
      _ ≤ ∑ _k : Fin (n + 1), max Lmax R' := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : |Q i k| ≤ 1 := orth_entry_le_one hQ_orth i k
          have h2 : |A2 k j| ≤ max Lmax R' := hA2_bound k j
          calc |Q i k| * |A2 k j| ≤ 1 * max Lmax R' :=
                mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = max Lmax R' := one_mul _
      _ = R := by simp [R]

-- Part 4: Cubic field algebra and uniform lower bound for the group `OO`

abbrev Idx := Fin 3 × Fin 7

def M3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
def M3Z : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]

def Tmat : Matrix Idx Idx ℝ := Matrix.blockDiagonal (fun _ : Fin 7 => M3)
def Jmat : Matrix Idx Idx ℝ := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M3)

def TmatZ : Matrix Idx Idx ℤ := Matrix.blockDiagonal (fun _ : Fin 7 => M3Z)
def JmatZ : Matrix Idx Idx ℤ := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M3Z)

lemma M3_map : M3Z.map (Int.castRingHom ℝ) = M3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M3Z, M3]

lemma Tmat_map : TmatZ.map (Int.castRingHom ℝ) = Tmat := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [TmatZ, Tmat, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split_ifs
  · have := congrFun (congrFun M3_map a) b
    simpa [Matrix.map_apply] using this
  · simp

lemma Jmat_map : JmatZ.map (Int.castRingHom ℝ) = Jmat := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [JmatZ, Jmat, Matrix.map_apply, Matrix.blockDiagonal_apply]
  split_ifs with h1 h2
  · simp [Matrix.one_apply]
  · have := congrFun (congrFun M3_map a) b
    simpa [Matrix.map_apply] using this
  · simp

lemma M3_transpose : M3ᵀ = M3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [M3]

lemma Jmat_transpose : Jmatᵀ = Jmat := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Jmat, Matrix.transpose_apply, Matrix.blockDiagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp only [ite_true]
    split_ifs
    · simp [Matrix.one_apply, eq_comm]
    · have := congrFun (congrFun M3_transpose a) b
      simpa [Matrix.transpose_apply] using this
  · simp [hij, Ne.symm hij]

lemma M3_det : M3.det = 1 := by
  simp [M3, Matrix.det_fin_three]

lemma Jmat_det : Jmat.det = 1 := by
  simp only [Jmat, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · exact Matrix.det_one
  · exact M3_det

/-- Existence of the three distinct real roots of `t^3 + t^2 - 2t - 1 = 0`. -/
lemma cubic_roots : ∃ r : Fin 3 → ℝ,
    (1 < r 0 ∧ r 0 < 2) ∧ (-1 < r 1 ∧ r 1 < 0) ∧ (-2 < r 2 ∧ r 2 < -1) ∧
    (∀ k, (r k) ^ 3 + (r k) ^ 2 - 2 * r k - 1 = 0) := by
  let f : ℝ → ℝ := fun t => t ^ 3 + t ^ 2 - 2 * t - 1
  have hf : Continuous f := by fun_prop
  have h0 : ∃ x ∈ Set.Icc (1 : ℝ) 2, f x = 0 :=
    intermediate_value_Icc (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  have h1 : ∃ x ∈ Set.Icc (-1 : ℝ) 0, f x = 0 :=
    intermediate_value_Icc' (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  have h2 : ∃ x ∈ Set.Icc (-2 : ℝ) (-1), f x = 0 :=
    intermediate_value_Icc (by norm_num) hf.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  obtain ⟨r0, ⟨hr0a, hr0b⟩, hf0⟩ := h0
  obtain ⟨r1, ⟨hr1a, hr1b⟩, hf1⟩ := h1
  obtain ⟨r2, ⟨hr2a, hr2b⟩, hf2⟩ := h2
  have h0a : 1 < r0 := lt_of_le_of_ne hr0a fun h => by rw [← h] at hf0; norm_num [f] at hf0
  have h0b : r0 < 2 := lt_of_le_of_ne hr0b fun h => by rw [h] at hf0; norm_num [f] at hf0
  have h1a : -1 < r1 := lt_of_le_of_ne hr1a fun h => by rw [← h] at hf1; norm_num [f] at hf1
  have h1b : r1 < 0 := lt_of_le_of_ne hr1b fun h => by rw [h] at hf1; norm_num [f] at hf1
  have h2a : -2 < r2 := lt_of_le_of_ne hr2a fun h => by rw [← h] at hf2; norm_num [f] at hf2
  have h2b : r2 < -1 := lt_of_le_of_ne hr2b fun h => by rw [h] at hf2; norm_num [f] at hf2
  refine ⟨![r0, r1, r2], ⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, fun k => ?_⟩
  match k with
  | 0 => exact hf0
  | 1 => exact hf1
  | 2 => exact hf2

/-- Vieta identities for three distinct roots of `t^3 + t^2 - 2t - 1 = 0`. -/
lemma cubic_vieta {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ^ 3 + a ^ 2 - 2 * a - 1 = 0)
    (hb : b ^ 3 + b ^ 2 - 2 * b - 1 = 0)
    (hc : c ^ 3 + c ^ 2 - 2 * c - 1 = 0) :
    a + b + c = -1 ∧ a * b + b * c + c * a = -2 ∧ a * b * c = 1 := by
  have qab : a ^ 2 + a * b + b ^ 2 + a + b - 2 = 0 := by
    have h1 : (a - b) * (a ^ 2 + a * b + b ^ 2 + a + b - 2) = 0 := by
      linear_combination ha - hb
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hab)
  have qac : a ^ 2 + a * c + c ^ 2 + a + c - 2 = 0 := by
    have h1 : (a - c) * (a ^ 2 + a * c + c ^ 2 + a + c - 2) = 0 := by
      linear_combination ha - hc
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hca.symm)
  have hs : a + b + c = -1 := by
    have h1 : (b - c) * (a + b + c + 1) = 0 := by
      linear_combination qab - qac
    have h2 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hbc)
    linarith
  have he2 : a * b + b * c + c * a = -2 := by
    linear_combination -qab + (a + b) * hs
  have he3 : a * b * c = 1 := by
    linear_combination ha - a ^ 2 * hs + a * he2
  exact ⟨hs, he2, he3⟩

/-- Norm form of `A + B r + C r^2` in `ℤ[r] / (r^3 + r^2 - 2r - 1)`. -/
def cubicNorm (A B C : ℤ) : ℤ :=
  A ^ 3 - A ^ 2 * B + 5 * A ^ 2 * C - 2 * A * B ^ 2 - A * B * C +
    6 * A * C ^ 2 + B ^ 3 - B ^ 2 * C - 2 * B * C ^ 2 + C ^ 3

lemma cubicNorm_eq_prod {a b c : ℝ}
    (hs : a + b + c = -1) (he2 : a * b + b * c + c * a = -2) (he3 : a * b * c = 1)
    (A B C : ℤ) :
    ((A : ℝ) + (B : ℝ) * a + (C : ℝ) * a ^ 2) *
    ((A : ℝ) + (B : ℝ) * b + (C : ℝ) * b ^ 2) *
    ((A : ℝ) + (B : ℝ) * c + (C : ℝ) * c ^ 2) = (cubicNorm A B C : ℝ) := by
  have hp2 : a ^ 2 + b ^ 2 + c ^ 2 = 5 := by
    linear_combination (a + b + c - 1) * hs - 2 * he2
  have hs21 : a ^ 2 * b + a * b ^ 2 + b ^ 2 * c + b * c ^ 2 + c ^ 2 * a + c * a ^ 2 = -1 := by
    linear_combination (a * b + b * c + c * a) * hs - he2 - 3 * he3
  have hs22 : a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2 = 6 := by
    linear_combination (a * b + b * c + c * a - 2) * he2 - 2 * (a * b * c) * hs + 2 * he3
  have hs211 : a ^ 2 * b * c + a * b ^ 2 * c + a * b * c ^ 2 = -1 := by
    linear_combination (a * b * c) * hs - he3
  have hs221 : a ^ 2 * b ^ 2 * c + a ^ 2 * b * c ^ 2 + a * b ^ 2 * c ^ 2 = -2 := by
    linear_combination (a * b * c) * he2 - 2 * he3
  have he32 : a ^ 2 * b ^ 2 * c ^ 2 = 1 := by
    linear_combination (a * b * c + 1) * he3
  push_cast [cubicNorm]
  linear_combination
    (A : ℝ) ^ 2 * (B : ℝ) * hs
    + (A : ℝ) ^ 2 * (C : ℝ) * hp2
    + (A : ℝ) * (B : ℝ) ^ 2 * he2
    + (A : ℝ) * (B : ℝ) * (C : ℝ) * hs21
    + (A : ℝ) * (C : ℝ) ^ 2 * hs22
    + (B : ℝ) ^ 3 * he3
    + (B : ℝ) ^ 2 * (C : ℝ) * hs211
    + (B : ℝ) * (C : ℝ) ^ 2 * hs221
    + (C : ℝ) ^ 3 * he32

lemma cubicNorm_zmod2 (a b c : ZMod 2)
    (h : a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c +
      6 * a * c ^ 2 + b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  revert a b c h
  decide

/-- Mod-2 infinite descent: `cubicNorm A B C = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0`. -/
lemma cubicNorm_eq_zero_iff (A B C : ℤ) :
    cubicNorm A B C = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0 := by
  constructor
  · suffices h : ∀ N : ℕ, ∀ A B C : ℤ,
        A.natAbs + B.natAbs + C.natAbs = N → cubicNorm A B C = 0 → A = 0 ∧ B = 0 ∧ C = 0 by
      exact h _ A B C rfl
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro A B C hN h0
      have hmod2 : (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B ∧ (2 : ℤ) ∣ C := by
        have hz : (A : ZMod 2) ^ 3 - (A : ZMod 2) ^ 2 * (B : ZMod 2) +
            5 * (A : ZMod 2) ^ 2 * (C : ZMod 2) - 2 * (A : ZMod 2) * (B : ZMod 2) ^ 2 -
            (A : ZMod 2) * (B : ZMod 2) * (C : ZMod 2) +
            6 * (A : ZMod 2) * (C : ZMod 2) ^ 2 + (B : ZMod 2) ^ 3 -
            (B : ZMod 2) ^ 2 * (C : ZMod 2) - 2 * (B : ZMod 2) * (C : ZMod 2) ^ 2 +
            (C : ZMod 2) ^ 3 = 0 := by
          have := congrArg (Int.cast : ℤ → ZMod 2) h0
          simpa [cubicNorm] using this
        have hzero2 := cubicNorm_zmod2 (A : ZMod 2) (B : ZMod 2) (C : ZMod 2) hz
        exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mp hzero2.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mp hzero2.2.1,
          (ZMod.intCast_zmod_eq_zero_iff_dvd C 2).mp hzero2.2.2⟩
      by_cases hzero : A = 0 ∧ B = 0 ∧ C = 0
      · exact hzero
      · obtain ⟨⟨A', hAeq⟩, ⟨B', hBeq⟩, ⟨C', hCeq⟩⟩ := hmod2
        have hN' : A'.natAbs + B'.natAbs + C'.natAbs < N := by omega
        have h0' : cubicNorm A' B' C' = 0 := by
          have hscale : cubicNorm A B C = 8 * cubicNorm A' B' C' := by
            rw [hAeq, hBeq, hCeq]; unfold cubicNorm; ring
          omega
        obtain ⟨h1, h2, h3⟩ := ih _ hN' A' B' C' rfl h0'
        omega
  · rintro ⟨rfl, rfl, rfl⟩; simp [cubicNorm]

/-- Cubic integer ring `ℤ[t] / (t^3 + t^2 - 2t - 1)`. -/
def cAdd (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def cMul (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a0, a1, a2) := x
  let (b0, b1, b2) := y
  let d0 := a0 * b0
  let d1 := a0 * b1 + a1 * b0
  let d2 := a0 * b2 + a1 * b1 + a2 * b0
  let d3 := a1 * b2 + a2 * b1
  let d4 := a2 * b2
  (d0 + d3 - d4, d1 + 2 * d3 - d4, d2 - d3 + 3 * d4)

def cEval (r : ℝ) (x : ℤ × ℤ × ℤ) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * r + (x.2.2 : ℝ) * r ^ 2

lemma cEval_add (r : ℝ) (x y : ℤ × ℤ × ℤ) :
    cEval r (cAdd x y) = cEval r x + cEval r y := by
  simp only [cEval, cAdd, Int.cast_add]; ring

lemma cEval_mul {r : ℝ} (hr : r ^ 3 + r ^ 2 - 2 * r - 1 = 0) (x y : ℤ × ℤ × ℤ) :
    cEval r (cMul x y) = cEval r x * cEval r y := by
  rcases x with ⟨a0, a1, a2⟩
  rcases y with ⟨b0, b1, b2⟩
  simp only [cEval, cMul]
  push_cast
  linear_combination -((a1 : ℝ) * (b2 : ℝ) + (a2 : ℝ) * (b1 : ℝ) + (a2 : ℝ) * (b2 : ℝ) * (r - 1)) * hr

/-- Eigenvector `vv r = ![1, r, r^2 - 1]` of `M3` for eigenvalue `r`. -/
def vv (r : ℝ) : Fin 3 → ℝ := ![1, r, r ^ 2 - 1]

lemma M3_mulVec_vv {r : ℝ} (hr : r ^ 3 + r ^ 2 - 2 * r - 1 = 0) :
    M3 *ᵥ vv r = r • vv r := by
  ext i
  match i with
  | 0 => simp [M3, vv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 => simp [M3, vv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  | 2 => simp [M3, vv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linear_combination -hr

lemma vv_orth {a b : ℝ} (hab : a ≠ b)
    (ha : a ^ 3 + a ^ 2 - 2 * a - 1 = 0) (hb : b ^ 3 + b ^ 2 - 2 * b - 1 = 0) :
    vv a ⬝ᵥ vv b = 0 := by
  have h1 : a * (vv a ⬝ᵥ vv b) = b * (vv a ⬝ᵥ vv b) := by
    calc a * (vv a ⬝ᵥ vv b) = (a • vv a) ⬝ᵥ vv b := by rw [smul_dotProduct, smul_eq_mul]
      _ = (M3 *ᵥ vv a) ⬝ᵥ vv b := by rw [M3_mulVec_vv ha]
      _ = vv a ⬝ᵥ (M3ᵀ *ᵥ vv b) := mulVec_dotProduct_eq M3 (vv a) (vv b)
      _ = vv a ⬝ᵥ (M3 *ᵥ vv b) := by rw [M3_transpose]
      _ = vv a ⬝ᵥ (b • vv b) := by rw [M3_mulVec_vv hb]
      _ = b * (vv a ⬝ᵥ vv b) := by rw [dotProduct_smul, smul_eq_mul]
  have h2 : (a - b) * (vv a ⬝ᵥ vv b) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

/-- Quadratic form value `x(r, v)` at root `r`. -/
def xForm (r : ℝ) (v : Idx → ℝ) : ℝ :=
  ∑ i : Fin 7, (if i < 4 then (1 : ℝ) else r) * (vv r ⬝ᵥ fun a => v (a, i)) ^ 2

/-- Lagrange projector `P3(a, b, c) = ((a-b)(a-c))⁻¹ (M - b I)(M - c I)`. -/
noncomputable def P3mat (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((a - b) * (a - c))⁻¹ • ((M3 - b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
    (M3 - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)))

lemma P3mat_eq_rankOne {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ^ 3 + a ^ 2 - 2 * a - 1 = 0)
    (hb : b ^ 3 + b ^ 2 - 2 * b - 1 = 0)
    (hc : c ^ 3 + c ^ 2 - 2 * c - 1 = 0) :
    P3mat a b c = (sqNorm (vv a))⁻¹ • Matrix.vecMulVec (vv a) (vv a) := by
  let Q := (sqNorm (vv a))⁻¹ • Matrix.vecMulVec (vv a) (vv a)
  have hna : sqNorm (vv a) ≠ 0 := by
    have : 0 < sqNorm (vv a) := by
      simp only [sqNorm, Fin.sum_univ_three, vv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      positivity
    exact this.ne'
  have hnb : sqNorm (vv b) ≠ 0 := by
    have : 0 < sqNorm (vv b) := by
      simp only [sqNorm, Fin.sum_univ_three, vv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      positivity
    exact this.ne'
  have hnc : sqNorm (vv c) ≠ 0 := by
    have : 0 < sqNorm (vv c) := by
      simp only [sqNorm, Fin.sum_univ_three, vv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      positivity
    exact this.ne'
  have hactP : ∀ r : ℝ, r ^ 3 + r ^ 2 - 2 * r - 1 = 0 →
      P3mat a b c *ᵥ vv r = (((a - b) * (a - c))⁻¹ * ((r - b) * (r - c))) • vv r := by
    intro r hr
    simp only [P3mat, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, M3_mulVec_vv hr, ← sub_smul, Matrix.mulVec_smul, smul_smul]
    congr 1; ring
  have hPa : P3mat a b c *ᵥ vv a = vv a := by
    rw [hactP a ha]
    have hne : (a - b) * (a - c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hca.symm)
    rw [inv_mul_cancel₀ hne, one_smul]
  have hPb : P3mat a b c *ᵥ vv b = 0 := by rw [hactP b hb]; simp
  have hPc : P3mat a b c *ᵥ vv c = 0 := by rw [hactP c hc]; simp
  have hactQ : ∀ w : Fin 3 → ℝ, Q *ᵥ w = ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ w)) • vv a := by
    intro w
    ext i
    simp only [Q, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.vecMulVec_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hQa : Q *ᵥ vv a = vv a := by
    rw [hactQ, ← sqNorm_eq_dotProduct, inv_mul_cancel₀ hna, one_smul]
  have hQb : Q *ᵥ vv b = 0 := by rw [hactQ, vv_orth hab ha hb]; simp
  have hQc : Q *ᵥ vv c = 0 := by rw [hactQ, vv_orth hca.symm ha hc]; simp
  -- Every vector in ℝ³ is a linear combination of the orthogonal nonzero vectors vv a, vv b, vv c
  have hspan : ∀ w : Fin 3 → ℝ, ∃ t1 t2 t3 : ℝ, w = t1 • vv a + t2 • vv b + t3 • vv c := by
    intro w
    let t1 := (vv a ⬝ᵥ w) / sqNorm (vv a)
    let t2 := (vv b ⬝ᵥ w) / sqNorm (vv b)
    let t3 := (vv c ⬝ᵥ w) / sqNorm (vv c)
    refine ⟨t1, t2, t3, ?_⟩
    -- Prove equality using the 3x3 matrix V with rows vv a, vv b, vv c having orthogonal rows
    let d := w - (t1 • vv a + t2 • vv b + t3 • vv c)
    have hda : vv a ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← sqNorm_eq_dotProduct, vv_orth hab ha hb, vv_orth hca.symm ha hc, t1]
      field_simp [hna]; ring
    have hdb : vv b ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← sqNorm_eq_dotProduct, vv_orth hab.symm hb ha, vv_orth hbc hb hc, t2]
      field_simp [hnb]; ring
    have hdc : vv c ⬝ᵥ d = 0 := by
      simp only [d, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← sqNorm_eq_dotProduct, vv_orth hca hc ha, vv_orth hbc.symm hc hb, t3]
      field_simp [hnc]; ring
    -- Vandermonde-like determinant: if d is orthogonal to vv a, vv b, vv c, then d = 0
    have hd0 : d = 0 := by
      have e1 : d 0 + a * d 1 + (a ^ 2 - 1) * d 2 = 0 := by
        simpa [vv, dotProduct, Fin.sum_univ_three] using hda
      have e2 : d 0 + b * d 1 + (b ^ 2 - 1) * d 2 = 0 := by
        simpa [vv, dotProduct, Fin.sum_univ_three] using hdb
      have e3 : d 0 + c * d 1 + (c ^ 2 - 1) * d 2 = 0 := by
        simpa [vv, dotProduct, Fin.sum_univ_three] using hdc
      have q1 : (a - b) * (d 1 + (a + b) * d 2) = 0 := by linear_combination e1 - e2
      have q2 : (a - c) * (d 1 + (a + c) * d 2) = 0 := by linear_combination e1 - e3
      have r1 : d 1 + (a + b) * d 2 = 0 := (mul_eq_zero.mp q1).resolve_left (sub_ne_zero.mpr hab)
      have r2 : d 1 + (a + c) * d 2 = 0 := (mul_eq_zero.mp q2).resolve_left (sub_ne_zero.mpr hca.symm)
      have q3 : (b - c) * d 2 = 0 := by linear_combination r1 - r2
      have hd2 : d 2 = 0 := (mul_eq_zero.mp q3).resolve_left (sub_ne_zero.mpr hbc)
      have hd1 : d 1 = 0 := by linear_combination r1 - (a + b) * hd2
      have hd0' : d 0 = 0 := by linear_combination e1 - a * hd1 - (a ^ 2 - 1) * hd2
      ext i; fin_cases i <;> assumption
    exact sub_eq_zero.mp hd0
  have hmulEq : ∀ w : Fin 3 → ℝ, P3mat a b c *ᵥ w = Q *ᵥ w := by
    intro w
    obtain ⟨t1, t2, t3, rfl⟩ := hspan w
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hPa, hPb, hPc, hQa, hQb, hQc]
  ext i j
  have h := congrFun (hmulEq (Pi.single j 1)) i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at h
  exact h

noncomputable def Pbig (a b c : ℝ) : Matrix Idx Idx ℝ :=
  Matrix.blockDiagonal (fun _ : Fin 7 => P3mat a b c)

lemma Pbig_commute {a b c : ℝ} {g : Matrix Idx Idx ℝ} (hT : Tmat * g = g * Tmat) :
    Pbig a b c * g = g * Pbig a b c := by
  have hsub : ∀ s : ℝ, Tmat - s • (1 : Matrix Idx Idx ℝ) =
      Matrix.blockDiagonal (fun _ : Fin 7 => M3 - s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro s
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Tmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.blockDiagonal_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hpoly : Pbig a b c = ((a - b) * (a - c))⁻¹ •
      ((Tmat - b • (1 : Matrix Idx Idx ℝ)) * (Tmat - c • (1 : Matrix Idx Idx ℝ))) := by
    rw [hsub b, hsub c, ← Matrix.blockDiagonal_mul]
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [Pbig, P3mat, Matrix.smul_apply, Matrix.blockDiagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hpoly, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  have h1 : (Tmat - b • (1 : Matrix Idx Idx ℝ)) * g = g * (Tmat - b • (1 : Matrix Idx Idx ℝ)) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hT]
  have h2 : (Tmat - c • (1 : Matrix Idx Idx ℝ)) * g = g * (Tmat - c • (1 : Matrix Idx Idx ℝ)) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hT]
  calc (Tmat - b • 1) * (Tmat - c • 1) * g
      = (Tmat - b • 1) * ((Tmat - c • 1) * g) := by rw [Matrix.mul_assoc]
    _ = (Tmat - b • 1) * (g * (Tmat - c • 1)) := by rw [h2]
    _ = ((Tmat - b • 1) * g) * (Tmat - c • 1) := by rw [← Matrix.mul_assoc]
    _ = (g * (Tmat - b • 1)) * (Tmat - c • 1) := by rw [h1]
    _ = g * ((Tmat - b • 1) * (Tmat - c • 1)) := by rw [Matrix.mul_assoc]

lemma xForm_eq_quad {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ^ 3 + a ^ 2 - 2 * a - 1 = 0)
    (hb : b ^ 3 + b ^ 2 - 2 * b - 1 = 0)
    (hc : c ^ 3 + c ^ 2 - 2 * c - 1 = 0)
    (v : Idx → ℝ) :
    sqNorm (vv a) * ((Pbig a b c *ᵥ v) ⬝ᵥ (Jmat *ᵥ (Pbig a b c *ᵥ v))) = xForm a v := by
  have hP3 := P3mat_eq_rankOne hab hbc hca ha hb hc
  have hna : sqNorm (vv a) ≠ 0 := by
    have : 0 < sqNorm (vv a) := by
      simp only [sqNorm, Fin.sum_univ_three, vv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      positivity
    exact this.ne'
  have hPv : ∀ (x : Fin 3) (i : Fin 7),
      (Pbig a b c *ᵥ v) (x, i) =
        ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun y => v (y, i))) * vv a x := by
    intro x i
    simp only [Pbig, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, hP3, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      calc ∑ y : Fin 3, ((sqNorm (vv a))⁻¹ * (vv a x * vv a y)) * v (y, i)
          = ((sqNorm (vv a))⁻¹ * (∑ y : Fin 3, vv a y * v (y, i))) * vv a x := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = _ := rfl
    · intro j _ hji; simp [hji.symm]
    · simp
  have hJPv : ∀ (x : Fin 3) (i : Fin 7),
      (Jmat *ᵥ (Pbig a b c *ᵥ v)) (x, i) =
        (if i < 4 then (1 : ℝ) else a) *
          ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun y => v (y, i))) * vv a x := by
    intro x i
    simp only [Jmat, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
      by_cases hi : i < 4
      · simp only [hi, ite_true, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
        exact hPv x i
      · simp only [hi, ite_false]
        have hMv := congrFun (M3_mulVec_vv ha) x
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hMv
        calc ∑ y : Fin 3, M3 x y * (Pbig a b c *ᵥ v) (y, i)
            = ∑ y : Fin 3, M3 x y * (((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun z => v (z, i))) * vv a y) :=
              Finset.sum_congr rfl fun y _ => by rw [hPv y i]
          _ = ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun z => v (z, i))) * ∑ y : Fin 3, M3 x y * vv a y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun z => v (z, i))) * (a * vv a x) := by rw [hMv]
          _ = a * ((sqNorm (vv a))⁻¹ * (vv a ⬝ᵥ fun z => v (z, i))) * vv a x := by ring
    · intro j _ hji; simp [hji.symm]
    · simp
  unfold xForm
  rw [dotProduct, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hPv, hJPv]
  set c_i := vv a ⬝ᵥ fun y => v (y, i)
  set w_i := if i < 4 then (1 : ℝ) else a
  have hsum : ∑ x : Fin 3,
      ((sqNorm (vv a))⁻¹ * c_i * vv a x) * (w_i * ((sqNorm (vv a))⁻¹ * c_i) * vv a x) =
      w_i * ((sqNorm (vv a))⁻¹ * c_i) ^ 2 * sqNorm (vv a) := by
    unfold sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  field_simp [hna]

lemma xForm_invariant {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ^ 3 + a ^ 2 - 2 * a - 1 = 0)
    (hb : b ^ 3 + b ^ 2 - 2 * b - 1 = 0)
    (hc : c ^ 3 + c ^ 2 - 2 * c - 1 = 0)
    {g : Matrix Idx Idx ℝ} (hT : Tmat * g = g * Tmat) (hJ : gᵀ * Jmat * g = Jmat)
    (v : Idx → ℝ) :
    xForm a (g *ᵥ v) = xForm a v := by
  rw [← xForm_eq_quad hab hbc hca ha hb hc, ← xForm_eq_quad hab hbc hca ha hb hc]
  congr 1
  have hcomm := Pbig_commute (a := a) (b := b) (c := c) hT
  have hPgv : Pbig a b c *ᵥ (g *ᵥ v) = g *ᵥ (Pbig a b c *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
  rw [hPgv]
  set u := Pbig a b c *ᵥ v
  calc (g *ᵥ u) ⬝ᵥ (Jmat *ᵥ (g *ᵥ u))
      = u ⬝ᵥ (gᵀ *ᵥ (Jmat *ᵥ (g *ᵥ u))) := mulVec_dotProduct_eq g u (Jmat *ᵥ (g *ᵥ u))
    _ = u ⬝ᵥ ((gᵀ * Jmat * g) *ᵥ u) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = u ⬝ᵥ (Jmat *ᵥ u) := by rw [hJ]

/-- Uniform lower bound: for any `g` preserving `Tmat` and `Jmat` and any nonzero `v : Idx → ℤ`,
    `sqNorm (g *ᵥ v) ≥ 1 / 28`. -/
lemma uniform_shortest_vector {g : Matrix Idx Idx ℝ}
    (hT : Tmat * g = g * Tmat) (hJ : gᵀ * Jmat * g = Jmat)
    (v : Idx → ℤ) (hv : v ≠ 0) :
    (1 / 28 : ℝ) ≤ sqNorm (g *ᵥ fun idx => (v idx : ℝ)) := by
  obtain ⟨r, ⟨hr0a, hr0b⟩, ⟨hr1a, hr1b⟩, ⟨hr2a, hr2b⟩, hroot⟩ := cubic_roots
  have h01 : r 0 ≠ r 1 := by linarith
  have h12 : r 1 ≠ r 2 := by linarith
  have h20 : r 2 ≠ r 0 := by linarith
  obtain ⟨hs, he2, he3⟩ := cubic_vieta h01 h12 h20 (hroot 0) (hroot 1) (hroot 2)
  let vR : Idx → ℝ := fun idx => (v idx : ℝ)
  -- Express xForm (r k) vR as cEval (r k) ξ for a single cubic integer ξ
  let linZ : Fin 7 → ℤ × ℤ × ℤ := fun i => (v (0, i) - v (2, i), v (1, i), v (2, i))
  have hlin : ∀ (k : Fin 3) (i : Fin 7),
      (vv (r k) ⬝ᵥ fun a => vR (a, i)) = cEval (r k) (linZ i) := by
    intro k i
    simp only [vv, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, vR, cEval, linZ, Int.cast_sub]
    ring
  let termZ : Fin 7 → ℤ × ℤ × ℤ := fun i =>
    let sq := cMul (linZ i) (linZ i)
    if i < 4 then sq else cMul (0, 1, 0) sq
  let ξ : ℤ × ℤ × ℤ :=
    (∑ i : Fin 7, (termZ i).1, ∑ i : Fin 7, (termZ i).2.1, ∑ i : Fin 7, (termZ i).2.2)
  have hx_eq : ∀ k : Fin 3, xForm (r k) vR = cEval (r k) ξ := by
    intro k
    have hsum_eval : cEval (r k) ξ = ∑ i : Fin 7, cEval (r k) (termZ i) := by
      simp only [cEval, ξ, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [hsum_eval]
    unfold xForm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin k i]
    dsimp only [termZ]
    split_ifs
    · rw [cEval_mul (hroot k), one_mul, sq]
    · rw [cEval_mul (hroot k), cEval_mul (hroot k), sq]
      simp [cEval]
  -- Show xForm (r 0) vR > 0
  have hx0_pos : 0 < xForm (r 0) vR := by
    obtain ⟨⟨a0, i0⟩, hv0⟩ : ∃ idx, v idx ≠ 0 := by
      by_contra h; push_neg at h; exact hv (funext h)
    have hli0_ne : linZ i0 ≠ (0, 0, 0) := by
      intro h0
      have h1 : v (0, i0) - v (2, i0) = 0 := congrArg Prod.fst h0
      have h2 : v (1, i0) = 0 := congrArg (fun p => p.2.1) h0
      have h3 : v (2, i0) = 0 := congrArg (fun p => p.2.2) h0
      match a0 with
      | 0 => omega
      | 1 => omega
      | 2 => omega
    have hval_ne : cEval (r 0) (linZ i0) ≠ 0 := by
      intro h0
      have hnorm : (cubicNorm (linZ i0).1 (linZ i0).2.1 (linZ i0).2.2 : ℝ) = 0 := by
        rw [← cubicNorm_eq_prod hs he2 he3]
        change cEval (r 0) (linZ i0) * cEval (r 1) (linZ i0) * cEval (r 2) (linZ i0) = 0
        rw [h0, zero_mul, zero_mul]
      have hnormZ : cubicNorm (linZ i0).1 (linZ i0).2.1 (linZ i0).2.2 = 0 := by
        exact_mod_cast hnorm
      obtain ⟨h1, h2, h3⟩ := (cubicNorm_eq_zero_iff _ _ _).mp hnormZ
      exact hli0_ne (Prod.ext h1 (Prod.ext h2 h3))
    unfold xForm
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · split_ifs
      · positivity
      · exact mul_nonneg (by linarith) (sq_nonneg _)
    · rw [hlin 0 i0]
      have hsq_pos : 0 < (cEval (r 0) (linZ i0)) ^ 2 := sq_pos_of_ne_zero hval_ne
      split_ifs
      · linarith
      · exact mul_pos (by linarith) hsq_pos
  -- Hence ξ ≠ (0, 0, 0), so |cubicNorm ξ| ≥ 1
  have hξ_ne : ξ ≠ (0, 0, 0) := by
    intro h0
    have : xForm (r 0) vR = 0 := by rw [hx_eq 0, h0]; simp [cEval]
    linarith
  have hnorm_ne : cubicNorm ξ.1 ξ.2.1 ξ.2.2 ≠ 0 := by
    intro h0
    obtain ⟨h1, h2, h3⟩ := (cubicNorm_eq_zero_iff _ _ _).mp h0
    exact hξ_ne (Prod.ext h1 (Prod.ext h2 h3))
  have hprod_ge : (1 : ℝ) ≤ |xForm (r 0) vR * xForm (r 1) vR * xForm (r 2) vR| := by
    rw [hx_eq 0, hx_eq 1, hx_eq 2]
    have hprod := cubicNorm_eq_prod hs he2 he3 ξ.1 ξ.2.1 ξ.2.2
    change (1 : ℝ) ≤ |cEval (r 0) ξ * cEval (r 1) ξ * cEval (r 2) ξ|
    rw [show cEval (r 0) ξ * cEval (r 1) ξ * cEval (r 2) ξ = (cubicNorm ξ.1 ξ.2.1 ξ.2.2 : ℝ) from hprod]
    have habs : (1 : ℤ) ≤ |cubicNorm ξ.1 ξ.2.1 ξ.2.2| := Int.one_le_abs hnorm_ne
    exact_mod_cast habs
  -- Invariance of xForm under g
  have hinv0 : xForm (r 0) (g *ᵥ vR) = xForm (r 0) vR :=
    xForm_invariant h01 h12 h20 (hroot 0) (hroot 1) (hroot 2) hT hJ vR
  have hinv1 : xForm (r 1) (g *ᵥ vR) = xForm (r 1) vR :=
    xForm_invariant h12 h20 h01 (hroot 1) (hroot 2) (hroot 0) hT hJ vR
  have hinv2 : xForm (r 2) (g *ᵥ vR) = xForm (r 2) vR :=
    xForm_invariant h20 h01 h12 (hroot 2) (hroot 0) (hroot 1) hT hJ vR
  -- Upper bound |xForm (r k) u| ≤ 28 * sqNorm u
  have hup : ∀ (k : Fin 3) (u : Idx → ℝ), |xForm (r k) u| ≤ 28 * sqNorm u := by
    intro k u
    have hrk_abs : |r k| ≤ 2 := by
      match k with
      | 0 => exact abs_le.mpr ⟨by linarith, by linarith⟩
      | 1 => exact abs_le.mpr ⟨by linarith, by linarith⟩
      | 2 => exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hvv_le : sqNorm (vv (r k)) ≤ 14 := by
      simp only [sqNorm, Fin.sum_univ_three, vv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      have hsq : (r k) ^ 2 ≤ 4 := by nlinarith [sq_abs (r k), abs_nonneg (r k)]
      nlinarith [sq_nonneg (r k)]
    unfold xForm
    calc |∑ i : Fin 7, (if i < 4 then (1 : ℝ) else r k) * (vv (r k) ⬝ᵥ fun a => u (a, i)) ^ 2|
        ≤ ∑ i : Fin 7, |(if i < 4 then (1 : ℝ) else r k) * (vv (r k) ⬝ᵥ fun a => u (a, i)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 7, 28 * sqNorm (fun a : Fin 3 => u (a, i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg (vv (r k) ⬝ᵥ fun a => u (a, i)))]
          have hw : |(if i < 4 then (1 : ℝ) else r k)| ≤ 2 := by
            split_ifs
            · norm_num
            · exact hrk_abs
          have hcs : (vv (r k) ⬝ᵥ fun a => u (a, i)) ^ 2 ≤
              14 * sqNorm (fun a : Fin 3 => u (a, i)) :=
            le_trans (dotProduct_sq_le _ _)
              (mul_le_mul_of_nonneg_right hvv_le (sqNorm_nonneg _))
          calc |(if i < 4 then (1 : ℝ) else r k)| * (vv (r k) ⬝ᵥ fun a => u (a, i)) ^ 2
              ≤ 2 * (14 * sqNorm (fun a : Fin 3 => u (a, i))) :=
                mul_le_mul hw hcs (sq_nonneg _) (by norm_num)
            _ = 28 * sqNorm (fun a : Fin 3 => u (a, i)) := by ring
      _ = 28 * sqNorm u := by
          rw [← Finset.mul_sum]
          congr 1
          unfold sqNorm
          rw [Fintype.sum_prod_type_right]
  have h1 : (1 : ℝ) ≤ (28 * sqNorm (g *ᵥ vR)) ^ 3 := by
    have hnn := sqNorm_nonneg (g *ᵥ vR)
    have hb0 := hup 0 (g *ᵥ vR)
    have hb1 := hup 1 (g *ᵥ vR)
    have hb2 := hup 2 (g *ᵥ vR)
    calc (1 : ℝ) ≤ |xForm (r 0) vR * xForm (r 1) vR * xForm (r 2) vR| := hprod_ge
      _ = |xForm (r 0) (g *ᵥ vR)| * |xForm (r 1) (g *ᵥ vR)| * |xForm (r 2) (g *ᵥ vR)| := by
          rw [← hinv0, ← hinv1, ← hinv2, abs_mul, abs_mul]
      _ ≤ (28 * sqNorm (g *ᵥ vR)) * (28 * sqNorm (g *ᵥ vR)) * (28 * sqNorm (g *ᵥ vR)) := by
          gcongr
      _ = (28 * sqNorm (g *ᵥ vR)) ^ 3 := by ring
  nlinarith [sqNorm_nonneg (g *ᵥ vR), sq_nonneg (28 * sqNorm (g *ᵥ vR) - 1)]

-- Part 5: Cayley transform and openness of the identity component `B` in `OO`

def OOset : Set (Matrix Idx Idx ℝ)ˣ :=
  {g | Tmat * g.val = g.val * Tmat ∧ g.val.transpose * Jmat * g.val = Jmat}

def OOsub : Subgroup (Matrix Idx Idx ℝ)ˣ where
  carrier := OOset
  one_mem' := by simp [OOset]
  mul_mem' := by
    intro a b ⟨hTa, hJa⟩ ⟨hTb, hJb⟩
    refine ⟨?_, ?_⟩
    · change Tmat * (a.val * b.val) = a.val * b.val * Tmat
      rw [← Matrix.mul_assoc, hTa, Matrix.mul_assoc, hTb, Matrix.mul_assoc]
    · change (a.val * b.val)ᵀ * Jmat * (a.val * b.val) = Jmat
      rw [Matrix.transpose_mul]
      calc b.valᵀ * a.valᵀ * Jmat * (a.val * b.val)
          = b.valᵀ * (a.valᵀ * Jmat * a.val) * b.val := by simp only [Matrix.mul_assoc]
        _ = b.valᵀ * Jmat * b.val := by rw [hJa]
        _ = Jmat := hJb
  inv_mem' := by
    intro a ⟨hTa, hJa⟩
    refine ⟨?_, ?_⟩
    · change Tmat * a.inv = a.inv * Tmat
      calc Tmat * a.inv = a.inv * a.val * Tmat * a.inv := by rw [a.inv_val, Matrix.one_mul]
        _ = a.inv * (a.val * Tmat) * a.inv := by simp only [Matrix.mul_assoc]
        _ = a.inv * (Tmat * a.val) * a.inv := by rw [hTa]
        _ = a.inv * Tmat * (a.val * a.inv) := by simp only [Matrix.mul_assoc]
        _ = a.inv * Tmat := by rw [a.val_inv, Matrix.mul_one]
    · change a.invᵀ * Jmat * a.inv = Jmat
      calc a.invᵀ * Jmat * a.inv
          = a.invᵀ * (a.valᵀ * Jmat * a.val) * a.inv := by rw [hJa]
        _ = (a.val * a.inv)ᵀ * Jmat * (a.val * a.inv) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Jmat := by rw [a.val_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

abbrev Bsub : Subgroup (Matrix Idx Idx ℝ)ˣ :=
  Subgroup.closure (connectedComponentIn OOset 1)

lemma Bsub_le_OOsub : Bsub ≤ OOsub :=
  (Subgroup.closure_le OOsub).mpr (connectedComponentIn_subset OOset 1)

lemma OOsub_isClosed : IsClosed (OOsub : Set (Matrix Idx Idx ℝ)ˣ) := by
  have h1 : IsClosed {g : (Matrix Idx Idx ℝ)ˣ | Tmat * g.val = g.val * Tmat} :=
    isClosed_eq (continuous_const.mul Units.continuous_val) (Units.continuous_val.mul continuous_const)
  have h2 : IsClosed {g : (Matrix Idx Idx ℝ)ˣ | g.valᵀ * Jmat * g.val = Jmat} :=
    isClosed_eq
      (((Units.continuous_val.matrix_transpose).mul continuous_const).mul Units.continuous_val)
      continuous_const
  exact h1.inter h2

def sqNormMat (A : Matrix Idx Idx ℝ) : ℝ := ∑ i : Idx, ∑ j : Idx, (A i j) ^ 2

lemma sqNormMat_continuous : Continuous sqNormMat := by
  unfold sqNormMat
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp (continuous_apply i)).pow 2

lemma det_one_sub_ne_zero_of_sqNormMat_lt_one {Y : Matrix Idx Idx ℝ} (hY : sqNormMat Y < 1) :
    (1 - Y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hveq : Y *ᵥ v = v := by
    have : v - Y *ᵥ v = 0 := by simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv0
    exact (sub_eq_zero.mp this).symm
  have hsq : sqNorm (Y *ᵥ v) ≤ sqNormMat Y * sqNorm v := by
    unfold sqNorm sqNormMat
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, sqNorm] using dotProduct_sq_le (Y i) v
  rw [hveq] at hsq
  have hvpos : 0 < sqNorm v := sqNorm_pos_of_ne_zero hvne
  nlinarith

lemma sqNormMat_smul (t : ℝ) (X : Matrix Idx Idx ℝ) :
    sqNormMat (t • X) = t ^ 2 * sqNormMat X := by
  unfold sqNormMat
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma continuous_adjugate : Continuous (Matrix.adjugate : Matrix Idx Idx ℝ → Matrix Idx Idx ℝ) := by
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  have hupd : Continuous (fun A : Matrix Idx Idx ℝ => A.updateRow j (Pi.single i 1)) := by
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply b).comp (continuous_apply a)
  exact Continuous.matrix_det hupd

lemma inv_eq_det_inv_smul_adjugate {A : Matrix Idx Idx ℝ} (_hA : A.det ≠ 0) :
    A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- Cayley transform shows `Bsub` is an open (and closed) subgroup of `OOsub`. -/
lemma Bsub_isOpen_in_OOsub : IsOpen ((Bsub.comap OOsub.subtype : Subgroup OOsub) : Set OOsub) := by
  let B_OO : Subgroup OOsub := Bsub.comap OOsub.subtype
  apply Subgroup.isOpen_of_mem_nhds B_OO (g := 1)
  let V : Set OOsub :=
    {g | (1 + g.val.val).det ≠ 0 ∧
      sqNormMat ((g.val.val - 1) * ((1 + g.val.val).det⁻¹ • (1 + g.val.val).adjugate)) < 1}
  have hV_open : IsOpen V := by
    have hc1 : Continuous (fun g : OOsub => 1 + g.val.val) :=
      continuous_const.add (Units.continuous_val.comp continuous_subtype_val)
    have hdet_open : IsOpen {g : OOsub | (1 + g.val.val).det ≠ 0} :=
      isOpen_ne.preimage (Continuous.matrix_det hc1)
    have hcX : ContinuousOn
        (fun g : OOsub => sqNormMat
          ((g.val.val - 1) * ((1 + g.val.val).det⁻¹ • (1 + g.val.val).adjugate)))
        {g : OOsub | (1 + g.val.val).det ≠ 0} := by
      refine sqNormMat_continuous.comp_continuousOn ?_
      refine ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).continuousOn.mul
        (((Continuous.matrix_det hc1).continuousOn.inv₀ fun g hg => hg).smul
          (continuous_adjugate.comp hc1).continuousOn)
    have hlt_open : IsOpen ({g : OOsub | (1 + g.val.val).det ≠ 0} ∩
        (fun g : OOsub => sqNormMat
          ((g.val.val - 1) * ((1 + g.val.val).det⁻¹ • (1 + g.val.val).adjugate))) ⁻¹'
          Set.Iio 1) :=
      hcX.isOpen_inter_preimage hdet_open isOpen_Iio
    exact hlt_open
  have h1V : (1 : OOsub) ∈ V := by
    have h11 : (1 : Matrix Idx Idx ℝ) + 1 = (2 : ℝ) • (1 : Matrix Idx Idx ℝ) := by
      ext i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    refine ⟨?_, ?_⟩
    · change ((1 : Matrix Idx Idx ℝ) + 1).det ≠ 0
      rw [h11, Matrix.det_smul, Matrix.det_one, mul_one]
      positivity
    · change sqNormMat (((1 : Matrix Idx Idx ℝ) - 1) * _) < 1
      simp [sqNormMat]
  refine Filter.mem_of_superset (hV_open.mem_nhds h1V) ?_
  intro g ⟨hdet, hXlt⟩
  change g.val ∈ Bsub
  apply Subgroup.subset_closure
  -- Construct continuous path in OOset from 1 to g.val via inverse Cayley transform
  let A1 : Matrix Idx Idx ℝ := 1 + g.val.val
  have hA1_inv : A1 * (A1.det⁻¹ • A1.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hinv_A1 : (A1.det⁻¹ • A1.adjugate) * A1 = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  let A1inv : Matrix Idx Idx ℝ := A1.det⁻¹ • A1.adjugate
  let X : Matrix Idx Idx ℝ := (g.val.val - 1) * A1inv
  have hTg : Tmat * g.val.val = g.val.val * Tmat := g.property.1
  have hJg : g.val.valᵀ * Jmat * g.val.val = Jmat := g.property.2
  have hTA1 : Tmat * A1 = A1 * Tmat := by
    simp [A1, Matrix.mul_add, Matrix.add_mul, hTg]
  have hTA1inv : Tmat * A1inv = A1inv * Tmat := by
    calc Tmat * A1inv = A1inv * A1 * Tmat * A1inv := by rw [hinv_A1, Matrix.one_mul]
      _ = A1inv * (A1 * Tmat) * A1inv := by simp only [Matrix.mul_assoc]
      _ = A1inv * (Tmat * A1) * A1inv := by rw [hTA1]
      _ = A1inv * Tmat * (A1 * A1inv) := by simp only [Matrix.mul_assoc]
      _ = A1inv * Tmat := by rw [hA1_inv, Matrix.mul_one]
  have hTX : Tmat * X = X * Tmat := by
    calc Tmat * X = (Tmat * (g.val.val - 1)) * A1inv := by simp [X, Matrix.mul_assoc]
      _ = ((g.val.val - 1) * Tmat) * A1inv := by simp [Matrix.mul_sub, Matrix.sub_mul, hTg]
      _ = (g.val.val - 1) * (Tmat * A1inv) := by rw [Matrix.mul_assoc]
      _ = (g.val.val - 1) * (A1inv * Tmat) := by rw [hTA1inv]
      _ = X * Tmat := by simp [X, Matrix.mul_assoc]
  have hJX : Xᵀ * Jmat + Jmat * X = 0 := by
    have hmid : (g.val.val - 1)ᵀ * Jmat * A1 + A1ᵀ * Jmat * (g.val.val - 1) = 0 := by
      simp only [A1, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hJg]
      abel
    calc Xᵀ * Jmat + Jmat * X
        = A1invᵀ * ((g.val.val - 1)ᵀ * Jmat * A1 + A1ᵀ * Jmat * (g.val.val - 1)) * A1inv := by
          simp only [X, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          have h1 : A1invᵀ * (A1ᵀ * (Jmat * ((g.val.val - 1) * A1inv))) =
              Jmat * ((g.val.val - 1) * A1inv) := by
            rw [← Matrix.mul_assoc A1invᵀ A1ᵀ, ← Matrix.transpose_mul, hA1_inv,
              Matrix.transpose_one, Matrix.one_mul]
          have h2 : A1invᵀ * ((g.val.val - 1)ᵀ * (Jmat * (A1 * A1inv))) =
              A1invᵀ * ((g.val.val - 1)ᵀ * Jmat) := by
            rw [hA1_inv, Matrix.mul_one]
          rw [h1, h2]
      _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
  -- Define path γ(t) = (1 + t X)(1 - t X)⁻¹ for t ∈ [0, 1]
  have hdet_sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t • X).det ≠ 0 := by
    intro t ⟨ht0, ht1⟩
    apply det_one_sub_ne_zero_of_sqNormMat_lt_one
    rw [sqNormMat_smul]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hXnn : 0 ≤ sqNormMat X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hdet_add : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0 := by
    intro t ⟨ht0, ht1⟩
    have : 1 + t • X = 1 - (-t) • X := by simp [sub_eq_add_neg]
    rw [this]
    apply det_one_sub_ne_zero_of_sqNormMat_lt_one
    rw [sqNormMat_smul]
    have ht2 : (-t) ^ 2 ≤ 1 := by nlinarith
    have hXnn : 0 ≤ sqNormMat X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  let invF : Matrix Idx Idx ℝ → Matrix Idx Idx ℝ := fun M => M.det⁻¹ • M.adjugate
  let fval : ℝ → Matrix Idx Idx ℝ := fun t => (1 + t • X) * invF (1 - t • X)
  let finv : ℝ → Matrix Idx Idx ℝ := fun t => (1 - t • X) * invF (1 + t • X)
  have hf_mul_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, fval t * finv t = 1 := by
    intro t ht
    have hsub := hdet_sub t ht
    have hadd := hdet_add t ht
    have h1 : (1 - t • X) * invF (1 - t • X) = 1 := by
      simp [invF, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hsub]
    have h2 : invF (1 - t • X) * (1 - t • X) = 1 := by
      simp [invF, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hsub]
    have h3 : (1 + t • X) * invF (1 + t • X) = 1 := by
      simp [invF, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hadd]
    calc fval t * finv t
        = (1 + t • X) * (invF (1 - t • X) * (1 - t • X)) * invF (1 + t • X) := by
            simp only [fval, finv, Matrix.mul_assoc]
      _ = (1 + t • X) * invF (1 + t • X) := by rw [h2, Matrix.mul_one]
      _ = 1 := h3
  have hinv_mul_f : ∀ t ∈ Set.Icc (0 : ℝ) 1, finv t * fval t = 1 := by
    intro t ht
    have hsub := hdet_sub t ht
    have hadd := hdet_add t ht
    have h2 : invF (1 + t • X) * (1 + t • X) = 1 := by
      simp [invF, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hadd]
    have h3 : (1 - t • X) * invF (1 - t • X) = 1 := by
      simp [invF, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hsub]
    calc finv t * fval t
        = (1 - t • X) * (invF (1 + t • X) * (1 + t • X)) * invF (1 - t • X) := by
            simp only [fval, finv, Matrix.mul_assoc]
      _ = (1 - t • X) * invF (1 - t • X) := by rw [h2, Matrix.mul_one]
      _ = 1 := h3
  let γ : Set.Icc (0 : ℝ) 1 → (Matrix Idx Idx ℝ)ˣ := fun t =>
    ⟨fval t.1, finv t.1, hf_mul_inv t.1 t.2, hinv_mul_f t.1 t.2⟩
  have hγ_cont : Continuous γ := by
    rw [(Units.isInducing_embedProduct (M := Matrix Idx Idx ℝ)).continuous_iff]
    refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
    · change Continuous fun t : Set.Icc (0 : ℝ) 1 =>
        (1 + t.1 • X) * ((1 - t.1 • X).det⁻¹ • (1 - t.1 • X).adjugate)
      have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => 1 + t.1 • X) :=
        continuous_const.add (continuous_subtype_val.smul continuous_const)
      have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => 1 - t.1 • X) :=
        continuous_const.sub (continuous_subtype_val.smul continuous_const)
      refine h1.mul (((Continuous.matrix_det h2).inv₀ fun t => hdet_sub t.1 t.2).smul
        (continuous_adjugate.comp h2))
    · change Continuous fun t : Set.Icc (0 : ℝ) 1 =>
        (1 - t.1 • X) * ((1 + t.1 • X).det⁻¹ • (1 + t.1 • X).adjugate)
      have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => 1 - t.1 • X) :=
        continuous_const.sub (continuous_subtype_val.smul continuous_const)
      have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => 1 + t.1 • X) :=
        continuous_const.add (continuous_subtype_val.smul continuous_const)
      refine h1.mul (((Continuous.matrix_det h2).inv₀ fun t => hdet_add t.1 t.2).smul
        (continuous_adjugate.comp h2))
  have hγ_mem : ∀ t : Set.Icc (0 : ℝ) 1, γ t ∈ OOset := by
    intro t
    have hsub := hdet_sub t.1 t.2
    have hBinv : (1 - t.1 • X) * invF (1 - t.1 • X) = 1 := by
      simp [invF, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hsub]
    have hinvB : invF (1 - t.1 • X) * (1 - t.1 • X) = 1 := by
      simp [invF, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hsub]
    refine ⟨?_, ?_⟩
    · change Tmat * ((1 + t.1 • X) * invF (1 - t.1 • X)) =
          ((1 + t.1 • X) * invF (1 - t.1 • X)) * Tmat
      have hT1 : Tmat * (1 + t.1 • X) = (1 + t.1 • X) * Tmat := by
        simp [Matrix.mul_add, Matrix.add_mul, hTX]
      have hT2 : Tmat * (1 - t.1 • X) = (1 - t.1 • X) * Tmat := by
        simp [Matrix.mul_sub, Matrix.sub_mul, hTX]
      have hT3 : Tmat * invF (1 - t.1 • X) = invF (1 - t.1 • X) * Tmat := by
        calc Tmat * invF (1 - t.1 • X)
            = invF (1 - t.1 • X) * (1 - t.1 • X) * Tmat * invF (1 - t.1 • X) := by
              rw [hinvB, Matrix.one_mul]
          _ = invF (1 - t.1 • X) * ((1 - t.1 • X) * Tmat) * invF (1 - t.1 • X) := by
              simp only [Matrix.mul_assoc]
          _ = invF (1 - t.1 • X) * (Tmat * (1 - t.1 • X)) * invF (1 - t.1 • X) := by rw [hT2]
          _ = invF (1 - t.1 • X) * Tmat * ((1 - t.1 • X) * invF (1 - t.1 • X)) := by
              simp only [Matrix.mul_assoc]
          _ = invF (1 - t.1 • X) * Tmat := by rw [hBinv, Matrix.mul_one]
      calc Tmat * ((1 + t.1 • X) * invF (1 - t.1 • X))
          = (Tmat * (1 + t.1 • X)) * invF (1 - t.1 • X) := by rw [Matrix.mul_assoc]
        _ = ((1 + t.1 • X) * Tmat) * invF (1 - t.1 • X) := by rw [hT1]
        _ = (1 + t.1 • X) * (Tmat * invF (1 - t.1 • X)) := by rw [Matrix.mul_assoc]
        _ = (1 + t.1 • X) * (invF (1 - t.1 • X) * Tmat) := by rw [hT3]
        _ = (1 + t.1 • X) * invF (1 - t.1 • X) * Tmat := by rw [Matrix.mul_assoc]
    · change ((1 + t.1 • X) * invF (1 - t.1 • X))ᵀ * Jmat *
          ((1 + t.1 • X) * invF (1 - t.1 • X)) = Jmat
      have hY : (t.1 • X)ᵀ * Jmat + Jmat * (t.1 • X) = 0 := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hJX, smul_zero]
      have hAB : (1 + t.1 • X)ᵀ * Jmat * (1 + t.1 • X) =
          (1 - t.1 • X)ᵀ * Jmat * (1 - t.1 • X) := by
        set Y := t.1 • X
        have hY' : Yᵀ * Jmat = -(Jmat * Y) := eq_neg_of_add_eq_zero_left hY
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hY']
        abel
      rw [Matrix.transpose_mul]
      calc (invF (1 - t.1 • X))ᵀ * (1 + t.1 • X)ᵀ * Jmat * ((1 + t.1 • X) * invF (1 - t.1 • X))
          = (invF (1 - t.1 • X))ᵀ * ((1 + t.1 • X)ᵀ * Jmat * (1 + t.1 • X)) *
              invF (1 - t.1 • X) := by simp only [Matrix.mul_assoc]
        _ = (invF (1 - t.1 • X))ᵀ * ((1 - t.1 • X)ᵀ * Jmat * (1 - t.1 • X)) *
              invF (1 - t.1 • X) := by rw [hAB]
        _ = ((1 - t.1 • X) * invF (1 - t.1 • X))ᵀ * Jmat *
              ((1 - t.1 • X) * invF (1 - t.1 • X)) := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Jmat := by rw [hBinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hγ0 : γ ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 := by
    apply Units.ext
    change fval 0 = 1
    simp [fval, invF, Matrix.det_one, Matrix.adjugate_one]
  have hγ1 : γ ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = g.val := by
    apply Units.ext
    change (1 + (1 : ℝ) • X) * invF (1 - (1 : ℝ) • X) = g.val.val
    rw [one_smul]
    have hsub := hdet_sub 1 ⟨zero_le_one, le_rfl⟩
    rw [one_smul] at hsub
    have hBinv : (1 - X) * invF (1 - X) = 1 := by
      simp [invF, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hsub]
    have h1X : 1 + X = g.val.val * (1 - X) := by
      have h1 : 1 + X = (2 • g.val.val) * A1inv := by
        calc 1 + X = A1 * A1inv + (g.val.val - 1) * A1inv := by rw [hA1_inv]
          _ = (A1 + (g.val.val - 1)) * A1inv := by rw [← Matrix.add_mul]
          _ = (2 • g.val.val) * A1inv := by
              congr 1; ext i j; simp [A1, two_smul]; ring
      have h2 : 1 - X = (2 • (1 : Matrix Idx Idx ℝ)) * A1inv := by
        calc 1 - X = A1 * A1inv - (g.val.val - 1) * A1inv := by rw [hA1_inv]
          _ = (A1 - (g.val.val - 1)) * A1inv := by rw [← Matrix.sub_mul]
          _ = (2 • (1 : Matrix Idx Idx ℝ)) * A1inv := by
              congr 1; ext i j; simp [A1, two_smul]; ring
      rw [h1, h2, ← Matrix.mul_assoc]
      congr 1
      simp [two_smul, Matrix.mul_add]
    rw [h1X, Matrix.mul_assoc, hBinv, Matrix.mul_one]
  have hconn : IsConnected (Set.range γ) :=
    isConnected_range hγ_cont
  have hsub_OO : Set.range γ ⊆ OOset := by
    rintro _ ⟨t, rfl⟩
    exact hγ_mem t
  have h1_mem : (1 : (Matrix Idx Idx ℝ)ˣ) ∈ Set.range γ := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, hγ0⟩
  have hg_mem : g.val ∈ Set.range γ := ⟨⟨1, ⟨zero_le_one, le_rfl⟩⟩, hγ1⟩
  exact hconn.isPreconnected.subset_connectedComponentIn h1_mem hsub_OO hg_mem

-- Part 6: Compactness of `B ⧸ D`

/-- Reindexing equivalence between `Idx` and `Fin 21`. -/
noncomputable def idxEquiv : Idx ≃ Fin 21 :=
  (Fintype.equivFin Idx).trans (finCongr (by decide))

lemma exists_bounded_integral_reduction :
    ∃ R : ℝ, 0 ≤ R ∧
    ∀ b : Bsub, ∃ γ : (Matrix Idx Idx ℤ)ˣ,
      |(b.val * Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom γ).val.det| = 1 ∧
      ∀ i j, |(b.val * Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom γ).val i j| ≤ R := by
  obtain ⟨R, hR0, hHKZ⟩ := exists_bounded_basis 21 1 (1 / 28) zero_lt_one (by norm_num)
  refine ⟨R, hR0, fun b => ?_⟩
  have hbOO : b.val ∈ OOsub := Bsub_le_OOsub b.property
  have hTb : Tmat * b.val.val = b.val.val * Tmat := hbOO.1
  have hJb : b.val.valᵀ * Jmat * b.val.val = Jmat := hbOO.2
  have hbdet_abs : |b.val.val.det| = 1 := by
    have h1 : b.val.val.det ^ 2 = 1 := by
      have := congrArg Matrix.det hJb
      simp only [Matrix.det_mul, Matrix.det_transpose, Jmat_det, mul_one] at this
      linarith [sq b.val.val.det]
    nlinarith [sq_abs b.val.val.det, abs_nonneg b.val.val.det]
  let e := idxEquiv
  let b21 : Matrix (Fin 21) (Fin 21) ℝ := b.val.val.reindex e e
  have hb21_det : b21.det = b.val.val.det := Matrix.det_reindex_self e b.val.val
  have hb21_ne : b21.det ≠ 0 := by
    rw [hb21_det]
    intro h0; rw [h0, abs_zero] at hbdet_abs; norm_num at hbdet_abs
  have hb21_le : |b21.det| ≤ 1 := by rw [hb21_det, hbdet_abs]
  have hb21_short : ∀ v : Fin 21 → ℤ, v ≠ 0 → (1 / 28 : ℝ) ≤ sqNorm (b21 *ᵥ fun i => (v i : ℝ)) := by
    intro v hv
    let vI : Idx → ℤ := fun idx => v (e idx)
    have hvIne : vI ≠ 0 := by
      intro h0
      apply hv
      funext k
      have := congrFun h0 (e.symm k)
      simpa [vI] using this
    have hsq_eq : sqNorm (b21 *ᵥ fun i => (v i : ℝ)) = sqNorm (b.val.val *ᵥ fun idx => (vI idx : ℝ)) := by
      unfold sqNorm
      symm
      refine Fintype.sum_equiv e (fun idx => ((b.val.val *ᵥ fun idx' => (vI idx' : ℝ)) idx) ^ 2)
        (fun k => ((b21 *ᵥ fun i => (v i : ℝ)) k) ^ 2) fun idx => ?_
      congr 1
      simp only [b21, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv e (fun idx' => b.val.val idx idx' * (vI idx' : ℝ))
        (fun l => b.val.val (e.symm (e idx)) (e.symm l) * (v l : ℝ)) fun idx' => ?_
      simp [vI]
    rw [hsq_eq]
    exact uniform_shortest_vector hTb hJb vI hvIne
  obtain ⟨γ21, hγ21⟩ := hHKZ b21 hb21_ne hb21_le hb21_short
  let γ : (Matrix Idx Idx ℤ)ˣ :=
    { val := Matrix.of fun i j => γ21.val (e i) (e j)
      inv := Matrix.of fun i j => γ21.inv (e i) (e j)
      val_inv := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        have h := congrFun (congrFun γ21.val_inv (e i)) (e j)
        simp only [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
        rw [← h]
        exact Fintype.sum_equiv e (fun k => γ21.val (e i) (e k) * γ21.inv (e k) (e j))
          (fun l => γ21.val (e i) l * γ21.inv l (e j)) fun k => rfl
      inv_val := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        have h := congrFun (congrFun γ21.inv_val (e i)) (e j)
        simp only [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] at h
        rw [← h]
        exact Fintype.sum_equiv e (fun k => γ21.inv (e i) (e k) * γ21.val (e k) (e j))
          (fun l => γ21.inv (e i) l * γ21.val l (e j)) fun k => rfl }
  refine ⟨γ, ?_, ?_⟩
  · have hγdet : |(γ.val.map (Int.castRingHom ℝ)).det| = 1 := abs_det_map_unit γ
    change |(b.val.val * γ.val.map (Int.castRingHom ℝ)).det| = 1
    rw [Matrix.det_mul, abs_mul, hbdet_abs, hγdet, one_mul]
  · intro i j
    have heq : (b.val * Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom γ).val i j =
        (b21 * γ21.val.map (Int.castRingHom ℝ)) (e i) (e j) := by
      change (b.val.val * γ.val.map (Int.castRingHom ℝ)) i j = _
      simp only [Matrix.mul_apply, b21, γ, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, Matrix.map_apply]
      refine Fintype.sum_equiv e (fun k => b.val.val i k * (γ21.val (e k) (e j) : ℝ))
        (fun l => b.val.val (e.symm (e i)) (e.symm l) * (γ21.val l (e j) : ℝ)) fun k => ?_
      simp
    rw [heq]
    exact hγ21 (e i) (e j)

abbrev cHom : (Matrix Idx Idx ℤ)ˣ →* (Matrix Idx Idx ℝ)ˣ :=
  Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom

/-- Step 1-3: There is a compact subset `C'` of `OOsub` absorbing `Bsub` via `OOsub ∩ GL_21(ℤ)`. -/
lemma exists_compact_OOsub_absorbing :
    ∃ C' : Set OOsub, IsCompact C' ∧
      ∀ b : Bsub, ∃ (δ : (Matrix Idx Idx ℤ)ˣ) (hδ : cHom δ ∈ OOsub),
        (⟨b.val, Bsub_le_OOsub b.property⟩ : OOsub) * ⟨cHom δ, hδ⟩ ∈ C' := by
  let c := cHom
  obtain ⟨R, hR0, hred⟩ := exists_bounded_integral_reduction
  -- Step 1: Compact box C in GL_21(ℝ)
  let Cmat : Set (Matrix Idx Idx ℝ) := {A | |A.det| = 1 ∧ ∀ i j, |A i j| ≤ R}
  have hCmat_compact : IsCompact Cmat := by
    let box : Set (Matrix Idx Idx ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-R) R
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hCeq : Cmat = box ∩ {A : Matrix Idx Idx ℝ | |A.det| = 1} := by
      ext A
      simp only [Cmat, box, abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i _ j _ => h2 i j, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun i j => h1 i trivial j trivial⟩
    rw [hCeq]
    exact hbox.inter_right (isClosed_eq (Continuous.matrix_det continuous_id).abs continuous_const)
  have : CompactSpace Cmat := isCompact_iff_compactSpace.mp hCmat_compact
  let mkUnit : Cmat → (Matrix Idx Idx ℝ)ˣ := fun A =>
    ⟨A.1, A.1.det⁻¹ • A.1.adjugate,
      by
        have hne : A.1.det ≠ 0 := by intro h0; have := A.2.1; rw [h0, abs_zero] at this; norm_num at this
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hne, one_smul],
      by
        have hne : A.1.det ≠ 0 := by intro h0; have := A.2.1; rw [h0, abs_zero] at this; norm_num at this
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩
  have hmkUnit_cont : Continuous mkUnit := by
    rw [(Units.isInducing_embedProduct (M := Matrix Idx Idx ℝ)).continuous_iff]
    refine Continuous.prodMk continuous_subtype_val (MulOpposite.continuous_op.comp ?_)
    have hdet_ne : ∀ A : Cmat, A.1.det ≠ 0 := fun A h0 => by
      have := A.2.1; rw [h0, abs_zero] at this; norm_num at this
    exact ((Continuous.matrix_det continuous_subtype_val).inv₀ hdet_ne).smul
      (continuous_adjugate.comp continuous_subtype_val)
  let C : Set (Matrix Idx Idx ℝ)ˣ := Set.range mkUnit
  have hC_compact : IsCompact C := isCompact_range hmkUnit_cont
  have hmem_C : ∀ x : (Matrix Idx Idx ℝ)ˣ, |x.val.det| = 1 → (∀ i j, |x.val i j| ≤ R) → x ∈ C := by
    intro x hdet hle
    refine ⟨⟨x.val, hdet, hle⟩, Units.ext rfl⟩
  -- Step 2: Finiteness of the set S of conjugate integer pairs (γ⁻¹ T γ, γᵀ J γ)
  let S : Set (Matrix Idx Idx ℤ × Matrix Idx Idx ℤ) :=
    {p | ∃ (b : Bsub) (γ : (Matrix Idx Idx ℤ)ˣ),
      b.val * c γ ∈ C ∧ p.1 = γ.inv * TmatZ * γ.val ∧ p.2 = γ.valᵀ * JmatZ * γ.val}
  have hS_finite : S.Finite := by
    let φ : (Matrix Idx Idx ℝ)ˣ → Matrix Idx Idx ℝ × Matrix Idx Idx ℝ :=
      fun x => (x.inv * Tmat * x.val, x.valᵀ * Jmat * x.val)
    have hφ_cont : Continuous φ :=
      Continuous.prodMk
        ((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val)
        ((Units.continuous_val.matrix_transpose.mul continuous_const).mul Units.continuous_val)
    have hφC_compact : IsCompact (φ '' C) := hC_compact.image hφ_cont
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ q ∈ φ '' C, ∀ i j, |q.1 i j| ≤ M ∧ |q.2 i j| ≤ M := by
      let ψ : Matrix Idx Idx ℝ × Matrix Idx Idx ℝ → ℝ :=
        fun q => ∑ i : Idx, ∑ j : Idx, (|q.1 i j| + |q.2 i j|)
      have hψ_cont : Continuous ψ := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        exact (continuous_fst.matrix_elem i j).abs.add (continuous_snd.matrix_elem i j).abs
      obtain ⟨M, hM⟩ := (hφC_compact.image hψ_cont).bddAbove
      refine ⟨max M 0, fun q hq i j => ?_⟩
      have hle : ψ q ≤ M := hM ⟨q, hq, rfl⟩
      have hterm : |q.1 i j| + |q.2 i j| ≤ ψ q := by
        have h1 : |q.1 i j| + |q.2 i j| ≤ ∑ j' : Idx, (|q.1 i j'| + |q.2 i j'|) :=
          Finset.single_le_sum (f := fun j' => |q.1 i j'| + |q.2 i j'|)
            (fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
        have h2 : ∑ j' : Idx, (|q.1 i j'| + |q.2 i j'|) ≤ ψ q :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Idx, (|q.1 i' j'| + |q.2 i' j'|))
            (fun i' _ => Finset.sum_nonneg fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ i)
        exact le_trans h1 h2
      have hnn1 := abs_nonneg (q.1 i j)
      have hnn2 := abs_nonneg (q.2 i j)
      exact ⟨by linarith [le_max_left M 0], by linarith [le_max_left M 0]⟩
    let K : ℤ := ⌈M⌉ + 1
    let boxZ : Finset (Matrix Idx Idx ℤ × Matrix Idx Idx ℤ) :=
      (Fintype.piFinset fun _ : Idx => Fintype.piFinset fun _ : Idx => Finset.Icc (-K) K) ×ˢ
      (Fintype.piFinset fun _ : Idx => Fintype.piFinset fun _ : Idx => Finset.Icc (-K) K)
    refine boxZ.finite_toSet.subset fun p hp => ?_
    obtain ⟨b, γ, hxC, hp1, hp2⟩ := hp
    have hbOO : b.val ∈ OOsub := Bsub_le_OOsub b.property
    have hTb : Tmat * b.val.val = b.val.val * Tmat := hbOO.1
    have hJb : b.val.valᵀ * Jmat * b.val.val = Jmat := hbOO.2
    have hbinv_T : b.val.inv * Tmat * b.val.val = Tmat := by
      calc b.val.inv * Tmat * b.val.val
          = b.val.inv * (Tmat * b.val.val) := by rw [Matrix.mul_assoc]
        _ = b.val.inv * (b.val.val * Tmat) := by rw [hTb]
        _ = (b.val.inv * b.val.val) * Tmat := by rw [Matrix.mul_assoc]
        _ = Tmat := by rw [b.val.inv_val, Matrix.one_mul]
    have hp1_map : p.1.map (Int.castRingHom ℝ) = (φ (b.val * c γ)).1 := by
      rw [hp1]
      simp only [φ, Matrix.map_mul, Tmat_map]
      change (c γ).inv * Tmat * (c γ).val = (c γ).inv * b.val.inv * Tmat * (b.val.val * (c γ).val)
      calc (c γ).inv * Tmat * (c γ).val
          = (c γ).inv * (b.val.inv * Tmat * b.val.val) * (c γ).val := by rw [hbinv_T]
        _ = (c γ).inv * b.val.inv * Tmat * (b.val.val * (c γ).val) := by simp only [Matrix.mul_assoc]
    have hp2_map : p.2.map (Int.castRingHom ℝ) = (φ (b.val * c γ)).2 := by
      rw [hp2]
      simp only [φ, Matrix.map_mul, Jmat_map]
      have htr : (γ.valᵀ).map (Int.castRingHom ℝ) = (γ.val.map (Int.castRingHom ℝ))ᵀ := rfl
      rw [htr]
      change (c γ).valᵀ * Jmat * (c γ).val = (b.val.val * (c γ).val)ᵀ * Jmat * (b.val.val * (c γ).val)
      rw [Matrix.transpose_mul]
      calc (c γ).valᵀ * Jmat * (c γ).val
          = (c γ).valᵀ * (b.val.valᵀ * Jmat * b.val.val) * (c γ).val := by rw [hJb]
        _ = (c γ).valᵀ * b.val.valᵀ * Jmat * (b.val.val * (c γ).val) := by simp only [Matrix.mul_assoc]
    have hK_ge : M ≤ (K : ℝ) := by
      have := Int.le_ceil M
      push_cast [K]
      linarith
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
    · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have hbd := (hM (φ (b.val * c γ)) ⟨b.val * c γ, hxC, rfl⟩ i j).1
      have heq : (p.1 i j : ℝ) = (φ (b.val * c γ)).1 i j := by
        simpa [Matrix.map_apply] using congrFun (congrFun hp1_map i) j
      rw [← heq] at hbd
      have h1 : |(p.1 i j : ℝ)| ≤ (K : ℝ) := le_trans hbd hK_ge
      rw [abs_le] at h1
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have hbd := (hM (φ (b.val * c γ)) ⟨b.val * c γ, hxC, rfl⟩ i j).2
      have heq : (p.2 i j : ℝ) = (φ (b.val * c γ)).2 i j := by
        simpa [Matrix.map_apply] using congrFun (congrFun hp2_map i) j
      rw [← heq] at hbd
      have h1 : |(p.2 i j : ℝ)| ≤ (K : ℝ) := le_trans hbd hK_ge
      rw [abs_le] at h1
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  -- Step 3: Compact set C' in OOsub absorbing all b ∈ Bsub via OOsub ∩ GL_21(ℤ)
  have hS_wit : ∀ s : S, ∃ γ : (Matrix Idx Idx ℤ)ˣ,
      s.1.1 = γ.inv * TmatZ * γ.val ∧ s.1.2 = γ.valᵀ * JmatZ * γ.val := fun s => by
    obtain ⟨_, γ, _, h1, h2⟩ := s.2
    exact ⟨γ, h1, h2⟩
  choose γ_s hγ_s1 hγ_s2 using hS_wit
  have : Finite S := hS_finite.to_subtype
  let C'_big : Set (Matrix Idx Idx ℝ)ˣ := ⋃ s : S, (fun x => x * (c (γ_s s))⁻¹) '' C
  have hC'_big_compact : IsCompact C'_big :=
    isCompact_iUnion fun s => hC_compact.image (continuous_id.mul continuous_const)
  let C' : Set OOsub := OOsub.subtype ⁻¹' C'_big
  have hC'_compact : IsCompact C' :=
    (OOsub_isClosed.isClosedEmbedding_subtypeVal).isCompact_preimage hC'_big_compact
  have hC'_absorb : ∀ b : Bsub, ∃ (δ : (Matrix Idx Idx ℤ)ˣ) (hδ : c δ ∈ OOsub),
      (⟨b.val, Bsub_le_OOsub b.property⟩ : OOsub) * ⟨c δ, hδ⟩ ∈ C' := by
    intro b
    obtain ⟨γ, hdet, hle⟩ := hred b
    have hxC : b.val * c γ ∈ C := hmem_C _ hdet hle
    let p : Matrix Idx Idx ℤ × Matrix Idx Idx ℤ := (γ.inv * TmatZ * γ.val, γ.valᵀ * JmatZ * γ.val)
    have hpS : p ∈ S := ⟨b, γ, hxC, rfl, rfl⟩
    let s : S := ⟨p, hpS⟩
    let δ : (Matrix Idx Idx ℤ)ˣ := γ * (γ_s s)⁻¹
    have hδT : TmatZ * δ.val = δ.val * TmatZ := by
      have h1 : γ.inv * TmatZ * γ.val = (γ_s s).inv * TmatZ * (γ_s s).val := hγ_s1 s
      change TmatZ * (γ.val * (γ_s s).inv) = (γ.val * (γ_s s).inv) * TmatZ
      calc TmatZ * (γ.val * (γ_s s).inv)
          = γ.val * (γ.inv * TmatZ * γ.val) * (γ_s s).inv := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc γ.val γ.inv, γ.val_inv, Matrix.one_mul]
        _ = γ.val * ((γ_s s).inv * TmatZ * (γ_s s).val) * (γ_s s).inv := by rw [h1]
        _ = γ.val * (γ_s s).inv * TmatZ * ((γ_s s).val * (γ_s s).inv) := by simp only [Matrix.mul_assoc]
        _ = γ.val * (γ_s s).inv * TmatZ := by rw [(γ_s s).val_inv, Matrix.mul_one]
    have hδJ : δ.valᵀ * JmatZ * δ.val = JmatZ := by
      have h2 : γ.valᵀ * JmatZ * γ.val = (γ_s s).valᵀ * JmatZ * (γ_s s).val := hγ_s2 s
      change (γ.val * (γ_s s).inv)ᵀ * JmatZ * (γ.val * (γ_s s).inv) = JmatZ
      rw [Matrix.transpose_mul]
      calc (γ_s s).invᵀ * γ.valᵀ * JmatZ * (γ.val * (γ_s s).inv)
          = (γ_s s).invᵀ * (γ.valᵀ * JmatZ * γ.val) * (γ_s s).inv := by simp only [Matrix.mul_assoc]
        _ = (γ_s s).invᵀ * ((γ_s s).valᵀ * JmatZ * (γ_s s).val) * (γ_s s).inv := by rw [h2]
        _ = ((γ_s s).val * (γ_s s).inv)ᵀ * JmatZ * ((γ_s s).val * (γ_s s).inv) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = JmatZ := by rw [(γ_s s).val_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hδOO : c δ ∈ OOsub := by
      refine ⟨?_, ?_⟩
      · change Tmat * δ.val.map (Int.castRingHom ℝ) = δ.val.map (Int.castRingHom ℝ) * Tmat
        rw [← Tmat_map, ← Matrix.map_mul, ← Matrix.map_mul, hδT]
      · change (δ.val.map (Int.castRingHom ℝ))ᵀ * Jmat * δ.val.map (Int.castRingHom ℝ) = Jmat
        have htr : (δ.val.map (Int.castRingHom ℝ))ᵀ = (δ.valᵀ).map (Int.castRingHom ℝ) := rfl
        rw [htr, ← Jmat_map, ← Matrix.map_mul, ← Matrix.map_mul, hδJ]
    refine ⟨δ, hδOO, ?_⟩
    change b.val * c δ ∈ C'_big
    refine Set.mem_iUnion.mpr ⟨s, b.val * c γ, hxC, ?_⟩
    simp [δ, map_mul, map_inv, mul_assoc]
  exact ⟨C', hC'_compact, hC'_absorb⟩

/-- Main theorem: `B ⧸ D` is compact. -/
theorem main_H3_aux : CompactSpace (Bsub ⧸ cHom.range.comap Bsub.subtype) := by
  let D : Subgroup Bsub := cHom.range.comap Bsub.subtype
  obtain ⟨C', hC'_compact, hC'_absorb⟩ := exists_compact_OOsub_absorbing
  -- Step 4: Cover C' by finitely many clopen right cosets of B_OO in OOsub
  let B_OO : Subgroup OOsub := Bsub.comap OOsub.subtype
  have hB_open : IsOpen (B_OO : Set OOsub) := Bsub_isOpen_in_OOsub
  have hB_closed : IsClosed (B_OO : Set OOsub) := Subgroup.isClosed_of_isOpen B_OO hB_open
  let coset : OOsub → Set OOsub := fun h => (fun x => x * h⁻¹) ⁻¹' (B_OO : Set OOsub)
  have hcoset_open : ∀ h : OOsub, IsOpen (coset h) := fun h =>
    hB_open.preimage (continuous_id.mul continuous_const)
  have hcoset_closed : ∀ h : OOsub, IsClosed (coset h) := fun h =>
    hB_closed.preimage (continuous_id.mul continuous_const)
  have hcover : C' ⊆ ⋃ h : OOsub, coset h := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change x * x⁻¹ ∈ B_OO
    rw [mul_inv_cancel]
    exact B_OO.one_mem
  obtain ⟨F, hF⟩ := hC'_compact.elim_finite_subcover coset hcoset_open hcover
  -- Filter F to cosets containing an integral element of OOsub
  let HasInt : OOsub → Prop := fun h =>
    ∃ (δ : (Matrix Idx Idx ℤ)ˣ) (hδ : cHom δ ∈ OOsub), (⟨cHom δ, hδ⟩ : OOsub) ∈ coset h
  classical
  let F' : Finset OOsub := F.filter HasInt
  have hF'_wit : ∀ h : F', ∃ (δ : (Matrix Idx Idx ℤ)ˣ) (hδ : cHom δ ∈ OOsub),
      (⟨cHom δ, hδ⟩ : OOsub) ∈ coset h.1 := fun h => (Finset.mem_filter.mp h.2).2
  choose δ_h hδ_hOO hδ_hmem using hF'_wit
  -- Build compact set K ⊆ Bsub covering all cosets of D
  let piece : F' → Set Bsub := fun h =>
    Bsub.subtype ⁻¹' ((fun x : OOsub => (x * (⟨cHom (δ_h h), hδ_hOO h⟩ : OOsub)⁻¹).val) ''
      (C' ∩ coset h.1))
  have hBsub_closed : IsClosed (Bsub : Set (Matrix Idx Idx ℝ)ˣ) := by
    have h1 : (Bsub : Set (Matrix Idx Idx ℝ)ˣ) = OOsub.subtype '' (B_OO : Set OOsub) := by
      ext x
      constructor
      · intro hx; exact ⟨⟨x, Bsub_le_OOsub hx⟩, hx, rfl⟩
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    rw [h1]
    exact (OOsub_isClosed.isClosedEmbedding_subtypeVal).isClosedMap _ hB_closed
  have hpiece_compact : ∀ h : F', IsCompact (piece h) := by
    intro h
    have hcomp_OO : IsCompact (C' ∩ coset h.1) := hC'_compact.inter_right (hcoset_closed h.1)
    let f : OOsub → (Matrix Idx Idx ℝ)ˣ := fun x => (x * (⟨cHom (δ_h h), hδ_hOO h⟩ : OOsub)⁻¹).val
    have hf_cont : Continuous f :=
      continuous_subtype_val.comp (continuous_id.mul continuous_const)
    exact (hBsub_closed.isClosedEmbedding_subtypeVal).isCompact_preimage (hcomp_OO.image hf_cont)
  let K : Set Bsub := ⋃ h : F', piece h
  have hK_compact : IsCompact K := isCompact_iUnion hpiece_compact
  -- Prove QuotientGroup.mk '' K = Set.univ
  have hsurj : (QuotientGroup.mk : Bsub → Bsub ⧸ D) '' K = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨δ, hδOO, hbδC'⟩ := hC'_absorb b
    let bOO : OOsub := ⟨b.val, Bsub_le_OOsub b.property⟩
    let δOO : OOsub := ⟨cHom δ, hδOO⟩
    have hbδC'_x : bOO * δOO ∈ C' := hbδC'
    have hbδ_cov := hF hbδC'_x
    simp only [Set.mem_iUnion] at hbδ_cov
    obtain ⟨h, hhF, hbδh⟩ := hbδ_cov
    have hbOO_mem : bOO ∈ B_OO := b.property
    have hδh : δOO ∈ coset h := by
      change δOO * h⁻¹ ∈ B_OO
      have h1 : bOO * δOO * h⁻¹ ∈ B_OO := hbδh
      have h2 := B_OO.mul_mem (B_OO.inv_mem hbOO_mem) h1
      rwa [← mul_assoc, inv_mul_cancel_left] at h2
    have hhF' : h ∈ F' := Finset.mem_filter.mpr ⟨hhF, ⟨δ, hδOO, hδh⟩⟩
    let h' : F' := ⟨h, hhF'⟩
    let d_int : (Matrix Idx Idx ℤ)ˣ := δ * (δ_h h')⁻¹
    let δhOO : OOsub := ⟨cHom (δ_h h'), hδ_hOO h'⟩
    have hdB : cHom d_int ∈ Bsub := by
      have h1 : δOO * h⁻¹ ∈ B_OO := hδh
      have h2 : δhOO * h⁻¹ ∈ B_OO := hδ_hmem h'
      have h3 := B_OO.mul_mem h1 (B_OO.inv_mem h2)
      have heq : (δOO * h⁻¹) * (δhOO * h⁻¹)⁻¹ = δOO * δhOO⁻¹ := by
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc h⁻¹, inv_mul_cancel, one_mul]
      rw [heq] at h3
      have hval : (δOO * δhOO⁻¹).val = cHom d_int := by
        simp [δOO, δhOO, d_int, map_mul, map_inv]
      change (δOO * δhOO⁻¹).val ∈ Bsub at h3
      rwa [hval] at h3
    let dB : Bsub := ⟨cHom d_int, hdB⟩
    have hdD : dB ∈ D := ⟨d_int, rfl⟩
    refine ⟨b * dB, ?_, ?_⟩
    · refine Set.mem_iUnion.mpr ⟨h', ?_⟩
      change (b * dB).val ∈ (fun x : OOsub => (x * δhOO⁻¹).val) '' (C' ∩ coset h)
      refine ⟨bOO * δOO, ⟨hbδC'_x, hbδh⟩, ?_⟩
      show ((bOO * δOO) * δhOO⁻¹).val = (b * dB).val
      simp [bOO, δOO, δhOO, dB, d_int, map_mul, map_inv, mul_assoc]
    · rw [QuotientGroup.eq]
      have heq : (b * dB)⁻¹ * b = dB⁻¹ := by
        rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [heq]
      exact D.inv_mem hdD
  rw [← isCompact_univ_iff, ← hsurj]
  exact hK_compact.image QuotientGroup.continuous_mk

theorem main_H3 : OMA.R_mo_391321_R1.H3 := main_H3_aux

end OMA.P_mo_391321_R1_H3

theorem OMA.solution : OMA.R_mo_391321_R1.H3 := OMA.P_mo_391321_R1_H3.main_H3
