import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-
Proof of wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3:
Syzygy-block reconstruction on e^perp for type (21, 10) from (A, e, J), via
simultaneous eigenspace decomposition V = Lambda^2(C^5) on the Petersen graph
and the complex Pfaffian syzygy / Cartan interior-exterior norm identity.

Author: Xavier Butler (with AI research assistance).
-/

namespace OssermanSyzygy21H3

open scoped BigOperators
open Matrix

section BasicLinearAlgebra

private abbrev V10 := Fin 10 → ℝ
private abbrev V21 := Fin 21 → ℝ
private abbrev M10 := Matrix (Fin 10) (Fin 10) ℝ
private abbrev M21 := Matrix (Fin 21) (Fin 21) ℝ

private def ip {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, x i * y i

private lemma ip_comm {m : ℕ} (x y : Fin m → ℝ) : ip x y = ip y x :=
  Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

private lemma ip_add_left {m : ℕ} (x y z : Fin m → ℝ) : ip (x + y) z = ip x z + ip y z := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma ip_add_right {m : ℕ} (x y z : Fin m → ℝ) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma ip_sub_left {m : ℕ} (x y z : Fin m → ℝ) : ip (x - y) z = ip x z - ip y z := by
  simp only [ip, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma ip_sub_right {m : ℕ} (x y z : Fin m → ℝ) : ip x (y - z) = ip x y - ip x z := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma ip_neg_left {m : ℕ} (x y : Fin m → ℝ) : ip (-x) y = -ip x y := by
  simp only [ip, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma ip_neg_right {m : ℕ} (x y : Fin m → ℝ) : ip x (-y) = -ip x y := by
  simp only [ip, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma ip_smul_left {m : ℕ} (c : ℝ) (x y : Fin m → ℝ) : ip (c • x) y = c * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma ip_smul_right {m : ℕ} (c : ℝ) (x y : Fin m → ℝ) : ip x (c • y) = c * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma ip_zero_left {m : ℕ} (y : Fin m → ℝ) : ip 0 y = 0 := by
  simp only [ip, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private lemma ip_zero_right {m : ℕ} (x : Fin m → ℝ) : ip x 0 = 0 := by
  simp only [ip, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma ip_sum_left {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℝ) (y : Fin m → ℝ) :
    ip (∑ a ∈ s, f a) y = ∑ a ∈ s, ip (f a) y := by
  simp only [ip, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma ip_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (x : Fin m → ℝ) (f : ι → Fin m → ℝ) :
    ip x (∑ a ∈ s, f a) = ∑ a ∈ s, ip x (f a) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma ip_self_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ ip x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma ip_self_eq_zero {m : ℕ} {x : Fin m → ℝ} (h : ip x x = 0) : x = 0 := by
  funext i
  have hi : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma ip_self_pos {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) : 0 < ip x x :=
  lt_of_le_of_ne (ip_self_nonneg x) fun h => hx (ip_self_eq_zero h.symm)

private lemma ip_mulVec_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) :
    ip (B.mulVec x) y = ip x (B.transpose.mulVec y) := by
  simp only [ip, mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma ip_mulVec_symm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.transpose = B)
    (x y : Fin m → ℝ) : ip (B.mulVec x) y = ip x (B.mulVec y) := by
  rw [ip_mulVec_transpose, hB]

private lemma eq_zero_of_ip_mulVec_self_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.transpose = B) (h0 : ∀ x : Fin m → ℝ, ip x (B.mulVec x) = 0) : B = 0 := by
  have hbil : ∀ x y : Fin m → ℝ, ip x (B.mulVec y) = 0 := by
    intro x y
    have h1 := h0 (x + y)
    have h2 := h0 x
    have h3 := h0 y
    rw [mulVec_add, ip_add_left, ip_add_right, ip_add_right,
      ip_comm y (B.mulVec x), ip_mulVec_symm hB x y] at h1
    linarith
  ext i j
  have h := hbil (Pi.single i 1) (Pi.single j 1)
  have hval : ip (Pi.single i 1) (B.mulVec (Pi.single j 1)) = B i j := by
    simp only [ip, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hval] at h
  exact h

private lemma symm_idemp_trace_nonneg {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hT : B.transpose = B) (hI : B * B = B) : 0 ≤ B.trace := by
  rw [← hI]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hij : B j i = B i j := by
    have := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hT
    simpa [transpose_apply] using this
  rw [hij]
  exact mul_self_nonneg (B i j)

private lemma symm_idemp_eq_zero_of_trace_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hT : B.transpose = B) (hI : B * B = B) (htr : B.trace = 0) : B = 0 := by
  rw [← hI] at htr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at htr
  have hsq : ∀ i j : Fin m, B i j * B j i = B i j * B i j := fun i j => by
    have hij : B j i = B i j := by
      have := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hT
      simpa [transpose_apply] using this
    rw [hij]
  have hsum : ∑ i : Fin m, ∑ j : Fin m, B i j * B i j = 0 := by
    simpa only [hsq] using htr
  ext i j
  have hi : ∑ k : Fin m, B i k * B i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => mul_self_nonneg (B a b))).mp hsum i (Finset.mem_univ i)
  have hij : B i j * B i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_self_nonneg (B i b))).mp hi j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hij

private lemma eq_zero_of_transpose_mul_self_zero {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (h : B.transpose * B = 0) : B = 0 := by
  ext i j
  have hdiag : (B.transpose * B) j j = 0 := by rw [h]; rfl
  simp only [Matrix.mul_apply, transpose_apply] at hdiag
  have hi : B i j * B i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (B k j))).mp hdiag i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma exists_unit_orth {m k : ℕ} (hkm : k < m) (S : Fin k → (Fin m → ℝ)) :
    ∃ u : Fin m → ℝ, ip u u = 1 ∧ ∀ j : Fin k, ip (S j) u = 0 := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => ip (S j) x
      map_add' := fun x y => funext fun j => ip_add_right (S j) x y
      map_smul' := fun c x => funext fun j => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact ip_smul_right c (S j) x }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_fin]
    exact hkm
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  have hker : LinearMap.ker L ≠ ⊥ := fun hbot =>
    hnotinj ((LinearMap.ker_eq_bot).mp hbot)
  obtain ⟨w, hwmem, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw0 : ∀ j : Fin k, ip (S j) w = 0 := fun j => congrFun hwmem j
  have hpos : 0 < ip w w := ip_self_pos hwne
  let r := Real.sqrt (ip w w)
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  refine ⟨r⁻¹ • w, ?_, fun j => ?_⟩
  · rw [ip_smul_left, ip_smul_right]
    have hrr : r * r = ip w w := Real.mul_self_sqrt hpos.le
    calc r⁻¹ * (r⁻¹ * ip w w) = (r * r)⁻¹ * ip w w := by ring
      _ = (ip w w)⁻¹ * ip w w := by rw [hrr]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [ip_smul_right, hw0 j, mul_zero]

private lemma ip10_J_skew {J : M10} (hJT : J.transpose = -J) (x y : V10) :
    ip (J.mulVec x) y = -ip x (J.mulVec y) := by
  rw [ip_mulVec_transpose, hJT, neg_mulVec, ip_neg_right]

private lemma ip10_J_self {J : M10} (hJT : J.transpose = -J) (x : V10) :
    ip (J.mulVec x) x = 0 := by
  have h := ip10_J_skew hJT x x
  rw [ip_comm x (J.mulVec x)] at h
  linarith

private lemma ip10_J_mulVec_J {J : M10} (hJ2 : J * J = -1) (x : V10) :
    J.mulVec (J.mulVec x) = -x := by
  rw [mulVec_mulVec, hJ2, neg_mulVec, one_mulVec]

private lemma ip10_J_orth {J : M10} (hJT : J.transpose = -J) (hJ2 : J * J = -1) (x y : V10) :
    ip (J.mulVec x) (J.mulVec y) = ip x y := by
  rw [ip10_J_skew hJT, ip10_J_mulVec_J hJ2, ip_neg_right, neg_neg]

private lemma exists_unitary_basis_10 {J : M10} (hJT : J.transpose = -J) :
    ∃ f : Fin 5 → V10,
      (∀ p q : Fin 5, ip (f p) (f q) = if p = q then 1 else 0) ∧
      (∀ p q : Fin 5, ip (f p) (J.mulVec (f q)) = 0) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ 5),
      ∃ g : Fin k → V10,
        (∀ p q : Fin k, ip (g p) (g q) = if p = q then 1 else 0) ∧
        (∀ p q : Fin k, ip (g p) (J.mulVec (g q)) = 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hgg, hgJ⟩ := ih (Nat.le_of_succ_le hk)
      let S : Fin (2 * k) → V10 := fun t =>
        if h : t.val < k then g ⟨t.val, h⟩
        else J.mulVec (g ⟨t.val - k, by omega⟩)
      obtain ⟨u, hu1, huS⟩ := exists_unit_orth (by omega : 2 * k < 10) S
      have hug : ∀ p : Fin k, ip (g p) u = 0 := fun p => by
        have h := huS ⟨p.val, by omega⟩
        simpa only [S, dif_pos p.isLt] using h
      have huJg : ∀ p : Fin k, ip (J.mulVec (g p)) u = 0 := fun p => by
        have h := huS ⟨k + p.val, by omega⟩
        have hnot : ¬ (k + p.val < k) := by omega
        have hsub : k + p.val - k = p.val := by omega
        simp only [S, dif_neg hnot, hsub] at h
        exact h
      refine ⟨Fin.snoc g u, ?_, ?_⟩
      · intro p q
        refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
        · simp only [Fin.snoc_last, ↓reduceIte]; exact hu1
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last q').symm]
          rw [ip_comm]; exact hug q'
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_ne_last p')]
          exact hug p'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hgg p' q'
      · intro p q
        refine Fin.lastCases ?_ (fun p' => ?_) p <;> refine Fin.lastCases ?_ (fun q' => ?_) q
        · simp only [Fin.snoc_last]
          rw [ip_comm]; exact ip10_J_self hJT u
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          rw [ip_comm]; exact huJg q'
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [ip_comm, ip10_J_skew hJT, ip_comm, huJg p', neg_zero]
        · simp only [Fin.snoc_castSucc]
          exact hgJ p' q'
  exact hstep 5 (le_refl 5)

private lemma orthonorm_basis_decomp {m : ℕ} {B : Fin m → (Fin m → ℝ)}
    (hB : ∀ a b : Fin m, ip (B a) (B b) = if a = b then 1 else 0) :
    (∀ x : Fin m → ℝ, x = ∑ a : Fin m, ip x (B a) • B a) ∧
    (∀ x y : Fin m → ℝ, ip x y = ∑ a : Fin m, ip x (B a) * ip y (B a)) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x a => ip (B a) x
      map_add' := fun x y => funext fun a => ip_add_right (B a) x y
      map_smul' := fun c x => funext fun a => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact ip_smul_right c (B a) x }
  have hsurj : Function.Surjective L := fun c => by
    refine ⟨∑ b : Fin m, c b • B b, funext fun a => ?_⟩
    change ip (B a) (∑ b : Fin m, c b • B b) = c a
    rw [ip_sum_right]
    have hterm : ∀ b : Fin m, ip (B a) (c b • B b) = if a = b then c b else 0 := fun b => by
      rw [ip_smul_right, hB a b]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hsurj
  have hdecomp : ∀ x : Fin m → ℝ, x = ∑ a : Fin m, ip x (B a) • B a := fun x => by
    apply hinj
    funext a
    change ip (B a) x = ip (B a) (∑ b : Fin m, ip x (B b) • B b)
    rw [ip_sum_right]
    have hterm : ∀ b : Fin m, ip (B a) (ip x (B b) • B b) = if a = b then ip x (B b) else 0 := fun b => by
      rw [ip_smul_right, hB a b]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact ip_comm (B a) x
  refine ⟨hdecomp, fun x y => ?_⟩
  conv_lhs => rw [hdecomp x]
  rw [ip_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ip_smul_left, ip_comm (B a) y]

private def rankOne {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => v i * v j

private lemma rankOne_transpose {m : ℕ} (v : Fin m → ℝ) :
    (rankOne v).transpose = rankOne v := by
  ext i j; simp only [transpose_apply, rankOne, mul_comm]

private lemma rankOne_mulVec {m : ℕ} (v x : Fin m → ℝ) :
    (rankOne v).mulVec x = ip v x • v := by
  funext i
  simp only [mulVec, dotProduct, rankOne, Pi.smul_apply, smul_eq_mul, ip, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma rankOne_mul_rankOne {m : ℕ} (u v : Fin m → ℝ) :
    rankOne u * rankOne v = ip u v • Matrix.of (fun i j => u i * v j) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  simp only [rankOne, ip, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma rankOne_trace {m : ℕ} (v : Fin m → ℝ) : (rankOne v).trace = ip v v := by
  rfl

end BasicLinearAlgebra

section OffDiagonalAndCommutation

variable {A : Fin 10 → M21} {e : V21} {J : M10}

private def pOf (A : Fin 10 → M21) (s : Fin 10) (x : V21) : ℝ :=
  ∑ i, ∑ j, A s i j * x i * x j

private def MOf (A : Fin 10 → M21) (y : V10) : M21 := ∑ s, y s • A s

private lemma MOf_add (A : Fin 10 → M21) (y z : V10) :
    MOf A (y + z) = MOf A y + MOf A z := by
  simp only [MOf, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma MOf_sub (A : Fin 10 → M21) (y z : V10) :
    MOf A (y - z) = MOf A y - MOf A z := by
  simp only [MOf, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma MOf_neg (A : Fin 10 → M21) (y : V10) :
    MOf A (-y) = -MOf A y := by
  simp only [MOf, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

private lemma MOf_smul (A : Fin 10 → M21) (c : ℝ) (y : V10) :
    MOf A (c • y) = c • MOf A y := by
  simp only [MOf, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

private lemma MOf_symm (hAsymm : ∀ s, (A s).transpose = A s) (y : V10) :
    (MOf A y).transpose = MOf A y := by
  simp only [MOf, transpose_sum, transpose_smul, hAsymm]

private lemma MOf_mulVec_e (hAe : ∀ s, (A s).mulVec e = 0) (y : V10) :
    (MOf A y).mulVec e = 0 := by
  funext i
  simp only [MOf, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hs := congrFun (hAe s) i
  simp only [mulVec, dotProduct, Pi.zero_apply] at hs
  have hfac : (∑ x : Fin 21, y s * A s i x * e x) = y s * ∑ x : Fin 21, A s i x * e x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hfac, hs, mul_zero]

private lemma ip_e_MOf (hAsymm : ∀ s, (A s).transpose = A s) (hAe : ∀ s, (A s).mulVec e = 0)
    (y : V10) (x : V21) : ip e ((MOf A y).mulVec x) = 0 := by
  rw [← ip_mulVec_symm (MOf_symm hAsymm y), MOf_mulVec_e hAe y, ip_zero_left]

private lemma MOf_mul_rankOne_e (hAe : ∀ s, (A s).mulVec e = 0) (y : V10) :
    MOf A y * rankOne e = 0 := by
  ext i j
  simp only [Matrix.mul_apply, rankOne, Matrix.zero_apply]
  have hs := congrFun (MOf_mulVec_e hAe y) i
  simp only [mulVec, dotProduct, Pi.zero_apply] at hs
  have hfac : (∑ k : Fin 21, MOf A y i k * (e k * e j)) = (∑ k : Fin 21, MOf A y i k * e k) * e j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, hs, zero_mul]

private lemma rankOne_e_mul_MOf (hAsymm : ∀ s, (A s).transpose = A s)
    (hAe : ∀ s, (A s).mulVec e = 0) (y : V10) :
    rankOne e * MOf A y = 0 := by
  have h := congrArg Matrix.transpose (MOf_mul_rankOne_e hAe y)
  rw [transpose_mul, rankOne_transpose, MOf_symm hAsymm y, transpose_zero] at h
  exact h

private lemma pOf_eq_ip (A : Fin 10 → M21) (s : Fin 10) (x : V21) :
    pOf A s x = ip x ((A s).mulVec x) := by
  simp only [pOf, ip, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma sum_y_pOf (A : Fin 10 → M21) (y : V10) (x : V21) :
    ∑ s, y s * pOf A s x = ip x ((MOf A y).mulVec x) := by
  simp only [pOf_eq_ip, MOf, ip, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring

private lemma proj_idemp (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    {y : V10} (hy : ip y y = 1) :
    (MOf A y * MOf A y) * (MOf A y * MOf A y) = MOf A y * MOf A y := by
  have h3 : MOf A y * MOf A y * MOf A y = MOf A y := by simpa [hy] using hM3 y
  calc (MOf A y * MOf A y) * (MOf A y * MOf A y)
      = (MOf A y * MOf A y * MOf A y) * MOf A y := by simp only [Matrix.mul_assoc]
    _ = MOf A y * MOf A y := by rw [h3]

private lemma proj_symm (hAsymm : ∀ s, (A s).transpose = A s) (y : V10) :
    (MOf A y * MOf A y).transpose = MOf A y * MOf A y := by
  rw [transpose_mul, MOf_symm hAsymm y]

private lemma ker_proj_MOf_zero
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    (he1 : ip e e = 1) (hAe : ∀ s, (A s).mulVec e = 0)
    (hMJ2 : ∀ y, MOf A y * MOf A y = MOf A (J.mulVec y) * MOf A (J.mulVec y))
    (hOT42 : ∀ y x, ip e x = 0 →
      (∑ s, y s * pOf A s x) ^ 2 + (∑ s, J.mulVec y s * pOf A s x) ^ 2 +
      3 * ip y y * (∑ s, pOf A s x ^ 2) -
      4 * (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) -
      4 * ip x x * (∑ i, (MOf A y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = 0)
    {y : V10} (hy : ip y y = 1) (w : V10) :
    (1 - MOf A y * MOf A y) * MOf A w * (1 - MOf A y * MOf A y) = 0 := by
  let Py : M21 := MOf A y * MOf A y
  have hPyT : Py.transpose = Py := proj_symm hAsymm y
  have hPy3 : MOf A y * Py = MOf A y := by
    have h := hM3 y; rw [hy, one_smul] at h; simpa only [Py, Matrix.mul_assoc] using h
  have hBsymm : ((1 - Py) * MOf A w * (1 - Py)).transpose = (1 - Py) * MOf A w * (1 - Py) := by
    rw [transpose_mul, transpose_mul, transpose_sub, transpose_one, hPyT, MOf_symm hAsymm w,
      Matrix.mul_assoc]
  apply eq_zero_of_ip_mulVec_self_zero hBsymm
  intro u
  let x : V21 := (1 - Py).mulVec u - ip e u • e
  have hxe : ip e x = 0 := by
    have hPye : ip e (Py.mulVec u) = 0 := by
      rw [← mulVec_mulVec]; exact ip_e_MOf hAsymm hAe y _
    simp only [x, sub_mulVec, one_mulVec, ip_sub_right, ip_smul_right, he1, hPye, mul_one, sub_zero]
    ring
  have hMyx : (MOf A y).mulVec x = 0 := by
    simp only [x, mulVec_sub, mulVec_smul, MOf_mulVec_e hAe y, smul_zero,
      sub_mulVec, one_mulVec, mulVec_mulVec, hPy3, sub_self]
  have hPyx : Py.mulVec x = 0 := by
    change (MOf A y * MOf A y).mulVec x = 0
    rw [← mulVec_mulVec, hMyx, mulVec_zero]
  have hMJyx : (MOf A (J.mulVec y)).mulVec x = 0 := by
    apply ip_self_eq_zero
    rw [ip_mulVec_symm (MOf_symm hAsymm _), mulVec_mulVec, ← hMJ2 y]
    change ip x (Py.mulVec x) = 0
    rw [hPyx, ip_zero_right]
  have hOT := hOT42 y x hxe
  have h1 : ∑ s, y s * pOf A s x = 0 := by rw [sum_y_pOf, hMyx, ip_zero_right]
  have h2 : ∑ s, J.mulVec y s * pOf A s x = 0 := by rw [sum_y_pOf, hMJyx, ip_zero_right]
  have h3 : (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : (∑ i, (A s).mulVec x i * Py.mulVec x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => by rw [hPyx, Pi.zero_apply, mul_zero]
    change pOf A s x * (∑ i, (A s).mulVec x i * Py.mulVec x i) = 0
    rw [this, mul_zero]
  have h4 : (∑ i, (MOf A y).mulVec x i ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ => by rw [hMyx, Pi.zero_apply, zero_pow two_ne_zero]
  have h5 : (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => by rw [hMyx, Pi.zero_apply, mul_zero]
    rw [this, zero_pow two_ne_zero]
  rw [h1, h2, hy, h3, h4, h5] at hOT
  have hpsq : ∑ s, pOf A s x ^ 2 = 0 := by linarith
  have hp0 : ∀ s, pOf A s x = 0 := fun s => by
    have hs : pOf A s x ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (pOf A t x))).mp hpsq s (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hs
  have hxMw : ip x ((MOf A w).mulVec x) = 0 := by
    rw [← sum_y_pOf]; exact Finset.sum_eq_zero fun s _ => by rw [hp0 s, mul_zero]
  have hMwx : (MOf A w).mulVec x = (MOf A w).mulVec ((1 - Py).mulVec u) := by
    simp only [x, mulVec_sub, mulVec_smul, MOf_mulVec_e hAe w, smul_zero, sub_zero]
  have hEq : ip u (((1 - Py) * MOf A w * (1 - Py)).mulVec u) = ip x ((MOf A w).mulVec x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← ip_mulVec_symm (by rw [transpose_sub, transpose_one, hPyT]),
      ← hMwx]
    simp only [x, ip_sub_left, ip_smul_left, ip_e_MOf hAsymm hAe w x, mul_zero, sub_zero]
  rw [hEq, hxMw]

private lemma pm_proj_MOf_zero
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    (hAe : ∀ s, (A s).mulVec e = 0)
    (hManticomm : ∀ y, MOf A y * MOf A (J.mulVec y) + MOf A (J.mulVec y) * MOf A y = 0)
    (hOT42 : ∀ y x, ip e x = 0 →
      (∑ s, y s * pOf A s x) ^ 2 + (∑ s, J.mulVec y s * pOf A s x) ^ 2 +
      3 * ip y y * (∑ s, pOf A s x ^ 2) -
      4 * (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) -
      4 * ip x x * (∑ i, (MOf A y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = 0)
    {y z : V10} (hy : ip y y = 1) (hyz : ip y z = 0) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (MOf A y * MOf A y + sgn • MOf A y) * MOf A z * (MOf A y * MOf A y + sgn • MOf A y) = 0 := by
  let Py : M21 := MOf A y * MOf A y
  let Qs : M21 := Py + sgn • MOf A y
  have hPyT : Py.transpose = Py := proj_symm hAsymm y
  have hQsT : Qs.transpose = Qs := by
    simp only [Qs, transpose_add, transpose_smul, hPyT, MOf_symm hAsymm y]
  have hPy3 : MOf A y * Py = MOf A y := by
    have h := hM3 y; rw [hy, one_smul] at h; simpa only [Py, Matrix.mul_assoc] using h
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
  have hMyQs : MOf A y * Qs = sgn • Qs := by
    simp only [Qs, mul_add, mul_smul_comm, hPy3, Py]
    rw [smul_add, smul_smul, hsgn2, one_smul, add_comm]
  have hPyQs : Py * Qs = Qs := by
    calc Py * Qs = MOf A y * (MOf A y * Qs) := by simp only [Py, Matrix.mul_assoc]
      _ = MOf A y * (sgn • Qs) := by rw [hMyQs]
      _ = sgn • (MOf A y * Qs) := by rw [mul_smul_comm]
      _ = sgn • (sgn • Qs) := by rw [hMyQs]
      _ = Qs := by rw [smul_smul, hsgn2, one_smul]
  have hBsymm : (Qs * MOf A z * Qs).transpose = Qs * MOf A z * Qs := by
    rw [transpose_mul, transpose_mul, hQsT, MOf_symm hAsymm z, Matrix.mul_assoc]
  apply eq_zero_of_ip_mulVec_self_zero hBsymm
  intro u
  let x : V21 := Qs.mulVec u
  have hMyx : (MOf A y).mulVec x = sgn • x := by
    simp only [x, mulVec_mulVec, hMyQs, smul_mulVec]
  have hPyx : Py.mulVec x = x := by
    simp only [x, mulVec_mulVec, hPyQs]
  have hxe : ip e x = 0 := by
    rw [← hPyx]; change ip e ((MOf A y * MOf A y).mulVec x) = 0
    rw [← mulVec_mulVec]; exact ip_e_MOf hAsymm hAe y _
  have hMJyx : ip x ((MOf A (J.mulVec y)).mulVec x) = 0 := by
    have ha := congrArg (fun M : M21 => ip x (M.mulVec x)) (hManticomm y)
    simp only [add_mulVec, zero_mulVec, ip_add_right, ip_zero_right] at ha
    have ht1 : ip x ((MOf A y * MOf A (J.mulVec y)).mulVec x) =
        sgn * ip x ((MOf A (J.mulVec y)).mulVec x) := by
      rw [← mulVec_mulVec, ← ip_mulVec_symm (MOf_symm hAsymm y), hMyx, ip_smul_left]
    have ht2 : ip x ((MOf A (J.mulVec y) * MOf A y).mulVec x) =
        sgn * ip x ((MOf A (J.mulVec y)).mulVec x) := by
      rw [← mulVec_mulVec, hMyx, mulVec_smul, ip_smul_right]
    rw [ht1, ht2] at ha
    rcases hsgn with rfl | rfl <;> linarith
  have hOT := hOT42 y x hxe
  have h1 : ∑ s, y s * pOf A s x = sgn * ip x x := by
    rw [sum_y_pOf, hMyx, ip_smul_right]
  have h2 : ∑ s, J.mulVec y s * pOf A s x = 0 := by rw [sum_y_pOf, hMJyx]
  have h3 : (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) =
      ∑ s, pOf A s x ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsi : (∑ i, (A s).mulVec x i * Py.mulVec x i) = pOf A s x := by
      rw [hPyx, pOf_eq_ip, ip_comm]; rfl
    change pOf A s x * (∑ i, (A s).mulVec x i * Py.mulVec x i) = pOf A s x ^ 2
    rw [hsi, sq]
  have h4 : (∑ i, (MOf A y).mulVec x i ^ 2) = ip x x := by
    have : ∀ i, (MOf A y).mulVec x i ^ 2 = x i * x i := fun i => by
      rw [hMyx, Pi.smul_apply, smul_eq_mul]; rcases hsgn with rfl | rfl <;> ring
    simp only [this]; rfl
  have h5 : (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = ∑ s, pOf A s x ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsi : (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) = sgn * pOf A s x := by
      have : ∀ i, (A s).mulVec x i * (MOf A y).mulVec x i = sgn * (x i * (A s).mulVec x i) := fun i => by
        rw [hMyx, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, ← Finset.mul_sum, pOf_eq_ip]; rfl
    rw [hsi]; rcases hsgn with rfl | rfl <;> ring
  rw [h1, h2, hy, h3, h4, h5] at hOT
  have hsq : ∑ s, pOf A s x ^ 2 = (ip x x) ^ 2 := by
    rcases hsgn with rfl | rfl <;> nlinarith
  have hdiff : ∑ s, (pOf A s x - (sgn * ip x x) * y s) ^ 2 = 0 := by
    have hexp : ∑ s, (pOf A s x - (sgn * ip x x) * y s) ^ 2 =
        (∑ s, pOf A s x ^ 2) - 2 * (sgn * ip x x) * (∑ s, y s * pOf A s x) +
        (sgn * ip x x) ^ 2 * ip y y := by
      have hterm : ∀ s, (pOf A s x - (sgn * ip x x) * y s) ^ 2 =
          pOf A s x ^ 2 - 2 * (sgn * ip x x) * (y s * pOf A s x) + (sgn * ip x x) ^ 2 * (y s * y s) :=
        fun s => by ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    rw [hexp, hsq, h1, hy]
    rcases hsgn with rfl | rfl <;> ring
  have hpeq : ∀ s, pOf A s x = (sgn * ip x x) * y s := fun s => by
    have hs : (pOf A s x - (sgn * ip x x) * y s) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hdiff s (Finset.mem_univ s)
    linarith [sq_eq_zero_iff.mp hs]
  have hxMz : ip x ((MOf A z).mulVec x) = 0 := by
    rw [← sum_y_pOf]
    have : ∑ s, z s * pOf A s x = (sgn * ip x x) * ip y z := by
      simp only [hpeq, ip, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, hyz, mul_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← ip_mulVec_symm hQsT]
  exact hxMz

private lemma proj_MOf_proj_zero
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    (hAe : ∀ s, (A s).mulVec e = 0)
    (hManticomm : ∀ y, MOf A y * MOf A (J.mulVec y) + MOf A (J.mulVec y) * MOf A y = 0)
    (hOT42 : ∀ y x, ip e x = 0 →
      (∑ s, y s * pOf A s x) ^ 2 + (∑ s, J.mulVec y s * pOf A s x) ^ 2 +
      3 * ip y y * (∑ s, pOf A s x ^ 2) -
      4 * (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) -
      4 * ip x x * (∑ i, (MOf A y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = 0)
    (hDec : ∀ y z, ip y y = 1 → ip y z = 0 → ip (J.mulVec y) z = 0 →
      (MOf A y * MOf A y - MOf A y) * MOf A z * (MOf A y * MOf A y + MOf A y) = 0)
    {y z : V10} (hy : ip y y = 1) (hyz : ip y z = 0) (hJyz : ip (J.mulVec y) z = 0) :
    (MOf A y * MOf A y) * MOf A z * (MOf A y * MOf A y) = 0 := by
  let Py := MOf A y * MOf A y
  let Qp := Py + MOf A y
  let Qm := Py - MOf A y
  have hpp : Qp * MOf A z * Qp = 0 := by
    simpa only [Qp, Py, one_smul] using pm_proj_MOf_zero hAsymm hM3 hAe hManticomm hOT42 hy hyz 1 (Or.inl rfl)
  have hmm : Qm * MOf A z * Qm = 0 := by
    have h := pm_proj_MOf_zero hAsymm hM3 hAe hManticomm hOT42 hy hyz (-1) (Or.inr rfl)
    simpa only [Qm, Py, neg_smul, one_smul, ← sub_eq_add_neg] using h
  have hmp : Qm * MOf A z * Qp = 0 := hDec y z hy hyz hJyz
  have hpm : Qp * MOf A z * Qm = 0 := by
    have h := congrArg Matrix.transpose hmp
    rw [transpose_mul, transpose_mul, MOf_symm hAsymm z, transpose_zero] at h
    have hQpT : Qp.transpose = Qp := by
      simp only [Qp, Py, transpose_add, proj_symm hAsymm y, MOf_symm hAsymm y]
    have hQmT : Qm.transpose = Qm := by
      simp only [Qm, Py, transpose_sub, proj_symm hAsymm y, MOf_symm hAsymm y]
    rw [hQpT, hQmT, ← Matrix.mul_assoc] at h
    exact h
  have hsum : (Qp + Qm) * MOf A z * (Qp + Qm) = 0 := by
    calc (Qp + Qm) * MOf A z * (Qp + Qm)
        = Qp * MOf A z * Qp + Qp * MOf A z * Qm + (Qm * MOf A z * Qp + Qm * MOf A z * Qm) := by
            simp only [add_mul, mul_add]; abel
      _ = 0 := by rw [hpp, hpm, hmp, hmm, add_zero, add_zero]
  have h2Py : Qp + Qm = (2 : ℝ) • Py := by
    ext i j; simp only [Qp, Qm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h2Py, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul] at hsum
  have h4 : ((4 : ℝ) • (Py * MOf A z * Py)) = 0 := by
    have h22 : (2 : ℝ) * 2 = 4 := by ring
    rwa [h22] at hsum
  ext i j
  have hij := congrArg (fun M : M21 => M i j) h4
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
  change (Py * MOf A z * Py) i j = 0
  linarith

private lemma proj_MOf_swap {Py Mz : M21} (h1 : (1 - Py) * Mz * (1 - Py) = 0)
    (h2 : Py * Mz * Py = 0) :
    Py * Mz = Mz * (1 - Py) ∧ Mz * Py = (1 - Py) * Mz := by
  have h3 : Mz - Py * Mz - Mz * Py = 0 := by
    calc Mz - Py * Mz - Mz * Py
        = (1 - Py) * Mz * (1 - Py) - Py * Mz * Py := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]; abel
      _ = 0 := by rw [h1, h2, sub_zero]
  have h4 : Py * Mz + Mz * Py = Mz := by
    ext i j
    have hij := congrArg (fun M : M21 => M i j) h3
    simp only [Matrix.sub_apply, Matrix.zero_apply] at hij
    simp only [Matrix.add_apply]
    linarith
  constructor
  · calc Py * Mz = Mz - Mz * Py := by
          ext i j; have := congrArg (fun M : M21 => M i j) h4; simp only [Matrix.add_apply] at this
          simp only [Matrix.sub_apply]; linarith
      _ = Mz * (1 - Py) := by rw [mul_sub, mul_one]
  · calc Mz * Py = Mz - Py * Mz := by
          ext i j; have := congrArg (fun M : M21 => M i j) h4; simp only [Matrix.add_apply] at this
          simp only [Matrix.sub_apply]; linarith
      _ = (1 - Py) * Mz := by rw [sub_mul, one_mul]

private lemma proj_comm_and_trace {Py Mz : M21} (hswap : Py * Mz = Mz * (1 - Py))
    (hswap2 : Mz * Py = (1 - Py) * Mz) (htr : (Mz * Mz).trace = 12) :
    Py * (Mz * Mz) = (Mz * Mz) * Py ∧ (Py * (Mz * Mz)).trace = 6 := by
  have hcomm : Py * (Mz * Mz) = (Mz * Mz) * Py := by
    calc Py * (Mz * Mz) = (Py * Mz) * Mz := by rw [Matrix.mul_assoc]
      _ = Mz * (1 - Py) * Mz := by rw [hswap]
      _ = Mz * ((1 - Py) * Mz) := by rw [Matrix.mul_assoc]
      _ = Mz * (Mz * Py) := by rw [hswap2]
      _ = (Mz * Mz) * Py := by rw [Matrix.mul_assoc]
  have htr_eq : (Py * (Mz * Mz)).trace = ((1 - Py) * (Mz * Mz)).trace := by
    calc (Py * (Mz * Mz)).trace = ((Py * Mz) * Mz).trace := by rw [Matrix.mul_assoc]
      _ = ((Mz * (1 - Py)) * Mz).trace := by rw [hswap]
      _ = (Mz * ((1 - Py) * Mz)).trace := by rw [Matrix.mul_assoc]
      _ = (((1 - Py) * Mz) * Mz).trace := Matrix.trace_mul_comm Mz ((1 - Py) * Mz)
      _ = ((1 - Py) * (Mz * Mz)).trace := by rw [Matrix.mul_assoc]
  rw [sub_mul, one_mul, Matrix.trace_sub, htr] at htr_eq
  exact ⟨hcomm, by linarith⟩

end OffDiagonalAndCommutation

section DimensionCollapse

private def Qbit (P : Fin 5 → M21) (b : Bool) (p : Fin 5) : M21 :=
  if b then P p else 1 - P p

private lemma Qbit_symm {P : Fin 5 → M21} (hT : ∀ p, (P p).transpose = P p)
    (b : Bool) (p : Fin 5) : (Qbit P b p).transpose = Qbit P b p := by
  cases b <;> simp only [Qbit, ↓reduceIte, Bool.false_eq_true, transpose_sub, transpose_one, hT]

private lemma Qbit_idemp {P : Fin 5 → M21} (hI : ∀ p, P p * P p = P p)
    (b : Bool) (p : Fin 5) : Qbit P b p * Qbit P b p = Qbit P b p := by
  cases b
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hI]
    abel
  · simp only [Qbit, ↓reduceIte, hI]

private lemma Qbit_mul_other {P : Fin 5 → M21} (hI : ∀ p, P p * P p = P p)
    (b1 b2 : Bool) (p : Fin 5) (h : b1 ≠ b2) : Qbit P b1 p * Qbit P b2 p = 0 := by
  cases b1 <;> cases b2
  · exact absurd rfl h
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul, hI, sub_self]
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, hI, sub_self]
  · exact absurd rfl h

private lemma Qbit_comm {P : Fin 5 → M21} (hcomm : ∀ p q, P p * P q = P q * P p)
    (b1 b2 : Bool) (p q : Fin 5) : Qbit P b1 p * Qbit P b2 q = Qbit P b2 q * Qbit P b1 p := by
  cases b1 <;> cases b2
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hcomm p q]
    abel
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hcomm p q]
  · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hcomm p q]
  · simp only [Qbit, ↓reduceIte, hcomm p q]

private lemma Qbit_comm_Pe {P : Fin 5 → M21} {Pe : M21}
    (hPe_comm : ∀ p, P p * Pe = Pe * P p) (b : Bool) (p : Fin 5) :
    Qbit P b p * Pe = Pe * Qbit P b p := by
  cases b <;>
    simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, one_mul, mul_one, hPe_comm p]

private lemma comm_symm_idemp_mul {X Y : M21}
    (hXT : X.transpose = X) (hXI : X * X = X)
    (hYT : Y.transpose = Y) (hYI : Y * Y = Y) (hXY : X * Y = Y * X) :
    (X * Y).transpose = X * Y ∧ (X * Y) * (X * Y) = X * Y := by
  refine ⟨by rw [transpose_mul, hXT, hYT, hXY], ?_⟩
  calc (X * Y) * (X * Y) = X * (Y * X) * Y := by simp only [Matrix.mul_assoc]
    _ = X * (X * Y) * Y := by rw [← hXY]
    _ = (X * X) * (Y * Y) := by simp only [Matrix.mul_assoc]
    _ = X * Y := by rw [hXI, hYI]

private def Emat (P : Fin 5 → M21) (Pe : M21) (S : Finset (Fin 5)) : M21 :=
  Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
    Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
    Qbit P (decide ((4 : Fin 5) ∈ S)) 4

private lemma Emat_symm_idemp {P : Fin 5 → M21} {Pe : M21}
    (hT : ∀ p, (P p).transpose = P p) (hI : ∀ p, P p * P p = P p)
    (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPeT : Pe.transpose = Pe) (hPeI : Pe * Pe = Pe) (hPe_comm : ∀ p, P p * Pe = Pe * P p)
    (S : Finset (Fin 5)) :
    (Emat P Pe S).transpose = Emat P Pe S ∧ Emat P Pe S * Emat P Pe S = Emat P Pe S := by
  have hc0 : Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 = Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Pe :=
    (Qbit_comm_Pe hPe_comm _ 0).symm
  have h0 := comm_symm_idemp_mul hPeT hPeI (Qbit_symm hT _ 0) (Qbit_idemp hI _ 0) hc0
  have hc1 : (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0) * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 =
      Qbit P (decide ((1 : Fin 5) ∈ S)) 1 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0) := by
    rw [Matrix.mul_assoc, Qbit_comm hcomm, ← Matrix.mul_assoc, ← Qbit_comm_Pe hPe_comm, Matrix.mul_assoc]
  have h1 := comm_symm_idemp_mul h0.1 h0.2 (Qbit_symm hT _ 1) (Qbit_idemp hI _ 1) hc1
  have hc2 : (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1) *
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2 =
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2 *
      (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1) := by
    rw [Matrix.mul_assoc, Qbit_comm hcomm _ _ 1 2, ← Matrix.mul_assoc,
      Matrix.mul_assoc Pe, Qbit_comm hcomm _ _ 0 2, ← Matrix.mul_assoc Pe,
      ← Qbit_comm_Pe hPe_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pe]
  have h2 := comm_symm_idemp_mul h1.1 h1.2 (Qbit_symm hT _ 2) (Qbit_idemp hI _ 2) hc2
  have hc3 : (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2) * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 =
      Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
      (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2) := by
    rw [Matrix.mul_assoc, Qbit_comm hcomm _ _ 2 3, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Pe * _), Qbit_comm hcomm _ _ 1 3, ← Matrix.mul_assoc (Pe * _),
      Matrix.mul_assoc Pe, Qbit_comm hcomm _ _ 0 3, ← Matrix.mul_assoc Pe,
      ← Qbit_comm_Pe hPe_comm]
    simp only [Matrix.mul_assoc]
  have h3 := comm_symm_idemp_mul h2.1 h2.2 (Qbit_symm hT _ 3) (Qbit_idemp hI _ 3) hc3
  have hc4 : (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3) *
      Qbit P (decide ((4 : Fin 5) ∈ S)) 4 =
      Qbit P (decide ((4 : Fin 5) ∈ S)) 4 *
      (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
      Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3) := by
    rw [Matrix.mul_assoc, Qbit_comm hcomm _ _ 3 4, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Pe * _ * _), Qbit_comm hcomm _ _ 2 4, ← Matrix.mul_assoc (Pe * _ * _),
      Matrix.mul_assoc (Pe * _), Qbit_comm hcomm _ _ 1 4, ← Matrix.mul_assoc (Pe * _),
      Matrix.mul_assoc Pe, Qbit_comm hcomm _ _ 0 4, ← Matrix.mul_assoc Pe,
      ← Qbit_comm_Pe hPe_comm]
    simp only [Matrix.mul_assoc]
  exact comm_symm_idemp_mul h3.1 h3.2 (Qbit_symm hT _ 4) (Qbit_idemp hI _ 4) hc4

private lemma P_mul_Emat {P : Fin 5 → M21} {Pe : M21}
    (hI : ∀ p, P p * P p = P p) (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPe_comm : ∀ p, P p * Pe = Pe * P p) (r : Fin 5) (S : Finset (Fin 5)) :
    P r * Emat P Pe S = if r ∈ S then Emat P Pe S else 0 := by
  have hQ : ∀ (p : Fin 5) (b : Bool), P p * Qbit P b p = if b then Qbit P b p else 0 := fun p b => by
    cases b
    · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, hI p, sub_self]
    · simp only [Qbit, ↓reduceIte, hI p]
  have hpass : ∀ (p q : Fin 5) (b : Bool), P p * Qbit P b q = Qbit P b q * P p := fun p q b =>
    Qbit_comm hcomm true b p q
  fin_cases r
  · simp only [Emat, Fin.zero_eta, Fin.isValue]
    calc P 0 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
        = Pe * (P 0 * Qbit P (decide ((0 : Fin 5) ∈ S)) 0) * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
            simp only [← Matrix.mul_assoc]; rw [hPe_comm 0]
      _ = _ := by rw [hQ 0]; by_cases h : (0 : Fin 5) ∈ S <;> simp [h]
  · simp only [Emat, Fin.mk_one, Fin.isValue]
    calc P 1 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
        = Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * (P 1 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1) *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
            simp only [← Matrix.mul_assoc]; rw [hPe_comm 1, Matrix.mul_assoc Pe, hpass 1 0, ← Matrix.mul_assoc]
      _ = _ := by rw [hQ 1]; by_cases h : (1 : Fin 5) ∈ S <;> simp [h]
  · simp only [Emat, Fin.reduceFinMk, Fin.isValue]
    calc P 2 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
        = Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          (P 2 * Qbit P (decide ((2 : Fin 5) ∈ S)) 2) * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
            simp only [← Matrix.mul_assoc]
            rw [hPe_comm 2, Matrix.mul_assoc Pe, hpass 2 0, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _), hpass 2 1, ← Matrix.mul_assoc]
      _ = _ := by rw [hQ 2]; by_cases h : (2 : Fin 5) ∈ S <;> simp [h]
  · simp only [Emat, Fin.reduceFinMk, Fin.isValue]
    calc P 3 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
        = Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * (P 3 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3) *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
            simp only [← Matrix.mul_assoc]
            rw [hPe_comm 3, Matrix.mul_assoc Pe, hpass 3 0, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _), hpass 3 1, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _ * _), hpass 3 2, ← Matrix.mul_assoc]
      _ = _ := by rw [hQ 3]; by_cases h : (3 : Fin 5) ∈ S <;> simp [h]
  · simp only [Emat, Fin.reduceFinMk, Fin.isValue]
    calc P 4 * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
        = Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
          Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
          (P 4 * Qbit P (decide ((4 : Fin 5) ∈ S)) 4) := by
            simp only [← Matrix.mul_assoc]
            rw [hPe_comm 4, Matrix.mul_assoc Pe, hpass 4 0, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _), hpass 4 1, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _ * _), hpass 4 2, ← Matrix.mul_assoc,
              Matrix.mul_assoc (Pe * _ * _ * _), hpass 4 3, ← Matrix.mul_assoc]
      _ = _ := by rw [hQ 4]; by_cases h : (4 : Fin 5) ∈ S <;> simp [h]

private lemma Emat_mul_Emat {P : Fin 5 → M21} {Pe : M21}
    (hI : ∀ p, P p * P p = P p) (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPeI : Pe * Pe = Pe) (hPe_comm : ∀ p, P p * Pe = Pe * P p)
    (S T : Finset (Fin 5)) :
    Emat P Pe S * Emat P Pe T = if S = T then Emat P Pe S else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    have hPe_left : Pe * Emat P Pe S = Emat P Pe S := by
      simp only [Emat, ← Matrix.mul_assoc, hPeI]
    have hQmul : ∀ (r : Fin 5) (b : Bool),
        Qbit P b r * Emat P Pe S = if b = decide (r ∈ S) then Emat P Pe S else 0 := fun r b => by
      cases b
      · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul,
          P_mul_Emat hI hcomm hPe_comm r S]
        by_cases hr : r ∈ S <;> simp [hr]
      · simp only [Qbit, ↓reduceIte, P_mul_Emat hI hcomm hPe_comm r S]
        by_cases hr : r ∈ S <;> simp [hr]
    conv_lhs => arg 1; unfold Emat
    simp only [Matrix.mul_assoc]
    rw [hQmul 4 _, if_pos rfl, hQmul 3 _, if_pos rfl, hQmul 2 _, if_pos rfl,
      hQmul 1 _, if_pos rfl, hQmul 0 _, if_pos rfl, hPe_left]
  · rw [if_neg hST]
    have hne : ∃ r : Fin 5, r ∈ S ↔ r ∉ T := by
      by_contra hall
      apply hST
      ext r
      by_cases hrS : r ∈ S <;> by_cases hrT : r ∈ T
      · simp [hrS, hrT]
      · exfalso; exact hall ⟨r, by simp [hrS, hrT]⟩
      · exfalso; exact hall ⟨r, by simp [hrS, hrT]⟩
      · simp [hrS, hrT]
    obtain ⟨r, hr⟩ := hne
    have hEcomm : ∀ X : M21, (P r * Emat P Pe S) * X = P r * (Emat P Pe S * X) := fun _ =>
      Matrix.mul_assoc _ _ _
    by_cases hrS : r ∈ S
    · have hrT : r ∉ T := hr.mp hrS
      have h1 : P r * Emat P Pe S = Emat P Pe S := by
        rw [P_mul_Emat hI hcomm hPe_comm r S, if_pos hrS]
      have h2 : P r * Emat P Pe T = 0 := by
        rw [P_mul_Emat hI hcomm hPe_comm r T, if_neg hrT]
      have hPcommS : Emat P Pe S * P r = P r * Emat P Pe S := by
        have hpass : ∀ (b : Bool) (q : Fin 5), Qbit P b q * P r = P r * Qbit P b q := fun b q =>
          Qbit_comm hcomm b true q r
        simp only [Emat]
        rw [Matrix.mul_assoc, hpass _ 4, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _ * _ * _), hpass _ 3, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _ * _), hpass _ 2, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _), hpass _ 1, ← Matrix.mul_assoc,
          Matrix.mul_assoc Pe, hpass _ 0, ← Matrix.mul_assoc, ← hPe_comm r]
        simp only [Matrix.mul_assoc]
      calc Emat P Pe S * Emat P Pe T
          = (P r * Emat P Pe S) * Emat P Pe T := by rw [h1]
        _ = (Emat P Pe S * P r) * Emat P Pe T := by rw [hPcommS]
        _ = Emat P Pe S * (P r * Emat P Pe T) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [h2, mul_zero]
    · have hrT : r ∈ T := by
        by_contra hnotT; exact hrS (hr.mpr hnotT)
      have h1 : P r * Emat P Pe S = 0 := by
        rw [P_mul_Emat hI hcomm hPe_comm r S, if_neg hrS]
      have h2 : P r * Emat P Pe T = Emat P Pe T := by
        rw [P_mul_Emat hI hcomm hPe_comm r T, if_pos hrT]
      have hPcommS : Emat P Pe S * P r = P r * Emat P Pe S := by
        have hpass : ∀ (b : Bool) (q : Fin 5), Qbit P b q * P r = P r * Qbit P b q := fun b q =>
          Qbit_comm hcomm b true q r
        simp only [Emat]
        rw [Matrix.mul_assoc, hpass _ 4, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _ * _ * _), hpass _ 3, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _ * _), hpass _ 2, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Pe * _), hpass _ 1, ← Matrix.mul_assoc,
          Matrix.mul_assoc Pe, hpass _ 0, ← Matrix.mul_assoc, ← hPe_comm r]
        simp only [Matrix.mul_assoc]
      calc Emat P Pe S * Emat P Pe T
          = Emat P Pe S * (P r * Emat P Pe T) := by rw [h2]
        _ = (Emat P Pe S * P r) * Emat P Pe T := (Matrix.mul_assoc _ _ _).symm
        _ = (P r * Emat P Pe S) * Emat P Pe T := by rw [hPcommS]
        _ = 0 := by rw [h1, zero_mul]

private def finset5EquivBools : Finset (Fin 5) ≃ Bool × Bool × Bool × Bool × Bool where
  toFun S := (decide ((0 : Fin 5) ∈ S), decide ((1 : Fin 5) ∈ S), decide ((2 : Fin 5) ∈ S),
    decide ((3 : Fin 5) ∈ S), decide ((4 : Fin 5) ∈ S))
  invFun b :=
    Finset.univ.filter fun i : Fin 5 =>
      (if i = 0 then b.1 else if i = 1 then b.2.1 else if i = 2 then b.2.2.1
       else if i = 3 then b.2.2.2.1 else b.2.2.2.2) = true
  left_inv S := by
    ext i
    fin_cases i <;> simp
  right_inv b := by
    rcases b with ⟨b0, b1, b2, b3, b4⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma sum_Emat_cond (P : Fin 5 → M21) (Pe : M21) (c : Fin 5 → Bool → Prop)
    [∀ i b, Decidable (c i b)] :
    (∑ S : Finset (Fin 5),
      if c 0 (decide ((0 : Fin 5) ∈ S)) ∧ c 1 (decide ((1 : Fin 5) ∈ S)) ∧
         c 2 (decide ((2 : Fin 5) ∈ S)) ∧ c 3 (decide ((3 : Fin 5) ∈ S)) ∧
         c 4 (decide ((4 : Fin 5) ∈ S))
      then Emat P Pe S else 0) =
    Pe * (∑ b : Bool, if c 0 b then Qbit P b 0 else 0) *
      (∑ b : Bool, if c 1 b then Qbit P b 1 else 0) *
      (∑ b : Bool, if c 2 b then Qbit P b 2 else 0) *
      (∑ b : Bool, if c 3 b then Qbit P b 3 else 0) *
      (∑ b : Bool, if c 4 b then Qbit P b 4 else 0) := by
  let G : Bool × Bool × Bool × Bool × Bool → M21 := fun b =>
    if c 0 b.1 ∧ c 1 b.2.1 ∧ c 2 b.2.2.1 ∧ c 3 b.2.2.2.1 ∧ c 4 b.2.2.2.2
    then Pe * Qbit P b.1 0 * Qbit P b.2.1 1 * Qbit P b.2.2.1 2 * Qbit P b.2.2.2.1 3 * Qbit P b.2.2.2.2 4
    else 0
  have h1 : (∑ S : Finset (Fin 5),
      if c 0 (decide ((0 : Fin 5) ∈ S)) ∧ c 1 (decide ((1 : Fin 5) ∈ S)) ∧
         c 2 (decide ((2 : Fin 5) ∈ S)) ∧ c 3 (decide ((3 : Fin 5) ∈ S)) ∧
         c 4 (decide ((4 : Fin 5) ∈ S))
      then Emat P Pe S else 0) = ∑ b, G b :=
    Fintype.sum_equiv finset5EquivBools _ G fun _ => rfl
  rw [h1]
  simp only [G, Fintype.sum_prod_type]
  have hsplit : ∀ (b0 b1 b2 b3 b4 : Bool),
      (if c 0 b0 ∧ c 1 b1 ∧ c 2 b2 ∧ c 3 b3 ∧ c 4 b4 then
        Pe * Qbit P b0 0 * Qbit P b1 1 * Qbit P b2 2 * Qbit P b3 3 * Qbit P b4 4 else 0) =
      Pe * (if c 0 b0 then Qbit P b0 0 else 0) * (if c 1 b1 then Qbit P b1 1 else 0) *
        (if c 2 b2 then Qbit P b2 2 else 0) * (if c 3 b3 then Qbit P b3 3 else 0) *
        (if c 4 b4 then Qbit P b4 4 else 0) := fun b0 b1 b2 b3 b4 => by
    by_cases h0 : c 0 b0 <;> by_cases h1 : c 1 b1 <;> by_cases h2 : c 2 b2 <;>
      by_cases h3 : c 3 b3 <;> by_cases h4 : c 4 b4 <;>
      simp [h0, h1, h2, h3, h4]
  simp_rw [hsplit]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]

private lemma sum_Qbit_true_cond (P : Fin 5 → M21) (i : Fin 5) (p : Prop) [Decidable p] :
    (∑ b : Bool, if (p → b = true) then Qbit P b i else 0) = if p then P i else 1 := by
  by_cases hp : p
  · simp [hp, Qbit]
  · simp [hp, Qbit]

private lemma sum_Qbit_false_cond (P : Fin 5 → M21) (i : Fin 5) (p : Prop) [Decidable p] :
    (∑ b : Bool, if (p → b = false) then Qbit P b i else 0) = if p then 1 - P i else 1 := by
  by_cases hp : p
  · simp [hp, Qbit]
  · simp [hp, Qbit]

private lemma sum_Emat_all (P : Fin 5 → M21) (Pe : M21) :
    ∑ S : Finset (Fin 5), Emat P Pe S = Pe := by
  have h := sum_Emat_cond P Pe (fun _ _ => True)
  simp only [and_self, ↓reduceIte] at h
  rw [h]
  have h1 : ∀ i : Fin 5, (∑ b : Bool, Qbit P b i) = 1 := fun i => by simp [Qbit]
  simp only [h1, mul_one]

private lemma sum_Emat_mem (P : Fin 5 → M21) (Pe : M21) (hPe : ∀ p, Pe * P p = P p) (r : Fin 5) :
    (∑ S : Finset (Fin 5), if r ∈ S then Emat P Pe S else 0) = P r := by
  have h := sum_Emat_cond P Pe (fun i b => i = r → b = true)
  have heq : ∀ S : Finset (Fin 5),
      (if ((0 : Fin 5) = r → decide ((0 : Fin 5) ∈ S) = true) ∧
          ((1 : Fin 5) = r → decide ((1 : Fin 5) ∈ S) = true) ∧
          ((2 : Fin 5) = r → decide ((2 : Fin 5) ∈ S) = true) ∧
          ((3 : Fin 5) = r → decide ((3 : Fin 5) ∈ S) = true) ∧
          ((4 : Fin 5) = r → decide ((4 : Fin 5) ∈ S) = true)
        then Emat P Pe S else 0) =
      (if r ∈ S then Emat P Pe S else 0) := fun S => by
    fin_cases r <;> simp
  simp_rw [heq] at h
  rw [h]
  simp_rw [sum_Qbit_true_cond]
  fin_cases r <;> simp [hPe]

private lemma sum_Emat_mem_pair (P : Fin 5 → M21) (Pe : M21)
    (hPe : ∀ p, Pe * P p = P p) {p q : Fin 5} (hpq : p < q) :
    (∑ S : Finset (Fin 5), if p ∈ S ∧ q ∈ S then Emat P Pe S else 0) = P p * P q := by
  have h := sum_Emat_cond P Pe (fun i b => (i = p ∨ i = q) → b = true)
  have heq : ∀ S : Finset (Fin 5),
      (if (((0 : Fin 5) = p ∨ (0 : Fin 5) = q) → decide ((0 : Fin 5) ∈ S) = true) ∧
          (((1 : Fin 5) = p ∨ (1 : Fin 5) = q) → decide ((1 : Fin 5) ∈ S) = true) ∧
          (((2 : Fin 5) = p ∨ (2 : Fin 5) = q) → decide ((2 : Fin 5) ∈ S) = true) ∧
          (((3 : Fin 5) = p ∨ (3 : Fin 5) = q) → decide ((3 : Fin 5) ∈ S) = true) ∧
          (((4 : Fin 5) = p ∨ (4 : Fin 5) = q) → decide ((4 : Fin 5) ∈ S) = true)
        then Emat P Pe S else 0) =
      (if p ∈ S ∧ q ∈ S then Emat P Pe S else 0) := fun S => by
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢
  simp_rw [heq] at h
  rw [h]
  simp_rw [sum_Qbit_true_cond]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> simp [hPe]

private lemma sum_Emat_not_mem_pair (P : Fin 5 → M21) (Pe : M21) {p q : Fin 5} (hpq : p < q) :
    (∑ S : Finset (Fin 5), if p ∉ S ∧ q ∉ S then Emat P Pe S else 0) =
      Pe * (1 - P p) * (1 - P q) := by
  have h := sum_Emat_cond P Pe (fun i b => (i = p ∨ i = q) → b = false)
  have heq : ∀ S : Finset (Fin 5),
      (if (((0 : Fin 5) = p ∨ (0 : Fin 5) = q) → decide ((0 : Fin 5) ∈ S) = false) ∧
          (((1 : Fin 5) = p ∨ (1 : Fin 5) = q) → decide ((1 : Fin 5) ∈ S) = false) ∧
          (((2 : Fin 5) = p ∨ (2 : Fin 5) = q) → decide ((2 : Fin 5) ∈ S) = false) ∧
          (((3 : Fin 5) = p ∨ (3 : Fin 5) = q) → decide ((3 : Fin 5) ∈ S) = false) ∧
          (((4 : Fin 5) = p ∨ (4 : Fin 5) = q) → decide ((4 : Fin 5) ∈ S) = false)
        then Emat P Pe S else 0) =
      (if p ∉ S ∧ q ∉ S then Emat P Pe S else 0) := fun S => by
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢
  simp_rw [heq] at h
  rw [h]
  simp_rw [sum_Qbit_false_cond]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢

private lemma Emat_eq_zero_of_card_ne_three {P : Fin 5 → M21} {Pe : M21}
    (hT : ∀ p, (P p).transpose = P p) (hI : ∀ p, P p * P p = P p)
    (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPtr : ∀ p, (P p).trace = 12) (hP2tr : ∀ p q, p ≠ q → (P p * P q).trace = 6)
    (hPeT : Pe.transpose = Pe) (hPeI : Pe * Pe = Pe) (hPetr : Pe.trace = 20)
    (hPe_mul : ∀ p, Pe * P p = P p) (hPe_comm : ∀ p, P p * Pe = Pe * P p)
    (S : Finset (Fin 5)) (hS : S.card ≠ 3) : Emat P Pe S = 0 := by
  have hsum0 : ∑ T : Finset (Fin 5), (Emat P Pe T).trace = 20 := by
    rw [← Matrix.trace_sum, sum_Emat_all, hPetr]
  have hsum1 : ∑ T : Finset (Fin 5), (T.card : ℝ) * (Emat P Pe T).trace = 60 := by
    have h1 : ∀ r : Fin 5, ∑ T : Finset (Fin 5), (if r ∈ T then (Emat P Pe T).trace else 0) = 12 := fun r => by
      have htr := congrArg Matrix.trace (sum_Emat_mem P Pe hPe_mul r)
      rw [Matrix.trace_sum, hPtr r] at htr
      have hite : ∀ T : Finset (Fin 5),
          (if r ∈ T then Emat P Pe T else 0).trace = if r ∈ T then (Emat P Pe T).trace else 0 := fun T => by
        split_ifs <;> simp
      simpa only [hite] using htr
    have htot : ∑ r : Fin 5, ∑ T : Finset (Fin 5), (if r ∈ T then (Emat P Pe T).trace else 0) = 60 := by
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_comm] at htot
    have hcard : ∀ T : Finset (Fin 5),
        (∑ r : Fin 5, if r ∈ T then (Emat P Pe T).trace else 0) = (T.card : ℝ) * (Emat P Pe T).trace := fun T => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    simpa only [hcard] using htot
  have hsum2 : ∑ T : Finset (Fin 5), ((T.card : ℝ) * ((T.card : ℝ) - 1)) * (Emat P Pe T).trace = 120 := by
    have hpair : ∀ p q : Fin 5, p ≠ q →
        ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) = 6 := fun p q hpq => by
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · have htr := congrArg Matrix.trace (sum_Emat_mem_pair P Pe hPe_mul hlt)
        rw [Matrix.trace_sum, hP2tr p q hpq] at htr
        have hite : ∀ T : Finset (Fin 5),
            (if p ∈ T ∧ q ∈ T then Emat P Pe T else 0).trace =
              if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0 := fun T => by
          split_ifs <;> simp
        simpa only [hite] using htr
      · have htr := congrArg Matrix.trace (sum_Emat_mem_pair P Pe hPe_mul hgt)
        rw [Matrix.trace_sum, hP2tr q p hpq.symm] at htr
        have hite : ∀ T : Finset (Fin 5),
            (if q ∈ T ∧ p ∈ T then Emat P Pe T else 0).trace =
              if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0 := fun T => by
          by_cases hp : p ∈ T <;> by_cases hq : q ∈ T <;> simp [hp, hq]
        simpa only [hite] using htr
    have htot : ∑ p : Fin 5, ∑ q : Fin 5,
        (if p ≠ q then ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) else 0) = 120 := by
      have hinner : ∀ p : Fin 5, (∑ q : Fin 5,
          if p ≠ q then ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) else 0) = 24 := fun p => by
        have hterm : ∀ q : Fin 5,
            (if p ≠ q then ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) else 0) =
              if p ≠ q then (6 : ℝ) else 0 := fun q => by
          by_cases h : p ≠ q
          · simp [h, hpair p q h]
          · simp [h]
        simp_rw [hterm]
        fin_cases p <;> simp [Fin.sum_univ_five] <;> ring
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hswap : (∑ p : Fin 5, ∑ q : Fin 5,
        if p ≠ q then ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) else 0) =
        ∑ T : Finset (Fin 5), ((T.card : ℝ) * ((T.card : ℝ) - 1)) * (Emat P Pe T).trace := by
      have h1 : ∀ p q : Fin 5,
          (if p ≠ q then ∑ T : Finset (Fin 5), (if p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) else 0) =
          ∑ T : Finset (Fin 5), (if p ≠ q ∧ p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) := fun p q => by
        by_cases h : p ≠ q <;> simp [h]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ p : Fin 5,
          (∑ q : Fin 5, ∑ T : Finset (Fin 5), if p ≠ q ∧ p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) =
          ∑ T : Finset (Fin 5), ∑ q : Fin 5, if p ≠ q ∧ p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0 :=
        fun p => Finset.sum_comm
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hcount : ∀ p : Fin 5,
          (∑ q : Fin 5, if p ≠ q ∧ p ∈ T ∧ q ∈ T then (Emat P Pe T).trace else 0) =
          if p ∈ T then ((T.card : ℝ) - 1) * (Emat P Pe T).trace else 0 := fun p => by
        by_cases hp : p ∈ T
        · simp only [hp, true_and, ↓reduceIte]
          have hf : (Finset.univ.filter fun q : Fin 5 => p ≠ q ∧ q ∈ T) = T.erase p := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_comm]
          rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_erase_of_mem hp, nsmul_eq_mul]
          have hpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨p, hp⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · simp [hp]
      simp_rw [hcount]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hquad : ∑ T : Finset (Fin 5), ((T.card : ℝ) - 3) ^ 2 * (Emat P Pe T).trace = 0 := by
    have hexp : ∀ T : Finset (Fin 5),
        ((T.card : ℝ) - 3) ^ 2 * (Emat P Pe T).trace =
        ((T.card : ℝ) * ((T.card : ℝ) - 1)) * (Emat P Pe T).trace -
          5 * ((T.card : ℝ) * (Emat P Pe T).trace) + 9 * (Emat P Pe T).trace := fun T => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum2, hsum1, hsum0]
    ring
  have hnonneg : ∀ T : Finset (Fin 5), 0 ≤ ((T.card : ℝ) - 3) ^ 2 * (Emat P Pe T).trace := fun T => by
    have hsi := Emat_symm_idemp hT hI hcomm hPeT hPeI hPe_comm T
    exact mul_nonneg (sq_nonneg _) (symm_idemp_trace_nonneg hsi.1 hsi.2)
  have hSterm : ((S.card : ℝ) - 3) ^ 2 * (Emat P Pe S).trace = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hnonneg T).mp hquad S (Finset.mem_univ S)
  have hne0 : ((S.card : ℝ) - 3) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h
    have h3 : (S.card : ℝ) = (3 : ℕ) := by push_cast; linarith
    exact hS (Nat.cast_injective h3)
  have htr0 : (Emat P Pe S).trace = 0 := (mul_eq_zero.mp hSterm).resolve_left hne0
  have hsi := Emat_symm_idemp hT hI hcomm hPeT hPeI hPe_comm S
  exact symm_idemp_eq_zero_of_trace_zero hsi.1 hsi.2 htr0

private def Epq (P : Fin 5 → M21) (Pe : M21) (p q : Fin 5) : M21 :=
  Emat P Pe (Finset.univ \ {p, q})

private lemma Epq_eq_closed {P : Fin 5 → M21} {Pe : M21}
    (hT : ∀ p, (P p).transpose = P p) (hI : ∀ p, P p * P p = P p)
    (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPtr : ∀ p, (P p).trace = 12) (hP2tr : ∀ p q, p ≠ q → (P p * P q).trace = 6)
    (hPeT : Pe.transpose = Pe) (hPeI : Pe * Pe = Pe) (hPetr : Pe.trace = 20)
    (hPe_mul : ∀ p, Pe * P p = P p) (hPe_comm : ∀ p, P p * Pe = Pe * P p)
    {p q : Fin 5} (hpq : p < q) :
    Epq P Pe p q = Pe * (1 - P p) * (1 - P q) := by
  have hsum := sum_Emat_not_mem_pair P Pe hpq
  have hsingle : ∀ S : Finset (Fin 5),
      (if p ∉ S ∧ q ∉ S then Emat P Pe S else 0) =
      if S = Finset.univ \ {p, q} then Epq P Pe p q else 0 := fun S => by
    by_cases hS : S = Finset.univ \ {p, q}
    · subst hS
      simp [Epq]
    · rw [if_neg hS]
      by_cases hnot : p ∉ S ∧ q ∉ S
      · rw [if_pos hnot]
        have hsub : S ⊂ Finset.univ \ {p, q} := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, hS⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
          rintro (rfl | rfl)
          · exact hnot.1 hr
          · exact hnot.2 hr
        have hcard_target : (Finset.univ \ ({p, q} : Finset (Fin 5))).card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hpq.ne]
        have hlt : S.card < 3 := by
          calc S.card < (Finset.univ \ ({p, q} : Finset (Fin 5))).card := Finset.card_lt_card hsub
            _ = 3 := hcard_target
        exact Emat_eq_zero_of_card_ne_three hT hI hcomm hPtr hP2tr hPeT hPeI hPetr hPe_mul hPe_comm S hlt.ne
      · rw [if_neg hnot]
  simp_rw [hsingle] at hsum
  simpa using hsum

private lemma Epq_trace {P : Fin 5 → M21} {Pe : M21}
    (hT : ∀ p, (P p).transpose = P p) (hI : ∀ p, P p * P p = P p)
    (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPtr : ∀ p, (P p).trace = 12) (hP2tr : ∀ p q, p ≠ q → (P p * P q).trace = 6)
    (hPeT : Pe.transpose = Pe) (hPeI : Pe * Pe = Pe) (hPetr : Pe.trace = 20)
    (hPe_mul : ∀ p, Pe * P p = P p) (hPe_comm : ∀ p, P p * Pe = Pe * P p)
    {p q : Fin 5} (hpq : p < q) :
    (Epq P Pe p q).trace = 2 := by
  rw [Epq_eq_closed hT hI hcomm hPtr hP2tr hPeT hPeI hPetr hPe_mul hPe_comm hpq]
  have hexp : Pe * (1 - P p) * (1 - P q) = Pe - P p - P q + P p * P q := by
    simp only [mul_sub, sub_mul, mul_one, hPe_mul p, hPe_mul q]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hPetr, hPtr p, hPtr q,
    hP2tr p q hpq.ne]
  ring

private lemma sum_Epq_eq_Pe {P : Fin 5 → M21} {Pe : M21}
    (hT : ∀ p, (P p).transpose = P p) (hI : ∀ p, P p * P p = P p)
    (hcomm : ∀ p q, P p * P q = P q * P p)
    (hPtr : ∀ p, (P p).trace = 12) (hP2tr : ∀ p q, p ≠ q → (P p * P q).trace = 6)
    (hPeT : Pe.transpose = Pe) (hPeI : Pe * Pe = Pe) (hPetr : Pe.trace = 20)
    (hPe_mul : ∀ p, Pe * P p = P p) (hPe_comm : ∀ p, P p * Pe = Pe * P p) :
    (∑ p : Fin 5, ∑ q : Fin 5, if p < q then Epq P Pe p q else 0) = Pe := by
  have hall := sum_Emat_all P Pe
  conv_rhs => rw [← hall]
  have hzero : ∀ S : Finset (Fin 5), Emat P Pe S = if S.card = 3 then Emat P Pe S else 0 := fun S => by
    by_cases h : S.card = 3
    · rw [if_pos h]
    · rw [if_neg h]; exact Emat_eq_zero_of_card_ne_three hT hI hcomm hPtr hP2tr hPeT hPeI hPetr hPe_mul hPe_comm S h
  conv_rhs => rw [Finset.sum_congr rfl fun S _ => hzero S, ← Finset.sum_filter]
  let pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun pq => pq.1 < pq.2
  have hlhs : (∑ p : Fin 5, ∑ q : Fin 5, if p < q then Epq P Pe p q else 0) =
      ∑ pq ∈ pairs, Epq P Pe pq.1 pq.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hlhs]
  refine Finset.sum_bij (fun pq _ => Finset.univ \ {pq.1, pq.2}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pq hpq
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hpq.ne]
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq1 hpq2
    have hcomp : ({pq1.1, pq1.2} : Finset (Fin 5)) = {pq2.1, pq2.2} := by
      ext r
      have hr := congrArg (fun T : Finset (Fin 5) => r ∈ T) heq
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr
      tauto
    have h1 : pq1.1 ∈ ({pq2.1, pq2.2} : Finset (Fin 5)) := by rw [← hcomp]; simp
    have h2 : pq1.2 ∈ ({pq2.1, pq2.2} : Finset (Fin 5)) := by rw [← hcomp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    ext <;> omega
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hcard : (Finset.univ \ S).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
    obtain ⟨a, b, hab, hcomp⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨(a, b), by simp [pairs, hlt], ?_⟩
      ext r
      have hr : r ∈ Finset.univ \ S ↔ r ∈ ({a, b} : Finset (Fin 5)) := by rw [hcomp]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr ⊢
      tauto
    · refine ⟨(b, a), by simp [pairs, hgt], ?_⟩
      ext r
      have hr : r ∈ Finset.univ \ S ↔ r ∈ ({a, b} : Finset (Fin 5)) := by rw [hcomp]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      tauto

end DimensionCollapse

section ComplexStructureAndPetersen

private lemma triple_polar {A : Fin 10 → M21}
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    {u v w : V10} (huv : ip u v = 0) (huw : ip u w = 0) (hvw : ip v w = 0) :
    MOf A u * MOf A v * MOf A w + MOf A u * MOf A w * MOf A v +
      MOf A v * MOf A u * MOf A w + MOf A v * MOf A w * MOf A u +
      MOf A w * MOf A u * MOf A v + MOf A w * MOf A v * MOf A u = 0 := by
  let X := MOf A u
  let Y := MOf A v
  let Z := MOf A w
  have h123 : (X + Y + Z) * (X + Y + Z) * (X + Y + Z) =
      (ip u u + ip v v + ip w w) • (X + Y + Z) := by
    have h := hM3 (u + v + w)
    rw [MOf_add, MOf_add] at h
    have hip : ip (u + v + w) (u + v + w) = ip u u + ip v v + ip w w := by
      simp only [ip_add_left, ip_add_right, huv, huw, hvw, ip_comm v u, ip_comm w u, ip_comm w v]
      ring
    rwa [hip] at h
  have h12 : (X + Y) * (X + Y) * (X + Y) = (ip u u + ip v v) • (X + Y) := by
    have h := hM3 (u + v)
    rw [MOf_add] at h
    have hip : ip (u + v) (u + v) = ip u u + ip v v := by
      simp only [ip_add_left, ip_add_right, huv, ip_comm v u]; ring
    rwa [hip] at h
  have h13 : (X + Z) * (X + Z) * (X + Z) = (ip u u + ip w w) • (X + Z) := by
    have h := hM3 (u + w)
    rw [MOf_add] at h
    have hip : ip (u + w) (u + w) = ip u u + ip w w := by
      simp only [ip_add_left, ip_add_right, huw, ip_comm w u]; ring
    rwa [hip] at h
  have h23 : (Y + Z) * (Y + Z) * (Y + Z) = (ip v v + ip w w) • (Y + Z) := by
    have h := hM3 (v + w)
    rw [MOf_add] at h
    have hip : ip (v + w) (v + w) = ip v v + ip w w := by
      simp only [ip_add_left, ip_add_right, hvw, ip_comm w v]; ring
    rwa [hip] at h
  have h1 : X * X * X = ip u u • X := hM3 u
  have h2 : Y * Y * Y = ip v v • Y := hM3 v
  have h3 : Z * Z * Z = ip w w • Z := hM3 w
  have halg : X * Y * Z + X * Z * Y + Y * X * Z + Y * Z * X + Z * X * Y + Z * Y * X =
      (X + Y + Z) * (X + Y + Z) * (X + Y + Z) - (X + Y) * (X + Y) * (X + Y) -
      (X + Z) * (X + Z) * (X + Z) - (Y + Z) * (Y + Z) * (Y + Z) +
      X * X * X + Y * Y * Y + Z * Z * Z := by
    simp only [add_mul, mul_add]; abel
  rw [halg, h123, h12, h13, h23, h1, h2, h3]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

private lemma anticomm_polar {A : Fin 10 → M21} {J : M10}
    (hManticomm : ∀ y, MOf A y * MOf A (J.mulVec y) + MOf A (J.mulVec y) * MOf A y = 0)
    (u v : V10) :
    MOf A u * MOf A (J.mulVec v) + MOf A v * MOf A (J.mulVec u) +
      MOf A (J.mulVec u) * MOf A v + MOf A (J.mulVec v) * MOf A u = 0 := by
  have huv := hManticomm (u + v)
  have hu := hManticomm u
  have hv := hManticomm v
  rw [mulVec_add, MOf_add, MOf_add] at huv
  have hexp : MOf A u * MOf A (J.mulVec v) + MOf A v * MOf A (J.mulVec u) +
      MOf A (J.mulVec u) * MOf A v + MOf A (J.mulVec v) * MOf A u =
      ((MOf A u + MOf A v) * (MOf A (J.mulVec u) + MOf A (J.mulVec v)) +
        (MOf A (J.mulVec u) + MOf A (J.mulVec v)) * (MOf A u + MOf A v)) -
      (MOf A u * MOf A (J.mulVec u) + MOf A (J.mulVec u) * MOf A u) -
      (MOf A v * MOf A (J.mulVec v) + MOf A (J.mulVec v) * MOf A v) := by
    simp only [add_mul, mul_add]; abel
  rw [hexp, huv, hu, hv, sub_zero, sub_zero]

private lemma op_mul_Qbit_swap {P : Fin 5 → M21} {X : M21} {r : Fin 5}
    (hXr : P r * X = X ∧ X * P r = X)
    (hswap : ∀ k : Fin 5, k ≠ r → P k * X = X * (1 - P k) ∧ X * P k = (1 - P k) * X)
    (k : Fin 5) (b : Bool) :
    X * Qbit P b k = Qbit P (if k = r then b else !b) k * X := by
  by_cases hkr : k = r
  · subst hkr
    simp only [↓reduceIte]
    cases b
    · simp only [Qbit, Bool.false_eq_true, ↓reduceIte, mul_sub, sub_mul, mul_one, one_mul, hXr.1, hXr.2]
    · simp only [Qbit, ↓reduceIte, hXr.1, hXr.2]
  · simp only [hkr, ↓reduceIte]
    cases b
    · simp only [Qbit, Bool.false_eq_true, Bool.not_false, ↓reduceIte, mul_sub, mul_one, (hswap k hkr).1]
    · simp only [Qbit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, (hswap k hkr).2]

private lemma op_mul_Emat_flip {P : Fin 5 → M21} {Pe X : M21} {r : Fin 5}
    (hPeX : Pe * X = X ∧ X * Pe = X)
    (hXr : P r * X = X ∧ X * P r = X)
    (hswap : ∀ k : Fin 5, k ≠ r → P k * X = X * (1 - P k) ∧ X * P k = (1 - P k) * X)
    {S : Finset (Fin 5)} (hr : r ∈ S) :
    X * Emat P Pe S = Emat P Pe (insert r (Finset.univ \ S)) * X := by
  have hbit : ∀ k : Fin 5,
      decide (k ∈ insert r (Finset.univ \ S)) = if k = r then decide (k ∈ S) else !decide (k ∈ S) := fun k => by
    by_cases hkr : k = r
    · subst hkr; simp [hr]
    · by_cases hkS : k ∈ S <;> simp [hkr, hkS]
  simp only [Emat, hbit]
  have h0 := op_mul_Qbit_swap hXr hswap 0 (decide ((0 : Fin 5) ∈ S))
  have h1 := op_mul_Qbit_swap hXr hswap 1 (decide ((1 : Fin 5) ∈ S))
  have h2 := op_mul_Qbit_swap hXr hswap 2 (decide ((2 : Fin 5) ∈ S))
  have h3 := op_mul_Qbit_swap hXr hswap 3 (decide ((3 : Fin 5) ∈ S))
  have h4 := op_mul_Qbit_swap hXr hswap 4 (decide ((4 : Fin 5) ∈ S))
  calc X * (Pe * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
        Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
        Qbit P (decide ((4 : Fin 5) ∈ S)) 4)
      = (X * Pe) * Qbit P (decide ((0 : Fin 5) ∈ S)) 0 * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
        Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
        Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by simp only [Matrix.mul_assoc]
    _ = Pe * (X * Qbit P (decide ((0 : Fin 5) ∈ S)) 0) * Qbit P (decide ((1 : Fin 5) ∈ S)) 1 *
        Qbit P (decide ((2 : Fin 5) ∈ S)) 2 * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
        Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
          have hswapPe : X * Pe = Pe * X := by rw [hPeX.2, hPeX.1]
          rw [hswapPe]; simp only [Matrix.mul_assoc]
    _ = Pe * Qbit P (if (0 : Fin 5) = r then decide ((0 : Fin 5) ∈ S) else !decide ((0 : Fin 5) ∈ S)) 0 *
        (X * Qbit P (decide ((1 : Fin 5) ∈ S)) 1) * Qbit P (decide ((2 : Fin 5) ∈ S)) 2 *
        Qbit P (decide ((3 : Fin 5) ∈ S)) 3 * Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
          rw [h0]; simp only [Matrix.mul_assoc]
    _ = Pe * Qbit P (if (0 : Fin 5) = r then decide ((0 : Fin 5) ∈ S) else !decide ((0 : Fin 5) ∈ S)) 0 *
        Qbit P (if (1 : Fin 5) = r then decide ((1 : Fin 5) ∈ S) else !decide ((1 : Fin 5) ∈ S)) 1 *
        (X * Qbit P (decide ((2 : Fin 5) ∈ S)) 2) * Qbit P (decide ((3 : Fin 5) ∈ S)) 3 *
        Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
          rw [h1]; simp only [Matrix.mul_assoc]
    _ = Pe * Qbit P (if (0 : Fin 5) = r then decide ((0 : Fin 5) ∈ S) else !decide ((0 : Fin 5) ∈ S)) 0 *
        Qbit P (if (1 : Fin 5) = r then decide ((1 : Fin 5) ∈ S) else !decide ((1 : Fin 5) ∈ S)) 1 *
        Qbit P (if (2 : Fin 5) = r then decide ((2 : Fin 5) ∈ S) else !decide ((2 : Fin 5) ∈ S)) 2 *
        (X * Qbit P (decide ((3 : Fin 5) ∈ S)) 3) * Qbit P (decide ((4 : Fin 5) ∈ S)) 4 := by
          rw [h2]; simp only [Matrix.mul_assoc]
    _ = Pe * Qbit P (if (0 : Fin 5) = r then decide ((0 : Fin 5) ∈ S) else !decide ((0 : Fin 5) ∈ S)) 0 *
        Qbit P (if (1 : Fin 5) = r then decide ((1 : Fin 5) ∈ S) else !decide ((1 : Fin 5) ∈ S)) 1 *
        Qbit P (if (2 : Fin 5) = r then decide ((2 : Fin 5) ∈ S) else !decide ((2 : Fin 5) ∈ S)) 2 *
        Qbit P (if (3 : Fin 5) = r then decide ((3 : Fin 5) ∈ S) else !decide ((3 : Fin 5) ∈ S)) 3 *
        (X * Qbit P (decide ((4 : Fin 5) ∈ S)) 4) := by
          rw [h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]; simp only [Matrix.mul_assoc]

private lemma op_mul_Epq_eq {P : Fin 5 → M21} {Pe X : M21} {r p q s t : Fin 5}
    (hPeX : Pe * X = X ∧ X * Pe = X)
    (hXr : P r * X = X ∧ X * P r = X)
    (hswap : ∀ k : Fin 5, k ≠ r → P k * X = X * (1 - P k) ∧ X * P k = (1 - P k) * X)
    (hrp : r ≠ p) (hrq : r ≠ q)
    (hcomp : insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t}) :
    X * Epq P Pe p q = Epq P Pe s t * X := by
  have hrS : r ∈ Finset.univ \ ({p, q} : Finset (Fin 5)) := by
    simp [hrp, hrq]
  have h := op_mul_Emat_flip hPeX hXr hswap hrS
  have hset : insert r (Finset.univ \ (Finset.univ \ ({p, q} : Finset (Fin 5)))) =
      Finset.univ \ ({s, t} : Finset (Fin 5)) := by
    rw [← hcomp]
    ext k
    simp
  rw [hset] at h
  exact h

private lemma op_mul_Epq_zero {P : Fin 5 → M21} {Pe X : M21} {r p q : Fin 5}
    (hI : ∀ k, P k * P k = P k) (hcomm : ∀ a b, P a * P b = P b * P a)
    (hPe_comm : ∀ k, P k * Pe = Pe * P k)
    (hXr : X * P r = X) (hmem : r = p ∨ r = q) :
    X * Epq P Pe p q = 0 := by
  have hPr0 : P r * Epq P Pe p q = 0 := by
    rw [Epq, P_mul_Emat hI hcomm hPe_comm]
    have hnot : r ∉ Finset.univ \ ({p, q} : Finset (Fin 5)) := by
      simp [hmem]
    rw [if_neg hnot]
  calc X * Epq P Pe p q = (X * P r) * Epq P Pe p q := by rw [hXr]
    _ = X * (P r * Epq P Pe p q) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hPr0, mul_zero]

private lemma proj_eq_rankOne_add {E : M21} {u v : V21}
    (hET : E.transpose = E) (hEI : E * E = E) (hEtr : E.trace = 2)
    (hEu : E.mulVec u = u) (hEv : E.mulVec v = v)
    (hu1 : ip u u = 1) (hv1 : ip v v = 1) (huv : ip u v = 0) :
    E = rankOne u + rankOne v := by
  have hEr1 : ∀ w : V21, E.mulVec w = w → E * rankOne w = rankOne w ∧ rankOne w * E = rankOne w := by
    intro w hEw
    have h1 : E * rankOne w = rankOne w := by
      ext i j
      rw [Matrix.mul_apply]
      have hi := congrFun hEw i
      simp only [mulVec, dotProduct] at hi
      have hfac : (∑ k : Fin 21, E i k * rankOne w k j) = (∑ k : Fin 21, E i k * w k) * w j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [rankOne]; ring
      rw [hfac, hi]; rfl
    have h2 : rankOne w * E = rankOne w := by
      have ht := congrArg Matrix.transpose h1
      rw [transpose_mul, rankOne_transpose, hET] at ht
      exact ht
    exact ⟨h1, h2⟩
  have hEuM := hEr1 u hEu
  have hEvM := hEr1 v hEv
  have hru2 : rankOne u * rankOne u = rankOne u := by
    rw [rankOne_mul_rankOne, hu1, one_smul]; rfl
  have hrv2 : rankOne v * rankOne v = rankOne v := by
    rw [rankOne_mul_rankOne, hv1, one_smul]; rfl
  have hruv : rankOne u * rankOne v = 0 := by
    rw [rankOne_mul_rankOne, huv, zero_smul]
  have hrvu : rankOne v * rankOne u = 0 := by
    rw [rankOne_mul_rankOne, ip_comm, huv, zero_smul]
  let D : M21 := E - rankOne u - rankOne v
  have hDT : D.transpose = D := by
    simp only [D, transpose_sub, hET, rankOne_transpose]
  have hDI : D * D = D := by
    simp only [D, sub_mul, mul_sub, hEI, hEuM.1, hEuM.2, hEvM.1, hEvM.2, hru2, hrv2, hruv, hrvu]
    abel
  have hDtr : D.trace = 0 := by
    simp only [D, Matrix.trace_sub, hEtr, rankOne_trace, hu1, hv1]
    ring
  have hD0 : D = 0 := symm_idemp_eq_zero_of_trace_zero hDT hDI hDtr
  ext i j
  have hij := congrArg (fun M : M21 => M i j) hD0
  simp only [D, Matrix.sub_apply, Matrix.zero_apply] at hij
  simp only [Matrix.add_apply]
  linarith

private lemma exists_unit_in_Epq {E : M21} (hEI : E * E = E)
    (hEtr : E.trace = 2) : ∃ w : V21, E.mulVec w = w ∧ ip w w = 1 := by
  have hEne : E ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at hEtr
    linarith
  have hex : ∃ i j : Fin 21, E i j ≠ 0 := by
    by_contra h
    apply hEne
    ext i j
    by_contra hij
    exact h ⟨i, j, hij⟩
  obtain ⟨i0, j0, hij0⟩ := hex
  let v : V21 := fun i => E i j0
  have hvne : v ≠ 0 := fun h0 => hij0 (congrFun h0 i0)
  have hEv : E.mulVec v = v := by
    funext i
    have h := congrArg (fun M : M21 => M i j0) hEI
    simpa only [mulVec, dotProduct, Matrix.mul_apply, v] using h
  have hpos : 0 < ip v v := ip_self_pos hvne
  let r := Real.sqrt (ip v v)
  refine ⟨r⁻¹ • v, ?_, ?_⟩
  · rw [mulVec_smul, hEv]
  · rw [ip_smul_left, ip_smul_right]
    have hrr : r * r = ip v v := Real.mul_self_sqrt hpos.le
    calc r⁻¹ * (r⁻¹ * ip v v) = (r * r)⁻¹ * ip v v := by ring
      _ = (ip v v)⁻¹ * ip v v := by rw [hrr]
      _ = 1 := inv_mul_cancel₀ hpos.ne'

private def r0 (p q : Fin 5) : Fin 5 :=
  if p ≠ 0 ∧ q ≠ 0 then 0 else if p ≠ 1 ∧ q ≠ 1 then 1 else 2

private lemma r0_ne (p q : Fin 5) : r0 p q ≠ p ∧ r0 p q ≠ q := by
  fin_cases p <;> fin_cases q <;> decide

private def permSignEven (r p q s t : Fin 5) : Bool :=
  let inv (a b : Fin 5) : ℕ := if b < a then 1 else 0
  let n := inv r p + inv r q + inv r s + inv r t +
           inv p q + inv p s + inv p t +
           inv q s + inv q t + inv s t
  n % 2 == 0

private def permSign5 (r p q s t : Fin 5) : ℝ :=
  if permSignEven r p q s t then 1 else -1

private def petersenU (Mf : Fin 5 → M21) (u01 : V21) (p q : Fin 5) : V21 :=
  match p.val, q.val with
  | 0, 1 => u01
  | 3, 4 => (Mf 2).mulVec u01
  | 2, 4 => -((Mf 3).mulVec u01)
  | 2, 3 => (Mf 4).mulVec u01
  | 0, 2 => -((Mf 1).mulVec ((Mf 2).mulVec u01))
  | 0, 3 => -((Mf 1).mulVec ((Mf 3).mulVec u01))
  | 0, 4 => -((Mf 1).mulVec ((Mf 4).mulVec u01))
  | 1, 2 => (Mf 0).mulVec ((Mf 2).mulVec u01)
  | 1, 3 => (Mf 0).mulVec ((Mf 3).mulVec u01)
  | 1, 4 => (Mf 0).mulVec ((Mf 4).mulVec u01)
  | _, _ => 0

private lemma exists_compl_pair {r p q : Fin 5} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ∃ s t : Fin 5, s < t ∧ r ≠ s ∧ r ≠ t ∧
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} ∧
      insert r ({s, t} : Finset (Fin 5)) = Finset.univ \ {p, q} ∧
      (∀ k : Fin 5, k ≠ r → k ≠ p → k ≠ q → k = s ∨ k = t) := by
  have hcard3 : (insert r ({p, q} : Finset (Fin 5))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hrp, hrq]), Finset.card_pair hpq]
  have hcard2 : (Finset.univ \ insert r ({p, q} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard3]
  obtain ⟨a, b, hab, hcomp⟩ := Finset.card_eq_two.mp hcard2
  have hbuild : ∀ s t : Fin 5, s < t → Finset.univ \ insert r ({p, q} : Finset (Fin 5)) = {s, t} →
      ∃ s' t' : Fin 5, s' < t' ∧ r ≠ s' ∧ r ≠ t' ∧
        insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s', t'} ∧
        insert r ({s', t'} : Finset (Fin 5)) = Finset.univ \ {p, q} ∧
        (∀ k : Fin 5, k ≠ r → k ≠ p → k ≠ q → k = s' ∨ k = t') := by
    intro s t hst hst_eq
    have hmem : ∀ k : Fin 5, (k = s ∨ k = t) ↔ (k ≠ r ∧ k ≠ p ∧ k ≠ q) := fun k => by
      have hk := congrArg (fun T : Finset (Fin 5) => k ∈ T) hst_eq
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hk
      exact Eq.to_iff hk.symm
    have hrs : r ≠ s := fun h => ((hmem s).mp (Or.inl rfl)).1 h.symm
    have hrt : r ≠ t := fun h => ((hmem t).mp (Or.inr rfl)).1 h.symm
    refine ⟨s, t, hst, hrs, hrt, ?_, ?_, fun k h1 h2 h3 => (hmem k).mpr ⟨h1, h2, h3⟩⟩
    · ext k
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hk := hmem k
      constructor
      · intro h hst'
        have hne := hk.mp hst'
        rcases h with rfl | rfl | rfl
        · exact hne.1 rfl
        · exact hne.2.1 rfl
        · exact hne.2.2 rfl
      · intro hnot
        by_contra hnot3
        simp only [not_or] at hnot3
        exact hnot (hk.mpr hnot3)
    · ext k
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hk := hmem k
      constructor
      · intro h hpq'
        rcases h with rfl | hst'
        · rcases hpq' with h1 | h2
          · exact hrp h1
          · exact hrq h2
        · have hne := hk.mp hst'
          rcases hpq' with rfl | rfl
          · exact hne.2.1 rfl
          · exact hne.2.2 rfl
      · intro hnot
        by_cases hkr : k = r
        · exact Or.inl hkr
        · right
          simp only [not_or] at hnot
          exact hk.mpr ⟨hkr, hnot.1, hnot.2⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hbuild a b hlt hcomp
  · exact hbuild b a hgt (by rw [hcomp, Finset.pair_comm])

private lemma complPair_unique {r p q s t s0 t0 : Fin 5} (hst : s < t) (hs0t0 : s0 < t0)
    (h1 : insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t})
    (h2 : insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s0, t0}) :
    s = s0 ∧ t = t0 := by
  have heq : ({s, t} : Finset (Fin 5)) = {s0, t0} := by
    ext k
    have hk := congrArg (fun T : Finset (Fin 5) => k ∈ T) (h1.symm.trans h2)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
    tauto
  have hs : s ∈ ({s0, t0} : Finset (Fin 5)) := by rw [← heq]; simp
  have ht : t ∈ ({s0, t0} : Finset (Fin 5)) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  omega

private lemma build_canonical_IV
    {A : Fin 10 → M21} {J : M10} {Pe : M21}
    {f : Fin 5 → V10} {Mf MJf P : Fin 5 → M21} {E : Fin 5 → Fin 5 → M21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hManticomm : ∀ y, MOf A y * MOf A (J.mulVec y) + MOf A (J.mulVec y) * MOf A y = 0)
    (hMf_def : ∀ p, Mf p = MOf A (f p))
    (hMJf_def : ∀ p, MJf p = MOf A (J.mulVec (f p)))
    (hP_def : ∀ p, P p = Mf p * Mf p)
    (hPJ : ∀ p, MJf p * MJf p = P p)
    (hPI : ∀ p, P p * P p = P p)
    (hPe_Mf : ∀ p, Pe * Mf p = Mf p ∧ Mf p * Pe = Mf p)
    (hPe_MJf : ∀ p, Pe * MJf p = MJf p ∧ MJf p * Pe = MJf p)
    (hMJf_P : ∀ p, P p * MJf p = MJf p ∧ MJf p * P p = MJf p)
    (hEsi : ∀ p q, (E p q).transpose = E p q ∧ E p q * E p q = E p q)
    (hsumE : (∑ p : Fin 5, ∑ q : Fin 5, if p < q then E p q else 0) = Pe)
    (hEmul : ∀ p q a b : Fin 5, p < q → a < b → E p q * E a b = if p = a ∧ q = b then E p q else 0)
    (hPeE : ∀ p q, Pe * E p q = E p q ∧ E p q * Pe = E p q)
    (hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → Mf r * E p q = E s t * Mf r)
    (hMJf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → MJf r * E p q = E s t * MJf r)
    (hMf_E_zero : ∀ r p q : Fin 5, (r = p ∨ r = q) → Mf r * E p q = 0)
    (hMJf_E_zero : ∀ r p q : Fin 5, (r = p ∨ r = q) → MJf r * E p q = 0)
    (hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q) :
    ∃ IV : M21,
      IV.transpose = -IV ∧
      IV * IV = -Pe ∧
      (∀ p q : Fin 5, p < q → IV * E p q = E p q * IV) ∧
      (∀ r : Fin 5, MJf r = -IV * Mf r) ∧
      (∀ r : Fin 5, Mf r * IV = -IV * Mf r) := by
  have hMfT : ∀ p, (Mf p).transpose = Mf p := fun p => by rw [hMf_def p]; exact MOf_symm hAsymm _
  have hMJfT : ∀ p, (MJf p).transpose = MJf p := fun p => by rw [hMJf_def p]; exact MOf_symm hAsymm _
  have hIr_comm_E : ∀ r p q : Fin 5, p < q → r ≠ p → r ≠ q →
      (Mf r * MJf r) * E p q = E p q * (Mf r * MJf r) := fun r p q hpq hrp hrq => by
    obtain ⟨s, t, _, hrs, hrt, h1, h2, _⟩ := exists_compl_pair hpq.ne hrp hrq
    calc (Mf r * MJf r) * E p q = Mf r * (MJf r * E p q) := Matrix.mul_assoc _ _ _
      _ = Mf r * (E s t * MJf r) := by rw [hMJf_E r p q s t hrp hrq h1]
      _ = (Mf r * E s t) * MJf r := (Matrix.mul_assoc _ _ _).symm
      _ = (E p q * Mf r) * MJf r := by rw [hMf_E r s t p q hrs hrt h2]
      _ = E p q * (Mf r * MJf r) := Matrix.mul_assoc _ _ _
  have hIr_skew : ∀ r : Fin 5, (Mf r * MJf r).transpose = -(Mf r * MJf r) := fun r => by
    rw [transpose_mul, hMfT, hMJfT]
    have ha := hManticomm (f r)
    rw [← hMf_def r, ← hMJf_def r] at ha
    ext i j
    have hij := congrArg (fun M : M21 => M i j) ha
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.neg_apply]; linarith
  have hIr_sq : ∀ r p q : Fin 5, r ≠ p → r ≠ q →
      (Mf r * MJf r) * (Mf r * MJf r) * E p q = -E p q := fun r p q hrp hrq => by
    have ha : MJf r * Mf r = -(Mf r * MJf r) := by
      have h := hIr_skew r
      rwa [transpose_mul, hMfT, hMJfT] at h
    have hsq : (Mf r * MJf r) * (Mf r * MJf r) = -P r := by
      calc (Mf r * MJf r) * (Mf r * MJf r)
          = Mf r * (MJf r * Mf r) * MJf r := by simp only [Matrix.mul_assoc]
        _ = Mf r * (-(Mf r * MJf r)) * MJf r := by rw [ha]
        _ = -((Mf r * Mf r) * (MJf r * MJf r)) := by
            simp only [mul_neg, neg_mul, Matrix.mul_assoc]
        _ = -(P r * P r) := by rw [← hP_def r, hPJ r]
        _ = -P r := by rw [hPI r]
    rw [hsq, neg_mul, hP_E r p q, if_neg (by tauto)]
  have hIr_indep : ∀ p q r1 r2 : Fin 5, p < q → r1 ≠ p → r1 ≠ q → r2 ≠ p → r2 ≠ q →
      (Mf r1 * MJf r1) * E p q = (Mf r2 * MJf r2) * E p q := by
    intro p q r1 r2 hpq hr1p hr1q hr2p hr2q
    by_cases h12 : r1 = r2
    · subst h12; rfl
    · have hprod : ∀ a b : Fin 5, a ≠ b → a ≠ p → a ≠ q → b ≠ p → b ≠ q →
          (Mf a * MJf a) * (Mf b * MJf b) * E p q = -E p q := by
        intro a b hab hap haq hbp hbq
        obtain ⟨u, v, _, _, _, hcompB, _, hmemB⟩ := exists_compl_pair hpq.ne hbp hbq
        have hauv : a = u ∨ a = v := hmemB a hab hap haq
        have hpol := anticomm_polar hManticomm (f a) (f b)
        rw [← hMf_def a, ← hMf_def b, ← hMJf_def a, ← hMJf_def b] at hpol
        have hmul : Mf a * (Mf a * MJf b + Mf b * MJf a + MJf a * Mf b + MJf b * Mf a) *
            (MJf b * E p q) = 0 := by
          rw [hpol, mul_zero, zero_mul]
        have ht1 : Mf a * (Mf a * MJf b) * (MJf b * E p q) = E p q := by
          calc Mf a * (Mf a * MJf b) * (MJf b * E p q)
              = (Mf a * Mf a) * ((MJf b * MJf b) * E p q) := by simp only [Matrix.mul_assoc]
            _ = P a * (P b * E p q) := by rw [← hP_def a, hPJ b]
            _ = E p q := by
                rw [hP_E b p q, if_neg (by tauto), hP_E a p q, if_neg (by tauto)]
        have ht2 : Mf a * (Mf b * MJf a) * (MJf b * E p q) = 0 := by
          calc Mf a * (Mf b * MJf a) * (MJf b * E p q)
              = Mf a * Mf b * (MJf a * (E u v * MJf b)) := by
                  rw [hMJf_E b p q u v hbp hbq hcompB]; simp only [Matrix.mul_assoc]
            _ = Mf a * Mf b * ((MJf a * E u v) * MJf b) := by rw [← Matrix.mul_assoc (MJf a)]
            _ = 0 := by rw [hMJf_E_zero a u v hauv, zero_mul, mul_zero]
        have ht4 : Mf a * (MJf b * Mf a) * (MJf b * E p q) = 0 := by
          calc Mf a * (MJf b * Mf a) * (MJf b * E p q)
              = Mf a * MJf b * (Mf a * (E u v * MJf b)) := by
                  rw [hMJf_E b p q u v hbp hbq hcompB]; simp only [Matrix.mul_assoc]
            _ = Mf a * MJf b * ((Mf a * E u v) * MJf b) := by rw [← Matrix.mul_assoc (Mf a)]
            _ = 0 := by rw [hMf_E_zero a u v hauv, zero_mul, mul_zero]
        have hsum : Mf a * (Mf a * MJf b) * (MJf b * E p q) +
            Mf a * (Mf b * MJf a) * (MJf b * E p q) +
            Mf a * (MJf a * Mf b) * (MJf b * E p q) +
            Mf a * (MJf b * Mf a) * (MJf b * E p q) = 0 := by
          simpa only [mul_add, add_mul] using hmul
        rw [ht1, ht2, ht4, add_zero, add_zero] at hsum
        have ht3 : Mf a * (MJf a * Mf b) * (MJf b * E p q) =
            (Mf a * MJf a) * (Mf b * MJf b) * E p q := by simp only [Matrix.mul_assoc]
        rw [ht3] at hsum
        ext i j
        have hij := congrArg (fun M : M21 => M i j) hsum
        simp only [Matrix.add_apply, Matrix.zero_apply] at hij
        simp only [Matrix.neg_apply]; linarith
      let I1 := Mf r1 * MJf r1
      let I2 := Mf r2 * MJf r2
      let D := (I1 - I2) * E p q
      have hDTD : D.transpose * D = 0 := by
        have hDT : D.transpose = E p q * (I2 - I1) := by
          simp only [D, I1, I2, transpose_mul, transpose_sub, (hEsi p q).1, hIr_skew r1, hIr_skew r2]
          congr 1; abel
        rw [hDT]
        have hstep : E p q * (I2 - I1) * ((I1 - I2) * E p q) =
            E p q * ((I2 * I1 * E p q) - (I2 * I2 * E p q) - (I1 * I1 * E p q) + (I1 * I2 * E p q)) := by
          simp only [mul_sub, sub_mul, mul_add, Matrix.mul_assoc]; abel
        rw [hstep, hprod r2 r1 (Ne.symm h12) hr2p hr2q hr1p hr1q,
          hIr_sq r2 p q hr2p hr2q, hIr_sq r1 p q hr1p hr1q,
          hprod r1 r2 h12 hr1p hr1q hr2p hr2q]
        have h0 : (-E p q) - (-E p q) - (-E p q) + (-E p q) = 0 := by abel
        rw [h0, mul_zero]
      have hD0 : D = 0 := eq_zero_of_transpose_mul_self_zero hDTD
      ext i j
      have hij := congrArg (fun M : M21 => M i j) hD0
      simp only [D, sub_mul, Matrix.sub_apply, Matrix.zero_apply] at hij
      linarith
  let IV : M21 := ∑ p : Fin 5, ∑ q : Fin 5, if p < q then (Mf (r0 p q) * MJf (r0 p q)) * E p q else 0
  have hIV_E : ∀ p q r : Fin 5, p < q → r ≠ p → r ≠ q →
      IV * E p q = (Mf r * MJf r) * E p q := by
    intro p q r hpq hrp hrq
    simp only [IV, Finset.sum_mul]
    have hterm : ∀ a b : Fin 5,
        (if a < b then (Mf (r0 a b) * MJf (r0 a b)) * E a b else 0) * E p q =
        if a = p ∧ b = q then (Mf (r0 p q) * MJf (r0 p q)) * E p q else 0 := fun a b => by
      by_cases hab : a < b
      · rw [if_pos hab, Matrix.mul_assoc, hEmul a b p q hab hpq]
        by_cases heq : a = p ∧ b = q
        · rcases heq with ⟨rfl, rfl⟩; simp
        · rw [if_neg heq, mul_zero, if_neg heq]
      · rw [if_neg hab, zero_mul]
        by_cases heq : a = p ∧ b = q
        · rcases heq with ⟨rfl, rfl⟩; exact absurd hpq hab
        · rw [if_neg heq]
    simp_rw [hterm]
    have hsum : (∑ a : Fin 5, ∑ b : Fin 5,
        if a = p ∧ b = q then (Mf (r0 p q) * MJf (r0 p q)) * E p q else 0) =
        (Mf (r0 p q) * MJf (r0 p q)) * E p q := by
      have hinner : ∀ a : Fin 5,
          (∑ b : Fin 5, if a = p ∧ b = q then (Mf (r0 p q) * MJf (r0 p q)) * E p q else 0) =
          if a = p then (Mf (r0 p q) * MJf (r0 p q)) * E p q else 0 := fun a => by
        by_cases ha : a = p
        · subst ha; simp
        · simp [ha]
      simp_rw [hinner]; simp
    rw [hsum]
    exact hIr_indep p q (r0 p q) r hpq (r0_ne p q).1 (r0_ne p q).2 hrp hrq
  have hIV_T : IV.transpose = -IV := by
    simp only [IV, transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · rw [if_pos hpq, transpose_mul, (hEsi p q).1, hIr_skew (r0 p q), mul_neg,
        ← hIr_comm_E (r0 p q) p q hpq (r0_ne p q).1 (r0_ne p q).2]
    · simp [hpq]
  have hIV_E_comm : ∀ p q : Fin 5, p < q → IV * E p q = E p q * IV := fun p q hpq => by
    have ht := congrArg Matrix.transpose (hIV_E p q (r0 p q) hpq (r0_ne p q).1 (r0_ne p q).2)
    rw [transpose_mul, (hEsi p q).1, hIV_T, mul_neg, transpose_mul, (hEsi p q).1, hIr_skew,
      mul_neg, ← hIr_comm_E _ p q hpq (r0_ne p q).1 (r0_ne p q).2] at ht
    have h1 := congrArg Neg.neg ht
    simp only [neg_neg] at h1
    rw [hIV_E p q (r0 p q) hpq (r0_ne p q).1 (r0_ne p q).2, ← h1]
  have hIV_sq : IV * IV = -Pe := by
    have hPeIV : IV * Pe = IV := by
      simp only [IV, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p < q
      · rw [if_pos hpq, Matrix.mul_assoc, (hPeE p q).2]
      · simp [hpq]
    calc IV * IV = IV * (IV * Pe) := by rw [hPeIV]
      _ = IV * IV * (∑ p : Fin 5, ∑ q : Fin 5, if p < q then E p q else 0) := by
          rw [hsumE, Matrix.mul_assoc]
      _ = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then IV * (IV * E p q) else 0 := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases hpq : p < q <;> simp [hpq, Matrix.mul_assoc]
      _ = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then -E p q else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          by_cases hpq : p < q
          · rw [if_pos hpq, if_pos hpq]
            calc IV * (IV * E p q)
                = IV * ((Mf (r0 p q) * MJf (r0 p q)) * E p q) := by
                    rw [hIV_E p q (r0 p q) hpq (r0_ne p q).1 (r0_ne p q).2]
              _ = IV * (E p q * (Mf (r0 p q) * MJf (r0 p q))) := by
                    rw [hIr_comm_E _ p q hpq (r0_ne p q).1 (r0_ne p q).2]
              _ = (IV * E p q) * (Mf (r0 p q) * MJf (r0 p q)) := (Matrix.mul_assoc _ _ _).symm
              _ = ((Mf (r0 p q) * MJf (r0 p q)) * E p q) * (Mf (r0 p q) * MJf (r0 p q)) := by
                    rw [hIV_E p q (r0 p q) hpq (r0_ne p q).1 (r0_ne p q).2]
              _ = (Mf (r0 p q) * MJf (r0 p q)) * (E p q * (Mf (r0 p q) * MJf (r0 p q))) := Matrix.mul_assoc _ _ _
              _ = (Mf (r0 p q) * MJf (r0 p q)) * ((Mf (r0 p q) * MJf (r0 p q)) * E p q) := by
                    rw [← hIr_comm_E _ p q hpq (r0_ne p q).1 (r0_ne p q).2]
              _ = (Mf (r0 p q) * MJf (r0 p q)) * (Mf (r0 p q) * MJf (r0 p q)) * E p q := (Matrix.mul_assoc _ _ _).symm
              _ = -E p q := hIr_sq (r0 p q) p q (r0_ne p q).1 (r0_ne p q).2
          · simp [hpq]
      _ = -Pe := by
          rw [← hsumE, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  have hMJf_eq : ∀ r : Fin 5, MJf r = -IV * Mf r := by
    intro r
    have hPe_eq : IV * Mf r * Pe = -MJf r * Pe := by
      rw [← hsumE, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        by_cases hmem : r = p ∨ r = q
        · rw [Matrix.mul_assoc, hMf_E_zero r p q hmem, mul_zero, neg_mul, hMJf_E_zero r p q hmem, neg_zero]
        · have hrp : r ≠ p := fun h => hmem (Or.inl h)
          have hrq : r ≠ q := fun h => hmem (Or.inr h)
          obtain ⟨s, t, hst, hrs, hrt, hcomp, _, _⟩ := exists_compl_pair hpq.ne hrp hrq
          have ha : MJf r * Mf r = -(Mf r * MJf r) := by
            have h := hIr_skew r
            rwa [transpose_mul, hMfT, hMJfT] at h
          calc IV * Mf r * E p q = IV * (Mf r * E p q) := Matrix.mul_assoc _ _ _
            _ = IV * (E s t * Mf r) := by rw [hMf_E r p q s t hrp hrq hcomp]
            _ = (IV * E s t) * Mf r := (Matrix.mul_assoc _ _ _).symm
            _ = (Mf r * MJf r * E s t) * Mf r := by rw [hIV_E s t r hst hrs hrt]
            _ = Mf r * MJf r * (E s t * Mf r) := Matrix.mul_assoc _ _ _
            _ = Mf r * MJf r * (Mf r * E p q) := by rw [← hMf_E r p q s t hrp hrq hcomp]
            _ = Mf r * (MJf r * Mf r) * E p q := by simp only [Matrix.mul_assoc]
            _ = Mf r * (-(Mf r * MJf r)) * E p q := by rw [ha]
            _ = -(P r * MJf r) * E p q := by rw [hP_def r]; simp only [mul_neg, neg_mul, Matrix.mul_assoc]
            _ = -MJf r * E p q := by rw [(hMJf_P r).1]
      · simp [hpq]
    rw [Matrix.mul_assoc, (hPe_Mf r).2, neg_mul, (hPe_MJf r).2] at hPe_eq
    have h1 := congrArg Neg.neg hPe_eq
    simp only [neg_neg] at h1
    rw [← neg_mul] at h1
    exact h1.symm
  have hMf_IV : ∀ r : Fin 5, Mf r * IV = -IV * Mf r := fun r => by
    have ht := congrArg Matrix.transpose (hMJf_eq r)
    rw [hMJfT, transpose_mul, hMfT, transpose_neg, hIV_T, neg_neg] at ht
    rw [hMJf_eq r] at ht
    exact ht.symm
  exact ⟨IV, hIV_T, hIV_sq, hIV_E_comm, hMJf_eq, hMf_IV⟩

private lemma build_phase_locked_u01
    {A : Fin 10 → M21} {Pe IV : M21}
    {f : Fin 5 → V10} {Mf P : Fin 5 → M21} {E : Fin 5 → Fin 5 → M21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    (hff : ∀ p q : Fin 5, ip (f p) (f q) = if p = q then 1 else 0)
    (hMf_def : ∀ p, Mf p = MOf A (f p))
    (hP_def : ∀ p, P p = Mf p * Mf p)
    (hEsi : ∀ p q, (E p q).transpose = E p q ∧ E p q * E p q = E p q)
    (hEtr : ∀ p q : Fin 5, p < q → (E p q).trace = 2)
    (hPeE : ∀ p q, Pe * E p q = E p q ∧ E p q * Pe = E p q)
    (hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → Mf r * E p q = E s t * Mf r)
    (hMf_E_zero : ∀ r p q : Fin 5, (r = p ∨ r = q) → Mf r * E p q = 0)
    (hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q)
    (hIV_T : IV.transpose = -IV) (hIV_sq : IV * IV = -Pe)
    (hIV_E_comm : ∀ p q : Fin 5, p < q → IV * E p q = E p q * IV)
    (hMf_IV : ∀ r : Fin 5, Mf r * IV = -IV * Mf r) :
    ∃ u01 : V21,
      (E 0 1).mulVec u01 = u01 ∧
      ip u01 u01 = 1 ∧
      (Mf 2 * Mf 0 * Mf 3 * Mf 1 * Mf 4).mulVec u01 = u01 ∧
      (Mf 2 * Mf 0 * Mf 4 * Mf 1 * Mf 3).mulVec u01 = -u01 ∧
      (Mf 3 * Mf 0 * Mf 2 * Mf 1 * Mf 4).mulVec u01 = -u01 ∧
      (Mf 3 * Mf 0 * Mf 4 * Mf 1 * Mf 2).mulVec u01 = u01 ∧
      (Mf 4 * Mf 0 * Mf 2 * Mf 1 * Mf 3).mulVec u01 = u01 ∧
      (Mf 4 * Mf 0 * Mf 3 * Mf 1 * Mf 2).mulVec u01 = -u01 := by
  have hMfT : ∀ p, (Mf p).transpose = Mf p := fun p => by rw [hMf_def p]; exact MOf_symm hAsymm _
  have htriple_anti : ∀ a b c p q : Fin 5, p < q → a ≠ b → a ≠ c → b ≠ c →
      (a = p ∨ a = q) → b ≠ p → b ≠ q → c ≠ p → c ≠ q →
      Mf b * Mf a * Mf c * E p q = -(Mf c * Mf a * Mf b * E p q) := by
    intro a b c p q hpq hab hac hbc hapq hbp hbq hcp hcq
    obtain ⟨sb, tb, _, _, _, hcompB, _, hmemB⟩ := exists_compl_pair hpq.ne hbp hbq
    obtain ⟨sc, tc, _, _, _, hcompC, _, hmemC⟩ := exists_compl_pair hpq.ne hcp hcq
    have hcb : c = sb ∨ c = tb := hmemB c hbc.symm hcp hcq
    have hbc_mem : b = sc ∨ b = tc := hmemC b hbc hbp hbq
    have hpol := triple_polar hM3 (by simpa [hab] using hff a b)
      (by simpa [hac] using hff a c) (by simpa [hbc] using hff b c)
    rw [← hMf_def a, ← hMf_def b, ← hMf_def c] at hpol
    have hmul : (Mf a * Mf b * Mf c + Mf a * Mf c * Mf b + Mf b * Mf a * Mf c +
        Mf b * Mf c * Mf a + Mf c * Mf a * Mf b + Mf c * Mf b * Mf a) * E p q = 0 := by
      rw [hpol, zero_mul]
    have ht1 : Mf a * Mf b * Mf c * E p q = 0 := by
      calc Mf a * Mf b * Mf c * E p q = Mf a * (Mf b * (Mf c * E p q)) := by simp only [Matrix.mul_assoc]
        _ = Mf a * (Mf b * (E sc tc * Mf c)) := by rw [hMf_E c p q sc tc hcp hcq hcompC]
        _ = Mf a * ((Mf b * E sc tc) * Mf c) := by rw [← Matrix.mul_assoc (Mf b)]
        _ = 0 := by rw [hMf_E_zero b sc tc hbc_mem, zero_mul, mul_zero]
    have ht2 : Mf a * Mf c * Mf b * E p q = 0 := by
      calc Mf a * Mf c * Mf b * E p q = Mf a * (Mf c * (Mf b * E p q)) := by simp only [Matrix.mul_assoc]
        _ = Mf a * (Mf c * (E sb tb * Mf b)) := by rw [hMf_E b p q sb tb hbp hbq hcompB]
        _ = Mf a * ((Mf c * E sb tb) * Mf b) := by rw [← Matrix.mul_assoc (Mf c)]
        _ = 0 := by rw [hMf_E_zero c sb tb hcb, zero_mul, mul_zero]
    have ht4 : Mf b * Mf c * Mf a * E p q = 0 := by
      rw [Matrix.mul_assoc (Mf b * Mf c), hMf_E_zero a p q hapq, mul_zero]
    have ht6 : Mf c * Mf b * Mf a * E p q = 0 := by
      rw [Matrix.mul_assoc (Mf c * Mf b), hMf_E_zero a p q hapq, mul_zero]
    simp only [add_mul, ht1, ht2, ht4, ht6, zero_add, add_zero] at hmul
    ext i j
    have hij := congrArg (fun M : M21 => M i j) hmul
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.neg_apply]; linarith
  let S5 : M21 := Mf 2 * Mf 0 * Mf 3 * Mf 1 * Mf 4
  have hS5_E01 : S5 * E 0 1 = E 0 1 * S5 := by
    calc S5 * E 0 1
        = Mf 2 * Mf 0 * Mf 3 * Mf 1 * (Mf 4 * E 0 1) := by simp only [S5, Matrix.mul_assoc]
      _ = Mf 2 * Mf 0 * Mf 3 * (Mf 1 * E 2 3) * Mf 4 := by
          rw [hMf_E 4 0 1 2 3 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
      _ = Mf 2 * Mf 0 * (Mf 3 * E 0 4) * Mf 1 * Mf 4 := by
          rw [hMf_E 1 2 3 0 4 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
      _ = Mf 2 * (Mf 0 * E 1 2) * Mf 3 * Mf 1 * Mf 4 := by
          rw [hMf_E 3 0 4 1 2 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
      _ = (Mf 2 * E 3 4) * Mf 0 * Mf 3 * Mf 1 * Mf 4 := by
          rw [hMf_E 0 1 2 3 4 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
      _ = E 0 1 * S5 := by
          rw [hMf_E 2 3 4 0 1 (by decide) (by decide) (by decide)]; simp only [S5, Matrix.mul_assoc]
  have hS5_orth : S5.transpose * S5 * E 0 1 = E 0 1 := by
    have hS5T : S5.transpose = Mf 4 * Mf 1 * Mf 3 * Mf 0 * Mf 2 := by
      simp only [S5, transpose_mul, hMfT, Matrix.mul_assoc]
    rw [hS5T]
    have h1 : Mf 2 * Mf 2 * E 3 4 = E 3 4 := by
      rw [← hP_def 2, hP_E 2 3 4, if_neg (by decide)]
    have h2 : Mf 0 * Mf 0 * E 1 2 = E 1 2 := by
      rw [← hP_def 0, hP_E 0 1 2, if_neg (by decide)]
    have h3 : Mf 3 * Mf 3 * E 0 4 = E 0 4 := by
      rw [← hP_def 3, hP_E 3 0 4, if_neg (by decide)]
    have h4 : Mf 1 * Mf 1 * E 2 3 = E 2 3 := by
      rw [← hP_def 1, hP_E 1 2 3, if_neg (by decide)]
    have h5 : Mf 4 * Mf 4 * E 0 1 = E 0 1 := by
      rw [← hP_def 4, hP_E 4 0 1, if_neg (by decide)]
    calc Mf 4 * Mf 1 * Mf 3 * Mf 0 * Mf 2 * (Mf 2 * Mf 0 * Mf 3 * Mf 1 * Mf 4) * E 0 1
        = Mf 4 * Mf 1 * Mf 3 * Mf 0 * (Mf 2 * Mf 2 * E 3 4) * Mf 0 * Mf 3 * Mf 1 * Mf 4 := by
          have hstep : Mf 0 * Mf 3 * Mf 1 * Mf 4 * E 0 1 = E 3 4 * Mf 0 * Mf 3 * Mf 1 * Mf 4 := by
            calc Mf 0 * Mf 3 * Mf 1 * Mf 4 * E 0 1
                = Mf 0 * Mf 3 * Mf 1 * (Mf 4 * E 0 1) := by simp only [Matrix.mul_assoc]
              _ = Mf 0 * Mf 3 * (Mf 1 * E 2 3) * Mf 4 := by
                  rw [hMf_E 4 0 1 2 3 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
              _ = Mf 0 * (Mf 3 * E 0 4) * Mf 1 * Mf 4 := by
                  rw [hMf_E 1 2 3 0 4 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
              _ = (Mf 0 * E 1 2) * Mf 3 * Mf 1 * Mf 4 := by
                  rw [hMf_E 3 0 4 1 2 (by decide) (by decide) (by decide)]; simp only [Matrix.mul_assoc]
              _ = E 3 4 * Mf 0 * Mf 3 * Mf 1 * Mf 4 := by
                  rw [hMf_E 0 1 2 3 4 (by decide) (by decide) (by decide)]
          calc Mf 4 * Mf 1 * Mf 3 * Mf 0 * Mf 2 * (Mf 2 * Mf 0 * Mf 3 * Mf 1 * Mf 4) * E 0 1
              = Mf 4 * Mf 1 * Mf 3 * Mf 0 * Mf 2 * Mf 2 * (Mf 0 * Mf 3 * Mf 1 * Mf 4 * E 0 1) := by
                simp only [Matrix.mul_assoc]
            _ = Mf 4 * Mf 1 * Mf 3 * Mf 0 * Mf 2 * Mf 2 * (E 3 4 * Mf 0 * Mf 3 * Mf 1 * Mf 4) := by
                rw [hstep]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Mf 4 * Mf 1 * Mf 3 * (Mf 0 * Mf 0 * E 1 2) * Mf 3 * Mf 1 * Mf 4 := by
          rw [h1]
          have hstep : E 3 4 * Mf 0 = Mf 0 * E 1 2 :=
            (hMf_E 0 1 2 3 4 (by decide) (by decide) (by decide)).symm
          calc Mf 4 * Mf 1 * Mf 3 * Mf 0 * E 3 4 * Mf 0 * Mf 3 * Mf 1 * Mf 4
              = Mf 4 * Mf 1 * Mf 3 * Mf 0 * (E 3 4 * Mf 0) * Mf 3 * Mf 1 * Mf 4 := by
                simp only [Matrix.mul_assoc]
            _ = Mf 4 * Mf 1 * Mf 3 * Mf 0 * (Mf 0 * E 1 2) * Mf 3 * Mf 1 * Mf 4 := by rw [hstep]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Mf 4 * Mf 1 * (Mf 3 * Mf 3 * E 0 4) * Mf 1 * Mf 4 := by
          rw [h2]
          have hstep : E 1 2 * Mf 3 = Mf 3 * E 0 4 :=
            (hMf_E 3 0 4 1 2 (by decide) (by decide) (by decide)).symm
          calc Mf 4 * Mf 1 * Mf 3 * E 1 2 * Mf 3 * Mf 1 * Mf 4
              = Mf 4 * Mf 1 * Mf 3 * (E 1 2 * Mf 3) * Mf 1 * Mf 4 := by simp only [Matrix.mul_assoc]
            _ = Mf 4 * Mf 1 * Mf 3 * (Mf 3 * E 0 4) * Mf 1 * Mf 4 := by rw [hstep]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Mf 4 * (Mf 1 * Mf 1 * E 2 3) * Mf 4 := by
          rw [h3]
          have hstep : E 0 4 * Mf 1 = Mf 1 * E 2 3 :=
            (hMf_E 1 2 3 0 4 (by decide) (by decide) (by decide)).symm
          calc Mf 4 * Mf 1 * E 0 4 * Mf 1 * Mf 4
              = Mf 4 * Mf 1 * (E 0 4 * Mf 1) * Mf 4 := by simp only [Matrix.mul_assoc]
            _ = Mf 4 * Mf 1 * (Mf 1 * E 2 3) * Mf 4 := by rw [hstep]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Mf 4 * Mf 4 * E 0 1 := by
          rw [h4]
          have hstep : E 2 3 * Mf 4 = Mf 4 * E 0 1 :=
            (hMf_E 4 0 1 2 3 (by decide) (by decide) (by decide)).symm
          calc Mf 4 * E 2 3 * Mf 4 = Mf 4 * (E 2 3 * Mf 4) := Matrix.mul_assoc _ _ _
            _ = Mf 4 * (Mf 4 * E 0 1) := by rw [hstep]
            _ = Mf 4 * Mf 4 * E 0 1 := (Matrix.mul_assoc _ _ _).symm
      _ = E 0 1 := h5
  have hS5_IV : S5 * IV = -IV * S5 := by
    calc S5 * IV
        = Mf 2 * Mf 0 * Mf 3 * Mf 1 * (Mf 4 * IV) := by simp only [S5, Matrix.mul_assoc]
      _ = -(Mf 2 * Mf 0 * Mf 3 * (Mf 1 * IV) * Mf 4) := by
          rw [hMf_IV 4]; simp only [neg_mul, mul_neg, Matrix.mul_assoc]
      _ = Mf 2 * Mf 0 * (Mf 3 * IV) * Mf 1 * Mf 4 := by
          rw [hMf_IV 1]; simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -(Mf 2 * (Mf 0 * IV) * Mf 3 * Mf 1 * Mf 4) := by
          rw [hMf_IV 3]; simp only [neg_mul, mul_neg, Matrix.mul_assoc]
      _ = (Mf 2 * IV) * Mf 0 * Mf 3 * Mf 1 * Mf 4 := by
          rw [hMf_IV 0]; simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -IV * S5 := by
          rw [hMf_IV 2]; simp only [S5, Matrix.mul_assoc]
  obtain ⟨w0, hE01w, hw01⟩ := exists_unit_in_Epq (hEsi 0 1).2 (hEtr 0 1 (by decide))
  let Jw0 := IV.mulVec w0
  have hE01Jw : (E 0 1).mulVec Jw0 = Jw0 := by
    dsimp only [Jw0]
    rw [mulVec_mulVec, ← hIV_E_comm 0 1 (by decide), ← mulVec_mulVec, hE01w]
  have hIV_Jw0 : IV.mulVec Jw0 = -w0 := by
    dsimp only [Jw0]
    rw [mulVec_mulVec, hIV_sq, neg_mulVec, ← hE01w, mulVec_mulVec, (hPeE 0 1).1, hE01w]
  have hJw01 : ip Jw0 Jw0 = 1 := by
    rw [ip_mulVec_transpose, hIV_T, neg_mulVec, ip_neg_right, hIV_Jw0, ip_neg_right, neg_neg, hw01]
  have hw0Jw0 : ip w0 Jw0 = 0 := by
    have h := ip_mulVec_transpose IV w0 w0
    rw [hIV_T, neg_mulVec, ip_neg_right, ip_comm] at h
    linarith
  have hE01_decomp : E 0 1 = rankOne w0 + rankOne Jw0 :=
    proj_eq_rankOne_add (hEsi 0 1).1 (hEsi 0 1).2 (hEtr 0 1 (by decide))
      hE01w hE01Jw hw01 hJw01 hw0Jw0
  have hS5_sq_w0 : S5.mulVec (S5.mulVec w0) = w0 := by
    have hS5w_in : (E 0 1).mulVec (S5.mulVec w0) = S5.mulVec w0 := by
      rw [mulVec_mulVec, ← hS5_E01, ← mulVec_mulVec, hE01w]
    have hS5w_exp0 : S5.mulVec w0 = ip w0 (S5.mulVec w0) • w0 + ip Jw0 (S5.mulVec w0) • Jw0 := by
      conv_lhs => rw [← hS5w_in, hE01_decomp, add_mulVec, rankOne_mulVec, rankOne_mulVec]
    have hnorm : ip (S5.mulVec w0) (S5.mulVec w0) = 1 := by
      rw [ip_mulVec_transpose, mulVec_mulVec, ← hE01w, mulVec_mulVec, hS5_orth, hE01w, hw01]
    generalize ip w0 (S5.mulVec w0) = a at hS5w_exp0
    generalize ip Jw0 (S5.mulVec w0) = b at hS5w_exp0
    have ha2b2 : a * a + b * b = 1 := by
      rw [hS5w_exp0] at hnorm
      simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, hw01, hJw01, hw0Jw0,
        ip_comm Jw0 w0] at hnorm
      linarith
    have hS5Jw : S5.mulVec Jw0 = b • w0 + (-a) • Jw0 := by
      have h1 : S5.mulVec Jw0 = -(IV.mulVec (S5.mulVec w0)) := by
        dsimp only [Jw0]
        rw [mulVec_mulVec, hS5_IV, neg_mul, neg_mulVec, ← mulVec_mulVec]
      calc S5.mulVec Jw0 = -(IV.mulVec (S5.mulVec w0)) := h1
        _ = -(IV.mulVec (a • w0 + b • Jw0)) := by rw [hS5w_exp0]
        _ = -(a • Jw0 + b • (-w0)) := by rw [mulVec_add, mulVec_smul, mulVec_smul, hIV_Jw0]
        _ = b • w0 + (-a) • Jw0 := by
            funext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    calc S5.mulVec (S5.mulVec w0)
        = S5.mulVec (a • w0 + b • Jw0) := by rw [hS5w_exp0]
      _ = a • (a • w0 + b • Jw0) + b • (b • w0 + (-a) • Jw0) := by
          rw [mulVec_add, mulVec_smul, mulVec_smul, hS5w_exp0, hS5Jw]
      _ = w0 := by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc a * (a * w0 i + b * Jw0 i) + b * (b * w0 i + -a * Jw0 i)
              = (a * a + b * b) * w0 i := by ring
            _ = w0 i := by rw [ha2b2, one_mul]
  have hex_u01 : ∃ u01 : V21, (E 0 1).mulVec u01 = u01 ∧ ip u01 u01 = 1 ∧ S5.mulVec u01 = u01 := by
    by_cases hsum0 : w0 + S5.mulVec w0 = 0
    · have hneg : S5.mulVec w0 = -w0 := by
        funext i
        have hi := congrFun hsum0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        simp only [Pi.neg_apply]; linarith
      refine ⟨Jw0, hE01Jw, hJw01, ?_⟩
      have h1 : S5.mulVec Jw0 = -(IV.mulVec (S5.mulVec w0)) := by
        dsimp only [Jw0]
        rw [mulVec_mulVec, hS5_IV, neg_mul, neg_mulVec, ← mulVec_mulVec]
      rw [h1, hneg, mulVec_neg, neg_neg]
    · let v := w0 + S5.mulVec w0
      have hpos : 0 < ip v v := ip_self_pos hsum0
      let r := Real.sqrt (ip v v)
      have hEv : (E 0 1).mulVec v = v := by
        dsimp only [v]
        rw [mulVec_add, hE01w, mulVec_mulVec, ← hS5_E01, ← mulVec_mulVec, hE01w]
      have hSv : S5.mulVec v = v := by
        simp only [v, mulVec_add, hS5_sq_w0, add_comm]
      refine ⟨r⁻¹ • v, by rw [mulVec_smul, hEv], ?_, by rw [mulVec_smul, hSv]⟩
      rw [ip_smul_left, ip_smul_right]
      have hrr : r * r = ip v v := Real.mul_self_sqrt hpos.le
      calc r⁻¹ * (r⁻¹ * ip v v) = (r * r)⁻¹ * ip v v := by ring
        _ = (ip v v)⁻¹ * ip v v := by rw [hrr]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
  obtain ⟨u01, hE01_u01, hu01_1, hS5_u01⟩ := hex_u01
  let C5 : Fin 5 → Fin 5 → Fin 5 → M21 := fun a b c => Mf a * Mf 0 * Mf b * Mf 1 * Mf c
  have hC5_swap_r : ∀ a b c : Fin 5, b ≠ c → b ≠ 0 → b ≠ 1 → c ≠ 0 → c ≠ 1 →
      C5 a c b * E 0 1 = -(C5 a b c * E 0 1) := by
    intro a b c hbc hb0 hb1 hc0 hc1
    have ht := htriple_anti 1 c b 0 1 (by decide) (Ne.symm hc1) (Ne.symm hb1) (Ne.symm hbc)
      (Or.inr rfl) hc0 hc1 hb0 hb1
    calc C5 a c b * E 0 1 = (Mf a * Mf 0) * (Mf c * Mf 1 * Mf b * E 0 1) := by
            simp only [C5, Matrix.mul_assoc]
      _ = (Mf a * Mf 0) * (-(Mf b * Mf 1 * Mf c * E 0 1)) := by rw [ht]
      _ = -(C5 a b c * E 0 1) := by simp only [C5, mul_neg, Matrix.mul_assoc]
  have hC5_swap_l : ∀ a b c : Fin 5, a ≠ b → a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      c ≠ 0 → c ≠ 1 → a ≠ c → b ≠ c →
      C5 b a c * E 0 1 = -(C5 a b c * E 0 1) := by
    intro a b c hab ha0 ha1 hb0 hb1 hc0 hc1 hac hbc
    have hstep : Mf 1 * Mf c * E 0 1 = E 0 c * (Mf 1 * Mf c) := by
      obtain ⟨s, t, hst, _, _, h1, _, hmem⟩ := exists_compl_pair (by decide : (0 : Fin 5) ≠ 1) hc0 hc1
      have h1s : (1 : Fin 5) ≠ s := fun h => by
        have := congrArg (fun T : Finset (Fin 5) => s ∈ T) h1
        simp [h] at this
      have h1t : (1 : Fin 5) ≠ t := fun h => by
        have := congrArg (fun T : Finset (Fin 5) => t ∈ T) h1
        simp [h] at this
      have h2 : insert (1 : Fin 5) ({s, t} : Finset (Fin 5)) = Finset.univ \ {0, c} := by
        ext k
        have hk := congrArg (fun T : Finset (Fin 5) => k ∈ T) h1
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk ⊢
        have hkiff : (k = c ∨ k = 0 ∨ k = 1) ↔ ¬(k = s ∨ k = t) := Eq.to_iff hk
        constructor
        · rintro (rfl | hst') (h0 | hc)
          · exact (by decide : (1 : Fin 5) ≠ 0) h0
          · exact hc1.symm hc
          · exact hkiff.mp (Or.inr (Or.inl h0)) hst'
          · exact hkiff.mp (Or.inl hc) hst'
        · intro hnot
          by_cases hk1 : k = 1
          · exact Or.inl hk1
          · right
            by_contra hnotst
            rcases hkiff.mpr hnotst with rfl | rfl | rfl
            · exact hnot (Or.inr rfl)
            · exact hnot (Or.inl rfl)
            · exact hk1 rfl
      calc Mf 1 * Mf c * E 0 1 = Mf 1 * (Mf c * E 0 1) := Matrix.mul_assoc _ _ _
        _ = Mf 1 * (E s t * Mf c) := by rw [hMf_E c 0 1 s t hc0 hc1 h1]
        _ = (Mf 1 * E s t) * Mf c := (Matrix.mul_assoc _ _ _).symm
        _ = (E 0 c * Mf 1) * Mf c := by rw [hMf_E 1 s t 0 c h1s h1t h2]
        _ = E 0 c * (Mf 1 * Mf c) := Matrix.mul_assoc _ _ _
    have h0ltc : (0 : Fin 5) < c := by omega
    have ht := htriple_anti 0 b a 0 c h0ltc (Ne.symm hb0) (Ne.symm ha0) (Ne.symm hab)
      (Or.inl rfl) hb0 hbc ha0 hac
    calc C5 b a c * E 0 1
        = (Mf b * Mf 0 * Mf a) * (Mf 1 * Mf c * E 0 1) := by simp only [C5, Matrix.mul_assoc]
      _ = (Mf b * Mf 0 * Mf a * E 0 c) * (Mf 1 * Mf c) := by rw [hstep]; simp only [Matrix.mul_assoc]
      _ = (-(Mf a * Mf 0 * Mf b * E 0 c)) * (Mf 1 * Mf c) := by rw [ht]
      _ = -(Mf a * Mf 0 * Mf b * (E 0 c * (Mf 1 * Mf c))) := by
          simp only [neg_mul, Matrix.mul_assoc]
      _ = -(Mf a * Mf 0 * Mf b * (Mf 1 * Mf c * E 0 1)) := by rw [← hstep]
      _ = -(C5 a b c * E 0 1) := by simp only [C5, Matrix.mul_assoc]
  have hC5_234 : (C5 2 3 4).mulVec u01 = u01 := hS5_u01
  have hC5_243 : (C5 2 4 3).mulVec u01 = -u01 := by
    rw [← hE01_u01, mulVec_mulVec, hC5_swap_r 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      neg_mulVec, ← mulVec_mulVec, hE01_u01, hC5_234]
  have hC5_324 : (C5 3 2 4).mulVec u01 = -u01 := by
    rw [← hE01_u01, mulVec_mulVec,
      hC5_swap_l 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      neg_mulVec, ← mulVec_mulVec, hE01_u01, hC5_234]
  have hC5_342 : (C5 3 4 2).mulVec u01 = u01 := by
    rw [← hE01_u01, mulVec_mulVec, hC5_swap_r 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      neg_mulVec, ← mulVec_mulVec, hE01_u01, hC5_324, neg_neg]
  have hC5_423 : (C5 4 2 3).mulVec u01 = u01 := by
    rw [← hE01_u01, mulVec_mulVec,
      hC5_swap_l 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      neg_mulVec, ← mulVec_mulVec, hE01_u01, hC5_243, neg_neg]
  have hC5_432 : (C5 4 3 2).mulVec u01 = -u01 := by
    rw [← hE01_u01, mulVec_mulVec, hC5_swap_r 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      neg_mulVec, ← mulVec_mulVec, hE01_u01, hC5_423]
  exact ⟨u01, hE01_u01, hu01_1, hC5_234, hC5_243, hC5_324, hC5_342, hC5_423, hC5_432⟩

private lemma petersenU_bridge
    {Mf P : Fin 5 → M21} {E : Fin 5 → Fin 5 → M21} {u01 : V21}
    (hMfT : ∀ p, (Mf p).transpose = Mf p)
    (hP_def : ∀ p, P p = Mf p * Mf p)
    (hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → Mf r * E p q = E s t * Mf r)
    (hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q)
    (hE01_u01 : (E 0 1).mulVec u01 = u01)
    (hu01_1 : ip u01 u01 = 1)
    (a b c : Fin 5) (sgn : ℝ)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcyc : (Mf b * Mf 0 * Mf a * Mf 1 * Mf c).mulVec u01 = sgn • u01) :
    (Mf a).mulVec ((Mf 1).mulVec ((Mf c).mulVec u01)) = sgn • ((Mf 0).mulVec ((Mf b).mulVec u01)) ∧
    (Mf a).mulVec ((Mf 0).mulVec ((Mf b).mulVec u01)) = sgn • ((Mf 1).mulVec ((Mf c).mulVec u01)) := by
  have h1 : insert c ({0, 1} : Finset (Fin 5)) = Finset.univ \ {a, b} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    fin_cases k <;> simp <;> omega
  have h2 : insert (1 : Fin 5) ({a, b} : Finset (Fin 5)) = Finset.univ \ {0, c} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    fin_cases k <;> simp <;> omega
  have h3 : insert a ({0, c} : Finset (Fin 5)) = Finset.univ \ {1, b} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    fin_cases k <;> simp <;> omega
  have h4 : insert (0 : Fin 5) ({1, b} : Finset (Fin 5)) = Finset.univ \ {a, c} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    fin_cases k <;> simp <;> omega
  have hcompb : insert b ({0, 1} : Finset (Fin 5)) = Finset.univ \ {a, c} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    fin_cases k <;> simp <;> omega
  have hisom : ∀ (r p q : Fin 5) (w : V21), r ≠ p → r ≠ q → (E p q).mulVec w = w →
      ip ((Mf r).mulVec w) ((Mf r).mulVec w) = ip w w := fun r p q w hrp hrq hEw => by
    rw [ip_mulVec_symm (hMfT r), mulVec_mulVec, ← hP_def r]
    conv_lhs => arg 2; arg 2; rw [← hEw]
    rw [mulVec_mulVec, hP_E r p q, if_neg (by tauto), hEw]
  let v := (Mf a).mulVec ((Mf 1).mulVec ((Mf c).mulVec u01))
  have h_c : (E a b).mulVec ((Mf c).mulVec u01) = (Mf c).mulVec u01 := by
    rw [mulVec_mulVec, ← hMf_E c 0 1 a b hc0 hc1 h1, ← mulVec_mulVec, hE01_u01]
  have h0c_in : (E 0 c).mulVec ((Mf 1).mulVec ((Mf c).mulVec u01)) = (Mf 1).mulVec ((Mf c).mulVec u01) := by
    rw [mulVec_mulVec, ← hMf_E 1 a b 0 c (Ne.symm ha1) (Ne.symm hb1) h2, ← mulVec_mulVec, h_c]
  have hv_in : (E 1 b).mulVec v = v := by
    rw [mulVec_mulVec, ← hMf_E a 0 c 1 b ha0 hac h3, ← mulVec_mulVec, h0c_in]
  have h0v_in : (E a c).mulVec ((Mf 0).mulVec v) = (Mf 0).mulVec v := by
    rw [mulVec_mulVec, ← hMf_E 0 1 b a c (by decide) (Ne.symm hb0) h4, ← mulVec_mulVec, hv_in]
  have hbv : (Mf b).mulVec ((Mf 0).mulVec v) = sgn • u01 := by
    simpa only [v, mulVec_mulVec, Matrix.mul_assoc] using hcyc
  have hdir1 : v = sgn • ((Mf 0).mulVec ((Mf b).mulVec u01)) := by
    have hstep1 : (Mf 0).mulVec v = sgn • ((Mf b).mulVec u01) := by
      have h := congrArg (Mf b).mulVec hbv
      rw [mulVec_smul, mulVec_mulVec, ← h0v_in, mulVec_mulVec, ← hP_def b,
        hP_E b a c, if_neg (by tauto), h0v_in] at h
      exact h
    have h := congrArg (Mf 0).mulVec hstep1
    rw [mulVec_smul, mulVec_mulVec, ← hv_in, mulVec_mulVec, ← hP_def 0,
      hP_E 0 1 b, if_neg (by tauto), hv_in] at h
    exact h
  refine ⟨hdir1, ?_⟩
  have hsgn2 : sgn * sgn = 1 := by
    have h_b : (E a c).mulVec ((Mf b).mulVec u01) = (Mf b).mulVec u01 := by
      rw [mulVec_mulVec, ← hMf_E b 0 1 a c hb0 hb1 hcompb, ← mulVec_mulVec, hE01_u01]
    have h1norm : ip ((Mf 0).mulVec ((Mf b).mulVec u01)) ((Mf 0).mulVec ((Mf b).mulVec u01)) = 1 := by
      rw [hisom 0 a c _ (Ne.symm ha0) (Ne.symm hc0) h_b, hisom b 0 1 _ hb0 hb1 hE01_u01, hu01_1]
    have hvnorm : ip v v = 1 := by
      dsimp only [v]
      rw [hisom a 0 c _ ha0 hac h0c_in, hisom 1 a b _ (Ne.symm ha1) (Ne.symm hb1) h_c,
        hisom c 0 1 _ hc0 hc1 hE01_u01, hu01_1]
    rw [hdir1, ip_smul_left, ip_smul_right, h1norm, mul_one] at hvnorm
    exact hvnorm
  have h := congrArg (Mf a).mulVec hdir1
  rw [mulVec_smul] at h
  have hlv : (Mf a).mulVec v = (Mf 1).mulVec ((Mf c).mulVec u01) := by
    dsimp only [v]
    rw [mulVec_mulVec, ← h0c_in, mulVec_mulVec, ← hP_def a,
      hP_E a 0 c, if_neg (by tauto), h0c_in]
  rw [hlv] at h
  have h2' := congrArg (fun x : V21 => sgn • x) h.symm
  rw [smul_smul, hsgn2, one_smul] at h2'
  exact h2'

private lemma petersenU_action
    {Mf P : Fin 5 → M21} {E : Fin 5 → Fin 5 → M21} {u01 : V21}
    (hMfT : ∀ p, (Mf p).transpose = Mf p)
    (hP_def : ∀ p, P p = Mf p * Mf p)
    (hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → Mf r * E p q = E s t * Mf r)
    (hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q)
    (hE01_u01 : (E 0 1).mulVec u01 = u01)
    (hu01_1 : ip u01 u01 = 1)
    (hC5_234 : (Mf 2 * Mf 0 * Mf 3 * Mf 1 * Mf 4).mulVec u01 = u01)
    (hC5_243 : (Mf 2 * Mf 0 * Mf 4 * Mf 1 * Mf 3).mulVec u01 = -u01)
    (hC5_324 : (Mf 3 * Mf 0 * Mf 2 * Mf 1 * Mf 4).mulVec u01 = -u01)
    (hC5_342 : (Mf 3 * Mf 0 * Mf 4 * Mf 1 * Mf 2).mulVec u01 = u01)
    (hC5_423 : (Mf 4 * Mf 0 * Mf 2 * Mf 1 * Mf 3).mulVec u01 = u01)
    (hC5_432 : (Mf 4 * Mf 0 * Mf 3 * Mf 1 * Mf 2).mulVec u01 = -u01)
    {r p q s t : Fin 5} (hpq : p < q) (hst : s < t) (hrp : r ≠ p) (hrq : r ≠ q)
    (hcomp : insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t}) :
    (Mf r).mulVec (petersenU Mf u01 p q) = permSign5 r p q s t • petersenU Mf u01 s t := by
  have hP_u01 : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → (Mf k).mulVec ((Mf k).mulVec u01) = u01 := fun k hk0 hk1 => by
    rw [mulVec_mulVec, ← hE01_u01, mulVec_mulVec, ← hP_def k,
      hP_E k 0 1, if_neg (by tauto), hE01_u01]
  have hP_Mf_u01 : ∀ r1 r2 s0 t0 : Fin 5, r2 ≠ 0 → r2 ≠ 1 → r1 ≠ s0 → r1 ≠ t0 →
      insert r2 ({0, 1} : Finset (Fin 5)) = Finset.univ \ {s0, t0} →
      (Mf r1).mulVec ((Mf r1).mulVec ((Mf r2).mulVec u01)) = (Mf r2).mulVec u01 := by
    intro r1 r2 s0 t0 hr20 hr21 hr1s hr1t hcomp0
    have hin : (E s0 t0).mulVec ((Mf r2).mulVec u01) = (Mf r2).mulVec u01 := by
      rw [mulVec_mulVec, ← hMf_E r2 0 1 s0 t0 hr20 hr21 hcomp0, ← mulVec_mulVec, hE01_u01]
    rw [mulVec_mulVec, ← hin, mulVec_mulVec, ← hP_def r1,
      hP_E r1 s0 t0, if_neg (by tauto), hin]
  have hbr_324 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 3 2 4 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_234)
  have hbr_423 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 4 2 3 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_243)
  have hbr_234 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 2 3 4 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_324)
  have hbr_432 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 4 3 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_342)
  have hbr_243 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 2 4 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_423)
  have hbr_342 := petersenU_bridge hMfT hP_def hMf_E hP_E hE01_u01 hu01_1 3 4 2 (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simpa using hC5_432)
  have hact_pos : ∀ (r0 p0 q0 s0 t0 : Fin 5),
      r = r0 → p = p0 → q = q0 → s0 < t0 →
      insert r0 ({p0, q0} : Finset (Fin 5)) = Finset.univ \ {s0, t0} →
      permSignEven r0 p0 q0 s0 t0 = true →
      ((Mf r0).mulVec (petersenU Mf u01 p0 q0) = petersenU Mf u01 s0 t0) →
      (Mf r).mulVec (petersenU Mf u01 p q) = permSign5 r p q s t • petersenU Mf u01 s t := by
    rintro r0 p0 q0 s0 t0 rfl rfl rfl hs0t0 hcomp0 hsign hgoal
    rcases complPair_unique hst hs0t0 hcomp hcomp0 with ⟨rfl, rfl⟩
    rw [permSign5, hsign, if_pos rfl, one_smul]
    exact hgoal
  have hact_neg : ∀ (r0 p0 q0 s0 t0 : Fin 5),
      r = r0 → p = p0 → q = q0 → s0 < t0 →
      insert r0 ({p0, q0} : Finset (Fin 5)) = Finset.univ \ {s0, t0} →
      permSignEven r0 p0 q0 s0 t0 = false →
      ((Mf r0).mulVec (petersenU Mf u01 p0 q0) = -(petersenU Mf u01 s0 t0)) →
      (Mf r).mulVec (petersenU Mf u01 p q) = permSign5 r p q s t • petersenU Mf u01 s t := by
    rintro r0 p0 q0 s0 t0 rfl rfl rfl hs0t0 hcomp0 hsign hgoal
    rcases complPair_unique hst hs0t0 hcomp hcomp0 with ⟨rfl, rfl⟩
    rw [permSign5, hsign, if_neg Bool.false_ne_true, neg_smul, one_smul]
    exact hgoal
  fin_cases r <;> fin_cases p <;> fin_cases q
  all_goals first
    | exact absurd hpq (by decide)
    | exact absurd rfl hrp
    | exact absurd rfl hrq
    | skip
  · exact hact_pos 0 1 2 3 4 rfl rfl rfl (by decide) (by decide) (by decide)
      (hP_Mf_u01 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hact_neg 0 1 3 2 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 0).mulVec ((Mf 0).mulVec ((Mf 3).mulVec u01)) = -(-((Mf 3).mulVec u01))
      rw [neg_neg]; exact hP_Mf_u01 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hact_pos 0 1 4 2 3 rfl rfl rfl (by decide) (by decide) (by decide)
      (hP_Mf_u01 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hact_pos 0 2 3 1 4 rfl rfl rfl (by decide) (by decide) (by decide) rfl
  · exact hact_neg 0 2 4 1 3 rfl rfl rfl (by decide) (by decide) (by decide) (mulVec_neg _ _)
  · exact hact_pos 0 3 4 1 2 rfl rfl rfl (by decide) (by decide) (by decide) rfl
  · exact hact_neg 1 0 2 3 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 1).mulVec (-((Mf 1).mulVec ((Mf 2).mulVec u01))) = -((Mf 2).mulVec u01)
      rw [mulVec_neg, hP_Mf_u01 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)])
  · exact hact_pos 1 0 3 2 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 1).mulVec (-((Mf 1).mulVec ((Mf 3).mulVec u01))) = -((Mf 3).mulVec u01)
      rw [mulVec_neg, hP_Mf_u01 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)])
  · exact hact_neg 1 0 4 2 3 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 1).mulVec (-((Mf 1).mulVec ((Mf 4).mulVec u01))) = -((Mf 4).mulVec u01)
      rw [mulVec_neg, hP_Mf_u01 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)])
  · exact hact_neg 1 2 3 0 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 1).mulVec ((Mf 4).mulVec u01) = -(-((Mf 1).mulVec ((Mf 4).mulVec u01)))
      rw [neg_neg])
  · exact hact_pos 1 2 4 0 3 rfl rfl rfl (by decide) (by decide) (by decide) (mulVec_neg _ _)
  · exact hact_neg 1 3 4 0 2 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 1).mulVec ((Mf 2).mulVec u01) = -(-((Mf 1).mulVec ((Mf 2).mulVec u01)))
      rw [neg_neg])
  · exact hact_pos 2 0 1 3 4 rfl rfl rfl (by decide) (by decide) (by decide) rfl
  · exact hact_neg 2 0 3 1 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 2).mulVec (-((Mf 1).mulVec ((Mf 3).mulVec u01))) = -((Mf 0).mulVec ((Mf 4).mulVec u01))
      rw [mulVec_neg, hbr_243.1, one_smul])
  · exact hact_pos 2 0 4 1 3 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 2).mulVec (-((Mf 1).mulVec ((Mf 4).mulVec u01))) = (Mf 0).mulVec ((Mf 3).mulVec u01)
      rw [mulVec_neg, hbr_234.1, neg_smul, one_smul, neg_neg])
  · exact hact_pos 2 1 3 0 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 2).mulVec ((Mf 0).mulVec ((Mf 3).mulVec u01)) = -((Mf 1).mulVec ((Mf 4).mulVec u01))
      rw [hbr_234.2, neg_smul, one_smul])
  · exact hact_neg 2 1 4 0 3 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 2).mulVec ((Mf 0).mulVec ((Mf 4).mulVec u01)) = -(-((Mf 1).mulVec ((Mf 3).mulVec u01)))
      rw [neg_neg, hbr_243.2, one_smul])
  · exact hact_pos 2 3 4 0 1 rfl rfl rfl (by decide) (by decide) (by decide) (hP_u01 2 (by decide) (by decide))
  · exact hact_neg 3 0 1 2 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec u01 = -(-((Mf 3).mulVec u01)); rw [neg_neg])
  · exact hact_pos 3 0 2 1 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec (-((Mf 1).mulVec ((Mf 2).mulVec u01))) = (Mf 0).mulVec ((Mf 4).mulVec u01)
      rw [mulVec_neg, hbr_342.1, neg_smul, one_smul, neg_neg])
  · exact hact_neg 3 0 4 1 2 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec (-((Mf 1).mulVec ((Mf 4).mulVec u01))) = -((Mf 0).mulVec ((Mf 2).mulVec u01))
      rw [mulVec_neg, hbr_324.1, one_smul])
  · exact hact_neg 3 1 2 0 4 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec ((Mf 0).mulVec ((Mf 2).mulVec u01)) = -(-((Mf 1).mulVec ((Mf 4).mulVec u01)))
      rw [neg_neg, hbr_324.2, one_smul])
  · exact hact_pos 3 1 4 0 2 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec ((Mf 0).mulVec ((Mf 4).mulVec u01)) = -((Mf 1).mulVec ((Mf 2).mulVec u01))
      rw [hbr_342.2, neg_smul, one_smul])
  · exact hact_neg 3 2 4 0 1 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 3).mulVec (-((Mf 3).mulVec u01)) = -u01
      rw [mulVec_neg, hP_u01 3 (by decide) (by decide)])
  · exact hact_pos 4 0 1 2 3 rfl rfl rfl (by decide) (by decide) (by decide) rfl
  · exact hact_neg 4 0 2 1 3 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 4).mulVec (-((Mf 1).mulVec ((Mf 2).mulVec u01))) = -((Mf 0).mulVec ((Mf 3).mulVec u01))
      rw [mulVec_neg, hbr_432.1, one_smul])
  · exact hact_pos 4 0 3 1 2 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 4).mulVec (-((Mf 1).mulVec ((Mf 3).mulVec u01))) = (Mf 0).mulVec ((Mf 2).mulVec u01)
      rw [mulVec_neg, hbr_423.1, neg_smul, one_smul, neg_neg])
  · exact hact_pos 4 1 2 0 3 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 4).mulVec ((Mf 0).mulVec ((Mf 2).mulVec u01)) = -((Mf 1).mulVec ((Mf 3).mulVec u01))
      rw [hbr_423.2, neg_smul, one_smul])
  · exact hact_neg 4 1 3 0 2 rfl rfl rfl (by decide) (by decide) (by decide) (by
      change (Mf 4).mulVec ((Mf 0).mulVec ((Mf 3).mulVec u01)) = -(-((Mf 1).mulVec ((Mf 2).mulVec u01)))
      rw [neg_neg, hbr_432.2, one_smul])
  · exact hact_pos 4 2 3 0 1 rfl rfl rfl (by decide) (by decide) (by decide) (hP_u01 4 (by decide) (by decide))

private lemma petersenU_in_E_and_norm
    {Mf P : Fin 5 → M21} {E : Fin 5 → Fin 5 → M21} {u01 : V21}
    (hMfT : ∀ p, (Mf p).transpose = Mf p)
    (hP_def : ∀ p, P p = Mf p * Mf p)
    (hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} → Mf r * E p q = E s t * Mf r)
    (hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q)
    (hE01_u01 : (E 0 1).mulVec u01 = u01)
    (hu01_1 : ip u01 u01 = 1) :
    (∀ p q : Fin 5, p < q → (E p q).mulVec (petersenU Mf u01 p q) = petersenU Mf u01 p q) ∧
    (∀ p q : Fin 5, p < q → ip (petersenU Mf u01 p q) (petersenU Mf u01 p q) = 1) := by
  have hstep1 : ∀ (r s t : Fin 5), r ≠ 0 → r ≠ 1 →
      insert r ({0, 1} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (E s t).mulVec ((Mf r).mulVec u01) = (Mf r).mulVec u01 := fun r s t hr0 hr1 hcomp => by
    rw [mulVec_mulVec, ← hMf_E r 0 1 s t hr0 hr1 hcomp, ← mulVec_mulVec, hE01_u01]
  have hstep2 : ∀ (r1 r2 s1 t1 s2 t2 : Fin 5), r2 ≠ 0 → r2 ≠ 1 → r1 ≠ s1 → r1 ≠ t1 →
      insert r2 ({0, 1} : Finset (Fin 5)) = Finset.univ \ {s1, t1} →
      insert r1 ({s1, t1} : Finset (Fin 5)) = Finset.univ \ {s2, t2} →
      (E s2 t2).mulVec ((Mf r1).mulVec ((Mf r2).mulVec u01)) =
        (Mf r1).mulVec ((Mf r2).mulVec u01) := fun r1 r2 s1 t1 s2 t2 hr20 hr21 hr1s hr1t h1 h2 => by
    rw [mulVec_mulVec, ← hMf_E r1 s1 t1 s2 t2 hr1s hr1t h2, ← mulVec_mulVec,
      hstep1 r2 s1 t1 hr20 hr21 h1]
  have h1 : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → ip ((Mf r).mulVec u01) ((Mf r).mulVec u01) = 1 := fun r hr0 hr1 => by
    rw [ip_mulVec_symm (hMfT r), mulVec_mulVec, ← hP_def r]
    conv_lhs => arg 2; arg 2; rw [← hE01_u01]
    rw [mulVec_mulVec, hP_E r 0 1, if_neg (by tauto), hE01_u01, hu01_1]
  have h2 : ∀ r1 r2 s t : Fin 5, r2 ≠ 0 → r2 ≠ 1 → r1 ≠ s → r1 ≠ t →
      insert r2 ({0, 1} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      ip ((Mf r1).mulVec ((Mf r2).mulVec u01)) ((Mf r1).mulVec ((Mf r2).mulVec u01)) = 1 := by
    intro r1 r2 s t hr20 hr21 hr1s hr1t hcomp
    have hin : (E s t).mulVec ((Mf r2).mulVec u01) = (Mf r2).mulVec u01 :=
      hstep1 r2 s t hr20 hr21 hcomp
    rw [ip_mulVec_symm (hMfT r1), mulVec_mulVec, ← hP_def r1]
    conv_lhs => arg 2; arg 2; rw [← hin]
    rw [mulVec_mulVec, hP_E r1 s t, if_neg (by tauto), hin, h1 r2 hr20 hr21]
  constructor
  · intro p q hpq
    fin_cases p <;> fin_cases q
    all_goals first
      | exact absurd hpq (by decide)
      | (simp only [petersenU]; try (rw [mulVec_neg]; congr 1))
    · exact hE01_u01
    · exact hstep2 1 2 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep2 1 3 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep2 1 4 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep2 0 2 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep2 0 3 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep2 0 4 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hstep1 4 2 3 (by decide) (by decide) (by decide)
    · exact hstep1 3 2 4 (by decide) (by decide) (by decide)
    · exact hstep1 2 3 4 (by decide) (by decide) (by decide)
  · intro p q hpq
    fin_cases p <;> fin_cases q
    all_goals first
      | exact absurd hpq (by decide)
      | (simp only [petersenU]; try (rw [ip_neg_left, ip_neg_right, neg_neg]))
    · exact hu01_1
    · exact h2 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h2 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h2 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h2 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h2 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h2 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h1 4 (by decide) (by decide)
    · exact h1 3 (by decide) (by decide)
    · exact h1 2 (by decide) (by decide)

private lemma exists_petersen_frame
    {A : Fin 10 → M21} {e : V21} {J : M10}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hM3 : ∀ y, MOf A y * MOf A y * MOf A y = ip y y • MOf A y)
    (hM2tr : ∀ y, (MOf A y * MOf A y).trace = 12 * ip y y)
    (he1 : ip e e = 1) (hAe : ∀ s, (A s).mulVec e = 0)
    (hJT : J.transpose = -J) (hJ2 : J * J = -1)
    (hManticomm : ∀ y, MOf A y * MOf A (J.mulVec y) + MOf A (J.mulVec y) * MOf A y = 0)
    (hMJ2 : ∀ y, MOf A y * MOf A y = MOf A (J.mulVec y) * MOf A (J.mulVec y))
    (hOT42 : ∀ y x, ip e x = 0 →
      (∑ s, y s * pOf A s x) ^ 2 + (∑ s, J.mulVec y s * pOf A s x) ^ 2 +
      3 * ip y y * (∑ s, pOf A s x ^ 2) -
      4 * (∑ s, pOf A s x * ∑ i, (A s).mulVec x i * (MOf A y * MOf A y).mulVec x i) -
      4 * ip x x * (∑ i, (MOf A y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (MOf A y).mulVec x i) ^ 2) = 0)
    (hDec : ∀ y z, ip y y = 1 → ip y z = 0 → ip (J.mulVec y) z = 0 →
      (MOf A y * MOf A y - MOf A y) * MOf A z * (MOf A y * MOf A y + MOf A y) = 0)
    (f : Fin 5 → V10)
    (hff : ∀ p q : Fin 5, ip (f p) (f q) = if p = q then 1 else 0)
    (hfJ : ∀ p q : Fin 5, ip (f p) (J.mulVec (f q)) = 0) :
    ∃ (IV : M21) (u : Fin 5 → Fin 5 → V21),
      IV.transpose = -IV ∧
      IV * IV = -(1 - rankOne e) ∧
      (∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0) ∧
      (∀ p q a b : Fin 5, p < q → a < b →
        ip (u p q) (u a b) = (if p = a ∧ q = b then 1 else 0) ∧
        ip (u p q) (IV.mulVec (u a b)) = 0 ∧
        ip (IV.mulVec (u p q)) (IV.mulVec (u a b)) = (if p = a ∧ q = b then 1 else 0)) ∧
      (∀ x : V21, ip e x = 0 →
        x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
          ip x (u p q) • u p q + ip x (IV.mulVec (u p q)) • IV.mulVec (u p q) else 0) ∧
      (∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r)) ∧
      (∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r)) ∧
      (∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0) ∧
      (∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
        insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
        (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t) := by
  let Mf : Fin 5 → M21 := fun p => MOf A (f p)
  let MJf : Fin 5 → M21 := fun p => MOf A (J.mulVec (f p))
  let P : Fin 5 → M21 := fun p => Mf p * Mf p
  let Pe : M21 := 1 - rankOne e
  have hf1 : ∀ p : Fin 5, ip (f p) (f p) = 1 := fun p => by simpa using hff p p
  have hJf1 : ∀ p : Fin 5, ip (J.mulVec (f p)) (J.mulVec (f p)) = 1 := fun p => by
    rw [ip10_J_orth hJT hJ2, hf1 p]
  have hPJ : ∀ p : Fin 5, MJf p * MJf p = P p := fun p => (hMJ2 (f p)).symm
  have hPT : ∀ p : Fin 5, (P p).transpose = P p := fun p => proj_symm hAsymm (f p)
  have hPI : ∀ p : Fin 5, P p * P p = P p := fun p => proj_idemp hM3 (hf1 p)
  have hPtr : ∀ p : Fin 5, (P p).trace = 12 := fun p => by
    rw [show P p = MOf A (f p) * MOf A (f p) from rfl, hM2tr (f p), hf1 p, mul_one]
  have hPeT : Pe.transpose = Pe := by simp only [Pe, transpose_sub, transpose_one, rankOne_transpose]
  have hPeI : Pe * Pe = Pe := by
    have hre2 : rankOne e * rankOne e = rankOne e := by
      rw [rankOne_mul_rankOne, he1, one_smul]; rfl
    simp only [Pe, sub_mul, mul_sub, one_mul, mul_one, hre2]; abel
  have hPetr : Pe.trace = 20 := by
    simp only [Pe, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, rankOne_trace, he1]
    norm_cast
  have hPe_Mf : ∀ p : Fin 5, Pe * Mf p = Mf p ∧ Mf p * Pe = Mf p := fun p => by
    refine ⟨?_, ?_⟩
    · simp only [Pe, sub_mul, one_mul, Mf, rankOne_e_mul_MOf hAsymm hAe, sub_zero]
    · simp only [Pe, mul_sub, mul_one, Mf, MOf_mul_rankOne_e hAe, sub_zero]
  have hPe_MJf : ∀ p : Fin 5, Pe * MJf p = MJf p ∧ MJf p * Pe = MJf p := fun p => by
    refine ⟨?_, ?_⟩
    · simp only [Pe, sub_mul, one_mul, MJf, rankOne_e_mul_MOf hAsymm hAe, sub_zero]
    · simp only [Pe, mul_sub, mul_one, MJf, MOf_mul_rankOne_e hAe, sub_zero]
  have hPe_P : ∀ p : Fin 5, Pe * P p = P p := fun p => by
    calc Pe * P p = (Pe * Mf p) * Mf p := (Matrix.mul_assoc _ _ _).symm
      _ = P p := by rw [(hPe_Mf p).1]
  have hPe_comm : ∀ p : Fin 5, P p * Pe = Pe * P p := fun p => by
    rw [hPe_P p]
    calc P p * Pe = Mf p * (Mf p * Pe) := Matrix.mul_assoc _ _ _
      _ = P p := by rw [(hPe_Mf p).2]
  have hMf_P : ∀ p : Fin 5, P p * Mf p = Mf p ∧ Mf p * P p = Mf p := fun p => by
    have h3 : Mf p * Mf p * Mf p = Mf p := by simpa only [hf1 p, one_smul] using hM3 (f p)
    exact ⟨h3, by rw [← Matrix.mul_assoc]; exact h3⟩
  have hMJf_P : ∀ p : Fin 5, P p * MJf p = MJf p ∧ MJf p * P p = MJf p := fun p => by
    have h3 : MJf p * MJf p * MJf p = MJf p := by
      simpa only [hJf1 p, one_smul] using hM3 (J.mulVec (f p))
    rw [← hPJ p]
    exact ⟨h3, by rw [← Matrix.mul_assoc]; exact h3⟩
  have hswap_Mf : ∀ k r : Fin 5, k ≠ r →
      P k * Mf r = Mf r * (1 - P k) ∧ Mf r * P k = (1 - P k) * Mf r := fun k r hkr => by
    have hk1 : ip (f k) (f k) = 1 := hf1 k
    have hkr0 : ip (f k) (f r) = 0 := by simpa [hkr] using hff k r
    have hJkr0 : ip (J.mulVec (f k)) (f r) = 0 := by rw [ip_comm]; exact hfJ r k
    exact proj_MOf_swap
      (ker_proj_MOf_zero hAsymm hM3 he1 hAe hMJ2 hOT42 hk1 (f r))
      (proj_MOf_proj_zero hAsymm hM3 hAe hManticomm hOT42 hDec hk1 hkr0 hJkr0)
  have hswap_MJf : ∀ k r : Fin 5, k ≠ r →
      P k * MJf r = MJf r * (1 - P k) ∧ MJf r * P k = (1 - P k) * MJf r := fun k r hkr => by
    have hk1 : ip (f k) (f k) = 1 := hf1 k
    have hkr0 : ip (f k) (J.mulVec (f r)) = 0 := hfJ k r
    have hJkr0 : ip (J.mulVec (f k)) (J.mulVec (f r)) = 0 := by
      rw [ip10_J_orth hJT hJ2]; simpa [hkr] using hff k r
    exact proj_MOf_swap
      (ker_proj_MOf_zero hAsymm hM3 he1 hAe hMJ2 hOT42 hk1 (J.mulVec (f r)))
      (proj_MOf_proj_zero hAsymm hM3 hAe hManticomm hOT42 hDec hk1 hkr0 hJkr0)
  have hPcomm : ∀ p q : Fin 5, P p * P q = P q * P p := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rfl
    · exact (proj_comm_and_trace (hswap_Mf p q hpq).1 (hswap_Mf p q hpq).2 (hPtr q)).1
  have hP2tr : ∀ p q : Fin 5, p ≠ q → (P p * P q).trace = 6 := fun p q hpq =>
    (proj_comm_and_trace (hswap_Mf p q hpq).1 (hswap_Mf p q hpq).2 (hPtr q)).2
  let E : Fin 5 → Fin 5 → M21 := fun p q => Epq P Pe p q
  have hEsi : ∀ p q : Fin 5, (E p q).transpose = E p q ∧ E p q * E p q = E p q := fun p q =>
    Emat_symm_idemp hPT hPI hPcomm hPeT hPeI hPe_comm _
  have hEtr : ∀ p q : Fin 5, p < q → (E p q).trace = 2 := fun p q hpq =>
    Epq_trace hPT hPI hPcomm hPtr hP2tr hPeT hPeI hPetr hPe_P hPe_comm hpq
  have hsumE : (∑ p : Fin 5, ∑ q : Fin 5, if p < q then E p q else 0) = Pe :=
    sum_Epq_eq_Pe hPT hPI hPcomm hPtr hP2tr hPeT hPeI hPetr hPe_P hPe_comm
  have hEmul : ∀ p q a b : Fin 5, p < q → a < b →
      E p q * E a b = if p = a ∧ q = b then E p q else 0 := fun p q a b hpq hab => by
    rw [show E p q * E a b = Emat P Pe (Finset.univ \ {p, q}) * Emat P Pe (Finset.univ \ {a, b}) from rfl,
      Emat_mul_Emat hPI hPcomm hPeI hPe_comm]
    have hiff : (Finset.univ \ ({p, q} : Finset (Fin 5)) = Finset.univ \ {a, b}) ↔ (p = a ∧ q = b) := by
      constructor
      · intro heq
        have hcomp : ({p, q} : Finset (Fin 5)) = {a, b} := by
          ext k
          have hk := congrArg (fun T : Finset (Fin 5) => k ∈ T) heq
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
          tauto
        have hp : p ∈ ({a, b} : Finset (Fin 5)) := by rw [← hcomp]; simp
        have hq : q ∈ ({a, b} : Finset (Fin 5)) := by rw [← hcomp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        omega
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases h : p = a ∧ q = b
    · rw [if_pos (hiff.mpr h), if_pos h]; rfl
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hPeE : ∀ p q : Fin 5, Pe * E p q = E p q ∧ E p q * Pe = E p q := fun p q => by
    have h1 : Pe * E p q = E p q := by simp only [E, Epq, Emat, ← Matrix.mul_assoc, hPeI]
    have h2 : E p q * Pe = E p q := by
      have ht := congrArg Matrix.transpose h1
      rw [transpose_mul, hPeT, (hEsi p q).1] at ht; exact ht
    exact ⟨h1, h2⟩
  have hMf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      Mf r * E p q = E s t * Mf r := fun r p q s t hrp hrq hcomp =>
    op_mul_Epq_eq (hPe_Mf r) (hMf_P r) (fun k hkr => hswap_Mf k r hkr) hrp hrq hcomp
  have hMJf_E : ∀ r p q s t : Fin 5, r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      MJf r * E p q = E s t * MJf r := fun r p q s t hrp hrq hcomp =>
    op_mul_Epq_eq (hPe_MJf r) (hMJf_P r) (fun k hkr => hswap_MJf k r hkr) hrp hrq hcomp
  have hMf_E_zero : ∀ r p q : Fin 5, (r = p ∨ r = q) → Mf r * E p q = 0 := fun r p q h =>
    op_mul_Epq_zero hPI hPcomm hPe_comm (hMf_P r).2 h
  have hMJf_E_zero : ∀ r p q : Fin 5, (r = p ∨ r = q) → MJf r * E p q = 0 := fun r p q h =>
    op_mul_Epq_zero hPI hPcomm hPe_comm (hMJf_P r).2 h
  have hP_E : ∀ r p q : Fin 5, P r * E p q = if r = p ∨ r = q then 0 else E p q := fun r p q => by
    rw [show E p q = Emat P Pe (Finset.univ \ {p, q}) from rfl, P_mul_Emat hPI hPcomm hPe_comm]
    by_cases h : r = p ∨ r = q
    · have hnot : r ∉ Finset.univ \ ({p, q} : Finset (Fin 5)) := by simp [h]
      rw [if_neg hnot, if_pos h]
    · have hmem : r ∈ Finset.univ \ ({p, q} : Finset (Fin 5)) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
        exact h
      rw [if_pos hmem, if_neg h]
  -- Obtain canonical complex structure IV via build_canonical_IV
  obtain ⟨IV, hIV_T, hIV_sq, hIV_E_comm, hMJf_eq, hMf_IV⟩ :=
    build_canonical_IV hAsymm hManticomm (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hPJ hPI hPe_Mf hPe_MJf hMJf_P hEsi hsumE hEmul hPeE hMf_E hMJf_E hMf_E_zero hMJf_E_zero hP_E
  -- Obtain phase-locked unit vector u01 and all 6 5-cycles via build_phase_locked_u01
  obtain ⟨u01, hE01_u01, hu01_1, hC5_234, hC5_243, hC5_324, hC5_342, hC5_423, hC5_432⟩ :=
    build_phase_locked_u01 hAsymm hM3 hff (fun _ => rfl) (fun _ => rfl)
      hEsi hEtr hPeE hMf_E hMf_E_zero hP_E hIV_T hIV_sq hIV_E_comm hMf_IV
  -- Spanning-tree definition of the 10 basis vectors u p q (for p < q)
  let u : Fin 5 → Fin 5 → V21 := petersenU Mf u01
  have hu_props := petersenU_in_E_and_norm (fun k => MOf_symm hAsymm (f k)) (fun _ => rfl)
    hMf_E hP_E hE01_u01 hu01_1
  have hu_in_E : ∀ p q : Fin 5, p < q → (E p q).mulVec (u p q) = u p q := hu_props.1
  have hu_norm : ∀ p q : Fin 5, p < q → ip (u p q) (u p q) = 1 := hu_props.2
  have hE_rankOne : ∀ p q : Fin 5, p < q → E p q = rankOne (u p q) + rankOne (IV.mulVec (u p q)) := by
    intro p q hpq
    have hEJu : (E p q).mulVec (IV.mulVec (u p q)) = IV.mulVec (u p q) := by
      rw [mulVec_mulVec, ← hIV_E_comm p q hpq, ← mulVec_mulVec, hu_in_E p q hpq]
    have hIV_Ju : IV.mulVec (IV.mulVec (u p q)) = -u p q := by
      rw [mulVec_mulVec, hIV_sq, neg_mulVec, ← hu_in_E p q hpq, mulVec_mulVec, (hPeE p q).1, hu_in_E p q hpq]
    have hJu1 : ip (IV.mulVec (u p q)) (IV.mulVec (u p q)) = 1 := by
      rw [ip_mulVec_transpose, hIV_T, neg_mulVec, ip_neg_right, hIV_Ju, ip_neg_right, neg_neg, hu_norm p q hpq]
    have huJu : ip (u p q) (IV.mulVec (u p q)) = 0 := by
      have h := ip_mulVec_transpose IV (u p q) (u p q)
      rw [hIV_T, neg_mulVec, ip_neg_right, ip_comm] at h; linarith
    exact proj_eq_rankOne_add (hEsi p q).1 (hEsi p q).2 (hEtr p q hpq)
      (hu_in_E p q hpq) hEJu (hu_norm p q hpq) hJu1 huJu
  -- All 30 Petersen actions Mf r *ᵥ u p q = permSign5 r p q s t • u s t
  have hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (Mf r).mulVec (u p q) = permSign5 r p q s t • u s t :=
    fun _ _ _ _ _ hpq hst hrp hrq hcomp =>
      petersenU_action (fun k => MOf_symm hAsymm (f k)) (fun _ => rfl) hMf_E hP_E
        hE01_u01 hu01_1 hC5_234 hC5_243 hC5_324 hC5_342 hC5_423 hC5_432 hpq hst hrp hrq hcomp
  -- Package all conclusions of exists_petersen_frame!
  refine ⟨IV, u, hIV_T, hIV_sq, ?_, ?_, ?_, hMJf_eq, hMf_IV, ?_, hMf_u_act⟩
  · intro p q hpq
    have heE : ∀ v : V21, (E p q).mulVec v = v → ip e v = 0 := fun v hv => by
      have hPe_v : Pe.mulVec v = v := by rw [← hv, mulVec_mulVec, (hPeE p q).1]
      have hre : (rankOne e).mulVec v = 0 := by
        have h1 : v - (rankOne e).mulVec v = v := by
          simpa only [Pe, sub_mulVec, one_mulVec] using hPe_v
        funext i
        have hi := congrFun h1 i
        simp only [Pi.sub_apply] at hi
        simp only [Pi.zero_apply]; linarith
      rw [rankOne_mulVec] at hre
      have h := congrArg (fun z : V21 => ip e z) hre
      rw [ip_smul_right, he1, mul_one, ip_zero_right] at h
      exact h
    refine ⟨heE _ (hu_in_E p q hpq), heE _ ?_⟩
    rw [mulVec_mulVec, ← hIV_E_comm p q hpq, ← mulVec_mulVec, hu_in_E p q hpq]
  · intro p q a b hpq hab
    have hEJu : ∀ x y : Fin 5, x < y → (E x y).mulVec (IV.mulVec (u x y)) = IV.mulVec (u x y) := fun x y hxy => by
      rw [mulVec_mulVec, ← hIV_E_comm x y hxy, ← mulVec_mulVec, hu_in_E x y hxy]
    have hIV_Ju : ∀ x y : Fin 5, x < y → IV.mulVec (IV.mulVec (u x y)) = -u x y := fun x y hxy => by
      rw [mulVec_mulVec, hIV_sq, neg_mulVec, ← hu_in_E x y hxy, mulVec_mulVec, (hPeE x y).1, hu_in_E x y hxy]
    by_cases h : p = a ∧ q = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hu1 := hu_norm p q hpq
      have hJu1 : ip (IV.mulVec (u p q)) (IV.mulVec (u p q)) = 1 := by
        rw [ip_mulVec_transpose, hIV_T, neg_mulVec, ip_neg_right, hIV_Ju p q hpq, ip_neg_right, neg_neg, hu1]
      have huJu : ip (u p q) (IV.mulVec (u p q)) = 0 := by
        have h0 := ip_mulVec_transpose IV (u p q) (u p q)
        rw [hIV_T, neg_mulVec, ip_neg_right, ip_comm] at h0; linarith
      exact ⟨hu1, huJu, hJu1⟩
    · simp only [h, ↓reduceIte]
      have horth : ∀ v w : V21, (E p q).mulVec v = v → (E a b).mulVec w = w → ip v w = 0 := fun v w hv hw => by
        rw [← hv, ← hw, ip_mulVec_symm (hEsi p q).1, mulVec_mulVec, hEmul p q a b hpq hab,
          if_neg h, zero_mulVec, ip_zero_right]
      exact ⟨horth _ _ (hu_in_E p q hpq) (hu_in_E a b hab),
        horth _ _ (hu_in_E p q hpq) (hEJu a b hab),
        horth _ _ (hEJu p q hpq) (hEJu a b hab)⟩
  · intro x hxe
    have hPex : Pe.mulVec x = x := by
      simp only [Pe, sub_mulVec, one_mulVec, rankOne_mulVec, hxe, zero_smul, sub_zero]
    have hsum_mv : (∑ p : Fin 5, ∑ q : Fin 5, if p < q then E p q else 0).mulVec x =
        ∑ p : Fin 5, ∑ q : Fin 5, if p < q then (E p q).mulVec x else 0 := by
      funext i
      simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]; rfl
      · simp only [hpq, ↓reduceIte, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply]
    conv_lhs => rw [← hPex, ← hsumE, hsum_mv]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · rw [if_pos hpq, if_pos hpq, hE_rankOne p q hpq, add_mulVec, rankOne_mulVec, rankOne_mulVec,
        ip_comm (u p q) x, ip_comm (IV.mulVec (u p q)) x]
    · rw [if_neg hpq, if_neg hpq]
  · intro r p q hpq hmem
    rw [← hu_in_E p q hpq, mulVec_mulVec, hMf_E_zero r p q hmem, zero_mulVec]

end ComplexStructureAndPetersen

section SyzygyBlockAssembly

private def ev10 (p : Fin 5) : Fin 10 := ⟨2 * p.val, by omega⟩
private def od10 (p : Fin 5) : Fin 10 := ⟨2 * p.val + 1, by omega⟩

private lemma sum_fin10_pairs {G : Type*} [AddCommMonoid G] (g : Fin 10 → G) :
    (∑ c : Fin 10, g c) = ∑ p : Fin 5, (g (ev10 p) + g (od10 p)) := by
  have h10 : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [h10, Fin.sum_univ_five]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, ev10, od10, Fin.val_zero, Fin.val_one, Fin.val_two]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) =
    (g 0 + g 1) + (g 2 + g 3) + (g 4 + g 5) + (g 6 + g 7) + (g 8 + g 9)
  abel

private lemma permSign5_pos {r p q s t : Fin 5} (h : permSignEven r p q s t = true) :
    permSign5 r p q s t = 1 := by
  rw [permSign5, h, if_pos rfl]

private lemma permSign5_neg {r p q s t : Fin 5} (h : permSignEven r p q s t = false) :
    permSign5 r p q s t = -1 := by
  rw [permSign5, h, if_neg Bool.false_ne_true]

private lemma pfaffian_syzygy_poly (w01 w02 w03 w04 w12 w13 w14 w23 w24 w34 : ℂ) :
    let pf0 := 2 * (w12 * w34 - w13 * w24 + w14 * w23)
    let pf1 := 2 * (-w02 * w34 + w03 * w24 - w04 * w23)
    let pf2 := 2 * (w01 * w34 - w03 * w14 + w04 * w13)
    let pf3 := 2 * (-w01 * w24 + w02 * w14 - w04 * w12)
    let pf4 := 2 * (w01 * w23 - w02 * w13 + w03 * w12)
    (w01 * pf1 + w02 * pf2 + w03 * pf3 + w04 * pf4 = 0) ∧
    ((-w01) * pf0 + w12 * pf2 + w13 * pf3 + w14 * pf4 = 0) ∧
    ((-w02) * pf0 + (-w12) * pf1 + w23 * pf3 + w24 * pf4 = 0) ∧
    ((-w03) * pf0 + (-w13) * pf1 + (-w23) * pf2 + w34 * pf4 = 0) ∧
    ((-w04) * pf0 + (-w14) * pf1 + (-w24) * pf2 + (-w34) * pf3 = 0) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma cartan_norm_poly
    (z0 z1 z2 z3 z4 zb0 zb1 zb2 zb3 zb4 : ℂ)
    (w01 w02 w03 w04 w12 w13 w14 w23 w24 w34 : ℂ)
    (wb01 wb02 wb03 wb04 wb12 wb13 wb14 wb23 wb24 wb34 : ℂ) :
    (z2 * w34 - z3 * w24 + z4 * w23) * (zb2 * wb34 - zb3 * wb24 + zb4 * wb23) +
    (-z1 * w34 + z3 * w14 - z4 * w13) * (-zb1 * wb34 + zb3 * wb14 - zb4 * wb13) +
    (z1 * w24 - z2 * w14 + z4 * w12) * (zb1 * wb24 - zb2 * wb14 + zb4 * wb12) +
    (-z1 * w23 + z2 * w13 - z3 * w12) * (-zb1 * wb23 + zb2 * wb13 - zb3 * wb12) +
    (z0 * w34 - z3 * w04 + z4 * w03) * (zb0 * wb34 - zb3 * wb04 + zb4 * wb03) +
    (-z0 * w24 + z2 * w04 - z4 * w02) * (-zb0 * wb24 + zb2 * wb04 - zb4 * wb02) +
    (z0 * w23 - z2 * w03 + z3 * w02) * (zb0 * wb23 - zb2 * wb03 + zb3 * wb02) +
    (z0 * w14 - z1 * w04 + z4 * w01) * (zb0 * wb14 - zb1 * wb04 + zb4 * wb01) +
    (-z0 * w13 + z1 * w03 - z3 * w01) * (-zb0 * wb13 + zb1 * wb03 - zb3 * wb01) +
    (z0 * w12 - z1 * w02 + z2 * w01) * (zb0 * wb12 - zb1 * wb02 + zb2 * wb01) +
    ((-zb1 * w01 - zb2 * w02 - zb3 * w03 - zb4 * w04) * (-z1 * wb01 - z2 * wb02 - z3 * wb03 - z4 * wb04) +
     (zb0 * w01 - zb2 * w12 - zb3 * w13 - zb4 * w14) * (z0 * wb01 - z2 * wb12 - z3 * wb13 - z4 * wb14) +
     (zb0 * w02 + zb1 * w12 - zb3 * w23 - zb4 * w24) * (z0 * wb02 + z1 * wb12 - z3 * wb23 - z4 * wb24) +
     (zb0 * w03 + zb1 * w13 + zb2 * w23 - zb4 * w34) * (z0 * wb03 + z1 * wb13 + z2 * wb23 - z4 * wb34) +
     (zb0 * w04 + zb1 * w14 + zb2 * w24 + zb3 * w34) * (z0 * wb04 + z1 * wb14 + z2 * wb24 + z3 * wb34)) =
    (z0 * zb0 + z1 * zb1 + z2 * zb2 + z3 * zb3 + z4 * zb4) *
    (w01 * wb01 + w02 * wb02 + w03 * wb03 + w04 * wb04 + w12 * wb12 +
     w13 * wb13 + w14 * wb14 + w23 * wb23 + w24 * wb24 + w34 * wb34) := by
  ring

private lemma complex_normSq_eq_mul_conj_re (c : ℂ) :
    Complex.normSq c = (c * star c).re := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> simp

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).re = ∑ i ∈ s, (g i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Complex.zero_re]
  | insert a t ha ih => simp only [Finset.sum_insert ha, Complex.add_re, ih]

private lemma complex_im_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    (∑ i ∈ s, g i).im = ∑ i ∈ s, (g i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Complex.zero_im]
  | insert a t ha ih => simp only [Finset.sum_insert ha, Complex.add_im, ih]

private lemma syzygy_pfaffian_eval
    {A : Fin 10 → M21} {e : V21} {J : M10} {IV : M21}
    {f : Fin 5 → V10} {u uExt : Fin 5 → Fin 5 → V21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hIV_sq : IV * IV = -(1 - rankOne e))
    (hu_orth_e : ∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0)
    (hx_decomp : ∀ x : V21, ip e x = 0 →
      x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
        ip x (u p q) • u p q + ip x (IV.mulVec (u p q)) • IV.mulVec (u p q) else 0)
    (hMJf_eq : ∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r))
    (hMf_IV : ∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r))
    (hMf_u_zero : ∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0)
    (hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t)
    (huExt_def : ∀ p q : Fin 5, uExt p q = if p < q then u p q else if q < p then -(u q p) else 0)
    (x0 : V21) (hx0e : ip e x0 = 0) (r : Fin 5) :
    let W : Fin 5 → Fin 5 → ℂ := fun p q => ⟨ip x0 (uExt p q), ip x0 (IV.mulVec (uExt p q))⟩
    let Pf : Fin 5 → ℂ := fun k =>
      match k.val with
      | 0 => 2 * (W 1 2 * W 3 4 - W 1 3 * W 2 4 + W 1 4 * W 2 3)
      | 1 => 2 * (-W 0 2 * W 3 4 + W 0 3 * W 2 4 - W 0 4 * W 2 3)
      | 2 => 2 * (W 0 1 * W 3 4 - W 0 3 * W 1 4 + W 0 4 * W 1 3)
      | 3 => 2 * (-W 0 1 * W 2 4 + W 0 2 * W 1 4 - W 0 4 * W 1 2)
      | _ => 2 * (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2)
    ip x0 ((MOf A (f r)).mulVec x0) = (Pf r).re ∧
    ip x0 ((MOf A (J.mulVec (f r))).mulVec x0) = -(Pf r).im := by
  intro W Pf
  have hIV_u_act : ∀ k p q s t : Fin 5, p < q → s < t → k ≠ p → k ≠ q →
      insert k ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f k)).mulVec (IV.mulVec (u p q)) = -permSign5 k p q s t • IV.mulVec (u s t) ∧
      (MOf A (J.mulVec (f k))).mulVec (u p q) = -permSign5 k p q s t • IV.mulVec (u s t) ∧
      (MOf A (J.mulVec (f k))).mulVec (IV.mulVec (u p q)) = -permSign5 k p q s t • u s t := by
    intro k p q s t hpq hst hkp hkq hcomp
    have h1 : (MOf A (f k)).mulVec (IV.mulVec (u p q)) = -permSign5 k p q s t • IV.mulVec (u s t) := by
      rw [mulVec_mulVec, hMf_IV k, neg_mul, neg_mulVec, ← mulVec_mulVec,
        hMf_u_act k p q s t hpq hst hkp hkq hcomp, mulVec_smul, neg_smul]
    have h2 : (MOf A (J.mulVec (f k))).mulVec (u p q) = -permSign5 k p q s t • IV.mulVec (u s t) := by
      rw [hMJf_eq k, neg_mul, neg_mulVec, ← mulVec_mulVec,
        hMf_u_act k p q s t hpq hst hkp hkq hcomp, mulVec_smul, neg_smul]
    have h3 : (MOf A (J.mulVec (f k))).mulVec (IV.mulVec (u p q)) = -permSign5 k p q s t • u s t := by
      rw [hMJf_eq k, neg_mul, neg_mulVec, ← mulVec_mulVec, h1, mulVec_smul, mulVec_mulVec, hIV_sq,
        neg_mulVec, sub_mulVec, one_mulVec, rankOne_mulVec, (hu_orth_e s t hst).1, zero_smul,
        sub_zero, smul_neg, neg_neg, neg_smul]
    exact ⟨h1, h2, h3⟩
  have hMf_zero_J : ∀ k p q : Fin 5, p < q → (k = p ∨ k = q) →
      (MOf A (f k)).mulVec (IV.mulVec (u p q)) = 0 ∧
      (MOf A (J.mulVec (f k))).mulVec (u p q) = 0 ∧
      (MOf A (J.mulVec (f k))).mulVec (IV.mulVec (u p q)) = 0 := by
    intro k p q hpq hmem
    have h1 : (MOf A (f k)).mulVec (IV.mulVec (u p q)) = 0 := by
      rw [mulVec_mulVec, hMf_IV k, neg_mul, neg_mulVec, ← mulVec_mulVec,
        hMf_u_zero k p q hpq hmem, mulVec_zero, neg_zero]
    have h2 : (MOf A (J.mulVec (f k))).mulVec (u p q) = 0 := by
      rw [hMJf_eq k, neg_mul, neg_mulVec, ← mulVec_mulVec,
        hMf_u_zero k p q hpq hmem, mulVec_zero, neg_zero]
    have h3 : (MOf A (J.mulVec (f k))).mulVec (IV.mulVec (u p q)) = 0 := by
      rw [hMJf_eq k, neg_mul, neg_mulVec, ← mulVec_mulVec, h1, mulVec_zero, neg_zero]
    exact ⟨h1, h2, h3⟩
  have hpair_ip : ∀ (k p q s t : Fin 5), p < q → s < t → k ≠ p → k ≠ q →
      insert k ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (ip (ip x0 (u p q) • u p q + ip x0 (IV.mulVec (u p q)) • IV.mulVec (u p q))
          ((MOf A (f k)).mulVec x0) =
        permSign5 k p q s t * (W p q * W s t).re) ∧
      (ip (ip x0 (u p q) • u p q + ip x0 (IV.mulVec (u p q)) • IV.mulVec (u p q))
          ((MOf A (J.mulVec (f k))).mulVec x0) =
        -permSign5 k p q s t * (W p q * W s t).im) := by
    intro k p q s t hpq hst hkp hkq hcomp
    have hact1 := hMf_u_act k p q s t hpq hst hkp hkq hcomp
    have hact2 := hIV_u_act k p q s t hpq hst hkp hkq hcomp
    have hWpq_re : (W p q).re = ip x0 (u p q) := by simp only [W, huExt_def p q, if_pos hpq]
    have hWpq_im : (W p q).im = ip x0 (IV.mulVec (u p q)) := by simp only [W, huExt_def p q, if_pos hpq]
    have hWst_re : (W s t).re = ip x0 (u s t) := by simp only [W, huExt_def s t, if_pos hst]
    have hWst_im : (W s t).im = ip x0 (IV.mulVec (u s t)) := by simp only [W, huExt_def s t, if_pos hst]
    constructor
    · rw [ip_add_left, ip_smul_left, ip_smul_left,
        ← ip_mulVec_symm (MOf_symm hAsymm _), ← ip_mulVec_symm (MOf_symm hAsymm _),
        hact1, hact2.1, ip_smul_left, ip_smul_left, ip_comm (u s t) x0, ip_comm (IV.mulVec (u s t)) x0,
        Complex.mul_re, hWpq_re, hWpq_im, hWst_re, hWst_im]
      ring
    · rw [ip_add_left, ip_smul_left, ip_smul_left,
        ← ip_mulVec_symm (MOf_symm hAsymm _), ← ip_mulVec_symm (MOf_symm hAsymm _),
        hact2.2.1, hact2.2.2, ip_smul_left, ip_smul_left, ip_comm (u s t) x0, ip_comm (IV.mulVec (u s t)) x0,
        Complex.mul_im, hWpq_re, hWpq_im, hWst_re, hWst_im]
      ring
  have hpair_ip0 : ∀ (k p q : Fin 5), p < q → (k = p ∨ k = q) →
      (ip (ip x0 (u p q) • u p q + ip x0 (IV.mulVec (u p q)) • IV.mulVec (u p q))
          ((MOf A (f k)).mulVec x0) = 0) ∧
      (ip (ip x0 (u p q) • u p q + ip x0 (IV.mulVec (u p q)) • IV.mulVec (u p q))
          ((MOf A (J.mulVec (f k))).mulVec x0) = 0) := by
    intro k p q hpq hmem
    have hz := hMf_zero_J k p q hpq hmem
    constructor
    · rw [ip_add_left, ip_smul_left, ip_smul_left,
        ← ip_mulVec_symm (MOf_symm hAsymm _), ← ip_mulVec_symm (MOf_symm hAsymm _),
        hMf_u_zero k p q hpq hmem, hz.1]
      simp only [ip_zero_left, mul_zero, add_zero]
    · rw [ip_add_left, ip_smul_left, ip_smul_left,
        ← ip_mulVec_symm (MOf_symm hAsymm _), ← ip_mulVec_symm (MOf_symm hAsymm _),
        hz.2.1, hz.2.2]
      simp only [ip_zero_left, mul_zero, add_zero]
  have hexp_M : ∀ y : V10, ip x0 ((MOf A y).mulVec x0) =
      ip (ip x0 (u 0 1) • u 0 1 + ip x0 (IV.mulVec (u 0 1)) • IV.mulVec (u 0 1)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 0 2) • u 0 2 + ip x0 (IV.mulVec (u 0 2)) • IV.mulVec (u 0 2)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 0 3) • u 0 3 + ip x0 (IV.mulVec (u 0 3)) • IV.mulVec (u 0 3)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 0 4) • u 0 4 + ip x0 (IV.mulVec (u 0 4)) • IV.mulVec (u 0 4)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 1 2) • u 1 2 + ip x0 (IV.mulVec (u 1 2)) • IV.mulVec (u 1 2)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 1 3) • u 1 3 + ip x0 (IV.mulVec (u 1 3)) • IV.mulVec (u 1 3)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 1 4) • u 1 4 + ip x0 (IV.mulVec (u 1 4)) • IV.mulVec (u 1 4)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 2 3) • u 2 3 + ip x0 (IV.mulVec (u 2 3)) • IV.mulVec (u 2 3)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 2 4) • u 2 4 + ip x0 (IV.mulVec (u 2 4)) • IV.mulVec (u 2 4)) ((MOf A y).mulVec x0) +
      ip (ip x0 (u 3 4) • u 3 4 + ip x0 (IV.mulVec (u 3 4)) • IV.mulVec (u 3 4)) ((MOf A y).mulVec x0) := fun y => by
    conv_lhs => arg 1; rw [hx_decomp x0 hx0e]
    simp only [Fin.sum_univ_five, Fin.reduceLT, ↓reduceIte, add_zero, zero_add, ip_add_left]
    ring
  rw [hexp_M (f r), hexp_M (J.mulVec (f r))]
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl
  · have h01 := hpair_ip0 0 0 1 (by decide) (Or.inl rfl)
    have h02 := hpair_ip0 0 0 2 (by decide) (Or.inl rfl)
    have h03 := hpair_ip0 0 0 3 (by decide) (Or.inl rfl)
    have h04 := hpair_ip0 0 0 4 (by decide) (Or.inl rfl)
    have h12 := hpair_ip 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 := hpair_ip 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 := hpair_ip 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h23 := hpair_ip 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h24 := hpair_ip 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34 := hpair_ip 0 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [permSign5_pos (by decide)] at h12 h14 h23 h34
    rw [permSign5_neg (by decide)] at h13 h24
    have hPf : Pf 0 = (W 1 2 * W 3 4 + W 3 4 * W 1 2) - (W 1 3 * W 2 4 + W 2 4 * W 1 3) +
        (W 1 4 * W 2 3 + W 2 3 * W 1 4) := by change 2 * _ = _; ring
    constructor
    · rw [h01.1, h02.1, h03.1, h04.1, h12.1, h13.1, h14.1, h23.1, h24.1, h34.1, hPf]
      simp only [Complex.add_re, Complex.sub_re]; ring
    · rw [h01.2, h02.2, h03.2, h04.2, h12.2, h13.2, h14.2, h23.2, h24.2, h34.2, hPf]
      simp only [Complex.add_im, Complex.sub_im]; ring
  · have h01 := hpair_ip0 1 0 1 (by decide) (Or.inr rfl)
    have h12 := hpair_ip0 1 1 2 (by decide) (Or.inl rfl)
    have h13 := hpair_ip0 1 1 3 (by decide) (Or.inl rfl)
    have h14 := hpair_ip0 1 1 4 (by decide) (Or.inl rfl)
    have h02 := hpair_ip 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h03 := hpair_ip 1 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04 := hpair_ip 1 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h23 := hpair_ip 1 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h24 := hpair_ip 1 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34 := hpair_ip 1 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [permSign5_neg (by decide)] at h02 h04 h23 h34
    rw [permSign5_pos (by decide)] at h03 h24
    have hPf : Pf 1 = -(W 0 2 * W 3 4 + W 3 4 * W 0 2) + (W 0 3 * W 2 4 + W 2 4 * W 0 3) -
        (W 0 4 * W 2 3 + W 2 3 * W 0 4) := by change 2 * _ = _; ring
    constructor
    · rw [h01.1, h12.1, h13.1, h14.1, h02.1, h03.1, h04.1, h23.1, h24.1, h34.1, hPf]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]; ring
    · rw [h01.2, h12.2, h13.2, h14.2, h02.2, h03.2, h04.2, h23.2, h24.2, h34.2, hPf]
      simp only [Complex.add_im, Complex.sub_im, Complex.neg_im]; ring
  · have h02 := hpair_ip0 2 0 2 (by decide) (Or.inr rfl)
    have h12 := hpair_ip0 2 1 2 (by decide) (Or.inr rfl)
    have h23 := hpair_ip0 2 2 3 (by decide) (Or.inl rfl)
    have h24 := hpair_ip0 2 2 4 (by decide) (Or.inl rfl)
    have h01 := hpair_ip 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h03 := hpair_ip 2 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04 := hpair_ip 2 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 := hpair_ip 2 1 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 := hpair_ip 2 1 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h34 := hpair_ip 2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [permSign5_pos (by decide)] at h01 h04 h13 h34
    rw [permSign5_neg (by decide)] at h03 h14
    have hPf : Pf 2 = (W 0 1 * W 3 4 + W 3 4 * W 0 1) - (W 0 3 * W 1 4 + W 1 4 * W 0 3) +
        (W 0 4 * W 1 3 + W 1 3 * W 0 4) := by change 2 * _ = _; ring
    constructor
    · rw [h02.1, h12.1, h23.1, h24.1, h01.1, h03.1, h04.1, h13.1, h14.1, h34.1, hPf]
      simp only [Complex.add_re, Complex.sub_re]; ring
    · rw [h02.2, h12.2, h23.2, h24.2, h01.2, h03.2, h04.2, h13.2, h14.2, h34.2, hPf]
      simp only [Complex.add_im, Complex.sub_im]; ring
  · have h03 := hpair_ip0 3 0 3 (by decide) (Or.inr rfl)
    have h13 := hpair_ip0 3 1 3 (by decide) (Or.inr rfl)
    have h23 := hpair_ip0 3 2 3 (by decide) (Or.inr rfl)
    have h34 := hpair_ip0 3 3 4 (by decide) (Or.inl rfl)
    have h01 := hpair_ip 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 := hpair_ip 3 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h04 := hpair_ip 3 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 := hpair_ip 3 1 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 := hpair_ip 3 1 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h24 := hpair_ip 3 2 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [permSign5_neg (by decide)] at h01 h04 h12 h24
    rw [permSign5_pos (by decide)] at h02 h14
    have hPf : Pf 3 = -(W 0 1 * W 2 4 + W 2 4 * W 0 1) + (W 0 2 * W 1 4 + W 1 4 * W 0 2) -
        (W 0 4 * W 1 2 + W 1 2 * W 0 4) := by change 2 * _ = _; ring
    constructor
    · rw [h03.1, h13.1, h23.1, h34.1, h01.1, h02.1, h04.1, h12.1, h14.1, h24.1, hPf]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]; ring
    · rw [h03.2, h13.2, h23.2, h34.2, h01.2, h02.2, h04.2, h12.2, h14.2, h24.2, hPf]
      simp only [Complex.add_im, Complex.sub_im, Complex.neg_im]; ring
  · have h04 := hpair_ip0 4 0 4 (by decide) (Or.inr rfl)
    have h14 := hpair_ip0 4 1 4 (by decide) (Or.inr rfl)
    have h24 := hpair_ip0 4 2 4 (by decide) (Or.inr rfl)
    have h34 := hpair_ip0 4 3 4 (by decide) (Or.inr rfl)
    have h01 := hpair_ip 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h02 := hpair_ip 4 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h03 := hpair_ip 4 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 := hpair_ip 4 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 := hpair_ip 4 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h23 := hpair_ip 4 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [permSign5_pos (by decide)] at h01 h03 h12 h23
    rw [permSign5_neg (by decide)] at h02 h13
    have hPf : Pf 4 = (W 0 1 * W 2 3 + W 2 3 * W 0 1) - (W 0 2 * W 1 3 + W 1 3 * W 0 2) +
        (W 0 3 * W 1 2 + W 1 2 * W 0 3) := by change 2 * _ = _; ring
    constructor
    · rw [h04.1, h14.1, h24.1, h34.1, h01.1, h02.1, h03.1, h12.1, h13.1, h23.1, hPf]
      simp only [Complex.add_re, Complex.sub_re]; ring
    · rw [h04.2, h14.2, h24.2, h34.2, h01.2, h02.2, h03.2, h12.2, h13.2, h23.2, hPf]
      simp only [Complex.add_im, Complex.sub_im]; ring

private lemma syzygy_condition_4
    {A : Fin 10 → M21} {e : V21} {J : M10} {IV : M21}
    {f : Fin 5 → V10} {u uExt : Fin 5 → Fin 5 → V21} {B : Fin 10 → V10} {wpB : Fin 10 → Fin 10 → V21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (he1 : ip e e = 1) (hAe : ∀ s, (A s).mulVec e = 0)
    (hIV_sq : IV * IV = -(1 - rankOne e))
    (hu_orth_e : ∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0)
    (hx_decomp : ∀ x : V21, ip e x = 0 →
      x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
        ip x (u p q) • u p q + ip x (IV.mulVec (u p q)) • IV.mulVec (u p q) else 0)
    (hMJf_eq : ∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r))
    (hMf_IV : ∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r))
    (hMf_u_zero : ∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0)
    (hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t)
    (hB_ev : ∀ p : Fin 5, B (ev10 p) = f p)
    (hB_od : ∀ p : Fin 5, B (od10 p) = J.mulVec (f p))
    (huExt_def : ∀ p q : Fin 5, uExt p q = if p < q then u p q else if q < p then -(u q p) else 0)
    (huExt_skew : ∀ p q : Fin 5, uExt p q = -(uExt q p))
    (hwpB_ev_ev : ∀ p q : Fin 5, wpB (ev10 p) (ev10 q) = uExt p q)
    (hwpB_ev_od : ∀ p q : Fin 5, wpB (ev10 p) (od10 q) = IV.mulVec (uExt p q))
    (hwpB_od_ev : ∀ p q : Fin 5, wpB (od10 p) (ev10 q) = IV.mulVec (uExt p q))
    (hwpB_od_od : ∀ p q : Fin 5, wpB (od10 p) (od10 q) = -(uExt p q))
    (hwpB_orth_e : ∀ c d : Fin 10, ip e (wpB c d) = 0)
    (a : Fin 10) (x : V21) :
    let wp : Fin 10 → Fin 10 → V21 := fun a s =>
      ∑ c : Fin 10, ∑ d : Fin 10, (B c a * B d s) • wpB c d
    ∑ s : Fin 10, (∑ i, wp a s i * x i) * pOf A s x = 0 := by
  intro wp
  let x0 : V21 := x - ip e x • e
  have hx0e : ip e x0 = 0 := by
    simp only [x0, ip_sub_right, ip_smul_right, he1, mul_one, sub_self]
  have hwp_x0 : ∀ c d : Fin 10, ip (wpB c d) x = ip (wpB c d) x0 := fun c d => by
    simp only [x0, ip_sub_right, ip_smul_right, ip_comm (wpB c d) e, hwpB_orth_e c d, mul_zero, sub_zero]
  have hM_x0 : ∀ y : V10, (MOf A y).mulVec x = (MOf A y).mulVec x0 := fun y => by
    simp only [x0, mulVec_sub, mulVec_smul, MOf_mulVec_e hAe y, smul_zero, sub_zero]
  have hpB_x0 : ∀ y : V10, ip x ((MOf A y).mulVec x) = ip x0 ((MOf A y).mulVec x0) := fun y => by
    rw [hM_x0 y]
    simp only [x0, ip_sub_left, ip_smul_left, ip_e_MOf hAsymm hAe y x0, mul_zero, sub_zero]
  let W : Fin 5 → Fin 5 → ℂ := fun p q => ⟨ip x0 (uExt p q), ip x0 (IV.mulVec (uExt p q))⟩
  have hW_skew : ∀ p q : Fin 5, W p q = -(W q p) := fun p q => by
    apply Complex.ext
    · simp only [W, Complex.neg_re, huExt_skew p q, ip_neg_right]
    · simp only [W, Complex.neg_im, huExt_skew p q, mulVec_neg, ip_neg_right]
  let Pf : Fin 5 → ℂ := fun r =>
    match r.val with
    | 0 => 2 * (W 1 2 * W 3 4 - W 1 3 * W 2 4 + W 1 4 * W 2 3)
    | 1 => 2 * (-W 0 2 * W 3 4 + W 0 3 * W 2 4 - W 0 4 * W 2 3)
    | 2 => 2 * (W 0 1 * W 3 4 - W 0 3 * W 1 4 + W 0 4 * W 1 3)
    | 3 => 2 * (-W 0 1 * W 2 4 + W 0 2 * W 1 4 - W 0 4 * W 1 2)
    | _ => 2 * (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2)
  have hpB_eq : ∀ r : Fin 5,
      ip x0 ((MOf A (f r)).mulVec x0) = (Pf r).re ∧
      ip x0 ((MOf A (J.mulVec (f r))).mulVec x0) = -(Pf r).im := fun r =>
    syzygy_pfaffian_eval hAsymm hIV_sq hu_orth_e hx_decomp hMJf_eq hMf_IV hMf_u_zero hMf_u_act
      huExt_def x0 hx0e r
  have hbasis_syz : ∀ c : Fin 10, ∑ d : Fin 10, ip (wpB c d) x0 * ip x0 ((MOf A (B d)).mulVec x0) = 0 := by
    have hpoly := pfaffian_syzygy_poly (W 0 1) (W 0 2) (W 0 3) (W 0 4) (W 1 2)
      (W 1 3) (W 1 4) (W 2 3) (W 2 4) (W 3 4)
    have hW_diag : ∀ p : Fin 5, W p p = 0 := fun p => by
      apply Complex.ext
      · simp only [W, huExt_def p p, lt_irrefl, ↓reduceIte, ip_zero_right, Complex.zero_re]
      · simp only [W, huExt_def p p, lt_irrefl, ↓reduceIte, mulVec_zero, ip_zero_right, Complex.zero_im]
    have hPf0 : Pf 0 = 2 * (W 1 2 * W 3 4 - W 1 3 * W 2 4 + W 1 4 * W 2 3) := rfl
    have hPf1 : Pf 1 = 2 * (-W 0 2 * W 3 4 + W 0 3 * W 2 4 - W 0 4 * W 2 3) := rfl
    have hPf2 : Pf 2 = 2 * (W 0 1 * W 3 4 - W 0 3 * W 1 4 + W 0 4 * W 1 3) := rfl
    have hPf3 : Pf 3 = 2 * (-W 0 1 * W 2 4 + W 0 2 * W 1 4 - W 0 4 * W 1 2) := rfl
    have hPf4 : Pf 4 = 2 * (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2) := rfl
    have hcsyz : ∀ p : Fin 5, ∑ q : Fin 5, W p q * Pf q = 0 := fun p => by
      rw [Fin.sum_univ_five]
      rcases fin5_cases p with rfl | rfl | rfl | rfl | rfl
      · simpa only [hW_diag 0, zero_mul, zero_add, hPf1, hPf2, hPf3, hPf4] using hpoly.1
      · simpa only [hW_diag 1, zero_mul, zero_add, add_zero, hW_skew 1 0, hPf0, hPf2, hPf3, hPf4] using hpoly.2.1
      · simpa only [hW_diag 2, zero_mul, zero_add, add_zero, hW_skew 2 0, hW_skew 2 1, hPf0, hPf1, hPf3, hPf4] using hpoly.2.2.1
      · simpa only [hW_diag 3, zero_mul, zero_add, add_zero, hW_skew 3 0, hW_skew 3 1, hW_skew 3 2, hPf0, hPf1, hPf2, hPf4] using hpoly.2.2.2.1
      · simpa only [hW_diag 4, zero_mul, zero_add, add_zero, hW_skew 4 0, hW_skew 4 1, hW_skew 4 2, hW_skew 4 3, hPf0, hPf1, hPf2, hPf3] using hpoly.2.2.2.2
    intro c
    have hc : ∃ p : Fin 5, c = ev10 p ∨ c = od10 p := by
      refine ⟨⟨c.val / 2, by omega⟩, ?_⟩
      by_cases h : c.val % 2 = 0
      · left; ext; simp only [ev10]; omega
      · right; ext; simp only [od10]; omega
    obtain ⟨p, rfl | rfl⟩ := hc
    · rw [sum_fin10_pairs]
      have hre := congrArg Complex.re (hcsyz p)
      rw [complex_re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hwpB_ev_ev, hwpB_ev_od, hB_ev, hB_od, (hpB_eq q).1, (hpB_eq q).2,
        ip_comm (uExt p q) x0, ip_comm (IV.mulVec (uExt p q)) x0, Complex.mul_re]
      change (W p q).re * (Pf q).re + (W p q).im * -(Pf q).im =
        (W p q).re * (Pf q).re - (W p q).im * (Pf q).im
      ring
    · rw [sum_fin10_pairs]
      have him := congrArg Complex.im (hcsyz p)
      rw [complex_im_sum, Complex.zero_im] at him
      rw [← him]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hwpB_od_ev, hwpB_od_od, hB_ev, hB_od, (hpB_eq q).1, (hpB_eq q).2,
        ip_neg_left, ip_comm (uExt p q) x0, ip_comm (IV.mulVec (uExt p q)) x0, Complex.mul_im]
      change (W p q).im * (Pf q).re + -(W p q).re * -(Pf q).im =
        (W p q).re * (Pf q).im + (W p q).im * (Pf q).re
      ring
  have hrot : (∑ s : Fin 10, (∑ i, wp a s i * x i) * pOf A s x) =
      ∑ c : Fin 10, B c a * ∑ d : Fin 10, ip (wpB c d) x0 * ip x0 ((MOf A (B d)).mulVec x0) := by
    have hterm : ∀ s : Fin 10, (∑ i, wp a s i * x i) =
        ∑ c : Fin 10, ∑ d : Fin 10, B c a * B d s * ip (wpB c d) x0 := fun s => by
      change ip (wp a s) x = _
      simp only [wp, ip_sum_left, ip_smul_left, hwp_x0]
    simp_rw [hterm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsum_s : (∑ s : Fin 10, B c a * B d s * ip (wpB c d) x0 * pOf A s x) =
        B c a * (ip (wpB c d) x0 * ∑ s : Fin 10, B d s * pOf A s x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_s, sum_y_pOf, hpB_x0]
  rw [hrot]
  exact Finset.sum_eq_zero fun c _ => by rw [hbasis_syz c, mul_zero]

private lemma syzygy_cartan_coord
    {A : Fin 10 → M21} {e : V21} {J : M10} {IV : M21}
    {f : Fin 5 → V10} {u uExt : Fin 5 → Fin 5 → V21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hIV_sq : IV * IV = -(1 - rankOne e))
    (hu_orth_e : ∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0)
    (hMJf_eq : ∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r))
    (hMf_IV : ∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r))
    (hMf_u_zero : ∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0)
    (hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t)
    (huExt_def : ∀ p q : Fin 5, uExt p q = if p < q then u p q else if q < p then -(u q p) else 0)
    (y : V10) (x : V21)
    (hMy_expand : MOf A y = ∑ r : Fin 5,
      (ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))))
    (s t r1 p1 q1 r2 p2 q2 r3 p3 q3 : Fin 5)
    (hcnd : s < t ∧ p1 < q1 ∧ p2 < q2 ∧ p3 < q3 ∧
      r1 ≠ s ∧ r1 ≠ t ∧ r2 ≠ s ∧ r2 ≠ t ∧ r3 ≠ s ∧ r3 ≠ t ∧
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
      insert r1 ({s, t} : Finset (Fin 5)) = Finset.univ \ {p1, q1} ∧
      insert r2 ({s, t} : Finset (Fin 5)) = Finset.univ \ {p2, q2} ∧
      insert r3 ({s, t} : Finset (Fin 5)) = Finset.univ \ {p3, q3}) :
    let z : Fin 5 → ℂ := fun p => ⟨ip y (f p), ip y (J.mulVec (f p))⟩
    let W : Fin 5 → Fin 5 → ℂ := fun p q => ⟨ip x (uExt p q), ip x (IV.mulVec (uExt p q))⟩
    let C : ℂ := (permSign5 r1 p1 q1 s t : ℂ) * z r1 * W p1 q1 +
                 (permSign5 r2 p2 q2 s t : ℂ) * z r2 * W p2 q2 +
                 (permSign5 r3 p3 q3 s t : ℂ) * z r3 * W p3 q3
    ip ((MOf A y).mulVec x) (u s t) ^ 2 + ip ((MOf A y).mulVec x) (IV.mulVec (u s t)) ^ 2 = (C * star C).re := by
  intro z W C
  rcases hcnd with ⟨hst, hp1q1, hp2q2, hp3q3, hr1s, hr1t, hr2s, hr2t, hr3s, hr3t,
    hr12, hr13, hr23, h1, h2, h3⟩
  have hstep : ∀ (r p q : Fin 5), p < q → r ≠ s → r ≠ t →
      insert r ({s, t} : Finset (Fin 5)) = Finset.univ \ {p, q} →
      (ip x ((ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec (u s t)) =
        permSign5 r p q s t * (z r * W p q).re) ∧
      (ip x ((ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec (IV.mulVec (u s t))) =
        -permSign5 r p q s t * (z r * W p q).im) := by
    intro r p q hpq hrs hrt hc
    have hsign_sym : permSign5 r s t p q = permSign5 r p q s t := by
      have hmem : ∀ k : Fin 5, (k = r ∨ k = s ∨ k = t) ↔ ¬(k = p ∨ k = q) := fun k => by
        have hk := congrArg (fun T : Finset (Fin 5) => k ∈ T) hc
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk
        exact Eq.to_iff hk
      have hsp : s ≠ p := fun h => (hmem p).mp (Or.inr (Or.inl h.symm)) (Or.inl rfl)
      have hsq' : s ≠ q := fun h => (hmem q).mp (Or.inr (Or.inl h.symm)) (Or.inr rfl)
      have htp : t ≠ p := fun h => (hmem p).mp (Or.inr (Or.inr h.symm)) (Or.inl rfl)
      have htq : t ≠ q := fun h => (hmem q).mp (Or.inr (Or.inr h.symm)) (Or.inr rfl)
      have hinv : ∀ a b : Fin 5, a ≠ b → (if b < a then 1 else 0) + (if a < b then 1 else 0) = 1 :=
        fun a b hab => by rcases lt_or_gt_of_ne hab with h | h <;> simp [h, not_lt.mpr h.le]
      have hsp2 := hinv s p hsp; have hsq2 := hinv s q hsq'
      have htp2 := hinv t p htp; have htq2 := hinv t q htq
      have hst_lt : ¬ t < s := not_lt.mpr hst.le
      have hpq_lt : ¬ q < p := not_lt.mpr hpq.le
      simp only [permSign5, permSignEven, beq_iff_eq]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    have h1' := hMf_u_act r s t p q hst hpq hrs hrt hc
    have h2' : (MOf A (f r)).mulVec (IV.mulVec (u s t)) = -permSign5 r s t p q • IV.mulVec (u p q) := by
      rw [mulVec_mulVec, hMf_IV r, neg_mul, neg_mulVec, ← mulVec_mulVec, h1', mulVec_smul, neg_smul]
    have h3' : (MOf A (J.mulVec (f r))).mulVec (u s t) = -permSign5 r s t p q • IV.mulVec (u p q) := by
      rw [hMJf_eq r, neg_mul, neg_mulVec, ← mulVec_mulVec, h1', mulVec_smul, neg_smul]
    have h4' : (MOf A (J.mulVec (f r))).mulVec (IV.mulVec (u s t)) = -permSign5 r s t p q • u p q := by
      rw [hMJf_eq r, neg_mul, neg_mulVec, ← mulVec_mulVec, h2', mulVec_smul, mulVec_mulVec, hIV_sq,
        neg_mulVec, sub_mulVec, one_mulVec, rankOne_mulVec, (hu_orth_e p q hpq).1, zero_smul,
        sub_zero, smul_neg, neg_neg, neg_smul]
    have hW_re : (W p q).re = ip x (u p q) := by simp only [W, huExt_def p q, if_pos hpq]
    have hW_im : (W p q).im = ip x (IV.mulVec (u p q)) := by simp only [W, huExt_def p q, if_pos hpq]
    constructor
    · rw [add_mulVec, smul_mulVec, smul_mulVec, h1', h3', ip_add_right, ip_smul_right, ip_smul_right,
        ip_smul_right, ip_smul_right, hsign_sym, Complex.mul_re, hW_re, hW_im]
      dsimp only [z]; ring
    · rw [add_mulVec, smul_mulVec, smul_mulVec, h2', h4', ip_add_right, ip_smul_right, ip_smul_right,
        ip_smul_right, ip_smul_right, hsign_sym, Complex.mul_im, hW_re, hW_im]
      dsimp only [z]; ring
  have hzero : ∀ r : Fin 5, (r = s ∨ r = t) →
      ip x ((ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec (u s t)) = 0 ∧
      ip x ((ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec (IV.mulVec (u s t))) = 0 := by
    intro r hmem
    have hz1 := hMf_u_zero r s t hst hmem
    have hz2 : (MOf A (f r)).mulVec (IV.mulVec (u s t)) = 0 := by
      rw [mulVec_mulVec, hMf_IV r, neg_mul, neg_mulVec, ← mulVec_mulVec, hz1, mulVec_zero, neg_zero]
    have hz3 : (MOf A (J.mulVec (f r))).mulVec (u s t) = 0 := by
      rw [hMJf_eq r, neg_mul, neg_mulVec, ← mulVec_mulVec, hz1, mulVec_zero, neg_zero]
    have hz4 : (MOf A (J.mulVec (f r))).mulVec (IV.mulVec (u s t)) = 0 := by
      rw [hMJf_eq r, neg_mul, neg_mulVec, ← mulVec_mulVec, hz2, mulVec_zero, neg_zero]
    simp only [add_mulVec, smul_mulVec, hz1, hz2, hz3, hz4, smul_zero, add_zero, ip_zero_right, and_self]
  have hsum5 : ∀ g : Fin 5 → ℝ, g s = 0 → g t = 0 →
      (∑ r : Fin 5, g r) = g r1 + g r2 + g r3 := by
    intro g hgs hgt
    have huniv : (Finset.univ : Finset (Fin 5)) = {s, t, r1, r2, r3} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      omega
    rw [huniv]
    have hn1 : s ∉ ({t, r1, r2, r3} : Finset (Fin 5)) := by simp [hst.ne, hr1s.symm, hr2s.symm, hr3s.symm]
    have hn2 : t ∉ ({r1, r2, r3} : Finset (Fin 5)) := by simp [hr1t.symm, hr2t.symm, hr3t.symm]
    have hn3 : r1 ∉ ({r2, r3} : Finset (Fin 5)) := by simp [hr12, hr13]
    have hn4 : r2 ∉ ({r3} : Finset (Fin 5)) := by simp [hr23]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
      Finset.sum_insert hn4, Finset.sum_singleton, hgs, hgt, zero_add, zero_add, add_assoc]
  have hMy_ip : ∀ w : V21, ip ((MOf A y).mulVec x) w = ∑ r : Fin 5,
      ip x ((ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec w) := fun w => by
    rw [ip_mulVec_symm (MOf_symm hAsymm y), hMy_expand]
    have hmv : (∑ r : Fin 5, (ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r)))).mulVec w =
        ∑ r : Fin 5, (ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))).mulVec w := by
      funext i
      simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hmv, ip_sum_right]
  have hs1 := hstep r1 p1 q1 hp1q1 hr1s hr1t h1
  have hs2 := hstep r2 p2 q2 hp2q2 hr2s hr2t h2
  have hs3 := hstep r3 p3 q3 hp3q3 hr3s hr3t h3
  have hre_eq : ip ((MOf A y).mulVec x) (u s t) = C.re := by
    rw [hMy_ip, hsum5 _ (hzero s (Or.inl rfl)).1 (hzero t (Or.inr rfl)).1, hs1.1, hs2.1, hs3.1]
    dsimp only [C]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul]
    ring
  have him_eq : ip ((MOf A y).mulVec x) (IV.mulVec (u s t)) = -C.im := by
    rw [hMy_ip, hsum5 _ (hzero s (Or.inl rfl)).2 (hzero t (Or.inr rfl)).2, hs1.2, hs2.2, hs3.2]
    dsimp only [C]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, add_zero]
    ring
  rw [← complex_normSq_eq_mul_conj_re, Complex.normSq_apply, hre_eq, him_eq]
  ring

private lemma syzygy_cartan_term1
    {A : Fin 10 → M21} {e : V21} {J : M10} {IV : M21}
    {f : Fin 5 → V10} {u uExt : Fin 5 → Fin 5 → V21} {B : Fin 10 → V10}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hAe : ∀ s, (A s).mulVec e = 0)
    (hIV_sq : IV * IV = -(1 - rankOne e))
    (hu_orth_e : ∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0)
    (hx_decomp : ∀ x : V21, ip e x = 0 →
      x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
        ip x (u p q) • u p q + ip x (IV.mulVec (u p q)) • IV.mulVec (u p q) else 0)
    (hMJf_eq : ∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r))
    (hMf_IV : ∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r))
    (hMf_u_zero : ∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0)
    (hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t)
    (hB_ev : ∀ p : Fin 5, B (ev10 p) = f p)
    (hB_od : ∀ p : Fin 5, B (od10 p) = J.mulVec (f p))
    (hB_decomp : ∀ y : V10, y = ∑ c : Fin 10, ip y (B c) • B c)
    (huExt_def : ∀ p q : Fin 5, uExt p q = if p < q then u p q else if q < p then -(u q p) else 0)
    (y : V10) (x : V21) :
    let z : Fin 5 → ℂ := fun p => ⟨ip y (f p), ip y (J.mulVec (f p))⟩
    let W : Fin 5 → Fin 5 → ℂ := fun p q => ⟨ip x (uExt p q), ip x (IV.mulVec (uExt p q))⟩
    (∑ i : Fin 21, (∑ s : Fin 10, y s * ∑ j : Fin 21, A s i j * x j) ^ 2) =
      ((z 2 * W 3 4 - z 3 * W 2 4 + z 4 * W 2 3) * (star (z 2) * star (W 3 4) - star (z 3) * star (W 2 4) + star (z 4) * star (W 2 3)) +
       (-z 1 * W 3 4 + z 3 * W 1 4 - z 4 * W 1 3) * (-star (z 1) * star (W 3 4) + star (z 3) * star (W 1 4) - star (z 4) * star (W 1 3)) +
       (z 1 * W 2 4 - z 2 * W 1 4 + z 4 * W 1 2) * (star (z 1) * star (W 2 4) - star (z 2) * star (W 1 4) + star (z 4) * star (W 1 2)) +
       (-z 1 * W 2 3 + z 2 * W 1 3 - z 3 * W 1 2) * (-star (z 1) * star (W 2 3) + star (z 2) * star (W 1 3) - star (z 3) * star (W 1 2)) +
       (z 0 * W 3 4 - z 3 * W 0 4 + z 4 * W 0 3) * (star (z 0) * star (W 3 4) - star (z 3) * star (W 0 4) + star (z 4) * star (W 0 3)) +
       (-z 0 * W 2 4 + z 2 * W 0 4 - z 4 * W 0 2) * (-star (z 0) * star (W 2 4) + star (z 2) * star (W 0 4) - star (z 4) * star (W 0 2)) +
       (z 0 * W 2 3 - z 2 * W 0 3 + z 3 * W 0 2) * (star (z 0) * star (W 2 3) - star (z 2) * star (W 0 3) + star (z 3) * star (W 0 2)) +
       (z 0 * W 1 4 - z 1 * W 0 4 + z 4 * W 0 1) * (star (z 0) * star (W 1 4) - star (z 1) * star (W 0 4) + star (z 4) * star (W 0 1)) +
       (-z 0 * W 1 3 + z 1 * W 0 3 - z 3 * W 0 1) * (-star (z 0) * star (W 1 3) + star (z 1) * star (W 0 3) - star (z 3) * star (W 0 1)) +
       (z 0 * W 1 2 - z 1 * W 0 2 + z 2 * W 0 1) * (star (z 0) * star (W 1 2) - star (z 1) * star (W 0 2) + star (z 2) * star (W 0 1))).re := by
  intro z W
  let Myx : V21 := (MOf A y).mulVec x
  have hMyx_e : ip e Myx = 0 := ip_e_MOf hAsymm hAe y x
  have hlhs_ip : (∑ i : Fin 21, (∑ s : Fin 10, y s * ∑ j : Fin 21, A s i j * x j) ^ 2) =
      ip Myx Myx := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Myx i = ∑ s : Fin 10, y s * ∑ j : Fin 21, A s i j * x j := by
      simp only [Myx, MOf, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hi, sq]
  have hMyx_norm : ip Myx Myx = ∑ s : Fin 5, ∑ t : Fin 5, if s < t then
      ip Myx (u s t) ^ 2 + ip Myx (IV.mulVec (u s t)) ^ 2 else 0 := by
    conv_lhs => arg 1; rw [hx_decomp Myx hMyx_e]
    rw [ip_sum_left]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ip_sum_left]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t
    · rw [if_pos hst, if_pos hst, ip_add_left, ip_smul_left, ip_smul_left,
        ip_comm (u s t) Myx, ip_comm (IV.mulVec (u s t)) Myx, sq, sq]
    · rw [if_neg hst, if_neg hst, ip_zero_left]
  have hMy_expand : MOf A y = ∑ r : Fin 5, (ip y (f r) • MOf A (f r) + ip y (J.mulVec (f r)) • MOf A (J.mulVec (f r))) := by
    conv_lhs => rw [hB_decomp y]
    have hsum_M : ∀ (k : Finset (Fin 10)) (g : Fin 10 → V10), MOf A (∑ c ∈ k, g c) = ∑ c ∈ k, MOf A (g c) := by
      intro k g
      induction k using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty, MOf, Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, MOf_add, ih, Finset.sum_cons]
    rw [hsum_M, sum_fin10_pairs]
    refine Finset.sum_congr rfl fun r _ => by rw [MOf_smul, MOf_smul, hB_ev, hB_od]
  have hcoord := syzygy_cartan_coord hAsymm hIV_sq hu_orth_e hMJf_eq hMf_IV hMf_u_zero hMf_u_act
    huExt_def y x hMy_expand
  rw [hlhs_ip, hMyx_norm]
  have h01 := hcoord 0 1 2 3 4 3 2 4 4 2 3 (by decide)
  have h02 := hcoord 0 2 1 3 4 3 1 4 4 1 3 (by decide)
  have h03 := hcoord 0 3 1 2 4 2 1 4 4 1 2 (by decide)
  have h04 := hcoord 0 4 1 2 3 2 1 3 3 1 2 (by decide)
  have h12 := hcoord 1 2 0 3 4 3 0 4 4 0 3 (by decide)
  have h13 := hcoord 1 3 0 2 4 2 0 4 4 0 2 (by decide)
  have h14 := hcoord 1 4 0 2 3 2 0 3 3 0 2 (by decide)
  have h23 := hcoord 2 3 0 1 4 1 0 4 4 0 1 (by decide)
  have h24 := hcoord 2 4 0 1 3 1 0 3 3 0 1 (by decide)
  have h34 := hcoord 3 4 0 1 2 1 0 2 2 0 1 (by decide)
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h01
  rw [permSign5_neg (by decide), permSign5_pos (by decide), permSign5_neg (by decide)] at h02
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h03
  rw [permSign5_neg (by decide), permSign5_pos (by decide), permSign5_neg (by decide)] at h04
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h12
  rw [permSign5_neg (by decide), permSign5_pos (by decide), permSign5_neg (by decide)] at h13
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h14
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h23
  rw [permSign5_neg (by decide), permSign5_pos (by decide), permSign5_neg (by decide)] at h24
  rw [permSign5_pos (by decide), permSign5_neg (by decide), permSign5_pos (by decide)] at h34
  simp only [Fin.sum_univ_five, Fin.reduceLT, ↓reduceIte, add_zero, zero_add]
  dsimp only [Myx]
  rw [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  simp only [← Complex.add_re]
  congr 1
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul,
    star_add, star_mul, star_neg]
  ring

private lemma syzygy_condition_5
    {A : Fin 10 → M21} {e : V21} {J : M10} {IV : M21}
    {f : Fin 5 → V10} {u uExt : Fin 5 → Fin 5 → V21} {B : Fin 10 → V10} {wpB : Fin 10 → Fin 10 → V21}
    (hAsymm : ∀ s, (A s).transpose = A s)
    (hAe : ∀ s, (A s).mulVec e = 0)
    (hIV_sq : IV * IV = -(1 - rankOne e))
    (hu_orth_e : ∀ p q : Fin 5, p < q → ip e (u p q) = 0 ∧ ip e (IV.mulVec (u p q)) = 0)
    (hx_decomp : ∀ x : V21, ip e x = 0 →
      x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
        ip x (u p q) • u p q + ip x (IV.mulVec (u p q)) • IV.mulVec (u p q) else 0)
    (hMJf_eq : ∀ r : Fin 5, MOf A (J.mulVec (f r)) = -IV * MOf A (f r))
    (hMf_IV : ∀ r : Fin 5, MOf A (f r) * IV = -IV * MOf A (f r))
    (hMf_u_zero : ∀ r p q : Fin 5, p < q → (r = p ∨ r = q) → (MOf A (f r)).mulVec (u p q) = 0)
    (hMf_u_act : ∀ r p q s t : Fin 5, p < q → s < t → r ≠ p → r ≠ q →
      insert r ({p, q} : Finset (Fin 5)) = Finset.univ \ {s, t} →
      (MOf A (f r)).mulVec (u p q) = permSign5 r p q s t • u s t)
    (hB_ev : ∀ p : Fin 5, B (ev10 p) = f p)
    (hB_od : ∀ p : Fin 5, B (od10 p) = J.mulVec (f p))
    (hB_orth : ∀ c d : Fin 10, ip (B c) (B d) = if c = d then 1 else 0)
    (hB_decomp : (∀ y : V10, y = ∑ c : Fin 10, ip y (B c) • B c) ∧
      (∀ y1 y2 : V10, ip y1 y2 = ∑ c : Fin 10, ip y1 (B c) * ip y2 (B c)))
    (huExt_def : ∀ p q : Fin 5, uExt p q = if p < q then u p q else if q < p then -(u q p) else 0)
    (huExt_skew : ∀ p q : Fin 5, uExt p q = -(uExt q p))
    (hwpB_ev_ev : ∀ p q : Fin 5, wpB (ev10 p) (ev10 q) = uExt p q)
    (hwpB_ev_od : ∀ p q : Fin 5, wpB (ev10 p) (od10 q) = IV.mulVec (uExt p q))
    (hwpB_od_ev : ∀ p q : Fin 5, wpB (od10 p) (ev10 q) = IV.mulVec (uExt p q))
    (hwpB_od_od : ∀ p q : Fin 5, wpB (od10 p) (od10 q) = -(uExt p q))
    (y : V10) (x : V21) (hxe : ip e x = 0) :
    let wp : Fin 10 → Fin 10 → V21 := fun a s =>
      ∑ c : Fin 10, ∑ d : Fin 10, (B c a * B d s) • wpB c d
    (∑ i : Fin 21, (∑ s : Fin 10, y s * ∑ j : Fin 21, A s i j * x j) ^ 2) +
    (∑ s : Fin 10, (∑ a : Fin 10, y a * ∑ i, wp a s i * x i) ^ 2) = ip y y * ip x x := by
  intro wp
  let z : Fin 5 → ℂ := fun p => ⟨ip y (f p), ip y (J.mulVec (f p))⟩
  let W : Fin 5 → Fin 5 → ℂ := fun p q => ⟨ip x (uExt p q), ip x (IV.mulVec (uExt p q))⟩
  have hW_skew : ∀ p q : Fin 5, W p q = -(W q p) := fun p q => by
    apply Complex.ext
    · simp only [W, Complex.neg_re, huExt_skew p q, ip_neg_right]
    · simp only [W, Complex.neg_im, huExt_skew p q, mulVec_neg, ip_neg_right]
  have hW_diag : ∀ p : Fin 5, W p p = 0 := fun p => by
    apply Complex.ext
    · simp only [W, huExt_def p p, lt_irrefl, ↓reduceIte, ip_zero_right, Complex.zero_re]
    · simp only [W, huExt_def p p, lt_irrefl, ↓reduceIte, mulVec_zero, ip_zero_right, Complex.zero_im]
  have hny_eq : ip y y = (z 0 * star (z 0) + z 1 * star (z 1) + z 2 * star (z 2) +
      z 3 * star (z 3) + z 4 * star (z 4)).re := by
    rw [hB_decomp.2 y y, sum_fin10_pairs, Fin.sum_univ_five]
    simp only [hB_ev, hB_od, Complex.add_re, ← complex_normSq_eq_mul_conj_re, Complex.normSq_apply, z]
  have hnx_eq : ip x x = (W 0 1 * star (W 0 1) + W 0 2 * star (W 0 2) + W 0 3 * star (W 0 3) +
      W 0 4 * star (W 0 4) + W 1 2 * star (W 1 2) + W 1 3 * star (W 1 3) + W 1 4 * star (W 1 4) +
      W 2 3 * star (W 2 3) + W 2 4 * star (W 2 4) + W 3 4 * star (W 3 4)).re := by
    have hx_ip : ip x x = ∑ p : Fin 5, ∑ q : Fin 5, if p < q then
        ip x (u p q) * ip x (u p q) + ip x (IV.mulVec (u p q)) * ip x (IV.mulVec (u p q)) else 0 := by
      conv_lhs => arg 1; rw [hx_decomp x hxe]
      rw [ip_sum_left]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ip_sum_left]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p < q
      · rw [if_pos hpq, if_pos hpq, ip_add_left, ip_smul_left, ip_smul_left,
          ip_comm (u p q) x, ip_comm (IV.mulVec (u p q)) x]
      · rw [if_neg hpq, if_neg hpq, ip_zero_left]
    rw [hx_ip]
    simp only [Fin.sum_univ_five, Complex.add_re, ← complex_normSq_eq_mul_conj_re, Complex.normSq_apply,
      W, huExt_def, Fin.reduceLT, ↓reduceIte, add_zero, zero_add]
    ring
  have hterm2 : (∑ s : Fin 10, (∑ a : Fin 10, y a * ∑ i, wp a s i * x i) ^ 2) =
      ((-star (z 1) * W 0 1 - star (z 2) * W 0 2 - star (z 3) * W 0 3 - star (z 4) * W 0 4) *
        (-z 1 * star (W 0 1) - z 2 * star (W 0 2) - z 3 * star (W 0 3) - z 4 * star (W 0 4)) +
       (star (z 0) * W 0 1 - star (z 2) * W 1 2 - star (z 3) * W 1 3 - star (z 4) * W 1 4) *
        (z 0 * star (W 0 1) - z 2 * star (W 1 2) - z 3 * star (W 1 3) - z 4 * star (W 1 4)) +
       (star (z 0) * W 0 2 + star (z 1) * W 1 2 - star (z 3) * W 2 3 - star (z 4) * W 2 4) *
        (z 0 * star (W 0 2) + z 1 * star (W 1 2) - z 3 * star (W 2 3) - z 4 * star (W 2 4)) +
       (star (z 0) * W 0 3 + star (z 1) * W 1 3 + star (z 2) * W 2 3 - star (z 4) * W 3 4) *
        (z 0 * star (W 0 3) + z 1 * star (W 1 3) + z 2 * star (W 2 3) - z 4 * star (W 3 4)) +
       (star (z 0) * W 0 4 + star (z 1) * W 1 4 + star (z 2) * W 2 4 + star (z 3) * W 3 4) *
        (z 0 * star (W 0 4) + z 1 * star (W 1 4) + z 2 * star (W 2 4) + z 3 * star (W 3 4))).re := by
    let v : V10 := fun s => ∑ a : Fin 10, y a * ip (wp a s) x
    have hv_exp : v = ∑ d : Fin 10, (∑ c : Fin 10, ip y (B c) * ip (wpB c d) x) • B d := by
      funext s
      simp only [v, wp, ip_sum_left, ip_smul_left, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      calc (∑ a : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10, y a * (B c a * B d s * ip (wpB c d) x))
          = ∑ d : Fin 10, ∑ c : Fin 10, ∑ a : Fin 10, y a * B c a * ip (wpB c d) x * B d s := by
            trans ∑ c : Fin 10, ∑ a : Fin 10, ∑ d : Fin 10, y a * (B c a * B d s * ip (wpB c d) x)
            · exact Finset.sum_comm
            trans ∑ c : Fin 10, ∑ d : Fin 10, ∑ a : Fin 10, y a * (B c a * B d s * ip (wpB c d) x)
            · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
            simp only [ip, Finset.sum_mul]
    have hv_coord : ∀ d : Fin 10, ip v (B d) = ∑ c : Fin 10, ip y (B c) * ip (wpB c d) x := fun d => by
      rw [hv_exp, ip_sum_left]
      have h1 : ∀ d' : Fin 10, ip ((∑ c : Fin 10, ip y (B c) * ip (wpB c d') x) • B d') (B d) =
          if d' = d then ∑ c : Fin 10, ip y (B c) * ip (wpB c d') x else 0 := fun d' => by
        rw [ip_smul_left, hB_orth d' d]; split_ifs <;> ring
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq : (∑ s : Fin 10, (∑ a : Fin 10, y a * ∑ i, wp a s i * x i) ^ 2) =
        ∑ d : Fin 10, (∑ c : Fin 10, ip y (B c) * ip (wpB c d) x) ^ 2 := by
      have h1 : (∑ s : Fin 10, (∑ a : Fin 10, y a * ∑ i, wp a s i * x i) ^ 2) = ip v v :=
        Finset.sum_congr rfl fun s _ => sq (v s)
      rw [h1, hB_decomp.2 v v]
      refine Finset.sum_congr rfl fun d _ => by rw [hv_coord d, sq]
    rw [hsq, sum_fin10_pairs]
    have hq_norm : ∀ q : Fin 5,
        (∑ c : Fin 10, ip y (B c) * ip (wpB c (ev10 q)) x) ^ 2 +
        (∑ c : Fin 10, ip y (B c) * ip (wpB c (od10 q)) x) ^ 2 =
        Complex.normSq (∑ p : Fin 5, star (z p) * W p q) := fun q => by
      have hre : (∑ p : Fin 5, star (z p) * W p q).re =
          ∑ c : Fin 10, ip y (B c) * ip (wpB c (ev10 q)) x := by
        rw [sum_fin10_pairs, complex_re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hB_ev, hB_od, hwpB_ev_ev, hwpB_od_ev, ip_comm (uExt p q) x, ip_comm (IV.mulVec (uExt p q)) x]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, z, W]
        ring
      have him : (∑ p : Fin 5, star (z p) * W p q).im =
          ∑ c : Fin 10, ip y (B c) * ip (wpB c (od10 q)) x := by
        rw [sum_fin10_pairs, complex_im_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hB_ev, hB_od, hwpB_ev_od, hwpB_od_od, ip_neg_left, ip_comm (uExt p q) x,
          ip_comm (IV.mulVec (uExt p q)) x]
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, z, W]
        ring
      rw [Complex.normSq_apply, hre, him, sq, sq]
    simp_rw [hq_norm, complex_normSq_eq_mul_conj_re, Fin.sum_univ_five]
    simp only [← Complex.add_re, hW_diag, mul_zero, zero_add, add_zero,
      hW_skew 1 0, hW_skew 2 0, hW_skew 2 1, hW_skew 3 0, hW_skew 3 1, hW_skew 3 2,
      hW_skew 4 0, hW_skew 4 1, hW_skew 4 2, hW_skew 4 3]
    congr 1
    simp only [star_add, star_mul, star_neg, star_star, mul_neg, neg_mul]
    ring
  have hterm1 := syzygy_cartan_term1 hAsymm hAe hIV_sq hu_orth_e hx_decomp hMJf_eq hMf_IV
    hMf_u_zero hMf_u_act hB_ev hB_od hB_decomp.1 huExt_def y x
  have hpoly := congrArg Complex.re (cartan_norm_poly
    (z 0) (z 1) (z 2) (z 3) (z 4) (star (z 0)) (star (z 1)) (star (z 2)) (star (z 3)) (star (z 4))
    (W 0 1) (W 0 2) (W 0 3) (W 0 4) (W 1 2) (W 1 3) (W 1 4) (W 2 3) (W 2 4) (W 3 4)
    (star (W 0 1)) (star (W 0 2)) (star (W 0 3)) (star (W 0 4)) (star (W 1 2))
    (star (W 1 3)) (star (W 1 4)) (star (W 2 3)) (star (W 2 4)) (star (W 3 4)))
  have hny_im : (z 0 * star (z 0) + z 1 * star (z 1) + z 2 * star (z 2) +
      z 3 * star (z 3) + z 4 * star (z 4)).im = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.add_re, Complex.mul_re, hny_im, zero_mul, sub_zero] at hpoly
  rw [hterm1, hterm2, hny_eq, hnx_eq]
  exact hpoly

private lemma syzygy_block_reconstruction_main :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro A e J _p _M _Ax _ny _nx hAsymm hM3 _hAtr hM2tr he1 hAe hJT hJ2 hManticomm hMJ2 hOT42 _h0c6 hDec
  obtain ⟨f, hff, hfJ⟩ := exists_unitary_basis_10 hJT
  obtain ⟨IV, u, hIV_T, hIV_sq, hu_orth_e, hu_onb, hx_decomp, hMJf_eq, hMf_IV, hMf_u_zero, hMf_u_act⟩ :=
    exists_petersen_frame hAsymm hM3 hM2tr he1 hAe hJT hJ2 hManticomm hMJ2 hOT42 hDec f hff hfJ
  -- Build 10-vector ONB B : Fin 10 → V10 from f and J *ᵥ f
  let B : Fin 10 → V10 := fun c =>
    if c.val % 2 = 0 then f ⟨c.val / 2, by omega⟩
    else J.mulVec (f ⟨c.val / 2, by omega⟩)
  have hB_ev : ∀ p : Fin 5, B (ev10 p) = f p := fun p => by
    simp only [B, ev10, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hB_od : ∀ p : Fin 5, B (od10 p) = J.mulVec (f p) := fun p => by
    have hmod : (2 * p.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * p.val + 1) / 2 = p.val := by omega
    simp only [B, od10, hmod, ↓reduceIte, hdiv]
  have hB_orth : ∀ c d : Fin 10, ip (B c) (B d) = if c = d then 1 else 0 := by
    intro c d
    have hc : ∃ p : Fin 5, c = ev10 p ∨ c = od10 p := by
      refine ⟨⟨c.val / 2, by omega⟩, ?_⟩
      by_cases h : c.val % 2 = 0
      · left; ext; simp only [ev10]; omega
      · right; ext; simp only [od10]; omega
    have hd : ∃ q : Fin 5, d = ev10 q ∨ d = od10 q := by
      refine ⟨⟨d.val / 2, by omega⟩, ?_⟩
      by_cases h : d.val % 2 = 0
      · left; ext; simp only [ev10]; omega
      · right; ext; simp only [od10]; omega
    obtain ⟨p, rfl | rfl⟩ := hc <;> obtain ⟨q, rfl | rfl⟩ := hd
    · rw [hB_ev p, hB_ev q, hff p q]
      have hiff : p = q ↔ ev10 p = ev10 q := ⟨fun h => by rw [h], fun h => by
        ext; have := congrArg Fin.val h; simp only [ev10] at this; omega⟩
      by_cases h : p = q
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg fun h' => h (hiff.mpr h')]
    · rw [hB_ev p, hB_od q, hfJ p q]
      have hne : ev10 p ≠ od10 q := fun h => by
        have := congrArg Fin.val h; simp only [ev10, od10] at this; omega
      simp [hne]
    · rw [hB_od p, hB_ev q, ip_comm, hfJ q p]
      have hne : od10 p ≠ ev10 q := fun h => by
        have := congrArg Fin.val h; simp only [ev10, od10] at this; omega
      simp [hne]
    · rw [hB_od p, hB_od q, ip10_J_orth hJT hJ2, hff p q]
      have hiff : p = q ↔ od10 p = od10 q := ⟨fun h => by rw [h], fun h => by
        ext; have := congrArg Fin.val h; simp only [od10] at this; omega⟩
      by_cases h : p = q
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg fun h' => h (hiff.mpr h')]
  have hB_decomp := orthonorm_basis_decomp hB_orth
  -- Skew-symmetric extension uExt and basis-frame wpB
  let uExt : Fin 5 → Fin 5 → V21 := fun p q =>
    if p < q then u p q else if q < p then -(u q p) else 0
  have huExt_skew : ∀ p q : Fin 5, uExt p q = -(uExt q p) := fun p q => by
    simp only [uExt]
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), if_pos hlt, neg_neg]
    · simp
    · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt, if_pos hgt]
  have huExt_orth_e : ∀ p q : Fin 5, ip e (uExt p q) = 0 ∧ ip e (IV.mulVec (uExt p q)) = 0 := fun p q => by
    simp only [uExt]
    split_ifs with h1 h2
    · exact hu_orth_e p q h1
    · rw [ip_neg_right, mulVec_neg, ip_neg_right, (hu_orth_e q p h2).1, (hu_orth_e q p h2).2, neg_zero]
      exact ⟨rfl, rfl⟩
    · rw [mulVec_zero, ip_zero_right]; exact ⟨rfl, rfl⟩
  let wpB : Fin 10 → Fin 10 → V21 := fun c d =>
    let p : Fin 5 := ⟨c.val / 2, by omega⟩
    let q : Fin 5 := ⟨d.val / 2, by omega⟩
    if c.val % 2 = 0 then
      if d.val % 2 = 0 then uExt p q else IV.mulVec (uExt p q)
    else
      if d.val % 2 = 0 then IV.mulVec (uExt p q) else -(uExt p q)
  have hwpB_ev_ev : ∀ p q : Fin 5, wpB (ev10 p) (ev10 q) = uExt p q := fun p q => by
    simp only [wpB, ev10, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hwpB_ev_od : ∀ p q : Fin 5, wpB (ev10 p) (od10 q) = IV.mulVec (uExt p q) := fun p q => by
    have hqmod : (2 * q.val + 1) % 2 ≠ 0 := by omega
    have hqdiv : (2 * q.val + 1) / 2 = q.val := by omega
    simp only [wpB, ev10, od10, Nat.mul_mod_right, hqmod, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2), hqdiv]
  have hwpB_od_ev : ∀ p q : Fin 5, wpB (od10 p) (ev10 q) = IV.mulVec (uExt p q) := fun p q => by
    have hpmod : (2 * p.val + 1) % 2 ≠ 0 := by omega
    have hpdiv : (2 * p.val + 1) / 2 = p.val := by omega
    simp only [wpB, ev10, od10, Nat.mul_mod_right, hpmod, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2), hpdiv]
  have hwpB_od_od : ∀ p q : Fin 5, wpB (od10 p) (od10 q) = -(uExt p q) := fun p q => by
    have hpmod : (2 * p.val + 1) % 2 ≠ 0 := by omega
    have hqmod : (2 * q.val + 1) % 2 ≠ 0 := by omega
    have hpdiv : (2 * p.val + 1) / 2 = p.val := by omega
    have hqdiv : (2 * q.val + 1) / 2 = q.val := by omega
    simp only [wpB, od10, hpmod, hqmod, ↓reduceIte, hpdiv, hqdiv]
  have hwpB_skew : ∀ c d : Fin 10, wpB c d = -(wpB d c) := fun c d => by
    dsimp only [wpB]
    split_ifs <;> simp only [huExt_skew ⟨c.val / 2, _⟩ ⟨d.val / 2, _⟩, mulVec_neg, neg_neg]
  have hwpB_orth_e : ∀ c d : Fin 10, ip e (wpB c d) = 0 := fun c d => by
    dsimp only [wpB]
    split_ifs
    · exact (huExt_orth_e _ _).1
    · exact (huExt_orth_e _ _).2
    · exact (huExt_orth_e _ _).2
    · rw [ip_neg_right, (huExt_orth_e _ _).1, neg_zero]
  -- Rotate wpB back to standard basis Fin 10
  let wp : Fin 10 → Fin 10 → V21 := fun a s =>
    ∑ c : Fin 10, ∑ d : Fin 10, (B c a * B d s) • wpB c d
  refine ⟨wp, ?_, ?_, ?_, ?_, ?_⟩
  -- Condition (1): skew-symmetry wp a s = -wp s a
  · intro a s
    simp only [wp, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hwpB_skew d c, smul_neg, mul_comm (B d a) (B c s)]
  -- Condition (2): orthogonality to e
  · intro a s
    change ip (wp a s) e = 0
    rw [ip_comm]
    simp only [wp, ip_sum_right, ip_smul_right, hwpB_orth_e, mul_zero, Finset.sum_const_zero]
  -- Condition (3): J-invariance ∑ a, ∑ s, y a * (J *ᵥ y) s * wp a s i = 0
  · intro y i
    have hexp : (∑ a : Fin 10, ∑ s : Fin 10, y a * (J.mulVec y) s * wp a s i) =
        ∑ c : Fin 10, ∑ d : Fin 10, ip y (B c) * ip (J.mulVec y) (B d) * wpB c d i := by
      simp only [wp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc (∑ a : Fin 10, ∑ s : Fin 10, ∑ c : Fin 10, ∑ d : Fin 10,
            y a * (J.mulVec y) s * (B c a * B d s * wpB c d i))
          = ∑ c : Fin 10, ∑ d : Fin 10, ∑ a : Fin 10, ∑ s : Fin 10,
            y a * B c a * ((J.mulVec y) s * B d s) * wpB c d i := by
            rw [Finset.sum_comm]
            trans ∑ s : Fin 10, ∑ c : Fin 10, ∑ a : Fin 10, ∑ d : Fin 10,
              y a * (J.mulVec y) s * (B c a * B d s * wpB c d i)
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            trans ∑ s : Fin 10, ∑ d : Fin 10, ∑ a : Fin 10,
              y a * (J.mulVec y) s * (B c a * B d s * wpB c d i)
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            simp only [← Finset.sum_mul, ← Finset.mul_sum, ip]
    rw [hexp, sum_fin10_pairs]
    have hJy_ev : ∀ q : Fin 5, ip (J.mulVec y) (B (ev10 q)) = -ip y (B (od10 q)) := fun q => by
      rw [hB_ev q, hB_od q, ip10_J_skew hJT]
    have hJy_od : ∀ q : Fin 5, ip (J.mulVec y) (B (od10 q)) = ip y (B (ev10 q)) := fun q => by
      rw [hB_ev q, hB_od q, ip10_J_skew hJT, ip10_J_mulVec_J hJ2, ip_neg_right, neg_neg]
    have hinner : ∀ p : Fin 5,
        (∑ d : Fin 10, ip y (B (ev10 p)) * ip (J.mulVec y) (B d) * wpB (ev10 p) d i) +
        (∑ d : Fin 10, ip y (B (od10 p)) * ip (J.mulVec y) (B d) * wpB (od10 p) d i) =
        ∑ q : Fin 5,
          ((-ip y (B (ev10 p)) * ip y (B (od10 q)) - ip y (B (od10 p)) * ip y (B (ev10 q))) * uExt p q i +
           (ip y (B (ev10 p)) * ip y (B (ev10 q)) - ip y (B (od10 p)) * ip y (B (od10 q))) * (IV.mulVec (uExt p q)) i) := by
      intro p
      rw [sum_fin10_pairs, sum_fin10_pairs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hJy_ev q, hJy_od q, hwpB_ev_ev, hwpB_ev_od, hwpB_od_ev, hwpB_od_od, Pi.neg_apply]
      ring
    simp_rw [hinner]
    let T : Fin 5 → Fin 5 → ℝ := fun p q =>
      (-ip y (B (ev10 p)) * ip y (B (od10 q)) - ip y (B (od10 p)) * ip y (B (ev10 q))) * uExt p q i +
      (ip y (B (ev10 p)) * ip y (B (ev10 q)) - ip y (B (od10 p)) * ip y (B (od10 q))) * (IV.mulVec (uExt p q)) i
    have hTskew : ∀ p q : Fin 5, T p q = -(T q p) := fun p q => by
      dsimp only [T]
      have h1 : uExt p q i = -(uExt q p i) := by rw [huExt_skew p q, Pi.neg_apply]
      have h2 : (IV.mulVec (uExt p q)) i = -((IV.mulVec (uExt q p)) i) := by
        rw [huExt_skew p q, mulVec_neg, Pi.neg_apply]
      rw [h1, h2]; ring
    have h2S : (∑ p : Fin 5, ∑ q : Fin 5, T p q) + (∑ p : Fin 5, ∑ q : Fin 5, T p q) = 0 := by
      calc (∑ p : Fin 5, ∑ q : Fin 5, T p q) + (∑ p : Fin 5, ∑ q : Fin 5, T p q)
          = (∑ p : Fin 5, ∑ q : Fin 5, T p q) + (∑ p : Fin 5, ∑ q : Fin 5, T q p) := by
              congr 1; exact Finset.sum_comm
        _ = ∑ p : Fin 5, ∑ q : Fin 5, (T p q + T q p) := by
              simp only [Finset.sum_add_distrib]
        _ = 0 := Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hTskew p q]; ring
    change ∑ p : Fin 5, ∑ q : Fin 5, T p q = 0
    linarith
  -- Condition (4): Pfaffian syzygy
  · intro a x
    exact syzygy_condition_4 hAsymm he1 hAe hIV_sq hu_orth_e hx_decomp hMJf_eq hMf_IV
      hMf_u_zero hMf_u_act hB_ev hB_od (fun _ _ => rfl) huExt_skew
      hwpB_ev_ev hwpB_ev_od hwpB_od_ev hwpB_od_od hwpB_orth_e a x
  -- Condition (5): Cartan interior-exterior norm identity on e^perp
  · intro y x hxe
    exact syzygy_condition_5 hAsymm hAe hIV_sq hu_orth_e hx_decomp hMJf_eq hMf_IV
      hMf_u_zero hMf_u_act hB_ev hB_od hB_orth hB_decomp (fun _ _ => rfl) huExt_skew
      hwpB_ev_ev hwpB_ev_od hwpB_od_ev hwpB_od_od y x hxe

end SyzygyBlockAssembly

end OssermanSyzygy21H3

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OssermanSyzygy21H3.syzygy_block_reconstruction_main
