import OMAReductions.R_wp_skolem_problem_R2_H1_R1
import Mathlib

/-!
以小高度元素的计数给出非挠元高度下界，再利用判别式和初等增长估计控制显式常数。
迹配对与判别式部分改编自 https://github.com/lsernau/abc-lean/blob/main/src/Lib/Height/Discriminant.lean
线性形式选取参考 https://github.com/lsernau/abc-lean/blob/main/src/New/Corollaries/PowerSum/LowerBound.lean
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/

noncomputable section
open NumberField Module Height Real Finset
namespace SkolemGap
variable {K : Type} [Field K] [NumberField K]

theorem le_mulHeight (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  let w := InfinitePlace.mk σ
  have hw : 0 < w.mult := Nat.cast_pos (α := ℝ) |>.mp (zero_lt_one.trans_le InfinitePlace.one_le_mult)
  calc
    _ ≤ max (w x) 1 := le_max_left (w x) 1
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right ..) hw.ne'
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase _ _ (mem_univ w)]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (le_max_right ..)) _)
        (Finset.one_le_prod fun _ _ => one_le_pow₀ (le_max_right ..))
    _ ≤ _ := le_mul_of_one_le_right (prod_nonneg fun v _ => pow_nonneg
      (zero_le_one.trans (le_max_right ..)) _) (one_le_finprod fun _ => le_max_right ..)

theorem smallIntegral {x : K} (h : mulHeight₁ x < 2) : IsIntegral ℤ x := by
  obtain ⟨n, hn, le, integ⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have ne : n < 2 := by exact_mod_cast le.trans_lt h
  simpa [show n = 1 by omega] using integ

theorem smallCount {n : ℕ} (a : Fin n → K) (ha : Function.Injective a)
    (h : ∀ j, mulHeight₁ (a j) < 2) : n ≤ 256 ^ finrank ℚ K := by
  classical
  let box := Finset.Ico (-8 : ℤ) 8 ×ˢ Finset.Ico (-8 : ℤ) 8
  let tag (z : ℂ) := (⌊4 * z.re⌋, ⌊4 * z.im⌋)
  have mem (z : ℂ) (bound : ‖z‖ < 2) : tag z ∈ box := by
    simp only [tag, box, Finset.mem_product, Finset.mem_Ico, Int.le_floor, Int.floor_lt]
    norm_num
    have h₁ := abs_lt.mp (z.abs_re_le_norm.trans_lt bound)
    have h₂ := abs_lt.mp (z.abs_im_le_norm.trans_lt bound)
    constructor <;> constructor <;> linarith
  let f (j : Fin n) (σ : K →+* ℂ) : box := ⟨_, mem (σ (a j)) ((le_mulHeight σ _).trans_lt (h j))⟩
  have inj : Function.Injective f := by
    intro i j eq
    apply ha
    by_contra ne
    have nz : (⟨a i - a j, (smallIntegral (h i)).sub (smallIntegral (h j))⟩ : 𝓞 K) ≠ 0 :=
      fun e => sub_ne_zero.mpr ne (congrArg (fun x : 𝓞 K => (x : K)) e)
    obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm nz
    have ht : tag (σ (a i)) = tag (σ (a j)) := congrArg Subtype.val (congrFun eq σ)
    have hr := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst ht)
    have hi := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd ht)
    change 1 ≤ ‖σ (a i - a j)‖ at hσ
    rw [map_sub] at hσ
    replace hσ := hσ.trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re, Complex.sub_im] at hσ
    simp only [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hr hi
    linarith
  simpa [Fintype.card_fun, box, Embeddings.card] using Fintype.card_le_of_injective f inj

theorem lower {x : K} (hx : x ≠ 0) (h : ¬IsOfFinOrder x) :
    1 ≤ 4 * (256 : ℝ) ^ finrank ℚ K * logHeight₁ x := by
  have distinct : Function.Injective (x ^ · : ℕ → K) := by
    lift x to Kˣ using hx.isUnit
    rw [Units.isOfFinOrder_val, ← injective_pow_iff_not_isOfFinOrder] at h
    exact Units.val_injective.comp h
  by_contra! bad
  let N := 256 ^ finrank ℚ K
  refine Nat.not_succ_le_self N (smallCount (fun j : Fin (N + 1) => x ^ (j : ℕ))
    (distinct.comp Fin.val_injective) fun j => ?_)
  have small : logHeight₁ (x ^ (j : ℕ)) < 1 / 4 := by
    rw [logHeight₁_pow]
    have hj : (j : ℝ) ≤ (256 : ℝ) ^ finrank ℚ K := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [mul_le_mul_of_nonneg_right hj (zero_le_logHeight₁ x)]
  refine (le_exp_of_log_le small.le).trans_lt ?_
  exact (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans (by norm_num)

end SkolemGap
end

noncomputable section
open NumberField Module Height Real Submodule IntermediateField
namespace SkolemGap
variable {K : Type} [Field K] [NumberField K]

theorem spanSmall {m : ℝ} (hm : 1 ≤ m) {T : Set K} (gen : adjoin ℚ T = ⊤)
    (ht : ∀ t ∈ T, IsIntegral ℤ t ∧ ∀ φ : K →+* ℂ, ‖φ t‖ ≤ m) :
    span ℚ {y : K | IsIntegral ℤ y ∧ house y ≤ m ^ finrank ℚ K} = ⊤ := by
  let S (n : ℕ) := {y : K | IsIntegral ℤ y ∧ house y ≤ m ^ n}
  let V (n : ℕ) := span ℚ (S n)
  have mono : Monotone V := fun n k h => span_mono fun y hy =>
    ⟨hy.1, hy.2.trans (pow_le_pow_right₀ hm h)⟩
  have all (n : ℕ) (eq : V (n + 1) ≤ V n) : V n = ⊤ := by
    have stable (x : K) (hx : x ∈ T) (w : K) (hw : w ∈ V n) : x * w ∈ V n := by
      apply eq
      induction hw using Submodule.span_induction with
      | mem y hy =>
        apply subset_span
        exact ⟨(ht x hx).1.mul hy.1, (house_mul_le _ _).trans <| by
          rw [pow_succ']
          exact mul_le_mul ((canonicalEmbedding.norm_le_iff x m).mpr (ht x hx).2)
            hy.2 (house_nonneg _) (zero_le_one.trans hm)⟩
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul a _ _ ih => rw [mul_smul_comm]; exact (V _).smul_mem a ih
    have Ttop : Algebra.adjoin ℚ T = ⊤ := Algebra.adjoin_eq_top_of_intermediateField
      (fun t _ => Algebra.IsAlgebraic.isAlgebraic t) gen
    have inv (x : K) : ∀ w ∈ V n, x * w ∈ V n := by
      have hx : x ∈ Algebra.adjoin ℚ T := Ttop.symm ▸ Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact stable y hy
      | algebraMap a => exact fun w hw => by rw [← Algebra.smul_def]; exact (V n).smul_mem _ hw
      | add _ _ _ _ ih jh => exact fun w hw => by rw [add_mul]; exact add_mem (ih w hw) (jh w hw)
      | mul _ _ _ _ ih jh => exact fun w hw => by rw [mul_assoc]; exact ih _ (jh w hw)
    have o : (1 : K) ∈ V n := subset_span
      ⟨isIntegral_one, (show house (1 : K) ≤ 1 from
        (canonicalEmbedding.norm_le_iff _ _).mpr (by simp)).trans (one_le_pow₀ hm)⟩
    exact eq_top_iff'.mpr fun w => by simpa using inv w 1 o
  by_contra notTop
  have rank (n : ℕ) (hn : n ≤ finrank ℚ K) : n ≤ finrank ℚ (V n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt : V n < V (n + 1) := lt_of_le_not_ge (mono n.le_succ) fun h =>
        notTop (top_unique ((all n h).ge.trans (mono (by omega : n ≤ finrank ℚ K))))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  exact notTop (eq_top_of_finrank_eq (le_antisymm (V _).finrank_le (rank _ le_rfl)))

theorem pick {ι : Type} (e : Basis ι ℚ K) {s : Set K} (spans : span ℚ s = ⊤) :
    ∃ b : Basis ι ℚ K, ∀ i, b i ∈ s := by
  classical
  let b := Basis.extendLe (linearIndepOn_empty ℚ id) s.empty_subset spans.ge
  refine ⟨b.reindex (b.indexEquiv e), Set.range_subset_iff.mp ?_⟩
  rw [Basis.range_reindex]
  exact Basis.extendLe_subset _ _ _
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]
theorem det_sq_mul_abs_discr_le {B : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 K))
    {u : ι → 𝓞 K} (le : ∀ i, house (u i : K) ≤ B) :
    ω.det u ^ 2 * |(discr K : ℝ)| ≤ (finrank ℚ K * B) ^ (2 * finrank ℚ K) := by
  set d := finrank ℚ K
  have discr_eq : Algebra.discr ℤ u = ω.det u ^ 2 * discr K := by
    rw [ω.det_apply, ← discr_eq_discr K ω, ← Algebra.discr_of_matrix_vecMul, ω.toMatrix_map_vecMul]
  have trace_le (i j) : |(Algebra.trace ℤ _ (u i * u j) : ℝ)| ≤ d * B ^ 2 := by
    grw [← Rat.cast_intCast, Algebra.coe_trace_int, abs_trace_le_finrank_mul_house,
      RingOfIntegers.coe_eq_algebraMap, map_mul, house_mul_le, sq,
      mul_le_mul_of_nonneg (le i) (le j) (house_nonneg _) ((house_nonneg _).trans (le j))]
  calc _ = |(Algebra.discr ℤ u : ℝ)| := by simp [discr_eq]
    _ ≤ d.factorial * (d * B ^ 2) ^ d := by
        simpa [Algebra.discr_def, Int.cast_det, ← finrank_eq_card_basis ω, RingOfIntegers.rank]
          using! Matrix.det_le (abv := .abs) trace_le
    _ ≤ _ := by
        grw [d.factorial_le_pow]
        exact le_of_eq (by push_cast; ring)
variable {L : Type} [Field L] [NumberField L]
theorem abs_discr_le_of_span_eq_top {B : ℝ}
    (spans : span ℚ {y : L | IsIntegral ℤ y ∧ house y ≤ B} = ⊤) :
    |(discr L : ℝ)| ≤ (finrank ℚ L * B) ^ (2 * finrank ℚ L) := by
  classical
  obtain ⟨b, hb⟩ := pick (integralBasis L) spans
  let ω := RingOfIntegers.basis L
  let x i : 𝓞 L := ⟨b i, (hb i).1⟩
  have det_eq : (ω.det x : ℚ) = (integralBasis L).det b :=
    (Int.cast_det _).trans <| congrArg _ <|
      Matrix.ext fun i j ↦ (integralBasis_repr_apply L (x j) i).symm
  have ne : ω.det x ≠ 0 := by simpa [← det_eq] using (integralBasis L).isUnit_det b
  calc |(discr L : ℝ)| ≤ ω.det x ^ 2 * |(discr L : ℝ)| := by
        grw [← sq_abs, ← Int.cast_abs (a := ω.det x), ← Int.one_le_abs ne]
        simp
    _ ≤ _ := det_sq_mul_abs_discr_le ω fun i ↦ (hb i).2
end SkolemGap
end

noncomputable section
namespace SkolemGap
open Real

def mag (n : ℕ) := 2 ^ (2 ^ (2 ^ (n + 20)))
def coeffBound (n m : ℕ) : ℝ := n * (n.factorial * ((m : ℝ) ^ n * m ^ n) ^ n * m ^ n)
def limit (r d : ℕ) :=
  (r + 1) * 2 ^ ((16 * (r + (r + 1) + 1)) ^ (3 * r + 37) * (r + 1) ^ 4 *
    (Nat.log 2 ((d + 1) * (r + 1)) + 1) ^ 3)

theorem sqSmall (n : ℕ) : n * n ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega, pow_succ]
    have := n.lt_two_pow_self
    have eq : 2 ^ (n + 2) = 2 ^ n * 4 := by ring
    nlinarith

theorem room (n : ℕ) : 40 * (n + 8) * (n + 8) ≤ 2 ^ (n + 20) := by
  have h := sqSmall (n+8)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 40 h).trans
  rw [show n+20=10+(n+8+2) by omega, pow_add 2 10]
  exact Nat.mul_le_mul_right _ (by decide)

theorem easy (n : ℕ) : 8 ≤ mag n ∧ n ≤ mag n := by
  have h := calc
    n + 8 ≤ 2 ^ (n + 20) := by have := Nat.lt_two_pow_self (n := n+20); omega
    _ ≤ 2 ^ 2 ^ (n + 20) := Nat.lt_two_pow_self.le
    _ ≤ mag n := Nat.lt_two_pow_self.le
  omega

theorem degreeSmall {n d : ℕ} (hd : d ≤ n ^ n) : d ≤ 2 ^ (n*n) :=
  hd.trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) n).trans_eq (pow_mul 2 n n).symm)

theorem heightCost {n d : ℕ} (hd : d ≤ n ^ n) : 4 * 256 ^ d ≤ mag n := by
  have a : d ≤ 2 ^ 2 ^ (n+2) := (degreeSmall hd).trans (Nat.pow_le_pow_right two_pos (sqSmall n))
  have e : 2 ^ (n+2) + 4 ≤ 2 ^ (n+20) := by
    rw [show n+20=n+2+18 by omega, pow_add 2 (n+2) 18]
    have := Nat.two_pow_pos (n+2)
    omega
  rw [mag, show 4 * 256 ^ d = 2 ^ (2 + 8*d) by rw [pow_add, pow_mul]; rfl]
  apply Nat.pow_le_pow_right two_pos
  apply le_trans _ (Nat.pow_le_pow_right two_pos e)
  rw [pow_add]
  have := Nat.two_pow_pos (2 ^ (n+2))
  omega

theorem dSmall {n d : ℕ} (hd : d ≤ n ^ n) : d ≤ mag n := by
  apply le_trans _ (heightCost hd)
  have : d ≤ 256 ^ d := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
  omega

theorem limitSmall {n r d : ℕ} (hr : r < n) (hd : d ≤ n ^ n) : limit r d ≤ mag n := by
  have a : 16 * (r + (r + 1) + 1) ≤ 2 ^ (n+5) := by
    rw [pow_add]; have := n.lt_two_pow_self; omega
  have b : r + 1 ≤ 2 ^ n := hr.le.trans_lt n.lt_two_pow_self
  have c : Nat.log 2 ((d+1)*(r+1)) + 1 ≤ 2 ^ (n*n+1+n+1) := by
    have e : d+1 ≤ 2 ^ (n*n+1) := by
      rw [pow_succ]; have := degreeSmall hd; have := Nat.two_pow_pos (n*n); omega
    have h := Nat.mul_le_mul e b
    rw [← pow_add] at h
    rw [pow_succ]
    have := Nat.log_le_self 2 ((d+1)*(r+1))
    have := Nat.two_pow_pos (n*n+1+n)
    omega
  unfold limit mag
  apply (Nat.mul_le_mul_right _ b).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right two_pos
  have addn (a : ℕ) (h : n ≤ a) (u : a + 1 ≤ 2 ^ (n + 20)) :
      n + 2 ^ a ≤ 2 ^ 2 ^ (n+20) := by
    apply le_trans _ (Nat.pow_le_pow_right two_pos u)
    rw [pow_succ 2 a]
    have := a.lt_two_pow_self
    omega
  apply (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a (3*r+37))
    (Nat.pow_le_pow_left b 4)) (Nat.pow_le_pow_left c 3)) n).trans
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply addn <;> nlinarith [room n]


theorem auxAbsorb {M n m : ℕ} (mp : 0 < m) (ht : 2 ≤ M) (h : (M ^ (n+20)) ^ 2 ≤ m) :
    (M : ℝ) ^ (n+19) * (1 + log m) ≤ m := by
  have h' : (M : ℝ) ^ (n+20) ≤ √(m : ℝ) :=
    le_sqrt_of_sq_le (by exact_mod_cast h)
  have l : 1 + log m ≤ 2 * √(m : ℝ) := by
    linarith [log_le_sub_one_of_pos (sqrt_pos.mpr (Nat.cast_pos.mpr mp)),
      log_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ (M : ℝ) ^ (n+19) * (2 * √(m : ℝ)) := by gcongr
    _ ≤ (M : ℝ) ^ (n+19) * (M * √(m : ℝ)) := by
      have two : (2 : ℝ) ≤ M := by exact_mod_cast ht
      gcongr
    _ = (M : ℝ) ^ (n+20) * √(m : ℝ) := by rw [← mul_assoc, ← pow_succ]
    _ ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem absorb {n m : ℕ} (big : 2 ^ (2 ^ (2 ^ (2 ^ (n+119)))) ≤ m) :
    (mag n : ℝ) ^ (n+19) * (1 + log m) ≤ m := by
  have h : (mag n ^ (n + 20)) ^ 2 ≤ m := by
    refine le_trans ?_ big
    rw [mag, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right two_pos
    let y := 2 ^ (n+20)
    have x : n+20 ≤ y := Nat.lt_two_pow_self.le
    have l : y+y ≤ 2 ^ y := by
      have := Nat.lt_two_pow_self (n := y-1)
      have e : 2 ^ y = 2 ^ (y-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have ll : y+y ≤ 2 ^ (n+119) := by
      rw [show n+119=n+20+99 by omega, pow_add 2 (n+20)]
      unfold y
      omega
    calc
      2 ^ y * ((n+20) * 2) ≤ 2 ^ y * 2 ^ y := by
        exact Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (y+y) := (pow_add ..).symm
      _ ≤ 2 ^ (2 ^ (2 ^ (n+119))) := Nat.pow_le_pow_right two_pos (ll.trans Nat.lt_two_pow_self.le)
  exact auxAbsorb (lt_of_lt_of_le (by positivity) big) (le_trans (by decide) (easy n).1) h
end SkolemGap
end

namespace SkolemGap
theorem total {C Z d u v h w p t m : ℝ} {n : ℕ}
    (c8 : 8 ≤ C) (z1 : 1 ≤ Z) (dw : 0 ≤ d) (dc : d ≤ C)
    (wn : 0 ≤ w) (cost : 1 ≤ C * w) (pc : p ≤ C * w)
    (tn : 0 ≤ t) (tc : t ≤ C)
    (u4 : u ≤ C ^ 4 * Z) (v4 : v ≤ C ^ 4 * Z)
    (cap : 1 + h ≤ C ^ n * (1 + d * u)) (large : C ^ (n+19) * Z ≤ m) :
    t * (d + h + d * v + 2 * p) ≤ m * w := by
  have c1 : 1 ≤ C := by linarith
  let Y := C ^ (n + 5) * Z
  have yc : C ≤ Y := (le_self_pow₀ c1 (show n+5 ≠ 0 by omega)).trans
    (le_mul_of_one_le_right (by positivity) z1)
  have y1 := c1.trans yc
  have prod (x : ℝ) (hx : x ≤ C ^ 4 * Z) : d * x ≤ C ^ 5 * Z := by
    rw [pow_succ' C 4, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx dw).trans (mul_le_mul_of_nonneg_right dc (by positivity))
  have vY : d * v ≤ Y := (prod _ v4).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 (Nat.le_add_left _ _)) (by positivity))
  have hY : 1 + h ≤ 2 * Y := by
    apply cap.trans
    have c5 : 1 ≤ C ^ 5 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) z1
    calc
      _ ≤ C ^ n * (2 * (C ^ 5 * Z)) :=
        mul_le_mul_of_nonneg_left (by linarith [prod _ u4]) (by positivity)
      _ = _ := by unfold Y; rw [pow_add]; ring
  have capY : C * (6 * Y * C) ≤ m := by
    apply le_trans _ large
    calc
      _ ≤ C * (C * Y * C) := by
        have six : 6 ≤ C := by linarith
        have ypos := zero_le_one.trans y1
        gcongr
      _ = C ^ (n+8) * Z := by unfold Y; rw [pow_add C n 5, pow_add C n 8]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 (by omega)) (by positivity)
  have S : d + h + d * v + 2 * p ≤ 6 * Y * (C * w) := by
    linarith [mul_le_mul_of_nonneg_left cost (zero_le_one.trans y1),
      mul_le_mul_of_nonneg_right y1 (zero_le_one.trans cost)]
  calc
    _ ≤ C * (6 * Y * (C * w)) := mul_le_mul_of_nonneg_left S tn |>.trans
      (mul_le_mul_of_nonneg_right tc (by have := zero_le_one.trans y1; positivity))
    _ = C * (6 * Y * C) * w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right capY wn
end SkolemGap

noncomputable section
open Real Module NumberField Height Finset
namespace SkolemGap

theorem logCoeff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {C : ℝ} (eight : 8 ≤ C) (nc : (n : ℝ) ≤ C) :
    log (coeffBound n m) ≤ C ^ 4 * (1 + log m) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have mlog : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  have ln : log n ≤ C := (log_le_self pos.le).trans nc
  have fac : log n.factorial ≤ C * C := calc
    _ ≤ log ((n : ℝ) ^ n) :=
      log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by exact_mod_cast n.factorial_le_pow)
    _ ≤ C * C := by rw [log_pow]; exact mul_le_mul nc ln (log_nonneg (by exact_mod_cast hn)) (by linarith)
  have u : (4 : ℝ) * C ^ 2 ≤ C ^ 4 := by
    rw [show C^4=C^2*C^2 by ring]
    gcongr; nlinarith
  have p := Nat.factorial_pos n
  rw [coeffBound, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity), log_pow]
  calc
    _ ≤ C + (C * C + C * (C * log m + C * log m) + C * log m) := by gcongr
    _ ≤ 4 * C ^ 2 * (1 + log m) := by
      have h : C ≤ C ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h mlog]
    _ ≤ _ := by gcongr

theorem logDisc {K : Type} [Field K] [NumberField K] {m : ℕ} {C : ℝ}
    (hm : 1 ≤ m) (eight : 8 ≤ C) (hd : (finrank ℚ K : ℝ) ≤ C)
    (gen : ∃ T : Set K, IntermediateField.adjoin ℚ T = ⊤ ∧
      ∀ t ∈ T, IsIntegral ℤ t ∧ ∀ φ : K →+* ℂ, ‖φ t‖ ≤ m) :
    log |(discr K : ℝ)| ≤ C ^ 4 * (1 + log m) := by
  obtain ⟨T,top,le⟩ := gen
  let d := finrank ℚ K
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr finrank_pos
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have dl : log d ≤ C := (log_le_self dp.le).trans hd
  have ml : 0 ≤ log m := log_nonneg mp
  have de : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  calc
    _ ≤ log ((d * (m : ℝ) ^ d) ^ (2 * d)) :=
      log_le_log de (abs_discr_le_of_span_eq_top (spanSmall mp top le))
    _ = 2 * d * (log d + d * log m) := by
      rw [log_pow, log_mul (by positivity) (by positivity), log_pow]
      push_cast; rfl
    _ ≤ 2 * C * (C + C * log m) := by gcongr
    _ = (2 * C ^ 2) * (1 + log m) := by ring
    _ ≤ _ := by
      rw [show C ^ 4 = C^2 * C^2 by ring]
      gcongr; nlinarith

end SkolemGap
end

noncomputable section
open Real NumberField Height Finset
namespace SkolemGap
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem valPow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ z : ℤ, v x = (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ z := by
  have p (a : 𝓞 K) (ha : a ≠ 0) :
      ∃ n : ℕ, v a = ((v.maximalIdeal.asIdeal.absNorm : ℝ) ^ n)⁻¹ :=
    ⟨_, eq_inv_of_mul_eq_one_left (v.apply_mul_absNorm_pow_eq_one ha)⟩
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨i,hi⟩ := p a ha
  obtain ⟨j,hj⟩ := p b (nonZeroDivisors.ne_zero hb)
  have hn : v.maximalIdeal.asIdeal.absNorm ≠ 0 :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero v.maximalIdeal.ne_bot)
  refine ⟨(j:ℤ)-i, ?_⟩
  rw [zpow_sub₀ (by exact_mod_cast hn), zpow_natCast, zpow_natCast, map_div₀]
  change v a / v b = _
  rw [hi, hj, inv_div_inv]

theorem singleBound (v : FinitePlace K) {x : K} (hx : x ≠ 0) (ne : v x ≠ 1) :
    log (v.maximalIdeal.asIdeal.absNorm) ≤ log (max (v x) 1) + log (max (v x⁻¹) 1) := by
  obtain ⟨z,hz⟩ := valPow v hx
  have zn : (1:ℝ) ≤ |(z:ℝ)| := by
    have h : z ≠ 0 := by rintro rfl; simp [hz] at ne
    exact_mod_cast Int.one_le_abs h
  have h := v.pos_iff.mpr hx
  calc
    _ ≤ |log (v.maximalIdeal.asIdeal.absNorm)| := le_abs_self _
    _ ≤ |log (v x)| := by rw [hz, log_zpow, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) zn
    _ ≤ _ := by
      rw [map_inv₀]
      have x1 := log_le_log (inv_pos.mpr h) (le_max_left (v x)⁻¹ 1)
      have x2 := log_le_log h (le_max_left (v x) 1)
      rw [log_inv] at x1
      exact abs_le.mpr ⟨by linarith [log_nonneg (le_max_right (v x) 1)],
        by linarith [log_nonneg (le_max_right (v x)⁻¹ 1)]⟩

theorem restricted {x : K} {S : Finset (FinitePlace K)} (h : ∀ v ∉ S, v x = 1) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 = ∏ v ∈ S, max (v x) 1 :=
  finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.mpr fun v hv => by
    rw [h v hv, max_self])

theorem partHeight {x : K} {S : Finset (FinitePlace K)} (h : ∀ v ∉ S, v x = 1) :
    ∑ v ∈ S, log (max (v x) 1) ≤ logHeight₁ x := by
  have one (v : FinitePlace K) : 1 ≤ max (v x) 1 := le_max_right ..
  rw [logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq, restricted h,
    ← log_prod fun v _ => (zero_lt_one.trans_le (one v)).ne']
  have pos := Finset.one_le_prod (s := S) (fun v _ => one v)
  exact log_le_log (zero_lt_one.trans_le pos) (le_mul_of_one_le_left (zero_le_one.trans pos)
    (Finset.one_le_prod fun _ _ => one_le_pow₀ (le_max_right ..)))

theorem places {b : ι → K} (hb : ∀ i, b i ≠ 0) :
    ∃ S : Finset (FinitePlace K), (∀ v ∉ S, ∀ i, v (b i) = 1) ∧
      ∑ v ∈ S, log (v.maximalIdeal.asIdeal.absNorm) ≤ 2 * ∑ i, logHeight₁ (b i) := by
  classical
  let T (i) := (FinitePlace.hasFiniteMulSupport (hb i)).toFinset
  let S := univ.biUnion T
  have mem (v : FinitePlace K) : v ∈ S ↔ ∃ i, v (b i) ≠ 1 := by
    simp only [S,mem_biUnion,mem_univ,true_and]
    exact exists_congr fun i => (FinitePlace.hasFiniteMulSupport (hb i)).mem_toFinset
  have unit (v : FinitePlace K) (hv : v ∉ S) (i) : v (b i) = 1 := by
    by_contra hn
    exact hv ((mem v).mpr ⟨i,hn⟩)
  refine ⟨S, unit, ?_⟩
  let f (v : FinitePlace K) (i : ι) := log (max (v (b i)) 1) + log (max (v (b i)⁻¹) 1)
  calc
    _ ≤ ∑ v ∈ S, ∑ i, f v i := by
      apply sum_le_sum
      intro v hv
      obtain ⟨i,hi⟩ := (mem v).mp hv
      exact (singleBound v (hb i) hi).trans (single_le_sum
        (f := f v) (fun _ _ => add_nonneg (log_nonneg (le_max_right ..))
          (log_nonneg (le_max_right ..))) (mem_univ i))
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i _
      have invh (v : FinitePlace K) (hv : v ∉ S) : v (b i)⁻¹ = 1 := by simp [unit v hv i]
      unfold f
      rw [sum_add_distrib, two_mul]
      exact add_le_add (partHeight (fun v hv => unit v hv i))
        ((partHeight invh).trans_eq (logHeight₁_inv _))

theorem heightSum (x : ι → K) : logHeight x ≤ ∑ i, logHeight₁ (x i) := by
  classical
  let y (i) : Fin 2 → K := ![x i, 1]
  have nz (i) : y i ≠ 0 := fun h => by simpa [y] using congrFun h 1
  let u (i j : ι) : Fin 2 := if j = i then 0 else 1
  have eq : (fun I : ι → Fin 2 => ∏ i, y i (I i)) ∘ u = x := by
    funext i
    simp [Function.comp_apply, Fintype.prod_eq_single i (f := fun j => y j (u i j))
      (by intro j ne; simp [u,y,ne]), y, u]
  have h := logHeight_comp_le u (fun I : ι → Fin 2 => ∏ i, y i (I i))
  rw [eq, logHeight_fun_prod_eq nz] at h
  simpa only [logHeight₁_eq_logHeight] using h
end SkolemGap
end

noncomputable section
open NumberField Height Real Finset
namespace SkolemGap
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
def frame (k : ι) (x c : ι → K) (w : K → ℝ) : Matrix ι ι K :=
  if 1 < w (x k) then Matrix.updateRow 1 k c else 1

theorem frame_ind {k : ι} {x c : ι → K} (ck : c k ≠ 0) (w : K → ℝ) :
    LinearIndependent K (frame k x c w) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  unfold frame
  split <;> simp [← Matrix.cramer_transpose_apply, ck]

omit [NumberField K] [Fintype ι] in
theorem frame_spec (k : ι) (x c : ι → K) (w : K → ℝ) (i : ι) :
    frame k x c w i = if 1 < w (x k) ∧ i = k then c else Pi.single i 1 := by
  ext j
  unfold frame
  split <;> simp_all [Matrix.updateRow_apply, Matrix.one_eq_pi_single, ite_apply]

omit [NumberField K] in
theorem frame_mem (k : ι) (x c : ι → K) (w : K → ℝ) (i : ι) [DecidableEq (ι → K)] :
    frame k x c w i ∈ insert c (univ.image fun j : ι => Pi.single j 1) := by
  rw [frame_spec]
  split
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

omit [NumberField K] in
theorem frame_small (k : ι) (x c : ι → K) (w : K → ℝ) (ne : w (-1) = 1)
    (eq : c ⬝ᵥ x = -1) :
    (∏ i, w (frame k x c w i ⬝ᵥ x)) * max (w (x k)) 1 = ∏ i, w (x i) := by
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase univ (fun i => w (x i)) (mem_univ k),
    mul_right_comm]
  congr 1
  · rw [frame_spec]
    by_cases h : 1 < w (x k)
    · simp [h,eq,ne,max_eq_left h.le]
    · simp [h,max_eq_right (not_lt.mp h)]
  · exact prod_congr rfl fun i hi => by simp [frame_spec, (mem_erase.mp hi).1]

theorem oneHeight (i : ι) : logHeight (fun o : Option ι => o.elim (1 : K) (Pi.single i 1)) = 0 := by
  have le := logHeight_comp_le (fun o : Option ι => if o = some i ∨ o = none then (1:Fin 2) else 0)
    ![(0:K),1]
  have eq : ![(0:K),1] ∘ (fun o : Option ι => if o = some i ∨ o = none then (1:Fin 2) else 0) =
      (fun o : Option ι => o.elim (1 : K) (Pi.single i 1)) := by
    funext o
    cases o with
    | none => simp
    | some j => by_cases hj : j = i <;> simp [hj]
  rw [eq, ← logHeight₁_eq_logHeight, logHeight₁_zero] at le
  exact le.antisymm (logHeight_nonneg _)
end SkolemGap
end

noncomputable section
open Finset Real Module Height NumberField
namespace SkolemGap
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem normalized (x : ι → K) (S : Finset (FinitePlace K))
    (L : InfinitePlace K → ι → ι → K) (M : FinitePlace K → ι → ι → K)
    (hx : x ≠ 0) (unit : ∀ v ∉ S, ∀ i, v (x i) = 1) :
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j)) =
    (∏ w : InfinitePlace K, (∏ i, w (L w i ⬝ᵥ x)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x)) / mulHeight x ^ Fintype.card ι := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  have part : (∏ᶠ v : FinitePlace K, ⨆ j, v (x j)) = ∏ v ∈ S, ⨆ j, v (x j) :=
    finprod_eq_prod_of_mulSupport_subset _ (Function.mulSupport_subset_iff'.mpr fun v hv => by
      simp [unit v hv])
  rw [NumberField.mulHeight_eq hx, part]
  simp only [div_pow, prod_div_distrib, prod_const, card_univ, prod_pow, div_mul_div_comm,
    mul_pow]

theorem largeReal {n d h u s A B P X : ℝ} (np : 0 ≤ n) (dp : 0 < d) (hn : 0 ≤ h)
    (un : 0 ≤ u) (sn : 0 ≤ s) (AB : A ≤ B)
    (big : (n+1)*B*(d+h+d*u+s) ≤ P) :
    A*(1+h/d+u+s/d) ≤ log (exp (max X (P/(n+1)))) / d := by
  rw [log_exp, le_div_iff₀ dp]
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (n+1)*A*(d+h+d*u+s) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left AB (by positivity))
      (by positivity)).trans big

theorem smallReal {n : ℕ} {P V T : ℝ} (t : 1 ≤ T) (le : log T ≤ (n+1)*P)
    (price : V * exp P ≤ 1) :
    V / T ^ n ≤ exp (max (log T) (P/(n+1))) ^ (-((n:ℝ)+1/(n+1)) : ℝ) := by
  have tp := zero_lt_one.trans_le t
  have tn := log_nonneg t
  have pp : 0 ≤ P := nonneg_of_mul_nonneg_right (tn.trans le) (by positivity)
  have share : max (log T) (P/(n+1)) * ((n:ℝ) + 1/(n+1)) ≤ P + n * log T := by
    rcases max_choice (log T) (P/((n:ℝ)+1)) with he | he
    · rw [he, mul_add, ← mul_div_assoc, mul_one]
      have tmp : log T / (n+1) ≤ P := (div_le_iff₀' (by positivity)).mpr le
      linarith
    · rw [he, div_mul_eq_mul_div]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_self zero_le_one
        (le_add_of_nonneg_left (Nat.cast_nonneg n))) _) pp
  rw [← Real.exp_mul, mul_neg]
  have vp : V ≤ exp (-P) := by
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
    exact price
  calc
    _ ≤ exp (-P) / T ^ n := div_le_div_of_nonneg_right vp (by positivity)
    _ = exp (-(P+n*log T)) := by rw [neg_add, exp_add, exp_neg (↑n * log T), ← log_pow, exp_log (by positivity), div_eq_mul_inv]
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg share)
end SkolemGap
end

noncomputable section
namespace SkolemGap
open Height NumberField Real Finset Module

theorem costMono {r s d : ℕ} (le : s ≤ r + 1) :
    (2:ℝ)^((16*(r+s+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3) ≤
    (2:ℝ)^((16*(r+(r+1)+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3) := by
  gcongr
  all_goals norm_num

theorem effective (schmidt : OMA.R_wp_skolem_problem_R2_H1_R1.H1) :
    ∀ (K : Type) [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) (S : Finset (FinitePlace K)) (F : Finset (Fin n → K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K) (h P : ℝ),
    let r := n
    let d := finrank ℚ K
    let A : ℕ := (r+1)*2^((16*(r+(r+1)+1))^(3*r+37)*(r+1)^4*(Nat.log 2 ((d+1)*(r+1))+1)^3)
    0 ≤ h → x ≠ 0 → (∀ v ∉ S, ∀ i, v (x i) = 1) → F.card ≤ r+1 →
    (∀ a ∈ F, logHeight (fun o : Option (Fin n) => o.elim 1 a) ≤ h) →
    (∀ w, LinearIndependent K (L w) ∧ ∀ i, L w i ∈ F) →
    (∀ v ∈ S, LinearIndependent K (M v) ∧ ∀ i, M v i ∈ F) →
    logHeight x ≤ (r+1)*P →
    (∏ w : InfinitePlace K, (∏ i, w (L w i ⬝ᵥ x)) ^ w.mult) * (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x)) * Real.exp P ≤ 1 →
    A*(d+h+d*Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) ≤ P →
    ∃ z : Fin n → K, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧ logHeight z ≤ 4^r*(r+1)^2*(d+h) := by
  intro K _ _ n x S F L M h P r d A h0 hx unit card small li mi le price large
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr finrank_pos
  have hforms (a) (ha : a ∈ F) : logHeight (Fin.cons 1 a : Fin (n+1) → K) / d ≤ h / d := by
    let f (o : Option (Fin n)) := o.elim 1 a
    have eq : (Fin.cons 1 a : Fin (n+1) → K) = f ∘ finSuccEquiv n := by
      funext i
      cases i using Fin.cases <;> simp [f]
    rw [eq, logHeight_comp_equiv]
    exact div_le_div_of_nonneg_right (small a ha) dp.le
  let H := exp (max (logHeight x) (P / (r+1)))
  have hH : mulHeight x ≤ H := by
    rw [← exp_log (mulHeight_pos x)]
    exact exp_le_exp.mpr (le_max_left ..)
  have hc : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(r + 1 / (r+1)) : ℝ) := by
    rw [normalized x S L M hx unit, Fintype.card_fin]
    exact smallReal (one_le_mulHeight x) le price
  have un : 0 ≤ log |(discr K : ℝ)| := log_nonneg (by
    exact_mod_cast (Int.one_le_abs (discr_ne_zero K)))
  have sn : 0 ≤ ∑ v ∈ S, log (v.maximalIdeal.asIdeal.absNorm) := by
    apply sum_nonneg
    intro v _
    exact log_natCast_nonneg _
  unfold A at large
  push_cast at large
  have pay := largeReal (X := logHeight x) (Nat.cast_nonneg r) dp h0 un sn
    (costMono (d := d) card) large
  obtain ⟨z,ne,rel,bound⟩ := schmidt (K := K) (d := d) rfl F rfl hforms S L M (fun w => (li w).2)
    (fun v hv => (mi v hv).2) (fun w => (li w).1) (fun v hv => (mi v hv).1) r hx hH hc pay
  refine ⟨z,ne,rel,(div_le_iff₀ dp).mp bound |>.trans_eq ?_⟩
  field_simp; rfl
end SkolemGap
end

noncomputable section
open Finset Real Module Height NumberField
namespace SkolemGap
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem combine {x c : ι → K} (k : ι) {S : Finset (FinitePlace K)}
    (unit : ∀ v ∉ S, ∀ i, v (x i) = 1) (nz : ∀ i, x i ≠ 0) (eq : c ⬝ᵥ x = -1) :
    (∏ w : InfinitePlace K, (∏ i, w (frame k x c w i ⬝ᵥ x)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (frame k x c v i ⬝ᵥ x)) * mulHeight₁ (x k) = 1 := by
  have prod (i) : (∏ w : InfinitePlace K, w (x i) ^ w.mult) * ∏ v ∈ S, v (x i) = 1 := by
    have h := prod_abs_eq_one (nz i)
    rwa [finprod_eq_prod_of_mulSupport_subset _
      (Function.mulSupport_subset_iff'.mpr (fun v hv => unit v hv i))] at h
  rw [NumberField.mulHeight₁_eq, restricted (fun v hv => unit v hv k), mul_mul_mul_comm,
    ← prod_mul_distrib, ← prod_mul_distrib]
  have a (w : InfinitePlace K) := frame_small k x c w (by change w.val (-1) = 1; simp) eq
  have b (v : FinitePlace K) := frame_small k x c v (by change v.val (-1) = 1; simp) eq
  simp only [← mul_pow, a, b]
  simp only [← prod_pow]
  rw [prod_comm, prod_comm (s := S), ← prod_mul_distrib]
  exact prod_eq_one fun i _ => prod i

theorem onFin {n : ℕ} {b c : Fin n → K} {k : Fin n} {m : ℕ}
    (schmidt : OMA.R_wp_skolem_problem_R2_H1_R1.H1)
    (nz : ∀ i, b i ≠ 0) (ck : c k ≠ 0) (mx : ∀ i, logHeight₁ (b i) ≤ logHeight₁ (b k))
    (rel : ∑ i, c i * b i ^ m = -1)
    (fee : ((n+1)*2^((16*(n+(n+1)+1))^(3*n+37)*
      (n+1)^4*(Nat.log 2 ((finrank ℚ K+1)*(n+1))+1)^3) : ℕ) *
      ((finrank ℚ K : ℝ) + logHeight (fun o : Option (Fin n) => o.elim 1 c) +
        finrank ℚ K * log |(discr K : ℝ)| + 2 * ∑ i, logHeight₁ (b i)) ≤ m * logHeight₁ (b k)) :
    ∃ z : Fin n → K, z ≠ 0 ∧ ∑ i, z i * b i ^ m = 0 ∧
      logHeight z ≤ 4 ^ n * ((n:ℝ) + 1) ^ 2 *
        (finrank ℚ K + logHeight (fun o : Option (Fin n) => o.elim 1 c)) := by
  classical
  let x (i : Fin n) := b i ^ m
  have xn (i) : x i ≠ 0 := pow_ne_zero m (nz i)
  have hx : x ≠ 0 := fun h => xn k (congrFun h k)
  obtain ⟨S, unit, bound⟩ := places nz
  have ux (v : FinitePlace K) (hv : v ∉ S) (i) : v (x i) = 1 := by simp [x,unit v hv i]
  let F : Finset (Fin n → K) := insert c (univ.image (fun j => Pi.single j 1))
  refine effective schmidt K x S F (fun w => frame k x c w) (fun v => frame k x c v)
    (logHeight (fun o : Option (Fin n) => o.elim 1 c)) (logHeight₁ (x k)) (logHeight_nonneg _) hx ux ?_ ?_
    (fun w => ⟨frame_ind ck w, fun i => frame_mem k x c w i⟩) (fun v _ => ⟨frame_ind ck v, fun i => frame_mem k x c v i⟩)
    ?_ ?_ ?_
  · exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ((card_univ.trans (Fintype.card_fin n)).le)) _)
  · intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact le_rfl
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    rw [oneHeight]
    exact logHeight_nonneg _
  · have le (i) : logHeight₁ (x i) ≤ logHeight₁ (x k) := by
      simp only [x, logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (mx i) (Nat.cast_nonneg _)
    apply (heightSum x).trans
    apply (sum_le_sum (s := univ) fun i _ => le i).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_logHeight₁ _)
  · rw [logHeight₁_eq_log_mulHeight₁,exp_log (zero_lt_one.trans_le (one_le_mulHeight₁ _))]
    exact (combine k ux xn rel).le
  · rw [show x k = b k ^ m from rfl,logHeight₁_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right bound _) (Nat.cast_nonneg _)) fee

omit [DecidableEq ι] in
theorem reduce {b c : ι → K} {k : ι} {m : ℕ}
    (schmidt : OMA.R_wp_skolem_problem_R2_H1_R1.H1)
    (nz : ∀ i, b i ≠ 0) (ck : c k ≠ 0) (mx : ∀ i, logHeight₁ (b i) ≤ logHeight₁ (b k))
    (rel : ∑ i, c i * b i ^ m = -1)
    (fee : ((Fintype.card ι+1)*2^((16*(Fintype.card ι+(Fintype.card ι+1)+1))^(3*Fintype.card ι+37)*
      (Fintype.card ι+1)^4*(Nat.log 2 ((finrank ℚ K+1)*(Fintype.card ι+1))+1)^3) : ℕ) *
      ((finrank ℚ K : ℝ) + logHeight (fun o : Option ι => o.elim 1 c) +
        finrank ℚ K * log |(discr K : ℝ)| + 2 * ∑ i, logHeight₁ (b i)) ≤ m * logHeight₁ (b k)) :
    ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i ^ m = 0 ∧
      logHeight z ≤ 4 ^ Fintype.card ι * ((Fintype.card ι:ℝ) + 1) ^ 2 *
        (finrank ℚ K + logHeight (fun o : Option ι => o.elim 1 c)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have oh : logHeight (fun o : Option (Fin (Fintype.card ι)) => o.elim 1 (c ∘ e)) =
      logHeight (fun o : Option ι => o.elim 1 c) := by
    rw [← logHeight_comp_equiv e.optionCongr (fun o : Option ι => o.elim 1 c)]
    congr 1
    funext o
    cases o <;> rfl
  have econ : (c ∘ e) (e.symm k) ≠ 0 := by simpa using ck
  have biggest (i) : logHeight₁ ((b ∘ e) i) ≤ logHeight₁ ((b ∘ e) (e.symm k)) := by
    simpa using mx (e i)
  have eq : ∑ i, (c ∘ e) i * (b ∘ e) i ^ m = -1 :=
    (e.sum_comp (fun j => c j * b j ^ m)).trans rel
  obtain ⟨z,hz,zero,sz⟩ := onFin schmidt (fun i => nz (e i)) econ biggest eq (by
    rw [oh, e.sum_comp (fun i => logHeight₁ (b i))]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using fee)
  refine ⟨z ∘ e.symm, fun h => hz ?_, ?_, ?_⟩
  · funext i
    simpa using congrFun h (e i)
  · rw [← e.sum_comp (fun i => (z ∘ e.symm) i * b i ^ m)]
    simpa using zero
  · rw [logHeight_comp_equiv]
    rwa [oh] at sz
end SkolemGap
end

noncomputable section
open Real Module NumberField Height Finset
namespace SkolemGap

theorem finalCost {n r d : ℕ} (hr : r < n) (hd : d ≤ n ^ n) :
    (1 + 4 ^ r * (r + 1) ^ 2) * d ≤ mag n := by
  have a := calc 4 ^ r * (r+1)^2
    _ ≤ (2^2)^r * (2^r)^2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left r.lt_two_pow_self 2)
    _ = 2 ^ (4*r) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have h : 4*r+1 + n*n ≤ 2^(n+20) := by nlinarith [room n]
  have u : 1 + 4^r * (r+1)^2 ≤ 2 ^ (4*r+1) := by
    rw [pow_succ 2 (4*r)]; have := Nat.two_pow_pos (4*r); omega
  apply (Nat.mul_le_mul u (degreeSmall hd)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (h.trans Nat.lt_two_pow_self.le)

theorem costs {r d n m : ℕ} (hr : r < n) (hd : d ≤ n ^ n)
    (big : 2 ^ (2 ^ (2 ^ (2 ^ (n+119)))) ≤ m) {C : ℝ} (eq : C = mag n) :
    8 ≤ C ∧ (n:ℝ) ≤ C ∧ (d:ℝ) ≤ C ∧ 4 * (256:ℝ) ^ d ≤ C ∧
    (limit r d : ℝ) ≤ C ∧ (1 + (4:ℝ)^r * (r+1)^2)*d ≤ C ∧
    C ^ (n+19) * (1 + log m) ≤ m := by
  rw [eq]
  have cast8 : (8:ℝ) ≤ ↑(mag n) := (show (8:ℝ) = ↑(8:ℕ) by norm_num).trans_le
    (Nat.cast_le.mpr (easy n).1)
  have h4 := Nat.cast_le (α := ℝ) |>.mpr (heightCost hd)
  have hq := Nat.cast_le (α := ℝ) |>.mpr (finalCost hr hd)
  push_cast at h4 hq
  exact ⟨cast8, Nat.cast_le.mpr (easy n).2, Nat.cast_le.mpr (dSmall hd),
    h4, Nat.cast_le.mpr (limitSmall hr hd), hq, absorb big⟩

theorem out {q d h C v : ℝ} (q0 : 0 ≤ q) (h0 : 0 ≤ h) (d1 : 1 ≤ d)
    (cost : (1 + q)*d ≤ C) (le : v ≤ q * (d + h)) : 1 + v ≤ C * (1+h) := by
  have qc : q ≤ C := by nlinarith
  linarith [mul_le_mul_of_nonneg_right qc h0]
end SkolemGap

open SkolemGap
set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_wp_skolem_problem_R2_H1_R1.H4 := by
  classical
  intro schmidt N m hn big K _ _ hd gen C B ι _ rlt b c nz inf cn h cap rel
  have cdef : C = mag N := rfl
  have bdef : B = coeffBound N m := rfl
  clear_value C B
  have h0 : 0 ≤ h := logHeight_nonneg _
  have dp : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have mp : 1 ≤ m := le_trans Nat.one_le_two_pow big
  have logm : 0 ≤ log m := log_nonneg (by exact_mod_cast mp)
  obtain ⟨c8, nc, dc, hc, lim, fc, pay⟩ := costs rlt hd big cdef
  obtain ⟨k, _, largest⟩ := exists_max_image _ (fun j => logHeight₁ (b j))
    (nonempty_of_sum_ne_zero (show ∑ j, c j * b j ^ m ≠ 0 by rw [rel]; simp))
  have maxb (j) : logHeight₁ (b j) ≤ logHeight₁ (b k) := largest j (mem_univ _)
  have wn := zero_le_logHeight₁ (b k)
  have cost := (lower (nz k) (inf k)).trans (mul_le_mul_of_nonneg_right hc wn)
  have price : ∑ j, logHeight₁ (b j) ≤ C * logHeight₁ (b k) := by
    apply (sum_le_sum (s := univ) fun j _ => maxb j).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr rlt.le).trans nc) wn
  rw [bdef] at cap
  have fee := total c8 (le_add_of_nonneg_right logm) (Nat.cast_nonneg _) dc wn cost price
    (Nat.cast_nonneg _) lim (logCoeff hn mp c8 nc) (logDisc mp c8 dc gen) cap pay
  obtain ⟨z, ne, eq, height⟩ := SkolemGap.reduce schmidt nz (cn k) maxb rel fee
  exact ⟨z, ne, eq, SkolemGap.out (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) _) (sq_nonneg _)) h0 dp fc height⟩
end
