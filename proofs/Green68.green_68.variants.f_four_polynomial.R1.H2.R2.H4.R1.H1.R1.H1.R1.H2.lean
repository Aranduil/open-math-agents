-- Credit: @dynamicwebpaige
import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1_H1_R1

/-!
Proof of `OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1_H1_R1.H2`:
finite weak-fourth interpolation from a restricted-type bound with harmonic loss,
combined with stop-loss domination and cubed testing.
-/

namespace OMAProof.Green68WeakFourth

open Finset

private lemma abel_sum (a W : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, a i * (W (i + 1) - W i) + a 0 * W 0 =
      ∑ i ∈ range n, (a i - a (i + 1)) * W (i + 1) + a n * W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith

private lemma rpow_three_quarters_diff_le (i : ℕ) :
    ((i + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (i : ℝ) ^ (3 / 4 : ℝ) ≤
      ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have h14 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hi1 _
  have hle : (i : ℝ) ^ (1 / 4 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    apply Real.rpow_le_rpow hi0 _ (by norm_num)
    push_cast
    linarith
  have hprod : (i : ℝ) = (i : ℝ) ^ (1 / 4 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add' hi0 (by norm_num)]
    norm_num
  have hmul : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      (i : ℝ) = (i : ℝ) ^ (1 / 4 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) := hprod
      _ ≤ ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (i : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hi0 _)
  have hA : ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
      ((i + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_add hi1]
    norm_num
  have hB : ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hi1]
    norm_num
  have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by
    push_cast
    ring
  have hstep : ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      (((i + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (i : ℝ) ^ (3 / 4 : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [mul_sub, hA, hB]
    linarith [hcast, hmul]
  exact le_of_mul_le_mul_left hstep h14

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, (((i + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_range_succ]
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk0 hk1)
    rw [Real.log_div hk0.ne' hk1.ne'] at hlog
    have hinv : (((k + 1 : ℕ) : ℝ))⁻¹ = 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        push_cast
        ring
      field_simp [hk1.ne']
      linarith
    linarith

private lemma harmonic_bound {N p j : ℕ} (hp : 1 ≤ p) (hj : 0 < j) (hN : N ≤ p ^ 4) :
    ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ))⁻¹ ≤
      (1 + 8 * (j : ℝ)) * (p : ℝ) ^ (1 / (2 * (j : ℝ))) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hH_log : ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ))⁻¹ ≤ 1 + 4 * Real.log (p : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
      linarith
    · have h1 := harmonic_le_one_add_log N hNpos
      have hN_le : (N : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have h2 : Real.log (N : ℝ) ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hN0 hN_le
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
  set u : ℝ := (p : ℝ) ^ (1 / (2 * (j : ℝ)))
  have hu1 : 1 ≤ u := Real.one_le_rpow hp1 (by positivity)
  have hu0 : 0 < u := by linarith
  have hlogu : Real.log u = (1 / (2 * (j : ℝ))) * Real.log (p : ℝ) := Real.log_rpow hp0 _
  have h4logp : 4 * Real.log (p : ℝ) = 8 * (j : ℝ) * Real.log u := by
    rw [hlogu]
    field_simp [hj0.ne']
    ring
  have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  nlinarith

end OMAProof.Green68WeakFourth

open Finset OMAProof.Green68WeakFourth in
theorem OMA.solution :
    OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1_H1_R1.H2 := by
  classical
  intro α β R A I v g p j L C μ ell hp hj hcard hL hC hv hμ hg hCp hB
  set S : α → ℝ := fun h => ∑ x ∈ A, (g x) ^ 3 * I h x
  set M : ℝ := μ * ell - ∑ h ∈ R, max 0 (ell - S h)
  have hG4_nonneg : 0 ≤ ∑ x ∈ A, (g x) ^ 4 := sum_nonneg fun x _ => by positivity
  have hRHS_nonneg :
      0 ≤ (((1 + 8 * (j : ℝ)) * L) * (p : ℝ) ^ 8 * μ ^ 2) ^ j * (p : ℝ) *
        (∑ x ∈ A, (g x) ^ 4) ^ (3 * j) := by
    positivity
  by_cases hM : M ≤ 0
  · rw [max_eq_left hM, zero_pow (by omega)]
    exact hRHS_nonneg
  have hM : 0 < M := lt_of_not_ge hM
  rw [max_eq_right hM.le]
  set w : β → ℝ := fun x => ∑ h ∈ R, v h * I h x
  have hM_le : M ≤ ∑ x ∈ A, (g x) ^ 3 * w x := by
    calc
      M = ∑ h ∈ R, (v h * ell - max 0 (ell - S h)) := by
        dsimp only [M]
        rw [← hμ, sum_mul, sum_sub_distrib]
      _ ≤ ∑ h ∈ R, v h * S h := by
        refine sum_le_sum fun h hh => ?_
        have ⟨hv0, hv1⟩ := hv h hh
        have h1 : 0 ≤ max 0 (ell - S h) := le_max_left _ _
        have h2 : ell - S h ≤ max 0 (ell - S h) := le_max_right _ _
        nlinarith
      _ = ∑ x ∈ A, (g x) ^ 3 * w x := by
        simp_rw [S, w, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
        ring
  set N : ℕ := A.card
  let e : Fin N ≃ A := A.equivFin.symm
  let σ : Equiv.Perm (Fin N) := Tuple.sort fun i => -g (e i).1
  let xOf : Fin N → β := fun i => (e (σ i)).1
  have hxOf_mem : ∀ i, xOf i ∈ A := fun i => (e (σ i)).2
  have hxOf_inj : Function.Injective xOf :=
    Subtype.val_injective.comp (e.injective.comp σ.injective)
  have hxOf_anti : Antitone fun i => g (xOf i) := by
    intro i k hik
    have h := Tuple.monotone_sort (fun r => -g (e r).1) hik
    dsimp [Function.comp] at h
    linarith
  have hsum_A : ∀ φ : β → ℝ, ∑ x ∈ A, φ x = ∑ i : Fin N, φ (xOf i) := by
    intro φ
    calc
      ∑ x ∈ A, φ x = ∑ y : A, φ y.1 := (sum_coe_sort A φ).symm
      _ = ∑ i : Fin N, φ (e i).1 := (Equiv.sum_comp e fun y : A => φ y.1).symm
      _ = ∑ i : Fin N, φ (xOf i) := (Equiv.sum_comp σ fun i => φ (e i).1).symm
  let a : ℕ → ℝ := fun i => if h : i < N then (g (xOf ⟨i, h⟩)) ^ 3 else 0
  let b : ℕ → ℝ := fun i => if h : i < N then w (xOf ⟨i, h⟩) else 0
  let W : ℕ → ℝ := fun k => ∑ i ∈ range k, b i
  let F : ℕ → ℝ := fun k => C * (k : ℝ) ^ (3 / 4 : ℝ)
  have ha_nonneg : ∀ i, 0 ≤ a i := by
    intro i
    by_cases h : i < N
    · simp only [a, dif_pos h]
      exact pow_nonneg (hg _ (hxOf_mem _)) 3
    · simp [a, dif_neg h]
  have ha_anti : ∀ i < N, a (i + 1) ≤ a i := by
    intro i hi
    by_cases h1 : i + 1 < N
    · simp only [a, dif_pos hi, dif_pos h1]
      have hle : g (xOf ⟨i + 1, h1⟩) ≤ g (xOf ⟨i, hi⟩) :=
        hxOf_anti (Fin.mk_le_mk.mpr (Nat.le_succ i))
      exact pow_le_pow_left₀ (hg _ (hxOf_mem _)) hle 3
    · simp only [a, dif_pos hi, dif_neg h1]
      exact pow_nonneg (hg _ (hxOf_mem _)) 3
  have hW_le_F : ∀ k ≤ N, W k ≤ F k := by
    intro k hk
    let f_k : {i // i ∈ range k} → β :=
      fun i => xOf ⟨i.1, lt_of_lt_of_le (mem_range.mp i.2) hk⟩
    have hf_inj : Function.Injective f_k := by
      intro x y hxy
      ext
      exact congrArg Fin.val (hxOf_inj hxy)
    let B : Finset β := (range k).attach.image f_k
    have hBA : B ⊆ A := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, _, rfl⟩
      exact hxOf_mem _
    have hBcard : B.card = k := by
      rw [card_image_of_injective _ hf_inj, card_attach, card_range]
    have hW_eq : W k = ∑ x ∈ B, w x := by
      rw [sum_image (fun x _ y _ h => hf_inj h)]
      calc
        W k = ∑ i ∈ (range k).attach, b i.1 := (sum_attach (range k) b).symm
        _ = ∑ i ∈ (range k).attach, w (f_k i) := by
          refine sum_congr rfl fun i _ => ?_
          have hi : i.1 < N := lt_of_lt_of_le (mem_range.mp i.2) hk
          simp [b, f_k, hi]
    rw [hW_eq]
    simpa [F, w, hBcard] using hB B hBA
  have hsum_ab : ∑ x ∈ A, (g x) ^ 3 * w x = ∑ i ∈ range N, a i * (W (i + 1) - W i) := by
    rw [hsum_A (fun x => (g x) ^ 3 * w x), sum_fin_eq_sum_range]
    refine sum_congr rfl fun i hi => ?_
    have hiN : i < N := mem_range.mp hi
    have hdiff : W (i + 1) - W i = b i := by
      simp [W, sum_range_succ]
    simp [a, b, hiN, hdiff]
  have hab_le_F : ∑ i ∈ range N, a i * (W (i + 1) - W i) ≤
      ∑ i ∈ range N, a i * (F (i + 1) - F i) := by
    have h1 := abel_sum a W N
    have h2 := abel_sum a F N
    have haN : a N = 0 := by simp [a]
    have hW0 : W 0 = 0 := by simp [W]
    have hF0 : F 0 = 0 := by simp [F]
    rw [haN, hW0] at h1
    rw [haN, hF0] at h2
    have hstep : ∑ i ∈ range N, (a i - a (i + 1)) * W (i + 1) ≤
        ∑ i ∈ range N, (a i - a (i + 1)) * F (i + 1) := by
      refine sum_le_sum fun i hi => ?_
      have hiN : i < N := mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (hW_le_F (i + 1) hiN) (sub_nonneg.mpr (ha_anti i hiN))
    linarith
  have hF_le : ∑ i ∈ range N, a i * (F (i + 1) - F i) ≤
      C * ∑ i ∈ range N, a i * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hdiff : a i * (F (i + 1) - F i) =
        C * (a i * (((i + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) - (i : ℝ) ^ (3 / 4 : ℝ))) := by
      simp only [F]
      ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_three_quarters_diff_le i) (ha_nonneg i)) hC
  have hpq : Real.HolderConjugate (4 / 3 : ℝ) 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := Real.inner_le_Lp_mul_Lq (range N) a
    (fun i => ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) hpq
  have hLp : (∑ i ∈ range N, |a i| ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
      (∑ x ∈ A, (g x) ^ 4) ^ (3 / 4 : ℝ) := by
    have h1 : 1 / (4 / 3 : ℝ) = 3 / 4 := by norm_num
    rw [h1]
    congr 1
    rw [hsum_A (fun x => (g x) ^ 4), sum_fin_eq_sum_range]
    refine sum_congr rfl fun i hi => ?_
    have hiN : i < N := mem_range.mp hi
    simp only [a, dif_pos hiN]
    have hgx : 0 ≤ g (xOf ⟨i, hiN⟩) := hg _ (hxOf_mem _)
    rw [abs_of_nonneg (pow_nonneg hgx 3), ← Real.rpow_natCast, ← Real.rpow_mul hgx]
    norm_num
  have hLq : (∑ i ∈ range N, |((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) =
      (∑ i ∈ range N, (((i + 1 : ℕ) : ℝ))⁻¹) ^ (1 / 4 : ℝ) := by
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hi1 _), ← Real.rpow_mul hi1.le,
      show (-(1 / 4 : ℝ)) * 4 = -1 by norm_num, Real.rpow_neg_one]
  rw [hLp, hLq] at hholder
  set G4 : ℝ := ∑ x ∈ A, (g x) ^ 4
  set H : ℝ := ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ))⁻¹
  have hH_nonneg : 0 ≤ H := sum_nonneg fun i _ => by positivity
  have hM_bound : M ≤ C * G4 ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ) := by
    calc
      M ≤ ∑ x ∈ A, (g x) ^ 3 * w x := hM_le
      _ = ∑ i ∈ range N, a i * (W (i + 1) - W i) := hsum_ab
      _ ≤ ∑ i ∈ range N, a i * (F (i + 1) - F i) := hab_le_F
      _ ≤ C * ∑ i ∈ range N, a i * ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := hF_le
      _ ≤ C * (G4 ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hholder hC
      _ = C * G4 ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ) := by ring
  have hM4 : M ^ 4 ≤ C ^ 4 * G4 ^ 3 * H := by
    have hpow := pow_le_pow_left₀ hM.le hM_bound 4
    have hG4_pow : (G4 ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = G4 ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG4_nonneg]
      norm_num
    have hH_pow : (H ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = H := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_nonneg]
      norm_num
    calc
      M ^ 4 ≤ (C * G4 ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ)) ^ 4 := hpow
      _ = C ^ 4 * (G4 ^ (3 / 4 : ℝ)) ^ 4 * (H ^ (1 / 4 : ℝ)) ^ 4 := by ring
      _ = C ^ 4 * G4 ^ 3 * H := by rw [hG4_pow, hH_pow]
  set u : ℝ := (p : ℝ) ^ (1 / (2 * (j : ℝ)))
  have hu_nonneg : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hH_le : H ≤ (1 + 8 * (j : ℝ)) * u := harmonic_bound hp hj hcard
  have hM4_le : M ^ 4 ≤ (((1 + 8 * (j : ℝ)) * L) * (p : ℝ) ^ 8 * μ ^ 2) * u ^ 2 * G4 ^ 3 := by
    have h1 : C ^ 4 * G4 ^ 3 ≤ (L * (p : ℝ) ^ 8 * μ ^ 2 * u) * G4 ^ 3 :=
      mul_le_mul_of_nonneg_right hCp (pow_nonneg hG4_nonneg 3)
    have h2 : (C ^ 4 * G4 ^ 3) * H ≤
        ((L * (p : ℝ) ^ 8 * μ ^ 2 * u) * G4 ^ 3) * ((1 + 8 * (j : ℝ)) * u) :=
      mul_le_mul h1 hH_le hH_nonneg (by positivity)
    linarith [hM4, h2]
  have hu_pow : (u ^ 2) ^ j = (p : ℝ) := by
    have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    push_cast
    have hexp : 1 / (2 * (j : ℝ)) * (2 * (j : ℝ)) = 1 := by
      field_simp [hj0.ne']
    rw [hexp, Real.rpow_one]
  calc
    M ^ (4 * j) = (M ^ 4) ^ j := pow_mul M 4 j
    _ ≤ ((((1 + 8 * (j : ℝ)) * L) * (p : ℝ) ^ 8 * μ ^ 2) * u ^ 2 * G4 ^ 3) ^ j :=
      pow_le_pow_left₀ (pow_nonneg hM.le 4) hM4_le j
    _ = (((1 + 8 * (j : ℝ)) * L) * (p : ℝ) ^ 8 * μ ^ 2) ^ j * (u ^ 2) ^ j * (G4 ^ 3) ^ j := by
      rw [mul_pow, mul_pow]
    _ = (((1 + 8 * (j : ℝ)) * L) * (p : ℝ) ^ 8 * μ ^ 2) ^ j * (p : ℝ) * G4 ^ (3 * j) := by
      rw [hu_pow, ← pow_mul]
