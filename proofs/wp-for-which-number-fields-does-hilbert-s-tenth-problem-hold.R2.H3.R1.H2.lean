-- Credit: @GusEllerm
-- Adapted under Apache License 2.0 from dgaz52/manin72
-- (https://github.com/dgaz52/manin72, paths Mathproof/Manin72Full/{DischargePrimeAP3*,Kai/*},
--  Apache-2.0; LatticeCount convex-cell inequality proved directly over Mathlib).

import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1
import Mathlib

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Fourier ===
section
namespace ManinKP.PrimeAP3
open Complex Finset
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
lemma eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma eC_zero : eC 0 = 1 := by simp [eC]
lemma eC_nat_mul (j : ℕ) (t : ℝ) : eC (j * t) = eC t ^ j := by
  unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma eC_int (k : ℤ) : eC k = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩
lemma eC_eq_one_iff (t : ℝ) : eC t = 1 ↔ ∃ k : ℤ, t = k := by
  constructor
  · intro h
    unfold eC at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (k : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hk]; ring
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact eC_int k
lemma norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp
lemma conj_eC (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  push_cast; ring
lemma eC_sum {α : Type*} (s : Finset α) (g : α → ℝ) : eC (∑ a ∈ s, g a) = ∏ a ∈ s, eC (g a) := by
  unfold eC
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
theorem orth1 (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ j ∈ range M, eC ((j : ℝ) * k / M) = if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  have hj : ∀ j : ℕ, eC ((j : ℝ) * k / M) = eC ((k : ℝ) / M) ^ j := by
    intro j; rw [← eC_nat_mul]; ring_nf
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : ∀ j : ℕ, eC ((j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M) = 1 := by
      intro j
      have : (j : ℝ) * (((M : ℤ) * m : ℤ) : ℝ) / M = ((j * m : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact eC_int _
    rw [Finset.sum_congr rfl (fun j _ => h1 j)]; simp
  simp_rw [hj]
  · have hne : eC ((k : ℝ) / M) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (eC_eq_one_iff _).1 h1
      apply hd
      refine ⟨m, ?_⟩
      have : (k : ℝ) = M * m := by rw [← hm]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : eC ((k : ℝ) / M) ^ M = 1 := by
      rw [← eC_nat_mul, mul_div_cancel₀ _ hMr]; exact eC_int k
    rw [this, sub_self, zero_div]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def grid (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => range M
noncomputable def ph (M : ℕ) (ξ : ι → ℕ) (x : ι → ℤ) : ℝ :=
  (∑ i, (ξ i : ℝ) * (x i : ℝ)) / M
lemma ph_add (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x + y) = ph M ξ x + ph M ξ y := by
  unfold ph; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; push_cast; ring
lemma ph_zsmul (M : ℕ) (ξ : ι → ℕ) (k : ℤ) (x : ι → ℤ) : ph M ξ (k • x) = k * ph M ξ x := by
  unfold ph; rw [mul_div_assoc', Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
lemma ph_sub (M : ℕ) (ξ : ι → ℕ) (x y : ι → ℤ) : ph M ξ (x - y) = ph M ξ x - ph M ξ y := by
  have := ph_add M ξ (x - y) y
  rw [sub_add_cancel] at this
  linarith
theorem orthN (M : ℕ) (hM : 0 < M) (x : ι → ℤ) :
    ∑ ξ ∈ grid ι M, eC (ph M ξ x) =
      if ∀ i, (M : ℤ) ∣ x i then (M : ℂ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ ξ : ι → ℕ, eC (ph M ξ x) = ∏ i, eC ((ξ i : ℝ) * (x i : ℝ) / M) := by
    intro ξ; unfold ph; rw [← eC_sum]; congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [h1]
  unfold grid
  rw [← Finset.prod_univ_sum (t := fun _ => range M)
    (f := fun i j => eC ((j : ℝ) * (x i : ℝ) / M))]
  simp_rw [orth1 M hM]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => if_pos (h i)]
    simp
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def FT (M : ℕ) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ) (ξ : ι → ℕ) : ℂ :=
  ∑ x ∈ A, (f x : ℂ) * eC (k * ph M ξ x)
noncomputable def tcount (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃, if x + (2 : ℤ) • y = z then f₁ x * f₂ y * f₃ z else 0
def Separated (M : ℕ) (A₁ A₂ A₃ : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A₁, ∀ y ∈ A₂, ∀ z ∈ A₃, (∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i) → x + (2 : ℤ) • y = z
theorem ternary_identity (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) :
    ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      (M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) := by
  unfold FT tcount
  have hexp : ∀ ξ : ι → ℕ,
      (∑ x ∈ A₁, (f₁ x : ℂ) * eC ((1 : ℤ) * ph M ξ x)) *
        (∑ y ∈ A₂, (f₂ y : ℂ) * eC ((2 : ℤ) * ph M ξ y)) *
          (∑ z ∈ A₃, (f₃ z : ℂ) * eC ((-1 : ℤ) * ph M ξ z)) =
      ∑ x ∈ A₁, ∑ y ∈ A₂, ∑ z ∈ A₃,
        ((f₁ x : ℂ) * f₂ y * f₃ z) * eC (ph M ξ (x + (2 : ℤ) • y - z)) := by
    intro ξ
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ph_sub, ph_add, ph_zsmul]
    have : ph M ξ x + (2 : ℤ) * ph M ξ y - ph M ξ z =
        (1 : ℤ) * ph M ξ x + (2 : ℤ) * ph M ξ y + (-1 : ℤ) * ph M ξ z := by push_cast; ring
    rw [this, eC_add, eC_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.mul_sum, orthN M hM]
  by_cases he : x + (2 : ℤ) • y = z
  · have hd : ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := by
      intro i; rw [he, sub_self]; exact dvd_zero _
    rw [if_pos hd, if_pos he]; push_cast; ring
  · have hd : ¬ ∀ i, (M : ℤ) ∣ (x + (2 : ℤ) • y - z) i := fun hd => he (hsep x hx y hy z hz hd)
    rw [if_neg hd, if_neg he]; simp
def SepMul (M : ℕ) (k : ℤ) (A : Finset (ι → ℤ)) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, (∀ i, (M : ℤ) ∣ (k • (x - x')) i) → x = x'
theorem parseval (M : ℕ) (hM : 0 < M) (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (k : ℤ)
    (hsep : SepMul M k A) :
    ∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 = (M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 := by
  have key : ∀ ξ : ι → ℕ, ((‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ x' ∈ A, ((f x : ℂ) * f x') * eC (ph M ξ (k • (x - x'))) := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', FT, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [map_mul, conj_eC, Complex.conj_ofReal, ph_zsmul, ph_sub]
    have : (k : ℝ) * (ph M ξ x - ph M ξ x') = k * ph M ξ x + -(k * ph M ξ x') := by ring
    rw [this, eC_add]; ring
  have hC : ((∑ ξ ∈ grid ι M, ‖FT M A f k ξ‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) ^ Fintype.card ι * ∑ x ∈ A, f x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [Finset.sum_comm]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, orthN M hM, if_pos]
      · ring
      · intro i; rw [sub_self, smul_zero]; exact dvd_zero _
    · intro x' hx' hne
      rw [← Finset.mul_sum, orthN M hM, if_neg, mul_zero]
      intro hd
      exact hne (hsep x hx x' hx' hd).symm
    · intro h; exact absurd hx h
  exact_mod_cast hC
theorem sum_norm_mul_le {α : Type*} (s : Finset α) (b c : α → ℂ) :
    ∑ a ∈ s, ‖b a‖ * ‖c a‖ ≤
      Real.sqrt (∑ a ∈ s, ‖b a‖ ^ 2) * Real.sqrt (∑ a ∈ s, ‖c a‖ ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  exact Finset.sum_mul_sq_le_sq_mul_sq s (fun a => ‖b a‖) fun a => ‖c a‖
theorem restricted_trilinear_bound {α : Type*} (G E : Finset α) (hE : E ⊆ G) (a b c : α → ℂ)
    (η : ℝ) (hη0 : 0 ≤ η) (ha : ∀ ξ ∈ E, ‖a ξ‖ ≤ η) :
    ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤
      η * (Real.sqrt (∑ ξ ∈ G, ‖b ξ‖ ^ 2) * Real.sqrt (∑ ξ ∈ G, ‖c ξ‖ ^ 2)) := by
  have hη : ∀ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ ≤ η * (‖b ξ‖ * ‖c ξ‖) := by
    intro ξ hξ
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha ξ hξ) (by positivity)
  calc ‖∑ ξ ∈ E, a ξ * b ξ * c ξ‖ ≤ ∑ ξ ∈ E, ‖a ξ * b ξ * c ξ‖ := norm_sum_le _ _
    _ ≤ ∑ ξ ∈ E, η * (‖b ξ‖ * ‖c ξ‖) := Finset.sum_le_sum hη
    _ = η * ∑ ξ ∈ E, ‖b ξ‖ * ‖c ξ‖ := by rw [Finset.mul_sum]
    _ ≤ η * ∑ ξ ∈ G, ‖b ξ‖ * ‖c ξ‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hE fun _ _ _ => by positivity) hη0
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_mul_le G b c) hη0
theorem tcount_major_minor (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h2 : SepMul M 2 A₂)
    (h3 : SepMul M (-1) A₃) (E : Finset (ι → ℕ)) (hE : E ⊆ grid ι M) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M \ E, ‖FT M A₁ f₁ 1 ξ‖ ≤ η) :
    ‖(M : ℂ) ^ Fintype.card ι * (tcount A₁ A₂ A₃ f₁ f₂ f₃ : ℂ) -
        ∑ ξ ∈ E, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ‖ ≤
      η * ((M : ℝ) ^ Fintype.card ι *
        (Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2))) := by
  rw [← ternary_identity M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep, ← Finset.sum_sdiff hE, add_sub_cancel_right]
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M \ E) Finset.sdiff_subset
    (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₂ f₂ 2 h2, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) * Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Hyp ===
section
namespace ManinKP.PrimeAP3
open NumberField Module
section Defs
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
def InBox (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) : Prop :=
  ∀ i, l i ≤ b.repr x i ∧ b.repr x i < u i
noncomputable def boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun i => Finset.Ico (l i) (u i)).map b.equivFun.symm.toEquiv.toEmbedding
lemma mem_boxFinset (b : Basis ι ℤ (𝓞 K)) (l u : ι → ℤ) (x : 𝓞 K) :
    x ∈ boxFinset b l u ↔ InBox b l u x := by
  unfold boxFinset InBox
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have h := congrFun (b.equivFun.apply_symm_apply y) i
    rw [Basis.equivFun_apply] at h
    simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    rw [h]; exact hy i
  · intro h
    refine ⟨b.equivFun x, fun i => ?_, ?_⟩
    · simpa [Basis.equivFun_apply] using h i
    · simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
def boxVol (l u : ι → ℤ) : ℝ := ∏ i, ((u i : ℝ) - l i)
noncomputable def primeWeight (I : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if ∃ J : Ideal (𝓞 K), J.IsPrime ∧ J ≠ ⊥ ∧ Ideal.span {x} = I * J then
    Real.log ((Ideal.absNorm (Ideal.span {x}) : ℝ) / Ideal.absNorm I)
  else 0
def InClass (I 𝔮 : Ideal (𝓞 K)) (c x : 𝓞 K) : Prop := x ∈ I ∧ x - c ∈ I * 𝔮
def IsGenerator (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) : Prop := Ideal.span {c} ⊔ I * 𝔮 = I
noncomputable def phiK (𝔮 : Ideal (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ 𝔮)ˣ
noncomputable def classSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) : ℝ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c), primeWeight I x
noncomputable def classExpSum (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K)
    (l u : ι → ℤ) (θ : ι → ℝ) : ℂ :=
  open Classical in
  ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔮 c),
    (primeWeight I x : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))
def BoxIn (N : ℝ) (l u : ι → ℤ) : Prop := ∀ i, -N ≤ l i ∧ l i ≤ u i ∧ (u i : ℝ) ≤ N
def MinorArc (N Q : ℝ) (θ : ι → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ι → ℤ, ∃ i, Q / N < |(q : ℝ) * θ i - a i|
end Defs
def MitsuiBoxPNT : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ 𝔮 : Ideal (𝓞 K), 𝔮 ≠ ⊥ →
      (Ideal.absNorm 𝔮 : ℝ) ≤ Real.log N ^ B → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
        |classSum b I 𝔮 c l u -
            (open Classical in if IsGenerator I 𝔮 c then
              boxVol l u / (dedekindZeta_residue K * Ideal.absNorm I * phiK 𝔮) else 0)| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
def MitsuiMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K)), I ≠ ⊥ → 𝔪 ≠ ⊥ → ∀ A : ℝ, 0 < A →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N → ∀ c ∈ I, ∀ l u : ι → ℤ, BoxIn N l u →
      ∀ θ : ι → ℝ, MinorArc N (Real.log N ^ B) θ →
        ‖classExpSum b I 𝔪 c l u θ‖ ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)
def CircleMethodCore : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∃ x y : 𝓞 K, (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
        (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
        InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
        0 < primeWeight (I 0) x ∧ 0 < primeWeight (I 1) y ∧ 0 < primeWeight (I 2) (x + 2 * y)
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Kai ===
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset ComplexConjugate
section U2
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable def quadSum (A : Finset G) (f : G → ℂ) : ℂ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A,
    if y + z - x ∈ A then f x * conj (f y) * conj (f z) * f (y + z - x) else 0
noncomputable def quadCount (A : Finset G) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A).card
noncomputable def gowersU2 (A : Finset G) (f : G → ℂ) : ℝ :=
  ((quadSum A f).re / quadCount A) ^ ((1 : ℝ) / 4)
noncomputable def sumset (A : Finset G) : Finset G := (A ×ˢ A).image fun p => p.1 + p.2
noncomputable def repf (A : Finset G) (f : G → ℂ) (s : G) : ℂ :=
  ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s), f p.1 * f p.2
lemma sum_repf (A : Finset G) (f : G → ℂ) :
    ∑ s ∈ sumset A, repf A f s = (∑ x ∈ A, f x) ^ 2 := by
  unfold repf sumset
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]
lemma repf_mul_conj (A : Finset G) (f : G → ℂ) (s : G) :
    repf A f s * conj (repf A f s) =
      ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
  unfold repf
  rw [map_sum, Finset.sum_mul_sum]
  simp only [map_mul]
theorem quadSum_eq_sum_normSq (A : Finset G) (f : G → ℂ) :
    quadSum A f = ∑ s ∈ sumset A, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ∀ s, ((‖repf A f s‖ ^ 2 : ℝ) : ℂ) = repf A f s * conj (repf A f s) := by
    intro s; rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h1, repf_mul_conj]
  have h2 : ∑ s ∈ sumset A, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s),
        ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = s),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) =
      ∑ p ∈ A ×ˢ A, ∑ q ∈ (A ×ˢ A).filter (fun q => q.1 + q.2 = p.1 + p.2),
          f p.1 * f p.2 * (conj (f q.1) * conj (f q.2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2)
      (t := sumset A) (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  rw [h2]
  unfold quadSum
  symm; rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [Finset.sum_filter, Finset.sum_product]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h3 : ∀ w, (y + z = x + w) ↔ (w = y + z - x) := by
    intro w; constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  simp_rw [h3]
  rw [Finset.sum_ite_eq']
  split_ifs <;> ring
lemma quadSum_re_eq (A : Finset G) (f : G → ℂ) :
    (quadSum A f).re = ∑ s ∈ sumset A, ‖repf A f s‖ ^ 2 := by
  rw [quadSum_eq_sum_normSq, ← Complex.ofReal_sum, Complex.ofReal_re]
lemma quadSum_re_nonneg (A : Finset G) (f : G → ℂ) : 0 ≤ (quadSum A f).re := by
  rw [quadSum_re_eq]; positivity
lemma quadCount_le (A : Finset G) : quadCount A ≤ A.card ^ 3 := by
  unfold quadCount
  calc _ ≤ (A ×ˢ A ×ˢ A).card := Finset.card_filter_le _ _
    _ = _ := by simp [Finset.card_product]; ring
theorem quadSum_twist (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    quadSum A (fun x => f x * eC (φ x)) = quadSum A f := by
  unfold quadSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs with h
  · rw [map_mul, map_mul, conj_eC, conj_eC]
    have e : eC (φ x) * eC (-φ y) * eC (-φ z) * eC (φ (y + z - x)) = 1 := by
      rw [← eC_add, ← eC_add, ← eC_add, map_sub, map_add]
      have : φ x + -φ y + -φ z + (φ y + φ z - φ x) = 0 := by ring
      rw [this, eC_zero]
    linear_combination (f x * conj (f y) * conj (f z) * f (y + z - x)) * e
  · rfl
theorem norm_sum_twist_pow_four_le_quadSum (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤ (sumset A).card * (quadSum A f).re := by
  set g : G → ℂ := fun x => f x * eC (φ x)
  rw [← quadSum_twist A f φ, quadSum_re_eq]
  have h1 : ‖∑ x ∈ A, g x‖ ^ 4 = ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 := by
    rw [sum_repf, norm_pow]; ring
  rw [h1]
  calc ‖∑ s ∈ sumset A, repf A g s‖ ^ 2 ≤ (∑ s ∈ sumset A, ‖repf A g s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq
theorem norm_sum_twist_pow_four_le (A : Finset G) (f : G → ℂ) (φ : G →+ ℝ) :
    ‖∑ x ∈ A, f x * eC (φ x)‖ ^ 4 ≤
      (sumset A).card * (quadCount A * gowersU2 A f ^ 4) := by
  refine (norm_sum_twist_pow_four_le_quadSum A f φ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases Nat.eq_zero_or_pos (quadCount A) with h0 | hpos
  · -- no quadruples: then `A` is empty (`(x,x,x)` is a quadruple), so the sum vanishes
    have hA : A = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : (x, x, x) ∈ (A ×ˢ A ×ˢ A).filter fun p => p.2.1 + p.2.2 - p.1 ∈ A := by
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, hx, hx⟩, by simpa using hx⟩
      unfold quadCount at h0
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this; simp at this
    subst hA; simp only [quadSum, Finset.sum_empty, Complex.zero_re]; positivity
  · have hq : (0 : ℝ) < quadCount A := by exact_mod_cast hpos
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (quadSum_re_nonneg A f) hq.le)]
    norm_num
    rw [mul_div_cancel₀ _ hq.ne']
end U2
section Congruence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma card_grid (M : ℕ) : (grid ι M).card = M ^ Fintype.card ι := by
  simp [grid, Fintype.card_piFinset]
theorem norm_sum_congr_le (M : ℕ) (hM : 0 < M) (B : Finset (ι → ℤ)) (F : (ι → ℤ) → ℂ)
    (r : ι → ℤ) (E : ℝ) (hE : ∀ ξ ∈ grid ι M, ‖∑ x ∈ B, F x * eC (ph M ξ x)‖ ≤ E) :
    ‖∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x‖ ≤ E := by
  have hMn : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  have key : (∑ x ∈ B.filter (fun x => ∀ i, (M : ℤ) ∣ x i - r i), F x) =
      ((M : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x) := by
    rw [Finset.sum_filter]
    have h1 : ∀ x : ι → ℤ, (if ∀ i, (M : ℤ) ∣ x i - r i then F x else 0) =
        ((M : ℂ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) := by
      intro x
      have ho := orthN M hM (x - r)
      have h2 : ∀ ξ ∈ grid ι M, eC (-ph M ξ r) * (F x * eC (ph M ξ x)) =
          F x * eC (ph M ξ (x - r)) := by
        intro ξ _
        rw [ph_sub, sub_eq_add_neg, eC_add]; ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ho]
      have hM0 : ((M : ℂ) ^ Fintype.card ι) ≠ 0 := by
        have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        exact pow_ne_zero _ this
      simp only [Pi.sub_apply]
      split_ifs with h
      · field_simp
      · simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
  rw [key, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((M : ℝ) ^ Fintype.card ι)⁻¹ *
        ‖∑ ξ ∈ grid ι M, eC (-ph M ξ r) * ∑ x ∈ B, F x * eC (ph M ξ x)‖
      ≤ ((M : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ξ ∈ grid ι M, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
        rw [norm_mul, norm_eC, one_mul]; exact hE ξ hξ
    _ = E := by
        rw [Finset.sum_const, card_grid, nsmul_eq_mul]; push_cast
        field_simp
end Congruence
section Kai
variable {K : Type*} [Field K] [NumberField K]
noncomputable def vonMangoldtK (c : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ c = p ^ m then
    Real.log (Ideal.absNorm h.choose) else 0
noncomputable def vonMangoldtA (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if h : ∃ J : Ideal (𝓞 K), Ideal.span {x} = a * J then vonMangoldtK h.choose else 0
noncomputable def primorialLt (Q : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q), p
noncomputable def cramerA (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : ℝ :=
  open Classical in
  if Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a then
    (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))
  else 0
noncomputable def canNorm (x : K) : ℝ := ⨆ σ : K →+* ℂ, ‖σ x‖
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) : ℝ :=
  ⨆ i, |(β.repr x i : ℝ)|
def NormLengthCompatible (CK : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Prop :=
  ∀ x : a,
    CK⁻¹ * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x ≤
        canNorm ((x : 𝓞 K) : K) ∧
      canNorm ((x : 𝓞 K) : K) ≤
        CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * basisSupNorm β x
open Classical in
noncomputable def cubeA {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).image
    fun v => ((β.equivFun.symm v : a) : 𝓞 K)
noncomputable def kaiDiff (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (x : 𝓞 K) : ℂ :=
  open Classical in
  if h : x ∈ a then
    (if (fun i => (β.repr ⟨x, h⟩ i : ℝ)) ∈ S then
      ((vonMangoldtA a x - cramerA Q a x : ℝ) : ℂ) else 0)
  else 0
end Kai
open Classical in
def KaiCor92U2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
      Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
        gowersU2 (cubeA β N) (kaiDiff Q β S) ≤ C * Real.log N ^ (-A)
section Cube
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma card_Icc_neg (k : ℤ) (hk : 0 ≤ k) : ((Finset.Icc (-k) k).card : ℝ) = 2 * k + 1 := by
  rw [Int.card_Icc]
  have : k + 1 - -k = 2 * k + 1 := by ring
  rw [this]
  have h2 : (((2 * k + 1).toNat : ℕ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * k + 1 by omega)
  rw [h2]; push_cast; ring
lemma card_piFinset_Icc (k : ℤ) (hk : 0 ≤ k) :
    ((Fintype.piFinset fun _ : ι => Finset.Icc (-k) k).card : ℝ) = (2 * k + 1) ^ Fintype.card ι := by
  rw [Fintype.card_piFinset]; push_cast
  rw [Finset.prod_congr rfl fun _ _ => card_Icc_neg k hk, Finset.prod_const, Finset.card_univ]
open Classical
lemma sumset_cubeA_subset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) :
    sumset (cubeA β N) ⊆ (Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).image
      fun v => ((β.equivFun.symm v : a) : 𝓞 K) := by
  intro s hs
  unfold sumset cubeA at hs
  simp only [Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Prod.exists] at hs
  obtain ⟨x, y, ⟨⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩ := hs
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨v + w, fun i => ⟨by simp only [Pi.add_apply]; linarith [(hv i).1, (hw i).1],
    by simp only [Pi.add_apply]; linarith [(hv i).2, (hw i).2]⟩, ?_⟩
  rw [map_add]; rfl
lemma card_sumset_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((sumset (cubeA β N)).card : ℝ) ≤ (4 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((sumset (cubeA β N)).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-(2 * ⌊N⌋)) (2 * ⌊N⌋)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (sumset_cubeA_subset β N)).trans Finset.card_image_le
    _ = (2 * ((2 * ⌊N⌋ : ℤ) : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ (by omega)
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        push_cast; linarith
lemma card_cubeA_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N) :
    ((cubeA β N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  calc ((cubeA β N).card : ℝ)
      ≤ ((Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = (2 * (⌊N⌋ : ℝ) + 1) ^ Fintype.card ι := card_piFinset_Icc _ hk
    _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Int.floor_le N
        linarith
theorem norm_cubeA_twist_pow_four_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 0 ≤ N)
    (f : 𝓞 K → ℂ) (φ : 𝓞 K →+ ℝ) :
    ‖∑ x ∈ cubeA β N, f x * eC (φ x)‖ ^ 4 ≤
      (4 * N + 1) ^ Fintype.card ι * (2 * N + 1) ^ (3 * Fintype.card ι) *
        gowersU2 (cubeA β N) f ^ 4 := by
  refine (norm_sum_twist_pow_four_le _ f φ).trans ?_
  have hq : (quadCount (cubeA β N) : ℝ) ≤ (2 * N + 1) ^ (3 * Fintype.card ι) := by
    calc (quadCount (cubeA β N) : ℝ) ≤ ((cubeA β N).card : ℝ) ^ 3 := by
          exact_mod_cast quadCount_le _
      _ ≤ ((2 * N + 1) ^ Fintype.card ι) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (card_cubeA_le β N hN) 3
      _ = _ := by rw [← pow_mul, mul_comm (Fintype.card ι) 3]
  have hU : 0 ≤ gowersU2 (cubeA β N) f ^ 4 := by positivity
  rw [mul_assoc]
  exact mul_le_mul (card_sumset_cubeA_le β N hN) (mul_le_mul_of_nonneg_right hq hU)
    (by positivity) (by positivity)
end Cube
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3NormLength ===
section
namespace ManinKP.PrimeAP3
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma canNorm_eq_norm (x : K) : canNorm x = ‖canonicalEmbedding K x‖ := by
  apply le_antisymm
  · exact ciSup_le fun σ => by
      have := norm_le_pi_norm (canonicalEmbedding K x) σ
      simpa [canonicalEmbedding.apply_at] using this
  · rw [canonicalEmbedding.norm_le_iff]
    intro σ
    exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
lemma abs_repr_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) (i : ι) :
    |(β.repr x i : ℝ)| ≤ basisSupNorm β x :=
  le_ciSup (f := fun i => |(β.repr x i : ℝ)|) (Set.finite_range _).bddAbove i
lemma basisSupNorm_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    0 ≤ basisSupNorm β x := Real.iSup_nonneg fun _ => abs_nonneg _
noncomputable def cvec {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) : (K →+* ℂ) → ℂ :=
  canonicalEmbedding K (((β i : a) : 𝓞 K) : K)
lemma canonicalEmbedding_eq_sum {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canonicalEmbedding K (((x : a) : 𝓞 K) : K) = ∑ i, ((β.repr x i : ℤ) : ℂ) • cvec β i := by
  let f : a →+ ((K →+* ℂ) → ℂ) :=
    ((canonicalEmbedding K).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = canonicalEmbedding K (((y : a) : 𝓞 K) : K) := fun _ => rfl
  rw [← hf]
  conv_lhs => rw [← β.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, Int.cast_smul_eq_zsmul]
  rfl
lemma span_cvec_eq_top {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ⊤ ≤ Submodule.span ℂ (Set.range (cvec β)) := by
  rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  set m : ℕ := Ideal.absNorm a
  have hm : m ≠ 0 := by simpa [m, Ideal.absNorm_eq_zero_iff] using ha
  have hy : ((m : 𝓞 K) * RingOfIntegers.basis K j) ∈ a :=
    Ideal.mul_mem_right _ _ (Ideal.absNorm_mem a)
  have h1 := canonicalEmbedding_eq_sum β ⟨_, hy⟩
  have hmem : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) ∈
      Submodule.span ℂ (Set.range (cvec β)) := by
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) =
      (m : ℂ) • canonicalEmbedding.latticeBasis K j := by
    rw [canonicalEmbedding.latticeBasis_apply, integralBasis_apply]
    ext σ
    simp [canonicalEmbedding.apply_at]
  rw [h2] at hmem
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have := Submodule.smul_mem _ (m : ℂ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hmC, one_smul] at this
lemma card_eq_finrank_of_basis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Fintype.card ι = finrank ℂ ((K →+* ℂ) → ℂ) := by
  rw [Module.finrank_fintype_fun_eq_card, Embeddings.card K ℂ, ← RingOfIntegers.rank,
    Module.finrank_eq_card_chooseBasisIndex]
  exact Ideal.rank_eq (RingOfIntegers.basis K) ha β
noncomputable def cBasis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Basis ι ℂ ((K →+* ℂ) → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (cvec β) (span_cvec_eq_top ha β) (card_eq_finrank_of_basis ha β)
lemma cBasis_repr {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x : a) (i : ι) :
    (cBasis ha β).repr (canonicalEmbedding K (((x : a) : 𝓞 K) : K)) i = ((β.repr x i : ℤ) : ℂ) := by
  have h : canonicalEmbedding K (((x : a) : 𝓞 K) : K) =
      ∑ i, ((β.repr x i : ℤ) : ℂ) • cBasis ha β i := by
    rw [canonicalEmbedding_eq_sum β x]; simp [cBasis]
  rw [h, Basis.repr_sum_self]
theorem basisSupNorm_le_canNorm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ x : a, basisSupNorm β x ≤ C1 * canNorm (((x : a) : 𝓞 K) : K) := by
  let L : ι → (((K →+* ℂ) → ℂ) →L[ℂ] ℂ) :=
    fun i => LinearMap.toContinuousLinearMap ((cBasis ha β).coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun x => ?_⟩
  rw [canNorm_eq_norm]
  apply Real.iSup_le _ (by positivity)
  intro i
  have h1 : |(β.repr x i : ℝ)| = ‖L i (canonicalEmbedding K (((x : a) : 𝓞 K) : K))‖ := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, cBasis_repr]
    rw [Complex.norm_intCast]
  rw [h1]
  calc _ ≤ ‖L i‖ * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ := (L i).le_opNorm _
    _ ≤ (∑ j, ‖L j‖) * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => (L j).opNorm_nonneg)
            (Finset.mem_univ i)) (norm_nonneg _)
theorem canNorm_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canNorm (((x : a) : 𝓞 K) : K) ≤ (∑ i, ‖cvec β i‖) * basisSupNorm β x := by
  rw [canNorm_eq_norm, canonicalEmbedding_eq_sum β x, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact abs_repr_le_basisSupNorm β x i
theorem exists_normLengthCompatible {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ CK : ℝ, 1 < CK ∧ NormLengthCompatible CK β := by
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm ha β
  set C2 := ∑ i, ‖cvec β i‖ with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  set s : ℝ := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) with hsdef
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using ha
    exact_mod_cast Nat.pos_of_ne_zero this
  have hs : 0 < s := Real.rpow_pos_of_pos hN _
  have hCK : 0 < 2 + C1 * s + C2 / s := by positivity
  have hgt : 1 < 2 + C1 * s + C2 / s := by
    have : 0 ≤ C1 * s + C2 / s := by positivity
    linarith
  refine ⟨2 + C1 * s + C2 / s, hgt, fun x => ⟨?_, ?_⟩⟩
  · have hcn : 0 ≤ canNorm (((x : a) : 𝓞 K) : K) := by
      rw [canNorm_eq_norm]; exact norm_nonneg _
    rw [mul_assoc, inv_mul_le_iff₀ hCK]
    calc s * basisSupNorm β x ≤ s * (C1 * canNorm (((x : a) : 𝓞 K) : K)) :=
          mul_le_mul_of_nonneg_left (h1 x) hs.le
      _ = (C1 * s) * canNorm (((x : a) : 𝓞 K) : K) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcn
          have : 0 ≤ C2 / s := by positivity
          linarith
  · calc canNorm (((x : a) : 𝓞 K) : K) ≤ C2 * basisSupNorm β x := canNorm_le_basisSupNorm β x
      _ ≤ (2 + C1 * s + C2 / s) * s * basisSupNorm β x := by
        apply mul_le_mul_of_nonneg_right _ (basisSupNorm_nonneg β x)
        have : (2 + C1 * s + C2 / s) * s = 2 * s + C1 * s * s + C2 := by
          field_simp
        rw [this]
        have : 0 ≤ C1 * s * s := by positivity
        linarith
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Transfer ===
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Coord
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma rpow_quarter_nonneg (q : ℝ) : 0 ≤ q ^ ((1 : ℝ) / 4) := by
  rcases le_or_gt 0 q with hq | hq
  · exact Real.rpow_nonneg hq _
  · rw [Real.rpow_def_of_neg hq]
    apply mul_nonneg (Real.exp_pos _).le
    rw [show (1 : ℝ) / 4 * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity
def zc {κ : Type*} (r : κ → ℕ) : κ → ℤ := fun j => (r j : ℤ)
noncomputable def ofCoord {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : 𝓞 K :=
  ((β.equivFun.symm v : a) : 𝓞 K)
lemma ofCoord_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ofCoord β v ∈ a :=
  (β.equivFun.symm v).2
lemma repr_ofCoord {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (j : ι) :
    β.repr ⟨ofCoord β v, ofCoord_mem β v⟩ j = v j := by
  have h : (⟨ofCoord β v, ofCoord_mem β v⟩ : a) = β.equivFun.symm v := rfl
  rw [h, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
lemma ofCoord_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (ofCoord β) := by
  intro v w h
  funext j
  have h' : (⟨ofCoord β v, ofCoord_mem β v⟩ : a) = ⟨ofCoord β w, ofCoord_mem β w⟩ :=
    Subtype.ext h
  rw [← repr_ofCoord β v j, ← repr_ofCoord β w j, h']
lemma ofCoord_repr {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    ofCoord β (fun j => β.repr x j) = x := by
  unfold ofCoord
  have : (fun j => β.repr x j) = β.equivFun x := by funext j; rw [Basis.equivFun_apply]
  rw [this, LinearEquiv.symm_apply_apply]
lemma brepr_ofCoord (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ)
    (i : ι) : b.repr (ofCoord β v) i = ∑ j, v j * b.repr ((β j : a) : 𝓞 K) i := by
  unfold ofCoord
  rw [Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Submodule.coe_smul_of_tower, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
noncomputable def coordExt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (j : ι) : 𝓞 K →+ ℝ where
  toFun x := ((β.repr ⟨(Ideal.absNorm a : 𝓞 K) * x,
      Ideal.mul_mem_right x a (Ideal.absNorm_mem a)⟩ j : ℤ) : ℝ) / Ideal.absNorm a
  map_zero' := by
    have : (⟨(Ideal.absNorm a : 𝓞 K) * 0, Ideal.mul_mem_right 0 a (Ideal.absNorm_mem a)⟩ : a) = 0 :=
      Subtype.ext (mul_zero _)
    rw [this]; simp
  map_add' x y := by
    have : (⟨(Ideal.absNorm a : 𝓞 K) * (x + y), Ideal.mul_mem_right (x + y) a (Ideal.absNorm_mem a)⟩ : a) =
        ⟨(Ideal.absNorm a : 𝓞 K) * x, Ideal.mul_mem_right x a (Ideal.absNorm_mem a)⟩ +
          ⟨(Ideal.absNorm a : 𝓞 K) * y, Ideal.mul_mem_right y a (Ideal.absNorm_mem a)⟩ :=
      Subtype.ext (mul_add _ _ _)
    rw [this, map_add, Finsupp.add_apply, Int.cast_add, add_div]
lemma coordExt_of_mem {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (j : ι) (x : a) :
    coordExt β j x = β.repr x j := by
  have hm : (Ideal.absNorm a : ℝ) ≠ 0 := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast this
  have h : (⟨(Ideal.absNorm a : 𝓞 K) * x, Ideal.mul_mem_right (x : 𝓞 K) a (Ideal.absNorm_mem a)⟩ : a) =
      ((Ideal.absNorm a : ℕ) : ℤ) • x := Subtype.ext (by simp)
  show ((β.repr _ j : ℤ) : ℝ) / Ideal.absNorm a = _
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul]
  push_cast
  field_simp
noncomputable def mixPhase (b : Basis ι ℤ (𝓞 K)) (θ : ι → ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)
    (M : ℕ) (ξ : ι → ℕ) : 𝓞 K →+ ℝ where
  toFun x := ∑ i, θ i * (b.repr x i : ℝ) + (∑ j, (ξ j : ℝ) * coordExt β j x) / M
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, add_div]
    ring
lemma mixPhase_ofCoord (b : Basis ι ℤ (𝓞 K)) (θ : ι → ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (M : ℕ) (ξ : ι → ℕ) (v : ι → ℤ) :
    mixPhase b θ β M ξ (ofCoord β v) =
      ∑ i, θ i * (b.repr (ofCoord β v) i : ℝ) + ph M ξ v := by
  show ∑ i, θ i * (b.repr (ofCoord β v) i : ℝ) +
      (∑ j, (ξ j : ℝ) * coordExt β j (ofCoord β v)) / M = _
  congr 1
  unfold ph
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := coordExt_of_mem ha β j ⟨ofCoord β v, ofCoord_mem β v⟩
  rw [repr_ofCoord] at this
  rw [this]
lemma convex_boxPre (T : ι → ι → ℝ) (lo hi : ι → ℝ) (R : ℝ) :
    Convex ℝ {w : ι → ℝ | (∀ i, lo i ≤ ∑ j, w j * T j i ∧ ∑ j, w j * T j i ≤ hi i) ∧
      ∀ j, |w j| ≤ R} := by
  intro w hw w' hw' s t hs ht hst
  simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw hw' ⊢
  have hlin : ∀ i, ∑ j, (s * w j + t * w' j) * T j i =
      s * ∑ j, w j * T j i + t * ∑ j, w' j * T j i := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hlin]
    obtain ⟨h1, h2⟩ := hw.1 i
    obtain ⟨h3, h4⟩ := hw'.1 i
    have e : lo i = s * lo i + t * lo i := by rw [← add_mul, hst, one_mul]
    have e' : hi i = s * hi i + t * hi i := by rw [← add_mul, hst, one_mul]
    constructor
    · rw [e]; exact add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h3 ht)
    · rw [e']; exact add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h4 ht)
  · calc |s * w j + t * w' j| ≤ |s * w j| + |t * w' j| := abs_add_le _ _
      _ = s * |w j| + t * |w' j| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * R + t * R := add_le_add (mul_le_mul_of_nonneg_left (hw.2 j) hs)
          (mul_le_mul_of_nonneg_left (hw'.2 j) ht)
      _ = R := by rw [← add_mul, hst, one_mul]
lemma canNorm_le_coord (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (N : ℝ)
    (hx : ∀ i, |(b.repr x i : ℝ)| ≤ N) :
    canNorm (x : K) ≤ (∑ i, ‖canonicalEmbedding K ((b i : 𝓞 K) : K)‖) * N := by
  have h : canonicalEmbedding K (x : K) =
      ∑ i, ((b.repr x i : ℤ) : ℂ) • canonicalEmbedding K ((b i : 𝓞 K) : K) := by
    let f : 𝓞 K →+ ((K →+* ℂ) → ℂ) :=
      (canonicalEmbedding K).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom
    have hf : ∀ y : 𝓞 K, f y = canonicalEmbedding K (y : K) := fun _ => rfl
    rw [← hf]
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hf, Int.cast_smul_eq_zsmul]
  rw [canNorm_eq_norm, h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
end Coord
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Main
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def boxPre (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (l u : ι → ℤ) (R : ℝ) :
    Set (ι → ℝ) :=
  {w | (∀ i, (l i : ℝ) ≤ ∑ j, w j * (b.repr ((β j : a) : 𝓞 K) i : ℝ) ∧
      ∑ j, w j * (b.repr ((β j : a) : 𝓞 K) i : ℝ) ≤ (u i : ℝ) - 1) ∧ ∀ j, |w j| ≤ R}
lemma mem_boxPre_iff (b : Basis ι ℤ (𝓞 K)) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (l u : ι → ℤ)
    (R : ℝ) (v : ι → ℤ) (hv : ∀ j, |(v j : ℝ)| ≤ R) :
    (fun j => (v j : ℝ)) ∈ boxPre b β l u R ↔ InBox b l u (ofCoord β v) := by
  have hb : ∀ i, (b.repr (ofCoord β v) i : ℝ) =
      ∑ j, (v j : ℝ) * (b.repr ((β j : a) : 𝓞 K) i : ℝ) := by
    intro i; rw [brepr_ofCoord]; push_cast; rfl
  simp only [boxPre, Set.mem_setOf_eq, InBox]
  constructor
  · rintro ⟨h, _⟩ i
    obtain ⟨h1, h2⟩ := h i
    rw [← hb] at h1 h2
    exact ⟨by exact_mod_cast h1, by
      have : (b.repr (ofCoord β v) i : ℝ) < u i := by linarith
      exact_mod_cast this⟩
  · intro h
    refine ⟨fun i => ?_, hv⟩
    rw [← hb]
    obtain ⟨h1, h2⟩ := h i
    have h2' : b.repr (ofCoord β v) i ≤ u i - 1 := by omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
open Classical in
theorem kai_phase_residue (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ N N' : ℝ, 0 ≤ N → C₀ * N ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ l u : ι → ℤ, BoxIn N l u → ∀ (θ : ι → ℝ) (M : ℕ), 0 < M → ∀ r : ι → ℤ,
        ‖∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
            ∀ j, (M : ℤ) ∣ (Ideal.selfBasis b I hI).repr ⟨x, h⟩ j - r j),
          ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))‖ ≤
        C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  set β := Ideal.selfBasis b I hI with hβ
  obtain ⟨CK, hCK, hNL⟩ := exists_normLengthCompatible hI β
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm hI β
  set C2 := ∑ i, ‖canonicalEmbedding K ((b i : 𝓞 K) : K)‖ with hC2
  have hC2n : 0 ≤ C2 := by positivity
  obtain ⟨CKai, NKai, hKai⟩ := hK K CK hCK I hI β hNL A hA
  set n := Fintype.card ι
  refine ⟨C1 * C2 + 1, 5 ^ n * max CKai 0, max NKai 1, by positivity, by positivity,
    fun N N' hN hNN' hN'0 Q hQ1 hQ2 l u hbox θ M hM r => ?_⟩
  have hN'1 : 1 ≤ N' := le_trans (le_max_right _ _) hN'0
  have hN'K : NKai ≤ N' := le_trans (le_max_left _ _) hN'0
  set k : ℤ := ⌊N'⌋ with hk
  set Bset := Fintype.piFinset fun _ : ι => Finset.Icc (-k) k with hBset
  have hcoord : ∀ x ∈ boxFinset b l u, ∀ h : x ∈ I, ∀ j, |(β.repr ⟨x, h⟩ j : ℝ)| ≤ N' := by
    intro x hx h j
    rw [mem_boxFinset] at hx
    have hb : ∀ i, |(b.repr x i : ℝ)| ≤ N := by
      intro i
      obtain ⟨h1', h2'⟩ := hx i
      obtain ⟨h3, h4, h5⟩ := hbox i
      rw [abs_le]; constructor
      · have : (l i : ℝ) ≤ b.repr x i := by exact_mod_cast h1'
        linarith
      · have : (b.repr x i : ℝ) < u i := by exact_mod_cast h2'
        linarith
    have hcn := canNorm_le_coord b x N hb
    calc |(β.repr ⟨x, h⟩ j : ℝ)| ≤ basisSupNorm β ⟨x, h⟩ := abs_repr_le_basisSupNorm β _ j
      _ ≤ C1 * canNorm ((x : 𝓞 K) : K) := h1 ⟨x, h⟩
      _ ≤ C1 * (C2 * N) := mul_le_mul_of_nonneg_left hcn hC1
      _ ≤ (C1 * C2 + 1) * N := by nlinarith
      _ ≤ N' := hNN'
  have hint : ∀ z : ℤ, |(z : ℝ)| ≤ N' → z ∈ Finset.Icc (-k) k := by
    intro z hz
    rw [abs_le] at hz
    rw [Finset.mem_Icc]
    constructor
    · have : -z ≤ k := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 hz.2
  have hcube : ∀ v ∈ Bset, ∀ j, |(v j : ℝ)| ≤ N' := by
    intro v hv j
    have hv' := Fintype.mem_piFinset.1 hv j
    rw [Finset.mem_Icc] at hv'
    have h1' : ((-k : ℤ) : ℝ) ≤ v j := by exact_mod_cast hv'.1
    have h2' : (v j : ℝ) ≤ k := by exact_mod_cast hv'.2
    have h3 : (k : ℝ) ≤ N' := Int.floor_le N'
    rw [abs_le]; push_cast at h1'; constructor <;> linarith
  set G : 𝓞 K → ℂ := fun x =>
    ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ)) with hG
  set F : (ι → ℤ) → ℂ := fun v => if InBox b l u (ofCoord β v) then G (ofCoord β v) else 0
    with hF
  have claim1 : ∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
        ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - r j), G x =
      ∑ v ∈ Bset.filter (fun v => ∀ j, (M : ℤ) ∣ v j - r j), F v := by
    rw [hF]
    simp only
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := G) (g := ofCoord β)
      (fun v _ w _ h => ofCoord_injective β h)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_boxFinset]
    constructor
    · rintro ⟨hxb, h, hr⟩
      refine ⟨fun j => β.repr ⟨x, h⟩ j, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact Fintype.mem_piFinset.2 fun j =>
          hint _ (hcoord x ((mem_boxFinset b l u x).2 hxb) h j)
      · exact hr
      · rw [ofCoord_repr]; exact hxb
      · exact ofCoord_repr β ⟨x, h⟩
    · rintro ⟨v, ⟨⟨_, hr⟩, hvb⟩, rfl⟩
      refine ⟨hvb, ofCoord_mem β v, ?_⟩
      intro j
      rw [repr_ofCoord]; exact hr j
  set S := boxPre b β l u N' with hS
  have claim2 : ∀ ξ : ι → ℕ, ∑ v ∈ Bset, F v * eC (ph M ξ v) =
      ∑ x ∈ cubeA β N', kaiDiff Q β S x * eC (mixPhase b θ β M ξ x) := by
    intro ξ
    have hcA : cubeA β N' = Bset.image (ofCoord β) := rfl
    rw [hcA, Finset.sum_image (fun v _ w _ h => ofCoord_injective β h)]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hmem := mem_boxPre_iff b β l u N' v (hcube v hv)
    simp only [kaiDiff, dif_pos (ofCoord_mem β v)]
    have hrep : (fun i => (β.repr ⟨ofCoord β v, ofCoord_mem β v⟩ i : ℝ)) = fun j => (v j : ℝ) := by
      funext j; rw [repr_ofCoord]
    rw [hrep, mixPhase_ofCoord b θ hI β M ξ v, eC_add, hF]
    simp only
    by_cases hin : InBox b l u (ofCoord β v)
    · rw [if_pos (hmem.2 hin), if_pos hin, hG]; ring
    · rw [if_neg (fun h => hin (hmem.1 h)), if_neg hin]; ring
  have hSconv : Convex ℝ S := convex_boxPre _ _ _ N'
  have hSsub : S ⊆ {v | ∀ i, |v i| ≤ N'} := fun w hw => hw.2
  have hU := hKai N' hN'K Q hQ1 hQ2 S hSconv hSsub
  have hU0 : 0 ≤ gowersU2 (cubeA β N') (kaiDiff Q β S) := by
    unfold gowersU2; exact rpow_quarter_nonneg _
  set L := Real.log N' ^ (-A) with hL
  have hL0 : 0 ≤ L := by
    rw [hL]; exact Real.rpow_nonneg (Real.log_nonneg hN'1) _
  have hE : ∀ ξ ∈ grid ι M, ‖∑ v ∈ Bset, F v * eC (ph M ξ v)‖ ≤
      5 ^ n * max CKai 0 * N' ^ n * L := by
    intro ξ _
    rw [claim2 ξ]
    have h4 := norm_cubeA_twist_pow_four_le β N' (by linarith) (kaiDiff Q β S)
      (mixPhase b θ β M ξ)
    have hUle : gowersU2 (cubeA β N') (kaiDiff Q β S) ≤ max CKai 0 * L :=
      hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
    have hcub : (4 * N' + 1) ^ n * (2 * N' + 1) ^ (3 * n) ≤ (5 * N') ^ (4 * n) := by
      have e1 : (4 * N' + 1) ^ n ≤ (5 * N') ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have e2 : (2 * N' + 1) ^ (3 * n) ≤ (5 * N') ^ (3 * n) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      calc _ ≤ (5 * N') ^ n * (5 * N') ^ (3 * n) := mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = _ := by rw [← pow_add]; ring_nf
    have hfin : ‖∑ x ∈ cubeA β N', kaiDiff Q β S x * eC (mixPhase b θ β M ξ x)‖ ^ 4 ≤
        (5 ^ n * max CKai 0 * N' ^ n * L) ^ 4 := by
      calc _ ≤ _ := h4
        _ ≤ (5 * N') ^ (4 * n) * (max CKai 0 * L) ^ 4 :=
            mul_le_mul hcub (pow_le_pow_left₀ hU0 hUle 4) (by positivity) (by positivity)
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hfin
  rw [claim1]
  exact norm_sum_congr_le M hM Bset F r _ hE
end Main
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Class
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
lemma inClass_congr {a 𝔪 : Ideal (𝓞 K)} (β : Basis ι ℤ a) (c : 𝓞 K) (x y : a)
    (h : ∀ j, ((Ideal.absNorm 𝔪 : ℕ) : ℤ) ∣ β.repr x j - β.repr y j) :
    InClass a 𝔪 c x ↔ InClass a 𝔪 c y := by
  have hxy : (x : 𝓞 K) - y ∈ a * 𝔪 := by
    choose z hz using h
    have e : x - y = ((Ideal.absNorm 𝔪 : ℕ) : ℤ) • β.equivFun.symm z := by
      apply β.equivFun.injective
      funext j
      rw [map_sub, map_zsmul, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
        Basis.equivFun_apply, Basis.equivFun_apply, hz j, smul_eq_mul]
    have e' : (x : 𝓞 K) - y = (β.equivFun.symm z : 𝓞 K) * (Ideal.absNorm 𝔪 : 𝓞 K) := by
      rw [← Submodule.coe_sub, e, Submodule.coe_smul_of_tower, zsmul_eq_mul, mul_comm]; push_cast; ring
    rw [e']
    exact Ideal.mul_mem_mul (β.equivFun.symm z).2 (Ideal.absNorm_mem 𝔪)
  unfold InClass
  constructor
  · rintro ⟨_, h2⟩
    refine ⟨y.2, ?_⟩
    have : (y : 𝓞 K) - c = ((x : 𝓞 K) - c) - ((x : 𝓞 K) - y) := by ring
    rw [this]; exact Ideal.sub_mem _ h2 hxy
  · rintro ⟨_, h2⟩
    refine ⟨x.2, ?_⟩
    have : (x : 𝓞 K) - c = ((y : 𝓞 K) - c) + ((x : 𝓞 K) - y) := by ring
    rw [this]; exact Ideal.add_mem _ h2 hxy
open Classical in
theorem kai_phase_class (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ N N' : ℝ, 0 ≤ N → C₀ * N ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ (c : 𝓞 K) (l u : ι → ℤ), BoxIn N l u → ∀ θ : ι → ℝ,
        ‖∑ x ∈ (boxFinset b l u).filter (InClass I 𝔪 c),
          ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ))‖ ≤
        C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  obtain ⟨C₀, C, N₀, hC₀, hC, hmain⟩ := kai_phase_residue hK b I hI A hA
  set M : ℕ := Ideal.absNorm 𝔪 with hMdef
  have hM : 0 < M := by
    have : Ideal.absNorm 𝔪 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    omega
  refine ⟨C₀, (M : ℝ) ^ Fintype.card ι * C, max N₀ 1, hC₀, by positivity,
    fun N N' hN hNN' hN'00 Q hQ1 hQ2 c l u hbox θ => ?_⟩
  have hN'0 : N₀ ≤ N' := le_trans (le_max_left _ _) hN'00
  have hN'1 : 1 ≤ N' := le_trans (le_max_right _ _) hN'00
  set β := Ideal.selfBasis b I hI with hβ
  set G : 𝓞 K → ℂ := fun x =>
    ((vonMangoldtA I x - cramerA Q I x : ℝ) : ℂ) * eC (∑ i, θ i * (b.repr x i : ℝ)) with hG
  let res : 𝓞 K → (ι → ℤ) := fun x =>
    if h : x ∈ I then fun j => β.repr ⟨x, h⟩ j % (M : ℤ) else 0
  set R := ((grid ι M).image zc).filter fun r => InClass I 𝔪 c (ofCoord β r) with hR
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hres_dvd : ∀ x (h : x ∈ I), ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - res x j := by
    intro x h j
    simp only [res, dif_pos h]
    exact ⟨β.repr ⟨x, h⟩ j / (M : ℤ), by rw [Int.emod_def]; ring⟩
  have hres_grid : ∀ x, x ∈ I → res x ∈ (grid ι M).image zc := by
    intro x h
    refine Finset.mem_image.2 ⟨fun j => (res x j).toNat, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_
      simp only [res, dif_pos h]
      have := Int.emod_lt_of_pos (β.repr ⟨x, h⟩ j) hMz
      have h0 := Int.emod_nonneg (β.repr ⟨x, h⟩ j) hMz.ne'
      omega
    · funext j
      simp only [zc, res, dif_pos h]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  have huniq : ∀ r ∈ (grid ι M).image zc, ∀ r' ∈ (grid ι M).image zc,
      (∀ j, (M : ℤ) ∣ r j - r' j) → r = r' := by
    intro r hr r' hr' h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hr'
    funext j
    have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs j)
    have h2 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs' j)
    have h3 := h j
    simp only [zc] at h3 ⊢
    have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h3 (by
      rw [abs_lt]; constructor <;> omega))
    exact this
  have hdecomp : ∑ x ∈ (boxFinset b l u).filter (InClass I 𝔪 c), G x =
      ∑ r ∈ R, ∑ x ∈ (boxFinset b l u).filter (fun x => ∃ h : x ∈ I,
        ∀ j, (M : ℤ) ∣ β.repr ⟨x, h⟩ j - r j), G x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := res) (t := R)]
    · refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ fun _ _ => rfl
      obtain ⟨hrg, hrc⟩ := Finset.mem_filter.1 hr
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxb, hxc⟩, hxr⟩
        refine ⟨hxb, hxc.1, fun j => ?_⟩
        rw [← hxr]; exact hres_dvd x hxc.1 j
      · rintro ⟨hxb, h, hxr⟩
        have hrr : res x = r := huniq _ (hres_grid x h) _ hrg fun j => by
          have h1 := hres_dvd x h j
          have h2 := hxr j
          have : res x j - r j = (β.repr ⟨x, h⟩ j - r j) - (β.repr ⟨x, h⟩ j - res x j) := by ring
          rw [this]; exact dvd_sub h2 h1
        refine ⟨⟨hxb, ?_⟩, hrr⟩
        have hcong := inClass_congr (𝔪 := 𝔪) β c ⟨x, h⟩ ⟨ofCoord β r, ofCoord_mem β r⟩
          (fun j => by rw [repr_ofCoord]; exact hxr j)
        exact hcong.2 hrc
    · intro x hx
      obtain ⟨_, hxc⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hres_grid x hxc.1, ?_⟩
      have hcong := inClass_congr (𝔪 := 𝔪) β c ⟨x, hxc.1⟩ ⟨ofCoord β (res x), ofCoord_mem β _⟩
        (fun j => by rw [repr_ofCoord]; exact hres_dvd x hxc.1 j)
      exact hcong.1 hxc
  rw [hdecomp]
  have hRcard : (R.card : ℝ) ≤ (M : ℝ) ^ Fintype.card ι := by
    have : R.card ≤ (grid ι M).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    rw [card_grid] at this
    exact_mod_cast this
  calc ‖∑ r ∈ R, _‖ ≤ ∑ r ∈ R, C * N' ^ Fintype.card ι * Real.log N' ^ (-A) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ =>
          hmain N N' hN hNN' hN'0 Q hQ1 hQ2 l u hbox θ M hM r)
    _ = R.card * (C * N' ^ Fintype.card ι * Real.log N' ^ (-A)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) ^ Fintype.card ι * (C * N' ^ Fintype.card ι * Real.log N' ^ (-A)) := by
        apply mul_le_mul_of_nonneg_right hRcard
        have : 0 ≤ Real.log N' ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hN'1) _
        have : 0 ≤ N' := by linarith
        positivity
    _ = _ := by ring
end Class
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Trilinear ===
section
namespace ManinKP.PrimeAP3
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def l2 (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) : ℝ := Real.sqrt (∑ x ∈ A, f x ^ 2)
lemma l2_nonneg (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) : 0 ≤ l2 A f := Real.sqrt_nonneg _
lemma tcount_norm_le_aux (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (B : ℝ)
    (hB : ‖∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ‖ ≤
      (M : ℝ) ^ Fintype.card ι * B) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ B := by
  rw [ternary_identity M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs] at hB
  have hMn : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by positivity
  exact le_of_mul_le_mul_left hB hMn
theorem norm_tcount_le_slot1 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h2 : SepMul M 2 A₂)
    (h3 : SepMul M (-1) A₃) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₁ f₁ 1 ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₂ f₂ * l2 A₃ f₃) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₂ f₂ 2 h2, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₂, f₂ y ^ 2) *
        Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs
theorem norm_tcount_le_slot2 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h3 : SepMul M (-1) A₃) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₂ f₂ 2 ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₁ f₁ * l2 A₃ f₃) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₂ f₂ 2) (FT M A₁ f₁ 1) (FT M A₃ f₃ (-1)) η hη0 hη
  rw [parseval M hM A₁ f₁ 1 h1, parseval M hM A₃ f₃ (-1) h3,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  have hperm : ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      ∑ ξ ∈ grid ι M, FT M A₂ f₂ 2 ξ * FT M A₁ f₁ 1 ξ * FT M A₃ f₃ (-1) ξ :=
    Finset.sum_congr rfl fun ξ _ => by ring
  rw [hperm]
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₁, f₁ y ^ 2) *
        Real.sqrt (∑ z ∈ A₃, f₃ z ^ 2)) * hMs
theorem norm_tcount_le_slot3 (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h2 : SepMul M 2 A₂) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ ξ ∈ grid ι M, ‖FT M A₃ f₃ (-1) ξ‖ ≤ η) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃| ≤ η * (l2 A₁ f₁ * l2 A₂ f₂) := by
  apply tcount_norm_le_aux M hM A₁ A₂ A₃ f₁ f₂ f₃ hsep
  have hb := restricted_trilinear_bound (grid ι M) (grid ι M) (subset_refl _)
    (FT M A₃ f₃ (-1)) (FT M A₁ f₁ 1) (FT M A₂ f₂ 2) η hη0 hη
  rw [parseval M hM A₁ f₁ 1 h1, parseval M hM A₂ f₂ 2 h2,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hb
  have hMs : Real.sqrt ((M : ℝ) ^ Fintype.card ι) * Real.sqrt ((M : ℝ) ^ Fintype.card ι) =
      (M : ℝ) ^ Fintype.card ι := Real.mul_self_sqrt (by positivity)
  have hperm : ∑ ξ ∈ grid ι M, FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ * FT M A₃ f₃ (-1) ξ =
      ∑ ξ ∈ grid ι M, FT M A₃ f₃ (-1) ξ * FT M A₁ f₁ 1 ξ * FT M A₂ f₂ 2 ξ :=
    Finset.sum_congr rfl fun ξ _ => by ring
  rw [hperm]
  unfold l2
  calc _ ≤ _ := hb
    _ = _ := by
      linear_combination (η * Real.sqrt (∑ y ∈ A₁, f₁ y ^ 2) *
        Real.sqrt (∑ z ∈ A₂, f₂ z ^ 2)) * hMs
lemma tcount_sub₁ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f g f₂ f₃ : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ (fun x => f x - g x) f₂ f₃ =
      tcount A₁ A₂ A₃ f f₂ f₃ - tcount A₁ A₂ A₃ g f₂ f₃ := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring
lemma tcount_sub₂ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f g f₃ : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ f₁ (fun x => f x - g x) f₃ =
      tcount A₁ A₂ A₃ f₁ f f₃ - tcount A₁ A₂ A₃ f₁ g f₃ := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring
lemma tcount_sub₃ (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f g : (ι → ℤ) → ℝ) :
    tcount A₁ A₂ A₃ f₁ f₂ (fun x => f x - g x) =
      tcount A₁ A₂ A₃ f₁ f₂ f - tcount A₁ A₂ A₃ f₁ f₂ g := by
  unfold tcount
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring
theorem tcount_transfer (M : ℕ) (hM : 0 < M) (A₁ A₂ A₃ : Finset (ι → ℤ))
    (f₁ f₂ f₃ g₁ g₂ g₃ : (ι → ℤ) → ℝ) (hsep : Separated M A₁ A₂ A₃) (h1 : SepMul M 1 A₁)
    (h2 : SepMul M 2 A₂) (h3 : SepMul M (-1) A₃) (η₁ η₂ η₃ : ℝ) (hη₁0 : 0 ≤ η₁) (hη₂0 : 0 ≤ η₂)
    (hη₃0 : 0 ≤ η₃)
    (hη₁ : ∀ ξ ∈ grid ι M, ‖FT M A₁ (fun x => f₁ x - g₁ x) 1 ξ‖ ≤ η₁)
    (hη₂ : ∀ ξ ∈ grid ι M, ‖FT M A₂ (fun x => f₂ x - g₂ x) 2 ξ‖ ≤ η₂)
    (hη₃ : ∀ ξ ∈ grid ι M, ‖FT M A₃ (fun x => f₃ x - g₃ x) (-1) ξ‖ ≤ η₃) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃| ≤
      η₁ * (l2 A₂ f₂ * l2 A₃ f₃) + η₂ * (l2 A₁ g₁ * l2 A₃ f₃) +
        η₃ * (l2 A₁ g₁ * l2 A₂ g₂) := by
  have e : tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃ =
      tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃ +
        tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃ +
          tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x) := by
    rw [tcount_sub₁, tcount_sub₂, tcount_sub₃]; ring
  rw [e]
  have b1 := norm_tcount_le_slot1 M hM A₁ A₂ A₃ _ f₂ f₃ hsep h2 h3 η₁ hη₁0 hη₁
  have b2 := norm_tcount_le_slot2 M hM A₁ A₂ A₃ g₁ _ f₃ hsep h1 h3 η₂ hη₂0 hη₂
  have b3 := norm_tcount_le_slot3 M hM A₁ A₂ A₃ g₁ g₂ _ hsep h1 h2 η₃ hη₃0 hη₃
  calc _ ≤ |tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃ +
          tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃| +
        |tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x)| := abs_add_le _ _
    _ ≤ |tcount A₁ A₂ A₃ (fun x => f₁ x - g₁ x) f₂ f₃| +
          |tcount A₁ A₂ A₃ g₁ (fun x => f₂ x - g₂ x) f₃| +
        |tcount A₁ A₂ A₃ g₁ g₂ (fun x => f₃ x - g₃ x)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3PrimePow ===
section
namespace ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
theorem card_primes_absNorm_eq_le (q : ℕ) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = q) : T.card ≤ finrank ℚ K := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P0, hP0⟩
  · simp
  have hmax : ∀ P ∈ T, P.IsMaximal := fun P hP => (hT P hP).1.isMaximal (hT P hP).2.1
  have hq2 : 1 < q := by
    obtain ⟨h1, h2, h3⟩ := hT P0 hP0
    rw [← h3]
    have hne0 : Ideal.absNorm P0 ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have hne1 : Ideal.absNorm P0 ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact h1.ne_top
    omega
  have hcop : (T : Set (Ideal (𝓞 K))).Pairwise (Function.onFun IsCoprime fun P => P) := by
    intro P hP P' hP' hne
    exact Ideal.isCoprime_iff_sup_eq.2 ((hmax P hP).coprime_of_ne (hmax P' hP') hne)
  have hle : Ideal.span {(q : 𝓞 K)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop]
    refine le_iInf₂ fun P hP => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := Ideal.absNorm_mem P
    rwa [(hT P hP).2.2] at this
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
  rw [map_prod, Finset.prod_congr rfl fun P hP => (hT P hP).2.2, Finset.prod_const,
    Ideal.absNorm_span_singleton, hq, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.natAbs_pow, Int.natAbs_natCast] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hq2).1 hdvd
theorem card_primes_absNorm_le (Y : ℕ) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ Y) :
    T.card ≤ finrank ℚ K * (Y + 1) := by
  classical
  calc T.card ≤ finrank ℚ K * (T.image Ideal.absNorm).card :=
        Finset.card_le_mul_card_image T _ fun q _ =>
          card_primes_absNorm_eq_le q _ fun P hP => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hP
            exact ⟨(hT P h1).1, (hT P h1).2.1, h2⟩
    _ ≤ finrank ℚ K * (Finset.range (Y + 1)).card := by
        gcongr
        intro q hq
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (hT P hP).2.2)
    _ = _ := by rw [Finset.card_range]
lemma place_le_canNorm (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding
lemma canNorm_nonneg (x : K) : 0 ≤ canNorm x :=
  Real.iSup_nonneg fun _ => norm_nonneg _
lemma absNorm_span_le (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm w _).trans hx) _
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
lemma mult_le_two (w : InfinitePlace K) : (mult w : ℝ) ≤ 2 := by
  unfold mult; split_ifs <;> norm_num
lemma one_le_abs_norm (x : 𝓞 K) (hx0 : x ≠ 0) : (1 : ℝ) ≤ |(Algebra.norm ℚ (x : K) : ℝ)| := by
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  rw [← Algebra.coe_norm_int]
  have := Int.one_le_abs hn
  push_cast
  exact_mod_cast this
lemma abs_log_place_le (x : 𝓞 K) (hx0 : x ≠ 0) (R : ℝ) (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R)
    (w : InfinitePlace K) : |Real.log (w x)| ≤ finrank ℚ K * Real.log R := by
  classical
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hpos : ∀ w' : InfinitePlace K, 0 < w' (x : K) := fun w' => w'.pos_iff.2 hx0'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hle : ∀ w' : InfinitePlace K, Real.log (w' x) ≤ Real.log R := fun w' =>
    Real.log_le_log (hpos w') ((place_le_canNorm w' _).trans hx)
  have hn1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsum : 0 ≤ ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) := by
    have : ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) =
        Real.log (∏ w' : InfinitePlace K, w' (x : K) ^ mult w') := by
      rw [Real.log_prod (fun w' _ => pow_ne_zero _ (hpos w').ne')]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Real.log_pow]
    rw [this, prod_eq_abs_norm]
    exact Real.log_nonneg (by rw [Rat.cast_abs]; exact one_le_abs_norm x hx0)
  have h2 : ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log (w' x) ≤
      (finrank ℚ K : ℝ) * Real.log R := by
    calc _ ≤ ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log R :=
          sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
      _ ≤ ∑ w', (mult w' : ℝ) * Real.log R :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_mult_eq
  rw [← Finset.add_sum_erase _ _ (mem_univ w)] at hsum
  have hm1 : (1 : ℝ) ≤ mult w := one_le_mult
  rw [abs_le]; constructor
  · have hlow : -((finrank ℚ K : ℝ) * Real.log R) ≤ (mult w : ℝ) * Real.log (w x) := by linarith
    rcases le_or_gt 0 (Real.log (w x)) with h | h
    · have : 0 ≤ (finrank ℚ K : ℝ) * Real.log R := by positivity
      linarith
    · have : (mult w : ℝ) * Real.log (w x) ≤ Real.log (w x) := by nlinarith
      linarith
  · have := hle w
    nlinarith
lemma norm_logEmbedding_le (x y : 𝓞 K) (hx0 : x ≠ 0) (u : (𝓞 K)ˣ) (hy : y = x * u) (R : ℝ)
    (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R) (hyR : canNorm (y : K) ≤ R) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 4 * finrank ℚ K * Real.log R := by
  have hy0 : y ≠ 0 := by rw [hy]; exact mul_ne_zero hx0 u.ne_zero
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
  rw [logEmbedding_component, Real.norm_eq_abs, abs_mul]
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hlu : Real.log (w.val ((u : 𝓞 K) : K)) = Real.log (w.val y) - Real.log (w.val x) := by
    rw [hy]; push_cast
    rw [map_mul, Real.log_mul (w.val.pos_iff.2 hx0').ne' (w.val.pos_iff.2 hu0).ne']; ring
  rw [hlu]
  have h1 := abs_log_place_le x hx0 R hR hx w.val
  have h2 := abs_log_place_le y hy0 R hR hyR w.val
  have h3 : |Real.log (w.val y) - Real.log (w.val x)| ≤ 2 * (finrank ℚ K * Real.log R) := by
    calc _ ≤ |Real.log (w.val y)| + |Real.log (w.val x)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hm : |(mult w.val : ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; exact mult_le_two _
  calc |(mult w.val : ℝ)| * |Real.log (w.val y) - Real.log (w.val x)|
      ≤ 2 * (2 * (finrank ℚ K * Real.log R)) :=
        mul_le_mul hm h3 (abs_nonneg _) (by norm_num)
    _ = _ := by ring
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
lemma logEmbedding_mem_unitLattice (u : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul u) ∈ unitLattice K :=
  Submodule.mem_map_of_mem (f := (logEmbedding K).toIntLinearMap) Submodule.mem_top
noncomputable def unitExp (u : (𝓞 K)ˣ) : Fin (rank K) → ℤ :=
  (basisUnitLattice K).repr ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩
lemma unitExp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (𝓞 K)ˣ) (i : Fin (rank K)),
    |(unitExp u i : ℝ)| ≤ C * ‖logEmbedding K (Additive.ofMul u)‖ := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let L : Fin (rank K) → (logSpace K →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (B.coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun u i => ?_⟩
  have h1 : (unitExp u i : ℝ) = L i (logEmbedding K (Additive.ofMul u)) := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, unitExp]
    have := Module.Basis.ofZLatticeBasis_repr_apply ℝ (unitLattice K) (basisUnitLattice K)
      ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩ i
    rw [← this]
  rw [h1, ← Real.norm_eq_abs]
  calc _ ≤ ‖L i‖ * ‖logEmbedding K (Additive.ofMul u)‖ := (L i).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg _)
lemma unitExp_eq_imp (u u' : (𝓞 K)ˣ) (h : unitExp u = unitExp u') : u * u'⁻¹ ∈ torsion K := by
  have h1 : logEmbedding K (Additive.ofMul u) = logEmbedding K (Additive.ofMul u') := by
    have := congrArg Subtype.val ((basisUnitLattice K).repr.injective (Finsupp.ext
      (fun i => congrFun h i)))
    exact this
  rw [← logEmbedding_eq_zero_iff, ofMul_mul, map_add, ofMul_inv, map_neg, h1, add_neg_cancel]
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
theorem card_fibre_span_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (s : Finset (𝓞 K))
    (J : Ideal (𝓞 K)), J ≠ ⊥ → (∀ x ∈ s, canNorm (x : K) ≤ R) →
      ((s.filter fun x => Ideal.span {x} = J).card : ℝ) ≤
        Nat.card (torsion K) * (2 * C * Real.log R + 1) ^ rank K := by
  classical
  obtain ⟨C0, hC0, hb⟩ := unitExp_bound (K := K)
  refine ⟨4 * finrank ℚ K * C0, by positivity, fun R hR s J hJ hs => ?_⟩
  set F := s.filter fun x => Ideal.span {x} = J with hF
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hx0s, hx0J⟩ := Finset.mem_filter.1 hx0
  have hx00 : x0 ≠ 0 := by
    rintro rfl; apply hJ; rw [← hx0J]; simp
  have hassoc : ∀ x ∈ F, Associated x0 x := fun x hx => by
    rw [← Ideal.span_singleton_eq_span_singleton, hx0J, (Finset.mem_filter.1 hx).2]
  let u : 𝓞 K → (𝓞 K)ˣ := fun x =>
    if h : Associated x0 x then Classical.choose h else 1
  have hu : ∀ x ∈ F, x = x0 * u x := fun x hx => by
    simp only [u, dif_pos (hassoc x hx)]
    exact (Classical.choose_spec (hassoc x hx)).symm
  set M : ℤ := ⌊C0 * (4 * finrank ℚ K * Real.log R)⌋ with hM
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  let κ : 𝓞 K → (Fin (rank K) → ℤ) := fun x => unitExp (u x)
  have hκ : ∀ x ∈ F, κ x ∈ Fintype.piFinset fun _ => Finset.Icc (-M) M := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have hlog := norm_logEmbedding_le x0 x hx00 (u x) (hu x hx) R hR (hs x0 hx0s)
      (hs x (Finset.mem_filter.1 hx).1)
    have h1 : |(κ x i : ℝ)| ≤ C0 * (4 * finrank ℚ K * Real.log R) :=
      (hb (u x) i).trans (mul_le_mul_of_nonneg_left hlog hC0)
    rw [abs_le] at h1
    rw [Finset.mem_Icc]
    constructor
    · have : -(κ x i) ≤ M := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 h1.2
  have hfib : ∀ a ∈ F.image κ, (F.filter fun x => κ x = a).card ≤ Nat.card (torsion K) := by
    intro a _
    set G := F.filter fun x => κ x = a
    rcases G.eq_empty_or_nonempty with hGe | ⟨x1, hx1⟩
    · rw [hGe]; exact Nat.zero_le _
    haveI : Finite ((torsion K : Set (𝓞 K)ˣ)) := inferInstanceAs (Finite (torsion K))
    have hfin := Set.toFinite (torsion K : Set (𝓞 K)ˣ)
    calc G.card ≤ hfin.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x => u x * (u x1)⁻¹) ?_ ?_
          · intro x hx
            simp only [Set.Finite.coe_toFinset, SetLike.mem_coe]
            obtain ⟨_, hxa⟩ := Finset.mem_filter.1 hx
            obtain ⟨_, hx1a⟩ := Finset.mem_filter.1 hx1
            exact unitExp_eq_imp _ _ (hxa.trans hx1a.symm)
          · intro x hx x' hx' hxx'
            simp only at hxx'
            have : u x = u x' := mul_right_cancel hxx'
            have hxF := (Finset.mem_filter.1 hx).1
            have hx'F := (Finset.mem_filter.1 hx').1
            rw [hu x hxF, hu x' hx'F, this]
      _ = Nat.card (torsion K) := (Nat.card_eq_card_finite_toFinset hfin).symm
  have hcard : F.card ≤ Nat.card (torsion K) * (F.image κ).card :=
    Finset.card_le_mul_card_image F _ hfib
  have himg : (F.image κ).card ≤ (Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card :=
    Finset.card_le_card fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact hκ x hx
  have hbox : ((Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card : ℝ) ≤
      (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K := by
    rw [card_piFinset_Icc M hM0, Fintype.card_fin]
    apply pow_le_pow_left₀ (by positivity)
    have := Int.floor_le (C0 * (4 * finrank ℚ K * Real.log R))
    rw [← hM] at this
    nlinarith
  calc (F.card : ℝ) ≤ Nat.card (torsion K) * ((F.image κ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ Nat.card (torsion K) * (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K :=
        mul_le_mul_of_nonneg_left ((by exact_mod_cast himg : ((F.image κ).card : ℝ) ≤ _).trans hbox)
          (by positivity)
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
def IsPrimePowGen (I : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ ∃ m : ℕ, 2 ≤ m ∧ Ideal.span {x} = I * P ^ m
lemma two_le_absNorm_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    2 ≤ Ideal.absNorm P := by
  have hne0 : Ideal.absNorm P ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hne1 : Ideal.absNorm P ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hP.ne_top
  omega
theorem card_primePow_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ s : Finset (𝓞 K), (∀ x ∈ s, canNorm (x : K) ≤ R) →
      ((s.filter (IsPrimePowGen I)).card : ℝ) ≤
        C * R ^ ((finrank ℚ K : ℝ) / 2) * Real.log R ^ (rank K + 1) := by
  classical
  obtain ⟨C1, hC1, hfib⟩ := card_fibre_span_le (K := K)
  set n : ℕ := finrank ℚ K with hn
  refine ⟨2 * n * (2 * n + 2) * Nat.card (torsion K) * (2 * C1 + 2) ^ rank K, by positivity,
    fun R hR s hs => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogR2 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlogR : 0 ≤ Real.log R := by linarith
  set S := s.filter (IsPrimePowGen I) with hS
  set X : ℕ := ⌊R ^ n⌋₊ with hX
  let Pm : 𝓞 K → Ideal (𝓞 K) × ℕ := fun x =>
    if h : IsPrimePowGen I x then (Classical.choose h, Classical.choose (Classical.choose_spec h).2.2)
    else (⊥, 0)
  have hPm : ∀ x ∈ S, (Pm x).1.IsPrime ∧ (Pm x).1 ≠ ⊥ ∧ 2 ≤ (Pm x).2 ∧
      Ideal.span {x} = I * (Pm x).1 ^ (Pm x).2 := by
    intro x hx
    have h := (Finset.mem_filter.1 hx).2
    simp only [Pm, dif_pos h]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact ⟨h1, h2, Classical.choose_spec h3⟩
  have hnormx : ∀ x ∈ S, Ideal.absNorm (Ideal.span {x}) ≤ X := by
    intro x hx
    exact Nat.le_floor (absNorm_span_le x R ((hs x (Finset.mem_filter.1 hx).1)))
  have hpow : ∀ x ∈ S, Ideal.absNorm (Pm x).1 ^ (Pm x).2 ≤ X := by
    intro x hx
    obtain ⟨_, _, _, hspan⟩ := hPm x hx
    have := hnormx x hx
    rw [hspan, map_mul, map_pow] at this
    have hI1 : 1 ≤ Ideal.absNorm I := by
      have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      omega
    calc _ ≤ Ideal.absNorm I * Ideal.absNorm (Pm x).1 ^ (Pm x).2 := Nat.le_mul_of_pos_left _ hI1
      _ ≤ X := this
  have hP2 : ∀ x ∈ S, Ideal.absNorm (Pm x).1 ≤ Nat.sqrt X := by
    intro x hx
    obtain ⟨h1, h2, hm, _⟩ := hPm x hx
    rw [Nat.le_sqrt']
    calc Ideal.absNorm (Pm x).1 ^ 2 ≤ Ideal.absNorm (Pm x).1 ^ (Pm x).2 :=
          Nat.pow_le_pow_right (by have := two_le_absNorm_prime h1 h2; omega) hm
      _ ≤ X := hpow x hx
  have hmlog : ∀ x ∈ S, (Pm x).2 ≤ Nat.log 2 X := by
    intro x hx
    obtain ⟨h1, h2, _, _⟩ := hPm x hx
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ (Pm x).2 ≤ Ideal.absNorm (Pm x).1 ^ (Pm x).2 :=
          Nat.pow_le_pow_left (two_le_absNorm_prime h1 h2) _
      _ ≤ X := hpow x hx
  set T := S.image fun x => (Pm x).1 with hT
  have hTcard : T.card ≤ n * (Nat.sqrt X + 1) := by
    apply card_primes_absNorm_le
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨h1, h2, _, _⟩ := hPm x hx
    exact ⟨h1, h2, hP2 x hx⟩
  have himg : (S.image fun x => Ideal.span {x}).card ≤ T.card * (Nat.log 2 X + 1) := by
    have h1 : (S.image fun x => Ideal.span {x}) ⊆
        (S.image Pm).image fun p => I * p.1 ^ p.2 := by
      intro J hJ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
      exact Finset.mem_image.2 ⟨Pm x, Finset.mem_image_of_mem _ hx, (hPm x hx).2.2.2.symm⟩
    have h2 : S.image Pm ⊆ T ×ˢ Finset.range (Nat.log 2 X + 1) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx,
        Finset.mem_range.2 (Nat.lt_succ_of_le (hmlog x hx))⟩
    calc _ ≤ ((S.image Pm).image fun p => I * p.1 ^ p.2).card := Finset.card_le_card h1
      _ ≤ (S.image Pm).card := Finset.card_image_le
      _ ≤ (T ×ˢ Finset.range (Nat.log 2 X + 1)).card := Finset.card_le_card h2
      _ = _ := by rw [Finset.card_product, Finset.card_range]
  have hfibS : ∀ J ∈ S.image (fun x => Ideal.span {x}),
      ((S.filter fun x => Ideal.span {x} = J).card : ℝ) ≤
        Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K := by
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
    have hJ0 : Ideal.span {x} ≠ ⊥ := by
      obtain ⟨_, h2, _, hspan⟩ := hPm x hx
      rw [hspan]
      exact mul_ne_zero hI (pow_ne_zero _ h2)
    exact hfib R hR1 S _ hJ0 fun y hy => hs y (Finset.mem_filter.1 hy).1
  have hSsum : (S.card : ℝ) ≤ (S.image fun x => Ideal.span {x}).card *
      (Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K) := by
    rw [Finset.card_eq_sum_card_image (fun x => Ideal.span {x}) S]
    push_cast
    calc _ ≤ ∑ J ∈ S.image (fun x => Ideal.span {x}),
          (Nat.card (torsion K) * (2 * C1 * Real.log R + 1) ^ rank K : ℝ) :=
          Finset.sum_le_sum fun J hJ => by
            have := hfibS J hJ
            simpa [Finset.filter_filter] using this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hXR : (X : ℝ) ≤ R ^ n := Nat.floor_le (by positivity)
  have hRn : (1 : ℝ) ≤ R ^ ((n : ℝ) / 2) := Real.one_le_rpow hR1 (by positivity)
  have hsqrt : (Nat.sqrt X : ℝ) ≤ R ^ ((n : ℝ) / 2) := by
    have h1 : ((Nat.sqrt X : ℕ) : ℝ) ^ 2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
    have h2 : (R ^ ((n : ℝ) / 2)) ^ 2 = R ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    nlinarith [sq_nonneg ((Nat.sqrt X : ℝ) - R ^ ((n : ℝ) / 2)), Real.rpow_nonneg (by linarith : (0:ℝ) ≤ R) ((n : ℝ) / 2)]
  have hlogX : (Nat.log 2 X : ℝ) ≤ 2 * n * Real.log R := by
    rcases Nat.eq_zero_or_pos X with hX0 | hX0
    · rw [hX0]; simp; positivity
    have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0.ne'
    have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ n * Real.log R := by
      have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 X) ≤ Real.log (R ^ n) :=
        Real.log_le_log (by positivity) ((by exact_mod_cast h1 : ((2 : ℝ) ^ Nat.log 2 X) ≤ X).trans hXR)
      rwa [Real.log_pow, Real.log_pow] at h3
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Module.finrank_pos
  have hA : (T.card : ℝ) ≤ 2 * n * R ^ ((n : ℝ) / 2) := by
    have : (T.card : ℝ) ≤ n * ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hTcard
    nlinarith
  have hB : ((Nat.log 2 X : ℝ) + 1) ≤ (2 * n + 2) * Real.log R := by nlinarith
  have hCf : (2 * C1 * Real.log R + 1) ^ rank K ≤ ((2 * C1 + 2) * Real.log R) ^ rank K :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hImg : ((S.image fun x => Ideal.span {x}).card : ℝ) ≤
      2 * n * R ^ ((n : ℝ) / 2) * ((2 * n + 2) * Real.log R) := by
    have : ((S.image fun x => Ideal.span {x}).card : ℝ) ≤ T.card * ((Nat.log 2 X : ℝ) + 1) := by
      exact_mod_cast himg
    refine this.trans (mul_le_mul hA hB (by positivity) (by positivity))
  calc (S.card : ℝ) ≤ _ := hSsum
    _ ≤ (2 * n * R ^ ((n : ℝ) / 2) * ((2 * n + 2) * Real.log R)) *
        (Nat.card (torsion K) * ((2 * C1 + 2) * Real.log R) ^ rank K) :=
        mul_le_mul hImg (mul_le_mul_of_nonneg_left hCf (by positivity)) (by positivity)
          (by positivity)
    _ = (2 * n * (2 * n + 2) * Nat.card (torsion K) * (2 * C1 + 2) ^ rank K) *
          R ^ ((n : ℝ) / 2) * Real.log R ^ (rank K + 1) := by rw [mul_pow, pow_succ]; ring
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Units ===
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section FiniteRing
variable {R : Type*} [CommRing R] [Finite R]
lemma card_quot_maximal_ge (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : p ≤ Nat.card (R ⧸ m) := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have h0 : ((p : ℕ) : R ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m), hpR, map_zero]
  haveI : CharP (R ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (R ⧸ m) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have hinj : Function.Injective (ZMod.castHom (dvd_refl p) (R ⧸ m)) :=
    (ZMod.castHom _ _).injective
  calc p = Nat.card (ZMod p) := (Nat.card_zmod p).symm
    _ ≤ _ := Nat.card_le_card_of_injective _ hinj
lemma card_maximal_mul_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (m : Ideal R)
    [m.IsMaximal] : Nat.card m * p ≤ Nat.card R := by
  rw [Submodule.card_eq_card_quotient_mul_card m]
  exact Nat.mul_le_mul_left _ (card_quot_maximal_ge p hp hpR m)
noncomputable def maxIdeals (R : Type*) [CommRing R] [Finite R] : Finset (Ideal R) :=
  (Set.toFinite {m : Ideal R | m.IsMaximal}).toFinset
lemma mem_maxIdeals {m : Ideal R} : m ∈ maxIdeals R ↔ m.IsMaximal := by
  simp [maxIdeals]
lemma pow_card_maxIdeals_le (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) :
    p ^ (maxIdeals R).card ≤ Nat.card R := by
  set T := maxIdeals R
  let f : T → Ideal R := fun m => (m : Ideal R)
  have hmax : ∀ m : T, (f m).IsMaximal := fun m => mem_maxIdeals.1 m.2
  have hcop : Pairwise fun m m' => IsCoprime (f m) (f m') := by
    intro m m' hne
    haveI := hmax m; haveI := hmax m'
    exact Ideal.isCoprime_of_isMaximal (fun h => hne (Subtype.ext h))
  have e := Ideal.quotientInfRingEquivPiQuotient f hcop
  have h1 : Nat.card (R ⧸ ⨅ i, f i) ≤ Nat.card R :=
    Nat.card_le_card_of_surjective _ Ideal.Quotient.mk_surjective
  have h2 : Nat.card (R ⧸ ⨅ i, f i) = ∏ m : T, Nat.card (R ⧸ f m) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  have h3 : p ^ T.card ≤ ∏ m : T, Nat.card (R ⧸ f m) := by
    calc p ^ T.card = ∏ _m : T, p := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ ≤ _ := Finset.prod_le_prod' fun m _ => by
          haveI := hmax m; exact card_quot_maximal_ge p hp hpR (f m)
  omega
lemma card_nonunits_le [DecidableEq R] [Fintype R] (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0)
    (n : ℕ) (hR : Nat.card R ≤ p ^ n) :
    (univ.filter fun x : R => ¬ IsUnit x).card ≤ n * p ^ (n - 1) := by
  classical
  set T := maxIdeals R
  have hsub : (univ.filter fun x : R => ¬ IsUnit x) ⊆
      T.biUnion fun m => univ.filter fun x => x ∈ m := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hx'
    exact Finset.mem_biUnion.2 ⟨m, mem_maxIdeals.2 hm, Finset.mem_filter.2 ⟨mem_univ _, hxm⟩⟩
  have hT : T.card ≤ n := by
    have := (pow_card_maxIdeals_le p hp hpR).trans hR
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  have hm : ∀ m ∈ T, (univ.filter fun x : R => x ∈ m).card ≤ p ^ (n - 1) := by
    intro m hmT
    haveI := mem_maxIdeals.1 hmT
    have hc : (univ.filter fun x : R => x ∈ m).card = Nat.card m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc]
    have h := (card_maximal_mul_le p hp hpR m).trans hR
    rcases n with _ | n
    · -- `|R| ≤ 1`: `m` contains `0`, so `p ≤ 1`, impossible
      rw [pow_zero] at h
      rw [Nat.zero_sub, pow_zero]
      nlinarith [hp.two_le]
    · rw [pow_succ] at h
      simpa using Nat.le_of_mul_le_mul_right h hp.pos
  calc _ ≤ (T.biUnion fun m => univ.filter fun x : R => x ∈ m).card := card_le_card hsub
    _ ≤ ∑ m ∈ T, (univ.filter fun x : R => x ∈ m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ T, p ^ (n - 1) := sum_le_sum hm
    _ = T.card * p ^ (n - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hT
end FiniteRing
section Grid
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def gridElt (b : Basis ι ℤ (𝓞 K)) (r : ι → ℕ) : 𝓞 K := ∑ i, ((r i : ℤ)) • b i
lemma mem_span_p_iff_dvd_repr (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (x : 𝓞 K) :
    x ∈ Ideal.span {((p : ℤ) : 𝓞 K)} → ∀ i, (p : ℤ) ∣ b.repr x i := by
  intro hx i
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  refine ⟨b.repr y i, ?_⟩
  have : y * ((p : ℤ) : 𝓞 K) = (p : ℤ) • y := by rw [zsmul_eq_mul, mul_comm]
  rw [this, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
lemma gridElt_injective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) {r s : ι → ℕ} (hr : r ∈ grid ι p)
    (hs : s ∈ grid ι p)
    (h : Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b s)) : r = s := by
  rw [Ideal.Quotient.eq] at h
  have hd := mem_span_p_iff_dvd_repr b p _ h
  funext i
  have hri := Finset.mem_range.1 (Fintype.mem_piFinset.1 hr i)
  have hsi := Finset.mem_range.1 (Fintype.mem_piFinset.1 hs i)
  have hrep : b.repr (gridElt b r - gridElt b s) i = (r i : ℤ) - s i := by
    rw [map_sub, Finsupp.sub_apply, gridElt, gridElt, b.repr_sum_self, b.repr_sum_self]
  have h1 := hd i
  rw [hrep] at h1
  have h3 : |(r i : ℤ) - s i| < p := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h3
  omega
lemma gridElt_surjective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) (y : 𝓞 K) :
    ∃ r ∈ grid ι p, Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r) =
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) y := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  obtain ⟨c, rfl⟩ : ∃ c : ι → ℤ, y = ∑ i, c i • b i := ⟨_, (b.sum_repr y).symm⟩
  refine ⟨fun i => (c i % (p : ℤ)).toNat, ?_, ?_⟩
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h2 := Int.emod_lt_of_pos (c i) hp'
    omega
  · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨∑ i, (-(c i / (p : ℤ))) • b i, ?_⟩
    rw [gridElt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := Int.emod_nonneg (c i) hp'.ne'
    have h3 : ((c i % (p : ℤ)).toNat : ℤ) = c i % (p : ℤ) := Int.toNat_of_nonneg h1
    rw [h3, ← sub_smul, mul_smul_comm, ← zsmul_eq_mul, smul_smul]
    congr 1
    have := Int.emod_def (c i) p
    push_cast
    linarith
open Classical in
theorem card_nonunit_grid_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  set P : Ideal (𝓞 K) := Ideal.span {((p : ℤ) : 𝓞 K)}
  set g : (ι → ℕ) → 𝓞 K ⧸ P := fun r => Ideal.Quotient.mk P (gridElt b r)
  haveI : Finite (𝓞 K ⧸ P) := by
    refine Finite.of_surjective (fun r : grid ι p => g r) ?_
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
    exact ⟨⟨r, hr⟩, h⟩
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hpR : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    have : ((p : ℕ) : 𝓞 K ⧸ P) = Ideal.Quotient.mk P ((p : ℤ) : 𝓞 K) := by simp
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hcard : Nat.card (𝓞 K ⧸ P) ≤ p ^ Fintype.card ι := by
    have hs : Function.Surjective (fun r : grid ι p => g r) := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp.pos x
      exact ⟨⟨r, hr⟩, h⟩
    calc Nat.card (𝓞 K ⧸ P) ≤ Nat.card (grid ι p) := Nat.card_le_card_of_surjective _ hs
      _ = p ^ Fintype.card ι := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
          simp [grid, Fintype.card_piFinset]
  have hnu := card_nonunits_le p hp hpR (Fintype.card ι) hcard
  have key : ((grid ι p).filter fun r => ¬ IsUnit (g r)).card ≤
      (univ.filter fun x : 𝓞 K ⧸ P => ¬ IsUnit x).card := by
    apply Finset.card_le_card_of_injOn g
    · intro r hr
      exact Finset.mem_filter.2 ⟨mem_univ _, (Finset.mem_filter.1 hr).2⟩
    · intro r hr s hs h
      exact gridElt_injective b p (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hs).1 h
  convert key.trans hnu
  all_goals rfl
end Grid
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Mertens ===
section
namespace ManinKP.PrimeAP3
open Finset Real
lemma card_primes_block_le (k : ℕ) :
    (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) * (k * Real.log 2) ≤
      4 * Real.log 2 * 2 ^ k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have h1 : (B.card : ℝ) * (k * Real.log 2) ≤ ∑ p ∈ B, Real.log p := by
    calc (B.card : ℝ) * (k * Real.log 2) = ∑ p ∈ B, ((k : ℝ) * Real.log 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.log p := sum_le_sum fun p hp => by
          have hp' := (mem_filter.1 hp).1
          rw [mem_Ico] at hp'
          have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
          calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
            _ ≤ Real.log p := Real.log_le_log (by positivity) this
  have h2 : ∑ p ∈ B, Real.log p ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      rw [mem_Ico] at hp1
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hp2.pos, hp1.2.le⟩, hp2⟩
    · intro p hp _
      apply Real.log_nonneg
      have := (mem_filter.1 hp).2.two_le
      exact_mod_cast (by omega : 1 ≤ p)
  have h3 := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := by rw [h4]; push_cast; rw [pow_succ]; ring
lemma sum_inv_primes_block_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 / k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have hc := card_primes_block_le k
  rw [← hB] at hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hcard : (B.card : ℝ) * k ≤ 4 * 2 ^ k := by
    have h' : ((B.card : ℝ) * k) * Real.log 2 ≤ (4 * 2 ^ k) * Real.log 2 := by
      have := hc; ring_nf at this ⊢; linarith
    exact le_of_mul_le_mul_right h' hl
  calc ∑ p ∈ B, (1 / (p : ℝ)) ≤ ∑ p ∈ B, (1 / (2 : ℝ) ^ k) := sum_le_sum fun p hp => by
        have hp' := (mem_filter.1 hp).1
        rw [mem_Ico] at hp'
        have : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp'.1
        exact one_div_le_one_div_of_le h2k this
    _ = B.card / 2 ^ k := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
        rw [div_le_div_iff₀ h2k hkpos]
        linarith
theorem sum_inv_primes_lt_two_pow (K : ℕ) :
    ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 * (1 + Real.log K) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.log 2) (t := Finset.Ico 1 K)]
  · calc _ ≤ ∑ k ∈ Ico 1 K, (4 / k : ℝ) := sum_le_sum fun k hk => by
          have hk1 := (mem_Ico.1 hk).1
          refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
            (sum_inv_primes_block_le k hk1)
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          obtain ⟨_, hp4⟩ := mem_filter.1 hp1
          refine mem_filter.2 ⟨mem_Ico.2 ⟨?_, ?_⟩, hp4⟩
          · rw [← hp2]; exact Nat.pow_log_le_self 2 hp4.ne_zero
          · rw [← hp2]; exact Nat.lt_pow_succ_log_self (by norm_num) p
      _ ≤ ∑ k ∈ Icc 1 K, (4 / k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rw [mem_Ico] at hk; rw [mem_Icc]; omega) (fun _ _ _ => by positivity)
      _ = 4 * (harmonic K : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring
      _ ≤ 4 * (1 + Real.log K) := by
          have := harmonic_le_one_add_log K
          linarith
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    rw [mem_range] at hp1
    refine mem_Ico.2 ⟨Nat.log_pos (by norm_num) hp2.two_le, ?_⟩
    exact Nat.log_lt_of_lt_pow hp2.ne_zero hp1
lemma inv_one_sub_le_exp (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1 : 0 < 1 - t := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -(2 * t) ≤ 1 - (1 - t)⁻¹ := by
    rw [show 1 - (1 - t)⁻¹ = -(t / (1 - t)) by field_simp; ring]
    rw [neg_le_neg_iff, div_le_iff₀ h1]
    nlinarith
  have h3 : Real.exp (-(2 * t)) ≤ 1 - t := by
    rw [← Real.exp_log h1]; exact Real.exp_le_exp.2 (h2.trans hl)
  rw [Real.exp_neg] at h3
  rw [inv_le_comm₀ h1 (Real.exp_pos _)]
  exact h3
theorem prod_inv_one_sub_le (K : ℕ) :
    ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (8 * (1 + Real.log K)) := by
  calc _ ≤ ∏ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, Real.exp (2 * (1 / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          have : 0 < 1 - 1 / (p : ℝ) := by linarith
          positivity
        · intro p hp
          have := (mem_filter.1 hp).2.two_le
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
          exact inv_one_sub_le_exp _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
    _ = Real.exp (2 * ∑ p ∈ (Finset.range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ))) := by
        rw [← Real.exp_sum, mul_sum]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := sum_inv_primes_lt_two_pow K
        linarith
lemma sum_powerset_trunc {α : Type*} (T : Finset α) (L : ℕ) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) =
      ∑ m ∈ range (T.card + 1), (T.card.choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) := by
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ L then (-1 : ℤ) ^ m else 0)]
  refine sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul]
theorem bonferroni_odd {α : Type*} (T : Finset α) (L : ℕ) (hL : Odd L) :
    (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) ≤
      if T.card = 0 then 1 else 0 := by
  rw [sum_powerset_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
  rw [if_neg (by omega), hs]
  rcases le_or_gt (s + 1) L with hLs | hLs
  · -- full alternating sum vanishes
    have : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) =
        ∑ m ∈ range (s + 1 + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [if_pos (by omega)]; ring
    rw [this, Int.alternating_sum_range_choose_of_ne (by omega)]
  · -- truncated sum: `(−1)^L C(s, L) ≤ 0`
    have hsplit : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) *
        (if m ≤ L then (-1 : ℤ) ^ m else 0) = ∑ m ∈ range (L + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      have hsub : range (L + 1) ⊆ range (s + 1 + 1) := range_subset_range.2 (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [if_pos (by omega)]; ring
      · intro m _ hm
        rw [mem_range] at hm
        rw [if_neg (by omega), mul_zero]
    rw [hsplit, Int.alternating_sum_range_choose_eq_choose]
    obtain ⟨j, rfl⟩ := hL
    rw [pow_succ, pow_mul]
    norm_num
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3CramerConst ===
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma card_units_eq_filter (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    [DecidablePred (IsUnit : R → Prop)] :
    Nat.card Rˣ = (univ.filter fun x : R => IsUnit x).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective (univ : Finset Rˣ) Units.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu⟩⟩
lemma gridElt_bijective (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Function.Bijective (fun r : grid ι p =>
      Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)) := by
  constructor
  · intro r s h
    exact Subtype.ext (gridElt_injective b p r.2 s.2 h)
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr, h⟩ := gridElt_surjective b p hp x
    exact ⟨⟨r, hr⟩, h⟩
lemma card_quot_span_nat (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    Nat.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (gridElt_bijective b p hp)),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [grid, Fintype.card_piFinset]
theorem phiK_span_prime_ge (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    p ^ Fintype.card ι ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) +
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  classical
  have hbij := gridElt_bijective b p hp.pos (K := K)
  letI : Fintype (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) := Fintype.ofBijective _ hbij
  have hcard : Fintype.card (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) = p ^ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card]; exact card_quot_span_nat b p hp.pos
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}))) (fun x => IsUnit x)
  rw [Finset.card_univ, hcard] at hsplit
  have hunits : phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) = (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => IsUnit x).card := by
    unfold phiK; exact card_units_eq_filter _
  have hnon : (univ.filter fun x : 𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)} => ¬ IsUnit x).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
    have hgrid : ((grid ι p).filter fun r => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r))).card ≤
        Fintype.card ι * p ^ (Fintype.card ι - 1) := by
      convert card_nonunit_grid_le b p hp
    refine le_trans ?_ hgrid
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le
      (f := fun r => Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (gridElt b r)))
    intro x hx
    obtain ⟨⟨r, hr⟩, rfl⟩ := hbij.2 x
    refine Finset.mem_image.2 ⟨r, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨hr, by simpa using hx⟩
  omega
theorem phiK_span_mul (a c : ℕ) (h : Nat.Coprime a c) :
    phiK (Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)}) =
      phiK (Ideal.span {((a : ℤ) : 𝓞 K)}) * phiK (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
  have hcop : IsCoprime (Ideal.span {((a : ℤ) : 𝓞 K)}) (Ideal.span {((c : ℤ) : 𝓞 K)}) := by
    rw [Ideal.isCoprime_span_singleton_iff]
    have hz : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 h
    simpa using hz.map (Int.castRingHom (𝓞 K))
  have hmul : Ideal.span {(((a * c : ℕ) : ℤ) : 𝓞 K)} =
      Ideal.span {((a : ℤ) : 𝓞 K)} * Ideal.span {((c : ℤ) : 𝓞 K)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; push_cast; rfl
  unfold phiK
  rw [hmul, Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hcop).toMulEquiv)
    |>.toEquiv), Nat.card_congr (MulEquiv.prodUnits.toEquiv), Nat.card_prod]
lemma phiK_span_one : phiK (Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)}) = 1 := by
  unfold phiK
  have h : Ideal.span {(((1 : ℕ) : ℤ) : 𝓞 K)} = ⊤ := by simp
  rw [h]
  haveI : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact Nat.card_unique
theorem phiK_span_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)}) =
      ∏ p ∈ S, phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  induction S using Finset.induction with
  | empty => simpa using phiK_span_one (K := K)
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hS q (Finset.mem_insert_self _ _))
        (hS p (Finset.mem_insert_of_mem hp))).2 (fun h => hq (h ▸ hp))
    rw [phiK_span_mul q _ hcop, ih fun p hp => hS p (Finset.mem_insert_of_mem hp)]
lemma phiK_span_pos (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : 0 < p) :
    0 < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
  unfold phiK
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)}) :=
    Finite.of_surjective _ (gridElt_bijective b p hp).2
  haveI : Finite (𝓞 K ⧸ Ideal.span {((p : ℤ) : 𝓞 K)})ˣ := Finite.of_injective _ Units.val_injective
  exact Nat.card_pos
lemma pow_div_phiK_prime_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((p : ℝ) ^ Fintype.card ι / phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) ≤
      if 2 * Fintype.card ι ≤ p then Real.exp (2 * (Fintype.card ι / (p : ℝ)))
      else (p : ℝ) ^ Fintype.card ι) := by
  set n := Fintype.card ι
  have hφ := phiK_span_pos b p hp.pos (K := K)
  have hφr : (0 : ℝ) < phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h2n
  · have hge := phiK_span_prime_ge b p hp (K := K)
    have hge' : (p : ℝ) ^ n * (1 - n / (p : ℝ)) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn]; simp; exact_mod_cast hφ
      have : ((p ^ n : ℕ) : ℝ) ≤ (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) + n * (p : ℝ) ^ (n - 1) := by
        exact_mod_cast hge
      have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have : (p : ℝ) ^ n * (1 - n / (p : ℝ)) = (p : ℝ) ^ n - n * (p : ℝ) ^ (n - 1) := by
        rw [mul_sub, mul_one, hpow]; field_simp
      push_cast at *
      linarith
    have ht : (n : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hpr]
      have : (2 * n : ℝ) ≤ p := by exact_mod_cast h2n
      linarith
    have ht0 : (0 : ℝ) ≤ n / p := by positivity
    have h1 : 0 < 1 - (n : ℝ) / p := by linarith
    calc (p : ℝ) ^ n / phiK (Ideal.span {((p : ℤ) : 𝓞 K)})
        ≤ (p : ℝ) ^ n / ((p : ℝ) ^ n * (1 - n / (p : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hge'
      _ = (1 - n / (p : ℝ))⁻¹ := by field_simp
      _ ≤ _ := inv_one_sub_le_exp _ ht0 ht
  · rw [div_le_iff₀ hφr]
    have : (1 : ℝ) ≤ phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) := by exact_mod_cast hφ
    nlinarith [pow_pos hpr n]
theorem pow_div_phiK_prod_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀) :
    (((∏ p ∈ S, p : ℕ) : ℝ) ^ Fintype.card ι /
        phiK (Ideal.span {(((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 K)})) ≤
      ((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))) := by
  classical
  set n := Fintype.card ι
  rw [phiK_span_prod S fun p hp => (hS p hp).1]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hloc : ∀ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) ≤
      if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n := by
    intro p hp
    have h := pow_div_phiK_prime_le b p (hS p hp).1 (K := K)
    split_ifs at h ⊢ with h2
    · exact h
    · refine h.trans (pow_le_pow_left₀ (by positivity) ?_ n)
      have : (p : ℝ) < 2 * n := by exact_mod_cast (not_le.1 h2)
      linarith
  have hnn : ∀ p ∈ S, 0 ≤ (p : ℝ) ^ n / (phiK (Ideal.span {((p : ℤ) : 𝓞 K)}) : ℝ) :=
    fun p _ => by positivity
  simp only [Int.cast_natCast] at hloc hnn ⊢
  calc ∏ p ∈ S, (p : ℝ) ^ n / (phiK (Ideal.span {(p : 𝓞 K)}) : ℝ)
      ≤ ∏ p ∈ S, (if 2 * n ≤ p then Real.exp (2 * (n / (p : ℝ))) else (2 * n : ℝ) ^ n) :=
        Finset.prod_le_prod hnn hloc
    _ = (∏ p ∈ S.filter (fun p => 2 * n ≤ p), Real.exp (2 * (n / (p : ℝ)))) *
          ∏ p ∈ S.filter (fun p => ¬ 2 * n ≤ p), (2 * n : ℝ) ^ n := Finset.prod_ite _ _
    _ ≤ Real.exp (n * (8 * (1 + Real.log K₀))) * ((2 * n : ℝ) ^ n) ^ (2 * n) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · rw [← Real.exp_sum]
          apply Real.exp_le_exp.2
          have hsum := sum_inv_primes_lt_two_pow K₀
          have hsub : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) ≤
              ∑ p ∈ (Finset.range (2 ^ K₀)).filter Nat.Prime, (1 / (p : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              have hp' := (Finset.mem_filter.1 hp).1
              exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hS p hp').2, (hS p hp').1⟩
            · intro _ _ _; positivity
          have e : ∑ p ∈ S.filter (fun p => 2 * n ≤ p), 2 * ((n : ℝ) / p) =
              2 * n * ∑ p ∈ S.filter (fun p => 2 * n ≤ p), (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [e]
          have hn0 : (0 : ℝ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (hsub.trans hsum) hn0]
        · rw [Finset.prod_const]
          apply pow_le_pow_right₀
          · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            exact one_le_pow₀ (by linarith)
          · have : (S.filter (fun p => ¬ 2 * n ≤ p)) ⊆ Finset.range (2 * n) := by
              intro p hp
              exact Finset.mem_range.2 (not_le.1 (Finset.mem_filter.1 hp).2)
            exact (Finset.card_le_card this).trans (by rw [Finset.card_range])
    _ = _ := by ring
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3CramerBounds ===
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma primorialLt_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos
lemma phiK_span_nat_le (b : Basis ι ℤ (𝓞 K)) (m : ℕ) (hm : 0 < m) :
    phiK (Ideal.span {((m : ℤ) : 𝓞 K)}) ≤ m ^ Fintype.card ι := by
  rw [← card_quot_span_nat b m hm]
  haveI hfin : Finite (𝓞 K ⧸ Ideal.span {((m : ℤ) : 𝓞 K)}) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_quot_span_nat b m hm]; positivity
  unfold phiK
  exact Nat.card_le_card_of_injective _ Units.val_injective
lemma finrank_eq_card (b : Basis ι ℤ (𝓞 K)) : finrank ℚ K = Fintype.card ι := by
  rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b]
lemma cramerA_nonneg (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ cramerA Q a x := by
  unfold cramerA
  split_ifs
  · have := dedekindZeta_residue_pos K
    positivity
  · exact le_rfl
theorem res_inv_le_cramerA (b : Basis ι ℤ (𝓞 K)) (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K)
    (hx : Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a) :
    (dedekindZeta_residue K)⁻¹ ≤ cramerA Q a x := by
  unfold cramerA
  rw [if_pos hx]
  have hres := dedekindZeta_residue_pos K
  have hP := primorialLt_pos Q
  have hphi := phiK_span_nat_le b (primorialLt Q) hP (K := K)
  simp only [Int.cast_natCast] at hphi
  have hphipos : 0 < phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) := by
    have := phiK_span_pos b (primorialLt Q) hP (K := K)
    simpa only [Int.cast_natCast] using this
  rw [finrank_eq_card b]
  have h1 : (1 : ℝ) ≤ (primorialLt Q : ℝ) ^ Fintype.card ι /
      (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ) := by
    rw [one_le_div (by exact_mod_cast hphipos)]
    exact_mod_cast hphi
  have h0 : 0 ≤ (dedekindZeta_residue K)⁻¹ := inv_nonneg.2 hres.le
  exact le_mul_of_one_le_right h0 h1
theorem cramerA_le (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ) (Q : ℝ)
    (hQ : Q ≤ 2 ^ K₀) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  have hC : 0 ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by positivity
  unfold cramerA
  split_ifs with hx
  · rw [finrank_eq_card b]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hres.le)
    set S := (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q) with hS
    have hprim : primorialLt Q = ∏ p ∈ S, p := rfl
    have hSb : ∀ p ∈ S, p.Prime ∧ p < 2 ^ K₀ := by
      intro p hp
      obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine ⟨hp1, ?_⟩
      have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hp2 hQ
      exact_mod_cast this
    have h := pow_div_phiK_prod_le b hn K₀ S hSb (K := K)
    rw [← hprim] at h
    simpa only [Int.cast_natCast] using h
  · exact hC
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3T4Glue ===
section
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Pointwise
variable {K : Type*} [Field K] [NumberField K]
lemma one_le_absNorm_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  omega
lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK
  split_ifs with h
  · exact Real.log_natCast_nonneg _
  · exact le_rfl
lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA
  split_ifs with h
  · exact vonMangoldtK_nonneg _
  · exact le_rfl
lemma vonMangoldtA_spec {a : Ideal (𝓞 K)} {x : 𝓞 K} (h : vonMangoldtA a x ≠ 0) :
    ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ Ideal.span {x} = a * p ^ m ∧
      vonMangoldtA a x = Real.log (Ideal.absNorm p) := by
  unfold vonMangoldtA at h ⊢
  split_ifs at h ⊢ with hJ
  · unfold vonMangoldtK at h ⊢
    split_ifs at h ⊢ with hp
    · obtain ⟨h1, h2, m, hm, hJm⟩ := hp.choose_spec
      exact ⟨hp.choose, h1, h2, m, hm, by rw [← hJm]; exact hJ.choose_spec, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h
theorem primeWeight_pos_of_vonMangoldtA {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K}
    (h : vonMangoldtA a x ≠ 0) (hpp : ¬ IsPrimePowGen a x) : 0 < primeWeight a x := by
  obtain ⟨p, hp, hp0, m, hm, hspan, -⟩ := vonMangoldtA_spec h
  have hm1 : m = 1 := by
    by_contra hne
    exact hpp ⟨p, hp, hp0, m, by omega, hspan⟩
  subst hm1
  rw [pow_one] at hspan
  unfold primeWeight
  rw [if_pos ⟨p, hp, hp0, hspan⟩, hspan, map_mul]
  have hN : (1 : ℝ) ≤ Ideal.absNorm a := by exact_mod_cast one_le_absNorm_of_ne_bot ha
  have hP : (2 : ℝ) ≤ Ideal.absNorm p := by exact_mod_cast two_le_absNorm_prime hp hp0
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact Real.log_pos (by linarith)
theorem vonMangoldtA_le_log_norm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  by_cases h : vonMangoldtA a x = 0
  · rw [h]; exact Real.log_natCast_nonneg _
  obtain ⟨p, hp, hp0, m, hm, hspan, heq⟩ := vonMangoldtA_spec h
  rw [heq, hspan, map_mul, map_pow]
  have h1 : 1 ≤ Ideal.absNorm a := one_le_absNorm_of_ne_bot ha
  have h2 : 1 ≤ Ideal.absNorm p := one_le_absNorm_of_ne_bot hp0
  apply Real.log_le_log (by exact_mod_cast h2)
  have : Ideal.absNorm p ≤ Ideal.absNorm a * Ideal.absNorm p ^ m := by
    calc Ideal.absNorm p = 1 * Ideal.absNorm p ^ 1 := by ring
      _ ≤ Ideal.absNorm a * Ideal.absNorm p ^ m :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right h2 hm)
  exact_mod_cast this
end Pointwise
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Coords
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) : 𝓞 K := b.equivFun.symm w
lemma repr_el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (i : ι) : b.repr (el b w) i = w i := by
  unfold el
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
lemma el_injective (b : Basis ι ℤ (𝓞 K)) : Function.Injective (el b) :=
  b.equivFun.symm.injective
lemma el_add_two (b : Basis ι ℤ (𝓞 K)) (w₁ w₂ : ι → ℤ) :
    el b (w₁ + (2 : ℤ) • w₂) = el b w₁ + 2 * el b w₂ := by
  unfold el
  rw [map_add, map_zsmul, zsmul_eq_mul]
  push_cast; ring
lemma canNorm_el_le (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (R : ℝ) (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    canNorm ((el b w : 𝓞 K) : K) ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R := by
  rw [canNorm_eq_norm]
  have he : ((el b w : 𝓞 K) : K) = ∑ i, (w i : K) * ((b i : 𝓞 K) : K) := by
    unfold el
    rw [Basis.equivFun_symm_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul] <;> (try push_cast) <;> (try ring)
  refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun σ => ?_
  rw [he, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
  have hσ : ‖σ ((b i : 𝓞 K) : K)‖ ≤ canNorm ((b i : 𝓞 K) : K) := by
    rw [canNorm_eq_norm]
    exact norm_le_pi_norm (canonicalEmbedding K ((b i : 𝓞 K) : K)) σ
  have := mul_le_mul hσ (hw i) (abs_nonneg _) (canNorm_nonneg _)
  linarith [mul_comm |(w i : ℝ)| ‖σ ((b i : 𝓞 K) : K)‖]
noncomputable def lowB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌈c i - r⌉
noncomputable def upB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌊c i + r⌋ + 1
noncomputable def ibox (c : ι → ℝ) (r : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (lowB c r i) (upB c r i)
lemma mem_ibox (c : ι → ℝ) (r : ℝ) (w : ι → ℤ) :
    w ∈ ibox c r ↔ ∀ i, |(w i : ℝ) - c i| ≤ r := by
  unfold ibox lowB upB
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [abs_le, Int.ceil_le, Int.lt_add_one_iff, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith
lemma card_ibox_le (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((ibox c r).card : ℝ) ≤ (2 * r + 1) ^ Fintype.card ι := by
  unfold ibox
  rw [Fintype.card_piFinset]
  push_cast
  have : ∀ i, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    intro i
    rw [Int.card_Ico]
    unfold lowB upB
    have h1 := Int.floor_le (c i + r)
    have h2 := Int.le_ceil (c i - r)
    rcases le_or_gt (⌊c i + r⌋ + 1 - ⌈c i - r⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
    · have e : (((⌊c i + r⌋ + 1 - ⌈c i - r⌉).toNat : ℕ) : ℝ) =
          (((⌊c i + r⌋ + 1 - ⌈c i - r⌉ : ℤ)) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h.le
      rw [e]; push_cast; linarith
  calc ∏ i : ι, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ)
      ≤ ∏ _i : ι, (2 * r + 1) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => this i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]
end Coords
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Fourier
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma lowB_le_upB (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (i : ι) : lowB c r i ≤ upB c r i := by
  unfold lowB upB
  have h1 := Int.ceil_lt_add_one (c i - r)
  have h2 := Int.lt_floor_add_one (c i + r)
  have : ((⌈c i - r⌉ : ℤ) : ℝ) < ((⌊c i + r⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 this
  omega
lemma boxIn_ibox (c : ι → ℝ) (r N : ℝ) (hr : 0 ≤ r) (hN : ∀ i, |c i| + r + 1 ≤ N) :
    BoxIn N (lowB c r) (upB c r) := by
  intro i
  have hc := abs_le.1 (le_refl |c i|)
  have hNi := hN i
  refine ⟨?_, lowB_le_upB c r hr i, ?_⟩
  · unfold lowB
    have := Int.le_ceil (c i - r)
    have := neg_abs_le (c i)
    linarith
  · unfold upB
    push_cast
    have := Int.floor_le (c i + r)
    have := le_abs_self (c i)
    linarith
lemma boxFinset_eq_map (b : Basis ι ℤ (𝓞 K)) (c : ι → ℝ) (r : ℝ) :
    boxFinset b (lowB c r) (upB c r) =
      (ibox c r).map b.equivFun.symm.toEquiv.toEmbedding := rfl
lemma FT_eq_kaiSum (b : Basis ι ℤ (𝓞 K)) (M : ℕ) (hM : 0 < M) (c : ι → ℝ) (r : ℝ)
    (P : 𝓞 K → Prop) [DecidablePred P] (G : 𝓞 K → ℝ) (k : ℤ) (ξ : ι → ℕ) :
    FT M (ibox c r) (fun w => if P (el b w) then G (el b w) else 0) k ξ =
      ∑ x ∈ (boxFinset b (lowB c r) (upB c r)).filter P,
        (G x : ℂ) * eC (∑ i, (k * ξ i / M : ℝ) * (b.repr x i : ℝ)) := by
  rw [boxFinset_eq_map, Finset.sum_filter, Finset.sum_map]
  unfold FT
  refine Finset.sum_congr rfl fun w _ => ?_
  have hel : (b.equivFun.symm.toEquiv.toEmbedding w : 𝓞 K) = el b w := rfl
  rw [hel]
  have hph : ((k : ℝ) * ph M ξ w) = ∑ i, (k * ξ i / M : ℝ) * (b.repr (el b w) i : ℝ) := by
    unfold ph
    simp only [repr_el]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  by_cases hP : P (el b w) <;> simp [hP]
lemma separated_of_odd (M : ℕ) (hModd : Odd M) (R : ℝ) (hMR : 4 * R < M)
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (hA : ∀ A ∈ ({A₁, A₂, A₃} : Set (Finset (ι → ℤ))),
      ∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) :
    Separated M A₁ A₂ A₃ ∧ SepMul M 1 A₁ ∧ SepMul M 2 A₂ ∧ SepMul M (-1) A₃ := by
  have hb : ∀ (d : ℤ), |(d : ℝ)| ≤ 4 * R → (M : ℤ) ∣ d → d = 0 := by
    intro d hd hdvd
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    have : (|d| : ℝ) < M := by push_cast; linarith
    exact_mod_cast this
  have h1 := hA A₁ (by simp)
  have h2 := hA A₂ (by simp)
  have h3 := hA A₃ (by simp)
  have hcop : IsCoprime (M : ℤ) 2 := by
    obtain ⟨t, ht⟩ := hModd
    exact ⟨1, -(t : ℤ), by rw [ht]; push_cast; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz hd
    funext i
    have := hb ((x + (2 : ℤ) • y - z) i) ?_ (hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h2 y hy i)
      have a3 := abs_le.1 (h3 z hz i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have := hb ((x - x') i) ?_ (by simpa using hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h1 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact hcop.dvd_of_dvd_mul_left this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h2 x hx i); have a2 := abs_le.1 (h2 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, dvd_neg] at this
      exact this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h3 x hx i); have a2 := abs_le.1 (h3 x' hx' i)
      rw [abs_le]; constructor <;> linarith
lemma l2_le (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (B : ℝ) (hB : ∀ w ∈ A, |f w| ≤ B) :
    l2 A f ≤ Real.sqrt A.card * B := by
  have hB0 : ∀ w ∈ A, 0 ≤ B := fun w hw => (abs_nonneg _).trans (hB w hw)
  rcases A.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp [l2]
  have hB0' := hB0 w0 hw0
  unfold l2
  rw [← Real.sqrt_sq hB0', ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ x ∈ A, f x ^ 2 ≤ ∑ _x ∈ A, B ^ 2 := Finset.sum_le_sum fun x hx => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
end Fourier
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Count
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma tcount_eq_double (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ = ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) := by
  unfold tcount
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_eq A₃ (x + (2 : ℤ) • y), if_pos (h x hx y hy)]
lemma tcount_le_bad (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) (B : ℝ) (hB : 0 ≤ B)
    (hf₁ : ∀ x ∈ A₁, 0 ≤ f₁ x ∧ f₁ x ≤ B) (hf₂ : ∀ x ∈ A₂, 0 ≤ f₂ x ∧ f₂ x ≤ B)
    (hf₃ : ∀ x ∈ A₃, 0 ≤ f₃ x ∧ f₃ x ≤ B)
    (P₁ P₂ P₃ : (ι → ℤ) → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hbad : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≠ 0 →
      P₁ x ∨ P₂ y ∨ P₃ (x + (2 : ℤ) • y)) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ ≤
      B ^ 3 * (((A₁.filter P₁).card * A₂.card + A₁.card * (A₂.filter P₂).card +
        (A₃.filter P₃).card * A₂.card : ℕ) : ℝ) := by
  rw [tcount_eq_double A₁ A₂ A₃ f₁ f₂ f₃ h]
  have hpt : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤
      B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0)) := by
    intro x hx y hy
    by_cases h0 : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) = 0
    · rw [h0]; positivity
    have hle : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤ B ^ 3 := by
      have h3 := h x hx y hy
      have := mul_le_mul (mul_le_mul (hf₁ x hx).2 (hf₂ y hy).2 (hf₂ y hy).1 hB) (hf₃ _ h3).2
        (hf₃ _ h3).1
        (by positivity)
      linarith [show B * B * B = B ^ 3 by ring]
    have h1 : (1 : ℝ) ≤ (if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0) := by
      rcases hbad x hx y hy h0 with h | h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    nlinarith [pow_nonneg hB 3]
  calc ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y)
      ≤ ∑ x ∈ A₁, ∑ y ∈ A₂, B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
    _ = B ^ 3 * (∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) +
          ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) +
          ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm (s := A₂) (t := A₁)
          (f := fun y x => if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)]
        simp only [← Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB 3)
        push_cast
        have e1 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) =
            ((A₁.filter P₁).card : ℝ) * A₂.card := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
          rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
        have e2 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) =
            (A₁.card : ℝ) * (A₂.filter P₂).card := by
          rw [Finset.sum_const, Finset.sum_boole, nsmul_eq_mul]
        have e3 : ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0) ≤
            ((A₃.filter P₃).card : ℝ) * A₂.card := by
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          rw [Finset.sum_boole]
          have : ((A₁.filter fun x => P₃ (x + (2 : ℤ) • y)).card : ℝ) ≤ (A₃.filter P₃).card := by
            exact_mod_cast Finset.card_le_card_of_injOn (fun x => x + (2 : ℤ) • y)
              (fun x hx => by
                obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
                exact Finset.mem_filter.2 ⟨h x hx1 y hy, hx2⟩)
              (fun x _ x' _ hxx' => by simpa using hxx')
          simpa using this
        linarith
end Count
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Weights
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
open Classical in
noncomputable def clsW (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F : 𝓞 K → ℝ)
    (w : ι → ℤ) : ℝ :=
  if InClass I 𝔮 c (el b w) then F (el b w) else 0
lemma clsW_sub (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F G : 𝓞 K → ℝ) :
    (fun w => clsW b I 𝔮 c F w - clsW b I 𝔮 c G w) =
      fun w => open Classical in
        if InClass I 𝔮 c (el b w) then (F (el b w) - G (el b w)) else 0 := by
  funext w; unfold clsW; split_ifs <;> ring
theorem kai_FT_bound (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ Nb N' : ℝ, 0 ≤ Nb → C₀ * Nb ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ (c : 𝓞 K) (cen : ι → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |cen i| + r + 1 ≤ Nb) →
      ∀ (M : ℕ), 0 < M → ∀ (k : ℤ) (ξ : ι → ℕ),
        ‖FT M (ibox cen r)
            (fun w => clsW b I 𝔪 c (vonMangoldtA I) w - clsW b I 𝔪 c (cramerA Q I) w) k ξ‖ ≤
          C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  classical
  obtain ⟨C₀, C, N₀, hC₀, hC, hmain⟩ := kai_phase_class hK b I 𝔪 hI h𝔪 A hA
  refine ⟨C₀, C, N₀, hC₀, hC, fun Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c cen r hr hcen M hM k ξ => ?_⟩
  rw [clsW_sub, FT_eq_kaiSum b M hM cen r (InClass I 𝔪 c)
    (fun x => vonMangoldtA I x - cramerA Q I x) k ξ]
  exact hmain Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c (lowB cen r) (upB cen r)
    (boxIn_ibox cen r Nb hr hcen) (fun i => (k * ξ i / M : ℝ))
open Classical in
theorem card_primePow_coord (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A : Finset (ι → ℤ), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => IsPrimePowGen I (el b w)).card : ℝ) ≤
        C * ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ (NumberField.Units.rank K + 1) := by
  classical
  obtain ⟨C, hC, h⟩ := card_primePow_le I hI
  refine ⟨C, hC, fun R hR A hA => ?_⟩
  have himg := h _ hR (A.image (el b)) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact canNorm_el_le b w R (hA w hw))
  refine le_trans ?_ himg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (el_injective b)]
lemma clsW_vonMangoldt_bound (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (hI : I ≠ ⊥) (c : 𝓞 K)
    (R : ℝ) (hR : 1 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R) (w : ι → ℤ)
    (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    0 ≤ clsW b I 𝔮 c (vonMangoldtA I) w ∧
      clsW b I 𝔮 c (vonMangoldtA I) w ≤
        finrank ℚ K * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := by
  have hlog0 : 0 ≤ Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := Real.log_nonneg hR
  unfold clsW
  split_ifs
  · refine ⟨vonMangoldtA_nonneg _ _, (vonMangoldtA_le_log_norm hI _).trans ?_⟩
    have hN := absNorm_span_le (el b w) _ (canNorm_el_le b w R hw)
    rcases Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {el b w})) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h0) hN
  · exact ⟨le_rfl, by positivity⟩
lemma clsW_cramer_bound (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (I 𝔮 : Ideal (𝓞 K))
    (c : 𝓞 K) (K₀ : ℕ) (Q : ℝ) (hQ : Q ≤ 2 ^ K₀) (w : ι → ℤ) :
    0 ≤ clsW b I 𝔮 c (cramerA Q I) w ∧
      clsW b I 𝔮 c (cramerA Q I) w ≤ (dedekindZeta_residue K)⁻¹ *
        (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
          Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  unfold clsW
  split_ifs
  · exact ⟨cramerA_nonneg _ _ _, cramerA_le b hn K₀ Q hQ _ _⟩
  · exact ⟨le_rfl, by positivity⟩
end Weights
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset Filter
section Asymp
lemma eventually_small (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ e : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N < c₀ := by
  have h1 : Tendsto (fun N : ℝ => Real.log N ^ e / N ^ ((n : ℝ) / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop e (by positivity : (0 : ℝ) < (n : ℝ) / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℝ => (Real.log N)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun N : ℝ => K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N)
      atTop (nhds 0) := by
    have := (h1.const_mul K₁).add (h2.const_mul K₂)
    simpa [div_eq_mul_inv] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hc₀))
  exact ⟨N₀, hN₀⟩
lemma one_lt_log_eventually : ∀ N : ℝ, Real.exp 2 ≤ N → 1 < Real.log N := by
  intro N hN
  have := Real.log_le_log (Real.exp_pos 2) hN
  rw [Real.log_exp] at this; linarith
lemma eventually_final (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ C' : ℝ) (e : ℕ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * Real.log N ^ e +
          K₂ * N ^ (2 * n) * Real.log N ^ (-C' - 1) <
        c₀ * N ^ (2 * n) * Real.log N ^ (-C') := by
  obtain ⟨N₀, hN₀⟩ := eventually_small n hn K₁ K₂ c₀ ((e : ℝ) + C') hc₀
  refine ⟨max N₀ (Real.exp 2), le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (le_max_right _ _),
    fun N hN => ?_⟩
  have hS := hN₀ N (le_trans (le_max_left _ _) hN)
  have hL := one_lt_log_eventually N (le_trans (le_max_right _ _) hN)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 2) (le_trans (le_max_right _ _) hN)
  set L := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  have hP : 0 < N ^ (2 * n) * L ^ (-C') := by positivity
  have hsq : N ^ (2 * n) = (N ^ ((n : ℝ) / 2) * N ^ n) * N ^ ((n : ℝ) / 2) := by
    rw [mul_comm (N ^ ((n : ℝ) / 2) * N ^ n), ← mul_assoc, ← Real.rpow_add hNpos,
      add_halves, Real.rpow_natCast, ← pow_add]
    ring_nf
  have hLe : L ^ ((e : ℝ) + C') = L ^ e * L ^ C' := by
    rw [Real.rpow_add hLpos, Real.rpow_natCast]
  have hLn : L ^ (-C') = (L ^ C')⁻¹ := Real.rpow_neg hLpos.le _
  have hL1 : L ^ (-C' - 1) = (L ^ C')⁻¹ / L := by
    rw [Real.rpow_sub hLpos, Real.rpow_one, hLn]
  have key : K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ e + K₂ * N ^ (2 * n) * L ^ (-C' - 1) =
      (N ^ (2 * n) * L ^ (-C')) *
        (K₁ * (L ^ ((e : ℝ) + C') / N ^ ((n : ℝ) / 2)) + K₂ / L) := by
    have ha : 0 < N ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
    have hl : 0 < L ^ C' := Real.rpow_pos_of_pos hLpos _
    rw [hL1, hLe, hLn, hsq]
    field_simp
  rw [key]
  calc _ < (N ^ (2 * n) * L ^ (-C')) * c₀ := mul_lt_mul_of_pos_left hS hP
    _ = _ := by ring
end Asymp
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset Filter
def CramerTripleLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
      c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
        tcount (ibox (N • u) (δ * N)) (ibox (N • v) (δ * N))
          (ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N))
          (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
          (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
          (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)))
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset Filter
section Geometry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma abs_le_of_mem_ibox {cen : ι → ℝ} {r : ℝ} {w : ι → ℤ} (hw : w ∈ ibox cen r) (R : ℝ)
    (hR : ∀ i, |cen i| + r + 1 ≤ R) (i : ι) : |(w i : ℝ)| ≤ R := by
  have h := (mem_ibox cen r w).1 hw i
  have := abs_sub_abs_le_abs_sub (w i : ℝ) (cen i)
  linarith [hR i]
lemma add_two_mem_ibox (N δ : ℝ) (u v : ι → ℝ) (x y : ι → ℤ) (hx : x ∈ ibox (N • u) (δ * N))
    (hy : y ∈ ibox (N • v) (δ * N)) :
    x + (2 : ℤ) • y ∈ ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N) := by
  rw [mem_ibox] at *
  intro i
  have h1 := hx i; have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  push_cast
  have : (x i : ℝ) + 2 * y i - N * (u i + 2 * v i) = ((x i : ℝ) - N * u i) + 2 * ((y i : ℝ) - N * v i) := by
    ring
  rw [this]
  calc _ ≤ |(x i : ℝ) - N * u i| + |2 * ((y i : ℝ) - N * v i)| := abs_add_le _ _
    _ ≤ δ * N + 2 * (δ * N) := by
        rw [abs_mul, abs_two]; linarith
    _ = 3 * δ * N := by ring
noncomputable def radK (u v : ι → ℝ) (δ : ℝ) : ℝ := ∑ i, (|u i| + 2 * |v i|) + 3 * δ + 1
lemma radK_bounds (u v : ι → ℝ) (δ N : ℝ) (hδ : 0 < δ) (hN : 1 ≤ N) (i : ι) :
    |(N • u) i| + δ * N + 1 ≤ radK u v δ * N ∧ |(N • v) i| + δ * N + 1 ≤ radK u v δ * N ∧
      |(N • (u + (2 : ℝ) • v)) i| + 3 * δ * N + 1 ≤ radK u v δ * N := by
  have hS : |u i| + 2 * |v i| ≤ ∑ j, (|u j| + 2 * |v j|) :=
    Finset.single_le_sum (f := fun j => |u j| + 2 * |v j|) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hN0 : 0 ≤ N := by linarith
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg hN0]
  unfold radK
  have hv := abs_nonneg (v i); have hu := abs_nonneg (u i)
  have h2 : |u i + 2 * v i| ≤ |u i| + 2 * |v i| := by
    calc _ ≤ |u i| + |2 * v i| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
lemma one_le_radK (u v : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) : 1 ≤ radK u v δ := by
  unfold radK
  have : 0 ≤ ∑ i, (|u i| + 2 * |v i|) := Finset.sum_nonneg fun i _ => by positivity
  linarith
end Geometry
section Qfacts
lemma rpow_tenth_facts (L' L : ℝ) (hL'1 : 1 < L') (hLL' : L ≤ L') (hL'2 : L' ≤ 2 * L)
    (hL2 : 2 ≤ L) :
    L' ^ ((1 : ℝ) / 100) < L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) < L' ^ ((1 : ℝ) / 3) ∧
      1 ≤ L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) ≤ L ^ ((1 : ℝ) / 2) ∧
      L' ^ ((1 : ℝ) / 10) ≤ L' := by
  have hL0 : 0 < L := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.one_le_rpow hL'1.le (by norm_num), ?_, ?_⟩
  · calc L' ^ ((1 : ℝ) / 10) ≤ (L * L) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
      _ = L ^ ((1 : ℝ) / 5) := by
          rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · calc L' ^ ((1 : ℝ) / 10) ≤ L' ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL'1.le (by norm_num)
      _ = L' := Real.rpow_one _
end Qfacts
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset Filter
section Main
lemma canNorm_basis_sum_pos {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) :
    0 < ∑ i, canNorm ((b i : 𝓞 K) : K) := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 hn
  have hpos : 0 < canNorm ((b i : 𝓞 K) : K) := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h1 := place_le_canNorm w ((b i : 𝓞 K) : K)
    have h2 : ((b i : 𝓞 K) : K) ≠ 0 := by
      have := b.ne_zero i
      exact_mod_cast this
    exact lt_of_lt_of_le (w.pos_iff.2 h2) h1
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => canNorm ((b j : 𝓞 K) : K))
    (fun j _ => canNorm_nonneg _) (Finset.mem_univ i))
end Main
end ManinKP.PrimeAP3
end
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Glue
open Classical in
theorem cramerTripleLower_of_count
    (hS : ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
      (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
      (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
      (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
      (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
      (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
      ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
        c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
          (((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)).card : ℝ)) :
    CramerTripleLower := by
  classical
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  obtain ⟨c₀, C, N₀, hc₀, h⟩ := hS K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set r := (dedekindZeta_residue K)⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 (dedekindZeta_residue_pos K)
  refine ⟨r ^ 3 * c₀, C, N₀, by positivity, fun N hN Q hQ2 hQ => ?_⟩
  have hcnt := h N hN Q hQ2 hQ
  have hlow : ∀ (j : Fin 3) (w : ι → ℤ),
      0 ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ∧
      (InClass (I j) (𝔪c j) (c j) (el b w) ∧ Ideal.span {el b w} ⊔
          Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I j = I j →
        r ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w) := by
    intro j w
    unfold clsW
    split_ifs with h1
    · exact ⟨cramerA_nonneg _ _ _, fun h2 => res_inv_le_cramerA b Q _ _ h2.2⟩
    · exact ⟨le_rfl, fun h2 => absurd h2.1 h1⟩
  rw [tcount_eq_double _ _ _ _ _ _ (fun x hx y hy => add_two_mem_ibox N δ u v x y hx hy)]
  calc r ^ 3 * c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)
      = r ^ 3 * (c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)) := by ring
    _ ≤ ∑ _p ∈ ((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)), r ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_left hcnt (le_of_lt (pow_pos hr 3)); linarith
    _ ≤ ∑ p ∈ ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N),
          clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)) p.1 *
            clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)) p.2 *
            clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)) (p.1 + (2 : ℤ) • p.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs with hadm
        · obtain ⟨a0, a1, a2⟩ := hadm
          have e0 := (hlow 0 p.1).2 a0
          have e1 := (hlow 1 p.2).2 a1
          have e2 := (hlow 2 (p.1 + (2 : ℤ) • p.2)).2 (by rw [el_add_two]; exact a2)
          calc r ^ 3 = r * r * r := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul e0 e1 hr.le (le_trans hr.le e0)) e2 hr.le
                (mul_nonneg (le_trans hr.le e0) (le_trans hr.le e1))
        · exact mul_nonneg (mul_nonneg (hlow 0 _).1 (hlow 1 _).1) (hlow 2 _).1
    _ = _ := by rw [Finset.sum_product]
end Glue
end ManinKP.PrimeAP3
end
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Sieve ===
section
namespace ManinKP.PrimeAP3
open Finset
section Sieve
variable {α β : Type*} [DecidableEq β]
lemma powerset_filter_forall (P : Finset β) (q : β → Prop) [DecidablePred q] :
    P.powerset.filter (fun U => ∀ p ∈ U, q p) = (P.filter q).powerset := by
  ext U
  simp only [mem_filter, mem_powerset, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩
theorem sieve_lower_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L) :
    (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  have h1' : (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) =
      ∑ s ∈ S, w s * ∑ U ∈ P.powerset,
        (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp
  rw [h1', Finset.sum_filter]
  refine sum_le_sum fun s hs => ?_
  have hin : (∑ U ∈ P.powerset,
      (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0)) =
      ∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) := by
    rw [← Finset.sum_filter, powerset_filter_forall]
  have hb : ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
      (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) ≤
      ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_odd (P.filter (fun p => E p s)) L hL
  push_cast [apply_ite] at hb
  rw [hin]
  have hw0 := hw s hs
  by_cases hsift : ∀ p ∈ P, ¬ E p s
  · rw [if_pos hsift]
    have h0 : (P.filter (fun p => E p s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hsift
    rw [if_pos h0] at hb
    nlinarith
  · rw [if_neg hsift]
    have h0 : (P.filter (fun p => E p s)).card ≠ 0 := by
      intro h
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact hsift h
    rw [if_neg h0] at hb
    nlinarith
theorem sum_powerset_neg_prod (P : Finset β) (g : β → ℝ) :
    ∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p = ∏ p ∈ P, (1 - g p) := by
  have : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (-g p + 1) := by
    refine prod_congr rfl fun p _ => ?_
    ring
  rw [this, prod_add]
  refine sum_congr rfl fun U _ => ?_
  rw [prod_const_one, mul_one, prod_neg]
lemma pow_succ_add_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + (k + 1) * x ^ k * y ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx _
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    calc x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y
        ≤ (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) := by
          have : 0 ≤ (k + 1 : ℝ) * x ^ k * y * y := by positivity
          have e : (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) =
              x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y +
                (k + 1) * x ^ k * y * y := by
            push_cast; ring
          linarith
      _ ≤ (x + y) * (x + y) ^ (k + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (k + 1 + 1) := by ring
noncomputable def esymmP (P : Finset β) (g : β → ℝ) (k : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if U.card = k then ∏ p ∈ U, g p else 0
lemma esymmP_insert {P : Finset β} {a : β} (ha : a ∉ P) (g : β → ℝ) (k : ℕ) :
    esymmP (insert a P) g (k + 1) = esymmP P g (k + 1) + g a * esymmP P g k := by
  unfold esymmP
  rw [sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
  rw [card_insert_of_notMem haU, prod_insert haU]
  by_cases h : U.card = k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]
lemma esymmP_zero (P : Finset β) (g : β → ℝ) : esymmP P g 0 = 1 := by
  unfold esymmP
  rw [sum_eq_single (∅ : Finset β)]
  · simp
  · intro U _ hU
    rw [if_neg (fun h => hU (card_eq_zero.1 h))]
  · intro h
    exact absurd (empty_mem_powerset P) h
lemma esymmP_nonneg (P : Finset β) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    0 ≤ esymmP P g k := by
  unfold esymmP
  refine sum_nonneg fun U hU => ?_
  split_ifs
  · exact prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
  · exact le_rfl
theorem factorial_mul_esymm_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    (k.factorial : ℝ) * esymmP P g k ≤ (∑ p ∈ P, g p) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      unfold esymmP
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (mem_insert_self a P)
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      rw [esymmP_insert ha, sum_insert ha]
      have hG : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hgP
      have h1 := ih hgP (k + 1)
      have h2 := ih hgP k
      have hb := pow_succ_add_ge (∑ p ∈ P, g p) (g a) hG hga k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]
        ring
      have he : 0 ≤ esymmP P g k := esymmP_nonneg P g hgP k
      calc ((k + 1).factorial : ℝ) * (esymmP P g (k + 1) + g a * esymmP P g k)
          = ((k + 1).factorial : ℝ) * esymmP P g (k + 1) +
              (k + 1) * g a * ((k.factorial : ℝ) * esymmP P g k) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ P, g p) ^ (k + 1) + (k + 1) * g a * (∑ p ∈ P, g p) ^ k := by
            have : 0 ≤ (k + 1 : ℝ) * g a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 this]
        _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) := by
            rw [add_comm (g a)]
            linarith [hb]
theorem tail_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  have hsplit : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) =
      ∑ k ∈ Finset.Ioc L P.card, esymmP P g k := by
    unfold esymmP
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hcard : U.card ≤ P.card := card_le_card (mem_powerset.1 hU)
    rw [Finset.sum_ite_eq]
    by_cases h : L < U.card
    · rw [if_pos h, if_pos (mem_Ioc.2 ⟨h, hcard⟩)]
    · rw [if_neg h, if_neg (fun hm => h (mem_Ioc.1 hm).1)]
  rw [hsplit]
  refine sum_le_sum fun k _ => ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hf, mul_comm]
  exact factorial_mul_esymm_le g P hg k
theorem brun_pure_sieve_lower (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    X * ∏ p ∈ P, (1 - g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  refine le_trans ?_ (sieve_lower_weighted S w hw P E L hL)
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) ≤
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := neg_abs_le ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum hterm)
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) ≤
      ∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0 := by
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : (-1 : ℝ) ^ U.card ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · exact le_rfl
  nlinarith [mul_le_mul_of_nonneg_left htail hX]
end Sieve
section LocalDensity
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_pattern_good (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 + 2 * xy.2 ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  have hrow : ∀ x : F,
      (univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0)).card =
        if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hne : (0 : F) ≠ -x / 2 := by
        intro h
        rcases div_eq_zero_iff.mp h.symm with h' | h'
        · exact hx (neg_eq_zero.mp h')
        · exact h2 h'
      have h2x : (2 : F) * (-x / 2) = -x := by field_simp
      have hset : univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0) =
          univ \ {0, -x / 2} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, hy, hxy⟩
          refine ⟨hy, fun h => hxy ?_⟩
          rw [h, h2x, add_neg_cancel]
        · rintro ⟨hy, hxy⟩
          refine ⟨hx, hy, fun h => hxy ?_⟩
          exact (eq_div_iff h2).mpr (by linear_combination h)
      rw [hset, card_univ_diff, card_pair hne]
  rw [card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : F, (∑ y : F, if x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0 then 1 else 0) =
      if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    rw [← hrow x, card_filter]
  simp only [hinner]
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), if_pos rfl, zero_add]
  rw [sum_congr rfl fun x hx => if_neg (ne_of_mem_erase hx), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
theorem card_pattern_bad (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)).card + 2 =
      3 * Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := by
    have : ({0, 1} : Finset F).card = 2 := card_pair zero_ne_one
    rw [← this]
    exact card_le_univ _
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (F × F)))
    (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)
  have hgood : (univ.filter (fun xy : F × F =>
      ¬ (xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0))).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
    rw [← card_pattern_good h2]
    congr 1
    ext xy
    simp only [mem_filter, mem_univ, true_and, not_or]
  rw [hgood, card_univ, Fintype.card_prod] at htot
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm] at htot ⊢
  have : (m + 2 - 1) * (m + 2 - 2) = (m + 1) * m := by
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [this] at htot
  nlinarith [htot]
end LocalDensity
section Periodic
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
noncomputable def resBox (m : ℕ) : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m
noncomputable def alBox (m : ℕ) (l : κ → ℤ) (k : κ → ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (l i) (l i + m * k i)
def PeriodicMod (m : ℕ) (A : (κ → ℤ) → Prop) : Prop :=
  ∀ x y : κ → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)
lemma card_Ico_filter_emod (m : ℕ) (hm : 0 < m) (a : ℤ) (k : ℕ) (v : ℤ) (hv0 : 0 ≤ v)
    (hvm : v < m) : ((Finset.Ico a (a + m * k)).filter (fun t => t % m = v)).card = k := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hset : (Finset.Ico a (a + m * k)).filter (fun t => t % m = v) =
      (Finset.Ico a (a + m * k)).filter (fun t => t ≡ v [ZMOD m]) := by
    refine filter_congr fun t _ => ?_
    rw [Int.ModEq, Int.emod_eq_of_lt hv0 hvm]
  rw [hset]
  have h := Int.Ico_filter_modEq_card (a := a) (b := a + m * k) (hr := hmz) v
  have hmq : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hmz.ne'
  have key : ⌈(((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ)⌉ =
      ⌈((a : ℚ) - v) / ((m : ℤ) : ℚ)⌉ + (k : ℤ) := by
    rw [show (((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ) =
        ((a : ℚ) - v) / ((m : ℤ) : ℚ) + ((k : ℤ) : ℚ) by
      push_cast; field_simp; ring]
    exact Int.ceil_add_intCast _ _
  rw [key, add_sub_cancel_left, max_eq_left (by positivity)] at h
  exact_mod_cast h
theorem card_alBox_filter (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (l : κ → ℤ) (k : κ → ℕ) :
    ((alBox m l k).filter A).card = ((resBox m).filter A).card * ∏ i, k i := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  let f : (κ → ℤ) → (κ → ℤ) := fun x i => x i % m
  have hfx : ∀ x ∈ (alBox m l k).filter A, f x ∈ (resBox m).filter A := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨?_, (hA x (f x) fun i => (Int.mod_modEq (x i) m).symm).1 hx.2⟩
    rw [resBox, Fintype.mem_piFinset]
    intro i
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
  have hfib : ∀ r ∈ (resBox m).filter A,
      (((alBox m l k).filter A).filter (fun x => f x = r)).card = ∏ i, k i := by
    intro r hr
    rw [mem_filter] at hr
    obtain ⟨hrbox, hAr⟩ := hr
    have hr' : ∀ i, 0 ≤ r i ∧ r i < m := by
      intro i
      have := Fintype.mem_piFinset.1 hrbox i
      exact mem_Ico.1 this
    have hset : ((alBox m l k).filter A).filter (fun x => f x = r) =
        Fintype.piFinset fun i =>
          (Finset.Ico (l i) (l i + m * k i)).filter (fun t => t % m = r i) := by
      ext x
      simp only [mem_filter, alBox, Fintype.mem_piFinset, f, funext_iff]
      constructor
      · rintro ⟨⟨hx, -⟩, hxr⟩ i
        exact ⟨hx i, hxr i⟩
      · intro h
        refine ⟨⟨fun i => (h i).1, (hA x r fun i => ?_).2 hAr⟩, fun i => (h i).2⟩
        show x i % m = r i % m
        rw [(h i).2, Int.emod_eq_of_lt (hr' i).1 (hr' i).2]
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => card_Ico_filter_emod m hm (l i) (k i) (r i) (hr' i).1 (hr' i).2
  rw [card_eq_sum_card_fiberwise (f := f) (t := (resBox m).filter A)
    (fun x hx => mem_coe.2 (hfx x (mem_coe.1 hx))), sum_congr rfl hfib, sum_const, smul_eq_mul]
theorem card_box_filter_ge (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((resBox m).filter A).card * ∏ i, ((b i - a i) / m).toNat ≤
      ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [alBox, Fintype.mem_piFinset] at hx
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m := Int.ediv_nonneg (by linarith [hab i]) hmz.le
  rw [Int.toNat_of_nonneg hq]
  have := Int.ediv_mul_le (b i - a i) hmz.ne'
  linarith
theorem card_box_filter_le (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card ≤
      ((resBox m).filter A).card * ∏ i, ((b i - a i) / m + 1).toNat := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [Fintype.mem_piFinset] at hx
  rw [alBox, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m + 1 :=
    add_nonneg (Int.ediv_nonneg (by linarith [hab i]) hmz.le) zero_le_one
  rw [Int.toNat_of_nonneg hq]
  have := Int.lt_ediv_add_one_mul_self (b i - a i) hmz
  linarith
end Periodic
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Sieve2 ===
section
namespace ManinKP.PrimeAP3
open Finset
section CRTCount
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
lemma PeriodicMod.of_dvd {m m' : ℕ} {A : (κ → ℤ) → Prop} (hA : PeriodicMod m A) (h : m ∣ m') :
    PeriodicMod m' A := fun x y hxy =>
  hA x y fun i => Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 h) (hxy i)
lemma emod_mem_resBox (m : ℕ) (hm : 0 < m) (w : κ → ℤ) :
    (fun i => w i % (m : ℤ)) ∈ resBox (κ := κ) m := by
  have hz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [resBox, Fintype.mem_piFinset]
  intro i
  exact mem_Ico.2 ⟨Int.emod_nonneg _ hz.ne', Int.emod_lt_of_pos _ hz⟩
lemma card_resBox (m : ℕ) : (resBox (κ := κ) m).card = m ^ Fintype.card κ := by
  simp [resBox, Fintype.card_piFinset, Int.card_Ico]
theorem card_resBox_filter_and (m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hc : Nat.Coprime m₁ m₂) (A B : (κ → ℤ) → Prop) [DecidablePred A] [DecidablePred B]
    (hA : PeriodicMod m₁ A) (hB : PeriodicMod m₂ B) :
    ((resBox (m₁ * m₂)).filter (fun w => A w ∧ B w)).card =
      ((resBox m₁).filter A).card * ((resBox m₂).filter B).card := by
  set φ : (κ → ℤ) → (κ → ℤ) × (κ → ℤ) :=
    fun w => (fun i => w i % (m₁ : ℤ), fun i => w i % (m₂ : ℤ)) with hφ
  have hinj : Set.InjOn φ ((resBox (m₁ * m₂) : Finset (κ → ℤ)) : Set (κ → ℤ)) := by
    intro w hw w' hw' h
    simp only [hφ, Prod.mk.injEq, funext_iff] at h
    funext i
    have e1 : w i ≡ w' i [ZMOD m₁] := h.1 i
    have e2 : w i ≡ w' i [ZMOD m₂] := h.2 i
    have e : w i ≡ w' i [ZMOD (m₁ : ℤ) * m₂] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).1 ⟨e1, e2⟩
    have hw1 := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_coe.1 hw) i)
    have hw2 := mem_Ico.1 (Fintype.mem_piFinset.1 (mem_coe.1 hw') i)
    push_cast at hw1 hw2
    unfold Int.ModEq at e
    rwa [Int.emod_eq_of_lt hw1.1 hw1.2, Int.emod_eq_of_lt hw2.1 hw2.2] at e
  have himage : (resBox (m₁ * m₂)).image φ = resBox m₁ ×ˢ resBox m₂ := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro q hq
      obtain ⟨w, -, rfl⟩ := mem_image.1 hq
      exact mem_product.2 ⟨emod_mem_resBox m₁ h₁ w, emod_mem_resBox m₂ h₂ w⟩
    · rw [card_image_of_injOn hinj, card_product, card_resBox, card_resBox, card_resBox,
        mul_pow]
  have hA' : ∀ w, A w ↔ A (φ w).1 := fun w => hA w _ fun i => (Int.mod_modEq (w i) m₁).symm
  have hB' : ∀ w, B w ↔ B (φ w).2 := fun w => hB w _ fun i => (Int.mod_modEq (w i) m₂).symm
  rw [← card_product, ← card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  congr 1
  ext ⟨u, v⟩
  simp only [mem_image, mem_filter, mem_product]
  constructor
  · rintro ⟨w, ⟨-, hAw, hBw⟩, hwe⟩
    rw [Prod.ext_iff] at hwe; obtain ⟨rfl, rfl⟩ := hwe
    exact ⟨⟨emod_mem_resBox m₁ h₁ w, (hA' w).1 hAw⟩, ⟨emod_mem_resBox m₂ h₂ w, (hB' w).1 hBw⟩⟩
  · rintro ⟨⟨hu, hAu⟩, ⟨hv, hBv⟩⟩
    have : (u, v) ∈ (resBox (m₁ * m₂)).image φ := by rw [himage]; exact mem_product.2 ⟨hu, hv⟩
    obtain ⟨w, hw, hwe⟩ := mem_image.1 this
    refine ⟨w, ⟨hw, (hA' w).2 ?_, (hB' w).2 ?_⟩, hwe⟩
    · rw [hwe]; exact hAu
    · rw [hwe]; exact hBv
theorem card_resBox_filter_forall (M : ℕ) (hM : 0 < M) (Base : (κ → ℤ) → Prop)
    [DecidablePred Base] (hB : PeriodicMod M Base) (E : ℕ → (κ → ℤ) → Prop)
    [∀ p, DecidablePred (E p)] (hE : ∀ p, PeriodicMod p (E p)) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ Nat.Coprime M p) :
    ((resBox (M * ∏ p ∈ U, p)).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card =
      ((resBox M).filter Base).card * ∏ p ∈ U, ((resBox p).filter (E p)).card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hU' : ∀ p ∈ s, p.Prime ∧ Nat.Coprime M p := fun p hp => hU p (mem_insert_of_mem hp)
    have hpa := hU a (mem_insert_self a s)
    have hpos : 0 < M * ∏ p ∈ s, p :=
      Nat.mul_pos hM (prod_pos fun p hp => (hU' p hp).1.pos)
    have hcop : Nat.Coprime (M * ∏ p ∈ s, p) a := by
      refine Nat.coprime_mul_iff_left.2 ⟨hpa.2, ?_⟩
      refine Nat.Coprime.prod_left fun p hp => ?_
      exact (Nat.coprime_primes (hU' p hp).1 hpa.1).2 (fun h => ha (h ▸ hp))
    have hper : PeriodicMod (M * ∏ p ∈ s, p) (fun w => Base w ∧ ∀ p ∈ s, E p w) := by
      intro x y hxy
      have h1 := (hB.of_dvd (Dvd.intro _ rfl)) x y hxy
      have h2 : ∀ p ∈ s, (E p x ↔ E p y) := fun p hp =>
        ((hE p).of_dvd (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) M)) x y hxy
      constructor
      · rintro ⟨hb, he⟩; exact ⟨h1.1 hb, fun p hp => (h2 p hp).1 (he p hp)⟩
      · rintro ⟨hb, he⟩; exact ⟨h1.2 hb, fun p hp => (h2 p hp).2 (he p hp)⟩
    have key := card_resBox_filter_and (M * ∏ p ∈ s, p) a hpos hpa.1.pos hcop
      (fun w => Base w ∧ ∀ p ∈ s, E p w) (E a) hper (hE a)
    have hm : M * ∏ p ∈ insert a s, p = (M * ∏ p ∈ s, p) * a := by
      rw [prod_insert ha]; ring
    have hf : (resBox (M * ∏ p ∈ insert a s, p)).filter
        (fun w => Base w ∧ ∀ p ∈ insert a s, E p w) =
        (resBox ((M * ∏ p ∈ s, p) * a)).filter
          (fun w => (Base w ∧ ∀ p ∈ s, E p w) ∧ E a w) := by
      rw [hm]
      refine filter_congr fun w _ => ?_
      simp only [mem_insert, forall_eq_or_imp]
      tauto
    rw [hf, key, ih hU', prod_insert ha]
    ring
end CRTCount
section Estimates
theorem prod_add_one_sub_prod_le {κ : Type*} (s : Finset κ) (f : κ → ℝ) (F : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfF : ∀ i ∈ s, f i ≤ F) :
    (F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i) ≤ s.card * (F + 1) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (mem_insert_of_mem hi)
    have hfF' : ∀ i ∈ s, f i ≤ F := fun i hi => hfF i (mem_insert_of_mem hi)
    have ih' := ih hf0' hfF'
    have ha0 := hf0 a (mem_insert_self a s)
    have haF := hfF a (mem_insert_self a s)
    have hF0 : 0 ≤ F := ha0.trans haF
    have hP1 : ∏ i ∈ s, (f i + 1) ≤ (F + 1) ^ s.card := by
      calc ∏ i ∈ s, (f i + 1) ≤ ∏ _i ∈ s, (F + 1) :=
            prod_le_prod (fun i hi => by linarith [hf0' i hi]) (fun i hi => by linarith [hfF' i hi])
        _ = (F + 1) ^ s.card := by rw [prod_const]
    have hdiff : 0 ≤ ∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i := by
      have : ∏ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) :=
        prod_le_prod hf0' (fun i _ => by linarith)
      linarith
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have hpow : (F + 1) ^ (s.card + 1) = (F + 1) ^ s.card * (F + 1) := pow_succ _ _
    have hpos : 0 ≤ (F + 1) ^ s.card := by positivity
    have e1 : (F + 1) * ((f a + 1) * ∏ i ∈ s, (f i + 1) - f a * ∏ i ∈ s, f i) =
        (F + 1) * ∏ i ∈ s, (f i + 1) +
          f a * ((F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i)) := by ring
    rw [e1, hpow]
    push_cast
    have h2 : f a * ((F + 1) * (∏ i ∈ s, (f i + 1) - ∏ i ∈ s, f i)) ≤
        F * (s.card * (F + 1) ^ s.card) :=
      mul_le_mul haF ih' (by positivity) hF0
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by linarith : (0 : ℝ) ≤ F + 1)]
lemma sum_pow_le_succ_pow (n L : ℕ) : ∑ k ∈ range (L + 1), n ^ k ≤ (n + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : n ^ (L + 1) ≤ (∑ k ∈ range (L + 1), n ^ k) * n := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_range.2 (Nat.lt_succ_self L)))
    rw [sum_range_succ]
    calc ∑ k ∈ range (L + 1), n ^ k + n ^ (L + 1)
        ≤ ∑ k ∈ range (L + 1), n ^ k + (∑ k ∈ range (L + 1), n ^ k) * n := by omega
      _ = (∑ k ∈ range (L + 1), n ^ k) * (n + 1) := by ring
      _ ≤ (n + 1) ^ L * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = (n + 1) ^ (L + 1) := (pow_succ _ _).symm
theorem card_powerset_card_le {β : Type*} [DecidableEq β] (P : Finset β) (L : ℕ) :
    (P.powerset.filter (fun U => U.card ≤ L)).card ≤ (P.card + 1) ^ L := by
  have hsub : P.powerset.filter (fun U => U.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun k => P.powersetCard k) := by
    intro U hU
    rw [mem_filter, mem_powerset] at hU
    rw [mem_biUnion]
    exact ⟨U.card, mem_range.2 (Nat.lt_succ_of_le hU.2), mem_powersetCard.2 ⟨hU.1, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ k ∈ range (L + 1), (P.powersetCard k).card := card_biUnion_le
    _ = ∑ k ∈ range (L + 1), P.card.choose k := by simp_rw [card_powersetCard]
    _ ≤ ∑ k ∈ range (L + 1), P.card ^ k := sum_le_sum fun k _ => Nat.choose_le_pow _ _
    _ ≤ _ := sum_pow_le_succ_pow _ _
theorem tail_exp_le (S T : ℝ) (hS : 0 ≤ S) (hT : 0 < T) (hST : S ≤ T) (L n : ℕ) :
    ∑ k ∈ Ioc L n, S ^ k / (k.factorial : ℝ) ≤ (S / T) ^ (L + 1) * Real.exp T := by
  have hq0 : 0 ≤ S / T := div_nonneg hS hT.le
  have hq1 : S / T ≤ 1 := (div_le_one hT).2 hST
  calc ∑ k ∈ Ioc L n, S ^ k / (k.factorial : ℝ)
      = ∑ k ∈ Ioc L n, (S / T) ^ k * (T ^ k / (k.factorial : ℝ)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [div_pow]; field_simp
    _ ≤ ∑ k ∈ Ioc L n, (S / T) ^ (L + 1) * (T ^ k / (k.factorial : ℝ)) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := (mem_Ioc.1 hk).1
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hk') (by positivity)
    _ = (S / T) ^ (L + 1) * ∑ k ∈ Ioc L n, T ^ k / (k.factorial : ℝ) := by rw [mul_sum]
    _ ≤ (S / T) ^ (L + 1) * ∑ k ∈ range (n + 1), T ^ k / (k.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
        · intro k hk
          exact mem_range.2 (Nat.lt_succ_of_le (mem_Ioc.1 hk).2)
        · intro _ _ _; positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hT.le _) (by positivity)
theorem exp_neg_le_prod_one_sub {β : Type*} (P : Finset β) (g : β → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ P, g p) ≤ ∏ p ∈ P, (1 - g p) := by
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  have h := inv_one_sub_le_exp (g p) h0 h1
  have hpos : 0 < 1 - g p := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  have : Real.exp (-2 * g p) * Real.exp (2 * g p) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-2 * g p), Real.exp_pos (2 * g p)]
end Estimates
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3SieveBox ===
section
namespace ManinKP.PrimeAP3
open Finset
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
lemma periodic_base_forall (M : ℕ) (Base : (κ → ℤ) → Prop) (hB : PeriodicMod M Base)
    (E : ℕ → (κ → ℤ) → Prop) (hE : ∀ p, PeriodicMod p (E p)) (U : Finset ℕ) :
    PeriodicMod (M * ∏ p ∈ U, p) (fun w => Base w ∧ ∀ p ∈ U, E p w) := by
  intro x y hxy
  have h1 := (hB.of_dvd (Dvd.intro _ rfl)) x y hxy
  have h2 : ∀ p ∈ U, (E p x ↔ E p y) := fun p hp =>
    ((hE p).of_dvd (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) M)) x y hxy
  constructor
  · rintro ⟨hb, he⟩; exact ⟨h1.1 hb, fun p hp => (h2 p hp).1 (he p hp)⟩
  · rintro ⟨hb, he⟩; exact ⟨h1.2 hb, fun p hp => (h2 p hp).2 (he p hp)⟩
theorem sieve_box_lower (hκ : 1 ≤ Fintype.card κ)
    (M : ℕ) (hM : 0 < M) (Base : (κ → ℤ) → Prop) [DecidablePred Base] (hB : PeriodicMod M Base)
    (E : ℕ → (κ → ℤ) → Prop) [∀ p, DecidablePred (E p)] (hE : ∀ p, PeriodicMod p (E p))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Nat.Coprime M p)
    (a c : κ → ℤ) (hac : ∀ i, a i ≤ c i) (ℓ₁ : ℝ) (hℓ₁ : ∀ i, ((c i - a i : ℤ) : ℝ) ≤ ℓ₁)
    (L : ℕ) (hL : Odd L) (Λ : ℝ)
    (hΛ : ∀ U ∈ P.powerset, U.card ≤ L → ((M * ∏ p ∈ U, p : ℕ) : ℝ) ≤ Λ)
    (X : ℝ) (hX : X = (((resBox M).filter Base).card : ℝ) / (M : ℝ) ^ Fintype.card κ *
      ∏ i, ((c i - a i : ℤ) : ℝ))
    (g : ℕ → ℝ) (hg : ∀ p, g p = (((resBox p).filter (E p)).card : ℝ) / (p : ℝ) ^ Fintype.card κ) :
    X * ∏ p ∈ P, (1 - g p) - X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
          (Fintype.card κ * Λ * (ℓ₁ + Λ) ^ (Fintype.card κ - 1)) ≤
      (((Fintype.piFinset fun i => Finset.Ico (a i) (c i)).filter
        (fun w => Base w ∧ ∀ p ∈ P, ¬ E p w)).card : ℝ) := by
  set d := Fintype.card κ with hd
  set box := Fintype.piFinset fun i => Finset.Ico (a i) (c i) with hbox
  have hℓ0 : ∀ i, (0 : ℝ) ≤ ((c i - a i : ℤ) : ℝ) := fun i => by
    have := hac i; exact_mod_cast (by omega : (0 : ℤ) ≤ c i - a i)
  have hne : Nonempty κ := Fintype.card_pos_iff.1 hκ
  have hℓ₁0 : 0 ≤ ℓ₁ := (hℓ0 hne.some).trans (hℓ₁ _)
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hℓ0 i)
  have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ => by rw [hg]; positivity
  have key := brun_pure_sieve_lower (box.filter Base) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    P E L hL X (d * Λ * (ℓ₁ + Λ) ^ (d - 1)) hX0 g hg0 ?_
  · simpa only [sum_const, nsmul_eq_mul, mul_one, filter_filter] using key
  intro U hU hUL
  have hU' : ∀ p ∈ U, p.Prime ∧ Nat.Coprime M p := fun p hp => hP p (mem_powerset.1 hU hp)
  set m := M * ∏ p ∈ U, p with hmdef
  have hm : 0 < m := Nat.mul_pos hM (prod_pos fun p hp => (hU' p hp).1.pos)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hper := periodic_base_forall M Base hB E hE U
  have hres := card_resBox_filter_forall M hM Base hB E hE U hU'
  have hlo := card_box_filter_ge m hm _ hper a c hac
  have hhi := card_box_filter_le m hm _ hper a c hac
  set A := ((box.filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card : ℝ) with hA
  have hAeq : ∑ s ∈ (box.filter Base).filter (fun s => ∀ p ∈ U, E p s), (1 : ℝ) = A := by
    rw [sum_const, nsmul_eq_mul, mul_one, filter_filter]
  rw [hAeq]
  set res := (((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card : ℝ) with hresdef
  set f : κ → ℝ := fun i => (((c i - a i) / (m : ℤ) : ℤ) : ℝ) with hfdef
  set t : κ → ℝ := fun i => ((c i - a i : ℤ) : ℝ) / m with htdef
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hf0 : ∀ i, 0 ≤ f i := fun i => by
    simp only [hfdef]
    exact_mod_cast Int.ediv_nonneg (by have := hac i; omega) hmz.le
  have hft : ∀ i, f i ≤ t i := fun i => by
    simp only [hfdef, htdef]
    rw [le_div_iff₀ hmR]
    have := Int.ediv_mul_le (c i - a i) hmz.ne'
    exact_mod_cast this
  have htf : ∀ i, t i ≤ f i + 1 := fun i => by
    simp only [hfdef, htdef]
    rw [div_le_iff₀ hmR]
    have := Int.lt_ediv_add_one_mul_self (c i - a i) hmz
    have hz : c i - a i < (c i - a i) / (m : ℤ) * m + m := by linarith
    have h' : ((c i - a i : ℤ) : ℝ) < (((c i - a i) / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) + m := by
      exact_mod_cast hz
    linarith
  have hlo' : res * ∏ i, f i ≤ A := by
    have : ((((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card *
        ∏ i, ((c i - a i) / (m : ℤ)).toNat : ℕ) : ℝ) ≤ A := by
      rw [hA]; exact_mod_cast hlo
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun i _ => ?_
    have hq : 0 ≤ (c i - a i) / (m : ℤ) := Int.ediv_nonneg (sub_nonneg.2 (hac i)) hmz.le
    have h2 : ((((c i - a i) / (m : ℤ)).toNat : ℕ) : ℝ) = (((c i - a i) / (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hq
    exact h2.symm
  have hhi' : A ≤ res * ∏ i, (f i + 1) := by
    have : A ≤ ((((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card *
        ∏ i, ((c i - a i) / (m : ℤ) + 1).toNat : ℕ) : ℝ) := by
      rw [hA]; exact_mod_cast hhi
    push_cast at this
    convert this using 2
    refine prod_congr rfl fun i _ => ?_
    have hq : 0 ≤ (c i - a i) / (m : ℤ) + 1 :=
      add_nonneg (Int.ediv_nonneg (sub_nonneg.2 (hac i)) hmz.le) zero_le_one
    have h2 : ((((c i - a i) / (m : ℤ) + 1).toNat : ℕ) : ℝ) =
        (((c i - a i) / (m : ℤ) : ℤ) : ℝ) + 1 := by
      have := Int.toNat_of_nonneg hq
      exact_mod_cast this
    exact h2.symm
  have hmain : X * ∏ p ∈ U, g p = res * ∏ i, t i := by
    rw [hX, hresdef, hres]
    simp only [htdef, hg]
    rw [prod_div_distrib, prod_div_distrib, prod_const, card_univ]
    push_cast
    rw [hmdef]
    push_cast
    rw [mul_pow, prod_pow]
    have hM0 : (M : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
    have hP0 : ∏ p ∈ U, ((p : ℝ)) ^ d ≠ 0 :=
      prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (by exact_mod_cast (hU' p hp).1.ne_zero)
    have key : ∀ b M' S T Q : ℝ, b / M' * S * (T / Q) = b * T * (S / (M' * Q)) := by
      intro b M' S T Q; ring
    rw [← hd]
    exact key _ _ _ _ _
  rw [hmain]
  have hpf : ∏ i, f i ≤ ∏ i, t i := prod_le_prod (fun i _ => hf0 i) (fun i _ => hft i)
  have hpt : ∏ i, t i ≤ ∏ i, (f i + 1) :=
    prod_le_prod (fun i _ => (hf0 i).trans (hft i)) (fun i _ => htf i)
  have hres0 : 0 ≤ res := by positivity
  have habs : |A - res * ∏ i, t i| ≤ res * (∏ i, (f i + 1) - ∏ i, f i) := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hpf hres0,
      mul_le_mul_of_nonneg_left hpt hres0]
  refine habs.trans ?_
  set F := ℓ₁ / m with hF
  have hfF : ∀ i, f i ≤ F := fun i => (hft i).trans (div_le_div_of_nonneg_right (hℓ₁ i) hmR.le)
  have hF0 : 0 ≤ F := div_nonneg hℓ₁0 hmR.le
  have hb := prod_add_one_sub_prod_le univ f F (fun i _ => hf0 i) (fun i _ => hfF i)
  rw [card_univ] at hb
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hdd : d - 1 = d' := by omega
  have hpw : (F + 1) ^ d = (F + 1) * (F + 1) ^ d' := by rw [hd', pow_succ']
  rw [← hd, hpw] at hb
  have hD : ∏ i, (f i + 1) - ∏ i, f i ≤ (d : ℝ) * (F + 1) ^ d' := by
    have hF1 : 0 < F + 1 := by linarith
    have h2 : (F + 1) * (∏ i, (f i + 1) - ∏ i, f i) ≤ (F + 1) * ((d : ℝ) * (F + 1) ^ d') := by
      calc (F + 1) * (∏ i, (f i + 1) - ∏ i, f i) ≤ (d : ℝ) * ((F + 1) * (F + 1) ^ d') := hb
        _ = (F + 1) * ((d : ℝ) * (F + 1) ^ d') := by ring
    exact le_of_mul_le_mul_left h2 hF1
  have hresle : res ≤ (m : ℝ) ^ d := by
    have : ((resBox m).filter (fun w => Base w ∧ ∀ p ∈ U, E p w)).card ≤ m ^ d := by
      rw [hd, ← card_resBox (κ := κ) m]; exact card_le_card (filter_subset _ _)
    rw [hresdef]; exact_mod_cast this
  have hDnn : 0 ≤ ∏ i, (f i + 1) - ∏ i, f i := by
    linarith [hpf.trans hpt]
  have hmΛ : (m : ℝ) ≤ Λ := by
    have := hΛ U hU hUL
    rw [hmdef]; exact_mod_cast this
  calc res * (∏ i, (f i + 1) - ∏ i, f i) ≤ (m : ℝ) ^ d * ((d : ℝ) * (F + 1) ^ d') :=
        mul_le_mul hresle hD hDnn (by positivity)
    _ = (d : ℝ) * m * ((m : ℝ) * (F + 1)) ^ d' := by rw [hd', pow_succ', mul_pow]; push_cast; ring
    _ = (d : ℝ) * m * (ℓ₁ + m) ^ d' := by
        congr 2
        rw [hF]; field_simp
    _ ≤ (d : ℝ) * Λ * (ℓ₁ + Λ) ^ d' := by
        have h1 : (ℓ₁ + m) ^ d' ≤ (ℓ₁ + Λ) ^ d' :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have h2 : (d : ℝ) * m ≤ d * Λ := mul_le_mul_of_nonneg_left hmΛ (by positivity)
        exact mul_le_mul h2 h1 (pow_nonneg (by linarith) _)
          (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    _ = (d : ℝ) * Λ * (ℓ₁ + Λ) ^ (d - 1) := by rw [hdd]
end ManinKP.PrimeAP3
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3SieveMain ===
section
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Dedekind
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
lemma ne_zero_of_ne_bot' {I : Ideal R} (h : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ne, Ideal.zero_eq_bot]
theorem good_of_forall_not_mem {I J : Ideal R} (hI : I ≠ ⊥) {x : R} (hx : x ∈ I)
    (h : ∀ 𝔭 : Ideal R, 𝔭.IsMaximal → J ≤ 𝔭 → x ∉ 𝔭 * I) :
    Ideal.span {x} ⊔ J * I = I := by
  by_contra hne
  have hle : Ideal.span {x} ⊔ J * I ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) Ideal.mul_le_right
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 hle
  have hAtop : A ≠ ⊤ := by
    rintro rfl
    rw [Ideal.mul_top] at hA
    exact hne hA
  obtain ⟨𝔭, h𝔭, hA𝔭⟩ := Ideal.exists_le_maximal A hAtop
  have hJ : J ≤ 𝔭 := by
    have h1 : I * A ∣ I * J := by
      rw [Ideal.dvd_iff_le, ← hA, mul_comm I J]
      exact le_sup_right
    have h2 : A ∣ J := (mul_dvd_mul_iff_left (ne_zero_of_ne_bot' hI)).1 h1
    exact (Ideal.dvd_iff_le.1 h2).trans hA𝔭
  apply h 𝔭 h𝔭 hJ
  have hxA : x ∈ I * A := by
    rw [← hA]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  have h3 : I * A ≤ 𝔭 * I := by
    rw [mul_comm 𝔭 I]
    exact Ideal.mul_mono_right hA𝔭
  exact h3 hxA
theorem not_mem_of_good {I J 𝔭 : Ideal R} (hI : I ≠ ⊥) (h𝔭 : 𝔭 ≠ ⊤) (hJ : J ≤ 𝔭) {x : R}
    (hg : Ideal.span {x} ⊔ J * I = I) : x ∉ 𝔭 * I := by
  intro hx
  have h1 : I ≤ 𝔭 * I := by
    calc I = Ideal.span {x} ⊔ J * I := hg.symm
      _ ≤ 𝔭 * I := sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) (Ideal.mul_mono_left hJ)
  have h2 : 𝔭 * I = ⊤ * I := by
    rw [Ideal.top_mul]
    exact le_antisymm Ideal.mul_le_right h1
  exact h𝔭 (mul_right_cancel₀ (ne_zero_of_ne_bot' hI) h2)
theorem good_of_class {I 𝔮 : Ideal R} {c x : R} (hgen : Ideal.span {c} ⊔ I * 𝔮 = I)
    (hx : x ∈ I) (hxc : x - c ∈ I * 𝔮) : Ideal.span {x} ⊔ 𝔮 * I = I := by
  apply le_antisymm (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) Ideal.mul_le_right)
  calc I = Ideal.span {c} ⊔ I * 𝔮 := hgen.symm
    _ ≤ Ideal.span {x} ⊔ 𝔮 * I := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        have hc : c = x - (x - c) := by ring
        rw [hc]
        refine Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
          (Ideal.mem_sup_right ?_)
        rw [mul_comm]
        exact hxc
      · rw [mul_comm]
        exact le_sup_right
theorem not_mem_of_inClass {I 𝔮 𝔭 : Ideal R} {c x : R} (hI : I ≠ ⊥) (h𝔭 : 𝔭 ≠ ⊤)
    (h𝔮 : 𝔮 ≤ 𝔭) (hgen : Ideal.span {c} ⊔ I * 𝔮 = I) (hx : x ∈ I) (hxc : x - c ∈ I * 𝔮) :
    x ∉ 𝔭 * I :=
  not_mem_of_good hI h𝔭 h𝔮 (good_of_class hgen hx hxc)
theorem mem_mul_of_mem_mul_of_le {𝔭 𝔐 W J : Ideal R} (h𝔭 : 𝔭.IsPrime) (hW : W ≠ ⊥)
    (h𝔐 : ¬ 𝔐 ≤ 𝔭) (hJ : J * 𝔐 ≤ W) {ρ : R} (hρW : ρ ∈ W) (hρ : ρ ∈ 𝔭 * J) :
    ρ ∈ 𝔭 * W := by
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem W).2 hρW)
  have h1 : Ideal.span {ρ} * 𝔐 ≤ 𝔭 * W := by
    calc Ideal.span {ρ} * 𝔐 ≤ 𝔭 * J * 𝔐 :=
          Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 hρ)
      _ = 𝔭 * (J * 𝔐) := mul_assoc _ _ _
      _ ≤ 𝔭 * W := Ideal.mul_mono_right hJ
  rw [hA] at h1
  have h2 : W * 𝔭 ∣ W * (A * 𝔐) := by
    rw [Ideal.dvd_iff_le, ← mul_assoc, mul_comm W 𝔭]
    exact h1
  have h3 : A * 𝔐 ≤ 𝔭 := Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left (ne_zero_of_ne_bot' hW)).1 h2)
  have h4 : A ≤ 𝔭 := ((Ideal.IsPrime.mul_le h𝔭).1 h3).resolve_right h𝔐
  have hρA : ρ ∈ W * A := by
    rw [← hA]
    exact Ideal.mem_span_singleton_self ρ
  rw [mul_comm 𝔭 W]
  exact Ideal.mul_mono_right h4 hρA
theorem exists_base_point {D 𝔪 : Ideal R} {k : ℕ} {I 𝔪c : Fin 3 → Ideal R} {c : Fin 3 → R}
    {M : R} (hM : M ≠ 0) (hD : D ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥)
    (hI : ∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D)
    (h𝔪c : ∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j)
    (hc : ∀ j, c j ∈ I j ∧ Ideal.span {c j} ⊔ I j * 𝔪c j = I j)
    (hcls : ∀ x y : R, (x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0) → (y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1) →
      (x + 2 * y ∈ I 2 ∧ x + 2 * y - c 2 ∈ I 2 * 𝔪c 2)) :
    ∃ x y : R, (x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0) ∧ (y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1) ∧
      Ideal.span {x} ⊔ Ideal.span {M} * I 0 = I 0 ∧
      Ideal.span {y} ⊔ Ideal.span {M} * I 1 = I 1 ∧
      Ideal.span {x + 2 * y} ⊔ Ideal.span {M} * I 2 = I 2 := by
  classical
  have hspan : Ideal.span {M} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set T := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {M})).toFinset.filter
    (fun 𝔭 => ¬ 𝔪 ≤ 𝔭) with hTdef
  set 𝔟 : Ideal R := ∏ 𝔭 ∈ T, 𝔭 with h𝔟def
  have hTmem : ∀ 𝔭 ∈ T, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ 𝔪 ≤ 𝔭 := by
    intro 𝔭 h𝔭
    rw [hTdef, mem_filter, Multiset.mem_toFinset] at h𝔭
    obtain ⟨h1, h2⟩ := (Ideal.mem_normalizedFactors_iff hspan).1 h𝔭.1
    refine ⟨h1, ?_, h𝔭.2⟩
    rintro rfl
    exact hspan (le_bot_iff.1 h2)
  have hTmax : ∀ 𝔭 ∈ T, 𝔭.IsMaximal := fun 𝔭 h =>
    Ideal.IsPrime.isMaximal (hTmem 𝔭 h).1 (hTmem 𝔭 h).2.1
  have hT : ∀ 𝔭 : Ideal R, 𝔭.IsMaximal → Ideal.span {M} ≤ 𝔭 → ¬ 𝔪 ≤ 𝔭 → 𝔭 ∈ T := by
    intro 𝔭 hmax hle hm
    rw [hTdef, mem_filter, Multiset.mem_toFinset]
    exact ⟨(Ideal.mem_normalizedFactors_iff hspan).2 ⟨hmax.isPrime, hle⟩, hm⟩
  have h𝔟le : ∀ 𝔭 ∈ T, 𝔟 ≤ 𝔭 := fun 𝔭 h => Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h)
  have h𝔟ne : 𝔟 ≠ ⊥ := by
    rw [h𝔟def, ← Ideal.zero_eq_bot, Ne, Finset.prod_eq_zero_iff]
    push_neg
    intro 𝔭 h
    rw [Ideal.zero_eq_bot]
    exact (hTmem 𝔭 h).2.1
  have h𝔪k : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have : 𝔪 ^ k ≤ ⊥ := h0 ▸ (h𝔪c j).2
    rw [le_bot_iff, ← Ideal.zero_eq_bot] at this
    exact h𝔪 (by rw [← Ideal.zero_eq_bot]; exact pow_eq_zero_iff'.1 this |>.1)
  have hcop : ∀ j, 𝔪c j ⊔ 𝔟 = ⊤ := by
    intro j
    rw [h𝔟def]
    refine Ideal.sup_prod_eq_top fun 𝔭 h𝔭 => ?_
    by_contra hne
    have hmx := hTmax 𝔭 h𝔭
    have e : 𝔭 = 𝔪c j ⊔ 𝔭 := hmx.eq_of_le hne le_sup_right
    have hle : 𝔪c j ≤ 𝔭 := le_sup_left.trans (le_of_eq e.symm)
    apply (hTmem 𝔭 h𝔭).2.2
    haveI := hmx.isPrime
    exact Ideal.IsPrime.le_of_pow_le ((h𝔪c j).2.trans hle)
  set W : Ideal R := D * 𝔪 ^ k with hWdef
  have hW : W ≠ ⊥ := by
    rw [hWdef, ← Ideal.zero_eq_bot]
    refine mul_ne_zero (ne_zero_of_ne_bot' hD) (pow_ne_zero _ (ne_zero_of_ne_bot' h𝔪))
  obtain ⟨ρ, hρ⟩ := IsDedekindDomain.exists_sup_span_eq (I := 𝔟 * W) (J := W)
    Ideal.mul_le_right (mul_ne_zero (ne_zero_of_ne_bot' h𝔟ne) (ne_zero_of_ne_bot' hW))
  have hρW : ρ ∈ W := by
    rw [← hρ]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self ρ)
  have hρnot : ∀ 𝔭 ∈ T, ρ ∉ 𝔭 * W := by
    intro 𝔭 h𝔭 hmem
    have h1 : W ≤ 𝔭 * W := by
      calc W = 𝔟 * W ⊔ Ideal.span {ρ} := hρ.symm
        _ ≤ 𝔭 * W := sup_le (Ideal.mul_mono_left (h𝔟le 𝔭 h𝔭))
            ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    have h2 : 𝔭 * W = ⊤ * W := by
      rw [Ideal.top_mul]
      exact le_antisymm Ideal.mul_le_right h1
    exact (hTmax 𝔭 h𝔭).ne_top (mul_right_cancel₀ (ne_zero_of_ne_bot' hW) h2)
  have hWle : ∀ j, W ≤ I j := fun j => (hI j).2.1
  have hIW : ∀ j, I j * 𝔪 ^ (2 * k) ≤ W := by
    intro j
    calc I j * 𝔪 ^ (2 * k) = (𝔪 ^ k * I j) * 𝔪 ^ k := by rw [two_mul, pow_add]; ring
      _ ≤ D * 𝔪 ^ k := Ideal.mul_mono_left (hI j).2.2
  have hnot𝔐 : ∀ 𝔭 ∈ T, ¬ 𝔪 ^ (2 * k) ≤ 𝔭 := by
    intro 𝔭 h hle
    haveI := (hTmem 𝔭 h).1
    exact (hTmem 𝔭 h).2.2 (Ideal.IsPrime.le_of_pow_le hle)
  have hx0 : c 0 - ρ ∈ I 0 * 𝔪c 0 ⊔ I 0 * 𝔟 := by
    rw [← Ideal.mul_sup, hcop 0, Ideal.mul_top]
    exact Ideal.sub_mem _ (hc 0).1 (hWle 0 hρW)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx0
  have hy0 : c 1 + ρ ∈ I 1 * 𝔪c 1 ⊔ I 1 * 𝔟 := by
    rw [← Ideal.mul_sup, hcop 1, Ideal.mul_top]
    exact Ideal.add_mem _ (hc 1).1 (hWle 1 hρW)
  obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.1 hy0
  set x := c 0 - a with hxdef
  set y := c 1 - a' with hydef
  have hxρ : x - ρ = b := by rw [hxdef]; linear_combination (-1 : R) * hab
  have hyρ : y + ρ = b' := by rw [hydef]; linear_combination (-1 : R) * hab'
  have hx : x ∈ I 0 ∧ x - c 0 ∈ I 0 * 𝔪c 0 := by
    refine ⟨Ideal.sub_mem _ (hc 0).1 (Ideal.mul_le_left ha), ?_⟩
    rw [hxdef, show c 0 - a - c 0 = -a by ring]
    exact (Ideal.neg_mem_iff _).2 ha
  have hy : y ∈ I 1 ∧ y - c 1 ∈ I 1 * 𝔪c 1 := by
    refine ⟨Ideal.sub_mem _ (hc 1).1 (Ideal.mul_le_left ha'), ?_⟩
    rw [hydef, show c 1 - a' - c 1 = -a' by ring]
    exact (Ideal.neg_mem_iff _).2 ha'
  have hz := hcls x y hx hy
  have hbI : ∀ 𝔭 ∈ T, ∀ j, ∀ e ∈ I j * 𝔟, e ∈ 𝔭 * I j := by
    intro 𝔭 h𝔭 j e he
    have : I j * 𝔟 ≤ 𝔭 * I j := by
      rw [mul_comm 𝔭]; exact Ideal.mul_mono_right (h𝔟le 𝔭 h𝔭)
    exact this he
  refine ⟨x, y, hx, hy, ?_, ?_, ?_⟩
  · refine good_of_forall_not_mem (hI 0).1 hx.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 0).1 hmax.ne_top ((h𝔪c 0).1.trans hm) (hc 0).2 hx.1 hx.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hxm
      have hρ𝔭 : ρ ∈ 𝔭 * I 0 := by
        have : ρ = x - b := by rw [← hxρ]; ring
        rw [this]
        exact Ideal.sub_mem _ hxm (hbI 𝔭 h𝔭T 0 b hb)
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) (hIW 0)
        hρW hρ𝔭)
  · refine good_of_forall_not_mem (hI 1).1 hy.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 1).1 hmax.ne_top ((h𝔪c 1).1.trans hm) (hc 1).2 hy.1 hy.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hym
      have hρ𝔭 : ρ ∈ 𝔭 * I 1 := by
        have : ρ = b' - y := by rw [← hyρ]; ring
        rw [this]
        exact Ideal.sub_mem _ (hbI 𝔭 h𝔭T 1 b' hb') hym
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) (hIW 1)
        hρW hρ𝔭)
  · refine good_of_forall_not_mem (hI 2).1 hz.1 fun 𝔭 hmax hle => ?_
    by_cases hm : 𝔪 ≤ 𝔭
    · exact not_mem_of_inClass (hI 2).1 hmax.ne_top ((h𝔪c 2).1.trans hm) (hc 2).2 hz.1 hz.2
    · have h𝔭T := hT 𝔭 hmax hle hm
      intro hzm
      set J : Ideal R := I 0 ⊔ I 1 ⊔ I 2 with hJdef
      have hJW : J * 𝔪 ^ (2 * k) ≤ W := by
        rw [hJdef, Ideal.sup_mul, Ideal.sup_mul]
        exact sup_le (sup_le (hIW 0) (hIW 1)) (hIW 2)
      have hρ𝔭 : ρ ∈ 𝔭 * J := by
        have : ρ = b + 2 * b' - (x + 2 * y) := by
          linear_combination hxρ + 2 * hyρ
        rw [this]
        have hJ0 : 𝔭 * I 0 ≤ 𝔭 * J := Ideal.mul_mono_right (le_sup_left.trans le_sup_left)
        have hJ1 : 𝔭 * I 1 ≤ 𝔭 * J := Ideal.mul_mono_right (le_sup_right.trans le_sup_left)
        have hJ2 : 𝔭 * I 2 ≤ 𝔭 * J := Ideal.mul_mono_right le_sup_right
        refine Ideal.sub_mem _ (Ideal.add_mem _ (hJ0 (hbI 𝔭 h𝔭T 0 b hb))
          (Ideal.mul_mem_left _ _ (hJ1 (hbI 𝔭 h𝔭T 1 b' hb')))) (hJ2 hzm)
      exact hρnot 𝔭 h𝔭T (mem_mul_of_mem_mul_of_le hmax.isPrime hW (hnot𝔐 𝔭 h𝔭T) hJW
        hρW hρ𝔭)
theorem not_mem_of_isUnit_mk {q x : R} (h : IsUnit (Ideal.Quotient.mk (Ideal.span {q}) x))
    {𝔭 : Ideal R} (h𝔭 : 𝔭 ≠ ⊤) (hq : q ∈ 𝔭) : x ∉ 𝔭 := by
  intro hx
  obtain ⟨u, hu⟩ := h
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ Ideal.span {q})
  have h1 : Ideal.Quotient.mk (Ideal.span {q}) (x * y) = Ideal.Quotient.mk (Ideal.span {q}) 1 := by
    rw [map_mul, hy, ← hu, Units.mul_inv, map_one]
  rw [Ideal.Quotient.eq] at h1
  have h2 : x * y - 1 ∈ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 hq h1
  have h3 : (1 : R) ∈ 𝔭 := by
    have := Ideal.sub_mem 𝔭 (Ideal.mul_mem_right y 𝔭 hx) h2
    simpa using this
  exact h𝔭 ((Ideal.eq_top_iff_one _).2 h3)
lemma span_sup_congr {x x' : R} {J : Ideal R} (h : x - x' ∈ J) :
    Ideal.span {x} ⊔ J = Ideal.span {x'} ⊔ J := by
  have key : ∀ a a' : R, a - a' ∈ J → Ideal.span {a} ⊔ J ≤ Ideal.span {a'} ⊔ J := by
    intro a a' haa
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have : a = a' + (a - a') := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a'))
      (Ideal.mem_sup_right haa)
  refine le_antisymm (key x x' h) (key x' x ?_)
  have : x' - x = -(x - x') := by ring
  rw [this]
  exact J.neg_mem h
end Dedekind
section Coords
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma el_apply (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) : el b w = ∑ i, w i • b i := by
  rw [el, Basis.equivFun_symm_apply]
lemma el_add (b : Basis ι ℤ (𝓞 K)) (w w' : ι → ℤ) : el b (w + w') = el b w + el b w' := by
  rw [el, map_add]; rfl
lemma el_smul (b : Basis ι ℤ (𝓞 K)) (a : ℤ) (w : ι → ℤ) : el b (a • w) = (a : 𝓞 K) * el b w := by
  rw [el, map_zsmul, zsmul_eq_mul]; rfl
theorem el_sub_mem (b : Basis ι ℤ (𝓞 K)) {m : ℕ} {𝔞 : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∈ 𝔞)
    {w w' : ι → ℤ} (h : ∀ i, w i ≡ w' i [ZMOD m]) : el b w - el b w' ∈ 𝔞 := by
  rw [el_apply, el_apply, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨t, ht⟩ := (h i).symm.dvd
  rw [← sub_smul, ht, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  exact Ideal.mul_mem_right _ _ hm
open Classical in
theorem card_nonunit_resBox_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card ≤
      Fintype.card ι * p ^ (Fintype.card ι - 1) := by
  refine le_trans ?_ (card_nonunit_grid_le b p hp)
  refine card_le_card_of_injOn (fun v i => (v i).toNat) ?_ ?_
  · intro v hv
    rw [mem_coe, mem_filter] at hv ⊢
    have hv' : ∀ i, 0 ≤ v i ∧ v i < p := fun i => mem_Ico.1 (Fintype.mem_piFinset.1 hv.1 i)
    refine ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, ?_⟩
    · have := hv' i; show (v i).toNat < p; omega
    · have he : gridElt b (fun i => (v i).toNat) = el b v := by
        rw [gridElt, el_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Int.toNat_of_nonneg (hv' i).1]
      rw [he]
      exact hv.2
  · intro v hv v' hv' h
    have h1 : ∀ i, 0 ≤ v i := fun i =>
      (mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hv)).1 i)).1
    have h2 : ∀ i, 0 ≤ v' i := fun i =>
      (mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hv')).1 i)).1
    funext i
    have := congr_fun h i
    simp only at this
    have a1 := h1 i
    have a2 := h2 i
    omega
lemma isUnit_mk_congr (p : ℕ) {z z' : 𝓞 K} (h : z - z' ∈ Ideal.span {((p : ℤ) : 𝓞 K)}) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) z) ↔
      IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) z') := by
  rw [Ideal.Quotient.eq.2 h]
lemma natCast_mem_span_p (p : ℕ) : ((p : ℕ) : 𝓞 K) ∈ Ideal.span {((p : ℤ) : 𝓞 K)} := by
  rw [Int.cast_natCast]; exact Ideal.mem_span_singleton_self _
def lft (w : ι ⊕ ι → ℤ) : ι → ℤ := fun i => w (Sum.inl i)
def rgt (w : ι ⊕ ι → ℤ) : ι → ℤ := fun i => w (Sum.inr i)
open Classical in
theorem card_pair_nonunit_left_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) (a : ℤ) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)})
          (el b (lft w) + (a : 𝓞 K) * el b (rgt w)))).card ≤
      ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card * p ^ Fintype.card ι := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [← card_resBox (κ := ι) p, ← card_product]
  refine card_le_card_of_injOn
    (fun w => ((fun i => (lft w i + a * rgt w i) % (p : ℤ)), rgt w)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_filter]
    have hw' : ∀ j, 0 ≤ w j ∧ w j < p := fun j => mem_Ico.1 (Fintype.mem_piFinset.1 hw.1 j)
    refine ⟨⟨emod_mem_resBox p hp.pos _, ?_⟩, ?_⟩
    · have hcong : el b (fun i => (lft w i + a * rgt w i) % (p : ℤ)) -
          (el b (lft w) + (a : 𝓞 K) * el b (rgt w)) ∈ Ideal.span {((p : ℤ) : 𝓞 K)} := by
        have e : el b (lft w) + (a : 𝓞 K) * el b (rgt w) =
            el b (fun i => lft w i + a * rgt w i) := by
          rw [← el_smul, ← el_add]; rfl
        rw [e]
        exact el_sub_mem b (natCast_mem_span_p p) fun i => Int.mod_modEq _ _
      rw [isUnit_mk_congr p hcong]
      exact hw.2
    · rw [resBox, Fintype.mem_piFinset]
      intro i
      exact mem_Ico.2 (hw' (Sum.inr i))
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq, funext_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hw1 : ∀ j, 0 ≤ w j ∧ w j < p := fun j =>
      mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hw)).1 j)
    have hw2 : ∀ j, 0 ≤ w' j ∧ w' j < p := fun j =>
      mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 (mem_coe.1 hw')).1 j)
    funext j
    cases j with
    | inr i => exact h2 i
    | inl i =>
      have e1 := h1 i
      have e2 := h2 i
      simp only [lft, rgt] at e1 e2
      rw [e2] at e1
      have : w (Sum.inl i) ≡ w' (Sum.inl i) [ZMOD p] := Int.ModEq.add_right_cancel' _ e1
      unfold Int.ModEq at this
      rwa [Int.emod_eq_of_lt (hw1 _).1 (hw1 _).2, Int.emod_eq_of_lt (hw2 _).1 (hw2 _).2] at this
open Classical in
theorem card_pair_nonunit_right_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w)))).card ≤
      ((resBox (κ := ι) p).filter fun v => ¬ IsUnit
        (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b v))).card * p ^ Fintype.card ι := by
  rw [← card_resBox (κ := ι) p, ← card_product]
  refine card_le_card_of_injOn (fun w => (rgt w, lft w)) ?_ ?_
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_product, mem_filter]
    have hw' : ∀ j, w j ∈ Finset.Ico (0 : ℤ) p := fun j => Fintype.mem_piFinset.1 hw.1 j
    refine ⟨⟨Fintype.mem_piFinset.2 fun i => hw' (Sum.inr i), hw.2⟩,
      Fintype.mem_piFinset.2 fun i => hw' (Sum.inl i)⟩
  · intro w _ w' _ h
    simp only [Prod.mk.injEq, funext_iff] at h
    funext j
    cases j with
    | inl i => exact h.2 i
    | inr i => exact h.1 i
open Classical in
theorem card_pattern_resBox_le (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (hp : p.Prime) :
    ((resBox (κ := ι ⊕ ι) p).filter fun w =>
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w))) ∨
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w))) ∨
        ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)})
          (el b (lft w) + 2 * el b (rgt w)))).card ≤
      3 * (Fintype.card ι * p ^ (Fintype.card ι - 1)) * p ^ Fintype.card ι := by
  set B := Fintype.card ι * p ^ (Fintype.card ι - 1)
  have hu := card_nonunit_resBox_le b p hp
  have h0 := card_pair_nonunit_left_le b p hp 0
  have h2 := card_pair_nonunit_left_le b p hp 2
  have hr := card_pair_nonunit_right_le b p hp
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat] at h0 h2
  rw [filter_or, filter_or]
  calc _ ≤ _ := card_union_le _ _
    _ ≤ _ + (_ + _) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ B * p ^ Fintype.card ι + (B * p ^ Fintype.card ι + B * p ^ Fintype.card ι) := by
        gcongr
        · exact h0.trans (Nat.mul_le_mul_right _ hu)
        · exact hr.trans (Nat.mul_le_mul_right _ hu)
        · exact h2.trans (Nat.mul_le_mul_right _ hu)
    _ = 3 * B * p ^ Fintype.card ι := by ring
end Coords
end ManinKP.PrimeAP3
end
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section Adm
variable {K : Type*} [Field K] [NumberField K]
def SieveAdm (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (Q : ℝ) (x : 𝓞 K) : Prop :=
  InClass I 𝔮 c x ∧
    Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I = I
theorem primorial_good {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {x : 𝓞 K} (hx : x ∈ I) {M0 : ℕ} {Q : ℝ}
    (hG : Ideal.span {x} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I = I)
    (hU : ∀ p : ℕ, p.Prime → (p : ℝ) < Q → ¬ p ∣ M0 →
      IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) x)) :
    Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I = I := by
  classical
  refine good_of_forall_not_mem hI hx fun 𝔭 hmax hle hxm => ?_
  have hP : ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
  rw [primorialLt, Nat.cast_prod] at hP
  haveI := hmax.isPrime
  obtain ⟨p, hp, hp𝔭⟩ := Ideal.IsPrime.prod_mem_iff.1 hP
  rw [mem_filter] at hp
  by_cases hd : p ∣ M0
  · obtain ⟨t, ht⟩ := hd
    have hM : ((M0 : ℕ) : 𝓞 K) ∈ 𝔭 := by
      rw [ht, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hp𝔭
    exact not_mem_of_good hI hmax.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hM) hG hxm
  · have hu := hU p hp.2.1 hp.2.2 hd
    have hq : ((p : ℤ) : 𝓞 K) ∈ 𝔭 := by rw [Int.cast_natCast]; exact hp𝔭
    exact not_mem_of_isUnit_mk hu hmax.ne_top hq (Ideal.mul_le_left hxm)
lemma inClass_congr_s {I 𝔮 : Ideal (𝓞 K)} {c x x' : 𝓞 K} (h : x - x' ∈ I * 𝔮) :
    InClass I 𝔮 c x ↔ InClass I 𝔮 c x' := by
  have hI : x - x' ∈ I := Ideal.mul_le_left h
  unfold InClass
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : x' = x - (x - x') := by ring
      rw [this]; exact Ideal.sub_mem _ h1 hI
    · have : x' - c = (x - c) - (x - x') := by ring
      rw [this]; exact Ideal.sub_mem _ h2 h
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : x = x' + (x - x') := by ring
      rw [this]; exact Ideal.add_mem _ h1 hI
    · have : x - c = (x' - c) + (x - x') := by ring
      rw [this]; exact Ideal.add_mem _ h2 h
end Adm
open Classical in
def SieveTripleLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
      c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
        ((((ibox (N • u) (δ * N)) ×ˢ (ibox (N • v) (δ * N))).filter
          fun p : (ι → ℤ) × (ι → ℤ) =>
          SieveAdm (I 0) (𝔪c 0) (c 0) Q (el b p.1) ∧
          SieveAdm (I 1) (𝔪c 1) (c 1) Q (el b p.2) ∧
          SieveAdm (I 2) (𝔪c 2) (c 2) Q (el b p.1 + 2 * el b p.2)).card : ℝ)
section Preds
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
def sBase (b : Basis ι ℤ (𝓞 K)) (I 𝔪c : Fin 3 → Ideal (𝓞 K)) (c : Fin 3 → 𝓞 K) (M0 : ℕ)
    (w : ι ⊕ ι → ℤ) : Prop :=
  InClass (I 0) (𝔪c 0) (c 0) (el b (lft w)) ∧ InClass (I 1) (𝔪c 1) (c 1) (el b (rgt w)) ∧
    Ideal.span {el b (lft w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 0 = I 0 ∧
    Ideal.span {el b (rgt w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 1 = I 1 ∧
    Ideal.span {el b (lft w) + 2 * el b (rgt w)} ⊔ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 2 = I 2
def sE (b : Basis ι ℤ (𝓞 K)) (p : ℕ) (w : ι ⊕ ι → ℤ) : Prop :=
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w))) ∨
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (rgt w))) ∨
  ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : 𝓞 K)}) (el b (lft w) + 2 * el b (rgt w)))
lemma sBase_periodic (b : Basis ι ℤ (𝓞 K)) (I 𝔪c : Fin 3 → Ideal (𝓞 K)) (c : Fin 3 → 𝓞 K)
    (M0 Mb : ℕ) (hMbI : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ I j * 𝔪c j)
    (hMbG : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I j) :
    PeriodicMod Mb (sBase b I 𝔪c c M0) := by
  intro w w' h
  have hl : ∀ i, lft w i ≡ lft w' i [ZMOD Mb] := fun i => h (Sum.inl i)
  have hr : ∀ i, rgt w i ≡ rgt w' i [ZMOD Mb] := fun i => h (Sum.inr i)
  have dz : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) ∈
      Ideal.span {((M0 : ℕ) : 𝓞 K)} * I 2 := by
    have e : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) =
        (el b (lft w) - el b (lft w')) + 2 * (el b (rgt w) - el b (rgt w')) := by ring
    rw [e]
    exact Ideal.add_mem _ (el_sub_mem b (hMbG 2) hl)
      (Ideal.mul_mem_left _ _ (el_sub_mem b (hMbG 2) hr))
  unfold sBase
  rw [inClass_congr_s (el_sub_mem b (hMbI 0) hl), inClass_congr_s (el_sub_mem b (hMbI 1) hr),
    span_sup_congr (el_sub_mem b (hMbG 0) hl), span_sup_congr (el_sub_mem b (hMbG 1) hr),
    span_sup_congr dz]
lemma sE_periodic (b : Basis ι ℤ (𝓞 K)) (p : ℕ) : PeriodicMod p (sE b p) := by
  intro w w' h
  have hl : ∀ i, lft w i ≡ lft w' i [ZMOD p] := fun i => h (Sum.inl i)
  have hr : ∀ i, rgt w i ≡ rgt w' i [ZMOD p] := fun i => h (Sum.inr i)
  have dx := el_sub_mem b (natCast_mem_span_p (K := K) p) hl
  have dy := el_sub_mem b (natCast_mem_span_p (K := K) p) hr
  have dz : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) ∈
      Ideal.span {((p : ℤ) : 𝓞 K)} := by
    have e : el b (lft w) + 2 * el b (rgt w) - (el b (lft w') + 2 * el b (rgt w')) =
        (el b (lft w) - el b (lft w')) + 2 * (el b (rgt w) - el b (rgt w')) := by ring
    rw [e]
    exact Ideal.add_mem _ dx (Ideal.mul_mem_left _ _ dy)
  unfold sE
  rw [isUnit_mk_congr p dx, isUnit_mk_congr p dy, isUnit_mk_congr p dz]
end Preds
section Real
lemma box_len_le (x r : ℝ) : (((⌊x + r⌋ + 1 - ⌈x - r⌉ : ℤ)) : ℝ) ≤ 2 * r + 1 := by
  push_cast
  have := Int.floor_le (x + r)
  have := Int.le_ceil (x - r)
  linarith
lemma box_len_ge (x r : ℝ) : 2 * r - 1 ≤ (((⌊x + r⌋ + 1 - ⌈x - r⌉ : ℤ)) : ℝ) := by
  push_cast
  have := Int.lt_floor_add_one (x + r)
  have := Int.ceil_lt_add_one (x - r)
  linarith
lemma tail_small (Sg S1 : ℝ) (L n : ℕ) (h0 : 0 ≤ Sg) (h1 : Sg ≤ S1) (hS1 : 1 ≤ S1)
    (hL : 2 * Real.exp 2 * S1 ≤ (L : ℝ) + 1) :
    ∑ k ∈ Ioc L n, Sg ^ k / (k.factorial : ℝ) ≤ Real.exp (-2 * S1) / 2 := by
  set T : ℝ := ((L : ℝ) + 1) / 2 with hT
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTS : Real.exp 2 * S1 ≤ T := by rw [hT]; linarith
  have hST : Sg ≤ T := by nlinarith
  have h := tail_exp_le Sg T h0 hT0 hST L n
  have hq : Sg / T ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hT0, Real.exp_neg]
    have : Sg ≤ S1 := h1
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith
  have hq0 : 0 ≤ Sg / T := div_nonneg h0 hT0.le
  have h2 : (Sg / T) ^ (L + 1) ≤ Real.exp (-2) ^ (L + 1) := pow_le_pow_left₀ hq0 hq _
  rw [← Real.exp_nat_mul] at h2
  have h3 : (Sg / T) ^ (L + 1) * Real.exp T ≤ Real.exp (((L + 1 : ℕ) : ℝ) * -2 + T) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h4 : ((L + 1 : ℕ) : ℝ) * -2 + T ≤ -2 * S1 - Real.log 2 := by
    push_cast
    rw [hT]
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    nlinarith
  calc _ ≤ _ := h
    _ ≤ _ := h3
    _ ≤ Real.exp (-2 * S1 - Real.log 2) := Real.exp_le_exp.2 h4
    _ = Real.exp (-2 * S1) / 2 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
lemma log_three_mul_le (t : ℝ) (ht : 1 ≤ t) : Real.log (3 * t) ≤ 4 * Real.sqrt t := by
  have h3t : 0 ≤ 3 * t := by linarith
  have hs : Real.log (3 * t) = 2 * Real.log (Real.sqrt (3 * t)) := by
    rw [Real.log_sqrt h3t]; ring
  have hpos : 0 < Real.sqrt (3 * t) := Real.sqrt_pos.2 (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hpos
  have hsq : Real.sqrt (3 * t) = Real.sqrt 3 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
  have h3 : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  rw [hs]
  nlinarith
end Real
open Classical in
private lemma sieveTripleLower_box_bound
    {KF : Type*} [Field KF] [NumberField KF] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 KF)) (I 𝔪c : Fin 3 → Ideal (𝓞 KF)) (c : Fin 3 → 𝓞 KF)
    (n M0 Mb d K L : ℕ) (δ c1 c0 C3 N Q t s S1 B : ℝ)
    (P : Finset ℕ) (a c' : ι ⊕ ι → ℤ)
    (hn : Fintype.card ι = n) (hn1 : 1 ≤ n) (hκ : Fintype.card (ι ⊕ ι) = 2 * n)
    (hMb : 0 < Mb) (hBper : PeriodicMod Mb (sBase b I 𝔪c c M0))
    (hres0 : 1 ≤ ((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card)
    (hd : d = 2 * n) (hc1 : c1 = δ ^ d / (Mb : ℝ) ^ d * Real.exp (-(24 * n : ℝ)) / (3 : ℝ) ^ (24 * n) / 2)
    (hc0 : c0 = c1 / 2) (hc0pos : 0 < c0)
    (hC3 : C3 = d * (2 * δ + 2) ^ (d - 1) * 2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ) / c0)
    (hC3pos : 0 ≤ C3) (htC0 : Real.sqrt C3 ≤ t)
    (hδ : 0 < δ) (hN1 : 1 ≤ N) (hNpos : 0 < N) (hδN : 1 ≤ δ * N) (hQ2 : 2 ≤ Q) (hQ : Q ≤ Real.exp t)
    (htpos : 0 < t) (hs : s = Real.exp (t ^ 2 / 2)) (hss : s * s = N) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    (hK1 : 1 ≤ K) (hKt : (K : ℝ) ≤ 3 * t) (hQK : Q ≤ (2 : ℝ) ^ K)
    (hS1 : S1 = 12 * n * (1 + Real.log K)) (hS1ge : 1 ≤ S1)
    (hLodd : Odd L) (hL1 : 2 * Real.exp 2 * S1 ≤ (L : ℝ) + 1)
    (hBdef : B = 2 * Real.exp t) (hB1 : 1 ≤ B) (hQB : Q ≤ B)
    (hE1 : (Mb : ℝ) * B ^ (2 * L) ≤ s)
    (hPdef : P = ((range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)).filter
      (fun p : ℕ => ¬ p ∣ M0))
    (hPmem : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < Q ∧ ¬ p ∣ M0)
    (hP : ∀ p ∈ P, p.Prime ∧ Nat.Coprime Mb p) (hPbig : ∀ p ∈ P, 6 * n < p)
    (hlen : ∀ i, 2 * (δ * N) - 1 ≤ ((c' i - a i : ℤ) : ℝ) ∧ ((c' i - a i : ℤ) : ℝ) ≤ 2 * (δ * N) + 1)
    (hac : ∀ i, a i ≤ c' i) :
    c0 * N ^ d / t ^ (24 * n) ≤
      (((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card : ℝ) := by
  set Λ : ℝ := Mb * B ^ L with hΛdef
  have hΛ : ∀ U ∈ P.powerset, U.card ≤ L → ((Mb * ∏ p ∈ U, p : ℕ) : ℝ) ≤ Λ := by
    intro U hU hUL
    push_cast
    rw [hΛdef]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ p ∈ U, (p : ℝ) ≤ ∏ _p ∈ U, B := prod_le_prod (fun _ _ => by positivity)
          (fun p hp => ((hPmem p (mem_powerset.1 hU hp)).2.1.le).trans hQB)
      _ = B ^ U.card := prod_const _
      _ ≤ B ^ L := pow_le_pow_right₀ hB1 hUL
  set g : ℕ → ℝ := fun p => (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) /
    (p : ℝ) ^ Fintype.card (ι ⊕ ι) with hgdef
  set X : ℝ := (((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card : ℝ) /
    (Mb : ℝ) ^ Fintype.card (ι ⊕ ι) * ∏ i, ((c' i - a i : ℤ) : ℝ) with hXdef
  have hsieve := sieve_box_lower (by rw [hκ]; omega) Mb hMb (sBase b I 𝔪c c M0) hBper
    (fun p => sE b p) (fun p => sE_periodic b p) P hP a c' hac (2 * (δ * N) + 1)
    (fun i => (hlen i).2) L hLodd Λ hΛ X rfl g (fun p => rfl)
  have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ =>
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hg3 : ∀ p ∈ P, g p ≤ 3 * n * (1 / (p : ℝ)) := by
    intro p hp
    have hpp := (hPmem p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hc : ((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card ≤
        3 * (n * p ^ (n - 1)) * p ^ n := by
      have := card_pattern_resBox_le b p hpp
      rw [hn] at this
      refine (congrArg Finset.card ?_).le.trans this
      ext w
      simp [sE]
    have hc': (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) ≤
        3 * (n * (p : ℝ) ^ (n - 1)) * (p : ℝ) ^ n := by
      exact_mod_cast hc
    show (((resBox (κ := ι ⊕ ι) p).filter (sE b p)).card : ℝ) /
      (p : ℝ) ^ Fintype.card (ι ⊕ ι) ≤ 3 * n * (1 / (p : ℝ))
    rw [hκ, ← hd, div_le_iff₀ (by positivity)]
    have hpow : (p : ℝ) ^ d = (p : ℝ) ^ (n - 1) * (p : ℝ) ^ n * p := by
      rw [← pow_add, ← pow_succ, hd]; congr 1; omega
    rw [hpow]
    have e : 3 * (n : ℝ) * (1 / (p : ℝ)) * ((p : ℝ) ^ (n - 1) * (p : ℝ) ^ n * p) =
        3 * (n * (p : ℝ) ^ (n - 1)) * (p : ℝ) ^ n := by
      field_simp
    rw [e]
    exact hc'
  have hghalf : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 := by
    intro p hp
    refine ⟨hg0 p hp, (hg3 p hp).trans ?_⟩
    have h6 : (6 * n : ℝ) < p := by exact_mod_cast hPbig p hp
    have hp0 : (0 : ℝ) < p := by linarith only [h6, show (0 : ℝ) ≤ 6 * n by positivity]
    rw [mul_one_div, div_le_iff₀ hp0]
    linarith only [h6]
  have hSgm : ∑ p ∈ P, g p ≤ S1 := by
    calc ∑ p ∈ P, g p ≤ ∑ p ∈ P, 3 * n * (1 / (p : ℝ)) := sum_le_sum hg3
      _ = 3 * n * ∑ p ∈ P, (1 / (p : ℝ)) := by rw [mul_sum]
      _ ≤ 3 * n * ∑ p ∈ (range (2 ^ K)).filter Nat.Prime, (1 / (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
          · intro p hp
            obtain ⟨h1, h2, -⟩ := hPmem p hp
            refine mem_filter.2 ⟨mem_range.2 ?_, h1⟩
            have : (p : ℝ) < (2 : ℝ) ^ K := h2.trans_le hQK
            exact_mod_cast this
          · intro _ _ _; positivity
      _ ≤ 3 * n * (4 * (1 + Real.log K)) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_lt_two_pow K) (by positivity)
      _ = S1 := by rw [hS1]; ring
  have hSgm0 : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hg0
  have hprod : Real.exp (-2 * S1) ≤ ∏ p ∈ P, (1 - g p) :=
    (Real.exp_le_exp.2 (by linarith only [hSgm])).trans (exp_neg_le_prod_one_sub P g hghalf)
  have htail : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      Real.exp (-2 * S1) / 2 :=
    (tail_le g P hg0 L).trans (tail_small _ S1 L P.card hSgm0 hSgm hS1ge hL1)
  have hUcard : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ B ^ L := by
    have h1 := card_powerset_card_le P L
    have h2 : (P.card : ℝ) + 1 ≤ B := by
      have hPc : P.card ≤ ⌈Q⌉₊ := by
        rw [hPdef]
        exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (card_range _).le)
      have hc : (⌈Q⌉₊ : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith only [hQ2])
      have hPcR : (P.card : ℝ) ≤ ⌈Q⌉₊ := by exact_mod_cast hPc
      rw [hBdef]
      have : Q ≤ Real.exp t := hQ
      linarith only [hPcR, hc, hQ, hQ2]
    calc ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ ((P.card + 1) ^ L : ℕ) := by
          exact_mod_cast h1
      _ = ((P.card : ℝ) + 1) ^ L := by push_cast; ring
      _ ≤ B ^ L := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg P.card) zero_le_one) h2 _
  have hX : (δ * N) ^ d / (Mb : ℝ) ^ d ≤ X := by
    rw [hXdef, hκ, ← hd]
    have hMbpos : (0 : ℝ) < (Mb : ℝ) ^ d := by positivity
    have hr : (1 : ℝ) ≤ ((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card := by
      exact_mod_cast hres0
    have hpr : (δ * N) ^ d ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := by
      calc (δ * N) ^ d = ∏ _i : ι ⊕ ι, (δ * N) := by rw [prod_const, card_univ, hκ, ← hd]
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun i _ => by linarith only [(hlen i).1, hδN])
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hMbpos]
    have h0 : 0 ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := le_trans (by positivity) hpr
    calc (δ * N) ^ d ≤ ∏ i, ((c' i - a i : ℤ) : ℝ) := hpr
      _ = 1 * ∏ i, ((c' i - a i : ℤ) : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hr h0
  have hS1exp : Real.exp (-(24 * n : ℝ)) / ((3 : ℝ) ^ (24 * n) * t ^ (24 * n)) ≤
      Real.exp (-2 * S1) := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKp : Real.exp (((24 * n : ℕ) : ℝ) * Real.log K) = (K : ℝ) ^ (24 * n) := by
      rw [Real.exp_nat_mul, Real.exp_log hKpos]
    have e : Real.exp (-2 * S1) = Real.exp (-(24 * n : ℝ)) / (K : ℝ) ^ (24 * n) := by
      rw [← hKp, ← Real.exp_sub]
      congr 1
      rw [hS1]; push_cast; ring
    rw [e]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hKt _
  have hcountκ := hsieve
  rw [hκ, ← hd] at hcountκ
  have hmainlow : c1 * N ^ d / t ^ (24 * n) ≤ X * (Real.exp (-2 * S1) / 2) := by
    have hX0 : 0 ≤ (δ * N) ^ d / (Mb : ℝ) ^ d := by positivity
    calc c1 * N ^ d / t ^ (24 * n) =
        (δ * N) ^ d / (Mb : ℝ) ^ d *
          (Real.exp (-(24 * n : ℝ)) / ((3 : ℝ) ^ (24 * n) * t ^ (24 * n)) / 2) := by
          rw [hc1]; field_simp; ring
      _ ≤ X * (Real.exp (-2 * S1) / 2) := by
          apply mul_le_mul hX _ (by positivity) (by linarith only [hX0, hX])
          linarith only [hS1exp]
  have herr : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
      ((d : ℕ) * Λ * (2 * (δ * N) + 1 + Λ) ^ (d - 1)) ≤
      d * s * ((2 * δ + 2) * N) ^ (d - 1) := by
    have hΛs : Λ * B ^ L ≤ s := by
      rw [hΛdef]
      calc (Mb : ℝ) * B ^ L * B ^ L = Mb * B ^ (2 * L) := by ring
        _ ≤ s := hE1
    have hΛN : Λ ≤ N := by
      have : Λ ≤ Λ * B ^ L := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB1)
      linarith only [this, hΛs, hsN]
    have hbr : 2 * (δ * N) + 1 + Λ ≤ (2 * δ + 2) * N := by nlinarith only [hΛN, hN1]
    have hB0 : 0 < B := by linarith only [hB1]
    have hΛ0 : 0 ≤ Λ := by
      rw [hΛdef]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0.le _)
    have hδN0 : 0 ≤ δ * N := by linarith only [hδN]
    have hbr0 : 0 ≤ 2 * (δ * N) + 1 + Λ := by linarith only [hΛ0, hδN0]
    calc ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) *
          ((d : ℕ) * Λ * (2 * (δ * N) + 1 + Λ) ^ (d - 1))
        ≤ B ^ L * ((d : ℕ) * Λ * ((2 * δ + 2) * N) ^ (d - 1)) := by
          apply mul_le_mul hUcard _ (by positivity) (by positivity)
          gcongr
      _ = d * (Λ * B ^ L) * ((2 * δ + 2) * N) ^ (d - 1) := by push_cast; ring
      _ ≤ d * s * ((2 * δ + 2) * N) ^ (d - 1) := by gcongr
  have hE2 : d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n) ≤ c0 * s := by
    have hm := Real.pow_div_factorial_le_exp (t ^ 2 / 2)
      (show (0 : ℝ) ≤ t ^ 2 / 2 by positivity) (12 * n + 1)
    rw [← hs] at hm
    have htC : C3 ≤ t ^ 2 := by
      have h1 : Real.sqrt C3 ≤ t := htC0
      have := Real.sq_sqrt hC3pos
      calc C3 = Real.sqrt C3 ^ 2 := this.symm
        _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hf : (0 : ℝ) < ((12 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e : (t ^ 2 / 2) ^ (12 * n + 1) = t ^ (24 * n) * t ^ 2 / 2 ^ (12 * n + 1) := by
      rw [div_pow, ← pow_mul, show 2 * (12 * n + 1) = 24 * n + 2 by ring, pow_add]
    rw [e] at hm
    have h2 : (0 : ℝ) < 2 ^ (12 * n + 1) := by positivity
    have ht24 : 0 ≤ t ^ (24 * n) := by positivity
    rw [hC3, div_le_iff₀ hc0pos] at htC
    rw [div_div, div_le_iff₀ (by positivity)] at hm
    have key : (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) *
        (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) ≤
        (c0 * s) * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left htC ht24
      have h4 := mul_le_mul_of_nonneg_left hm hc0pos.le
      calc (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) *
            (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) =
            t ^ (24 * n) * (d * (2 * δ + 2) ^ (d - 1) * 2 ^ (12 * n + 1) *
              ((12 * n + 1).factorial : ℝ)) := by ring
        _ ≤ t ^ (24 * n) * (t ^ 2 * c0) := h3
        _ = c0 * (t ^ (24 * n) * t ^ 2) := by ring
        _ ≤ c0 * (s * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ))) := h4
        _ = (c0 * s) * (2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ)) := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  have hfinal : c0 * N ^ d / t ^ (24 * n) ≤
      (((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card : ℝ) := by
    refine le_trans ?_ hcountκ
    have hX0 : 0 ≤ X := le_trans (by positivity) hX
    have hmain : X * (Real.exp (-2 * S1) / 2) ≤
        X * ∏ p ∈ P, (1 - g p) - X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [hprod, htail]) hX0
    have hNd : N ^ d = s * s * N ^ (d - 1) := by
      rw [hss]
      have hd1 : 1 ≤ d := by rw [hd]; omega
      obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [hd', Nat.add_sub_cancel, pow_succ]; ring
    have hgap : d * s * ((2 * δ + 2) * N) ^ (d - 1) ≤ c1 * N ^ d / t ^ (24 * n) -
        c0 * N ^ d / t ^ (24 * n) := by
      have htp : 0 < t ^ (24 * n) := by positivity
      have hc1c0 : c1 - c0 = c0 := by rw [hc0]; ring
      have eq1 : c1 * N ^ d / t ^ (24 * n) - c0 * N ^ d / t ^ (24 * n) =
          c0 * N ^ d / t ^ (24 * n) := by
        rw [← sub_div, ← sub_mul, hc1c0]
      rw [eq1, le_div_iff₀ htp, hNd, mul_pow]
      have hNd1 : 0 ≤ N ^ (d - 1) := pow_nonneg hNpos.le _
      have hs0 : (0 : ℝ) ≤ s := by linarith only [hs1]
      have := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hs0 hNd1)
      calc (d : ℝ) * s * ((2 * δ + 2) ^ (d - 1) * N ^ (d - 1)) * t ^ (24 * n) =
            s * N ^ (d - 1) * (d * (2 * δ + 2) ^ (d - 1) * t ^ (24 * n)) := by ring
        _ ≤ s * N ^ (d - 1) * (c0 * s) := this
        _ = c0 * (s * s * N ^ (d - 1)) := by ring
    have h1 := hmainlow
    have h2 := hmain
    have h3 := herr
    have h4 := hgap
    linarith only [h1,h2,h3,h4]
  exact hfinal

open Classical in
private lemma sieveTripleLower_inj
    {KF : Type*} [Field KF] [NumberField KF] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 KF)) (I 𝔪c : Fin 3 → Ideal (𝓞 KF)) (c : Fin 3 → 𝓞 KF)
    (hI0 : (I 0) ≠ ⊥) (hI1 : (I 1) ≠ ⊥) (hI2 : (I 2) ≠ ⊥)
    (hcls : ∀ x y, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y))
    (M0 : ℕ) (u v : ι → ℝ) (δ N Q : ℝ) (P : Finset ℕ) (a c' : ι ⊕ ι → ℤ)
    (hPdef : P = ((range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)).filter
      (fun p : ℕ => ¬ p ∣ M0))
    (ha : a = Sum.elim (lowB (N • u) (δ * N)) (lowB (N • v) (δ * N)))
    (hc' : c' = Sum.elim (upB (N • u) (δ * N)) (upB (N • v) (δ * N))) :
    ((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card ≤
      (((ibox (N • u) (δ * N)) ×ˢ (ibox (N • v) (δ * N))).filter
          fun p : (ι → ℤ) × (ι → ℤ) =>
          SieveAdm (I 0) (𝔪c 0) (c 0) Q (el b p.1) ∧
          SieveAdm (I 1) (𝔪c 1) (c 1) Q (el b p.2) ∧
          SieveAdm (I 2) (𝔪c 2) (c 2) Q (el b p.1 + 2 * el b p.2)).card := by
  have hinj : ((Fintype.piFinset fun i => Finset.Ico (a i) (c' i)).filter
        (fun w => sBase b I 𝔪c c M0 w ∧ ∀ p ∈ P, ¬ sE b p w)).card ≤
      (((ibox (N • u) (δ * N)) ×ˢ (ibox (N • v) (δ * N))).filter
          fun p : (ι → ℤ) × (ι → ℤ) =>
          SieveAdm (I 0) (𝔪c 0) (c 0) Q (el b p.1) ∧
          SieveAdm (I 1) (𝔪c 1) (c 1) Q (el b p.2) ∧
          SieveAdm (I 2) (𝔪c 2) (c 2) Q (el b p.1 + 2 * el b p.2)).card := by
    refine card_le_card_of_injOn (fun w => (lft w, rgt w)) ?_ ?_
    · intro w hw
      rw [mem_coe, mem_filter] at hw
      obtain ⟨hwbox, hbase, hsift⟩ := hw
      obtain ⟨hcx, hcy, hgx', hgy', hgz'⟩ := hbase
      rw [mem_coe, mem_filter, mem_product]
      have hbox' := Fintype.mem_piFinset.1 hwbox
      have hunit : ∀ p : ℕ, p.Prime → (p : ℝ) < Q → ¬ p ∣ M0 → ¬ sE b p w := by
        intro p hp hpQ hpd
        refine hsift p ?_
        rw [hPdef, mem_filter, mem_filter, mem_range]
        exact ⟨⟨Nat.lt_ceil.2 hpQ, hp, hpQ⟩, hpd⟩
      have hz2 := hcls _ _ hcx hcy
      refine ⟨⟨?_, ?_⟩, ⟨hcx, ?_⟩, ⟨hcy, ?_⟩, ⟨hz2, ?_⟩⟩
      · rw [ibox, Fintype.mem_piFinset]
        intro i
        have := hbox' (Sum.inl i)
        simpa [ha, hc', lft] using this
      · rw [ibox, Fintype.mem_piFinset]
        intro i
        have := hbox' (Sum.inr i)
        simpa [ha, hc', rgt] using this
      · exact primorial_good hI0 hcx.1 hgx' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.1
      · exact primorial_good hI1 hcy.1 hgy' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.2.1
      · exact primorial_good hI2 hz2.1 hgz' fun p hp hpQ hpd => by
          have := hunit p hp hpQ hpd
          unfold sE at this
          push_neg at this
          exact this.2.2
    · intro w _ w' _ h
      simp only [Prod.mk.injEq, funext_iff, lft, rgt] at h
      funext j
      cases j with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
  exact hinj

theorem sieveTripleLower : SieveTripleLower := by
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  classical
  set n := Fintype.card ι with hn
  haveI : Nonempty ι := b.index_nonempty
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hκ : Fintype.card (ι ⊕ ι) = 2 * n := by rw [Fintype.card_sum, hn]; ring
  have h𝔪c0 : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have h1 : 𝔪 ^ k ≤ ⊥ := h0 ▸ (h𝔪c j).2
    rw [le_bot_iff, ← Ideal.zero_eq_bot] at h1
    exact h𝔪 (by rw [← Ideal.zero_eq_bot]; exact (pow_eq_zero_iff'.1 h1).1)
  have hIm : ∀ j, I j * 𝔪c j ≠ ⊥ := fun j => by
    rw [← Ideal.zero_eq_bot]
    exact mul_ne_zero (ne_zero_of_ne_bot' (hI j).1) (ne_zero_of_ne_bot' (h𝔪c0 j))
  set M0 : ℕ := (6 * n).factorial * ∏ j : Fin 3, Ideal.absNorm (I j * 𝔪c j) with hM0def
  have hM0 : 0 < M0 := Nat.mul_pos (Nat.factorial_pos _)
    (prod_pos fun j _ => Nat.pos_of_ne_zero fun h => hIm j (Ideal.absNorm_eq_zero_iff.1 h))
  have hdvdM0 : ∀ j, Ideal.absNorm (I j * 𝔪c j) ∣ M0 := fun j =>
    Dvd.dvd.mul_left (dvd_prod_of_mem _ (mem_univ j)) _
  have hdvdI : ∀ j, Ideal.absNorm (I j) ∣ M0 := fun j =>
    (Dvd.intro _ (map_mul Ideal.absNorm (I j) (𝔪c j)).symm).trans (hdvdM0 j)
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ 6 * n → p ∣ M0 := fun p hp hle =>
    Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos hle) _
  set Mb : ℕ := M0 * M0 with hMbdef
  have hMb : 0 < Mb := Nat.mul_pos hM0 hM0
  have hMbI : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ I j * 𝔪c j := by
    intro j
    obtain ⟨t, ht⟩ := Dvd.dvd.mul_right (hdvdM0 j) M0
    rw [hMbdef, ht, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hM0I : ∀ j, ((M0 : ℕ) : 𝓞 K) ∈ I j := by
    intro j
    obtain ⟨t, ht⟩ := hdvdI j
    rw [ht, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hMbG : ∀ j, ((Mb : ℕ) : 𝓞 K) ∈ Ideal.span {((M0 : ℕ) : 𝓞 K)} * I j := by
    intro j
    rw [show ((Mb : ℕ) : 𝓞 K) = ((M0 : ℕ) : 𝓞 K) * ((M0 : ℕ) : 𝓞 K) from by rw [hMbdef]; exact Nat.cast_mul M0 M0]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hM0I j)
  have hBper := sBase_periodic b I 𝔪c c M0 Mb hMbI hMbG
  have hM0K : ((M0 : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hM0.ne'
  obtain ⟨x0, y0, hx0, hy0, hgx, hgy, hgz⟩ :=
    exists_base_point (M := ((M0 : ℕ) : 𝓞 K)) hM0K hD h𝔪 hI h𝔪c hc hcls
  have hres0 : 1 ≤ ((resBox (κ := ι ⊕ ι) Mb).filter (sBase b I 𝔪c c M0)).card := by
    set w0 : ι ⊕ ι → ℤ := Sum.elim (b.equivFun x0) (b.equivFun y0) with hw0
    have ex : el b (lft w0) = x0 := by
      exact b.equivFun.symm_apply_apply x0
    have ey : el b (rgt w0) = y0 := by
      exact b.equivFun.symm_apply_apply y0
    have hb0 : sBase b I 𝔪c c M0 w0 := by
      unfold sBase
      rw [ex, ey]
      exact ⟨hx0, hy0, hgx, hgy, hgz⟩
    have hb1 : sBase b I 𝔪c c M0 (fun j => w0 j % (Mb : ℤ)) :=
      (hBper _ _ fun j => (Int.mod_modEq (w0 j) Mb).symm).1 hb0
    exact card_pos.2 ⟨_, mem_filter.2 ⟨emod_mem_resBox Mb hMb _, hb1⟩⟩
  set d : ℕ := 2 * n with hd
  set c1 : ℝ := δ ^ d / (Mb : ℝ) ^ d * Real.exp (-(24 * n : ℝ)) / (3 : ℝ) ^ (24 * n) / 2
    with hc1
  have hc1pos : 0 < c1 := by
    have : (0 : ℝ) < Mb := by exact_mod_cast hMb
    rw [hc1]; positivity
  set c0 : ℝ := c1 / 2 with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  set C3 : ℝ := d * (2 * δ + 2) ^ (d - 1) * 2 ^ (12 * n + 1) * ((12 * n + 1).factorial : ℝ) / c0
    with hC3
  have hC3pos : 0 ≤ C3 := by rw [hC3]; positivity
  set t0 : ℝ := max (max 1 ((16000 * n : ℝ) ^ 2))
    (max (2 * Real.sqrt (Real.log Mb)) (Real.sqrt C3)) with ht0
  set N0 : ℝ := max (Real.exp (t0 ^ 2)) (1 / δ) with hN0
  refine ⟨c0, ((12 * n : ℕ) : ℝ), N0, hc0pos, fun N hN Q hQ2 hQ => ?_⟩
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ Real.exp (t0 ^ 2) := Real.one_le_exp (sq_nonneg _)
    exact this.trans ((le_max_left _ _).trans hN)
  have hNpos : 0 < N := by linarith only [hN1]
  have hδN : 1 ≤ δ * N := by
    have h1 : 1 / δ ≤ N := (le_max_right _ _).trans hN
    rw [div_le_iff₀ hδ] at h1; linarith only [h1]
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  set t : ℝ := Real.sqrt (Real.log N) with htdef
  have htN : Real.log N ^ ((1 : ℝ) / 2) = t := by rw [htdef, Real.sqrt_eq_rpow]
  rw [htN] at hQ
  have ht0pos : 0 ≤ t0 := (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  have htt0 : t0 ≤ t := by
    rw [htdef]
    refine Real.le_sqrt_of_sq_le ?_
    have : Real.exp (t0 ^ 2) ≤ N := (le_max_left _ _).trans hN
    have h2 := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at h2
  have ht1 : 1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans htt0
  have htpos : 0 < t := by linarith only [ht1]
  have htsq : t ^ 2 = Real.log N := Real.sq_sqrt hlogN
  have hNexp : N = Real.exp (t ^ 2) := by rw [htsq, Real.exp_log hNpos]
  set s : ℝ := Real.exp (t ^ 2 / 2) with hs
  have hss : s * s = N := by rw [hs, ← Real.exp_add, hNexp]; ring_nf
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have hsN : s ≤ N := by nlinarith only [hss, hs1]
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  set K : ℕ := ⌈t / Real.log 2⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by
    rw [hK]; exact (Nat.ceil_pos.2 (div_pos htpos (by linarith only [hlog2]))).ne')
  have hKt : (K : ℝ) ≤ 3 * t := by
    have h1 : (K : ℝ) < t / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg htpos.le (by linarith only [hlog2] : (0 : ℝ) ≤ Real.log 2))
    have h2 : t / Real.log 2 ≤ 2 * t := by rw [div_le_iff₀ (by linarith only [hlog2, htpos])]; nlinarith only [hlog2, htpos]
    linarith only [h1, h2, ht1]
  have hQK : Q ≤ (2 : ℝ) ^ K := by
    refine hQ.trans ?_
    have h1 : t / Real.log 2 ≤ K := Nat.le_ceil _
    rw [div_le_iff₀ (by linarith only [hlog2])] at h1
    calc Real.exp t ≤ Real.exp (K * Real.log 2) := Real.exp_le_exp.2 h1
      _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  set S1 : ℝ := 12 * n * (1 + Real.log K) with hS1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  have hS1ge : 1 ≤ S1 := by
    rw [hS1]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith only [this, hlogK]
  have hS1le : S1 ≤ 60 * n * Real.sqrt t := by
    have h1 : Real.log K ≤ Real.log (3 * t) :=
      Real.log_le_log (by exact_mod_cast hK1) hKt
    have h2 := log_three_mul_le t ht1
    have h3 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht1
    have : (0 : ℝ) ≤ n := by positivity
    have h5 : 1 + Real.log K ≤ 5 * Real.sqrt t := by linarith only [h1, h2, h3]
    calc S1 = 12 * n * (1 + Real.log K) := hS1
      _ ≤ 12 * n * (5 * Real.sqrt t) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 60 * n * Real.sqrt t := by ring
  set L : ℕ := 2 * ⌈Real.exp 2 * S1⌉₊ + 1 with hLdef
  have hLodd : Odd L := ⟨_, rfl⟩
  have hL1 : 2 * Real.exp 2 * S1 ≤ (L : ℝ) + 1 := by
    have := Nat.le_ceil (Real.exp 2 * S1)
    rw [hLdef]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; linarith only [this]
  have he2 : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith only [this, Real.exp_pos 1]
  have hL2 : (L : ℝ) ≤ 1000 * n * Real.sqrt t := by
    have hS0 : 0 ≤ S1 := by linarith only [hS1ge]
    have h1 : (⌈Real.exp 2 * S1⌉₊ : ℝ) < Real.exp 2 * S1 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ Real.sqrt t := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h4 : Real.exp 2 * S1 ≤ 8 * S1 := mul_le_mul_of_nonneg_right he2.le hS0
    have h5 : (1 : ℝ) ≤ n * Real.sqrt t := by nlinarith only [hn1', h3]
    have hLc : (L : ℝ) = 2 * (⌈Real.exp 2 * S1⌉₊ : ℝ) + 1 := by rw [hLdef]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [hLc]
    nlinarith only [h4, h1, h5, hS1le]
  set B : ℝ := 2 * Real.exp t with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith only [Real.one_le_exp htpos.le]
  have hQB : Q ≤ B := by rw [hBdef]; nlinarith only [Real.exp_pos t, hQ]
  have hE1 : (Mb : ℝ) * B ^ (2 * L) ≤ s := by
    have hMbpos : (0 : ℝ) < Mb := by exact_mod_cast hMb
    have hB : B ^ (2 * L) = Real.exp (((2 * L : ℕ) : ℝ) * (Real.log 2 + t)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num), hBdef]
    rw [hB, hs, ← Real.exp_log hMbpos, ← Real.exp_add, Real.exp_le_exp]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    have hsqt : (16000 * n : ℝ) ≤ Real.sqrt t := by
      have : (16000 * n : ℝ) ^ 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans htt0
      calc (16000 * n : ℝ) = Real.sqrt ((16000 * n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt this
    have hlogMb : 4 * Real.log Mb ≤ t ^ 2 := by
      have h0 : 0 ≤ Real.log Mb := Real.log_nonneg (by exact_mod_cast hMb)
      have h1 : 2 * Real.sqrt (Real.log Mb) ≤ t :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans htt0
      have h2 := Real.sq_sqrt h0
      nlinarith only [h1, h2, Real.sqrt_nonneg (Real.log Mb), htpos]
    have hlt : Real.log 2 + t ≤ 2 * t := by linarith only [hlog2', ht1]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hL0 : (0 : ℝ) ≤ L := by positivity
    push_cast
    have h1 : 2 * (L : ℝ) * (Real.log 2 + t) ≤ 2 * (1000 * n * Real.sqrt t) * (2 * t) := by
      have : 0 ≤ Real.log 2 + t := by linarith only [hlog2, htpos]
      have := mul_le_mul hL2 hlt this (by positivity)
      nlinarith only [this]
    have h2 : 2 * (1000 * n * Real.sqrt t) * (2 * t) ≤ t ^ 2 / 4 := by
      have : 4000 * n * Real.sqrt t * t ≤ Real.sqrt t * Real.sqrt t * t / 4 := by
        have hst : 0 ≤ Real.sqrt t * t := by positivity
        nlinarith only [hsqt, hst]
      rw [hsq] at this
      nlinarith only [this]
    nlinarith only [h1, h2, hlogMb]
  set P : Finset ℕ := ((range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)).filter
    (fun p : ℕ => ¬ p ∣ M0) with hPdef
  have hPmem : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < Q ∧ ¬ p ∣ M0 := by
    intro p hp
    rw [hPdef, mem_filter, mem_filter] at hp
    exact ⟨hp.1.2.1, hp.1.2.2, hp.2⟩
  have hP : ∀ p ∈ P, p.Prime ∧ Nat.Coprime Mb p := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hPmem p hp
    have : Nat.Coprime M0 p := ((Nat.Prime.coprime_iff_not_dvd h1).2 h3).symm
    exact ⟨h1, Nat.coprime_mul_iff_left.2 ⟨this, this⟩⟩
  have hPbig : ∀ p ∈ P, 6 * n < p := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hPmem p hp
    by_contra h
    exact h3 (hsmall p h1 (not_lt.1 h))
  set a : ι ⊕ ι → ℤ := Sum.elim (lowB (N • u) (δ * N)) (lowB (N • v) (δ * N)) with ha
  set c' : ι ⊕ ι → ℤ := Sum.elim (upB (N • u) (δ * N)) (upB (N • v) (δ * N)) with hc'
  have hlen : ∀ i, 2 * (δ * N) - 1 ≤ ((c' i - a i : ℤ) : ℝ) ∧
      ((c' i - a i : ℤ) : ℝ) ≤ 2 * (δ * N) + 1 := by
    intro i
    cases i with
    | inl j =>
      simp only [ha, hc', Sum.elim_inl, lowB, upB]
      exact ⟨box_len_ge _ _, box_len_le _ _⟩
    | inr j =>
      simp only [ha, hc', Sum.elim_inr, lowB, upB]
      exact ⟨box_len_ge _ _, box_len_le _ _⟩
  have hac : ∀ i, a i ≤ c' i := by
    intro i
    have h := (hlen i).1
    have : (0 : ℝ) < ((c' i - a i : ℤ) : ℝ) + 1 := by linarith only [h, hδN]
    have h2' : ((-1 : ℤ) : ℝ) < ((c' i - a i : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_one]; linarith only [this]
    have h2 : (-1 : ℤ) < c' i - a i := Int.cast_lt.1 h2'
    omega
  have hfinal := sieveTripleLower_box_bound b I 𝔪c c n M0 Mb d K L δ c1 c0 C3 N Q t s S1 B P a c'
    hn hn1 hκ hMb hBper hres0 hd hc1 hc0 hc0pos hC3 hC3pos
    (((le_max_right _ _).trans (le_max_right _ _)).trans htt0)
    hδ hN1 hNpos hδN hQ2 hQ htpos hs hss hs1 hsN hK1 hKt hQK hS1 hS1ge hLodd hL1 hBdef hB1 hQB
    hE1 hPdef hPmem hP hPbig hlen hac
  have hlogC : Real.log N ^ (-((12 * n : ℕ) : ℝ)) = (t ^ (24 * n))⁻¹ := by
    rw [Real.rpow_neg hlogN, Real.rpow_natCast, ← htsq, ← pow_mul]
    ring_nf
  rw [hlogC, ← div_eq_mul_inv]
  refine hfinal.trans ?_
  have hinj := sieveTripleLower_inj b I 𝔪c c (hI 0).1 (hI 1).1 (hI 2).1 hcls M0 u v δ N Q P a c' hPdef ha hc'
  exact_mod_cast hinj
end ManinKP.PrimeAP3
end
end

-- === Inlined PrimeAP3 defs from ZywinaAssembly ===
section
namespace ManinKP
open IsDedekindDomain NumberField
def InAdicBall {K : Type*} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    (x₀ x : K) (N : ℕ) : Prop :=
  p.valuation K (x - x₀) ≤ WithZero.exp (-(N : ℤ))
def PrimeAP3Triple {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (a b : S.integer K) : Prop :=
  Prime a ∧ Prime (a + b) ∧ Prime (a - b) ∧
    ¬ Associated a (a + b) ∧ ¬ Associated a (a - b) ∧ ¬ Associated (a + b) (a - b)
def PrimeAP3NumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a₀ b₀ : HeightOneSpectrum (𝓞 K) → K) (N : ℕ) (ε : ℝ), 0 < ε →
    ∃ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ p ∈ S, InAdicBall p (a₀ p) (a : K) N ∧ InAdicBall p (b₀ p) (b : K) N) ∧
      (∀ (w : InfinitePlace K) (hw : w.IsReal),
        |InfinitePlace.embedding_of_isReal hw (a : K) / InfinitePlace.embedding_of_isReal hw (b : K)
            - 1 / 2| < ε ∧
          0 < InfinitePlace.embedding_of_isReal hw (b : K)) ∧
      PrimeAP3Triple (S : Set (HeightOneSpectrum (𝓞 K))) a b
end ManinKP
end

-- === MOD: Mathproof.Manin72Full.DischargePrimeAP3Package ===
section
section
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section StrongHelpers
lemma tcount_le_badPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) (B : ℝ) (hB : 0 ≤ B)
    (hf₁ : ∀ x ∈ A₁, 0 ≤ f₁ x ∧ f₁ x ≤ B) (hf₂ : ∀ x ∈ A₂, 0 ≤ f₂ x ∧ f₂ x ≤ B)
    (hf₃ : ∀ x ∈ A₃, 0 ≤ f₃ x ∧ f₃ x ≤ B)
    (Bad : (ι → ℤ) × (ι → ℤ) → Prop) [DecidablePred Bad]
    (hbad : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≠ 0 → Bad (x, y)) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ ≤ B ^ 3 * (((A₁ ×ˢ A₂).filter Bad).card : ℝ) := by
  rw [tcount_eq_double A₁ A₂ A₃ f₁ f₂ f₃ h, Finset.card_filter, Nat.cast_sum, Finset.mul_sum,
    Finset.sum_product]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  by_cases hz : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) = 0
  · rw [hz]; exact mul_nonneg (pow_nonneg hB 3) (Nat.cast_nonneg _)
  · rw [if_pos (hbad x hx y hy hz), Nat.cast_one, mul_one]
    have h3 := h x hx y hy
    have := mul_le_mul (mul_le_mul (hf₁ x hx).2 (hf₂ y hy).2 (hf₂ y hy).1 hB) (hf₃ _ h3).2
      (hf₃ _ h3).1 (mul_nonneg hB hB)
    linarith [show B * B * B = B ^ 3 by ring]
lemma card_filter_prod_le_left {α β : Type*} (A₁ : Finset α) (A₂ : Finset β)
    (R : α × β → Prop) [DecidablePred R] (m : ℝ)
    (h : ∀ x ∈ A₁, ((A₂.filter fun y => R (x, y)).card : ℝ) ≤ m) :
    (((A₁ ×ˢ A₂).filter R).card : ℝ) ≤ A₁.card * m := by
  have e : ((A₁ ×ˢ A₂).filter R).card = ∑ x ∈ A₁, (A₂.filter fun y => R (x, y)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [e, Nat.cast_sum]
  calc ∑ x ∈ A₁, (((A₂.filter fun y => R (x, y)).card : ℕ) : ℝ) ≤ ∑ _x ∈ A₁, m :=
        Finset.sum_le_sum h
    _ = A₁.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
lemma card_filter_prod_le_right {α β : Type*} (A₁ : Finset α) (A₂ : Finset β)
    (R : α × β → Prop) [DecidablePred R] (m : ℝ)
    (h : ∀ y ∈ A₂, ((A₁.filter fun x => R (x, y)).card : ℝ) ≤ m) :
    (((A₁ ×ˢ A₂).filter R).card : ℝ) ≤ A₂.card * m := by
  have e : ((A₁ ×ˢ A₂).filter R).card = ∑ y ∈ A₂, (A₁.filter fun x => R (x, y)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter]
  rw [e, Nat.cast_sum]
  calc ∑ y ∈ A₂, (((A₁.filter fun x => R (x, y)).card : ℕ) : ℝ) ≤ ∑ _y ∈ A₂, m :=
        Finset.sum_le_sum h
    _ = A₂.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
lemma card_filter_or_le {γ : Type*} [DecidableEq γ] (s : Finset γ) (R p q : γ → Prop) [DecidablePred R]
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, R a → p a ∨ q a) :
    ((s.filter R).card : ℝ) ≤ (s.filter p).card + (s.filter q).card := by
  have hsub : s.filter R ⊆ s.filter p ∪ s.filter q := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases h a ha.1 ha.2 with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha.1, h'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha.1, h'⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
lemma card_filter_le_of_injOn {α β : Type*} (s : Finset α) (t : Finset β) (p : α → Prop)
    (q : β → Prop) [DecidablePred p] [DecidablePred q] (f : α → β)
    (hf : ∀ a ∈ s, p a → f a ∈ t ∧ q (f a)) (hinj : Function.Injective f) :
    ((s.filter p).card : ℝ) ≤ (t.filter q).card := by
  exact_mod_cast Finset.card_le_card_of_injOn f
    (fun a ha => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 (hf a h1 h2))
    (fun a _ a' _ h => hinj h)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
lemma exists_prime_factor_of_vonMangoldtA {a : Ideal (𝓞 K)} {x : 𝓞 K}
    (h : vonMangoldtA a x ≠ 0) (hpp : ¬ IsPrimePowGen a x) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.span {x} = a * P := by
  obtain ⟨p, hp, hp0, m, hm, hspan, -⟩ := vonMangoldtA_spec h
  have hm1 : m = 1 := by
    by_contra hne
    exact hpp ⟨p, hp, hp0, m, by omega, hspan⟩
  subst hm1
  exact ⟨p, hp, hp0, by rw [hspan, pow_one]⟩
open Classical in
theorem card_fibre_coord (b : Basis ι ℤ (𝓞 K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A : Finset (ι → ℤ), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) → ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      ((A.filter fun w => Ideal.span {el b w} = J).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) + 1) ^
            NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  refine ⟨C, hC, fun R hR A hA J hJ => ?_⟩
  have himg := h _ hR (A.image (el b)) J hJ (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact canNorm_el_le b w R (hA w hw))
  refine le_trans ?_ himg
  rw [Finset.filter_image, Finset.card_image_of_injective _ (el_injective b)]
end StrongHelpers
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
section BadPairs
lemma card_filter_le_nine {γ : Type*} (s : Finset γ) (R d1 d2 d3 d4 d5 d6 d7 d8 d9 : γ → Prop)
    [DecidablePred R] [DecidablePred d1] [DecidablePred d2] [DecidablePred d3]
    [DecidablePred d4] [DecidablePred d5] [DecidablePred d6] [DecidablePred d7]
    [DecidablePred d8] [DecidablePred d9]
    (h : ∀ a ∈ s, R a → d1 a ∨ d2 a ∨ d3 a ∨ d4 a ∨ d5 a ∨ d6 a ∨ d7 a ∨ d8 a ∨ d9 a) :
    ((s.filter R).card : ℝ) ≤ (s.filter d1).card + (s.filter d2).card + (s.filter d3).card +
      (s.filter d4).card + (s.filter d5).card + (s.filter d6).card + (s.filter d7).card +
      (s.filter d8).card + (s.filter d9).card := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have n : ∀ (q : Prop) [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
    split_ifs <;> norm_num
  have n1 := n (d1 a); have n2 := n (d2 a); have n3 := n (d3 a)
  have n4 := n (d4 a); have n5 := n (d5 a); have n6 := n (d6 a)
  have n7 := n (d7 a); have n8 := n (d8 a); have n9 := n (d9 a)
  by_cases hR : R a
  · rw [if_pos hR]
    rcases h a ha hR with h | h | h | h | h | h | h | h | h <;> (rw [if_pos h]; linarith)
  · rw [if_neg hR]; linarith
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def BadPair (b : Basis ι ℤ (𝓞 K)) (I : Fin 3 → Ideal (𝓞 K)) (T : Finset (Ideal (𝓞 K)))
    (p : (ι → ℤ) × (ι → ℤ)) : Prop :=
  IsPrimePowGen (I 0) (el b p.1) ∨ IsPrimePowGen (I 1) (el b p.2) ∨
  IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2)) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P) ∨
  (∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) ∨
  (∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
lemma add_two_left_injective (y : ι → ℤ) : Function.Injective fun x : ι → ℤ => x + (2 : ℤ) • y :=
  add_left_injective _
lemma add_two_right_injective (x : ι → ℤ) : Function.Injective fun y : ι → ℤ => x + (2 : ℤ) • y := by
  intro y y' h
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  omega
lemma ideal_mul_ne_bot {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hP : P ≠ ⊥) : I * P ≠ ⊥ := by
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hI h
  · exact hP h
lemma ideal_mul_left_cancel {I P P' : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h : I * P = I * P') : P = P' := by
  have hI0 : I ≠ 0 := by rw [Ideal.zero_eq_bot]; exact hI
  exact mul_left_cancel₀ hI0 h
open Classical in
theorem card_badPair_le (b : Basis ι ℤ (𝓞 K)) (I : Fin 3 → Ideal (𝓞 K)) (hI : ∀ j, I j ≠ ⊥)
    (T : Finset (Ideal (𝓞 K))) :
    ∃ Cp Cf : ℝ, 0 ≤ Cp ∧ 0 ≤ Cf ∧ ∀ R : ℝ, 2 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A₁ A₂ A₃ : Finset (ι → ℤ), (∀ w ∈ A₁, ∀ i, |(w i : ℝ)| ≤ R) →
      (∀ w ∈ A₂, ∀ i, |(w i : ℝ)| ≤ R) → (∀ w ∈ A₃, ∀ i, |(w i : ℝ)| ≤ R) →
      (∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) → ∀ V : ℝ, (A₁.card : ℝ) ≤ V →
      (A₂.card : ℝ) ≤ V →
      (((A₁ ×ˢ A₂).filter (BadPair b I T)).card : ℝ) ≤
        3 * (Cp * ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ (NumberField.Units.rank K + 1)) * V +
        3 * (T.card + 1) * (Nat.card (NumberField.Units.torsion K) *
          (2 * Cf * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) + 1) ^
            NumberField.Units.rank K) * V := by
  obtain ⟨Cp0, hCp0, hp0⟩ := card_primePow_coord b (I 0) (hI 0)
  obtain ⟨Cp1, hCp1, hp1⟩ := card_primePow_coord b (I 1) (hI 1)
  obtain ⟨Cp2, hCp2, hp2⟩ := card_primePow_coord b (I 2) (hI 2)
  obtain ⟨Cf, hCf, hf⟩ := card_fibre_coord b
  refine ⟨Cp0 + Cp1 + Cp2, Cf, by linarith, hCf,
    fun R hR A₁ A₂ A₃ h1 h2 h3 hs V hV1 hV2 => ?_⟩
  set Cb := ∑ i, canNorm ((b i : 𝓞 K) : K) with hCb
  have hlog0 : 0 ≤ Real.log (Cb * R) := Real.log_nonneg (by linarith)
  have hCbR : 0 ≤ Cb * R := by linarith
  set G := (Cp0 + Cp1 + Cp2) * (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
    Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) with hGdef
  set F := (Nat.card (NumberField.Units.torsion K) : ℝ) *
    (2 * Cf * Real.log (Cb * R) + 1) ^ NumberField.Units.rank K with hFdef
  have hF0 : 0 ≤ F := by rw [hFdef]; positivity
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hV0 : 0 ≤ V := le_trans (Nat.cast_nonneg _) hV1
  have hG : ∀ (j : Fin 3) (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => IsPrimePowGen (I j) (el b w)).card : ℝ) ≤ G := by
    intro j A hA
    have hle : ∀ Cj : ℝ, 0 ≤ Cj → Cj ≤ Cp0 + Cp1 + Cp2 →
        Cj * (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) ≤ G := by
      intro Cj h0 hle
      have : 0 ≤ (Cb * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log (Cb * R) ^ (NumberField.Units.rank K + 1) := by positivity
      rw [hGdef, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle this
    fin_cases j
    · exact (hp0 R hR A hA).trans (hle Cp0 hCp0 (by linarith))
    · exact (hp1 R hR A hA).trans (hle Cp1 hCp1 (by linarith))
    · exact (hp2 R hR A hA).trans (hle Cp2 hCp2 (by linarith))
  have hFib : ∀ (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) → ∀ J : Ideal (𝓞 K),
      J ≠ ⊥ → ((A.filter fun w => Ideal.span {el b w} = J).card : ℝ) ≤ F :=
    fun A hA J hJ => hf R (by linarith) A hA J hJ
  have hT : ∀ (j : Fin 3) (A : Finset (ι → ℤ)), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P).card : ℝ) ≤
        T.card * F := by
    intro j A hA
    have hsub : (A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P) ⊆
        (T.filter fun P => P ≠ ⊥).biUnion
          fun P => A.filter fun w => Ideal.span {el b w} = I j * P := by
      intro w hw
      obtain ⟨hwA, P, hPT, hP0, hsp⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_biUnion.2 ⟨P, Finset.mem_filter.2 ⟨hPT, hP0⟩,
        Finset.mem_filter.2 ⟨hwA, hsp⟩⟩
    calc ((A.filter fun w => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b w} = I j * P).card : ℝ)
        ≤ ∑ P ∈ T.filter (fun P => P ≠ ⊥),
            ((A.filter fun w => Ideal.span {el b w} = I j * P).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ T.filter (fun P => P ≠ ⊥), F := Finset.sum_le_sum fun P hP =>
          hFib A hA _ (ideal_mul_ne_bot (hI j) (Finset.mem_filter.1 hP).2)
      _ = (T.filter fun P => P ≠ ⊥).card * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T.card * F := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le _ _) hF0
  have c := card_filter_le_nine (A₁ ×ˢ A₂) (BadPair b I T)
    (fun p => IsPrimePowGen (I 0) (el b p.1)) (fun p => IsPrimePowGen (I 1) (el b p.2))
    (fun p => IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2)))
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P)
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P)
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P)
    (fun a _ h => h)
  have d1 := card_filter_prod_le_right A₁ A₂ (fun p => IsPrimePowGen (I 0) (el b p.1)) G
    (fun y _ => hG 0 A₁ h1)
  have d2 := card_filter_prod_le_left A₁ A₂ (fun p => IsPrimePowGen (I 1) (el b p.2)) G
    (fun x _ => hG 1 A₂ h2)
  have d3 := card_filter_prod_le_right A₁ A₂
    (fun p => IsPrimePowGen (I 2) (el b (p.1 + (2 : ℤ) • p.2))) G
    (fun y hy => (card_filter_le_of_injOn A₁ A₃ _ (fun z => IsPrimePowGen (I 2) (el b z))
      (fun x => x + (2 : ℤ) • y) (fun x hx hp => ⟨hs x hx y hy, hp⟩)
      (add_two_left_injective y)).trans (hG 2 A₃ h3))
  have d4 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P) (T.card * F)
    (fun y _ => hT 0 A₁ h1)
  have d5 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P) (T.card * F)
    (fun x _ => hT 1 A₂ h2)
  have d6 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) (T.card * F)
    (fun y hy => (card_filter_le_of_injOn A₁ A₃ _
      (fun z => ∃ P ∈ T, P ≠ ⊥ ∧ Ideal.span {el b z} = I 2 * P)
      (fun x => x + (2 : ℤ) • y) (fun x hx hp => ⟨hs x hx y hy, hp⟩)
      (add_two_left_injective y)).trans (hT 2 A₃ h3))
  have d7 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧ Ideal.span {el b p.2} = I 1 * P) F
    (fun x _ => by
      by_cases hx0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b x} = I 0 * P
      · obtain ⟨P0, hP0, hs0⟩ := hx0
        refine (card_filter_le_of_injOn A₂ A₂ _ (fun y => Ideal.span {el b y} = I 1 * P0) id
          (fun y hy hp => ?_) Function.injective_id).trans
          (hFib A₂ h2 _ (ideal_mul_ne_bot (hI 1) hP0))
        obtain ⟨P, -, hsx, hsy⟩ := hp
        have hPP : P = P0 := ideal_mul_left_cancel (hI 0) (hsx.symm.trans hs0)
        exact ⟨hy, by rw [← hPP]; exact hsy⟩
      · have he : (A₂.filter fun y => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).1} = I 0 * P ∧
            Ideal.span {el b (x, y).2} = I 1 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun y _ ⟨P, hP, hsx, _⟩ => hx0 ⟨P, hP, hsx⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have d8 := card_filter_prod_le_left A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.1} = I 0 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) F
    (fun x hx => by
      by_cases hx0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b x} = I 0 * P
      · obtain ⟨P0, hP0, hs0⟩ := hx0
        refine (card_filter_le_of_injOn A₂ A₃ _ (fun z => Ideal.span {el b z} = I 2 * P0)
          (fun y => x + (2 : ℤ) • y) (fun y hy hp => ?_) (add_two_right_injective x)).trans
          (hFib A₃ h3 _ (ideal_mul_ne_bot (hI 2) hP0))
        obtain ⟨P, -, hsx, hsz⟩ := hp
        have hPP : P = P0 := ideal_mul_left_cancel (hI 0) (hsx.symm.trans hs0)
        exact ⟨hs x hx y hy, by rw [← hPP]; exact hsz⟩
      · have he : (A₂.filter fun y => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).1} = I 0 * P ∧
            Ideal.span {el b ((x, y).1 + (2 : ℤ) • (x, y).2)} = I 2 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun y _ ⟨P, hP, hsx, _⟩ => hx0 ⟨P, hP, hsx⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have d9 := card_filter_prod_le_right A₁ A₂
    (fun p => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b p.2} = I 1 * P ∧
      Ideal.span {el b (p.1 + (2 : ℤ) • p.2)} = I 2 * P) F
    (fun y hy => by
      by_cases hy0 : ∃ P, P ≠ ⊥ ∧ Ideal.span {el b y} = I 1 * P
      · obtain ⟨P1, hP1, hs1⟩ := hy0
        refine (card_filter_le_of_injOn A₁ A₃ _ (fun z => Ideal.span {el b z} = I 2 * P1)
          (fun x => x + (2 : ℤ) • y) (fun x hx hp => ?_) (add_two_left_injective y)).trans
          (hFib A₃ h3 _ (ideal_mul_ne_bot (hI 2) hP1))
        obtain ⟨P, -, hsy, hsz⟩ := hp
        have hPP : P = P1 := ideal_mul_left_cancel (hI 1) (hsy.symm.trans hs1)
        exact ⟨hs x hx y hy, by rw [← hPP]; exact hsz⟩
      · have he : (A₁.filter fun x => ∃ P, P ≠ ⊥ ∧ Ideal.span {el b (x, y).2} = I 1 * P ∧
            Ideal.span {el b ((x, y).1 + (2 : ℤ) • (x, y).2)} = I 2 * P) = ∅ :=
          Finset.filter_eq_empty_iff.2 fun x _ ⟨P, hP, hsy, _⟩ => hy0 ⟨P, hP, hsy⟩
        rw [he, Finset.card_empty, Nat.cast_zero]; exact hF0)
  have m1 := mul_le_mul_of_nonneg_right hV1 hG0
  have m2 := mul_le_mul_of_nonneg_right hV2 hG0
  have hTF : 0 ≤ (T.card : ℝ) * F := mul_nonneg (Nat.cast_nonneg _) hF0
  have m3 := mul_le_mul_of_nonneg_right hV1 hTF
  have m4 := mul_le_mul_of_nonneg_right hV2 hTF
  have m5 := mul_le_mul_of_nonneg_right hV1 hF0
  have m6 := mul_le_mul_of_nonneg_right hV2 hF0
  linarith
end BadPairs
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset Filter
section StrongMain
def CircleMethodCoreStrong : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K) (T : Finset (Ideal (𝓞 K))), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∃ x y : 𝓞 K, (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
        (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
        InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
        ∃ P : Fin 3 → Ideal (𝓞 K), (∀ j, (P j).IsPrime ∧ P j ≠ ⊥ ∧ P j ∉ T) ∧
          Ideal.span {x} = I 0 * P 0 ∧ Ideal.span {y} = I 1 * P 1 ∧
          Ideal.span {x + 2 * y} = I 2 * P 2 ∧
          P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 1 ≠ P 2
private lemma circleMethod_badPair_of_no_triple
    {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (I 𝔪c : Fin 3 → Ideal (𝓞 K)) (c : Fin 3 → 𝓞 K)
    (T : Finset (Ideal (𝓞 K))) (u v : ι → ℝ) (δ N : ℝ)
    (A₁ A₂ : Finset (ι → ℤ))
    (hA₁ : A₁ = ibox (N • u) (δ * N)) (hA₂ : A₂ = ibox (N • v) (δ * N))
    (hno : ¬ ∃ x y : 𝓞 K,
      (∀ i, |(b.repr x i : ℝ) - N * u i| ≤ δ * N) ∧
      (∀ i, |(b.repr y i : ℝ) - N * v i| ≤ δ * N) ∧
      InClass (I 0) (𝔪c 0) (c 0) x ∧ InClass (I 1) (𝔪c 1) (c 1) y ∧
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y) ∧
      ∃ P : Fin 3 → Ideal (𝓞 K),
        (∀ j, (P j).IsPrime ∧ P j ≠ ⊥ ∧ P j ∉ T) ∧
        Ideal.span {x} = I 0 * P 0 ∧
        Ideal.span {y} = I 1 * P 1 ∧
        Ideal.span {x + 2 * y} = I 2 * P 2 ∧
        P 0 ≠ P 1 ∧ P 0 ≠ P 2 ∧ P 1 ≠ P 2) :
    ∀ x ∈ A₁, ∀ y ∈ A₂,
      clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)) x *
        clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)) y *
        clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)) (x + (2 : ℤ) • y) ≠ 0 →
      BadPair b I T (x, y) := by
  have hne_spec : ∀ (j : Fin 3) (w : ι → ℤ),
      clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ≠ 0 →
      InClass (I j) (𝔪c j) (c j) (el b w) ∧ vonMangoldtA (I j) (el b w) ≠ 0 := by
    intro j w h
    unfold clsW at h
    split_ifs at h with hcl
    · exact ⟨hcl, h⟩
    · exact absurd rfl h
  have hbad : ∀ x ∈ A₁, ∀ y ∈ A₂,
      clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)) x *
        clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)) y *
        clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)) (x + (2 : ℤ) • y) ≠ 0 →
      BadPair b I T (x, y) := by
    intro x hx y hy hne
    by_contra hB
    have h012 := mul_ne_zero_iff.1 hne
    have h01 := mul_ne_zero_iff.1 h012.1
    obtain ⟨cl0, v0⟩ := hne_spec 0 x h01.1
    obtain ⟨cl1, v1⟩ := hne_spec 1 y h01.2
    obtain ⟨cl2, v2⟩ := hne_spec 2 _ h012.2
    obtain ⟨P0, hP0, hP00, hs0⟩ := exists_prime_factor_of_vonMangoldtA v0
      (fun h => hB (Or.inl h))
    obtain ⟨P1, hP1, hP10, hs1⟩ := exists_prime_factor_of_vonMangoldtA v1
      (fun h => hB (Or.inr (Or.inl h)))
    obtain ⟨P2, hP2, hP20, hs2⟩ := exists_prime_factor_of_vonMangoldtA v2
      (fun h => hB (Or.inr (Or.inr (Or.inl h))))
    have t0 : P0 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inl ⟨P0, hm, hP00, hs0⟩))))
    have t1 : P1 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P1, hm, hP10, hs1⟩)))))
    have t2 : P2 ∉ T := fun hm =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨P2, hm, hP20, hs2⟩))))))
    have e01 : P0 ≠ P1 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨P0, hP00, hs0, by rw [he]; exact hs1⟩)))))))
    have e02 : P0 ≠ P2 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨P0, hP00, hs0, by rw [he]; exact hs2⟩))))))))
    have e12 : P1 ≠ P2 := fun he =>
      hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨P1, hP10, hs1, by rw [he]; exact hs2⟩))))))))
    apply hno
    refine ⟨el b x, el b y, fun i => ?_, fun i => ?_, cl0, cl1, ?_, ![P0, P1, P2], ?_, hs0, hs1,
      ?_, e01, e02, e12⟩
    · rw [repr_el]
      have := (mem_ibox _ _ x).1 (hA₁ ▸ hx) i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [repr_el]
      have := (mem_ibox _ _ y).1 (hA₂ ▸ hy) i
      simpa [Pi.smul_apply, smul_eq_mul] using this
    · rw [← el_add_two]; exact cl2
    · intro j
      fin_cases j
      · exact ⟨hP0, hP00, t0⟩
      · exact ⟨hP1, hP10, t1⟩
      · exact ⟨hP2, hP20, t2⟩
    · rw [← el_add_two]; exact hs2
  exact hbad

private lemma circleMethod_asymptotic_contradiction
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (Ideal (𝓞 K)))
    (n r K₀ : ℕ) (δ c₀ C C' A Cp Cf Cb Ku K' Cs Xg KB Kv Xt K₁ K₂ N L N' L' B η V Vpp Fb tcV tcC : ℝ)
    (hn_def : n = Fintype.card ι) (hfin : finrank ℚ K = n) (hn : 1 ≤ n)
    (hC' : C' = max C 0) (hAdef : A = C' + 16 * n + 2) (hA : 1 < A)
    (hCpnn : 0 ≤ Cp) (hCf : 0 ≤ Cf) (hCb : 0 < Cb) (hKu0 : 0 < Ku) (hK'0 : 0 < K')
    (hCs0 : 0 ≤ Cs) (hrdef : r = NumberField.Units.rank K)
    (hXg : Xg = (dedekindZeta_residue K)⁻¹ * ((2 * (n : ℝ)) ^ n) ^ (2 * n))
    (hXg0 : 0 ≤ Xg) (hKB : KB = 2 * (n : ℝ) + Xg * Real.exp (8 * n) * 6 ^ (8 * n))
    (hKv : Kv = 6 * δ + 1) (hKv0 : 0 < Kv) (hKBnn : 0 ≤ KB)
    (hXt : Xt = (Nat.card (NumberField.Units.torsion K) : ℝ) * (4 * Cf + 1) ^ r) (hXt0 : 0 ≤ Xt)
    (hK₁ : K₁ = 3 * KB ^ 3 * (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * 2 ^ (r + 1) +
      ((T.card : ℝ) + 1) * Xt) * Kv ^ n)
    (hK₂ : K₂ = 3 * (Cs * K' ^ n) * Kv ^ n * KB ^ 2)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hN1 : 1 ≤ N) (hN0 : 0 < N) (hL2 : 2 ≤ L)
    (hN'def : N' = K' * N) (hLL' : L ≤ L') (hK₀pos : 0 < K₀) (hK₀L : (K₀ : ℝ) ≤ 6 * L)
    (hlogCKN : Real.log (Cb * (Ku * N)) ≤ 2 * L) (hlogCKN0 : 0 ≤ Real.log (Cb * (Ku * N)))
    (hBdef : B = max ((finrank ℚ K : ℝ) * Real.log (Cb * (Ku * N)))
      ((dedekindZeta_residue K)⁻¹ * (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^
        (2 * Fintype.card ι) * Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))))))
    (hB0 : 0 ≤ B) (hηdef : η = Cs * N' ^ n * L' ^ (-A))
    (hVdef : V = (6 * δ * N + 1) ^ n)
    (hVppdef : Vpp = Cp * (Cb * (Ku * N)) ^ ((n : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1))
    (hFbdef : Fb = (Nat.card (NumberField.Units.torsion K) : ℝ) *
      (2 * Cf * Real.log (Cb * (Ku * N)) + 1) ^ r)
    (hE1 : |tcV - tcC| ≤ 3 * η * (V * B ^ 2))
    (hE2 : tcV ≤ B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V))
    (hT4N : c₀ * N ^ (2 * n) * L ^ (-C) ≤ tcC)
    (hfin' : K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ (24 * n + r + 1) +
      K₂ * N ^ (2 * n) * L ^ (-C' - 1) < c₀ * N ^ (2 * n) * L ^ (-C')) :
    False := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hKB0 : 2 * (n : ℝ) ≤ KB := by
    rw [hKB]; have : 0 ≤ Xg * Real.exp (8 * n) * 6 ^ (8 * n) := by positivity
    linarith
  have hBle : B ≤ KB * L ^ (8 * n) := by
    have hL8 : L ≤ L ^ (8 * n) := le_self_pow₀ hL1 (by omega)
    rw [hBdef]; apply max_le
    · rw [hfin]
      have : (n : ℝ) * Real.log (Cb * (Ku * N)) ≤ 2 * n * L := by
        have := mul_le_mul_of_nonneg_left hlogCKN (Nat.cast_nonneg n); linarith
      have h2 : 2 * (n : ℝ) * L ≤ 2 * n * L ^ (8 * n) :=
        mul_le_mul_of_nonneg_left hL8 (by positivity)
      have h3 : 2 * (n : ℝ) * L ^ (8 * n) ≤ KB * L ^ (8 * n) :=
        mul_le_mul_of_nonneg_right hKB0 (by positivity)
      linarith
    · have hK₀r : (0 : ℝ) < K₀ := by exact_mod_cast hK₀pos
      have hexp : Real.exp ((n : ℝ) * (8 * (1 + Real.log K₀))) =
          Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) := by
        rw [show (n : ℝ) * (8 * (1 + Real.log K₀)) = 8 * n + ((8 * n : ℕ) : ℝ) * Real.log K₀ by
          push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hK₀r]
      have hK6 : (K₀ : ℝ) ^ (8 * n) ≤ 6 ^ (8 * n) * L ^ (8 * n) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hK₀L _
      rw [← hn_def]
      have hXe : (dedekindZeta_residue K)⁻¹ * (((2 * (n : ℝ)) ^ n) ^ (2 * n) *
          Real.exp ((n : ℝ) * (8 * (1 + Real.log K₀)))) =
          Xg * Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) := by
        rw [hexp, hXg]; ring
      rw [hXe]
      have : Xg * Real.exp (8 * n) * (K₀ : ℝ) ^ (8 * n) ≤
          Xg * Real.exp (8 * n) * 6 ^ (8 * n) * L ^ (8 * n) := by
        rw [mul_assoc (Xg * Real.exp (8 * n)) (6 ^ (8 * n))]
        exact mul_le_mul_of_nonneg_left hK6 (by positivity)
      have h2 : Xg * Real.exp (8 * n) * 6 ^ (8 * n) * L ^ (8 * n) ≤ KB * L ^ (8 * n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hKB]; have : (0 : ℝ) ≤ 2 * n := by positivity
        linarith
      linarith
  have hηle : η ≤ Cs * K' ^ n * N ^ n * L ^ (-A) := by
    rw [hηdef, hN'def, mul_pow]
    have hr : L' ^ (-A) ≤ L ^ (-A) := Real.rpow_le_rpow_of_nonpos hLpos hLL' (by linarith)
    have : 0 ≤ Cs * (K' ^ n * N ^ n) := by positivity
    calc Cs * (K' ^ n * N ^ n) * L' ^ (-A) ≤ Cs * (K' ^ n * N ^ n) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hr this
      _ = _ := by ring
  have hVle : V ≤ Kv ^ n * N ^ n := by
    rw [hVdef, hKv, ← mul_pow]
    exact pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by linarith) n
  have hVpple : Vpp ≤ Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
      (2 ^ (r + 1) * L ^ (r + 1)) := by
    rw [hVppdef, show Cb * (Ku * N) = (Cb * Ku) * N by ring,
      Real.mul_rpow (by positivity) hN0.le, ← mul_pow]
    have hlog' : Real.log (Cb * Ku * N) ≤ 2 * L := by
      rw [show Cb * Ku * N = Cb * (Ku * N) by ring]; exact hlogCKN
    have hlog0' : 0 ≤ Real.log (Cb * Ku * N) := by
      rw [show Cb * Ku * N = Cb * (Ku * N) by ring]; exact hlogCKN0
    have := pow_le_pow_left₀ hlog0' hlog' (r + 1)
    have h0 : 0 ≤ Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) := by positivity
    calc Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) * Real.log (Cb * Ku * N) ^ (r + 1)
        ≤ Cp * ((Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2)) * (2 * L) ^ (r + 1) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have hVpp0 : 0 ≤ Vpp := by rw [hVppdef]; positivity
  have hFb0 : 0 ≤ Fb := by rw [hFbdef]; positivity
  have hNh : 1 ≤ N ^ ((n : ℝ) / 2) := Real.one_le_rpow hN1 (by positivity)
  have hFble : Fb ≤ Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2) := by
    have hc1 := mul_le_mul_of_nonneg_left hlogCKN hCf
    have h2c : 2 * Cf * Real.log (Cb * (Ku * N)) + 1 ≤ (4 * Cf + 1) * L := by
      have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ 4 * Cf + 1)
      linarith
    have h0c : 0 ≤ 2 * Cf * Real.log (Cb * (Ku * N)) + 1 := by positivity
    have hp := pow_le_pow_left₀ h0c h2c r
    have hLr : L ^ r ≤ L ^ (r + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hX : 0 ≤ Xt * L ^ (r + 1) := by positivity
    calc Fb ≤ (Nat.card (NumberField.Units.torsion K) : ℝ) * ((4 * Cf + 1) * L) ^ r := by
          rw [hFbdef]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = Xt * L ^ r := by rw [hXt, mul_pow]; ring
      _ ≤ Xt * L ^ (r + 1) := mul_le_mul_of_nonneg_left hLr hXt0
      _ ≤ Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2) := le_mul_of_one_le_right hX hNh
  have hE2' : B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V) ≤
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ (24 * n + r + 1) := by
    have hV0 : 0 ≤ V := by rw [hVdef]; positivity
    have hT1 : (0 : ℝ) ≤ (T.card : ℝ) + 1 := by positivity
    have h1 := pow_le_pow_left₀ hB0 hBle 3
    have h2 : Vpp * V ≤ (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
        (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n) :=
      mul_le_mul hVpple hVle hV0 (le_trans hVpp0 hVpple)
    have h3 : Fb * V ≤ (Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) * (Kv ^ n * N ^ n) :=
      mul_le_mul hFble hVle hV0 (le_trans hFb0 hFble)
    have h4 := mul_le_mul_of_nonneg_left h3 hT1
    have hin : 3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V ≤
        3 * ((Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
          (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n)) +
        3 * (((T.card : ℝ) + 1) * ((Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) * (Kv ^ n * N ^ n))) := by
      linarith
    have hin0 : 0 ≤ 3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V := by positivity
    calc B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V)
        ≤ (KB * L ^ (8 * n)) ^ 3 *
          (3 * ((Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * N ^ ((n : ℝ) / 2) *
            (2 ^ (r + 1) * L ^ (r + 1))) * (Kv ^ n * N ^ n)) +
          3 * (((T.card : ℝ) + 1) * ((Xt * L ^ (r + 1) * N ^ ((n : ℝ) / 2)) *
            (Kv ^ n * N ^ n)))) :=
          mul_le_mul h1 hin hin0 (by positivity)
      _ = _ := by rw [hK₁]; ring
  have hE1' : 3 * η * (V * B ^ 2) ≤ K₂ * N ^ (2 * n) * L ^ (-C' - 1) := by
    have hLA : L ^ (-A) * L ^ (16 * n) ≤ L ^ (-C' - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [hAdef]; push_cast; linarith
    calc 3 * η * (V * B ^ 2) ≤ 3 * (Cs * K' ^ n * N ^ n * L ^ (-A)) *
          ((Kv ^ n * N ^ n) * (KB * L ^ (8 * n)) ^ 2) := by
          have hV0 : 0 ≤ V := by rw [hVdef]; positivity
          have : 0 ≤ Cs := by positivity
          have h1 := pow_le_pow_left₀ hB0 hBle 2
          have h2 : V * B ^ 2 ≤ (Kv ^ n * N ^ n) * (KB * L ^ (8 * n)) ^ 2 :=
            mul_le_mul hVle h1 (by positivity) (by positivity)
          have h3 : 3 * η ≤ 3 * (Cs * K' ^ n * N ^ n * L ^ (-A)) := by linarith
          exact mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = K₂ * N ^ (2 * n) * (L ^ (-A) * L ^ (16 * n)) := by rw [hK₂]; ring
      _ ≤ K₂ * N ^ (2 * n) * L ^ (-C' - 1) := by
          apply mul_le_mul_of_nonneg_left hLA; rw [hK₂]; positivity
  have hCC : c₀ * N ^ (2 * n) * L ^ (-C') ≤ c₀ * N ^ (2 * n) * L ^ (-C) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by have := le_max_left C 0; linarith)
  have habs := le_abs_self (tcC - tcV)
  rw [abs_sub_comm] at habs
  linarith

private lemma circleMethod_transfer_err {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ g₁ g₂ g₃ : (ι → ℤ) → ℝ) (η V B : ℝ)
    (hη0 : 0 ≤ η) (hV0 : 0 ≤ V) (hB0 : 0 ≤ B)
    (hA1V : (A₁.card : ℝ) ≤ V) (hA2V : (A₂.card : ℝ) ≤ V) (hA3V : (A₃.card : ℝ) ≤ V)
    (hf2 : ∀ w ∈ A₂, 0 ≤ f₂ w ∧ f₂ w ≤ B) (hf3 : ∀ w ∈ A₃, 0 ≤ f₃ w ∧ f₃ w ≤ B)
    (hg1 : ∀ w ∈ A₁, 0 ≤ g₁ w ∧ g₁ w ≤ B) (hg2 : ∀ w ∈ A₂, 0 ≤ g₂ w ∧ g₂ w ≤ B)
    (htr : |tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃| ≤
      η * (l2 A₂ f₂ * l2 A₃ f₃) + η * (l2 A₁ g₁ * l2 A₃ f₃) + η * (l2 A₁ g₁ * l2 A₂ g₂)) :
    |tcount A₁ A₂ A₃ f₁ f₂ f₃ - tcount A₁ A₂ A₃ g₁ g₂ g₃| ≤ 3 * η * (V * B ^ 2) := by
  have hl2 : ∀ (A : Finset (ι → ℤ)) (F : (ι → ℤ) → ℝ), (A.card : ℝ) ≤ V →
      (∀ w ∈ A, 0 ≤ F w ∧ F w ≤ B) → l2 A F ≤ Real.sqrt V * B := by
    intro A F hAV hF
    refine (l2_le A F B fun w hw => ?_).trans ?_
    · rw [abs_of_nonneg (hF w hw).1]; exact (hF w hw).2
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAV) hB0
  have hsV : Real.sqrt V * B * (Real.sqrt V * B) = V * B ^ 2 := by
    rw [show Real.sqrt V * B * (Real.sqrt V * B) = (Real.sqrt V * Real.sqrt V) * B ^ 2 by ring,
      Real.mul_self_sqrt hV0]
  have hprod : ∀ (X Y : ℝ), 0 ≤ X → 0 ≤ Y → X ≤ Real.sqrt V * B → Y ≤ Real.sqrt V * B →
      X * Y ≤ V * B ^ 2 := by
    intro X Y _ hY hXb hYb
    rw [← hsV]; exact mul_le_mul hXb hYb hY (by positivity)
  refine htr.trans ?_
  have p1 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) (hl2 A₂ f₂ hA2V hf2) (hl2 A₃ f₃ hA3V hf3)
  have p2 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) (hl2 A₁ g₁ hA1V hg1) (hl2 A₃ f₃ hA3V hf3)
  have p3 := hprod _ _ (l2_nonneg _ _) (l2_nonneg _ _) (hl2 A₁ g₁ hA1V hg1) (hl2 A₂ g₂ hA2V hg2)
  have m1 : η * (l2 A₂ f₂ * l2 A₃ f₃) ≤ η * (V * B ^ 2) := mul_le_mul_of_nonneg_left p1 hη0
  have m2 : η * (l2 A₁ g₁ * l2 A₃ f₃) ≤ η * (V * B ^ 2) := mul_le_mul_of_nonneg_left p2 hη0
  have m3 : η * (l2 A₁ g₁ * l2 A₂ g₂) ≤ η * (V * B ^ 2) := mul_le_mul_of_nonneg_left p3 hη0
  linarith

theorem circleMethodCoreStrong_of_kai (hK : KaiCor92U2) (hT4 : CramerTripleLower) :
    CircleMethodCoreStrong := by
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c T hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  classical
  set n := Fintype.card ι with hn_def
  have hfin : finrank ℚ K = n := finrank_eq_card b
  have hn : 1 ≤ n := by rw [← hfin]; exact Module.finrank_pos
  have hIne : ∀ j, I j ≠ ⊥ := fun j => (hI j).1
  have h𝔪cne : ∀ j, 𝔪c j ≠ ⊥ := by
    intro j h0
    have := (h𝔪c j).2
    rw [h0, le_bot_iff] at this
    exact pow_ne_zero k h𝔪 this
  obtain ⟨c₀, C, N₁, hc₀, hT⟩ := hT4 K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set C' := max C 0 with hC'
  set A : ℝ := C' + 16 * n + 2 with hAdef
  have hA : 1 < A := by
    have : 0 ≤ C' := le_max_right _ _
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hAdef]; linarith
  obtain ⟨C₀0, C0, N₀0, hC₀0, hC0, hk0⟩ := kai_FT_bound hK b (I 0) (𝔪c 0) (hIne 0) (h𝔪cne 0) A hA
  obtain ⟨C₀1, C1, N₀1, hC₀1, hC1, hk1⟩ := kai_FT_bound hK b (I 1) (𝔪c 1) (hIne 1) (h𝔪cne 1) A hA
  obtain ⟨C₀2, C2, N₀2, hC₀2, hC2, hk2⟩ := kai_FT_bound hK b (I 2) (𝔪c 2) (hIne 2) (h𝔪cne 2) A hA
  obtain ⟨Cp, Cf, hCpnn, hCf, hbadc⟩ := card_badPair_le b I hIne T
  set Cb := ∑ i, canNorm ((b i : 𝓞 K) : K) with hCbdef
  have hCb : 0 < Cb := canNorm_basis_sum_pos b hn
  set Ku := radK u v δ with hKudef
  have hKu : 1 ≤ Ku := one_le_radK u v δ hδ
  set K' := (C₀0 + C₀1 + C₀2) * Ku + 1 with hK'def
  have hK' : 1 ≤ K' := by have : 0 ≤ (C₀0 + C₀1 + C₀2) * Ku := by positivity
                          linarith
  set Cs := C0 + C1 + C2 with hCsdef
  set r := NumberField.Units.rank K with hrdef
  set Xg := (dedekindZeta_residue K)⁻¹ * ((2 * (n : ℝ)) ^ n) ^ (2 * n) with hXg
  have hres := dedekindZeta_residue_pos K
  have hXg0 : 0 ≤ Xg := by positivity
  set KB := 2 * (n : ℝ) + Xg * Real.exp (8 * n) * 6 ^ (8 * n) with hKB
  set Kv := 6 * δ + 1 with hKv
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; linarith
  set Xt := (Nat.card (NumberField.Units.torsion K) : ℝ) * (4 * Cf + 1) ^ r with hXt
  have hXt0 : 0 ≤ Xt := by rw [hXt]; positivity
  have hK'0 : 0 < K' := by linarith
  have hKu0 : 0 < Ku := by linarith
  have hKv0 : 0 < Kv := by rw [hKv]; linarith
  have hKBnn : 0 ≤ KB := by rw [hKB]; positivity
  set K₁ := 3 * KB ^ 3 * (Cp * (Cb * Ku) ^ ((n : ℝ) / 2) * 2 ^ (r + 1) +
    ((T.card : ℝ) + 1) * Xt) * Kv ^ n with hK₁
  set K₂ := 3 * (Cs * K' ^ n) * Kv ^ n * KB ^ 2 with hK₂
  clear_value C' A Cb Ku K' Cs r Xg KB Kv Xt K₁ K₂
  obtain ⟨Nf, hNf1, hNf⟩ := eventually_final n hn K₁ K₂ c₀ C' (24 * n + r + 1) hc₀
  refine ⟨max (max (max Nf N₁) (max (|N₀0| + |N₀1| + |N₀2|) (Real.exp 2)))
    (max (K' + Cb * Ku) (Real.exp (|Real.log (Cb * Ku)| + 2))), fun N hN => ?_⟩
  have hNf' : Nf ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hN
  have hNk : |N₀0| + |N₀1| + |N₀2| ≤ N := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_left _ _)) hN
  have hNe : Real.exp 2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_left _ _)) hN
  have hNK' : K' + Cb * Ku ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNlog : Real.exp (|Real.log (Cb * Ku)| + 2) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans hNf1 hNf'
  have hN0 : 0 < N := by linarith
  set L := Real.log N with hLdef
  have hL2 : 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 2) hNe; rwa [Real.log_exp] at this
  have hLlog : |Real.log (Cb * Ku)| + 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hNlog; rwa [Real.log_exp] at this
  set N' := K' * N with hN'def
  set L' := Real.log N' with hL'def
  have hLL' : L ≤ L' := Real.log_le_log hN0 (le_mul_of_one_le_left hN0.le hK')
  have hL'2 : L' ≤ 2 * L := by
    rw [hL'def, Real.log_mul (by linarith) hN0.ne', two_mul]
    have : Real.log K' ≤ L := Real.log_le_log (by linarith) (by have := mul_pos hCb (by linarith : (0:ℝ) < Ku); linarith)
    linarith
  have hL'1 : 1 < L' := by linarith
  obtain ⟨hQa, hQb, hQc, hQd, hQe⟩ := rpow_tenth_facts L' L hL'1 hLL' hL'2 hL2
  set Q := Real.exp (L' ^ ((1 : ℝ) / 10)) with hQdef
  have hQ1 : Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q := Real.exp_lt_exp.2 hQa
  have hQ2 : Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) := Real.exp_lt_exp.2 hQb
  have hQ2' : 2 ≤ Q := by
    have : Real.exp 1 ≤ Q := Real.exp_le_exp.2 hQc
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hQ3 : Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) := Real.exp_le_exp.2 hQd
  set K₀ : ℕ := ⌈2 * L' ^ ((1 : ℝ) / 10)⌉₊ with hK₀def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 (by positivity)
  have hQK : Q ≤ 2 ^ K₀ := by
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h2K : (2 : ℝ) ^ K₀ = Real.exp (K₀ * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2K]
    apply Real.exp_le_exp.2
    have hc := Nat.le_ceil (2 * L' ^ ((1 : ℝ) / 10))
    rw [← hK₀def] at hc
    have := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg K₀ : (0:ℝ) ≤ K₀); linarith
  have hK₀L : (K₀ : ℝ) ≤ 6 * L := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * L' ^ ((1 : ℝ) / 10))
    rw [← hK₀def] at this
    linarith
  set A₁ := ibox (N • u) (δ * N) with hA₁
  set A₂ := ibox (N • v) (δ * N) with hA₂
  set A₃ := ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N) with hA₃
  have hRb := radK_bounds u v δ N hδ hN1
  rw [← hKudef] at hRb
  have hc1 : ∀ i, |(N • u) i| + δ * N + 1 ≤ Ku * N := fun i => (hRb i).1
  have hc2 : ∀ i, |(N • v) i| + δ * N + 1 ≤ Ku * N := fun i => (hRb i).2.1
  have hc3 : ∀ i, |(N • (u + (2 : ℝ) • v)) i| + 3 * δ * N + 1 ≤ Ku * N := fun i => (hRb i).2.2
  have hco1 : ∀ w ∈ A₁, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc1
  have hco2 : ∀ w ∈ A₂, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc2
  have hco3 : ∀ w ∈ A₃, ∀ i, |(w i : ℝ)| ≤ Ku * N := fun w hw => abs_le_of_mem_ibox hw _ hc3
  have hsum : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃ := fun x hx y hy =>
    add_two_mem_ibox N δ u v x y hx hy
  set M : ℕ := 2 * ⌈4 * (Ku * N)⌉₊ + 1 with hMdef
  have hModd : Odd M := ⟨_, rfl⟩
  have hMR : 4 * (Ku * N) < M := by
    have := Nat.le_ceil (4 * (Ku * N)); rw [hMdef]; push_cast; linarith
  have hM : 0 < M := by omega
  obtain ⟨hsep, hs1, hs2, hs3⟩ := separated_of_odd M hModd (Ku * N) hMR A₁ A₂ A₃ (by
    intro A hA w hw
    rcases hA with rfl | rfl | rfl
    · exact hco1 w hw
    · exact hco2 w hw
    · exact hco3 w hw)
  have hCbKuN : 2 ≤ Cb * (Ku * N) := by
    have h1 : Real.log 2 < Real.log (Cb * (Ku * N)) := by
      rw [← mul_assoc, Real.log_mul (by positivity) hN0.ne']
      have := neg_abs_le (Real.log (Cb * Ku))
      have : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
      linarith
    exact (Real.log_lt_log_iff (by norm_num) (by positivity)).1 h1 |>.le
  have hlogCKN : Real.log (Cb * (Ku * N)) ≤ 2 * L := by
    rw [← mul_assoc, Real.log_mul (by positivity) hN0.ne']
    have := le_abs_self (Real.log (Cb * Ku)); linarith
  have hlogCKN0 : 0 ≤ Real.log (Cb * (Ku * N)) := Real.log_nonneg (by linarith)
  set B := max ((finrank ℚ K : ℝ) * Real.log (Cb * (Ku * N)))
    ((dedekindZeta_residue K)⁻¹ * (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^
      (2 * Fintype.card ι) * Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀))))) with hBdef
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hfw : ∀ j : Fin 3, ∀ w, (∀ i, |(w i : ℝ)| ≤ Ku * N) →
      0 ≤ clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ∧
        clsW b (I j) (𝔪c j) (c j) (vonMangoldtA (I j)) w ≤ B := by
    intro j w hw
    have := clsW_vonMangoldt_bound b (I j) (𝔪c j) (hIne j) (c j) (Ku * N)
      (by rw [← hCbdef]; linarith) w hw
    rw [← hCbdef] at this
    exact ⟨this.1, this.2.trans (le_max_left _ _)⟩
  have hgw : ∀ j : Fin 3, ∀ w, 0 ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ∧
      clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ≤ B := by
    intro j w
    have := clsW_cramer_bound b hn (I j) (𝔪c j) (c j) K₀ Q hQK w
    exact ⟨this.1, this.2.trans (le_max_right _ _)⟩
  set η := Cs * N' ^ n * L' ^ (-A) with hηdef
  have hη0 : 0 ≤ η := by
    have : 0 ≤ Cs := by positivity
    have : 0 < L' := by linarith
    positivity
  have hKuN0 : 0 ≤ Ku * N := by positivity
  have hN'ge : ∀ C₀j : ℝ, 0 ≤ C₀j → C₀j ≤ C₀0 + C₀1 + C₀2 → C₀j * (Ku * N) ≤ N' := by
    intro C₀j h0 hle
    rw [hN'def, hK'def]
    have := mul_le_mul_of_nonneg_right hle (mul_nonneg hKu0.le hN0.le); linarith
  have hN₀' : ∀ x : ℝ, |x| ≤ |N₀0| + |N₀1| + |N₀2| → x ≤ N' := by
    intro x hx
    have := le_abs_self x
    rw [hN'def]; have := le_mul_of_one_le_left hN0.le hK'; linarith
  have hCle : ∀ Cj : ℝ, 0 ≤ Cj → Cj ≤ Cs → Cj * N' ^ n * L' ^ (-A) ≤ η := by
    intro Cj h0 hle
    have : 0 ≤ N' ^ n * L' ^ (-A) := by
      have : 0 < L' := by linarith
      have : 0 ≤ N' := by positivity
      positivity
    rw [hηdef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hle this
  have hη1 : ∀ ξ ∈ grid ι M, ‖FT M A₁ (fun x => clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)) x -
      clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)) x) 1 ξ‖ ≤ η := fun ξ _ =>
    (hk0 (Ku * N) N' hKuN0 (hN'ge C₀0 hC₀0.le (by linarith)) (hN₀' N₀0 (by
      have := abs_nonneg N₀1; have := abs_nonneg N₀2; linarith)) Q hQ1 hQ2 (c 0) (N • u) (δ * N)
      (by positivity) hc1 M hM 1 ξ).trans (hCle C0 hC0 (by linarith))
  have hη2 : ∀ ξ ∈ grid ι M, ‖FT M A₂ (fun x => clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)) x -
      clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)) x) 2 ξ‖ ≤ η := fun ξ _ =>
    (hk1 (Ku * N) N' hKuN0 (hN'ge C₀1 hC₀1.le (by linarith)) (hN₀' N₀1 (by
      have := abs_nonneg N₀0; have := abs_nonneg N₀2; linarith)) Q hQ1 hQ2 (c 1) (N • v) (δ * N)
      (by positivity) hc2 M hM 2 ξ).trans (hCle C1 hC1 (by linarith))
  have hη3 : ∀ ξ ∈ grid ι M, ‖FT M A₃ (fun x => clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)) x -
      clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)) x) (-1) ξ‖ ≤ η := fun ξ _ =>
    (hk2 (Ku * N) N' hKuN0 (hN'ge C₀2 hC₀2.le (by linarith)) (hN₀' N₀2 (by
      have := abs_nonneg N₀0; have := abs_nonneg N₀1; linarith)) Q hQ1 hQ2 (c 2)
      (N • (u + (2 : ℝ) • v)) (3 * δ * N) (by positivity) hc3 M hM (-1) ξ).trans
      (hCle C2 hC2 (by linarith))
  have htr := tcount_transfer M hM A₁ A₂ A₃ _ _ _ _ _ _ hsep hs1 hs2 hs3 η η η hη0 hη0 hη0
    hη1 hη2 hη3
  set V := (6 * δ * N + 1) ^ n with hVdef
  have hcard : ∀ A ∈ ({A₁, A₂, A₃} : Set (Finset (ι → ℤ))), (A.card : ℝ) ≤ V := by
    intro A hA
    rcases hA with rfl | rfl | rfl
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
    · exact (card_ibox_le _ _ (by positivity)).trans
        (pow_le_pow_left₀ (by have := mul_nonneg hδ.le hN0.le; linarith) (by have := mul_nonneg hδ.le hN0.le; linarith) n)
  have hA1V := hcard A₁ (by simp)
  have hA2V := hcard A₂ (by simp)
  have hA3V := hcard A₃ (by simp)
  have hV0_nn : 0 ≤ V := by rw [hVdef]; positivity
  clear_value L N' L' Q K₀ A₁ A₂ A₃ M B η V
  have hE1 := circleMethod_transfer_err A₁ A₂ A₃
    (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
    (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
    (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2)))
    (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
    (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
    (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)))
    η V B hη0 hV0_nn hB0 hA1V hA2V hA3V
    (fun w hw => hfw 1 w (hco2 w hw)) (fun w hw => hfw 2 w (hco3 w hw))
    (fun w _ => hgw 0 w) (fun w _ => hgw 1 w) htr
  have hT4N := hT N hN₁ Q hQ2' hQ3
  by_contra hno
  have hbad := circleMethod_badPair_of_no_triple b I 𝔪c c T u v δ N A₁ A₂ hA₁ hA₂ hno
  have hTf := tcount_le_badPair A₁ A₂ A₃ _ _ _ hsum B hB0
    (fun w hw => hfw 0 w (hco1 w hw)) (fun w hw => hfw 1 w (hco2 w hw))
    (fun w hw => hfw 2 w (hco3 w hw)) (BadPair b I T) hbad
  have hbc := hbadc (Ku * N) hCbKuN A₁ A₂ A₃ hco1 hco2 hco3 hsum V hA1V hA2V
  rw [hfin] at hbc
  set Vpp := Cp * (Cb * (Ku * N)) ^ ((n : ℝ) / 2) * Real.log (Cb * (Ku * N)) ^ (r + 1)
    with hVppdef
  set Fb := (Nat.card (NumberField.Units.torsion K) : ℝ) *
    (2 * Cf * Real.log (Cb * (Ku * N)) + 1) ^ r with hFbdef
  have hE2 : tcount A₁ A₂ A₃ (clsW b (I 0) (𝔪c 0) (c 0) (vonMangoldtA (I 0)))
      (clsW b (I 1) (𝔪c 1) (c 1) (vonMangoldtA (I 1)))
      (clsW b (I 2) (𝔪c 2) (c 2) (vonMangoldtA (I 2))) ≤
        B ^ 3 * (3 * Vpp * V + 3 * ((T.card : ℝ) + 1) * Fb * V) :=
    hTf.trans (mul_le_mul_of_nonneg_left hbc (pow_nonneg hB0 3))
  exact circleMethod_asymptotic_contradiction T n r K₀ δ c₀ C C' A Cp Cf Cb Ku K' Cs Xg KB Kv Xt
    K₁ K₂ N L N' L' B η V Vpp Fb _ _ hn_def hfin hn hC' hAdef hA hCpnn hCf hCb hKu0 hK'0 hCs0
    hrdef hXg hXg0 hKB hKv hKv0 hKBnn hXt hXt0 hK₁ hK₂ hc₀ hδ hN1 hN0 hL2 hN'def hLL' hK₀pos hK₀L
    hlogCKN hlogCKN0 hBdef hB0 hηdef hVdef hVppdef hFbdef hE1 hE2
    (by simpa only [← hn_def, ← hLdef, ← hA₁, ← hA₂, ← hA₃] using hT4N) (by simpa [← hLdef] using hNf N hNf')
end StrongMain
end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3
open NumberField Module Finset
open Classical in
theorem circleMethodCoreStrong_of_kai_count (hK : KaiCor92U2)
    (hS : ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
      (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
      (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
      (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
      (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
      (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
      ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
        c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
          (((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)).card : ℝ)) :
    CircleMethodCoreStrong :=
  circleMethodCoreStrong_of_kai hK (cramerTripleLower_of_count hS)
end ManinKP.PrimeAP3
end
section
namespace ManinKP.PrimeAP3
open NumberField Module IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
lemma le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rw [← exp_log hx] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]; omega
lemma eq_exp_neg_one_of {x : ℤᵐ⁰} (h1 : x ≤ exp (-1)) (h2 : ¬ x ≤ exp (-2)) : x = exp (-1) := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 zero_le
  rw [← exp_log hx] at h1 h2 ⊢
  rw [exp_le_exp] at h1 h2
  rw [exp_inj]; omega
lemma exp_neg_one_ne_one : (exp (-1) : ℤᵐ⁰) ≠ 1 := by
  rw [← exp_zero, Ne, exp_inj]; norm_num
lemma exists_nat_exp_le {ι : Type*} (s : Finset ι) (f : ι → ℤᵐ⁰) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ m : ℕ, ∀ i ∈ s, exp (-(m : ℤ)) ≤ f i := by
  refine ⟨∑ j ∈ s, (-WithZero.log (f j)).toNat, fun i hi => ?_⟩
  rw [← exp_log (hf i hi), exp_le_exp]
  have h1 : (-WithZero.log (f i)).toNat ≤ ∑ j ∈ s, (-WithZero.log (f j)).toNat :=
    Finset.single_le_sum (f := fun j => (-WithZero.log (f j)).toNat) (fun _ _ => Nat.zero_le _) hi
  have h2 : -WithZero.log (f i) ≤ ((-WithZero.log (f i)).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (((-WithZero.log (f i)).toNat : ℕ) : ℤ) ≤
      ((∑ j ∈ s, (-WithZero.log (f j)).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  omega
lemma exists_nat_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℤᵐ⁰) :
    ∃ m : ℕ, ∀ i ∈ s, f i ≤ exp (m : ℤ) := by
  refine ⟨∑ j ∈ s, (WithZero.log (f j)).toNat, fun i hi => ?_⟩
  by_cases h0 : f i = 0
  · rw [h0]; exact zero_le
  rw [← exp_log h0, exp_le_exp]
  have h1 : (WithZero.log (f i)).toNat ≤ ∑ j ∈ s, (WithZero.log (f j)).toNat :=
    Finset.single_le_sum (f := fun j => (WithZero.log (f j)).toNat) (fun _ _ => Nat.zero_le _) hi
  have h2 : WithZero.log (f i) ≤ ((WithZero.log (f i)).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (((WithZero.log (f i)).toNat : ℕ) : ℤ) ≤
      ((∑ j ∈ s, (WithZero.log (f j)).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  omega
section SPrime
variable {K : Type} [Field K] [NumberField K]
lemma val_coe (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    v.valuation K (algebraMap (𝓞 K) K r) = v.intValuation r :=
  v.valuation_of_algebraMap r
theorem valuation_eq_one_of_isUnit {S : Set (HeightOneSpectrum (𝓞 K))} {u : S.integer K}
    (hu : IsUnit u) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.valuation K (u : K) = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h3 : v.valuation K ((w : S.integer K) : K) *
      v.valuation K (((w⁻¹ : (S.integer K)ˣ) : S.integer K) : K) = 1 := by
    rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, map_one]
  refine le_antisymm ((w : S.integer K).2 v hv) ?_
  calc (1 : ℤᵐ⁰) = _ := h3.symm
    _ ≤ v.valuation K ((w : S.integer K) : K) * 1 :=
        mul_le_mul_right (((w⁻¹ : (S.integer K)ˣ) : S.integer K).2 v hv) _
    _ = _ := mul_one _
theorem valuation_eq_of_associated {S : Set (HeightOneSpectrum (𝓞 K))} {a a' : S.integer K}
    (h : Associated a a') {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.valuation K (a : K) = v.valuation K (a' : K) := by
  obtain ⟨u, rfl⟩ := h
  rw [Subalgebra.coe_mul, map_mul, valuation_eq_one_of_isUnit u.isUnit hv, mul_one]
theorem prime_of_valuation {S : Set (HeightOneSpectrum (𝓞 K))} (a : S.integer K)
    (q : HeightOneSpectrum (𝓞 K)) (hq : q ∉ S) (hqa : q.valuation K (a : K) = exp (-1))
    (hv : ∀ v ∉ S, v ≠ q → v.valuation K (a : K) = 1) : Prime a := by
  have ha0 : (a : K) ≠ 0 := by
    intro h; rw [h, map_zero] at hqa; exact exp_ne_zero hqa.symm
  have hdvd : ∀ c : S.integer K, q.valuation K (c : K) ≤ exp (-1) → a ∣ c := by
    intro c hc
    refine ⟨⟨(c : K) / a, fun v hvS => ?_⟩, ?_⟩
    · rw [map_div₀]
      by_cases hvq : v = q
      · subst hvq
        rw [hqa, div_eq_mul_inv, ← exp_neg, neg_neg]
        calc v.valuation K (c : K) * exp 1 ≤ exp (-1) * exp 1 := mul_le_mul_left hc _
          _ = 1 := by rw [← exp_add]; simp
      · rw [hv v hvS hvq, div_one]; exact c.2 v hvS
    · apply Subtype.ext
      rw [Subalgebra.coe_mul]
      field_simp
  have hdvd' : ∀ c : S.integer K, a ∣ c → q.valuation K (c : K) ≤ exp (-1) := by
    rintro c ⟨d, rfl⟩
    rw [Subalgebra.coe_mul, map_mul, hqa]
    calc exp (-1) * q.valuation K (d : K) ≤ exp (-1) * 1 := mul_le_mul_right (d.2 q hq) _
      _ = exp (-1) := mul_one _
  have hlt : ¬ (1 : ℤᵐ⁰) ≤ exp (-1) := by
    rw [← exp_zero, exp_le_exp]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact fun h => ha0 (by simp [h])
  · intro hu
    have := hdvd' 1 (isUnit_iff_dvd_one.mp hu)
    rw [Subalgebra.coe_one, map_one] at this
    exact hlt this
  · intro c d h
    have h1 := hdvd' _ h
    rw [Subalgebra.coe_mul, map_mul] at h1
    by_contra hcon
    push_neg at hcon
    have hc : ¬ q.valuation K (c : K) ≤ exp (-1) := fun h' => hcon.1 (hdvd c h')
    have hd : ¬ q.valuation K (d : K) ≤ exp (-1) := fun h' => hcon.2 (hdvd d h')
    have hc1 : q.valuation K (c : K) = 1 :=
      le_antisymm (c.2 q hq) (not_lt.mp fun h' => hc (le_exp_neg_one_of_lt_one h'))
    have hd1 : q.valuation K (d : K) = 1 :=
      le_antisymm (d.2 q hq) (not_lt.mp fun h' => hd (le_exp_neg_one_of_lt_one h'))
    rw [hc1, hd1, one_mul] at h1
    exact hlt h1
open Classical in
theorem prime_of_ifval {S : Set (HeightOneSpectrum (𝓞 K))} (a : S.integer K)
    {J : Ideal (𝓞 K)} (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (hJS : ∀ v ∈ S, v.asIdeal ≠ J)
    (hval : ∀ v ∉ S, v.valuation K (a : K) = if v.asIdeal = J then exp (-1) else 1) :
    Prime a := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨J, hJ, hJ0⟩
  have hq : q ∉ S := fun h => hJS q h rfl
  refine prime_of_valuation a q hq (by rw [hval q hq, if_pos rfl]) fun v hv hvq => ?_
  rw [hval v hv, if_neg]
  intro h; exact hvq (HeightOneSpectrum.ext h)
open Classical in
theorem not_associated_of_ifval {S : Set (HeightOneSpectrum (𝓞 K))} (a a' : S.integer K)
    {J J' : Ideal (𝓞 K)} (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (hJS : ∀ v ∈ S, v.asIdeal ≠ J)
    (hval : ∀ v ∉ S, v.valuation K (a : K) = if v.asIdeal = J then exp (-1) else 1)
    (hval' : ∀ v ∉ S, v.valuation K (a' : K) = if v.asIdeal = J' then exp (-1) else 1)
    (hJJ : J ≠ J') : ¬ Associated a a' := by
  let q : HeightOneSpectrum (𝓞 K) := ⟨J, hJ, hJ0⟩
  have hq : q ∉ S := fun h => hJS q h rfl
  intro h
  have e := valuation_eq_of_associated h hq
  rw [hval q hq, hval' q hq, if_pos rfl, if_neg hJJ] at e
  exact exp_neg_one_ne_one e
end SPrime
section Ideals
variable {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
lemma prodS_le {p : HeightOneSpectrum (𝓞 K)} (hp : p ∈ S) :
    (∏ q ∈ S, q.asIdeal) ≤ p.asIdeal :=
  Ideal.prod_le_inf.trans (Finset.inf_le hp)
lemma prodS_not_le {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    ¬ (∏ q ∈ S, q.asIdeal) ≤ v.asIdeal := by
  intro h
  obtain ⟨q, hq, hle⟩ := (v.isPrime.prod_le).mp h
  have hqv : q = v := HeightOneSpectrum.ext (q.isMaximal.eq_of_le v.isPrime.ne_top hle)
  exact hv (hqv ▸ hq)
lemma prodS_ne_bot : (∏ q ∈ S, q.asIdeal) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => by rw [Ideal.zero_eq_bot]; exact p.ne_bot
lemma exists_gen_pow :
    ∃ s₁ : 𝓞 K, Ideal.span {s₁} = (∏ q ∈ S, q.asIdeal) ^ classNumber K := by
  have hm : (∏ q ∈ S, q.asIdeal) ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_of_ne_zero (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
  have h1 : ClassGroup.mk0 ((⟨_, hm⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) = 1 := by
    rw [map_pow, classNumber, pow_card_eq_one]
  have h2 : ((⟨_, hm⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ classNumber K) =
      ⟨_ ^ classNumber K, pow_mem hm _⟩ := Subtype.ext (by simp)
  rw [h2, ClassGroup.mk0_eq_one_iff] at h1
  haveI := h1
  exact ⟨_, Ideal.span_singleton_generator _⟩
lemma exists_small_gen (R : ℕ) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ ∀ p ∈ S, g ∈ p.asIdeal ^ R := by
  obtain ⟨s₁, hs₁⟩ := exists_gen_pow S
  have hh : classNumber K ≠ 0 := classNumber_ne_zero K
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hs₁
    have : (∏ q ∈ S, q.asIdeal) ^ classNumber K ≠ 0 :=
      pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
    exact this (by rw [← hs₁, Ideal.zero_eq_bot])
  refine ⟨s₁ ^ R, pow_ne_zero _ hs₁0, fun p hp => Ideal.pow_mem_pow ?_ R⟩
  rw [← Ideal.span_singleton_le_iff_mem, hs₁]
  exact (Ideal.pow_le_self hh).trans (prodS_le S hp)
lemma exists_scale (A B : HeightOneSpectrum (𝓞 K) → K) :
    ∃ s : 𝓞 K, s ≠ 0 ∧
      (∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))), v.valuation K (algebraMap (𝓞 K) K s) = 1) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * A p) ≤ 1) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * B p) ≤ 1) := by
  obtain ⟨s₁, hs₁⟩ := exists_gen_pow S
  have hh : classNumber K ≠ 0 := classNumber_ne_zero K
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hs₁
    have : (∏ q ∈ S, q.asIdeal) ^ classNumber K ≠ 0 :=
      pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact prodS_ne_bot S)
    exact this (by rw [← hs₁, Ideal.zero_eq_bot])
  obtain ⟨e, he⟩ := exists_nat_le_exp S
    (fun p => max (p.valuation K (A p)) (p.valuation K (B p)))
  have hsp : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s₁) ≤ exp (-1) := by
    intro p hp
    refine le_exp_neg_one_of_lt_one ?_
    rw [val_coe, p.intValuation_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, hs₁]
    exact (Ideal.pow_le_self hh).trans (prodS_le S hp)
  have hspe : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (s₁ ^ e)) ≤ exp (-(e : ℤ)) := by
    intro p hp
    rw [map_pow, map_pow]
    calc _ ≤ (exp (-1) : ℤᵐ⁰) ^ e := pow_le_pow_left' (hsp p hp) e
      _ = exp (-(e : ℤ)) := by rw [← exp_nsmul]; congr 1; simp
  have key : ∀ p ∈ S, ∀ z : K, p.valuation K z ≤ exp (e : ℤ) →
      p.valuation K (algebraMap (𝓞 K) K (s₁ ^ e) * z) ≤ 1 := by
    intro p hp z hz
    rw [map_mul]
    calc _ ≤ exp (-(e : ℤ)) * exp (e : ℤ) := mul_le_mul' (hspe p hp) hz
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine ⟨s₁ ^ e, pow_ne_zero _ hs₁0, fun v hv => ?_, fun p hp => key p hp _
    ((le_max_left _ _).trans (he p hp)), fun p hp => key p hp _ ((le_max_right _ _).trans (he p hp))⟩
  rw [map_pow, map_pow, val_coe]
  have hnot : s₁ ∉ v.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, hs₁]
    intro h
    exact prodS_not_le S hv (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) h)
  have h1 : v.intValuation s₁ = 1 :=
    le_antisymm (v.intValuation_le_one s₁)
      (not_lt.mp fun h => hnot ((v.intValuation_lt_one_iff_mem s₁).mp h))
  rw [h1, one_pow]
end Ideals
lemma exists_avoid {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (A B g : R) (hg : g ≠ 0) :
    ∃ n : ℕ, A + n * g ≠ 0 ∧ B + n * g ≠ 0 := by
  have key : ∀ m n : ℕ, m ≠ n → ∀ C : R, C + m * g = 0 → C + n * g = 0 → False := by
    intro m n hmn C h1 h2
    have : ((m : R) - n) * g = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact hmn (Nat.cast_injective (sub_eq_zero.mp h))
    · exact hg h
  by_contra hcon
  push_neg at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  by_cases a0 : A + ((0 : ℕ) : R) * g = 0
  · by_cases a1 : A + ((1 : ℕ) : R) * g = 0
    · exact key 0 1 (by norm_num) A a0 a1
    · have b1 := h1 a1
      by_cases a2 : A + ((2 : ℕ) : R) * g = 0
      · exact key 0 2 (by norm_num) A a0 a2
      · exact key 1 2 (by norm_num) B b1 (h2 a2)
  · have b0 := h0 a0
    by_cases a1 : A + ((1 : ℕ) : R) * g = 0
    · by_cases a2 : A + ((2 : ℕ) : R) * g = 0
      · exact key 1 2 (by norm_num) A a1 a2
      · exact key 0 2 (by norm_num) B b0 (h2 a2)
    · exact key 0 1 (by norm_num) B b0 (h1 a1)
section Targets
variable {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
lemma exists_targets (s : 𝓞 K) (A B : HeightOneSpectrum (𝓞 K) → K)
    (hA : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * A p) ≤ 1)
    (hB : ∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * B p) ≤ 1) (R : ℕ) :
    ∃ α β : HeightOneSpectrum (𝓞 K) → 𝓞 K, ∃ c₀ c₁ : 𝓞 K,
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (α p) - algebraMap (𝓞 K) K s * A p) ≤
        exp (-(R : ℤ))) ∧
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K (β p) - algebraMap (𝓞 K) K s * B p) ≤
        exp (-(R : ℤ))) ∧
      (∀ p ∈ S, c₁ - α p ∈ p.asIdeal ^ R) ∧ (∀ p ∈ S, c₀ - β p ∈ p.asIdeal ^ R) ∧
      c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₀ + 2 * c₁ ≠ 0 := by
  classical
  haveI : CharZero (𝓞 K) := ⟨fun m n h => Nat.cast_injective (R := K)
    (by simpa using congrArg (algebraMap (𝓞 K) K) h)⟩
  have happ : ∀ (F : HeightOneSpectrum (𝓞 K) → K),
      (∀ p ∈ S, p.valuation K (algebraMap (𝓞 K) K s * F p) ≤ 1) →
      ∀ p, ∃ α : 𝓞 K, p ∈ S →
        p.valuation K (algebraMap (𝓞 K) K α - algebraMap (𝓞 K) K s * F p) ≤ exp (-(R : ℤ)) := by
    intro F hF p
    by_cases hp : p ∈ S
    · obtain ⟨α, hα⟩ := exists_valuation_sub_lt_of_integer (R := 𝓞 K) p (hF p hp)
        (Units.mk0 (exp (-(R : ℤ))) exp_ne_zero)
      exact ⟨α, fun _ => le_of_lt (by simpa only [Units.val_mk0] using hα)⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose α hα using happ A hA
  choose β hβ using happ B hB
  have hprime : ∀ p ∈ S, Prime p.asIdeal := fun p _ => p.prime
  have hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.asIdeal ≠ q.asIdeal :=
    fun p _ q _ hpq h => hpq (HeightOneSpectrum.ext h)
  obtain ⟨c₁', hc₁'⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun p => p.asIdeal) (fun _ => R) hprime hcop (fun p => α p)
  obtain ⟨c₀', hc₀'⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun p => p.asIdeal) (fun _ => R) hprime hcop (fun p => β p)
  obtain ⟨g, hg0, hg⟩ := exists_small_gen S R
  obtain ⟨n₁, hn₁, -⟩ := exists_avoid c₁' c₁' g hg0
  obtain ⟨n₀, hn₀, hn₂⟩ := exists_avoid c₀' (c₀' + 2 * (c₁' + n₁ * g)) g hg0
  refine ⟨α, β, c₀' + n₀ * g, c₁' + n₁ * g, fun p hp => hα p hp, fun p hp => hβ p hp,
    fun p hp => ?_, fun p hp => ?_, hn₀, hn₁, ?_⟩
  · have : c₁' + n₁ * g - α p = (c₁' - α p) + n₁ * g := by ring
    rw [this]
    exact Ideal.add_mem _ (hc₁' p hp) (Ideal.mul_mem_left _ _ (hg p hp))
  · have : c₀' + n₀ * g - β p = (c₀' - β p) + n₀ * g := by ring
    rw [this]
    exact Ideal.add_mem _ (hc₀' p hp) (Ideal.mul_mem_left _ _ (hg p hp))
  · have : c₀' + n₀ * g + 2 * (c₁' + n₁ * g) = c₀' + 2 * (c₁' + n₁ * g) + n₀ * g := by ring
    rw [this]; exact hn₂
end Targets
section Balls
variable {K : Type} [Field K] [NumberField K]
lemma inAdicBall_div {p : HeightOneSpectrum (𝓞 K)} {s : 𝓞 K} (hs : algebraMap (𝓞 K) K s ≠ 0)
    {t α : 𝓞 K} {a₀ z : K} {M R : ℕ}
    (hR : exp (-(R : ℤ)) ≤ exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s))
    (h1 : t - α ∈ p.asIdeal ^ R) (h2 : p.valuation K (z - algebraMap (𝓞 K) K s * a₀) ≤ exp (-(R : ℤ)))
    (hz : z = algebraMap (𝓞 K) K α) :
    InAdicBall p a₀ (algebraMap (𝓞 K) K t / algebraMap (𝓞 K) K s) M := by
  unfold InAdicBall
  subst hz
  have hv : p.valuation K (algebraMap (𝓞 K) K s) ≠ 0 := (Valuation.ne_zero_iff _).mpr hs
  have h1' : p.valuation K (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K α) ≤ exp (-(R : ℤ)) := by
    rw [← map_sub, val_coe]
    exact (p.intValuation_le_pow_iff_mem _ _).mpr h1
  have h3 : p.valuation K (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K s * a₀) ≤
      exp (-(R : ℤ)) := by
    have : algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K s * a₀ =
        (algebraMap (𝓞 K) K t - algebraMap (𝓞 K) K α) +
          (algebraMap (𝓞 K) K α - algebraMap (𝓞 K) K s * a₀) := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le h1' h2)
  have key : p.valuation K (algebraMap (𝓞 K) K t / algebraMap (𝓞 K) K s - a₀) *
      p.valuation K (algebraMap (𝓞 K) K s) ≤
        exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s) := by
    rw [← map_mul, sub_mul, div_mul_cancel₀ _ hs, mul_comm a₀]
    exact h3.trans hR
  have := mul_le_mul_left key (p.valuation K (algebraMap (𝓞 K) K s))⁻¹
  rwa [mul_inv_cancel_right₀ hv, mul_inv_cancel_right₀ hv] at this
end Balls
section Arch
variable {K : Type} [Field K] [NumberField K]
lemma norm_emb_sub_le {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 K)) (φ : K →+* ℂ) (z s : 𝓞 K)
    (N δ : ℝ) (h : ∀ i, |(b.repr z i : ℝ) - N * (b.repr s i : ℝ)| ≤ δ * N) :
    ‖φ (algebraMap (𝓞 K) K z) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      δ * N * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ := by
  have hexp : ∀ w : 𝓞 K, φ (algebraMap (𝓞 K) K w) =
      ∑ i, ((b.repr w i : ℤ) : ℂ) * φ (algebraMap (𝓞 K) K (b i)) := by
    intro w
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast]
  have e : φ (algebraMap (𝓞 K) K z) - (N : ℂ) * φ (algebraMap (𝓞 K) K s) =
      ∑ i, ((((b.repr z i : ℝ) - N * (b.repr s i : ℝ) : ℝ)) : ℂ) * φ (algebraMap (𝓞 K) K (b i)) := by
    rw [hexp z, hexp s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
lemma exists_delta (s : 𝓞 K) (hs : algebraMap (𝓞 K) K s ≠ 0) {ι : Type} [Fintype ι]
    (b : Basis ι ℤ (𝓞 K)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ φ : K →+* ℂ,
      δ * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ θ * ‖φ (algebraMap (𝓞 K) K s)‖ := by
  obtain ⟨φ₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun φ : K →+* ℂ => ‖φ (algebraMap (𝓞 K) K s)‖) Finset.univ_nonempty
  set m := ‖φ₀ (algebraMap (𝓞 K) K s)‖
  have hm : 0 < m := norm_pos_iff.mpr ((map_ne_zero φ₀).mpr hs)
  set C := ∑ φ : K →+* ℂ, ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨θ * m / (C + 1), by positivity, fun φ => ?_⟩
  have hCφ : ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ C + 1 := by
    have := Finset.single_le_sum (f := fun φ : K →+* ℂ => ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ φ)
    linarith
  calc θ * m / (C + 1) * ∑ i, ‖φ (algebraMap (𝓞 K) K (b i))‖ ≤ θ * m / (C + 1) * (C + 1) :=
        mul_le_mul_of_nonneg_left hCφ (by positivity)
    _ = θ * m := div_mul_cancel₀ _ (by positivity)
    _ ≤ θ * ‖φ (algebraMap (𝓞 K) K s)‖ :=
        mul_le_mul_of_nonneg_left (hmin φ (Finset.mem_univ φ)) hθ.le
lemma real_place_bound {σ X Y N θ ε : ℝ} (hσ : σ ≠ 0) (hN : 0 < N) (_hθ0 : 0 ≤ θ)
    (hθ4 : θ ≤ 1 / 4) (hθε : θ ≤ ε / 4) (hε : 0 < ε)
    (hX : |X - N * σ| ≤ N * θ * |σ|) (hY : |Y - N * σ| ≤ N * θ * |σ|) :
    |(Y / σ) / ((X + Y) / σ) - 1 / 2| < ε ∧ 0 < (X + Y) / σ := by
  have hσa : 0 < |σ| := abs_pos.mpr hσ
  have hX' : |X / σ - N| ≤ N * θ := by
    rw [show X / σ - N = (X - N * σ) / σ by field_simp, abs_div, div_le_iff₀ hσa]; exact hX
  have hY' : |Y / σ - N| ≤ N * θ := by
    rw [show Y / σ - N = (Y - N * σ) / σ by field_simp, abs_div, div_le_iff₀ hσa]; exact hY
  rw [add_div]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hX'
  obtain ⟨hy1, hy2⟩ := abs_le.mp hY'
  have hNθ : N * θ ≤ N / 4 := by nlinarith
  have hNθε : N * θ ≤ N * ε / 4 := by nlinarith
  have hden : 3 * N / 2 ≤ X / σ + Y / σ := by linarith
  have hpos : 0 < X / σ + Y / σ := by linarith
  have hεd : ε * (3 * N / 2) ≤ ε * (X / σ + Y / σ) := mul_le_mul_of_nonneg_left hden hε.le
  have hNε : 0 < N * ε := mul_pos hN hε
  refine ⟨?_, hpos⟩
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith
end Arch
section DS
variable {K : Type} [Field K] [NumberField K]
noncomputable def ds (S : Set (HeightOneSpectrum (𝓞 K))) (s : 𝓞 K)
    (hs : ∀ v ∉ S, v.valuation K (algebraMap (𝓞 K) K s) = 1) (z : 𝓞 K) : S.integer K :=
  ⟨algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K s, fun v hv => by
    rw [map_div₀, hs v hv, div_one]; exact v.valuation_le_one z⟩
lemma coe_ds (S : Set (HeightOneSpectrum (𝓞 K))) (s : 𝓞 K) (hs) (z : 𝓞 K) :
    ((ds S s hs z : S.integer K) : K) = algebraMap (𝓞 K) K z / algebraMap (𝓞 K) K s := rfl
open Classical in
lemma intValuation_of_span_eq {z : 𝓞 K} {I J : Ideal (𝓞 K)} (hz : Ideal.span {z} = I * J)
    (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (v : HeightOneSpectrum (𝓞 K)) (hIv : ¬ I ≤ v.asIdeal) :
    v.intValuation z = if v.asIdeal = J then exp (-1) else 1 := by
  split_ifs with hvJ
  · have h1 : v.intValuation z ≤ exp (-((1 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_mem, pow_one, hvJ]
      exact (Ideal.span_singleton_le_iff_mem _).mp (hz.le.trans Ideal.mul_le_right)
    have h2 : ¬ v.intValuation z ≤ exp (-((2 : ℕ) : ℤ)) := by
      rw [v.intValuation_le_pow_iff_dvd, hvJ, hz, pow_two]
      intro h
      have hJne : J ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
      have hJI : J ∣ I := (mul_dvd_mul_iff_right hJne).mp h
      exact hIv (by rw [hvJ]; exact Ideal.le_of_dvd hJI)
    exact eq_exp_neg_one_of (by simpa using h1) (by simpa using h2)
  · have hz' : z ∉ v.asIdeal := by
      rw [← Ideal.span_singleton_le_iff_mem, hz]
      intro h
      rcases v.isPrime.mul_le.mp h with h | h
      · exact hIv h
      · exact hvJ ((hJ.isMaximal hJ0).eq_of_le v.isPrime.ne_top h).symm
    exact le_antisymm (v.intValuation_le_one z)
      (not_lt.mp fun h => hz' ((v.intValuation_lt_one_iff_mem z).mp h))
open Classical in
lemma val_ds {S : Set (HeightOneSpectrum (𝓞 K))} {s : 𝓞 K} (hs) {z : 𝓞 K} {I J : Ideal (𝓞 K)}
    (hz : Ideal.span {z} = I * J) (hJ : J.IsPrime) (hJ0 : J ≠ ⊥)
    (hIS : ∀ v ∉ S, ¬ I ≤ v.asIdeal) :
    ∀ v ∉ S, v.valuation K ((ds S s hs z : S.integer K) : K) =
      if v.asIdeal = J then exp (-1) else 1 := by
  intro v hv
  rw [coe_ds, map_div₀, hs v hv, div_one, val_coe]
  exact intValuation_of_span_eq hz hJ hJ0 v (hIS v hv)
lemma ne_of_class {z c : 𝓞 K} {I J 𝔪c T : Ideal (𝓞 K)} (hz : Ideal.span {z} = I * J)
    (hI0 : I ≠ ⊥) (hT : T = I * 𝔪c) (hcT : Ideal.span {c} ⊔ T = I) (hzc : z - c ∈ T)
    {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hcP : 𝔪c ≤ P) : P ≠ J := by
  intro hPJ
  rw [← hPJ] at hz
  have hTP : T ≤ I * P := by rw [hT]; exact Ideal.mul_mono_right hcP
  have hzP : z ∈ I * P := (Ideal.span_singleton_le_iff_mem _).mp hz.le
  have hcP' : c ∈ I * P := by
    have e : c = z - (z - c) := by ring
    rw [e]; exact Ideal.sub_mem _ hzP (hTP hzc)
  have h1 : I ≤ I * P :=
    calc I = Ideal.span {c} ⊔ T := hcT.symm
      _ ≤ I * P := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hcP') hTP
  have h2 : I * P = I * ⊤ := by rw [Ideal.mul_top]; exact le_antisymm Ideal.mul_le_left h1
  have hI0' : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  exact hP.ne_top (mul_left_cancel₀ hI0' h2)
lemma exists_of_primeWeight_pos {I : Ideal (𝓞 K)} {x : 𝓞 K} (h : 0 < primeWeight I x) :
    ∃ J : Ideal (𝓞 K), J.IsPrime ∧ J ≠ ⊥ ∧ Ideal.span {x} = I * J := by
  unfold primeWeight at h
  split_ifs at h with hJ
  · exact hJ
  · exact absurd h (lt_irrefl 0)
end DS
theorem primeAP3NumberField_of_strongCore (hC : CircleMethodCoreStrong) :
    PrimeAP3NumberField := by
  intro K _ _ S a₀ b₀ M ε hε
  classical
  set 𝔪 : Ideal (𝓞 K) := ∏ q ∈ S, q.asIdeal with h𝔪def
  have h𝔪0 : 𝔪 ≠ ⊥ := prodS_ne_bot S
  obtain ⟨s, hs0, hsv, hsA, hsB⟩ := exists_scale S a₀ (fun p => b₀ p - a₀ p)
  have hsK : algebraMap (𝓞 K) K s ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (𝓞 K) K)]
    exact (IsFractionRing.injective (𝓞 K) K).ne hs0
  obtain ⟨m, hm⟩ := exists_nat_exp_le S (fun p => p.valuation K (algebraMap (𝓞 K) K s))
    (fun p _ => (Valuation.ne_zero_iff _).mpr hsK)
  set R₀ : ℕ := M + m with hR₀def
  have hR₀ : ∀ p ∈ S, exp (-(R₀ : ℤ)) ≤ exp (-(M : ℤ)) * p.valuation K (algebraMap (𝓞 K) K s) :=
    fun p hp => by
      rw [show (-(R₀ : ℤ)) = -(M : ℤ) + -(m : ℤ) by push_cast [hR₀def]; ring, exp_add]
      exact mul_le_mul_right (hm p hp) _
  obtain ⟨α, β, c₀, c₁, hα, hβ, hc₁, hc₀, hc₀0, hc₁0, hc₂0⟩ :=
    exists_targets S s a₀ (fun p => b₀ p - a₀ p) hsA hsB R₀
  set c : Fin 3 → 𝓞 K := ![c₀, c₁, c₀ + 2 * c₁] with hcdef
  have hc0' : c 0 = c₀ := rfl
  have hc1' : c 1 = c₁ := rfl
  have hc2' : c 2 = c₀ + 2 * c₁ := rfl
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j; fin_cases j
    · exact hc₀0
    · exact hc₁0
    · exact hc₂0
  obtain ⟨m', hm'⟩ := exists_nat_exp_le ((Finset.univ : Finset (Fin 3)) ×ˢ S)
    (fun q => q.2.intValuation (c q.1)) (fun q _ => q.2.intValuation_ne_zero _ (hc0 q.1))
  set R' : ℕ := R₀ + m' + 1 with hR'def
  have hcR' : ∀ j, ∀ p ∈ S, c j ∉ p.asIdeal ^ R' := by
    intro j p hp h
    rw [← p.intValuation_le_pow_iff_mem] at h
    have := (hm' (j, p) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩)).trans h
    rw [exp_le_exp] at this
    omega
  set T : Ideal (𝓞 K) := 𝔪 ^ R' with hTdef
  have hT0 : T ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact h𝔪0)
  have hTp : ∀ p ∈ S, T ≤ p.asIdeal ^ R₀ := fun p hp =>
    (Ideal.pow_right_mono (prodS_le S hp) R').trans (Ideal.pow_le_pow_right (by omega))
  have hTv : ∀ v ∉ S, ¬ T ≤ v.asIdeal := fun v hv h =>
    prodS_not_le S hv (Ideal.IsPrime.le_of_pow_le (hP := v.isPrime) h)
  set I : Fin 3 → Ideal (𝓞 K) := fun j => Ideal.span {c j} ⊔ T with hIdef
  have hIT : ∀ j, ∃ 𝔫 : Ideal (𝓞 K), T = I j * 𝔫 := fun j =>
    Ideal.dvd_iff_le.mpr le_sup_right
  choose 𝔪c h𝔪c using hIT
  have hI0 : ∀ j, I j ≠ ⊥ := fun j h => hT0 (eq_bot_iff.mpr (h ▸ (le_sup_right : T ≤ I j)))
  have hIv : ∀ j, ∀ v ∉ S, ¬ I j ≤ v.asIdeal := fun j v hv h =>
    hTv v hv ((le_sup_right : T ≤ I j).trans h)
  have h𝔪cS : ∀ j, ∀ p ∈ S, 𝔪c j ≤ p.asIdeal := by
    intro j p hp
    by_contra hn
    have hcop : IsCoprime (p.asIdeal ^ R') (𝔪c j) := by
      apply IsCoprime.pow_left
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      exact hn (le_sup_right.trans_eq (p.isMaximal.eq_of_le hne le_sup_left).symm)
    have hdvd : p.asIdeal ^ R' ∣ I j * 𝔪c j := by
      rw [← h𝔪c j]; exact Ideal.dvd_iff_le.mpr (Ideal.pow_right_mono (prodS_le S hp) R')
    exact hcR' j p hp (Ideal.le_of_dvd (hcop.dvd_of_dvd_mul_right hdvd)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  have h𝔪c𝔪 : ∀ j, 𝔪c j ≤ 𝔪 := by
    intro j
    refine Ideal.le_of_dvd (Finset.prod_dvd_of_coprime ?_ fun p hp =>
      Ideal.dvd_iff_le.mpr (h𝔪cS j p hp))
    intro p _ q _ hpq
    show IsCoprime p.asIdeal q.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have e := p.isMaximal.eq_of_le hne le_sup_left
    have hqp : q.asIdeal ≤ p.asIdeal := le_sup_right.trans_eq e.symm
    exact hpq (HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top hqp).symm)
  have hT𝔪c : ∀ j, T ≤ 𝔪c j := fun j => (h𝔪c j).le.trans Ideal.mul_le_right
  have hcls : ∀ j z, InClass (I j) (𝔪c j) (c j) z ↔ z ∈ I j ∧ z - c j ∈ T := by
    intro j z; unfold InClass; rw [← h𝔪c j]
  set θ : ℝ := min (1 / 4) (ε / 4) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (by linarith)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθε : θ ≤ ε / 4 := min_le_right _ _
  set bK := RingOfIntegers.basis K
  obtain ⟨δ, hδ, hδφ⟩ := exists_delta s hsK bK hθ
  set u : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ := fun i => (bK.repr s i : ℝ)
  obtain ⟨N₀, hN₀⟩ := hC K bK ⊤ 𝔪 R' I 𝔪c c ∅ top_ne_bot h𝔪0
    (fun j => ⟨hI0 j, by rw [Ideal.top_mul]; exact le_sup_right, le_top⟩)
    (fun j => ⟨h𝔪c𝔪 j, hT𝔪c j⟩)
    (fun j => ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
      (congrArg (fun t => Ideal.span {c j} ⊔ t) (h𝔪c j)).symm.trans rfl⟩)
    (by
      intro x y hx hy
      rw [hcls] at hx hy ⊢
      have e : x + 2 * y - c 2 = (x - c 0) + 2 * (y - c 1) := by rw [hc0', hc1', hc2']; ring
      have hmem : x + 2 * y - c 2 ∈ T := by
        rw [e]; exact Ideal.add_mem _ hx.2 (Ideal.mul_mem_left _ _ hy.2)
      refine ⟨?_, hmem⟩
      have e2 : x + 2 * y = c 2 + (x + 2 * y - c 2) := by ring
      rw [e2]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_right hmem))
    u u δ hδ
  set N : ℝ := max N₀ 1 with hNdef
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨x, y, hxb, hyb, hxc, hyc, hzc, P, hP, hsx, hsy, hsz, hJ01, hJ02, hJ12⟩ :=
    hN₀ N (le_max_left _ _)
  rw [hcls] at hxc hyc hzc
  obtain ⟨hJ₀p, hJ₀0, -⟩ := hP 0
  obtain ⟨hJ₁p, hJ₁0, -⟩ := hP 1
  obtain ⟨hJ₂p, hJ₂0, -⟩ := hP 2
  set J₀ := P 0
  set J₁ := P 1
  set J₂ := P 2
  have hJS : ∀ j (z : 𝓞 K) (J : Ideal (𝓞 K)), Ideal.span {z} = I j * J → z - c j ∈ T →
      ∀ v ∈ (S : Set (HeightOneSpectrum (𝓞 K))), v.asIdeal ≠ J := fun j z J hz hzc v hv =>
    ne_of_class hz (hI0 j) (h𝔪c j) rfl hzc v.isPrime (h𝔪cS j v hv)
  have hIS : ∀ j, ∀ v ∉ (S : Set (HeightOneSpectrum (𝓞 K))), ¬ I j ≤ v.asIdeal :=
    fun j v hv => hIv j v hv
  set Sset : Set (HeightOneSpectrum (𝓞 K)) := (S : Set (HeightOneSpectrum (𝓞 K)))
  have hvx := val_ds (S := Sset) hsv hsx hJ₀p hJ₀0 (hIS 0)
  have hvy := val_ds (S := Sset) hsv hsy hJ₁p hJ₁0 (hIS 1)
  have hvz := val_ds (S := Sset) hsv hsz hJ₂p hJ₂0 (hIS 2)
  have hpx := prime_of_ifval _ hJ₀p hJ₀0 (hJS 0 x J₀ hsx hxc.2) hvx
  have hpy := prime_of_ifval _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy
  have hpz := prime_of_ifval _ hJ₂p hJ₂0 (hJS 2 _ J₂ hsz hzc.2) hvz
  set a := ds Sset s hsv y with hadef
  set b := ds Sset s hsv (x + y) with hbdef
  have hab : a + b = ds Sset s hsv (x + 2 * y) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, coe_ds, hadef, hbdef, map_add, map_mul, map_ofNat]
    ring
  have hamb : a - b = -ds Sset s hsv x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_neg, coe_ds, hadef, hbdef, map_add]
    ring
  have hφx : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      N * θ * ‖φ (algebraMap (𝓞 K) K s)‖ := fun φ => by
    refine (norm_emb_sub_le bK φ x s N δ hxb).trans ?_
    have := hδφ φ
    nlinarith
  have hφy : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)‖ ≤
      N * θ * ‖φ (algebraMap (𝓞 K) K s)‖ := fun φ => by
    refine (norm_emb_sub_le bK φ y s N δ hyb).trans ?_
    have := hδφ φ
    nlinarith
  refine ⟨a, b, hpy.ne_zero, ?_, fun p hp => ⟨?_, ?_⟩, fun w hw => ?_, ?_⟩
  · -- `b ≠ 0`
    intro hb0
    have hb0' : algebraMap (𝓞 K) K (x + y) = 0 := by
      have := congrArg (fun t : Sset.integer K => (t : K)) hb0
      simp only [hbdef, coe_ds, ZeroMemClass.coe_zero, div_eq_zero_iff] at this
      exact this.resolve_right hsK
    let φ : K →+* ℂ := Classical.arbitrary _
    have hφs : 0 < ‖φ (algebraMap (𝓞 K) K s)‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hsK)
    have h0 : φ (algebraMap (𝓞 K) K x) + φ (algebraMap (𝓞 K) K y) = 0 := by
      rw [← map_add, ← map_add, hb0', map_zero]
    have e : -(2 * (N : ℂ) * φ (algebraMap (𝓞 K) K s)) =
        (φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)) +
          (φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s)) := by
      linear_combination -h0
    have h1 := norm_add_le (φ (algebraMap (𝓞 K) K x) - (N : ℂ) * φ (algebraMap (𝓞 K) K s))
      (φ (algebraMap (𝓞 K) K y) - (N : ℂ) * φ (algebraMap (𝓞 K) K s))
    rw [← e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hN, show ‖(2 : ℂ)‖ = 2 by simp] at h1
    have h2 := hφx φ
    have h3 := hφy φ
    nlinarith [mul_pos hN hφs]
  · -- ball for `a`
    show InAdicBall p (a₀ p) (algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K s) M
    exact inAdicBall_div hsK (hR₀ p hp)
      (show y - α p ∈ p.asIdeal ^ R₀ by
        have e : y - α p = (y - c₁) + (c₁ - α p) := by ring
        rw [e]; exact Ideal.add_mem _ (hTp p hp hyc.2) (hc₁ p hp))
      (hα p hp) rfl
  · -- ball for `b`
    show InAdicBall p (b₀ p) (algebraMap (𝓞 K) K (x + y) / algebraMap (𝓞 K) K s) M
    refine inAdicBall_div (α := β p + α p) hsK (hR₀ p hp)
      (show x + y - (β p + α p) ∈ p.asIdeal ^ R₀ by
        have e : x + y - (β p + α p) = (x - c₀) + (y - c₁) + ((c₀ - β p) + (c₁ - α p)) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.add_mem _ (hTp p hp hxc.2) (hTp p hp hyc.2))
          (Ideal.add_mem _ (hc₀ p hp) (hc₁ p hp)))
      ?_ rfl
    have e : algebraMap (𝓞 K) K (β p + α p) - algebraMap (𝓞 K) K s * b₀ p =
        (algebraMap (𝓞 K) K (β p) - algebraMap (𝓞 K) K s * (b₀ p - a₀ p)) +
          (algebraMap (𝓞 K) K (α p) - algebraMap (𝓞 K) K s * a₀ p) := by
      rw [map_add]; ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hβ p hp) (hα p hp))
  · -- real places
    set r := InfinitePlace.embedding_of_isReal hw
    have hra : r (a : K) = r (algebraMap (𝓞 K) K y) / r (algebraMap (𝓞 K) K s) := by
      rw [hadef, coe_ds, map_div₀]
    have hrb : r (b : K) = (r (algebraMap (𝓞 K) K x) + r (algebraMap (𝓞 K) K y)) /
        r (algebraMap (𝓞 K) K s) := by
      rw [hbdef, coe_ds, map_div₀, map_add, map_add]
    have hσ : r (algebraMap (𝓞 K) K s) ≠ 0 := (map_ne_zero r).mpr hsK
    have hreal : ∀ t : 𝓞 K, ‖w.embedding (algebraMap (𝓞 K) K t) - (N : ℂ) *
        w.embedding (algebraMap (𝓞 K) K s)‖ ≤ N * θ * ‖w.embedding (algebraMap (𝓞 K) K s)‖ →
        |r (algebraMap (𝓞 K) K t) - N * r (algebraMap (𝓞 K) K s)| ≤
          N * θ * |r (algebraMap (𝓞 K) K s)| := by
      intro t ht
      rw [← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs] at ht
      exact ht
    rw [hra, hrb]
    exact real_place_bound hσ hN hθ.le hθ4 hθε hε (hreal x (hφx _)) (hreal y (hφy _))
  · -- the prime triple
    refine ⟨hpy, by rw [hab]; exact hpz, by rw [hamb]; exact hpx.neg, ?_, ?_, ?_⟩
    · rw [hab]
      exact not_associated_of_ifval _ _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy hvz hJ12
    · rw [hamb, Associated.neg_right_iff]
      exact not_associated_of_ifval _ _ hJ₁p hJ₁0 (hJS 1 y J₁ hsy hyc.2) hvy hvx hJ01.symm
    · rw [hab, hamb, Associated.neg_right_iff]
      exact not_associated_of_ifval _ _ hJ₂p hJ₂0 (hJS 2 _ J₂ hsz hzc.2) hvz hvx hJ02.symm
end ManinKP.PrimeAP3
end
end

-- === MOD: Mathproof.Manin72Full.Kai.Interface ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : 𝓞 K :=
  ((β.equivFun.symm v : a) : 𝓞 K)
noncomputable def lam {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  vonMangoldtA a (pt β v)
noncomputable def cram (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ℝ :=
  cramerA Q a (pt β v)
noncomputable def dot (θ : ι → ℝ) (v : ι → ℤ) : ℝ := ∑ i, θ i * (v i : ℝ)
open Classical in
noncomputable def boxPts (N : ℝ) (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋).filter
    fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (q : ℤ) ∣ v i - c i
open Classical in
noncomputable def classDensity (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (c : ι → ℤ) : ℝ :=
  (((q * primorialLt Q : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ u ∈ grid ι (q * primorialLt Q),
      if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0
noncomputable def mainTerm (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (q : ℕ) (c : ι → ℤ) : ℝ :=
  (MeasureTheory.volume S).toReal * classDensity Q β q c
def MajorArc (L N : ℝ) (θ : ι → ℝ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ∧ ∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / q| ≤ L / N
def BoxPNTError : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, lam β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
def CramerBoxCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A B : ℝ, 1 < A → 0 < B → ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ B → ∀ c : ι → ℤ,
        |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
def MinorArcPrimeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
def CramerMinorArc : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 1 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.U2Fourier ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset ComplexConjugate
section Transport
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
lemma quadSum_image (e : G →+ H) (he : Function.Injective e) (s : Finset G) (f : H → ℂ) :
    quadSum (s.image e) f = quadSum s (f ∘ e) := by
  unfold quadSum
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => he h)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
  have h2 : (e (y + z - x) ∈ s.image e) ↔ (y + z - x ∈ s) := by
    rw [Finset.mem_image]; constructor
    · rintro ⟨w, hw, hwe⟩; rwa [← he hwe]
    · intro h; exact ⟨_, h, rfl⟩
  rw [h1]
  by_cases h : y + z - x ∈ s
  · rw [if_pos (h2.2 h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (h2.1 h')), if_neg h]
lemma card_le_quadCount (e : G →+ H) (he : Function.Injective e) (A : Finset H) (s : Finset G)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, e x ∈ A ∧ e (y + z - x) ∈ A) :
    s.card ^ 3 ≤ quadCount A := by
  unfold quadCount
  have hinj : Set.InjOn (fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)) ↑(s ×ˢ s ×ˢ s) := by
    intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he h.1) (Prod.ext (he h.2.1) (he h.2.2))
  calc s.card ^ 3 = (s ×ˢ s ×ˢ s).card := by simp [Finset.card_product]; ring
    _ = ((s ×ˢ s ×ˢ s).image fun t : G × G × G => (e t.1, e t.2.1, e t.2.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_image, Finset.mem_product] at hp
        obtain ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩ := hp
        simp only [Finset.mem_filter, Finset.mem_product]
        have h1 := hs x hx y hy z hz
        have h2 := hs y hy x hx x hx
        have h3 := hs z hz x hx x hx
        have e1 : e y + e z - e x = e (y + z - x) := by simp [map_sub, map_add]
        refine ⟨⟨h1.1, h2.1, h3.1⟩, ?_⟩
        rw [e1]; exact h1.2
end Transport
section Parseval
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def repR (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (s : ι → ℤ) : ℝ :=
  ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2
lemma FT_sumset (M : ℕ) (B : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (ξ : ι → ℕ) :
    FT M (sumset B) (repR B g) 1 ξ = FT M B g 1 ξ ^ 2 := by
  unfold FT repR sumset
  simp only [Int.cast_one, one_mul]
  have h : ∀ s, ((∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s), g p.1 * g p.2 : ℝ) : ℂ) *
      eC (ph M ξ s) = ∑ p ∈ (B ×ˢ B).filter (fun p => p.1 + p.2 = s),
        ((g p.1 : ℂ) * eC (ph M ξ p.1)) * ((g p.2 : ℂ) * eC (ph M ξ p.2)) := by
    intro s; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_filter.1 hp).2, ph_add, eC_add]; ring
  simp_rw [h]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun p : (ι → ℤ) × (ι → ℤ) => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp), sq, Finset.sum_mul_sum, Finset.sum_product]
lemma sepMul_of_bound (M : ℕ) (R : ℤ) (A : Finset (ι → ℤ)) (hA : ∀ x ∈ A, ∀ i, |x i| ≤ R)
    (hM : 2 * R < M) : SepMul M 1 A := by
  intro x hx x' hx' hd
  funext i
  have h1 := abs_le.1 (hA x hx i)
  have h2 := abs_le.1 (hA x' hx' i)
  have hdi := hd i
  simp only [Pi.smul_apply, one_smul, Pi.sub_apply] at hdi
  have := Int.eq_zero_of_abs_lt_dvd hdi (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith
lemma mem_sumset_bound (B : Finset (ι → ℤ)) (R : ℤ) (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) :
    ∀ s ∈ sumset B, ∀ i, |s i| ≤ 2 * R := by
  intro s hs i
  unfold sumset at hs
  simp only [Finset.mem_image, Finset.mem_product] at hs
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hs
  have h1 := abs_le.1 (hB x hx i)
  have h2 := abs_le.1 (hB y hy i)
  simp only [Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem quadSum_re_le_sup (M : ℕ) (hM : 0 < M) (R : ℤ) (hR : 0 ≤ R) (B : Finset (ι → ℤ))
    (hB : ∀ x ∈ B, ∀ i, |x i| ≤ R) (hMR : 4 * R < M) (g : (ι → ℤ) → ℝ) (E : ℝ)
    (hE : ∀ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ≤ E) :
    (quadSum B (fun v => (g v : ℂ))).re ≤ E ^ 2 * ∑ x ∈ B, g x ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have h1 : (quadSum B (fun v => (g v : ℂ))).re = ∑ s ∈ sumset B, repR B g s ^ 2 := by
    rw [quadSum_re_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : repf B (fun v => (g v : ℂ)) s = ((repR B g s : ℝ) : ℂ) := by
      unfold repf repR; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsepS : SepMul M 1 (sumset B) :=
    sepMul_of_bound M (2 * R) _ (mem_sumset_bound B R hB) (by linarith)
  have hsepB : SepMul M 1 B := sepMul_of_bound M R B hB (by linarith)
  have hP1 := parseval M hM (sumset B) (repR B g) 1 hsepS
  have hP2 := parseval M hM B g 1 hsepB
  simp_rw [FT_sumset] at hP1
  have h4 : ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ ^ 2‖ ^ 2 ≤
      E ^ 2 * ∑ ξ ∈ grid ι M, ‖FT M B g 1 ξ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [norm_pow]
    have hn := norm_nonneg (FT M B g 1 ξ)
    have hE' : ‖FT M B g 1 ξ‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hn (hE ξ hξ) 2
    calc (‖FT M B g 1 ξ‖ ^ 2) ^ 2 = ‖FT M B g 1 ξ‖ ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := sq _
      _ ≤ E ^ 2 * ‖FT M B g 1 ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hE' (by positivity)
  rw [hP1, hP2] at h4
  rw [h1]
  refine le_of_mul_le_mul_left ?_ hMpos
  have e : E ^ 2 * ((M : ℝ) ^ Fintype.card ι * ∑ x ∈ B, g x ^ 2) =
      (M : ℝ) ^ Fintype.card ι * (E ^ 2 * ∑ x ∈ B, g x ^ 2) := by ring
  rw [← e]; exact h4
end Parseval
section Cube
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def ptHom {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : (ι → ℤ) →+ 𝓞 K :=
  (a.subtype.toAddMonoidHom).comp β.equivFun.symm.toLinearMap.toAddMonoidHom
lemma ptHom_apply {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : ptHom β v = pt β v := rfl
lemma ptHom_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (ptHom β) := by
  intro v w h
  have h' : (β.equivFun.symm v : a) = β.equivFun.symm w := Subtype.ext h
  exact β.equivFun.symm.injective h'
lemma pt_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : pt β v ∈ a :=
  (β.equivFun.symm v).2
lemma repr_pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    β.repr ⟨pt β v, pt_mem β v⟩ i = v i := by
  have h1 : (⟨pt β v, pt_mem β v⟩ : a) = β.equivFun.symm v := rfl
  rw [h1]
  have := congrFun (β.equivFun.apply_symm_apply v) i
  rwa [Basis.equivFun_apply] at this
noncomputable def boxZ (N : ℝ) : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (-⌊N⌋) ⌊N⌋
lemma mem_boxZ {N : ℝ} {v : ι → ℤ} : v ∈ boxZ N ↔ ∀ i, |v i| ≤ ⌊N⌋ := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
lemma cubeA_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) [DecidableEq (𝓞 K)] :
    cubeA β N = (boxZ N).image (ptHom β) := by
  ext x
  simp only [cubeA, boxZ, Finset.mem_image]
  rfl
open Classical in
noncomputable def gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ))
    (v : ι → ℤ) : ℝ :=
  if (fun i => (v i : ℝ)) ∈ S then lam β v - cram Q β v else 0
lemma kaiDiff_pt (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (v : ι → ℤ) :
    kaiDiff Q β S (pt β v) = ((gR Q β S v : ℝ) : ℂ) := by
  unfold kaiDiff gR
  rw [dif_pos (pt_mem β v)]
  have hrep : (fun i => (β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)) = fun i => (v i : ℝ) := by
    funext i; rw [repr_pt]
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos (by rw [hrep]; exact h), if_pos h]; rfl
  · rw [if_neg (by rw [hrep]; exact h), if_neg h]; simp
lemma FT_gR (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (S : Set (ι → ℝ)) (N : ℝ) (M : ℕ)
    (ξ : ι → ℕ) :
    FT M (boxZ N) (gR Q β S) 1 ξ = ∑ v ∈ boxPts N S 1 0,
      ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot (fun i => (ξ i : ℝ) / M) v) := by
  unfold FT boxPts
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hph : ((1 : ℤ) : ℝ) * ph M ξ v = dot (fun i => (ξ i : ℝ) / M) v := by
    unfold ph dot
    rw [Int.cast_one, one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  unfold gR
  by_cases h : (fun i => (v i : ℝ)) ∈ S
  · rw [if_pos h, if_pos ⟨h, fun i => by simp⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.1)]; simp
lemma card_boxZ_le (N : ℝ) (hN : 0 ≤ N) :
    ((boxZ (ι := ι) N).card : ℝ) ≤ (2 * N + 1) ^ Fintype.card ι := by
  have hk : 0 ≤ ⌊N⌋ := Int.floor_nonneg.2 hN
  unfold boxZ
  rw [card_piFinset_Icc _ hk]
  apply pow_le_pow_left₀ (by positivity)
  have := Int.floor_le N
  linarith
open Classical in
theorem gowersU2_pow_four_mul_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (N : ℝ) (hN : 3 ≤ N)
    (Q : ℝ) (S : Set (ι → ℝ)) (E Mx : ℝ)
    (hE : ∀ θ : ι → ℝ,
      ‖∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot θ v)‖ ≤ E)
    (hMx : ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ Mx) :
    gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 * (N / 3) ^ (3 * Fintype.card ι) ≤
      E ^ 2 * ((2 * N + 1) ^ Fintype.card ι * Mx ^ 2) := by
  set k := ⌊N⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by linarith)
  have hkN : (k : ℝ) ≤ N := Int.floor_le N
  have hkN' : N - 1 < (k : ℝ) := Int.sub_one_lt_floor N
  have hk3 : 3 ≤ k := Int.le_floor.2 (by exact_mod_cast hN)
  have hQS : quadSum (cubeA β N) (kaiDiff Q β S) =
      quadSum (boxZ N) (fun v => ((gR Q β S v : ℝ) : ℂ)) := by
    rw [cubeA_eq, quadSum_image _ (ptHom_injective β)]
    congr 1; funext v; exact kaiDiff_pt Q β S v
  set m := k / 3 with hm
  have hm0 : 0 ≤ m := Int.ediv_nonneg hk0 (by norm_num)
  have h3m : 3 * m ≤ k := by omega
  have hsub : (boxZ (ι := ι) (m : ℝ)).card ^ 3 ≤ quadCount (cubeA β N) := by
    rw [cubeA_eq]
    apply card_le_quadCount _ (ptHom_injective β)
    intro x hx y hy z hz
    rw [mem_boxZ, Int.floor_intCast] at hx hy hz
    refine ⟨Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => (hx i).trans (by omega)),
      Finset.mem_image_of_mem _ (mem_boxZ.2 fun i => ?_)⟩
    have h1 := abs_le.1 (hx i); have h2 := abs_le.1 (hy i); have h3 := abs_le.1 (hz i)
    simp only [Pi.sub_apply, Pi.add_apply]
    exact abs_le.2 ⟨by omega, by omega⟩
  have hcardm : ((boxZ (ι := ι) (m : ℝ)).card : ℝ) = (2 * m + 1) ^ Fintype.card ι := by
    unfold boxZ; rw [Int.floor_intCast]; exact_mod_cast card_piFinset_Icc m hm0
  have hmN : N / 3 ≤ 2 * (m : ℝ) + 1 := by
    have : (k : ℝ) < 3 * m + 3 := by
      have : k < 3 * m + 3 := by omega
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m := by
      have : (1 : ℤ) ≤ m := by omega
      exact_mod_cast this
    linarith
  have hqc : (N / 3) ^ (3 * Fintype.card ι) ≤ (quadCount (cubeA β N) : ℝ) := by
    calc (N / 3) ^ (3 * Fintype.card ι) ≤ (2 * (m : ℝ) + 1) ^ (3 * Fintype.card ι) :=
          pow_le_pow_left₀ (by positivity) hmN _
      _ = ((boxZ (ι := ι) (m : ℝ)).card : ℝ) ^ 3 := by rw [hcardm, ← pow_mul, mul_comm (Fintype.card ι) 3]
      _ ≤ _ := by exact_mod_cast hsub
  have hqpos : (0 : ℝ) < quadCount (cubeA β N) :=
    lt_of_lt_of_le (by positivity) hqc
  have hre0 : 0 ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re := quadSum_re_nonneg _ _
  have hU4 : gowersU2 (cubeA β N) (kaiDiff Q β S) ^ 4 =
      (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) := by
    unfold gowersU2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hre0 hqpos.le)]
    norm_num
  have hMpos : 0 < 4 * k.toNat + 1 := by omega
  have hre : (quadSum (cubeA β N) (kaiDiff Q β S)).re ≤
      E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := by
    rw [hQS]
    refine quadSum_re_le_sup (4 * k.toNat + 1) hMpos k hk0 (boxZ N)
      (fun x hx => mem_boxZ.1 hx) (by push_cast; omega) _ E fun ξ _ => ?_
    rw [FT_gR]; exact hE _
  have hMx0 : 0 ≤ Mx := (abs_nonneg _).trans (hMx 0 (mem_boxZ.2 fun i => by simpa using hk0))
  have hL2 : ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ (2 * N + 1) ^ Fintype.card ι * Mx ^ 2 := by
    calc ∑ x ∈ boxZ N, gR Q β S x ^ 2 ≤ ∑ x ∈ boxZ (ι := ι) N, Mx ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _)
          unfold gR; split_ifs
          · exact hMx v hv
          · simpa using hMx0
      _ = ((boxZ (ι := ι) N).card : ℝ) * Mx ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_boxZ_le N (by linarith)) (by positivity)
  have hE0 : 0 ≤ E ^ 2 := sq_nonneg _
  rw [hU4]
  calc (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        (N / 3) ^ (3 * Fintype.card ι)
      ≤ (quadSum (cubeA β N) (kaiDiff Q β S)).re / quadCount (cubeA β N) *
        quadCount (cubeA β N) :=
        mul_le_mul_of_nonneg_left hqc (div_nonneg hre0 hqpos.le)
    _ = (quadSum (cubeA β N) (kaiDiff Q β S)).re := div_mul_cancel₀ _ hqpos.ne'
    _ ≤ E ^ 2 * ∑ x ∈ boxZ N, gR Q β S x ^ 2 := hre
    _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hE0
end Cube
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.Pointwise ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK; split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_refl _
lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA; split_ifs
  · exact vonMangoldtK_nonneg _
  · exact le_refl _
lemma vonMangoldtA_le_log {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold vonMangoldtA
  split_ifs with h
  · have hJ : Ideal.span {x} = a * h.choose := h.choose_spec
    unfold vonMangoldtK
    split_ifs with h'
    · obtain ⟨_, hp0, m, hm, hJm⟩ := h'.choose_spec
      have hn0 : Ideal.absNorm h'.choose ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have ha0 : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      have hle : Ideal.absNorm h'.choose ≤ Ideal.absNorm (Ideal.span {x}) := by
        have e1 := congrArg Ideal.absNorm hJ
        have e2 := congrArg Ideal.absNorm hJm
        rw [map_mul] at e1
        rw [map_pow] at e2
        rw [e1, e2]
        calc Ideal.absNorm h'.choose ≤ Ideal.absNorm h'.choose ^ m :=
              Nat.le_self_pow (by omega) _
          _ ≤ Ideal.absNorm a * Ideal.absNorm h'.choose ^ m :=
              Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hle)
    · exact Real.log_natCast_nonneg _
  · exact Real.log_natCast_nonneg _
lemma place_le_canNorm' (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding
lemma absNorm_span_le' (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm' w _).trans hx) _
lemma canNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (CK : ℝ)
    (hβ : NormLengthCompatible CK β) (hCK : 1 < CK) (N : ℝ) (hN : 0 ≤ N) (v : ι → ℤ)
    (hv : v ∈ boxZ N) :
    canNorm ((pt β v : 𝓞 K) : K) ≤
      CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) * N := by
  have h := (hβ ⟨pt β v, pt_mem β v⟩).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold basisSupNorm
  have hb : ∀ i, |(β.repr ⟨pt β v, pt_mem β v⟩ i : ℝ)| ≤ N := by
    intro i
    rw [repr_pt]
    have := mem_boxZ.1 hv i
    have h2 : (|v i| : ℝ) ≤ ⌊N⌋ := by exact_mod_cast this
    rw [← Int.cast_abs] at h2 ⊢
    exact h2.trans (Int.floor_le N)
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]; exact hN
  · exact ciSup_le hb
theorem pointwise_bound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (CK : ℝ)
    (hCK : 1 < CK) (hβ : NormLengthCompatible CK β) :
    ∃ CM D : ℝ, 0 ≤ CM ∧ 1 ≤ D ∧ ∀ N : ℝ, Real.exp 1 ≤ N → ∀ Q : ℝ,
      Q < Real.exp (Real.log N ^ ((1 : ℝ) / 3)) →
      ∀ v ∈ boxZ N, |lam β v - cram Q β v| ≤ CM * Real.log N ^ D := by
  set nK := finrank ℚ K with hnK
  set b := RingOfIntegers.basis K
  have hn : 1 ≤ Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [← finrank_eq_card b]; exact Module.finrank_pos
  set n' := Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K))
  set c1 := CK * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) with hc1
  have ha1 : (1 : ℝ) ≤ Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hc1 : 1 ≤ c1 := by
    have : (1 : ℝ) ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / nK) :=
      Real.one_le_rpow ha1 (by positivity)
    nlinarith
  set W := (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n')) *
    Real.exp (n' * (8 * (1 + Real.log 3))) with hW
  have hres := dedekindZeta_residue_pos K
  have hW0 : 0 ≤ W := by positivity
  set D : ℝ := 8 * n' + 1
  refine ⟨nK * (Real.log c1 + 1) + W, D, by
    have := Real.log_nonneg hc1; positivity, by have : (0 : ℝ) ≤ 8 * n' := by positivity
                                                linarith, ?_⟩
  intro N hN Q hQ v hv
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hℓD : ℓ ≤ ℓ ^ D := by
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by
      have : (0 : ℝ) ≤ 8 * n' := by positivity
      linarith)
  have hlam0 : 0 ≤ lam β v := vonMangoldtA_nonneg _ _
  have hlam : lam β v ≤ nK * (Real.log c1 + 1) * ℓ := by
    have hR : canNorm ((pt β v : 𝓞 K) : K) ≤ c1 * N :=
      canNorm_pt_le β CK hβ hCK N (by linarith) v hv
    have hA := absNorm_span_le' (pt β v) (c1 * N) hR
    have hpos : 0 < c1 * N := by positivity
    have h1 : lam β v ≤ Real.log ((c1 * N) ^ nK) := by
      refine (vonMangoldtA_le_log ha (pt β v)).trans ?_
      rcases (Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {pt β v}))) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (one_le_pow₀ (by nlinarith))
      · exact Real.log_le_log (by exact_mod_cast h0) hA
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
    have hc0 := Real.log_nonneg hc1
    have : Real.log c1 + ℓ ≤ (Real.log c1 + 1) * ℓ := by nlinarith
    calc lam β v ≤ nK * (Real.log c1 + ℓ) := h1
      _ ≤ nK * ((Real.log c1 + 1) * ℓ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hcr0 : 0 ≤ cram Q β v := cramerA_nonneg _ _ _
  set K₀ := ⌈2 * ℓ⌉₊
  have hK₀ : (2 * ℓ : ℝ) ≤ K₀ := Nat.le_ceil _
  have hQK : Q ≤ 2 ^ K₀ := by
    have h1 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ := by
      conv_rhs => rw [← Real.rpow_one ℓ]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
    have h2 : Real.exp ℓ ≤ (2 : ℝ) ^ K₀ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.2
      have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at this ⊢; linarith
      nlinarith
    exact hQ.le.trans ((Real.exp_le_exp.2 h1).trans h2)
  have hcr := cramerA_le b hn K₀ Q hQK a (pt β v)
  have hK₀pos : (0 : ℝ) < K₀ := by linarith
  have hlogK : Real.log K₀ ≤ Real.log 3 + Real.log ℓ := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log hK₀pos
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ by linarith)
    linarith
  have hexp : Real.exp (n' * (8 * (1 + Real.log K₀))) ≤
      Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ n' := by positivity
    nlinarith
  have hcram : cram Q β v ≤ W * ℓ ^ D := by
    have hle : ℓ ^ (8 * (n' : ℝ)) ≤ ℓ ^ D :=
      Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    calc cram Q β v ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          Real.exp (n' * (8 * (1 + Real.log K₀)))) := hcr
      _ ≤ (dedekindZeta_residue K)⁻¹ * (((2 * n' : ℝ) ^ n') ^ (2 * n') *
          (Real.exp (n' * (8 * (1 + Real.log 3))) * ℓ ^ (8 * (n' : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
              (inv_nonneg.2 hres.le)
      _ = W * ℓ ^ (8 * (n' : ℝ)) := by rw [hW]; ring
      _ ≤ W * ℓ ^ D := mul_le_mul_of_nonneg_left hle hW0
  have hlamD : lam β v ≤ nK * (Real.log c1 + 1) * ℓ ^ D := by
    refine hlam.trans (mul_le_mul_of_nonneg_left hℓD ?_)
    have := Real.log_nonneg hc1; positivity
  have habs : |lam β v - cram Q β v| ≤ lam β v + cram Q β v :=
    abs_le.2 ⟨by linarith, by linarith⟩
  calc |lam β v - cram Q β v| ≤ lam β v + cram Q β v := habs
    _ ≤ nK * (Real.log c1 + 1) * ℓ ^ D + W * ℓ ^ D := add_le_add hlamD hcram
    _ = _ := by ring
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MajorArc ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def dR (θ x : ι → ℝ) : ℝ := ∑ i, θ i * x i
lemma norm_eC_sub_le (a b : ℝ) : ‖eC a - eC b‖ ≤ 2 * Real.pi * |a - b| := by
  have h0 : eC a = eC b * eC (a - b) := by rw [← eC_add]; congr 1; ring
  have h1 : eC a - eC b = eC b * (eC (a - b) - 1) := by rw [h0]; ring
  rw [h1, norm_mul, norm_eC, one_mul]
  have h2 : eC (a - b) = Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [h2]
  calc _ ≤ ‖(2 * Real.pi * (a - b) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
lemma eC_dot_congr (q : ℕ) (hq : 1 ≤ q) (r v c : ι → ℤ) (h : ∀ i, (q : ℤ) ∣ v i - c i) :
    eC (dot (fun i => (r i : ℝ) / q) v) = eC (dot (fun i => (r i : ℝ) / q) c) := by
  choose m hm using h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : dot (fun i => (r i : ℝ) / q) v =
      dot (fun i => (r i : ℝ) / q) c + ((∑ i, r i * m i : ℤ) : ℝ) := by
    unfold dot; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (v i : ℝ) = c i + q * m i := by
      have : v i = c i + q * m i := by linarith [hm i]
      exact_mod_cast this
    rw [hv]; field_simp
  rw [e, eC_add, eC_int, mul_one]
lemma emod_eq_iff_dvd (v c : ℤ) (q : ℕ) (hc0 : 0 ≤ c) (hcq : c < q) :
    v % (q : ℤ) = c ↔ (q : ℤ) ∣ v - c := by
  constructor
  · intro h
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, Int.emod_eq_of_lt hc0 hcq, sub_self,
      Int.zero_emod]
  · rintro ⟨t, ht⟩
    have : v = c + (q : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hc0 hcq]
noncomputable def blk (k : ℤ) (h : ℕ) (b : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, ⌊(x i + k) / h⌋ = b i}
lemma convex_blk (k : ℤ) (h : ℕ) (b : ι → ℤ) : Convex ℝ (blk k h b) := by
  intro x hx y hy s t hs ht hst i
  have hxi := Int.floor_eq_iff.1 (hx i)
  have hyi := Int.floor_eq_iff.1 (hy i)
  show ⌊((s • x + t • y) i + k) / h⌋ = b i
  rw [Int.floor_eq_iff]
  have e : ((s • x + t • y) i + k) / h = s * ((x i + k) / h) + t * ((y i + k) / h) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : s * x i + t * y i + (k : ℝ) = s * (x i + k) + t * (y i + k) := by
      have : (k : ℝ) = (s + t) * k := by rw [hst, one_mul]
      nth_rewrite 1 [this]; ring
    rw [this, add_div, mul_div_assoc, mul_div_assoc]
  rw [e]
  have hb : (b i : ℝ) = s * b i + t * b i := by rw [← add_mul, hst, one_mul]
  have hb1 : (b i : ℝ) + 1 = s * (b i + 1) + t * (b i + 1) := by rw [← add_mul, hst, one_mul]
  constructor
  · have := mul_le_mul_of_nonneg_left hxi.1 hs
    have := mul_le_mul_of_nonneg_left hyi.1 ht
    linarith
  · rcases hs.lt_or_eq with hs' | hs'
    · have := mul_lt_mul_of_pos_left hxi.2 hs'
      have := mul_le_mul_of_nonneg_left hyi.2.le ht
      linarith
    · have ht' : 0 < t := by rw [← hs'] at hst; linarith
      have := mul_lt_mul_of_pos_left hyi.2 ht'
      have := mul_le_mul_of_nonneg_left hxi.2.le hs
      linarith
lemma card_Icc_zero (m : ℤ) (hm : 0 ≤ m) : ((Finset.Icc (0 : ℤ) m).card : ℝ) = m + 1 := by
  rw [Int.card_Icc, sub_zero]
  have h2 : (((m + 1).toNat : ℕ) : ℝ) = ((m + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m + 1 by omega)
  rw [h2]; push_cast; ring
theorem majorArc_sum_le (N : ℝ) (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (f : (ι → ℤ) → ℝ) (q : ℕ) (hq : 1 ≤ q) (r : ι → ℤ)
    (θ : ι → ℝ) (η : ℝ) (hθ : ∀ i, |θ i - r i / q| ≤ η) (h : ℕ) (hh : 1 ≤ h) (E : ℝ)
    (hE : ∀ S' : Set (ι → ℝ), Convex ℝ S' → S' ⊆ {v | ∀ i, |v i| ≤ N} → ∀ c : ι → ℤ,
      |∑ v ∈ boxPts N S' q c, f v| ≤ E) :
    ‖∑ v ∈ boxPts N S 1 0, (f v : ℂ) * eC (dot θ v)‖ ≤
      (q : ℝ) ^ Fintype.card ι * (2 * N / h + 1) ^ Fintype.card ι * E +
        2 * Real.pi * (Fintype.card ι * η * h) * ∑ v ∈ boxPts N S 1 0, |f v| := by
  classical
  set k := ⌊N⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 hN
  have hkN : (k : ℝ) ≤ N := Int.floor_le N
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  set P := boxPts N S 1 0 with hP
  set θ₀ : ι → ℝ := fun i => (r i : ℝ) / q with hθ₀
  set β' : ι → ℝ := fun i => θ i - θ₀ i with hβ'
  let bl : (ι → ℤ) → (ι → ℤ) := fun v i => ⌊((v i : ℝ) + k) / h⌋
  let cl : (ι → ℤ) → (ι → ℤ) := fun v i => v i % (q : ℤ)
  let tt : (ι → ℤ) → (ι → ℝ) := fun v i => (bl v i : ℝ) * h - k
  have hPbox : ∀ v ∈ P, ∀ i, -k ≤ v i ∧ v i ≤ k := by
    intro v hv i
    have := (Finset.mem_filter.1 hv).1
    rw [Fintype.mem_piFinset] at this
    exact Finset.mem_Icc.1 (this i)
  have hsplit : ∀ v, eC (dot θ v) = eC (dot θ₀ v) * eC (dot β' v) := by
    intro v; rw [← eC_add]; congr 1
    unfold dot; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hβ']; ring
  have hdisp : ∀ v, ∀ i, 0 ≤ (v i : ℝ) - tt v i ∧ (v i : ℝ) - tt v i ≤ h := by
    intro v i
    have h1 := Int.floor_le (((v i : ℝ) + k) / h)
    have h2 := Int.lt_floor_add_one (((v i : ℝ) + k) / h)
    have h1' : (bl v i : ℝ) * h ≤ (v i : ℝ) + k := by
      have := mul_le_mul_of_nonneg_right h1 hhR.le
      rwa [div_mul_cancel₀ _ hhR.ne'] at this
    have h2' : (v i : ℝ) + k < ((bl v i : ℝ) + 1) * h := by
      have := mul_lt_mul_of_pos_right h2 hhR
      rwa [div_mul_cancel₀ _ hhR.ne'] at this
    simp only [tt]
    constructor <;> nlinarith
  have hphase : ∀ v, |dot β' v - dR β' (tt v)| ≤ Fintype.card ι * η * h := by
    intro v
    have e : dot β' v - dR β' (tt v) = ∑ i, β' i * ((v i : ℝ) - tt v i) := by
      unfold dot dR; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [e]
    calc |∑ i, β' i * ((v i : ℝ) - tt v i)| ≤ ∑ i, |β' i * ((v i : ℝ) - tt v i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, η * h := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hb : |β' i| ≤ η := hθ i
          have hd : |(v i : ℝ) - tt v i| ≤ h := by
            rw [abs_of_nonneg (hdisp v i).1]; exact (hdisp v i).2
          exact mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  set F : (ι → ℤ) → ℂ := fun v => (f v : ℂ) * eC (dot θ₀ v) * eC (dR β' (tt v)) with hF
  have hdecomp : ∑ v ∈ P, (f v : ℂ) * eC (dot θ v) = ∑ v ∈ P, F v +
      ∑ v ∈ P, (f v : ℂ) * eC (dot θ₀ v) * (eC (dot β' v) - eC (dR β' (tt v))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsplit]; simp only [hF]; ring
  have herr : ‖∑ v ∈ P, (f v : ℂ) * eC (dot θ₀ v) * (eC (dot β' v) - eC (dR β' (tt v)))‖ ≤
      2 * Real.pi * (Fintype.card ι * η * h) * ∑ v ∈ P, |f v| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [norm_mul, norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |f v| * ‖eC (dot β' v) - eC (dR β' (tt v))‖
        ≤ |f v| * (2 * Real.pi * (Fintype.card ι * η * h)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (norm_eC_sub_le _ _).trans
            (mul_le_mul_of_nonneg_left (hphase v) (by positivity))
      _ = _ := by ring
  set Tc : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) q
  set Tb : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Finset.Icc (0 : ℤ) ⌊(2 * k : ℝ) / h⌋
  have hmaps : ∀ v ∈ P, (cl v, bl v) ∈ Tc ×ˢ Tb := by
    intro v hv
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hqZ.ne', Int.emod_lt_of_pos _ hqZ⟩,
      fun i => Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · have := (hPbox v hv i).1
      have : (0 : ℝ) ≤ (v i : ℝ) + k := by
        have : (0 : ℤ) ≤ v i + k := by omega
        exact_mod_cast this
      exact Int.floor_nonneg.2 (div_nonneg this hhR.le)
    · have := (hPbox v hv i).2
      have : (v i : ℝ) + k ≤ 2 * k := by
        have : v i + k ≤ 2 * k := by omega
        exact_mod_cast this
      exact Int.floor_le_floor (div_le_div_of_nonneg_right this hhR.le)
  have hfib : ∀ p ∈ Tc ×ˢ Tb, P.filter (fun v => (cl v, bl v) = p) =
      boxPts N (S ∩ blk k h p.2) q p.1 := by
    intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    ext v
    simp only [hP, boxPts, Finset.mem_filter, Set.mem_inter_iff, blk, Set.mem_setOf_eq,
      Prod.ext_iff]
    have hcl : cl v = p.1 ↔ ∀ i, (q : ℤ) ∣ v i - p.1 i := by
      rw [funext_iff]
      refine forall_congr' fun i => ?_
      have := Finset.mem_Ico.1 (hp.1 i)
      exact emod_eq_iff_dvd (v i) (p.1 i) q this.1 this.2
    have hbl : bl v = p.2 ↔ ∀ i, ⌊((v i : ℝ) + k) / h⌋ = p.2 i := funext_iff
    rw [hcl, hbl]
    constructor
    · rintro ⟨⟨hb, hS', _⟩, hc, hb'⟩; exact ⟨hb, ⟨hS', hb'⟩, hc⟩
    · rintro ⟨hb, ⟨hS', hb'⟩, hc⟩; exact ⟨⟨hb, hS', fun i => by simp⟩, hc, hb'⟩
  have hmain : ‖∑ v ∈ P, F v‖ ≤ ((Tc ×ˢ Tb).card : ℝ) * E := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hfac : ∑ v ∈ P with (cl v, bl v) = p, F v =
        eC (dot θ₀ p.1) * eC (dR β' (fun i => (p.2 i : ℝ) * h - k)) *
          ((∑ v ∈ P with (cl v, bl v) = p, f v : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_filter.1 hv).2
      have hc : cl v = p.1 := by rw [← hv']
      have hb : bl v = p.2 := by rw [← hv']
      have hcls : eC (dot θ₀ v) = eC (dot θ₀ p.1) := by
        apply eC_dot_congr q hq r v p.1
        intro i
        have hp1 := (Finset.mem_product.1 hp).1
        rw [Fintype.mem_piFinset] at hp1
        have := Finset.mem_Ico.1 (hp1 i)
        exact (emod_eq_iff_dvd (v i) (p.1 i) q this.1 this.2).1 (congrFun hc i)
      have htt : tt v = fun i => (p.2 i : ℝ) * h - k := by
        funext i; simp only [tt]; rw [show bl v i = p.2 i from congrFun hb i]
      simp only [hF]
      rw [hcls, htt]; ring
    rw [hfac, norm_mul, norm_mul, norm_eC, norm_eC, one_mul, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hfib p hp]
    exact hE _ (hS.inter (convex_blk k h p.2)) (Set.inter_subset_left.trans hSN) p.1
  have hcard : ((Tc ×ˢ Tb).card : ℝ) ≤
      (q : ℝ) ^ Fintype.card ι * (2 * N / h + 1) ^ Fintype.card ι := by
    rw [Finset.card_product, Nat.cast_mul]
    have hm0 : 0 ≤ ⌊(2 * k : ℝ) / h⌋ := Int.floor_nonneg.2 (by positivity)
    have h1 : (Tc.card : ℝ) = (q : ℝ) ^ Fintype.card ι := by
      simp only [Tc, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast,
        Finset.prod_const, Finset.card_univ]
      push_cast; ring
    have h2 : (Tb.card : ℝ) = ((⌊(2 * k : ℝ) / h⌋ : ℝ) + 1) ^ Fintype.card ι := by
      simp only [Tb, Fintype.card_piFinset]
      push_cast
      rw [Finset.prod_congr rfl fun _ _ => card_Icc_zero _ hm0, Finset.prod_const,
        Finset.card_univ]
    rw [h1, h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have := Int.floor_le ((2 * k : ℝ) / h)
    have : (2 * k : ℝ) / h ≤ 2 * N / h := div_le_div_of_nonneg_right (by linarith) hhR.le
    linarith
  have hE0 : 0 ≤ E := by
    have := hE S hS hSN 0; exact (abs_nonneg _).trans this
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ herr)
  exact hmain.trans (mul_le_mul_of_nonneg_right hcard hE0)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.Assembly ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
lemma eventually_log_rpow_le (G : ℝ) : ∃ N₀ : ℝ, ∀ N ≥ N₀, Real.log N ^ G ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop G one_pos).bound one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_gt_atTop (1 : ℝ)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact (le_abs_self _).trans (h1.trans (abs_of_pos (by linarith)).le)
lemma majorArc_mono {ι : Type*} {L L' N : ℝ} {θ : ι → ℝ} (hL : L ≤ L') (hN : 0 ≤ N)
    (h : MajorArc L N θ) : MajorArc L' N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  exact ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans (div_le_div_of_nonneg_right hL hN)⟩
theorem kaiCor92U2_of_arcs (hP : BoxPNTError) (hC : CramerBoxCount)
    (hM : MinorArcPrimeBound) (hCM : CramerMinorArc) : KaiCor92U2 := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  classical
  obtain ⟨CM, D, hCM0, hD1, hpt⟩ := pointwise_bound ha β CK hCK hβ
  set n := Fintype.card ι with hn
  set A' : ℝ := 2 * A + D with hA'
  have hA'1 : 1 < A' := by linarith
  obtain ⟨B₁, C₁, N₁, hB₁, h1⟩ := hM K CK hCK a ha β hβ A' hA'1
  obtain ⟨B₂, C₂, N₂, hB₂, h2⟩ := hCM K CK hCK a ha β hβ A' hA'1
  set B := max B₁ B₂ with hBdef
  have hB : 0 < B := lt_max_of_lt_left hB₁
  set G : ℝ := B + D + A' with hG
  set A₃ : ℝ := B * n + G * n + A' with hA₃
  have hA₃1 : 1 < A₃ := by
    have : 0 ≤ B * n := by positivity
    have : 0 ≤ G * n := by
      have : 0 ≤ G := by rw [hG]; linarith
      positivity
    linarith
  obtain ⟨C₃, N₃, h3⟩ := hP K CK hCK a ha β hβ A₃ B hA₃1 hB
  obtain ⟨C₄, N₄, h4⟩ := hC K CK hCK a ha β hβ A₃ B hA₃1 hB
  obtain ⟨N₅, h5⟩ := eventually_log_rpow_le G
  set CE : ℝ := |C₁| + |C₂| + 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM with hCE
  set KK : ℝ := CE ^ 2 * (3 ^ n * 3 ^ (3 * n) * CM ^ 2) with hKK
  refine ⟨KK ^ ((1 : ℝ) / 4), max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ (max (Real.exp 1) 3)),
    ?_⟩
  intro N hN Q hQ1 hQ2 S hS hSN
  have hN1 : N₁ ≤ N := le_trans (by simp) hN
  have hN2 : N₂ ≤ N := le_trans (by simp) hN
  have hN3' : N₃ ≤ N := le_trans (by simp) hN
  have hN4 : N₄ ≤ N := le_trans (by simp) hN
  have hN5 : N₅ ≤ N := le_trans (by simp) hN
  have hNe : Real.exp 1 ≤ N := le_trans (by simp) hN
  have hN3 : 3 ≤ N := le_trans (by simp) hN
  have hN0 : 0 ≤ N := by linarith
  set ℓ := Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  have hX0 : 0 ≤ (N : ℝ) ^ n * ℓ ^ (-A') := by positivity
  have hCE0 : 0 ≤ 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM := by positivity
  have hE : ∀ θ : ι → ℝ, ‖∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) *
      eC (dot θ v)‖ ≤ CE * N ^ n * ℓ ^ (-A') := by
    intro θ
    by_cases hmaj : MajorArc (ℓ ^ B) N θ
    · -- major arc
      obtain ⟨q, hq1, hqL, r, hr⟩ := hmaj
      have hGpos : 0 < ℓ ^ G := Real.rpow_pos_of_pos hℓ0 G
      have hNG : 1 ≤ N / ℓ ^ G := by rw [le_div_iff₀ hGpos]; linarith [h5 N hN5]
      set h := ⌈N / ℓ ^ G⌉₊ with hhdef
      have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.2 (by
        rw [hhdef, Ne, Nat.ceil_eq_zero, not_le]; linarith)
      have hhge : N / ℓ ^ G ≤ h := Nat.le_ceil _
      have hhle : (h : ℝ) ≤ 2 * (N / ℓ ^ G) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ N / ℓ ^ G by positivity)
        linarith
      set E₀ : ℝ := C₃ * N ^ n * ℓ ^ (-A₃) + C₄ * N ^ n * ℓ ^ (-A₃) with hE₀
      have hEcl : ∀ S' : Set (ι → ℝ), Convex ℝ S' → S' ⊆ {v | ∀ i, |v i| ≤ N} →
          ∀ c : ι → ℤ, |∑ v ∈ boxPts N S' q c, (lam β v - cram Q β v)| ≤ E₀ := by
        intro S' hS' hS'N c
        have ha3 := abs_le.1 (h3 N hN3' Q hQ1 hQ2 S' hS' hS'N q hq1 hqL c)
        have ha4 := abs_le.1 (h4 N hN4 Q hQ1 hQ2 S' hS' hS'N q hq1 hqL c)
        rw [Finset.sum_sub_distrib]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hE₀0 : 0 ≤ E₀ := (abs_nonneg _).trans (hEcl S hS hSN 0)
      refine (majorArc_sum_le N hN0 S hS hSN (fun v => lam β v - cram Q β v) q hq1 r θ
        (ℓ ^ B / N) hr h hh1 E₀ hEcl).trans ?_
      have hq' : (q : ℝ) ^ n ≤ ℓ ^ (B * n) := by
        calc (q : ℝ) ^ n ≤ (ℓ ^ B) ^ n := pow_le_pow_left₀ (by positivity) hqL n
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
      have hblk : (2 * N / h + 1) ^ n ≤ 3 ^ n * ℓ ^ (G * n) := by
        have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
        have h2N : 2 * N / h ≤ 2 * ℓ ^ G := by
          calc 2 * N / h ≤ 2 * N / (N / ℓ ^ G) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hhge
            _ = 2 * ℓ ^ G := by field_simp
        have hG1 : 1 ≤ ℓ ^ G := Real.one_le_rpow hℓ1 (by
          rw [hG]; linarith)
        calc (2 * N / h + 1) ^ n ≤ (3 * ℓ ^ G) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith) n
          _ = _ := by rw [mul_pow, ← Real.rpow_natCast (ℓ ^ G), ← Real.rpow_mul hℓ0.le]
      have hpow1 : ℓ ^ (B * n) * ℓ ^ (G * n) * ℓ ^ (-A₃) = ℓ ^ (-A') := by
        rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; congr 1; rw [hA₃]; ring
      have hT1 : (q : ℝ) ^ n * (2 * N / h + 1) ^ n * E₀ ≤
          3 ^ n * (|C₃| + |C₄|) * (N ^ n * ℓ ^ (-A')) := by
        calc (q : ℝ) ^ n * (2 * N / h + 1) ^ n * E₀
            ≤ ℓ ^ (B * n) * (3 ^ n * ℓ ^ (G * n)) * E₀ := by
              apply mul_le_mul_of_nonneg_right _ hE₀0
              exact mul_le_mul hq' hblk (by positivity) (by positivity)
          _ = 3 ^ n * (C₃ + C₄) * (N ^ n * (ℓ ^ (B * n) * ℓ ^ (G * n) * ℓ ^ (-A₃))) := by
              rw [hE₀]; ring
          _ = 3 ^ n * (C₃ + C₄) * (N ^ n * ℓ ^ (-A')) := by rw [hpow1]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ hX0
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith [le_abs_self C₃, le_abs_self C₄]
      have hcardP : ((boxPts N S 1 0).card : ℝ) ≤ (3 * N) ^ n := by
        have h1' : ((boxPts N S 1 0).card : ℝ) ≤ ((boxZ (ι := ι) N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        refine h1'.trans ((card_boxZ_le N hN0).trans ?_)
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      have hsumf : ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| ≤
          (3 * N) ^ n * (CM * ℓ ^ D) := by
        calc ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v|
            ≤ ∑ _v ∈ boxPts N S 1 0, CM * ℓ ^ D := by
              refine Finset.sum_le_sum fun v hv => hpt N hNe Q hQ2 v ?_
              exact (Finset.mem_filter.1 hv).1
          _ = ((boxPts N S 1 0).card : ℝ) * (CM * ℓ ^ D) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcardP (by positivity)
      have hηh : ℓ ^ B / N * h ≤ 2 * ℓ ^ (B - G) := by
        have hNpos : 0 < N := by linarith
        calc ℓ ^ B / N * h ≤ ℓ ^ B / N * (2 * (N / ℓ ^ G)) :=
              mul_le_mul_of_nonneg_left hhle (by positivity)
          _ = 2 * (ℓ ^ B / ℓ ^ G) := by field_simp
          _ = 2 * ℓ ^ (B - G) := by rw [Real.rpow_sub hℓ0]
      have hpow2 : ℓ ^ (B - G) * ℓ ^ D = ℓ ^ (-A') := by
        rw [← Real.rpow_add hℓ0]; congr 1; rw [hG]; ring
      have hT2 : 2 * Real.pi * (n * (ℓ ^ B / N) * h) *
          ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| ≤
          4 * Real.pi * n * 3 ^ n * CM * (N ^ n * ℓ ^ (-A')) := by
        calc 2 * Real.pi * (n * (ℓ ^ B / N) * h) *
              ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v|
            = 2 * Real.pi * n * (ℓ ^ B / N * h) *
              ∑ v ∈ boxPts N S 1 0, |lam β v - cram Q β v| := by ring
          _ ≤ 2 * Real.pi * n * (2 * ℓ ^ (B - G)) * ((3 * N) ^ n * (CM * ℓ ^ D)) := by
              apply mul_le_mul _ hsumf (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (by positivity)
              exact mul_le_mul_of_nonneg_left hηh (by positivity)
          _ = 4 * Real.pi * n * 3 ^ n * CM * (N ^ n * (ℓ ^ (B - G) * ℓ ^ D)) := by
              rw [mul_pow]; ring
          _ = _ := by rw [hpow2]
      have hfin : 3 ^ n * (|C₃| + |C₄|) * (N ^ n * ℓ ^ (-A')) +
          4 * Real.pi * n * 3 ^ n * CM * (N ^ n * ℓ ^ (-A')) ≤ CE * N ^ n * ℓ ^ (-A') := by
        have : 3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM ≤ CE := by
          rw [hCE]; linarith [abs_nonneg C₁, abs_nonneg C₂]
        calc _ = (3 ^ n * (|C₃| + |C₄|) + 4 * Real.pi * n * 3 ^ n * CM) *
              (N ^ n * ℓ ^ (-A')) := by ring
          _ ≤ CE * (N ^ n * ℓ ^ (-A')) := mul_le_mul_of_nonneg_right this hX0
          _ = _ := by ring
      exact (add_le_add hT1 hT2).trans hfin
    · -- minor arc
      have hm1 : ¬ MajorArc (ℓ ^ B₁) N θ := fun h => hmaj (majorArc_mono
        (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_left _ _)) hN0 h)
      have hm2 : ¬ MajorArc (ℓ ^ B₂) N θ := fun h => hmaj (majorArc_mono
        (Real.rpow_le_rpow_of_exponent_le hℓ1 (le_max_right _ _)) hN0 h)
      have e1 := h1 N hN1 S hS hSN θ hm1
      have e2 := h2 N hN2 Q hQ1 hQ2 S hS hSN θ hm2
      have hsub : ∑ v ∈ boxPts N S 1 0, ((lam β v - cram Q β v : ℝ) : ℂ) * eC (dot θ v) =
          ∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v) -
            ∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast; ring
      rw [hsub]
      refine (norm_sub_le _ _).trans ?_
      have : C₁ + C₂ ≤ CE := by
        rw [hCE]; linarith [le_abs_self C₁, le_abs_self C₂]
      calc _ ≤ C₁ * N ^ n * ℓ ^ (-A') + C₂ * N ^ n * ℓ ^ (-A') := add_le_add e1 e2
        _ = (C₁ + C₂) * (N ^ n * ℓ ^ (-A')) := by ring
        _ ≤ CE * (N ^ n * ℓ ^ (-A')) := mul_le_mul_of_nonneg_right this hX0
        _ = _ := by ring
  have hU := gowersU2_pow_four_mul_le β N hN3 Q S (CE * N ^ n * ℓ ^ (-A')) (CM * ℓ ^ D) hE
    (fun v hv => hpt N hNe Q hQ2 v hv)
  set U := gowersU2 (cubeA β N) (kaiDiff Q β S) with hUdef
  set u := ℓ ^ (-A') with hu
  set w := ℓ ^ D with hw
  have huw : u * w = ℓ ^ (-2 * A) := by
    rw [hu, hw, ← Real.rpow_add hℓ0]; congr 1; rw [hA']; ring
  have hA2 : (ℓ ^ (-A)) ^ 2 = ℓ ^ (-2 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
  have h33 : (3 : ℝ) ^ (3 * n) * (N / 3) ^ (3 * n) = N ^ (3 * n) := by
    rw [← mul_pow]; congr 1; ring
  have hpos3 : (0 : ℝ) < (N / 3) ^ (3 * n) := by positivity
  have hU4 : U ^ 4 ≤ KK * (u * w) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos3
    calc U ^ 4 * (N / 3) ^ (3 * n)
        ≤ (CE * N ^ n * u) ^ 2 * ((2 * N + 1) ^ n * (CM * w) ^ 2) := hU
      _ ≤ (CE * N ^ n * u) ^ 2 * ((3 * N) ^ n * (CM * w) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = CE ^ 2 * 3 ^ n * CM ^ 2 * (u * w) ^ 2 * N ^ (3 * n) := by
          rw [mul_pow]; ring
      _ = CE ^ 2 * 3 ^ n * CM ^ 2 * (u * w) ^ 2 * ((3 : ℝ) ^ (3 * n) * (N / 3) ^ (3 * n)) := by
          rw [h33]
      _ = KK * (u * w) ^ 2 * (N / 3) ^ (3 * n) := by rw [hKK]; ring
  have hKK0 : 0 ≤ KK := by positivity
  have hU0 : 0 ≤ U := by
    rw [hUdef]; unfold gowersU2
    exact Real.rpow_nonneg (div_nonneg (quadSum_re_nonneg _ _) (Nat.cast_nonneg _)) _
  have hY0 : 0 ≤ KK ^ ((1 : ℝ) / 4) * ℓ ^ (-A) := by positivity
  have hY4 : (KK ^ ((1 : ℝ) / 4) * ℓ ^ (-A)) ^ 4 = KK * (u * w) ^ 2 := by
    have hk : (KK ^ ((1 : ℝ) / 4)) ^ 4 = KK := by
      rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow hKK0 (by norm_num)
    rw [mul_pow, hk, huw, ← hA2]; ring
  rw [← pow_le_pow_iff_left₀ hU0 hY0 (by norm_num : (4 : ℕ) ≠ 0), hY4]
  exact hU4
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerSieve ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 Finset
section Sieve
variable {α β : Type*} [DecidableEq β]
lemma powerset_filter_forall (P : Finset β) (q : β → Prop) [DecidablePred q] :
    P.powerset.filter (fun U => ∀ p ∈ U, q p) = (P.filter q).powerset := by
  ext U
  simp only [mem_filter, mem_powerset, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩
theorem sieve_lower_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L) :
    (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  have h1' : (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) =
      ∑ s ∈ S, w s * ∑ U ∈ P.powerset,
        (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp
  rw [h1', Finset.sum_filter]
  refine sum_le_sum fun s hs => ?_
  have hin : (∑ U ∈ P.powerset,
      (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0)) =
      ∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) := by
    rw [← Finset.sum_filter, powerset_filter_forall]
  have hb : ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
      (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) ≤
      ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_odd (P.filter (fun p => E p s)) L hL
  push_cast [apply_ite] at hb
  rw [hin]
  have hw0 := hw s hs
  by_cases hsift : ∀ p ∈ P, ¬ E p s
  · rw [if_pos hsift]
    have h0 : (P.filter (fun p => E p s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hsift
    rw [if_pos h0] at hb
    nlinarith
  · rw [if_neg hsift]
    have h0 : (P.filter (fun p => E p s)).card ≠ 0 := by
      intro h
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact hsift h
    rw [if_neg h0] at hb
    nlinarith
theorem sum_powerset_neg_prod (P : Finset β) (g : β → ℝ) :
    ∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p = ∏ p ∈ P, (1 - g p) := by
  have : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (-g p + 1) := by
    refine prod_congr rfl fun p _ => ?_
    ring
  rw [this, prod_add]
  refine sum_congr rfl fun U _ => ?_
  rw [prod_const_one, mul_one, prod_neg]
lemma pow_succ_add_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + (k + 1) * x ^ k * y ≤ (x + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 ≤ x ^ k := pow_nonneg hx k
    have hxk1 : 0 ≤ x ^ (k + 1) := pow_nonneg hx _
    have hxy : 0 ≤ x + y := add_nonneg hx hy
    calc x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y
        ≤ (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) := by
          have : 0 ≤ (k + 1 : ℝ) * x ^ k * y * y := by positivity
          have e : (x + y) * (x ^ (k + 1) + (k + 1) * x ^ k * y) =
              x ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * x ^ (k + 1) * y +
                (k + 1) * x ^ k * y * y := by
            push_cast; ring
          linarith
      _ ≤ (x + y) * (x + y) ^ (k + 1) := mul_le_mul_of_nonneg_left ih hxy
      _ = (x + y) ^ (k + 1 + 1) := by ring
noncomputable def esymmP (P : Finset β) (g : β → ℝ) (k : ℕ) : ℝ :=
  ∑ U ∈ P.powerset, if U.card = k then ∏ p ∈ U, g p else 0
lemma esymmP_insert {P : Finset β} {a : β} (ha : a ∉ P) (g : β → ℝ) (k : ℕ) :
    esymmP (insert a P) g (k + 1) = esymmP P g (k + 1) + g a * esymmP P g k := by
  unfold esymmP
  rw [sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have haU : a ∉ U := fun h => ha (mem_powerset.1 hU h)
  rw [card_insert_of_notMem haU, prod_insert haU]
  by_cases h : U.card = k
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]
lemma esymmP_zero (P : Finset β) (g : β → ℝ) : esymmP P g 0 = 1 := by
  unfold esymmP
  rw [sum_eq_single (∅ : Finset β)]
  · simp
  · intro U _ hU
    rw [if_neg (fun h => hU (card_eq_zero.1 h))]
  · intro h
    exact absurd (empty_mem_powerset P) h
lemma esymmP_nonneg (P : Finset β) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    0 ≤ esymmP P g k := by
  unfold esymmP
  refine sum_nonneg fun U hU => ?_
  split_ifs
  · exact prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
  · exact le_rfl
theorem factorial_mul_esymm_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (k : ℕ) :
    (k.factorial : ℝ) * esymmP P g k ≤ (∑ p ∈ P, g p) ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      unfold esymmP
      simp
  | insert a P ha ih =>
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga : 0 ≤ g a := hg a (mem_insert_self a P)
    cases k with
    | zero => simp [esymmP_zero]
    | succ k =>
      rw [esymmP_insert ha, sum_insert ha]
      have hG : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hgP
      have h1 := ih hgP (k + 1)
      have h2 := ih hgP k
      have hb := pow_succ_add_ge (∑ p ∈ P, g p) (g a) hG hga k
      have hfac : ((k + 1).factorial : ℝ) = (k + 1) * (k.factorial : ℝ) := by
        push_cast [Nat.factorial_succ]
        ring
      have he : 0 ≤ esymmP P g k := esymmP_nonneg P g hgP k
      calc ((k + 1).factorial : ℝ) * (esymmP P g (k + 1) + g a * esymmP P g k)
          = ((k + 1).factorial : ℝ) * esymmP P g (k + 1) +
              (k + 1) * g a * ((k.factorial : ℝ) * esymmP P g k) := by
            rw [hfac]; ring
        _ ≤ (∑ p ∈ P, g p) ^ (k + 1) + (k + 1) * g a * (∑ p ∈ P, g p) ^ k := by
            have : 0 ≤ (k + 1 : ℝ) * g a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 this]
        _ ≤ (g a + ∑ p ∈ P, g p) ^ (k + 1) := by
            rw [add_comm (g a)]
            linarith [hb]
theorem tail_le (g : β → ℝ) (P : Finset β) (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ) := by
  have hsplit : (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) =
      ∑ k ∈ Finset.Ioc L P.card, esymmP P g k := by
    unfold esymmP
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hcard : U.card ≤ P.card := card_le_card (mem_powerset.1 hU)
    rw [Finset.sum_ite_eq]
    by_cases h : L < U.card
    · rw [if_pos h, if_pos (mem_Ioc.2 ⟨h, hcard⟩)]
    · rw [if_neg h, if_neg (fun hm => h (mem_Ioc.1 hm).1)]
  rw [hsplit]
  refine sum_le_sum fun k _ => ?_
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hf, mul_comm]
  exact factorial_mul_esymm_le g P hg k
theorem brun_pure_sieve_lower (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Odd L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    X * ∏ p ∈ P, (1 - g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R ≤
      ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s := by
  refine le_trans ?_ (sieve_lower_weighted S w hw P E L hL)
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) ≤
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := neg_abs_le ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum hterm)
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) - R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) -
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) ≤
      ∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0 := by
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : (-1 : ℝ) ^ U.card ≤ 1 := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · exact le_rfl
  nlinarith [mul_le_mul_of_nonneg_left htail hX]
end Sieve
section LocalDensity
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem card_pattern_good (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 ≠ 0 ∧ xy.2 ≠ 0 ∧ xy.1 + 2 * xy.2 ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  have hrow : ∀ x : F,
      (univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0)).card =
        if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hne : (0 : F) ≠ -x / 2 := by
        intro h
        rcases div_eq_zero_iff.mp h.symm with h' | h'
        · exact hx (neg_eq_zero.mp h')
        · exact h2 h'
      have h2x : (2 : F) * (-x / 2) = -x := by field_simp
      have hset : univ.filter (fun y : F => x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0) =
          univ \ {0, -x / 2} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
        constructor
        · rintro ⟨-, hy, hxy⟩
          refine ⟨hy, fun h => hxy ?_⟩
          rw [h, h2x, add_neg_cancel]
        · rintro ⟨hy, hxy⟩
          refine ⟨hx, hy, fun h => hxy ?_⟩
          exact (eq_div_iff h2).mpr (by linear_combination h)
      rw [hset, card_univ_diff, card_pair hne]
  rw [card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : F, (∑ y : F, if x ≠ 0 ∧ y ≠ 0 ∧ x + 2 * y ≠ 0 then 1 else 0) =
      if x = 0 then 0 else Fintype.card F - 2 := by
    intro x
    rw [← hrow x, card_filter]
  simp only [hinner]
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), if_pos rfl, zero_add]
  rw [sum_congr rfl fun x hx => if_neg (ne_of_mem_erase hx), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
theorem card_pattern_bad (h2 : (2 : F) ≠ 0) :
    (univ.filter (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)).card + 2 =
      3 * Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := by
    have : ({0, 1} : Finset F).card = 2 := card_pair zero_ne_one
    rw [← this]
    exact card_le_univ _
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (F × F)))
    (fun xy : F × F => xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0)
  have hgood : (univ.filter (fun xy : F × F =>
      ¬ (xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 + 2 * xy.2 = 0))).card =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
    rw [← card_pattern_good h2]
    congr 1
    ext xy
    simp only [mem_filter, mem_univ, true_and, not_or]
  rw [hgood, card_univ, Fintype.card_prod] at htot
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm] at htot ⊢
  have : (m + 2 - 1) * (m + 2 - 2) = (m + 1) * m := by
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  rw [this] at htot
  nlinarith [htot]
end LocalDensity
section Periodic
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
noncomputable def resBox (m : ℕ) : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) m
noncomputable def alBox (m : ℕ) (l : κ → ℤ) (k : κ → ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (l i) (l i + m * k i)
def PeriodicMod (m : ℕ) (A : (κ → ℤ) → Prop) : Prop :=
  ∀ x y : κ → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)
lemma card_Ico_filter_emod (m : ℕ) (hm : 0 < m) (a : ℤ) (k : ℕ) (v : ℤ) (hv0 : 0 ≤ v)
    (hvm : v < m) : ((Finset.Ico a (a + m * k)).filter (fun t => t % m = v)).card = k := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hset : (Finset.Ico a (a + m * k)).filter (fun t => t % m = v) =
      (Finset.Ico a (a + m * k)).filter (fun t => t ≡ v [ZMOD m]) := by
    refine filter_congr fun t _ => ?_
    rw [Int.ModEq, Int.emod_eq_of_lt hv0 hvm]
  rw [hset]
  have h := Int.Ico_filter_modEq_card (a := a) (b := a + m * k) (hr := hmz) v
  have hmq : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hmz.ne'
  have key : ⌈(((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ)⌉ =
      ⌈((a : ℚ) - v) / ((m : ℤ) : ℚ)⌉ + (k : ℤ) := by
    rw [show (((a + m * k : ℤ) : ℚ) - v) / ((m : ℤ) : ℚ) =
        ((a : ℚ) - v) / ((m : ℤ) : ℚ) + ((k : ℤ) : ℚ) by
      push_cast; field_simp; ring]
    exact Int.ceil_add_intCast _ _
  rw [key, add_sub_cancel_left, max_eq_left (by positivity)] at h
  exact_mod_cast h
theorem card_alBox_filter (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (l : κ → ℤ) (k : κ → ℕ) :
    ((alBox m l k).filter A).card = ((resBox m).filter A).card * ∏ i, k i := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  let f : (κ → ℤ) → (κ → ℤ) := fun x i => x i % m
  have hfx : ∀ x ∈ (alBox m l k).filter A, f x ∈ (resBox m).filter A := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨?_, (hA x (f x) fun i => (Int.mod_modEq (x i) m).symm).1 hx.2⟩
    rw [resBox, Fintype.mem_piFinset]
    intro i
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
  have hfib : ∀ r ∈ (resBox m).filter A,
      (((alBox m l k).filter A).filter (fun x => f x = r)).card = ∏ i, k i := by
    intro r hr
    rw [mem_filter] at hr
    obtain ⟨hrbox, hAr⟩ := hr
    have hr' : ∀ i, 0 ≤ r i ∧ r i < m := by
      intro i
      have := Fintype.mem_piFinset.1 hrbox i
      exact mem_Ico.1 this
    have hset : ((alBox m l k).filter A).filter (fun x => f x = r) =
        Fintype.piFinset fun i =>
          (Finset.Ico (l i) (l i + m * k i)).filter (fun t => t % m = r i) := by
      ext x
      simp only [mem_filter, alBox, Fintype.mem_piFinset, f, funext_iff]
      constructor
      · rintro ⟨⟨hx, -⟩, hxr⟩ i
        exact ⟨hx i, hxr i⟩
      · intro h
        refine ⟨⟨fun i => (h i).1, (hA x r fun i => ?_).2 hAr⟩, fun i => (h i).2⟩
        show x i % m = r i % m
        rw [(h i).2, Int.emod_eq_of_lt (hr' i).1 (hr' i).2]
    rw [hset, Fintype.card_piFinset]
    exact prod_congr rfl fun i _ => card_Ico_filter_emod m hm (l i) (k i) (r i) (hr' i).1 (hr' i).2
  rw [card_eq_sum_card_fiberwise (f := f) (t := (resBox m).filter A)
    (fun x hx => mem_coe.2 (hfx x (mem_coe.1 hx))), sum_congr rfl hfib, sum_const, smul_eq_mul]
theorem card_box_filter_ge (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((resBox m).filter A).card * ∏ i, ((b i - a i) / m).toNat ≤
      ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [alBox, Fintype.mem_piFinset] at hx
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m := Int.ediv_nonneg (by linarith [hab i]) hmz.le
  rw [Int.toNat_of_nonneg hq]
  have := Int.ediv_mul_le (b i - a i) hmz.ne'
  linarith
theorem card_box_filter_le (m : ℕ) (hm : 0 < m) (A : (κ → ℤ) → Prop) [DecidablePred A]
    (hA : PeriodicMod m A) (a b : κ → ℤ) (hab : ∀ i, a i ≤ b i) :
    ((Fintype.piFinset fun i => Finset.Ico (a i) (b i)).filter A).card ≤
      ((resBox m).filter A).card * ∏ i, ((b i - a i) / m + 1).toNat := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  rw [← card_alBox_filter m hm A hA a]
  refine card_le_card (filter_subset_filter _ ?_)
  intro x hx
  rw [Fintype.mem_piFinset] at hx
  rw [alBox, Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := mem_Ico.1 (hx i)
  refine mem_Ico.2 ⟨h1, lt_of_lt_of_le h2 ?_⟩
  have hq : 0 ≤ (b i - a i) / m + 1 :=
    add_nonneg (Int.ediv_nonneg (by linarith [hab i]) hmz.le) zero_le_one
  rw [Int.toNat_of_nonneg hq]
  have := Int.lt_ediv_add_one_mul_self (b i - a i) hmz
  linarith
end Periodic
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerSieveUpper ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 Finset
section SieveUpper
variable {α β : Type*} [DecidableEq β]
theorem bonferroni_even {γ : Type*} (T : Finset γ) (L : ℕ) (hL : Even L) :
    (if T.card = 0 then 1 else 0) ≤
      (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) := by
  rw [sum_powerset_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨s, hs⟩ : ∃ s, T.card = s + 1 := ⟨T.card - 1, by omega⟩
  rw [if_neg (by omega), hs]
  rcases le_or_gt (s + 1) L with hLs | hLs
  · have : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) * (if m ≤ L then (-1 : ℤ) ^ m else 0) =
        ∑ m ∈ range (s + 1 + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      rw [if_pos (by omega)]; ring
    rw [this, Int.alternating_sum_range_choose_of_ne (by omega)]
  · have hsplit : ∑ m ∈ range (s + 1 + 1), ((s + 1).choose m : ℤ) *
        (if m ≤ L then (-1 : ℤ) ^ m else 0) =
          ∑ m ∈ range (L + 1), ((-1) ^ m * ((s + 1).choose m : ℤ)) := by
      have hsub : range (L + 1) ⊆ range (s + 1 + 1) := range_subset_range.2 (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        rw [mem_range] at hm
        rw [if_pos (by omega)]; ring
      · intro m _ hm
        rw [mem_range] at hm
        rw [if_neg (by omega), mul_zero]
    rw [hsplit, Int.alternating_sum_range_choose_eq_choose]
    obtain ⟨j, rfl⟩ := hL
    rw [← two_mul, pow_mul]
    norm_num
theorem sieve_upper_weighted (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Even L) :
    ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s ≤
      ∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0 := by
  have h1' : (∑ U ∈ P.powerset, if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) =
      ∑ s ∈ S, w s * ∑ U ∈ P.powerset,
        (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with hU
    · rw [Finset.sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp
  rw [h1', Finset.sum_filter]
  refine sum_le_sum fun s hs => ?_
  have hin : (∑ U ∈ P.powerset,
      (if (∀ p ∈ U, E p s) then (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) else 0)) =
      ∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℝ) ^ U.card else 0) := by
    rw [← Finset.sum_filter, powerset_filter_forall]
  have hb : ((if (P.filter (fun p => E p s)).card = 0 then 1 else 0 : ℤ) : ℝ) ≤
      ((∑ U ∈ (P.filter (fun p => E p s)).powerset,
        (if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) : ℤ) : ℝ) := by
    exact_mod_cast bonferroni_even (P.filter (fun p => E p s)) L hL
  push_cast [apply_ite] at hb
  rw [hin]
  have hw0 := hw s hs
  by_cases hsift : ∀ p ∈ P, ¬ E p s
  · rw [if_pos hsift]
    have h0 : (P.filter (fun p => E p s)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact hsift
    rw [if_pos h0] at hb
    nlinarith
  · rw [if_neg hsift]
    have h0 : (P.filter (fun p => E p s)).card ≠ 0 := by
      intro h
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact hsift h
    rw [if_neg h0] at hb
    nlinarith
theorem brun_pure_sieve_upper (S : Finset α) (w : α → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (P : Finset β) (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) (hL : Even L)
    (X R : ℝ) (hX : 0 ≤ X) (g : β → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hR : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p| ≤ R) :
    ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), w s ≤
      X * ∏ p ∈ P, (1 - g p) +
        X * (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) +
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
  refine le_trans (sieve_upper_weighted S w hw P E L hL) ?_
  have hterm : ∀ U ∈ P.powerset,
      (if U.card ≤ L then
        (-1 : ℝ) ^ U.card * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s else 0) ≤
      (if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) + R else 0) := by
    intro U hU
    split_ifs with hc
    · have h := hR U hU hc
      have habs : |(-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p)| ≤ R := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact h
      have := le_abs_self ((-1 : ℝ) ^ U.card *
          (∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), w s - X * ∏ p ∈ U, g p))
      nlinarith
    · exact le_rfl
  refine le_trans (sum_le_sum hterm) ?_
  have hsum : (∑ U ∈ P.powerset,
      if U.card ≤ L then (-1 : ℝ) ^ U.card * (X * ∏ p ∈ U, g p) + R else 0) =
      X * (∑ U ∈ P.powerset, (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p) -
        X * (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) +
        ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) * R := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hc : U.card ≤ L
    · rw [if_pos hc, if_neg (by omega), if_pos hc]
      push_cast
      ring
    · rw [if_neg hc, if_pos (by omega), if_neg hc]
      push_cast
      ring
  rw [hsum, sum_powerset_neg_prod]
  have htail : -(∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      (∑ U ∈ P.powerset, if L < U.card then (-1 : ℝ) ^ U.card * ∏ p ∈ U, g p else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_le_sum fun U hU => ?_
    split_ifs
    · have h0 : 0 ≤ ∏ p ∈ U, g p := prod_nonneg fun p hp => hg p (mem_powerset.1 hU hp)
      have : -1 ≤ (-1 : ℝ) ^ U.card := by
        rcases neg_one_pow_eq_or ℝ U.card with h | h <;> rw [h] <;> norm_num
      nlinarith
    · simp
  nlinarith [mul_le_mul_of_nonneg_left htail hX]
end SieveUpper
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerMinor ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 Finset
section ComplexSieve
variable {α β : Type*} [DecidableEq β]
lemma trunc_succ_sub {γ : Type*} (T : Finset γ) (L : ℕ) :
    (∑ U ∈ T.powerset, if U.card ≤ L + 1 then (-1 : ℤ) ^ U.card else 0) -
      (∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0) =
      (-1 : ℤ) ^ (L + 1) * ((T.powerset.filter fun U => U.card = L + 1).card : ℤ) := by
  rw [← sum_sub_distrib, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases h1 : U.card = L + 1
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1, h1]; ring
  · by_cases h2 : U.card ≤ L
    · rw [if_pos (by omega), if_pos h2, if_neg h1]; ring
    · rw [if_neg (by omega), if_neg h2, if_neg h1]; ring
theorem bonferroni_abs {γ : Type*} (T : Finset γ) (L : ℕ) :
    |(if T.card = 0 then (1 : ℤ) else 0) -
        ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0| ≤
      ((T.powerset.filter fun U => U.card = L + 1).card : ℤ) := by
  have hstep := trunc_succ_sub T L
  rcases Nat.even_or_odd L with hL | hL
  · have h1 := bonferroni_even T L hL
    have h2 := bonferroni_odd T (L + 1) hL.add_one
    rw [hL.add_one.neg_one_pow, neg_one_mul] at hstep
    rw [abs_le]
    constructor <;> linarith
  · have h1 := bonferroni_odd T L hL
    have h2 := bonferroni_even T (L + 1) hL.add_one
    rw [hL.add_one.neg_one_pow, one_mul] at hstep
    rw [abs_le]
    constructor <;> linarith
lemma sieve_swap {R : Type*} [CommRing R] (S : Finset α) (f : α → R) (P : Finset β)
    (E : β → α → Prop) [∀ p s, Decidable (E p s)] (c : Finset β → R) :
    ∑ U ∈ P.powerset, c U * ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), f s =
      ∑ s ∈ S, f s * ∑ U ∈ (P.filter fun p => E p s).powerset, c U := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← powerset_filter_forall, Finset.sum_filter]
  refine sum_congr rfl fun U _ => ?_
  split_ifs <;> ring
theorem sieve_complex_remainder (S : Finset α) (f : α → ℂ) (P : Finset β)
    (E : β → α → Prop) [∀ p s, Decidable (E p s)] (L : ℕ) :
    ‖∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), f s -
        ∑ U ∈ P.powerset, (if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
          ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), f s‖ ≤
      ∑ U ∈ P.powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
          ∑ s ∈ S.filter (fun s => ∀ p ∈ U, E p s), ‖f s‖ := by
  rw [sieve_swap S f P E, sieve_swap S (fun s => ‖f s‖) P E]
  have hsift : ∑ s ∈ S.filter (fun s => ∀ p ∈ P, ¬ E p s), f s =
      ∑ s ∈ S, f s * (if (P.filter fun p => E p s).card = 0 then (1 : ℂ) else 0) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun s _ => ?_
    have : (∀ p ∈ P, ¬ E p s) ↔ (P.filter fun p => E p s).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
    by_cases h : ∀ p ∈ P, ¬ E p s
    · rw [if_pos h, if_pos (this.1 h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h')), mul_zero]
  rw [hsift, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  set T := P.filter fun p => E p s
  have hb := bonferroni_abs T L
  have hc : ((if T.card = 0 then (1 : ℂ) else 0) -
      ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) =
      (((if T.card = 0 then (1 : ℤ) else 0) -
        ∑ U ∈ T.powerset, if U.card ≤ L then (-1 : ℤ) ^ U.card else 0 : ℤ) : ℂ) := by
    push_cast [apply_ite]
    rfl
  rw [hc, Complex.norm_intCast, Finset.sum_boole]
  exact_mod_cast hb
end ComplexSieve
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerBasic ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def cramW (K : Type*) [Field K] [NumberField K] (Q : ℝ) : ℝ :=
  (dedekindZeta_residue K)⁻¹ * ((primorialLt Q : ℝ) ^ finrank ℚ K /
    (phiK (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)}) : ℝ))
def Sifted (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) : Prop :=
  Ideal.span {x} ⊔ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a = a
open Classical in
lemma cramerA_eq (Q : ℝ) (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    cramerA Q a x = if Sifted Q a x then cramW K Q else 0 := by
  unfold cramerA cramW Sifted
  rfl
open Classical in
lemma cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v = if Sifted Q a (pt β v) then cramW K Q else 0 := by
  unfold cram
  exact cramerA_eq Q a (pt β v)
lemma cramW_nonneg (Q : ℝ) : 0 ≤ cramW K Q := by
  unfold cramW
  have := dedekindZeta_residue_pos K
  positivity
lemma cram_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    0 ≤ cram Q β v := by
  classical
  rw [cram_eq]
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl
lemma cram_le (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    cram Q β v ≤ cramW K Q := by
  classical
  rw [cram_eq]
  split_ifs
  · exact le_rfl
  · exact cramW_nonneg Q
lemma pt_add_smul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) (m : ℤ) :
    pt β (v + m • w) = pt β v + (m : 𝓞 K) * pt β w := by
  unfold pt
  rw [map_add, map_zsmul]
  push_cast
  rw [zsmul_eq_mul]
lemma span_add_sup {J : Ideal (𝓞 K)} (x z : 𝓞 K) (hz : z ∈ J) :
    Ideal.span {x + z} ⊔ J = Ideal.span {x} ⊔ J := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
      (Ideal.mem_sup_right hz)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.sub_mem (Ideal.span {x + z} ⊔ J)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self (x + z)))
      (Ideal.mem_sup_right hz : z ∈ Ideal.span {x + z} ⊔ J)
    simpa using h
theorem cram_periodic (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    cram Q β (v + (primorialLt Q : ℤ) • w) = cram Q β v := by
  classical
  rw [cram_eq, cram_eq, pt_add_smul]
  have hz : ((primorialLt Q : ℤ) : 𝓞 K) * pt β w ∈
      Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * a := by
    apply Ideal.mul_mem_mul
    · rw [Int.cast_natCast]; exact Ideal.mem_span_singleton_self _
    · exact pt_mem β w
  unfold Sifted
  rw [span_add_sup _ _ hz]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerDensityLattice ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma mem_mul_mul_of_coprime {I J a : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) {x : 𝓞 K}
    (hI : x ∈ I * a) (hJ : x ∈ J * a) : x ∈ I * J * a := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
  have hx : x = s * x + t * x := by rw [← add_mul, hst, one_mul]
  rw [hx]
  refine Ideal.add_mem _ ?_ ?_
  · rw [mul_assoc]; exact Ideal.mul_mem_mul hs hJ
  · have h1 : t * x ∈ J * (I * a) := Ideal.mul_mem_mul ht hI
    rwa [← mul_assoc, mul_comm J I] at h1
open Classical in
lemma mem_prod_mul_iff (U : Finset (Ideal (𝓞 K))) (hU : ∀ 𝔭 ∈ U, 𝔭.IsMaximal)
    (a : Ideal (𝓞 K)) (x : 𝓞 K) :
    x ∈ (∏ 𝔭 ∈ U, 𝔭) * a ↔ x ∈ a ∧ ∀ 𝔭 ∈ U, x ∈ 𝔭 * a := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert 𝔮 U h𝔮 ih =>
    have hU' : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h => hU 𝔭 (mem_insert_of_mem h)
    have h𝔮m : 𝔮.IsMaximal := hU 𝔮 (mem_insert_self _ _)
    rw [prod_insert h𝔮]
    constructor
    · intro hx
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a := Ideal.mul_mono_left Ideal.mul_le_right hx
      have h2 : x ∈ 𝔮 * a := Ideal.mul_mono_left Ideal.mul_le_left hx
      obtain ⟨hxa, hxU⟩ := (ih hU').1 h1
      refine ⟨hxa, fun 𝔭 h𝔭 => ?_⟩
      rcases mem_insert.1 h𝔭 with h | h
      · rw [h]; exact h2
      · exact hxU 𝔭 h
    · rintro ⟨hxa, hx⟩
      have h1 : x ∈ (∏ 𝔭 ∈ U, 𝔭) * a :=
        (ih hU').2 ⟨hxa, fun 𝔭 h => hx 𝔭 (mem_insert_of_mem h)⟩
      have h2 : x ∈ 𝔮 * a := hx 𝔮 (mem_insert_self _ _)
      have hcop : 𝔮 ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := Ideal.sup_prod_eq_top fun 𝔭 h𝔭 =>
        h𝔮m.coprime_of_ne (hU' 𝔭 h𝔭) (fun h => h𝔮 (h ▸ h𝔭))
      exact mem_mul_mul_of_coprime hcop h2 h1
theorem sup_mul_eq_iff {a J : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K} (hx : x ∈ a) :
    Ideal.span {x} ⊔ J * a = a ↔
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → J ≤ 𝔭 → x ∉ 𝔭 * a := by
  constructor
  · intro h 𝔭 h𝔭 hJ hx𝔭
    have hle : a ≤ 𝔭 * a := by
      refine h.symm.le.trans (sup_le ?_ (Ideal.mul_mono_left hJ))
      rw [Ideal.span_singleton_le_iff_mem]; exact hx𝔭
    have heq : 𝔭 * a = a := le_antisymm Ideal.mul_le_right hle
    have h1 : 𝔭 = 1 := (mul_eq_right₀ ha).1 heq
    exact h𝔭.ne_top (by rw [h1, Ideal.one_eq_top])
  · intro h
    have hle : Ideal.span {x} ⊔ J * a ≤ a := by
      refine sup_le ?_ Ideal.mul_le_right
      rw [Ideal.span_singleton_le_iff_mem]; exact hx
    obtain ⟨J', hJ'⟩ := Ideal.dvd_iff_le.2 hle
    by_cases htop : J' = ⊤
    · rw [hJ', htop, Ideal.mul_top]
    · exfalso
      obtain ⟨𝔭, h𝔭, hle𝔭⟩ := Ideal.exists_le_maximal J' htop
      have hI : Ideal.span {x} ⊔ J * a ≤ 𝔭 * a := by
        rw [hJ', mul_comm 𝔭 a]; exact Ideal.mul_mono_right hle𝔭
      refine h 𝔭 h𝔭 ?_ (hI (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)))
      have h2 : J * a ≤ 𝔭 * a := le_sup_right.trans hI
      have h3 : 𝔭 * a ∣ J * a := Ideal.dvd_iff_le.2 h2
      exact Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_right ha).1 h3)
lemma pt_sub {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v w : ι → ℤ) :
    pt β (v - w) = pt β v - pt β w := map_sub (ptHom β) v w
lemma pt_zsmul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (m : ℤ) (w : ι → ℤ) :
    pt β (m • w) = (m : 𝓞 K) * pt β w := by
  calc pt β (m • w) = m • pt β w := map_zsmul (ptHom β) m w
    _ = (m : 𝓞 K) * pt β w := zsmul_eq_mul _ _
lemma pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)
lemma exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {z : 𝓞 K} (hz : z ∈ a) :
    ∃ w : ι → ℤ, pt β w = z :=
  ⟨β.equivFun ⟨z, hz⟩, by unfold pt; rw [LinearEquiv.symm_apply_apply]⟩
lemma exists_smul_of_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(q : 𝓞 K)} * a) : ∃ w : ι → ℤ, x = pt β ((q : ℤ) • w) := by
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  obtain ⟨w, rfl⟩ := exists_pt_eq β hz
  exact ⟨w, by rw [pt_zsmul, Int.cast_natCast]⟩
lemma pt_smul_mem_span_mul {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (w : ι → ℤ) :
    pt β ((q : ℤ) • w) ∈ Ideal.span {(q : 𝓞 K)} * a := by
  rw [pt_zsmul, Int.cast_natCast]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (pt_mem β w)
noncomputable def siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) : AddSubgroup (ι → ℤ) :=
  (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup.comap (ptHom β)
lemma mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (𝔡 : Ideal (𝓞 K))
    (w : ι → ℤ) : w ∈ siftLattice β q 𝔡 ↔ pt β w ∈ Ideal.span {(q : 𝓞 K)} * 𝔡 * a := Iff.rfl
theorem mem_siftLattice_iff {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (w : ι → ℤ) :
    w ∈ siftLattice β q 𝔡 ↔ (∀ i, (q : ℤ) ∣ w i) ∧ pt β w ∈ 𝔡 * a := by
  rw [mem_siftLattice]
  constructor
  · intro h
    have h1 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mono_left Ideal.mul_le_left h
    have h2 : pt β w ∈ 𝔡 * a := Ideal.mul_mono_left Ideal.mul_le_right h
    obtain ⟨w', hw'⟩ := exists_smul_of_mem_span_mul β q h1
    have hw : w = (q : ℤ) • w' := pt_injective β hw'
    refine ⟨fun i => ⟨w' i, ?_⟩, h2⟩
    rw [hw]; simp
  · rintro ⟨h1, h2⟩
    choose w' hw' using h1
    have hw : w = (q : ℤ) • w' := by
      funext i; rw [hw' i]; simp
    have h3 : pt β w ∈ Ideal.span {(q : 𝓞 K)} * a := by
      rw [hw]; exact pt_smul_mem_span_mul β q w'
    exact mem_mul_mul_of_coprime hcop h3 h2
theorem smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    {m : ℕ} (hm : (m : 𝓞 K) ∈ 𝔡) (w : ι → ℤ) :
    (((q * m : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 := by
  rw [mem_siftLattice, pt_zsmul]
  have : (((q * m : ℕ) : ℤ) : 𝓞 K) = (q : 𝓞 K) * (m : 𝓞 K) := by push_cast; ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hm) (pt_mem β w)
theorem absNorm_smul_mem_siftLattice {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) (w : ι → ℤ) :
    (((q * Ideal.absNorm 𝔡 : ℕ) : ℤ)) • w ∈ siftLattice β q 𝔡 :=
  smul_mem_siftLattice β q (Ideal.absNorm_mem 𝔡) w
theorem exists_coset {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) {𝔡 : Ideal (𝓞 K)}
    (hcop : Ideal.span {(q : 𝓞 K)} ⊔ 𝔡 = ⊤) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ pt β v ∈ 𝔡 * a) ↔ v - v₀ ∈ siftLattice β q 𝔡 := by
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hcop)
  have hsc : s * pt β c ∈ Ideal.span {(q : 𝓞 K)} * a := Ideal.mul_mem_mul hs (pt_mem β c)
  obtain ⟨w, hw⟩ := exists_smul_of_mem_span_mul β q hsc
  have h0 : pt β (c - (q : ℤ) • w) ∈ 𝔡 * a := by
    rw [pt_sub, ← hw]
    have : pt β c - s * pt β c = t * pt β c := by
      have : pt β c = (s + t) * pt β c := by rw [hst, one_mul]
      linear_combination this
    rw [this]
    exact Ideal.mul_mem_mul ht (pt_mem β c)
  refine ⟨c - (q : ℤ) • w, fun v => ?_⟩
  rw [mem_siftLattice_iff β q hcop, pt_sub, Submodule.sub_mem_iff_left _ h0]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  have e : (v - (c - (q : ℤ) • w)) i = (v i - c i) + (q : ℤ) * w i := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact (dvd_add_left (dvd_mul_right _ _)).symm
theorem siftLattice_index {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (𝔡 : Ideal (𝓞 K)) :
    (siftLattice β q 𝔡).index = q ^ Fintype.card ι * Ideal.absNorm 𝔡 := by
  have hrange : (ptHom β).range = a.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩; exact pt_mem β v
    · intro hx
      obtain ⟨w, hw⟩ := exists_pt_eq β (show x ∈ a from hx)
      exact ⟨w, hw⟩
  have hle : (Ideal.span {(q : 𝓞 K)} * 𝔡 * a).toAddSubgroup ≤ a.toAddSubgroup :=
    fun x hx => (Ideal.mul_le_right : Ideal.span {(q : 𝓞 K)} * 𝔡 * a ≤ a) hx
  have h1 : (siftLattice β q 𝔡).index * Ideal.absNorm a =
      Ideal.absNorm (Ideal.span {(q : 𝓞 K)} * 𝔡 * a) := by
    unfold siftLattice
    rw [AddSubgroup.index_comap, hrange, Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact AddSubgroup.relIndex_mul_index hle
  have hrank : finrank ℤ (𝓞 K) = Fintype.card ι :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  rw [map_mul, map_mul, Ideal.absNorm_span_natCast, hrank] at h1
  have hna : Ideal.absNorm a ≠ 0 := fun h => ha (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hna) h1
open Classical in
theorem card_grid_coset (Λ : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M)
    (hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ) (v₀ : ι → ℤ) :
    ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card * Λ.index =
      M ^ Fintype.card ι := by
  haveI : NeZero M := ⟨hM.ne'⟩
  let φ : (ι → ℤ) →+ (ι → ZMod M) := (Int.castAddHom (ZMod M)).compLeft ι
  have hφ : ∀ (x : ι → ℤ) (i : ι), φ x i = ((x i : ℤ) : ZMod M) := fun _ _ => rfl
  have hsurj : Function.Surjective φ := fun g =>
    ⟨fun i => (ZMod.intCast_surjective (g i)).choose,
      funext fun i => (ZMod.intCast_surjective (g i)).choose_spec⟩
  have hker : φ.ker ≤ Λ := by
    intro x hx
    have hx0 : φ x = 0 := hx
    have hdvd : ∀ i, (M : ℤ) ∣ x i := fun i => by
      have := congrFun hx0 i
      rw [hφ] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose w hw using hdvd
    have : x = (M : ℤ) • w := by funext i; rw [hw i]; simp
    rw [this]; exact hΛ w
  have hmem : ∀ x : ι → ℤ, φ x ∈ Λ.map φ ↔ x ∈ Λ := by
    intro x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hk : x - y ∈ φ.ker := by
        show φ (x - y) = 0
        rw [map_sub, hyx, sub_self]
      have := Λ.add_mem (hker hk) hy
      rwa [sub_add_cancel] at this
    · intro hx; exact ⟨x, hx, rfl⟩
  have hidx : (Λ.map φ).index = Λ.index := AddSubgroup.index_map_eq Λ hsurj hker
  have hcard : Nat.card (Λ.map φ) * (Λ.map φ).index = M ^ Fintype.card ι := by
    rw [AddSubgroup.card_mul_index, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  have hcnt : ((grid ι M).filter (fun u => (fun i => (u i : ℤ)) - v₀ ∈ Λ)).card =
      Nat.card (Λ.map φ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun u _ => φ (fun i => (u i : ℤ)) - φ v₀) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_filter, ← map_sub]
      exact ⟨mem_univ _, (hmem _).2 hu.2⟩
    · intro u hu u' hu' h
      rw [mem_filter] at hu hu'
      have hlt : ∀ i, u i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu.1 i)
      have hlt' : ∀ i, u' i < M := fun i => mem_range.1 (Fintype.mem_piFinset.1 hu'.1 i)
      have h' := sub_left_injective h
      funext i
      have hi := congrFun h' i
      rw [hφ, hφ, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt' i)] at hi
      exact hi
    · intro g hg
      rw [mem_filter] at hg
      have hval : φ (fun i => (((g + φ v₀) i).val : ℤ)) = g + φ v₀ := by
        funext i
        rw [hφ, Int.cast_natCast, ZMod.natCast_zmod_val]
      refine ⟨fun i => ((g + φ v₀) i).val, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (ZMod.val_lt _), ?_⟩
        rw [← hmem, map_sub, hval, add_sub_cancel_right]
        exact hg.2
      · rw [hval, add_sub_cancel_right]
  rw [hcnt, ← hidx]
  exact hcard
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerDensity ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma primorial_pos (Q : ℝ) : 0 < primorialLt Q := by
  unfold primorialLt
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos
lemma primorial_cast_ne_zero (Q : ℝ) : ((primorialLt Q : ℕ) : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.2 (primorial_pos Q).ne'
open Classical in
noncomputable def cramPrimes (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)})).toFinset
lemma mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimes K Q ↔ 𝔭.IsMaximal ∧ ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := by
  classical
  have hne : Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact primorial_cast_ne_zero Q
  unfold cramPrimes
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hne,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp.isMaximal ?_, hm⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm
    exact primorial_cast_ne_zero Q hm
  · rintro ⟨hm, h⟩; exact ⟨hm.isPrime, h⟩
lemma absNorm_pos_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    0 < Ideal.absNorm 𝔭 := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hbot := Ideal.absNorm_eq_zero_iff.1 h0
  have hm := (mem_cramPrimes.1 h).2
  rw [hbot, Ideal.mem_bot] at hm
  exact primorial_cast_ne_zero Q hm
theorem exists_prime_of_mem_cramPrimes {Q : ℝ} {𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ cramPrimes K Q) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Q ∧ (p : 𝓞 K) ∈ 𝔭 ∧
      Ideal.absNorm 𝔭 ∣ p ^ finrank ℤ (𝓞 K) := by
  obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h
  unfold primorialLt at hP
  rw [Nat.cast_prod] at hP
  have := hm.isPrime
  obtain ⟨p, hp, hpm⟩ := Ideal.IsPrime.prod_mem_iff.1 hP
  obtain ⟨_, hpp, hpQ⟩ := mem_filter.1 hp
  refine ⟨p, hpp, hpQ, hpm, ?_⟩
  rw [← Ideal.absNorm_span_natCast]
  refine Ideal.absNorm_dvd_absNorm_of_le ?_
  rw [Ideal.span_singleton_le_iff_mem]; exact hpm
open Classical in
noncomputable def cramPrimesIn (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∈ 𝔭
open Classical in
noncomputable def cramPrimesOut (K : Type*) [Field K] [NumberField K] (Q : ℝ) (q : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (cramPrimes K Q).filter fun 𝔭 => (q : 𝓞 K) ∉ 𝔭
lemma mem_cramPrimesIn {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∈ 𝔭 := by
  classical
  unfold cramPrimesIn
  rw [mem_filter]
lemma mem_cramPrimesOut {Q : ℝ} {q : ℕ} {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesOut K Q q ↔ 𝔭 ∈ cramPrimes K Q ∧ (q : 𝓞 K) ∉ 𝔭 := by
  classical
  unfold cramPrimesOut
  rw [mem_filter]
def ClassGood (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : Prop :=
  ∀ 𝔭 ∈ cramPrimesIn K Q q, pt β c ∉ 𝔭 * a
open Classical in
noncomputable def goodW (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) : ℝ :=
  if ClassGood Q β q c then cramW K Q else 0
lemma goodW_nonneg (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    0 ≤ goodW Q β q c := by
  unfold goodW
  split_ifs
  · exact cramW_nonneg Q
  · exact le_rfl
theorem sifted_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) :
    Sifted Q a (pt β v) ↔ ∀ 𝔭 ∈ cramPrimes K Q, pt β v ∉ 𝔭 * a := by
  unfold Sifted
  rw [sup_mul_eq_iff ha (pt_mem β v)]
  constructor
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hP⟩ := mem_cramPrimes.1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hP
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 (mem_cramPrimes.2 ⟨hm, hJ⟩)
lemma mem_mul_iff_of_class {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {q : ℕ} {𝔭 : Ideal (𝓞 K)}
    (hq : (q : 𝓞 K) ∈ 𝔭) {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    pt β v ∈ 𝔭 * a ↔ pt β c ∈ 𝔭 * a := by
  choose w hw using hv
  have hvc : v - c = (q : ℤ) • w := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact hw i
  have hle : Ideal.span {(q : 𝓞 K)} ≤ 𝔭 := by
    rw [Ideal.span_singleton_le_iff_mem]; exact hq
  have hmem : pt β v - pt β c ∈ 𝔭 * a := by
    rw [← pt_sub, hvc]
    exact Ideal.mul_mono_left hle (pt_smul_mem_span_mul β q w)
  constructor
  · intro h
    have h1 := Ideal.sub_mem _ h hmem
    rwa [sub_sub_cancel] at h1
  · intro h
    have h1 := Ideal.add_mem _ hmem h
    rwa [sub_add_cancel] at h1
theorem sifted_iff_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    Sifted Q a (pt β v) ↔
      ClassGood Q β q c ∧ ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a := by
  rw [sifted_iff Q ha]
  unfold ClassGood
  constructor
  · intro h
    refine ⟨fun 𝔭 h𝔭 hc => ?_, fun 𝔭 h𝔭 => h 𝔭 (mem_cramPrimesOut.1 h𝔭).1⟩
    obtain ⟨h1, h2⟩ := mem_cramPrimesIn.1 h𝔭
    exact h 𝔭 h1 ((mem_mul_iff_of_class β h2 hv).2 hc)
  · rintro ⟨hg, ho⟩ 𝔭 h𝔭
    by_cases hq : (q : 𝓞 K) ∈ 𝔭
    · intro hx
      exact hg 𝔭 (mem_cramPrimesIn.2 ⟨h𝔭, hq⟩) ((mem_mul_iff_of_class β hq hv).1 hx)
    · exact ho 𝔭 (mem_cramPrimesOut.2 ⟨h𝔭, hq⟩)
open Classical in
theorem cram_eq_of_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    {v c : ι → ℤ} (hv : ∀ i, (q : ℤ) ∣ v i - c i) :
    cram Q β v = goodW Q β q c *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - (if pt β v ∈ 𝔭 * a then (1 : ℝ) else 0)) := by
  rw [cram_eq]
  unfold goodW
  by_cases hg : ClassGood Q β q c
  · by_cases ho : ∀ 𝔭 ∈ cramPrimesOut K Q q, pt β v ∉ 𝔭 * a
    · rw [if_pos ((sifted_iff_of_class Q ha β hv).2 ⟨hg, ho⟩), if_pos hg, Finset.prod_eq_one,
        mul_one]
      intro 𝔭 h𝔭
      rw [if_neg (ho 𝔭 h𝔭), sub_zero]
    · rw [if_neg (fun h => ho ((sifted_iff_of_class Q ha β hv).1 h).2), if_pos hg]
      push_neg at ho
      obtain ⟨𝔭, h𝔭, hx⟩ := ho
      rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]
  · rw [if_neg (fun h => hg ((sifted_iff_of_class Q ha β hv).1 h).1), if_neg hg, zero_mul]
open Classical in
theorem sum_boxPts_cram_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (N : ℝ)
    (S : Set (ι → ℝ)) (q : ℕ) (c : ι → ℤ) :
    ∑ v ∈ boxPts N S q c, cram Q β v =
      ∑ v ∈ (boxPts N S q c).filter
        (fun v => ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a), goodW Q β q c := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hc : ∀ i, (q : ℤ) ∣ v i - c i := by
    unfold boxPts at hv
    exact (mem_filter.1 hv).2.2
  rw [cram_eq_of_class Q ha β hc]
  by_cases h : ∀ 𝔭 ∈ cramPrimesOut K Q q, ¬ pt β v ∈ 𝔭 * a
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro 𝔭 h𝔭
    rw [if_neg (h 𝔭 h𝔭), sub_zero]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨𝔭, h𝔭, hx⟩ := h
    rw [Finset.prod_eq_zero h𝔭 (by rw [if_pos hx, sub_self]), mul_zero]
lemma span_sup_prod_eq_top {Q : ℝ} {q : ℕ} {U : Finset (Ideal (𝓞 K))}
    (hU : U ⊆ cramPrimesOut K Q q) : Ideal.span {(q : 𝓞 K)} ⊔ ∏ 𝔭 ∈ U, 𝔭 = ⊤ := by
  refine Ideal.sup_prod_eq_top fun 𝔭 h𝔭 => ?_
  obtain ⟨h1, h2⟩ := mem_cramPrimesOut.1 (hU h𝔭)
  have hm := (mem_cramPrimes.1 h1).1
  by_contra hne
  have heq : 𝔭 = Ideal.span {(q : 𝓞 K)} ⊔ 𝔭 := hm.eq_of_le hne le_sup_right
  apply h2
  rw [heq]
  exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
lemma primorial_mem_prod {Q : ℝ} {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimes K Q) :
    ((primorialLt Q : ℕ) : 𝓞 K) ∈ ∏ 𝔭 ∈ U, 𝔭 := by
  have h := (mem_prod_mul_iff U (fun 𝔭 h => (mem_cramPrimes.1 (hU h)).1) ⊤
    ((primorialLt Q : ℕ) : 𝓞 K)).2
    ⟨Submodule.mem_top, fun 𝔭 h => by rw [Ideal.mul_top]; exact (mem_cramPrimes.1 (hU h)).2⟩
  rwa [Ideal.mul_top] at h
theorem exists_coset_of_subset (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ)
    {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ∃ v₀ : ι → ℤ, ∀ v : ι → ℤ,
      ((∀ i, (q : ℤ) ∣ v i - c i) ∧ ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) ↔
        v - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭) := by
  obtain ⟨v₀, h⟩ := exists_coset β q (span_sup_prod_eq_top hU) c
  refine ⟨v₀, fun v => ?_⟩
  rw [← h v, mem_prod_mul_iff U
    (fun 𝔭 h𝔭 => (mem_cramPrimes.1 (mem_cramPrimesOut.1 (hU h𝔭)).1).1) a,
    and_iff_right (pt_mem β v)]
theorem siftLattice_index_prod {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (q : ℕ)
    (U : Finset (Ideal (𝓞 K))) :
    (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)).index =
      q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭 := by
  rw [siftLattice_index ha, map_prod]
open Classical in
theorem card_grid_class (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ cramPrimesOut K Q q) (c : ι → ℤ) :
    ((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card *
      (q ^ Fintype.card ι * ∏ 𝔭 ∈ U, Ideal.absNorm 𝔭) =
      (q * primorialLt Q) ^ Fintype.card ι := by
  obtain ⟨v₀, h⟩ := exists_coset_of_subset Q β q hU c
  have hU' : U ⊆ cramPrimes K Q := fun 𝔭 h𝔭 => (mem_cramPrimesOut.1 (hU h𝔭)).1
  have key := card_grid_coset (siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) (q * primorialLt Q)
    (Nat.mul_pos hq (primorial_pos Q))
    (fun w => smul_mem_siftLattice β q (primorial_mem_prod hU') w) v₀
  rw [siftLattice_index_prod ha] at key
  have e : (grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a) =
      (grid ι (q * primorialLt Q)).filter
        (fun u : ι → ℕ => (fun i => (u i : ℤ)) - v₀ ∈ siftLattice β q (∏ 𝔭 ∈ U, 𝔭)) :=
    Finset.filter_congr fun u _ => h (fun i => (u i : ℤ))
  rw [e]
  exact key
open Classical in
theorem classDensity_eq (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (c : ι → ℤ) :
    classDensity Q β q c = goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  have hP : (0 : ℝ) < (primorialLt Q : ℝ) := by exact_mod_cast primorial_pos Q
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hPn : ((primorialLt Q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hP _).ne'
  have hqn : ((q : ℝ)) ^ Fintype.card ι ≠ 0 := (pow_pos hq0 _).ne'
  have hcount : ∀ U ∈ (cramPrimesOut K Q q).powerset,
      (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) =
        (primorialLt Q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ := by
    intro U hU
    have hUO := mem_powerset.1 hU
    have h := card_grid_class Q ha β hq hUO c
    have hN : (0 : ℝ) < ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ) := prod_pos fun 𝔭 h𝔭 => by
      exact_mod_cast absNorm_pos_of_mem_cramPrimes (mem_cramPrimesOut.1 (hUO h𝔭)).1
    have h' : (((grid ι (q * primorialLt Q)).filter (fun u : ι → ℕ =>
        (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
          ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a)).card : ℝ) *
        ((q : ℝ) ^ Fintype.card ι * ∏ 𝔭 ∈ U, (Ideal.absNorm 𝔭 : ℝ)) =
        (q : ℝ) ^ Fintype.card ι * (primorialLt Q : ℝ) ^ Fintype.card ι := by
      rw [← mul_pow]
      exact_mod_cast h
    rw [Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ hN.ne']
    refine mul_left_cancel₀ hqn ?_
    linear_combination h'
  have hterm : ∀ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
        goodW Q β q c * ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
          (if (∀ i, (q : ℤ) ∣ (u i : ℤ) - c i) ∧
            ∀ 𝔭 ∈ U, pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) := by
    intro u _
    by_cases hc : ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i
    · have e : ∏ 𝔭 ∈ cramPrimesOut K Q q,
            (1 - (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0)) =
          ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
            ∏ 𝔭 ∈ U, (if pt β (fun i => (u i : ℤ)) ∈ 𝔭 * a then (1 : ℝ) else 0) :=
        (sum_powerset_neg_prod (cramPrimesOut K Q q) _).symm
      rw [if_pos hc, cram_eq_of_class Q ha β (v := fun i => (u i : ℤ)) hc, e]
      congr 1
      refine sum_congr rfl fun U _ => ?_
      rw [Finset.prod_boole]
      congr 1
      exact if_congr (and_iff_right hc).symm rfl rfl
    · rw [if_neg hc]
      symm
      rw [Finset.sum_eq_zero, mul_zero]
      intro U _
      rw [if_neg (fun h => hc h.1), mul_zero]
  have e2 : ∑ U ∈ (cramPrimesOut K Q q).powerset, (-1 : ℝ) ^ U.card *
        ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ =
      ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) :=
    sum_powerset_neg_prod (cramPrimesOut K Q q) _
  have hsum : ∑ u ∈ grid ι (q * primorialLt Q),
      (if ∀ i, (q : ℤ) ∣ (u i : ℤ) - c i then cram Q β (fun i => (u i : ℤ)) else 0) =
      goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) := by
    rw [sum_congr rfl hterm, ← mul_sum, sum_comm]
    congr 1
    rw [← e2, mul_sum]
    refine sum_congr rfl fun U hU => ?_
    rw [← mul_sum, Finset.sum_boole, hcount U hU]
    ring
  unfold classDensity
  rw [hsum, Nat.cast_mul, mul_pow, mul_inv]
  calc ((q : ℝ) ^ Fintype.card ι)⁻¹ * ((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ *
        (goodW Q β q c * ((primorialLt Q : ℝ) ^ Fintype.card ι *
          ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹))) =
      goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        (∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹)) *
        (((primorialLt Q : ℝ) ^ Fintype.card ι)⁻¹ * (primorialLt Q : ℝ) ^ Fintype.card ι) := by
        ring
    _ = _ := by rw [inv_mul_cancel₀ hPn, mul_one]
theorem mainTerm_eq_brun (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (S : Set (ι → ℝ)) (c : ι → ℤ) :
    mainTerm Q β S q c =
      ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  unfold mainTerm
  rw [classDensity_eq Q ha β hq c]
  ring
lemma dvd_primorialLt {p : ℕ} (hp : p.Prime) {Q : ℝ} (hpQ : (p : ℝ) < Q) :
    p ∣ primorialLt Q := by
  unfold primorialLt
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p)
    (mem_filter.2 ⟨mem_range.2 (Nat.lt_ceil.2 hpQ), hp, hpQ⟩)
lemma exists_prime_cast_mem {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) :
    ∀ q : ℕ, 1 ≤ q → (q : 𝓞 K) ∈ 𝔭 → ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ (p : 𝓞 K) ∈ 𝔭 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hmem
    have hq1 : q ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one] at hmem
      exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    have hp := Nat.minFac_prime hq1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd q
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hcast : (q.minFac : 𝓞 K) * (k : 𝓞 K) ∈ 𝔭 := by
      have e : (q : 𝓞 K) = (q.minFac : 𝓞 K) * (k : 𝓞 K) := by
        rw [← Nat.cast_mul]; exact congrArg _ hk
      rw [← e]; exact hmem
    rcases h𝔭.mem_or_mem hcast with h | h
    · exact ⟨q.minFac, hp, Nat.minFac_dvd q, h⟩
    · have hlt : k < q := by
        calc k < 2 * k := by omega
          _ ≤ q.minFac * k := Nat.mul_le_mul_right k hp.two_le
          _ = q := hk.symm
      obtain ⟨p, hpp, hpk, hpm⟩ := ih k hlt hk0 h
      exact ⟨p, hpp, hpk.trans (Dvd.intro_left _ hk.symm), hpm⟩
theorem mem_cramPrimesIn_iff {Q : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ cramPrimesIn K Q q ↔ 𝔭.IsMaximal ∧ (q : 𝓞 K) ∈ 𝔭 := by
  rw [mem_cramPrimesIn, mem_cramPrimes]
  constructor
  · rintro ⟨⟨hm, _⟩, hq'⟩; exact ⟨hm, hq'⟩
  · rintro ⟨hm, hq'⟩
    refine ⟨⟨hm, ?_⟩, hq'⟩
    obtain ⟨p, hp, hpq, hpm⟩ := exists_prime_cast_mem hm.isPrime q hq hq'
    obtain ⟨k, hk⟩ := dvd_primorialLt hp (hsmall p hp hpq)
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hpm
theorem classGood_iff (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {q : ℕ}
    (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    ClassGood Q β q c ↔ Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a := by
  rw [sup_mul_eq_iff ha (pt_mem β c)]
  unfold ClassGood
  constructor
  · intro h 𝔭 hm hJ
    rw [Ideal.span_singleton_le_iff_mem] at hJ
    exact h 𝔭 ((mem_cramPrimesIn_iff hq hsmall).2 ⟨hm, hJ⟩)
  · intro h 𝔭 h𝔭
    obtain ⟨hm, hq'⟩ := (mem_cramPrimesIn_iff hq hsmall).1 h𝔭
    refine h 𝔭 hm ?_
    rw [Ideal.span_singleton_le_iff_mem]; exact hq'
open Classical in
theorem classDensity_eq_of_small (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ) :
    classDensity Q β q c =
      (if Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a = a then cramW K Q else 0) *
        ((q : ℝ) ^ Fintype.card ι)⁻¹ *
        ∏ 𝔭 ∈ cramPrimesOut K Q q, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := by
  rw [classDensity_eq Q ha β hq c]
  unfold goodW
  rw [if_congr (classGood_iff Q ha β hq hsmall c) rfl rfl]
theorem classDensity_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    classDensity Q β q c = 0 := by
  classical
  rw [classDensity_eq_of_small Q ha β hq hsmall c, if_neg hbad, zero_mul, zero_mul]
theorem mainTerm_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) (S : Set (ι → ℝ)) (c : ι → ℤ)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    mainTerm Q β S q c = 0 := by
  unfold mainTerm
  rw [classDensity_eq_zero_of_not_coprime Q ha β hq hsmall c hbad, mul_zero]
theorem cram_eq_zero_of_not_coprime (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q) {v c : ι → ℤ}
    (hv : ∀ i, (q : ℤ) ∣ v i - c i)
    (hbad : Ideal.span {pt β c} ⊔ Ideal.span {(q : 𝓞 K)} * a ≠ a) :
    cram Q β v = 0 := by
  classical
  rw [cram_eq_of_class Q ha β hv]
  unfold goodW
  rw [if_neg (fun h => hbad ((classGood_iff Q ha β hq hsmall c).1 h)), zero_mul]
theorem exists_log_rpow_lt_exp (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    Real.log N ^ B < Real.exp (Real.log N ^ ((1 : ℝ) / 100)) := by
  have h1 : Filter.Tendsto (fun N : ℝ => Real.log N ^ ((1 : ℝ) / 100)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp Real.tendsto_log_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (100 * B) 1 one_pos).comp h1
  have h3 : ∀ᶠ N : ℝ in Filter.atTop, (Real.log N ^ ((1 : ℝ) / 100)) ^ (100 * B) *
      Real.exp (-1 * Real.log N ^ ((1 : ℝ) / 100)) < 1 :=
    (tendsto_order.1 h2).2 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h3.and (Filter.eventually_ge_atTop 1))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h, hN1⟩ := hN₁ N hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [← Real.rpow_mul hlog] at h
  have e : (1 : ℝ) / 100 * (100 * B) = B := by ring
  rw [e, neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
  exact h
theorem exists_small_primes (B : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ Q : ℝ,
    Real.exp (Real.log N ^ ((1 : ℝ) / 100)) < Q → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log N ^ B → ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) < Q := by
  obtain ⟨N₀, hN₀⟩ := exists_log_rpow_lt_exp B
  refine ⟨N₀, fun N hN Q hQ q hq hqB p _ hpq => ?_⟩
  have hple : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq hpq
  exact lt_of_le_of_lt (hple.trans hqB) ((hN₀ N hN).trans hQ)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerPrimes ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K]
noncomputable abbrev sievePrimes (K : Type*) [Field K] [NumberField K] (Q : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  cramPrimes K Q
lemma span_primorial_ne_bot (Q : ℝ) : Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact primorial_cast_ne_zero Q
theorem mem_sievePrimes (Q : ℝ) (𝔭 : Ideal (𝓞 K)) :
    𝔭 ∈ sievePrimes K Q ↔ 𝔭.IsMaximal ∧ Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} ≤ 𝔭 := by
  rw [Ideal.span_singleton_le_iff_mem]
  exact mem_cramPrimes
noncomputable def primesBelow' (Q : ℝ) : Finset ℕ :=
  (Finset.range ⌈Q⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < Q)
theorem exists_prime_mem (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    ∃ p ∈ primesBelow' Q, ((p : ℕ) : 𝓞 K) ∈ 𝔭 := by
  obtain ⟨hm, hle⟩ := (mem_sievePrimes Q 𝔭).1 h𝔭
  have hmem : ((primorialLt Q : ℕ) : 𝓞 K) ∈ 𝔭 := hle (Ideal.mem_span_singleton_self _)
  haveI := hm.isPrime
  unfold primorialLt at hmem
  rw [Nat.cast_prod] at hmem
  exact Ideal.IsPrime.prod_mem_iff.1 hmem
theorem le_absNorm_of_mem {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊤)
    (hmem : ((p : ℕ) : 𝓞 K) ∈ 𝔭) : p ≤ Ideal.absNorm 𝔭 := by
  have hdvd : Ideal.absNorm 𝔭 ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hne : Ideal.absNorm 𝔭 ≠ 1 := fun h => h𝔭 (Ideal.absNorm_eq_one_iff.1 h)
  rw [hk] at hne ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (pow_zero p)
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 hk0)
open Classical in
theorem card_primes_over_le (Q : ℝ) {p : ℕ} (hp : p.Prime) :
    ((sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)).card ≤
      Module.finrank ℤ (𝓞 K) := by
  classical
  set U := (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)
  have hU : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h =>
    ((mem_sievePrimes Q 𝔭).1 (Finset.mem_filter.1 h).1).1
  have hmem : ((p : ℕ) : 𝓞 K) ∈ (∏ 𝔭 ∈ U, 𝔭) * ⊤ :=
    (mem_prod_mul_iff U hU ⊤ _).2 ⟨Submodule.mem_top, fun 𝔭 h => by
      rw [Ideal.mul_top]; exact (Finset.mem_filter.1 h).2⟩
  rw [Ideal.mul_top] at hmem
  have hdvd : Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have hge : p ^ U.card ≤ Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) := by
    rw [map_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod' fun 𝔭 h => ?_
    exact le_absNorm_of_mem hp (hU 𝔭 h).ne_top (Finset.mem_filter.1 h).2
  have hpos : 0 < p ^ Module.finrank ℤ (𝓞 K) := pow_pos hp.pos _
  have hle := hge.trans (Nat.le_of_dvd hpos hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
theorem sum_inv_absNorm_le (Q : ℝ) :
    ∑ 𝔭 ∈ sievePrimes K Q, (1 / (Ideal.absNorm 𝔭 : ℝ)) ≤
      (Module.finrank ℤ (𝓞 K) : ℝ) * ∑ p ∈ primesBelow' Q, (1 / (p : ℝ)) := by
  classical
  let g : Ideal (𝓞 K) → ℕ := fun 𝔭 =>
    if h : 𝔭 ∈ sievePrimes K Q then (exists_prime_mem Q h).choose else 0
  have hg : ∀ 𝔭 ∈ sievePrimes K Q, g 𝔭 ∈ primesBelow' Q ∧ ((g 𝔭 : ℕ) : 𝓞 K) ∈ 𝔭 := by
    intro 𝔭 h
    simp only [g, dif_pos h]
    exact (exists_prime_mem Q h).choose_spec
  have hprime : ∀ p ∈ primesBelow' Q, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := primesBelow' Q)
    (fun 𝔭 h => (hg 𝔭 h).1), Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  calc ∑ 𝔭 ∈ (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p), (1 / (Ideal.absNorm 𝔭 : ℝ))
      ≤ ∑ 𝔭 ∈ (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p), (1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun 𝔭 h => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        have hm := ((mem_sievePrimes Q 𝔭).1 h1).1
        have hpm : ((p : ℕ) : 𝓞 K) ∈ 𝔭 := h2 ▸ (hg 𝔭 h1).2
        have hle := le_absNorm_of_mem (hprime p hp) hm.ne_top hpm
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hle' : (p : ℝ) ≤ Ideal.absNorm 𝔭 := by exact_mod_cast hle
        exact one_div_le_one_div_of_le hp0 hle'
    _ = ((sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p)).card * (1 / (p : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (1 / (p : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : (sievePrimes K Q).filter (fun 𝔭 => g 𝔭 = p) ⊆
            (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭) := by
          intro 𝔭 h
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
          exact Finset.mem_filter.2 ⟨h1, h2 ▸ (hg 𝔭 h1).2⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (card_primes_over_le Q (hprime p hp))
lemma ne_bot_of_mem_sievePrimes (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    𝔭 ≠ ⊥ := by
  intro h
  have hle := ((mem_sievePrimes Q 𝔭).1 h𝔭).2
  rw [h] at hle
  exact span_primorial_ne_bot (K := K) Q (le_bot_iff.1 hle)
theorem absNorm_le_of_mem_sievePrimes (Q : ℝ) {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ∈ sievePrimes K Q) :
    (Ideal.absNorm 𝔭 : ℝ) ≤ Q ^ Module.finrank ℤ (𝓞 K) := by
  obtain ⟨p, hp, hmem⟩ := exists_prime_mem Q h𝔭
  obtain ⟨-, hpQ⟩ := (Finset.mem_filter.1 hp).2
  have hdvd : Ideal.absNorm 𝔭 ∣ p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  have hp0 : 0 < p := (Finset.mem_filter.1 hp).2.1.pos
  have h1 : Ideal.absNorm 𝔭 ≤ p ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd (pow_pos hp0 _) hdvd
  calc (Ideal.absNorm 𝔭 : ℝ) ≤ ((p ^ Module.finrank ℤ (𝓞 K) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (p : ℝ) ^ Module.finrank ℤ (𝓞 K) := by push_cast; rfl
    _ ≤ Q ^ Module.finrank ℤ (𝓞 K) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpQ.le _
theorem prod_injOn (Q : ℝ) :
    Set.InjOn (fun U : Finset (Ideal (𝓞 K)) => ∏ 𝔭 ∈ U, 𝔭) ((sievePrimes K Q).powerset : Set _) := by
  have key : ∀ U U' : Finset (Ideal (𝓞 K)), U ⊆ sievePrimes K Q → U' ⊆ sievePrimes K Q →
      ∏ 𝔭 ∈ U, 𝔭 = ∏ 𝔭 ∈ U', 𝔭 → U ⊆ U' := by
    intro U U' hU hU' he 𝔭 h𝔭
    have hm : 𝔭.IsMaximal := ((mem_sievePrimes Q 𝔭).1 (hU h𝔭)).1
    have hle : ∏ 𝔮 ∈ U, 𝔮 ≤ 𝔭 := Ideal.prod_le_inf.trans (Finset.inf_le h𝔭)
    rw [he] at hle
    obtain ⟨𝔮, h𝔮, hq⟩ := (Ideal.IsPrime.prod_le hm.isPrime).1 hle
    have hqm : 𝔮.IsMaximal := ((mem_sievePrimes Q 𝔮).1 (hU' h𝔮)).1
    rw [← hqm.eq_of_le hm.ne_top hq]
    exact h𝔮
  intro U hU U' hU' he
  have hU1 : U ⊆ sievePrimes K Q := Finset.mem_powerset.1 (Finset.mem_coe.1 hU)
  have hU2 : U' ⊆ sievePrimes K Q := Finset.mem_powerset.1 (Finset.mem_coe.1 hU')
  exact Finset.Subset.antisymm (key U U' hU1 hU2 he) (key U' U hU2 hU1 he.symm)
theorem prod_ne_bot (Q : ℝ) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ sievePrimes K Q) :
    ∏ 𝔭 ∈ U, 𝔭 ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro 𝔭 h𝔭
  rw [Ideal.zero_eq_bot]
  exact ne_bot_of_mem_sievePrimes Q (hU h𝔭)
theorem absNorm_prod_le (Q : ℝ) {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ sievePrimes K Q) :
    (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ) ≤ Q ^ (Module.finrank ℤ (𝓞 K) * U.card) := by
  rw [map_prod, Nat.cast_prod, pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun 𝔭 _ => Nat.cast_nonneg _)
    fun 𝔭 h => absNorm_le_of_mem_sievePrimes Q (hU h)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeICount ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
open Classical in
noncomputable def idealsNormLe (K : Type*) [Field K] [NumberField K] (U : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) ⌊U⌋₊).toFinset).filter (· ≠ ⊥)
open Classical in
def TypeICount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ≤ N ^ (2 * (Fintype.card ι : ℝ) / 3) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → S ⊆ {v | ∀ i, |v i| ≤ N} →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ∑ d ∈ idealsNormLe K U,
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.LatticeCount ===
section
namespace ManinKP.Kai
open Finset
open scoped Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def ip (ν y : ι → ℝ) : ℝ := ∑ i, ν i * y i
lemma linear_eq_ip (f : (ι → ℝ) →ₗ[ℝ] ℝ) (y : ι → ℝ) :
    f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y := by
  conv_lhs => rw [pi_eq_sum_univ y]
  rw [map_sum]
  unfold ip
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; exact mul_comm _ _
theorem exists_support {S : Set (ι → ℝ)} (hS : Convex ℝ S) {x : ι → ℝ} (hx : x ∈ frontier S) :
    ∃ ν : ι → ℝ, ν ≠ 0 ∧ ∀ y ∈ closure S, ip ν y ≤ ip ν x := by
  have hxc : x ∈ closure S := frontier_subset_closure hx
  by_cases hint : (interior S).Nonempty
  · have hxi : x ∉ interior S := hx.2
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.interior isOpen_interior hxi
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f.toLinearMap y
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      obtain ⟨a, ha⟩ := hint
      have := hf a ha
      rw [hfe a, hfe x, h0] at this
      simp [ip] at this
    · intro y hy
      rw [← hS.closure_interior_eq_closure_of_nonempty_interior hint] at hy
      have hcl : IsClosed {z : ι → ℝ | f z ≤ f x} := isClosed_le f.continuous continuous_const
      have hsub : interior S ⊆ {z | f z ≤ f x} := fun a ha => (hf a ha).le
      have := hcl.closure_subset_iff.2 hsub hy
      rw [← hfe, ← hfe]
      exact this
  · have hne : affineSpan ℝ S ≠ ⊤ := fun h =>
      hint ((hS.interior_nonempty_iff_affineSpan_eq_top).2 h)
    obtain ⟨s0, hs0⟩ : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hxc
      exact hxc
    have hlt : (affineSpan ℝ S).direction < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hne ?_
      exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨s0, mem_affineSpan ℝ hs0⟩).1 h
    obtain ⟨f, hf0, hW⟩ := (affineSpan ℝ S).direction.exists_le_ker_of_lt_top hlt
    have hfe : ∀ y, f y = ip (fun i => f (fun j => if i = j then 1 else 0)) y :=
      fun y => linear_eq_ip f y
    have hconst : ∀ y ∈ S, f y = f s0 := fun y hy => by
      have hm : y -ᵥ s0 ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hs0)
      have := hW hm
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this
    have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
    have hcl : IsClosed {z : ι → ℝ | f z = f s0} := isClosed_eq hcont continuous_const
    have hsub : closure S ⊆ {z | f z = f s0} := hcl.closure_subset_iff.2 hconst
    refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro h0
      apply hf0
      refine LinearMap.ext fun y => ?_
      rw [hfe y, h0]
      simp [ip]
    · intro y hy
      rw [← hfe, ← hfe]
      have h1 : f y = f s0 := hsub hy
      have h2 : f x = f s0 := hsub hxc
      rw [h1, h2]
lemma half_close {S : Set (ι → ℝ)} {x x' ν : ι → ℝ} (h : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hx' : x' ∈ closure S) (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1) (ha : 0 < s * ν i)
    (hdom : ∀ j, |ν j| ≤ s * ν i) :
    s * (x' i - x i) ≤ ∑ j ∈ univ.erase i, |x' j - x j| := by
  have h1 := h x' hx'
  have hsplit : ip ν x' - ip ν x =
      ν i * (x' i - x i) + ∑ j ∈ univ.erase i, ν j * (x' j - x j) := by
    unfold ip
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hb : -(∑ j ∈ univ.erase i, ν j * (x' j - x j)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    rw [Finset.mul_sum]
    calc -(∑ j ∈ univ.erase i, ν j * (x' j - x j))
        ≤ |∑ j ∈ univ.erase i, ν j * (x' j - x j)| := neg_le_abs _
      _ ≤ ∑ j ∈ univ.erase i, |ν j * (x' j - x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdom j) (abs_nonneg _)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have key : (s * ν i) * (s * (x' i - x i)) ≤
      (s * ν i) * ∑ j ∈ univ.erase i, |x' j - x j| := by
    have e : (s * ν i) * (s * (x' i - x i)) = ν i * (x' i - x i) := by
      linear_combination (ν i * (x' i - x i)) * hss
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key ha
theorem coord_close {S : Set (ι → ℝ)} {x x' ν ν' : ι → ℝ} (hx : x ∈ closure S)
    (hx' : x' ∈ closure S) (hν : ∀ y ∈ closure S, ip ν y ≤ ip ν x)
    (hν' : ∀ y ∈ closure S, ip ν' y ≤ ip ν' x') (i : ι) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (ha : 0 < s * ν i) (hdom : ∀ j, |ν j| ≤ s * ν i) (ha' : 0 < s * ν' i)
    (hdom' : ∀ j, |ν' j| ≤ s * ν' i) :
    |x i - x' i| ≤ ∑ j ∈ univ.erase i, |x j - x' j| := by
  have h1 := half_close hν hx' i s hs ha hdom
  have h2 := half_close hν' hx i s hs ha' hdom'
  have e : ∑ j ∈ univ.erase i, |x' j - x j| = ∑ j ∈ univ.erase i, |x j - x' j| :=
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [e] at h1
  rw [abs_le]
  rcases hs with rfl | rfl
  · constructor <;> linarith
  · constructor <;> linarith
def CellMeets (S : Set (ι → ℝ)) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, ∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1
def CellClass (S : Set (ι → ℝ)) (i : ι) (s : ℝ) (w : ι → ℤ) : Prop :=
  ∃ x ∈ frontier S, (∀ j, (w j : ℝ) ≤ x j ∧ x j < w j + 1) ∧
    ∃ ν : ι → ℝ, (∀ y ∈ closure S, ip ν y ≤ ip ν x) ∧ 0 < s * ν i ∧ ∀ j, |ν j| ≤ s * ν i
lemma cellClass_close {S : Set (ι → ℝ)} {i : ι} {s : ℝ} (hs : s = 1 ∨ s = -1)
    {w w' : ι → ℤ} (hw : CellClass S i s w) (hw' : CellClass S i s w')
    (hb : ∀ j, j ≠ i → w j = w' j) :
    |w i - w' i| ≤ (Fintype.card ι : ℤ) + 1 := by
  obtain ⟨x, hx, hcx, ν, hν, ha, hd⟩ := hw
  obtain ⟨x', hx', hcx', ν', hν', ha', hd'⟩ := hw'
  have hc := coord_close (frontier_subset_closure hx) (frontier_subset_closure hx') hν hν' i s hs
    ha hd ha' hd'
  have hsum : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (Fintype.card ι : ℝ) := by
    have h1 : ∑ j ∈ univ.erase i, |x j - x' j| ≤ (univ.erase i).card • (1 : ℝ) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have e : (w j : ℝ) = w' j := by rw [hb j hji]
      obtain ⟨a1, a2⟩ := hcx j
      obtain ⟨b1, b2⟩ := hcx' j
      rw [abs_le]; constructor <;> linarith
    rw [nsmul_eq_mul, mul_one] at h1
    have h2 : ((univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Finset.card_erase_le).trans (le_of_eq Finset.card_univ)
    linarith
  have key : |((w i - w' i : ℤ) : ℝ)| ≤ (Fintype.card ι : ℝ) + 1 := by
    obtain ⟨a1, a2⟩ := hcx i
    obtain ⟨b1, b2⟩ := hcx' i
    rw [abs_le] at hc ⊢
    push_cast
    constructor <;> linarith [hc.1, hc.2]
  rw [← Int.cast_abs] at key
  exact_mod_cast key
theorem card_cellMeets_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    {w : ι → ℤ | CellMeets S w}.Finite ∧
    {w : ι → ℤ | CellMeets S w}.ncard ≤
      2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) := by
  classical
  set n := Fintype.card ι with hn
  set M : ℕ := ⌈N⌉₊ with hM
  have hcl : ∀ x ∈ closure S, ∀ i, |x i| ≤ N := by
    intro x hx i
    have hc : IsClosed {y : ι → ℝ | |y i| ≤ N} :=
      isClosed_le ((continuous_apply i).abs) continuous_const
    exact hc.closure_subset_iff.2 (fun y hy => hN y hy i) hx
  have hNM : N ≤ (M : ℝ) := Nat.le_ceil N
  let B : Finset (ι → ℤ) := Fintype.piFinset fun _ => Icc (-(M : ℤ) - 1) M
  have hsub : ∀ w, CellMeets S w → w ∈ B := by
    rintro w ⟨x, hx, hc⟩
    rw [Fintype.mem_piFinset]
    intro j
    have h1 := hcl x (frontier_subset_closure hx) j
    rw [abs_le] at h1
    obtain ⟨a1, a2⟩ := hc j
    rw [Finset.mem_Icc]
    constructor
    · have : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (w j : ℝ) := by push_cast; linarith
      exact_mod_cast this.le
    · have : (w j : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  let W := B.filter (CellMeets S)
  have hset : {w | CellMeets S w} = (W : Set (ι → ℤ)) :=
    Set.ext fun w => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hsub w h, h⟩),
      fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩
  refine ⟨hset ▸ W.finite_toSet, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  let P : Finset (ι × ℝ) := univ ×ˢ {1, -1}
  have hcover : W ⊆ P.biUnion fun p => W.filter (CellClass S p.1 p.2) := by
    intro w hw
    obtain ⟨x, hx, hc⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨ν, hν0, hν⟩ := exists_support hS hx
    obtain ⟨j0, hj0⟩ : ∃ j, ν j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hν0 (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => |ν j|) ⟨j0, mem_univ _⟩
    have hpos : 0 < |ν i| := lt_of_lt_of_le (abs_pos.2 hj0) (hi j0 (mem_univ _))
    obtain ⟨s, hs, hsabs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ν i = |ν i| := by
      rcases le_or_gt 0 (ν i) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    rw [Finset.mem_biUnion]
    refine ⟨(i, s), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨mem_univ _, ?_⟩
      rcases hs with rfl | rfl <;> simp
    · rw [Finset.mem_filter]
      refine ⟨hw, x, hx, hc, ν, hν, ?_, ?_⟩
      · rw [hsabs]; exact hpos
      · intro j; rw [hsabs]; exact hi j (mem_univ _)
  have hclass : ∀ p ∈ P,
      (W.filter (CellClass S p.1 p.2)).card ≤ (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by
    rintro ⟨i, s⟩ hp
    have hs : s = 1 ∨ s = -1 := by
      have := (Finset.mem_product.1 hp).2
      simpa using this
    let C := W.filter (CellClass S i s)
    let f : (ι → ℤ) → (ι → ℤ) := fun w => Function.update w i 0
    let T : Finset (ι → ℤ) :=
      Fintype.piFinset fun j => if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M
    have hf : ∀ w ∈ C, f w ∈ T := by
      intro w hw
      have hwB : w ∈ B := (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
      rw [Fintype.mem_piFinset] at hwB ⊢
      intro j
      by_cases hj : j = i
      · subst hj; simp [f]
      · simp only [f, Function.update_of_ne hj, if_neg hj]; exact hwB j
    have hbase : ∀ w w', f w = f w' → ∀ j, j ≠ i → w j = w' j := by
      intro w w' h j hj
      have := congrFun h j
      simpa [f, Function.update_of_ne hj] using this
    have hfib : ∀ b ∈ T, (C.filter fun w => f w = b).card ≤ 2 * n + 3 := by
      intro b _
      rcases (C.filter fun w => f w = b).eq_empty_or_nonempty with h | ⟨w0, hw0⟩
      · rw [h]; simp
      · have hw0' := Finset.mem_filter.1 hw0
        have hcl0 : CellClass S i s w0 := (Finset.mem_filter.1 hw0'.1).2
        calc (C.filter fun w => f w = b).card
            ≤ (Icc (w0 i - ((n : ℤ) + 1)) (w0 i + ((n : ℤ) + 1))).card := by
              refine Finset.card_le_card_of_injOn (fun w => w i) ?_ ?_
              · intro w hw
                have hw' := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have hclw : CellClass S i s w := (Finset.mem_filter.1 hw'.1).2
                have hcl := cellClass_close hs hclw hcl0
                  (hbase w w0 (hw'.2.trans hw0'.2.symm))
                rw [abs_le] at hcl
                rw [Finset.mem_coe, Finset.mem_Icc]
                constructor <;> linarith [hcl.1, hcl.2]
              · intro w hw w' hw' he
                have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
                have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
                funext j
                by_cases hj : j = i
                · subst hj; exact he
                · exact hbase w w' (h1.2.trans h2.2.symm) j hj
          _ = 2 * n + 3 := by rw [Int.card_Icc]; omega
    have hT : T.card = (2 * M + 2) ^ (n - 1) := by
      rw [Fintype.card_piFinset]
      have hc : ∀ j, (if j = i then ({0} : Finset ℤ) else Icc (-(M : ℤ) - 1) M).card =
          if j = i then 1 else 2 * M + 2 := by
        intro j
        split_ifs
        · simp
        · rw [Int.card_Icc]; omega
      simp_rw [hc]
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_pos rfl, one_mul,
        Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj)),
        Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    have := Finset.card_le_mul_card_image_of_maps_to hf (2 * n + 3) hfib
    rw [hT] at this
    exact this
  have hP : P.card = n * 2 := by
    rw [Finset.card_product, Finset.card_univ, Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)]
  calc W.card ≤ (P.biUnion fun p => W.filter (CellClass S p.1 p.2)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ p ∈ P, (W.filter (CellClass S p.1 p.2)).card := Finset.card_biUnion_le
    _ ≤ P.card • ((2 * n + 3) * (2 * M + 2) ^ (n - 1)) := Finset.sum_le_card_nsmul _ _ _ hclass
    _ = 2 * n * (2 * n + 3) * (2 * M + 2) ^ (n - 1) := by rw [smul_eq_mul, hP]; ring
theorem abs_ncard_int_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S}.ncard : ℕ) : ℝ) - MeasureTheory.volume.real S| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) * (2 * ⌈N⌉₊ + 2) ^ (Fintype.card ι - 1) :
        ℕ) : ℝ) := by
  classical
  set M : ℕ := ⌈N⌉₊
  have hNM : N ≤ (M : ℝ) := Nat.le_ceil N
  let cell (w : ι → ℤ) : Set (ι → ℝ) := Set.univ.pi fun i => Set.Ico (w i : ℝ) (w i + 1)
  have hcell_meas : ∀ w, MeasurableSet (cell w) :=
    fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hcell_vol : ∀ w, MeasureTheory.volume (cell w) = 1 := by
    intro w
    simp [cell, Real.volume_pi_Ico]
  have hcell_disj : Pairwise fun w w' : ι → ℤ => Disjoint (cell w) (cell w') := by
    intro w w' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    funext i
    have h1 := hx i (Set.mem_univ i)
    have h2 := hx' i (Set.mem_univ i)
    simp only [Set.mem_Ico] at h1 h2
    have hlt1 : (w i : ℝ) < (w' i : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
    have hlt2 : (w' i : ℝ) < (w i : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
    have hi1 : w i < w' i + 1 := by exact_mod_cast hlt1
    have hi2 : w' i < w i + 1 := by exact_mod_cast hlt2
    omega
  have hcell_self : ∀ w : ι → ℤ, (fun i => (w i : ℝ)) ∈ cell w := by
    intro w i _; simp
  let B : Finset (ι → ℤ) := Fintype.piFinset fun _ => Icc (-(M : ℤ) - 1) M
  have hmemB : ∀ x ∈ S, (fun i => ⌊x i⌋) ∈ B := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h1 := abs_le.mp (hN x hx i)
    rw [Finset.mem_Icc]
    constructor
    · have : (-(M : ℤ) - 1 : ℝ) < (⌊x i⌋ : ℝ) := by
        push_cast; linarith [Int.lt_floor_add_one (x i)]
      exact_mod_cast this.le
    · have : (⌊x i⌋ : ℝ) ≤ (M : ℝ) := (Int.floor_le (x i)).trans (h1.2.trans hNM)
      exact_mod_cast this
  let In : Finset (ι → ℤ) := B.filter fun w => cell w ⊆ S
  let Bd : Finset (ι → ℤ) := B.filter (CellMeets S)
  have hIn_disj_Bd : ∀ w ∈ B, (cell w ∩ S).Nonempty → w ∈ In ∨ w ∈ Bd := by
    intro w hw ⟨x, hxcell, hxS⟩
    by_cases hsub : cell w ⊆ S
    · exact Or.inl (Finset.mem_filter.mpr ⟨hw, hsub⟩)
    · right
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      obtain ⟨y, hycell, hyS⟩ := Set.not_subset.mp hsub
      have hconn : IsPreconnected (cell w) :=
        (convex_pi fun _ _ => convex_Ico (w _ : ℝ) (w _ + 1)).isPreconnected
      by_contra hnot
      have hdisj : Disjoint (cell w) (frontier S) := by
        rw [Set.disjoint_left]
        intro z hzcell hzf
        exact hnot ⟨z, hzf, fun i => hzcell i (Set.mem_univ i)⟩
      have hcov : cell w ⊆ interior S ∪ (closure S)ᶜ := by
        intro z hz
        by_cases hcl : z ∈ closure S
        · left
          by_contra hni
          exact Set.disjoint_left.mp hdisj hz ⟨hcl, hni⟩
        · exact Or.inr hcl
      have hxint : x ∈ cell w ∩ interior S := by
        refine ⟨hxcell, ?_⟩
        by_contra hni
        exact Set.disjoint_left.mp hdisj hxcell ⟨subset_closure hxS, hni⟩
      have hyext : y ∈ cell w ∩ (closure S)ᶜ := by
        refine ⟨hycell, ?_⟩
        intro hcl
        have hni : y ∉ interior S := fun hi => hyS (interior_subset hi)
        exact Set.disjoint_left.mp hdisj hycell ⟨hcl, hni⟩
      obtain ⟨z, _, hzint, hzext⟩ := hconn (interior S) (closure S)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl hcov ⟨x, hxint⟩ ⟨y, hyext⟩
      exact hzext (subset_closure (interior_subset hzint))
  have hS_sub_union : S ⊆ ⋃ w ∈ (In ∪ Bd), cell w := by
    intro x hx
    let w : ι → ℤ := fun i => ⌊x i⌋
    have hxcell : x ∈ cell w := fun i _ =>
      ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
    have hwB : w ∈ B := hmemB x hx
    have hmem : w ∈ In ∪ Bd := by
      rcases hIn_disj_Bd w hwB ⟨x, hxcell, hx⟩ with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    exact Set.mem_biUnion hmem hxcell
  have hIn_sub_S : (⋃ w ∈ In, cell w) ⊆ S := by
    intro x hx
    obtain ⟨w, hw, hxcell⟩ := Set.mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hw).2 hxcell
  have hvol_union : ∀ T : Finset (ι → ℤ),
      MeasureTheory.volume (⋃ w ∈ T, cell w) = (T.card : ENNReal) := by
    intro T
    rw [MeasureTheory.measure_biUnion_finset (fun w _ w' _ h => hcell_disj h) (fun w _ => hcell_meas w)]
    simp [hcell_vol]
  have hvol_lo : (In.card : ℝ) ≤ MeasureTheory.volume.real S := by
    have h1 : MeasureTheory.volume (⋃ w ∈ In, cell w) ≤ MeasureTheory.volume S :=
      MeasureTheory.measure_mono hIn_sub_S
    rw [hvol_union] at h1
    have hfin : MeasureTheory.volume S ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono hS_sub_union)
      rw [hvol_union]; exact ENNReal.natCast_ne_top _
    rw [MeasureTheory.measureReal_def]
    exact (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) hfin).mpr h1 |>.trans_eq' (by simp)
  have hvol_hi : MeasureTheory.volume.real S ≤ (In.card : ℝ) + (Bd.card : ℝ) := by
    have h1 : MeasureTheory.volume S ≤ MeasureTheory.volume (⋃ w ∈ (In ∪ Bd), cell w) :=
      MeasureTheory.measure_mono hS_sub_union
    rw [hvol_union] at h1
    have h2 : MeasureTheory.volume.real S ≤ ((In ∪ Bd).card : ℝ) := by
      rw [MeasureTheory.measureReal_def]
      simpa using (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h1)
        (ENNReal.natCast_ne_top _)).mpr h1
    have h3 : ((In ∪ Bd).card : ℝ) ≤ (In.card : ℝ) + (Bd.card : ℝ) := by
      exact_mod_cast Finset.card_union_le In Bd
    exact h2.trans h3
  let Spts : Finset (ι → ℤ) := B.filter fun w => (fun i => (w i : ℝ)) ∈ S
  have hSpts_eq : {v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S} = (Spts : Set (ι → ℤ)) := by
    ext v
    simp only [Spts, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · intro hv
      refine ⟨?_, hv⟩
      have := hmemB (fun i => (v i : ℝ)) hv
      simpa using this
    · exact fun h => h.2
  have hIn_sub_Spts : In ⊆ Spts := by
    intro w hw
    obtain ⟨hwB, hsub⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwB, hsub (hcell_self w)⟩
  have hSpts_sub_union : Spts ⊆ In ∪ Bd := by
    intro w hw
    obtain ⟨hwB, hwS⟩ := Finset.mem_filter.mp hw
    rcases hIn_disj_Bd w hwB ⟨fun i => (w i : ℝ), hcell_self w, hwS⟩ with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  have hcnt_lo : (In.card : ℝ) ≤ (Spts.card : ℝ) := by exact_mod_cast Finset.card_le_card hIn_sub_Spts
  have hcnt_hi : (Spts.card : ℝ) ≤ (In.card : ℝ) + (Bd.card : ℝ) := by
    have h1 : Spts.card ≤ (In ∪ Bd).card := Finset.card_le_card hSpts_sub_union
    have h2 : (In ∪ Bd).card ≤ In.card + Bd.card := Finset.card_union_le In Bd
    exact_mod_cast h1.trans h2
  have hBd_le : Bd.card ≤ {w : ι → ℤ | CellMeets S w}.ncard := by
    obtain ⟨hfin, _⟩ := card_cellMeets_le hS hN
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun w hw => (Finset.mem_filter.mp hw).2) hfin
  obtain ⟨_, hcard⟩ := card_cellMeets_le hS hN
  rw [hSpts_eq, Set.ncard_coe_finset]
  have habs : |(Spts.card : ℝ) - MeasureTheory.volume.real S| ≤ (Bd.card : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact habs.trans (by exact_mod_cast hBd_le.trans hcard)
theorem abs_ncard_coset_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (r : ι → ℤ) {R : ℝ}
    (hR : ∀ i, |(r i : ℝ)| ≤ R) :
    |(({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) -
        MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι| ≤
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + R) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let g : (ι → ℝ) → (ι → ℝ) := fun y i => (r i : ℝ) + m * y i
  let S' : Set (ι → ℝ) := g ⁻¹' S
  have hS' : Convex ℝ S' := by
    intro x hx y hy a b ha hb hab
    show g (a • x + b • y) ∈ S
    have e : g (a • x + b • y) = a • g x + b • g y := by
      funext i
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(r i : ℝ)) * hab
    rw [e]
    exact hS hx hy ha hb hab
  have hN' : ∀ y ∈ S', ∀ i, |y i| ≤ (N + R) / m := by
    intro y hy i
    have h1 : |(r i : ℝ) + m * y i| ≤ N := hN _ hy i
    have h2 := hR i
    rw [le_div_iff₀ hm']
    have e1 : |y i| * m = |(m : ℝ) * y i| := by rw [abs_mul, abs_of_pos hm', mul_comm]
    have e2 : (m : ℝ) * y i = ((r i : ℝ) + m * y i) - r i := by ring
    rw [e1, e2]
    calc |((r i : ℝ) + m * y i) - r i| ≤ |(r i : ℝ) + m * y i| + |(r i : ℝ)| := abs_sub _ _
      _ ≤ N + R := add_le_add h1 h2
  have hkey := abs_ncard_int_sub_volume_le hS' hN'
  have hpre : S' = (fun y : ι → ℝ => (m : ℝ) • y) ⁻¹'
      ((fun z => (fun i => (r i : ℝ)) + z) ⁻¹' S) := rfl
  have hvol : MeasureTheory.volume.real S' =
      MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hpre,
      MeasureTheory.Measure.addHaar_preimage_smul MeasureTheory.volume hm'.ne',
      MeasureTheory.measure_preimage_add, Module.finrank_fintype_fun_eq_card,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
      div_eq_inv_mul]
  let h : (ι → ℤ) → (ι → ℤ) := fun u i => r i + m * u i
  have hinj : Function.Injective h := by
    intro u u' e
    funext i
    have := congrFun e i
    simp only [h] at this
    have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hmz (by linarith)
  have hset : {v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i} =
      h '' {u : ι → ℤ | (fun i => (u i : ℝ)) ∈ S'} := by
    ext v
    constructor
    · rintro ⟨hv, hd⟩
      choose u hu using hd
      have hvu : ∀ i, v i = r i + m * u i := fun i => by linarith [hu i]
      refine ⟨u, ?_, funext fun i => (hvu i).symm⟩
      show g (fun i => (u i : ℝ)) ∈ S
      have e : g (fun i => (u i : ℝ)) = fun i => (v i : ℝ) := by
        funext i
        simp only [g]
        rw [hvu i]
        push_cast
        ring
      rw [e]
      exact hv
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, fun i => ⟨u i, by simp only [h]; ring⟩⟩
      have e : (fun i => ((h u i : ℤ) : ℝ)) = g (fun i => (u i : ℝ)) := by
        funext i
        simp only [h, g]
        push_cast
        ring
      rw [e]
      exact hu
  rw [hset, Set.ncard_image_of_injective _ hinj, ← hvol]
  exact hkey
open Classical in
theorem abs_card_periodic_sub_volume_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) {N : ℝ}
    (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) (m : ℕ) (hm : 0 < m) (A : (ι → ℤ) → Prop)
    (hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD m]) → (A x ↔ A y)) :
    |((((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
          fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v).card : ℕ) : ℝ) -
        (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
          (MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι)| ≤
      (((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A).card : ℝ) *
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  set B : Finset (ι → ℤ) := Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋ with hB
  set Rs : Finset (ι → ℤ) := (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m).filter A with hRs
  set E : ℕ := 2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
    (2 * ⌈(N + m) / m⌉₊ + 2) ^ (Fintype.card ι - 1)
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hinB : ∀ v : ι → ℤ, (fun i => (v i : ℝ)) ∈ S → v ∈ B := by
    intro v hv
    rw [hB, Fintype.mem_piFinset]
    intro i
    have h := hN _ hv i
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have : (-(N : ℝ)) ≤ (v i : ℝ) := h.1
      have h2 : -⌊N⌋ ≤ v i := by
        rw [neg_le]
        apply Int.le_floor.2
        push_cast
        linarith
      exact h2
    · exact Int.le_floor.2 h.2
  let cos : (ι → ℤ) → Finset (ι → ℤ) := fun r =>
    B.filter fun v => (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i
  have hcos : ∀ r, ((cos r).card : ℝ) =
      (({v : ι → ℤ | (fun i => (v i : ℝ)) ∈ S ∧ ∀ i, (m : ℤ) ∣ v i - r i}.ncard : ℕ) : ℝ) := by
    intro r
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [cos, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hinB v h.1, h⟩⟩
  have hres : ∀ v : ι → ℤ, ∃ r ∈ (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) m),
      ∀ i, (m : ℤ) ∣ v i - r i := by
    intro v
    refine ⟨fun i => v i % m, ?_, fun i => ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hmz.ne', Int.emod_lt_of_pos _ hmz⟩
    · exact ⟨v i / m, by show v i - v i % (m : ℤ) = (m : ℤ) * (v i / m); rw [Int.emod_def]; ring⟩
  have hunion : B.filter (fun v => (fun i => (v i : ℝ)) ∈ S ∧ A v) = Rs.biUnion cos := by
    ext v
    simp only [hRs, Finset.mem_filter, Finset.mem_biUnion, cos]
    constructor
    · rintro ⟨hvB, hvS, hvA⟩
      obtain ⟨r, hr, hd⟩ := hres v
      exact ⟨r, ⟨hr, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).1 hvA⟩, hvB, hvS, hd⟩
    · rintro ⟨r, ⟨hr, hrA⟩, hvB, hvS, hd⟩
      exact ⟨hvB, hvS, (hA v r fun i => (Int.modEq_iff_dvd.2 (hd i)).symm).2 hrA⟩
  have hdisj : (Rs : Set (ι → ℤ)).PairwiseDisjoint cos := by
    intro r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    apply hne
    have hr1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).1
    have hr2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).1
    rw [Fintype.mem_piFinset] at hr1 hr2
    funext i
    have d1 := (Finset.mem_filter.1 hv).2.2 i
    have d2 := (Finset.mem_filter.1 hv').2.2 i
    have hc : r i ≡ r' i [ZMOD m] :=
      (Int.modEq_iff_dvd.2 d1).trans (Int.modEq_iff_dvd.2 d2).symm
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.1 (hr2 i)
    unfold Int.ModEq at hc
    rwa [Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at hc
  rw [hunion, Finset.card_biUnion hdisj]
  push_cast
  set V : ℝ := MeasureTheory.volume.real S / (m : ℝ) ^ Fintype.card ι
  calc |∑ r ∈ Rs, ((cos r).card : ℝ) - (Rs.card : ℝ) * V|
      = |∑ r ∈ Rs, (((cos r).card : ℝ) - V)| := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Rs, |((cos r).card : ℝ) - V| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Rs, (E : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 := (Finset.mem_filter.1 hr).1
        rw [Fintype.mem_piFinset] at hr1
        rw [hcos r]
        have hb : ∀ i, |(r i : ℝ)| ≤ (m : ℝ) := by
          intro i
          obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hr1 i)
          have a1' : (0 : ℝ) ≤ r i := by exact_mod_cast a1
          have a2' : (r i : ℝ) ≤ m := by exact_mod_cast a2.le
          rw [abs_of_nonneg a1']
          exact a2'
        exact abs_ncard_coset_sub_volume_le hS hN m hm r hb
    _ = (Rs.card : ℝ) * (E : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerCosetCount ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma card_grid_filter_eq (M : ℕ) (A : (ι → ℤ) → Prop) [DecidablePred A] :
    ((grid ι M).filter (fun u => A (fun i => (u i : ℤ)))).card =
      ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter A).card := by
  refine Finset.card_bij (fun u _ => fun i => (u i : ℤ)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨?_, hu.2⟩
    have h1 := hu.1
    rw [grid, Fintype.mem_piFinset] at h1
    rw [Fintype.mem_piFinset]
    intro i
    have := Finset.mem_range.1 (h1 i)
    exact Finset.mem_Ico.2 ⟨by positivity, by exact_mod_cast this⟩
  · intro u _ u' _ h
    funext i
    have := congrFun h i
    exact_mod_cast this
  · intro v hv
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    refine ⟨fun i => (v i).toNat, ?_, ?_⟩
    · rw [Finset.mem_filter, grid, Fintype.mem_piFinset]
      have he : (fun i => (((v i).toNat : ℕ) : ℤ)) = v := by
        funext i
        exact Int.toNat_of_nonneg (Finset.mem_Ico.1 (hv.1 i)).1
      refine ⟨fun i => ?_, by rw [he]; exact hv.2⟩
      have := Finset.mem_Ico.1 (hv.1 i)
      rw [Finset.mem_range]
      omega
    · funext i
      exact Int.toNat_of_nonneg (Finset.mem_Ico.1 (hv.1 i)).1
open Classical in
theorem abs_card_coset_sublattice_sub_le (Λ : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M)
    (hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ) (v₀ : ι → ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    {N : ℝ} (hN : ∀ x ∈ S, ∀ i, |x i| ≤ N) :
    |((((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
          fun v => (fun i => (v i : ℝ)) ∈ S ∧ v - v₀ ∈ Λ).card : ℕ) : ℝ) -
        MeasureTheory.volume.real S / (Λ.index : ℝ)| ≤
      ((M : ℝ) ^ Fintype.card ι / (Λ.index : ℝ)) *
      ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
        (2 * ⌈(N + M) / M⌉₊ + 2) ^ (Fintype.card ι - 1) : ℕ) : ℝ) := by
  have hA : ∀ x y : ι → ℤ, (∀ i, x i ≡ y i [ZMOD M]) → (x - v₀ ∈ Λ ↔ y - v₀ ∈ Λ) := by
    intro x y hxy
    have hd : ∀ i, (M : ℤ) ∣ x i - y i := fun i => Int.ModEq.dvd (hxy i).symm
    choose w hw using hd
    have hmem : x - y ∈ Λ := by
      have : x - y = (M : ℤ) • w := by
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact hw i
      rw [this]
      exact hΛ w
    constructor
    · intro h
      have := Λ.sub_mem h hmem
      rwa [show x - v₀ - (x - y) = y - v₀ by abel] at this
    · intro h
      have := Λ.add_mem h hmem
      rwa [show y - v₀ + (x - y) = x - v₀ by abel] at this
  have hP := abs_card_periodic_sub_volume_le hS hN M hM (fun v => v - v₀ ∈ Λ) hA
  have hρ0 := card_grid_coset Λ M hM hΛ v₀
  have hρ : ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter
      (fun v => v - v₀ ∈ Λ)).card * Λ.index = M ^ Fintype.card ι := by
    rw [← card_grid_filter_eq M (fun v => v - v₀ ∈ Λ)]
    convert hρ0 using 3
  set ρ := ((Fintype.piFinset fun _ : ι => Ico (0 : ℤ) M).filter
    (fun v => v - v₀ ∈ Λ)).card
  have hρr : (ρ : ℝ) * (Λ.index : ℝ) = (M : ℝ) ^ Fintype.card ι := by exact_mod_cast hρ
  have hI : (Λ.index : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hρr
    have : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast hM) _
    linarith
  have hMn : (M : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  have e1 : (ρ : ℝ) = (M : ℝ) ^ Fintype.card ι / (Λ.index : ℝ) := by
    field_simp
    linarith
  have e2 : (ρ : ℝ) * (MeasureTheory.volume.real S / (M : ℝ) ^ Fintype.card ι) =
      MeasureTheory.volume.real S / (Λ.index : ℝ) := by
    rw [e1]
    field_simp
  rw [e2, e1] at hP
  convert hP using 4
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerMinorCore ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
open Classical in
theorem norm_sum_cram_eC_le (Q : ℝ) (hQ : 1 ≤ Q) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (N : ℝ) (S : Set (ι → ℝ)) (θ : ι → ℝ) (L : ℕ) (X : ℝ)
    (hX : Q ^ (Module.finrank ℤ (𝓞 K) * L) ≤ X) :
    ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖ ≤
      cramW K Q * (∑ 𝔡 ∈ idealsNormLe K X,
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖ +
        ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
          (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ)) := by
  set B := boxPts N S 1 0
  set P := sievePrimes K Q
  set E : Ideal (𝓞 K) → (ι → ℤ) → Prop := fun 𝔭 v => pt β v ∈ 𝔭 * a
  set f : (ι → ℤ) → ℂ := fun v => eC (dot θ v)
  have hW := cramW_nonneg (K := K) Q
  have h1 : ∑ v ∈ B, (cram Q β v : ℂ) * f v =
      (cramW K Q : ℂ) * ∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [cram_eq]
    have hs := sifted_iff Q ha β v
    by_cases h : Sifted Q a (pt β v)
    · have h2 : ∀ 𝔭 ∈ P, ¬ E 𝔭 v := hs.1 h
      rw [if_pos h, if_pos h2]
    · have h2 : ¬ ∀ 𝔭 ∈ P, ¬ E 𝔭 v := fun h' => h (hs.2 h')
      rw [if_neg h, if_neg h2]
      simp
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW]
  refine mul_le_mul_of_nonneg_left ?_ hW
  set Main := ∑ U ∈ P.powerset, (if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
    ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v
  have hrem := sieve_complex_remainder B f P E L
  have hnf : ∀ v, ‖f v‖ = 1 := fun v => norm_eC _
  simp only [hnf, Finset.sum_const, nsmul_eq_mul, mul_one] at hrem
  have hmain : ‖Main‖ ≤ ∑ 𝔡 ∈ idealsNormLe K X,
      ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
    have hT : ∀ U ∈ P.powerset, ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v =
        ∑ v ∈ B.filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a), f v := by
      intro U hU
      have hUm : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h =>
        ((mem_sievePrimes Q 𝔭).1 (Finset.mem_powerset.1 hU h)).1
      refine Finset.sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl
      rw [mem_prod_mul_iff U hUm a]
      exact ⟨fun h => ⟨pt_mem β v, h⟩, fun h => h.2⟩
    calc ‖Main‖ ≤ ∑ U ∈ P.powerset, ‖(if U.card ≤ L then (-1 : ℂ) ^ U.card else 0) *
          ∑ v ∈ B.filter (fun v => ∀ p ∈ U, E p v), f v‖ := norm_sum_le _ _
      _ ≤ ∑ U ∈ P.powerset.filter (fun U => U.card ≤ L),
          ‖∑ v ∈ B.filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a), f v‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun U hU => ?_
          rw [hT U hU, norm_mul]
          split_ifs
          · rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
          · rw [norm_zero, zero_mul]
      _ = ∑ 𝔡 ∈ (P.powerset.filter (fun U => U.card ≤ L)).image (fun U => ∏ 𝔭 ∈ U, 𝔭),
          ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
          rw [Finset.sum_image]
          intro U hU U' hU' he
          exact prod_injOn Q (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hU)).1)
            (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hU')).1) he
      _ ≤ ∑ 𝔡 ∈ idealsNormLe K X, ‖∑ v ∈ B.filter (fun v => pt β v ∈ 𝔡 * a), f v‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
          intro 𝔡 h𝔡
          obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h𝔡
          obtain ⟨hUP, hUL⟩ := Finset.mem_filter.1 hU
          have hsub := Finset.mem_powerset.1 hUP
          unfold idealsNormLe
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨?_, prod_ne_bot Q hsub⟩
          show Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) ≤ ⌊X⌋₊
          apply Nat.le_floor
          calc (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ)
              ≤ Q ^ (Module.finrank ℤ (𝓞 K) * U.card) := absNorm_prod_le Q hsub
            _ ≤ Q ^ (Module.finrank ℤ (𝓞 K) * L) := by
                exact pow_le_pow_right₀ hQ (Nat.mul_le_mul_left _ hUL)
            _ ≤ X := hX
  calc ‖∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v‖
      ≤ ‖∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v - Main‖ + ‖Main‖ := by
        have := norm_add_le (∑ v ∈ B.filter (fun v => ∀ 𝔭 ∈ P, ¬ E 𝔭 v), f v - Main) Main
        rwa [sub_add_cancel] at this
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add hmain hrem
lemma volume_real_box (N : ℝ) (hN : 0 ≤ N) :
    MeasureTheory.volume.real {x : ι → ℝ | ∀ i, |x i| ≤ N} = (2 * N) ^ Fintype.card ι := by
  have hset : {x : ι → ℝ | ∀ i, |x i| ≤ N} = Set.Icc (fun _ => -N) (fun _ => N) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [hset, MeasureTheory.measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ N - -N)]
  rw [Finset.prod_const, Finset.card_univ]
  ring_nf
open Classical in
theorem card_boxPts_filter_mem_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {N : ℝ} (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : S ⊆ {v | ∀ i, |v i| ≤ N})
    (𝔡 : Ideal (𝓞 K)) (h𝔡 : 𝔡 ≠ ⊥) :
    (((boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a)).card : ℝ) ≤
      (2 * N) ^ Fintype.card ι / (Ideal.absNorm 𝔡 : ℝ) +
        ((Ideal.absNorm 𝔡 : ℝ) ^ Fintype.card ι / (Ideal.absNorm 𝔡 : ℝ)) *
        ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) *
          (2 * ⌈(N + (Ideal.absNorm 𝔡 : ℕ)) / (Ideal.absNorm 𝔡 : ℕ)⌉₊ + 2) ^
            (Fintype.card ι - 1) : ℕ) : ℝ) := by
  set M : ℕ := Ideal.absNorm 𝔡 with hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun h => h𝔡 (Ideal.absNorm_eq_zero_iff.1 h))
  set Λ := siftLattice β 1 𝔡
  have hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ := fun w => by
    have := absNorm_smul_mem_siftLattice β 1 𝔡 w
    rwa [one_mul] at this
  have hidx : Λ.index = M := by
    rw [siftLattice_index ha β 1 𝔡, one_pow, one_mul]
  set Bx : Set (ι → ℝ) := {x | ∀ i, |x i| ≤ N}
  have hconv : Convex ℝ Bx := by
    have : Bx = Set.Icc (fun _ => -N) (fun _ => N) := by
      ext x
      simp only [Bx, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [this]
    exact convex_Icc _ _
  have hcnt := abs_card_coset_sublattice_sub_le Λ M hM0 hΛ 0 hconv (N := N) (fun x hx => hx)
  rw [hidx, volume_real_box N hN] at hcnt
  have hsub : (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a) ⊆
      (Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ Bx ∧ v - 0 ∈ Λ) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvB, hvd⟩ := hv
    unfold boxPts at hvB
    rw [Finset.mem_filter] at hvB ⊢
    refine ⟨hvB.1, hS hvB.2.1, ?_⟩
    rw [sub_zero, mem_siftLattice]
    have e : Ideal.span {((1 : ℕ) : 𝓞 K)} * 𝔡 * a = 𝔡 * a := by
      rw [Nat.cast_one, Ideal.span_singleton_one, Ideal.top_mul]
    rw [e]
    exact hvd
  have hle : (((boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a)).card : ℝ) ≤
      (((Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ Bx ∧ v - 0 ∈ Λ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h3 := sub_le_iff_le_add'.1 (abs_le.1 hcnt).2
  refine hle.trans (le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)))
  all_goals first | rfl | (congr 2; done) | (congr 1; done) | (congr 3; done) |
    (push_cast; ring) | simp
lemma err_le (n M : ℕ) (N : ℝ) (hM : 1 ≤ M) (hMN : (M : ℝ) ≤ N) :
    ((M : ℝ) ^ n / (M : ℝ)) *
      ((2 * n * (2 * n + 3) * (2 * ⌈(N + (M : ℕ)) / (M : ℕ)⌉₊ + 2) ^ (n - 1) : ℕ) : ℝ) ≤
      (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : (M : ℝ) ^ n / (M : ℝ) = (M : ℝ) ^ (n - 1) := by
    rw [div_eq_iff hM0.ne', ← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  push_cast
  have hc : (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) ≤ (N + M) / M + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by linarith) hM0.le)).le
  have hNM : (N + M) / M ≤ 2 * N / M := by
    rw [div_le_div_iff_of_pos_right hM0]; linarith
  have h4 : (4 : ℝ) ≤ 4 * N / M := by
    rw [le_div_iff₀ hM0]; linarith
  have hb : 2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2 ≤ 8 * N / M := by
    have : 2 * N / M + 2 * N / M = 4 * N / M := by ring
    have : 8 * N / M = 4 * N / M + 4 * N / M := by ring
    nlinarith
  have hb0 : (0 : ℝ) ≤ 2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2 := by positivity
  calc (M : ℝ) ^ (n - 1) * (2 * n * (2 * n + 3) *
        (2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2) ^ (n - 1))
      = (2 * n * (2 * n + 3) : ℝ) *
        ((M : ℝ) * (2 * (⌈(N + (M : ℝ)) / (M : ℝ)⌉₊ : ℝ) + 2)) ^ (n - 1) := by
        rw [mul_pow]; ring
    _ ≤ (2 * n * (2 * n + 3) : ℝ) * ((M : ℝ) * (8 * N / M)) ^ (n - 1) := by
        gcongr
    _ = (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1) := by
        congr 2
        field_simp
open Classical in
theorem card_sievePrimes_le (Q : ℝ) :
    (sievePrimes K Q).card ≤ Module.finrank ℤ (𝓞 K) * (primesBelow' Q).card := by
  have hsub : sievePrimes K Q ⊆ (primesBelow' Q).biUnion
      (fun p => (sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)) := by
    intro 𝔭 h𝔭
    obtain ⟨p, hp, hmem⟩ := exists_prime_mem Q h𝔭
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨h𝔭, hmem⟩⟩
  calc (sievePrimes K Q).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ primesBelow' Q, ((sievePrimes K Q).filter (fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ primesBelow' Q, Module.finrank ℤ (𝓞 K) := Finset.sum_le_sum fun p hp =>
        card_primes_over_le Q (Finset.mem_filter.1 hp).2.1
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
lemma card_primesBelow'_le (Q : ℝ) (hQ : 1 ≤ Q) : ((primesBelow' Q).card : ℝ) ≤ 2 * Q := by
  have h1 : (primesBelow' Q).card ≤ ⌈Q⌉₊ := by
    unfold primesBelow'
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h2 : (⌈Q⌉₊ : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h3 : ((primesBelow' Q).card : ℝ) ≤ ⌈Q⌉₊ := by exact_mod_cast h1
  linarith
open Classical in
theorem sieve_remainder_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {N : ℝ} (hN : 0 ≤ N) (S : Set (ι → ℝ)) (hS : S ⊆ {v | ∀ i, |v i| ≤ N})
    (Q : ℝ) (hQ : 1 ≤ Q) (K₀ : ℕ) (hK₀ : Q ≤ 2 ^ K₀) (L : ℕ)
    (hMN : Q ^ (Module.finrank ℤ (𝓞 K) * (L + 1)) ≤ N) :
    ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
      (2 * N) ^ Fintype.card ι *
          (Real.exp (2 * (Module.finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
        (2 * Module.finrank ℤ (𝓞 K) * Q) ^ (L + 1) *
          ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
            (8 * N) ^ (Fintype.card ι - 1)) := by
  set P := sievePrimes K Q
  set d := Module.finrank ℤ (𝓞 K)
  set n := Fintype.card ι
  set c : ℝ := (2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)
  set g : Ideal (𝓞 K) → ℝ := fun 𝔭 => 1 / (Ideal.absNorm 𝔭 : ℝ)
  set F := P.powerset.filter (fun U => U.card = L + 1)
  have hg0 : ∀ 𝔭 ∈ P, 0 ≤ g 𝔭 := fun 𝔭 _ => by positivity
  have hsumF : ∑ U ∈ P.powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
      (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) =
      ∑ U ∈ F, (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    split_ifs <;> simp
  rw [hsumF]
  have hterm : ∀ U ∈ F,
      (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
        (2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 + c := by
    intro U hU
    obtain ⟨hUP, hUc⟩ := Finset.mem_filter.1 hU
    have hsub := Finset.mem_powerset.1 hUP
    have hUm : ∀ 𝔭 ∈ U, 𝔭.IsMaximal := fun 𝔭 h => ((mem_sievePrimes Q 𝔭).1 (hsub h)).1
    have hfil : (boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) =
        (boxPts N S 1 0).filter (fun v => pt β v ∈ (∏ 𝔭 ∈ U, 𝔭) * a) := by
      refine Finset.filter_congr fun v _ => ?_
      rw [mem_prod_mul_iff U hUm a]
      exact ⟨fun h => ⟨pt_mem β v, h⟩, fun h => h.2⟩
    rw [hfil]
    have hb := card_boxPts_filter_mem_le ha β hN S hS (∏ 𝔭 ∈ U, 𝔭) (prod_ne_bot Q hsub)
    set M := Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) with hMdef
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 fun h =>
      prod_ne_bot Q hsub (Ideal.absNorm_eq_zero_iff.1 h)
    have hMN' : (M : ℝ) ≤ N := by
      have := absNorm_prod_le Q hsub
      rw [hUc] at this
      exact this.trans hMN
    have herr := err_le n M N hM1 hMN'
    have hprod : (2 * N) ^ n / (M : ℝ) = (2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 := by
      rw [hMdef, map_prod, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      simp only [g, one_div]
    rw [hprod] at hb
    linarith
  have hesymm : ∑ U ∈ F, ∏ 𝔭 ∈ U, g 𝔭 = esymmP P g (L + 1) := by
    unfold esymmP
    rw [Finset.sum_filter]
  set G : ℝ := (d : ℝ) * (4 * (1 + Real.log K₀))
  have hG : ∑ 𝔭 ∈ P, g 𝔭 ≤ G := by
    refine (sum_inv_absNorm_le Q).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_inv_primes_lt_two_pow K₀)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    obtain ⟨hpr, hpQ⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hpr⟩
    have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hpQ hK₀
    exact_mod_cast this
  have hG0 : 0 ≤ ∑ 𝔭 ∈ P, g 𝔭 := Finset.sum_nonneg hg0
  have hfac := factorial_mul_esymm_le g P hg0 (L + 1)
  have hexp := Real.pow_div_factorial_le_exp (x := 2 * G) (hx := by linarith) (n := L + 1)
  have hfpos : (0 : ℝ) < ((L + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hes : esymmP P g (L + 1) ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
    have h1 : esymmP P g (L + 1) ≤ G ^ (L + 1) / ((L + 1).factorial : ℝ) := by
      rw [le_div_iff₀ hfpos, mul_comm]
      exact hfac.trans (pow_le_pow_left₀ hG0 hG _)
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc G ^ (L + 1) / ((L + 1).factorial : ℝ) * 2 ^ (L + 1)
        = (2 * G) ^ (L + 1) / ((L + 1).factorial : ℝ) := (fun x : ℝ => by rw [mul_pow]; ring : ∀ x : ℝ, x ^ (L + 1) / ((L + 1).factorial : ℝ) * 2 ^ (L + 1) = (2 * x) ^ (L + 1) / ((L + 1).factorial : ℝ)) G
      _ ≤ Real.exp (2 * G) := hexp
  have hcardF : (F.card : ℝ) ≤ (2 * d * Q) ^ (L + 1) := by
    have h1 : F.card = P.card.choose (L + 1) := by
      rw [← Finset.card_powersetCard, Finset.powersetCard_eq_filter]
    have h2 : (P.card : ℝ) ≤ 2 * d * Q := by
      have := card_sievePrimes_le (K := K) Q
      have h3 : (P.card : ℝ) ≤ d * (primesBelow' Q).card := by exact_mod_cast this
      have h4 := card_primesBelow'_le Q hQ
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    rw [h1]
    calc ((P.card.choose (L + 1) : ℕ) : ℝ) ≤ ((P.card ^ (L + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_pow _ _
      _ = (P.card : ℝ) ^ (L + 1) := by push_cast; rfl
      _ ≤ (2 * d * Q) ^ (L + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have hc0 : 0 ≤ c := by positivity
  calc ∑ U ∈ F, (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ)
      ≤ ∑ U ∈ F, ((2 * N) ^ n * ∏ 𝔭 ∈ U, g 𝔭 + c) := Finset.sum_le_sum hterm
    _ = (2 * N) ^ n * esymmP P g (L + 1) + F.card * c := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hesymm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * N) ^ n * (Real.exp (2 * G) / 2 ^ (L + 1)) + (2 * d * Q) ^ (L + 1) * c := by
        gcongr
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerAsymp ===
section
namespace ManinKP.Kai
open Filter Real
theorem ev_mul_rpow_le_exp (c b K : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, K * x ^ c ≤ Real.exp (b * x) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop c hb).bound
    (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  have hxc : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le _
  rw [Real.norm_of_nonneg hxc, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
  have hK : 0 < |K| + 1 := by positivity
  calc K * x ^ c ≤ |K| * x ^ c := mul_le_mul_of_nonneg_right (le_abs_self K) hxc
    _ ≤ (|K| + 1) * x ^ c := by nlinarith
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * Real.exp (b * x)) := mul_le_mul_of_nonneg_left hx hK.le
    _ = Real.exp (b * x) := by field_simp
theorem ev_mul_rpow_le_two_rpow_sqrt (c K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ c ≤ (2 : ℝ) ^ (x ^ ((1 : ℝ) / 2)) := by
  have h1 := ev_mul_rpow_le_exp (2 * c) (Real.log 2) K (Real.log_pos (by norm_num))
  have hs : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [hs.eventually h1, eventually_gt_atTop 0] with x hx hx0
  have e1 : (x ^ ((1 : ℝ) / 2)) ^ (2 * c) = x ^ c := by
    rw [← Real.rpow_mul hx0.le]
    congr 1
    ring
  have e2 : Real.exp (Real.log 2 * x ^ ((1 : ℝ) / 2)) = (2 : ℝ) ^ (x ^ ((1 : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [e1, e2] at hx
  exact hx
theorem ev_le_of_rpow_lt (C s : ℝ) (hs : s < 1) :
    ∀ᶠ x : ℝ in atTop, C * x ^ s ≤ x := by
  have ht : Tendsto (fun x : ℝ => x ^ (1 - s)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [ht.eventually (eventually_ge_atTop |C|), eventually_gt_atTop 0] with x hx hx0
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le _
  have e : x ^ (1 - s) * x ^ s = x := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  calc C * x ^ s ≤ |C| * x ^ s := mul_le_mul_of_nonneg_right (le_abs_self C) hxs
    _ ≤ x ^ (1 - s) * x ^ s := mul_le_mul_of_nonneg_right hx hxs
    _ = x := e
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerBoxCore ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma sum_pow_le_succ_pow (m : ℝ) (hm : 0 ≤ m) (L : ℕ) :
    ∑ k ∈ range (L + 1), m ^ k ≤ (m + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have e : ∑ k ∈ range (L + 1), m ^ (k + 1) = m * ∑ k ∈ range (L + 1), m ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_succ' m k
    rw [e, pow_succ]
    have h1 : 1 ≤ (m + 1) ^ L := one_le_pow₀ (by linarith)
    nlinarith
lemma card_powerset_le_card_le {β : Type*} [DecidableEq β] (P : Finset β) (L : ℕ) :
    ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤ ((P.card : ℝ) + 1) ^ L := by
  have hsub : P.powerset.filter (fun U => U.card ≤ L) ⊆
      (range (L + 1)).biUnion (fun k => P.powersetCard k) := by
    intro U hU
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hU
    exact Finset.mem_biUnion.2 ⟨U.card, Finset.mem_range.2 (Nat.lt_succ_of_le h2),
      Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 h1, rfl⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := range (L + 1)) (t := fun k => P.powersetCard k)
  have h3 : ∑ k ∈ range (L + 1), (P.powersetCard k).card ≤ ∑ k ∈ range (L + 1), P.card ^ k :=
    Finset.sum_le_sum fun k _ => by
      rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _
  have h4 : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤
      ∑ k ∈ range (L + 1), (P.card : ℝ) ^ k := by
    exact_mod_cast h1.trans (h2.trans h3)
  exact h4.trans (sum_pow_le_succ_pow _ (Nat.cast_nonneg _) L)
lemma tail_le_exp {β : Type*} [DecidableEq β] (g : β → ℝ) (P : Finset β)
    (hg : ∀ p ∈ P, 0 ≤ g p) (L : ℕ) (G : ℝ) (hG : ∑ p ∈ P, g p ≤ G) :
    (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) ≤
      Real.exp (2 * G) / 2 ^ (L + 1) := by
  have hs0 : 0 ≤ ∑ p ∈ P, g p := Finset.sum_nonneg hg
  have hG0 : 0 ≤ G := hs0.trans hG
  refine (tail_le g P hg L).trans ?_
  have h2 : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  calc ∑ k ∈ Finset.Ioc L P.card, (∑ p ∈ P, g p) ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Finset.Ioc L P.card, (2 * G) ^ k / (k.factorial : ℝ) / 2 ^ (L + 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, -⟩ := Finset.mem_Ioc.1 hk
        have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
        have hpow : (2 : ℝ) ^ (L + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
        have hGk : (∑ p ∈ P, g p) ^ k ≤ G ^ k := pow_le_pow_left₀ hs0 hG k
        rw [div_div, div_le_div_iff₀ hf (by positivity), mul_pow]
        calc (∑ p ∈ P, g p) ^ k * (k.factorial * 2 ^ (L + 1))
            ≤ G ^ k * (k.factorial * 2 ^ k) := by
              apply mul_le_mul hGk _ (by positivity) (pow_nonneg hG0 _)
              exact mul_le_mul_of_nonneg_left hpow hf.le
          _ = 2 ^ k * G ^ k * k.factorial := by ring
    _ = (∑ k ∈ Finset.Ioc L P.card, (2 * G) ^ k / (k.factorial : ℝ)) / 2 ^ (L + 1) := by
        rw [Finset.sum_div]
    _ ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
        apply div_le_div_of_nonneg_right _ h2.le
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by linarith) (P.card + 1))
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.mem_Ioc.1 hk).2
open Classical in
theorem abs_goodW_card_sub_le (Q : ℝ) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (c : ι → ℤ) {U : Finset (Ideal (𝓞 K))}
    (hU : U ⊆ cramPrimesOut K Q q)
    (hMN : ((q * Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℕ) : ℝ) ≤ N) :
    |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), goodW Q β q c -
        ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
          ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹| ≤
      goodW Q β q c * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
        (8 * N) ^ (Fintype.card ι - 1)) := by
  set n := Fintype.card ι
  set w := goodW Q β q c
  have hw : 0 ≤ w := goodW_nonneg Q β q c
  set D : ℕ := Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) with hD
  have hUP : U ⊆ cramPrimes K Q := fun 𝔭 h => (mem_cramPrimesOut.1 (hU h)).1
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 fun h => by
    have hbot := Ideal.absNorm_eq_zero_iff.1 h
    exact prod_ne_bot (K := K) Q hUP hbot
  set M : ℕ := q * D with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  set Λ := siftLattice β q (∏ 𝔭 ∈ U, 𝔭)
  have hΛ : ∀ w : ι → ℤ, (M : ℤ) • w ∈ Λ := fun w => absNorm_smul_mem_siftLattice β q _ w
  have hidx : (Λ.index : ℝ) = (q : ℝ) ^ n * D := by
    rw [siftLattice_index ha β q]; push_cast; rfl
  obtain ⟨v₀, hv₀⟩ := exists_coset_of_subset Q β q hU c
  have hN0 : 0 ≤ N := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have hcnt := abs_card_coset_sublattice_sub_le Λ M (by omega) hΛ v₀ hS
    (N := N) (fun x hx => hSN hx)
  have hset : (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a) =
      (Fintype.piFinset fun _ : ι => Icc (-⌊N⌋) ⌊N⌋).filter
        (fun v => (fun i => (v i : ℝ)) ∈ S ∧ v - v₀ ∈ Λ) := by
    ext v
    unfold boxPts
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hvB, hvS, hvc⟩, hvU⟩
      exact ⟨hvB, hvS, (hv₀ v).1 ⟨hvc, hvU⟩⟩
    · rintro ⟨hvB, hvS, hvΛ⟩
      have := (hv₀ v).2 hvΛ
      exact ⟨⟨hvB, hvS, this.1⟩, this.2⟩
  rw [Finset.sum_const, nsmul_eq_mul, hset]
  have hvol : ((MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹) *
      ∏ 𝔭 ∈ U, ((Ideal.absNorm 𝔭 : ℝ))⁻¹ =
      w * (MeasureTheory.volume.real S / (Λ.index : ℝ)) := by
    rw [hidx, MeasureTheory.measureReal_def, Finset.prod_inv_distrib, hD, map_prod,
      Nat.cast_prod]
    field_simp
  rw [hvol, mul_comm _ w, ← mul_sub, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left (hcnt.trans ?_) hw
  have hMN' : (M : ℝ) ≤ N := by rw [hM]; exact hMN
  have herr := err_le n M N hM1 hMN'
  refine le_trans ?_ herr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hIpos : (0 : ℝ) < (Λ.index : ℝ) := by
    rw [hidx]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    positivity
  apply div_le_div_of_nonneg_left (by positivity) hMpos
  rw [hidx, hM]
  push_cast
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have : (q : ℝ) ≤ (q : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      have hrank : finrank ℤ (𝓞 K) = Fintype.card ι :=
        (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
          (Module.finrank_eq_card_basis β)
      have hpos : 0 < finrank ℤ (𝓞 K) := by
        rw [RingOfIntegers.rank]; exact Module.finrank_pos
      have h0' : Fintype.card ι = 0 := h0
      omega
    · exact le_self_pow₀ hq1 (by omega)
  nlinarith
open Classical in
theorem abs_sum_cram_sub_mainTerm_le (Q : ℝ) (hQ : 1 ≤ Q) {a : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) {q : ℕ} (hq : 1 ≤ q) {N : ℝ} (S : Set (ι → ℝ)) (hS : Convex ℝ S)
    (hSN : S ⊆ {v | ∀ i, |v i| ≤ N}) (c : ι → ℤ) (L : ℕ) (hL : Odd L) (K₀ : ℕ)
    (hK₀ : Q ≤ 2 ^ K₀) (hMN : (q : ℝ) * Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N) :
    |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
      ((MeasureTheory.volume S).toReal * goodW Q β q c * ((q : ℝ) ^ Fintype.card ι)⁻¹) *
          (Real.exp (2 * (finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
        (2 * finrank ℤ (𝓞 K) * Q + 1) ^ (L + 1) *
          (goodW Q β q c * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
            (8 * N) ^ (Fintype.card ι - 1))) := by
  rw [sum_boxPts_cram_eq Q ha β N S q c, mainTerm_eq_brun Q ha β hq S c]
  set P := cramPrimesOut K Q q
  set d := finrank ℤ (𝓞 K)
  set w := goodW Q β q c
  set X := (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ Fintype.card ι)⁻¹
  set R := w * ((2 * Fintype.card ι * (2 * Fintype.card ι + 3) : ℝ) *
    (8 * N) ^ (Fintype.card ι - 1))
  set g : Ideal (𝓞 K) → ℝ := fun 𝔭 => ((Ideal.absNorm 𝔭 : ℝ))⁻¹
  set G : ℝ := (d : ℝ) * (4 * (1 + Real.log K₀))
  have hw : 0 ≤ w := goodW_nonneg Q β q c
  have hX : 0 ≤ X := by positivity
  have hPsub : P ⊆ cramPrimes K Q := fun 𝔭 h => (mem_cramPrimesOut.1 h).1
  have hg : ∀ 𝔭 ∈ P, 0 ≤ g 𝔭 := fun 𝔭 _ => by positivity
  have hR : ∀ U ∈ P.powerset, U.card ≤ L + 1 →
      |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), w -
        X * ∏ 𝔭 ∈ U, g 𝔭| ≤ R := by
    intro U hU hUc
    have hUP := Finset.mem_powerset.1 hU
    refine abs_goodW_card_sub_le Q ha β hq S hS hSN c hUP ?_
    have h1 := absNorm_prod_le (K := K) Q (hUP.trans hPsub)
    have h2 : Q ^ (d * U.card) ≤ Q ^ (d * (L + 1)) :=
      pow_le_pow_right₀ hQ (Nat.mul_le_mul_left _ hUc)
    push_cast
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    calc (q : ℝ) * (Ideal.absNorm (∏ 𝔭 ∈ U, 𝔭) : ℝ) ≤ q * Q ^ (d * (L + 1)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hq0
      _ ≤ N := hMN
  have hRL : ∀ U ∈ P.powerset, U.card ≤ L →
      |∑ v ∈ (boxPts N S q c).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a), w -
        X * ∏ 𝔭 ∈ U, g 𝔭| ≤ R := fun U hU hUc => hR U hU (by omega)
  have hlow := brun_pure_sieve_lower (boxPts N S q c) (fun _ => w) (fun _ _ => hw) P
    (fun 𝔭 v => pt β v ∈ 𝔭 * a) L hL X R hX g hg hRL
  have hup := brun_pure_sieve_upper (boxPts N S q c) (fun _ => w) (fun _ _ => hw) P
    (fun 𝔭 v => pt β v ∈ 𝔭 * a) (L + 1) hL.add_one X R hX g hg hR
  have hG : ∑ 𝔭 ∈ P, g 𝔭 ≤ G := by
    have h1 : ∑ 𝔭 ∈ P, g 𝔭 ≤ ∑ 𝔭 ∈ sievePrimes K Q, (1 / (Ideal.absNorm 𝔭 : ℝ)) := by
      simp only [g, ← one_div]
      exact Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
    refine h1.trans ((sum_inv_absNorm_le Q).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_inv_primes_lt_two_pow K₀)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro p hp
    obtain ⟨hpr, hpQ⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hpr⟩
    have : (p : ℝ) < 2 ^ K₀ := lt_of_lt_of_le hpQ hK₀
    exact_mod_cast this
  have ht1 := tail_le_exp g P hg L G hG
  have ht2 := tail_le_exp g P hg (L + 1) G hG
  have ht2' : Real.exp (2 * G) / 2 ^ (L + 1 + 1) ≤ Real.exp (2 * G) / 2 ^ (L + 1) := by
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hPc : ((P.card : ℝ) + 1) ≤ 2 * d * Q + 1 := by
    have h1 : P.card ≤ (sievePrimes K Q).card := Finset.card_le_card hPsub
    have h2 := card_sievePrimes_le (K := K) Q
    have h3 := card_primesBelow'_le Q hQ
    have h4 : (P.card : ℝ) ≤ d * (primesBelow' Q).card := by exact_mod_cast h1.trans h2
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hc1 := card_powerset_le_card_le P (L + 1)
  have hc0 : ((P.powerset.filter (fun U => U.card ≤ L)).card : ℝ) ≤
      ((P.powerset.filter (fun U => U.card ≤ L + 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun U _ h => by omega)
  have hcP : ((P.card : ℝ) + 1) ^ (L + 1) ≤ (2 * d * Q + 1) ^ (L + 1) :=
    pow_le_pow_left₀ (by positivity) hPc _
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ q * Q ^ (d * (L + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    linarith
  have hR0 : 0 ≤ R := mul_nonneg hw (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
  have hT1 : 0 ≤ (∑ U ∈ P.powerset, if L < U.card then ∏ p ∈ U, g p else 0) :=
    Finset.sum_nonneg fun U _ => by
      split_ifs
      · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.1 ‹_› hp)
      · exact le_rfl
  have hT2 : 0 ≤ (∑ U ∈ P.powerset, if L + 1 < U.card then ∏ p ∈ U, g p else 0) :=
    Finset.sum_nonneg fun U _ => by
      split_ifs
      · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.1 ‹_› hp)
      · exact le_rfl
  have e1 := mul_le_mul_of_nonneg_left ht1 hX
  have e2 := mul_le_mul_of_nonneg_left (ht2.trans ht2') hX
  have e3 := mul_le_mul_of_nonneg_right (hc0.trans (hc1.trans hcP)) hR0
  have e4 := mul_le_mul_of_nonneg_right (hc1.trans hcP) hR0
  have hprod : ∏ 𝔭 ∈ P, (1 - g 𝔭) = ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ))⁻¹) := rfl
  rw [hprod] at hlow hup
  rw [abs_le]
  constructor <;> linarith
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorUnits ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
lemma place_le_canNorm (w : InfinitePlace K) (x : K) : w x ≤ canNorm x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove w.embedding
lemma canNorm_nonneg (x : K) : 0 ≤ canNorm x :=
  Real.iSup_nonneg fun _ => norm_nonneg _
lemma absNorm_span_le (x : 𝓞 K) (R : ℝ) (hx : canNorm (x : K) ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have h1 : ((Algebra.norm ℤ x).natAbs : ℝ) = |Algebra.norm ℚ (x : K)| := by
    rw [Nat.cast_natAbs, ← Algebra.coe_norm_int]
    simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
  rw [h1, ← prod_eq_abs_norm, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) ((place_le_canNorm w _).trans hx) _
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
lemma mult_le_two (w : InfinitePlace K) : (mult w : ℝ) ≤ 2 := by
  unfold mult; split_ifs <;> norm_num
lemma one_le_abs_norm (x : 𝓞 K) (hx0 : x ≠ 0) : (1 : ℝ) ≤ |(Algebra.norm ℚ (x : K) : ℝ)| := by
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
  rw [← Algebra.coe_norm_int]
  have := Int.one_le_abs hn
  push_cast
  exact_mod_cast this
lemma abs_log_place_le (x : 𝓞 K) (hx0 : x ≠ 0) (R : ℝ) (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R)
    (w : InfinitePlace K) : |Real.log (w x)| ≤ finrank ℚ K * Real.log R := by
  classical
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hpos : ∀ w' : InfinitePlace K, 0 < w' (x : K) := fun w' => w'.pos_iff.2 hx0'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hle : ∀ w' : InfinitePlace K, Real.log (w' x) ≤ Real.log R := fun w' =>
    Real.log_le_log (hpos w') ((place_le_canNorm w' _).trans hx)
  have hn1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hsum : 0 ≤ ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) := by
    have : ∑ w' : InfinitePlace K, (mult w' : ℝ) * Real.log (w' x) =
        Real.log (∏ w' : InfinitePlace K, w' (x : K) ^ mult w') := by
      rw [Real.log_prod (fun w' _ => pow_ne_zero _ (hpos w').ne')]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Real.log_pow]
    rw [this, prod_eq_abs_norm]
    exact Real.log_nonneg (by rw [Rat.cast_abs]; exact one_le_abs_norm x hx0)
  have h2 : ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log (w' x) ≤
      (finrank ℚ K : ℝ) * Real.log R := by
    calc _ ≤ ∑ w' ∈ univ.erase w, (mult w' : ℝ) * Real.log R :=
          sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
      _ ≤ ∑ w', (mult w' : ℝ) * Real.log R :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_mult_eq
  rw [← Finset.add_sum_erase _ _ (mem_univ w)] at hsum
  have hm1 : (1 : ℝ) ≤ mult w := one_le_mult
  rw [abs_le]; constructor
  · have hlow : -((finrank ℚ K : ℝ) * Real.log R) ≤ (mult w : ℝ) * Real.log (w x) := by linarith
    rcases le_or_gt 0 (Real.log (w x)) with h | h
    · have : 0 ≤ (finrank ℚ K : ℝ) * Real.log R := by positivity
      linarith
    · have : (mult w : ℝ) * Real.log (w x) ≤ Real.log (w x) := by nlinarith
      linarith
  · have := hle w
    nlinarith
lemma norm_logEmbedding_le (x y : 𝓞 K) (hx0 : x ≠ 0) (u : (𝓞 K)ˣ) (hy : y = x * u) (R : ℝ)
    (hR : 1 ≤ R) (hx : canNorm (x : K) ≤ R) (hyR : canNorm (y : K) ≤ R) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 4 * finrank ℚ K * Real.log R := by
  have hy0 : y ≠ 0 := by rw [hy]; exact mul_ne_zero hx0 u.ne_zero
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
  rw [logEmbedding_component, Real.norm_eq_abs, abs_mul]
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hlu : Real.log (w.val ((u : 𝓞 K) : K)) = Real.log (w.val y) - Real.log (w.val x) := by
    rw [hy]; push_cast
    rw [map_mul, Real.log_mul (w.val.pos_iff.2 hx0').ne' (w.val.pos_iff.2 hu0).ne']; ring
  rw [hlu]
  have h1 := abs_log_place_le x hx0 R hR hx w.val
  have h2 := abs_log_place_le y hy0 R hR hyR w.val
  have h3 : |Real.log (w.val y) - Real.log (w.val x)| ≤ 2 * (finrank ℚ K * Real.log R) := by
    calc _ ≤ |Real.log (w.val y)| + |Real.log (w.val x)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hm : |(mult w.val : ℝ)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; exact mult_le_two _
  calc |(mult w.val : ℝ)| * |Real.log (w.val y) - Real.log (w.val x)|
      ≤ 2 * (2 * (finrank ℚ K * Real.log R)) :=
        mul_le_mul hm h3 (abs_nonneg _) (by norm_num)
    _ = _ := by ring
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
lemma logEmbedding_mem_unitLattice (u : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul u) ∈ unitLattice K :=
  Submodule.mem_map_of_mem (f := (logEmbedding K).toIntLinearMap) Submodule.mem_top
noncomputable def unitExp (u : (𝓞 K)ˣ) : Fin (rank K) → ℤ :=
  (basisUnitLattice K).repr ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩
lemma unitExp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (𝓞 K)ˣ) (i : Fin (rank K)),
    |(unitExp u i : ℝ)| ≤ C * ‖logEmbedding K (Additive.ofMul u)‖ := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let L : Fin (rank K) → (logSpace K →L[ℝ] ℝ) :=
    fun i => LinearMap.toContinuousLinearMap (B.coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun u i => ?_⟩
  have h1 : (unitExp u i : ℝ) = L i (logEmbedding K (Additive.ofMul u)) := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, unitExp]
    have := Module.Basis.ofZLatticeBasis_repr_apply ℝ (unitLattice K) (basisUnitLattice K)
      ⟨logEmbedding K (Additive.ofMul u), logEmbedding_mem_unitLattice u⟩ i
    rw [← this]
  rw [h1, ← Real.norm_eq_abs]
  calc _ ≤ ‖L i‖ * ‖logEmbedding K (Additive.ofMul u)‖ := (L i).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => norm_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg _)
lemma unitExp_eq_imp (u u' : (𝓞 K)ˣ) (h : unitExp u = unitExp u') : u * u'⁻¹ ∈ torsion K := by
  have h1 : logEmbedding K (Additive.ofMul u) = logEmbedding K (Additive.ofMul u') := by
    have := congrArg Subtype.val ((basisUnitLattice K).repr.injective (Finsupp.ext
      (fun i => congrFun h i)))
    exact this
  rw [← logEmbedding_eq_zero_iff, ofMul_mul, map_add, ofMul_inv, map_neg, h1, add_neg_cancel]
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3
open NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
theorem card_fibre_span_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (s : Finset (𝓞 K))
    (J : Ideal (𝓞 K)), J ≠ ⊥ → (∀ x ∈ s, canNorm (x : K) ≤ R) →
      ((s.filter fun x => Ideal.span {x} = J).card : ℝ) ≤
        Nat.card (torsion K) * (2 * C * Real.log R + 1) ^ rank K := by
  classical
  obtain ⟨C0, hC0, hb⟩ := unitExp_bound (K := K)
  refine ⟨4 * finrank ℚ K * C0, by positivity, fun R hR s J hJ hs => ?_⟩
  set F := s.filter fun x => Ideal.span {x} = J with hF
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hx0s, hx0J⟩ := Finset.mem_filter.1 hx0
  have hx00 : x0 ≠ 0 := by
    rintro rfl; apply hJ; rw [← hx0J]; simp
  have hassoc : ∀ x ∈ F, Associated x0 x := fun x hx => by
    rw [← Ideal.span_singleton_eq_span_singleton, hx0J, (Finset.mem_filter.1 hx).2]
  let u : 𝓞 K → (𝓞 K)ˣ := fun x =>
    if h : Associated x0 x then Classical.choose h else 1
  have hu : ∀ x ∈ F, x = x0 * u x := fun x hx => by
    simp only [u, dif_pos (hassoc x hx)]
    exact (Classical.choose_spec (hassoc x hx)).symm
  set M : ℤ := ⌊C0 * (4 * finrank ℚ K * Real.log R)⌋ with hM
  have hM0 : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  let κ : 𝓞 K → (Fin (rank K) → ℤ) := fun x => unitExp (u x)
  have hκ : ∀ x ∈ F, κ x ∈ Fintype.piFinset fun _ => Finset.Icc (-M) M := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have hlog := norm_logEmbedding_le x0 x hx00 (u x) (hu x hx) R hR (hs x0 hx0s)
      (hs x (Finset.mem_filter.1 hx).1)
    have h1 : |(κ x i : ℝ)| ≤ C0 * (4 * finrank ℚ K * Real.log R) :=
      (hb (u x) i).trans (mul_le_mul_of_nonneg_left hlog hC0)
    rw [abs_le] at h1
    rw [Finset.mem_Icc]
    constructor
    · have : -(κ x i) ≤ M := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 h1.2
  have hfib : ∀ a ∈ F.image κ, (F.filter fun x => κ x = a).card ≤ Nat.card (torsion K) := by
    intro a _
    set G := F.filter fun x => κ x = a
    rcases G.eq_empty_or_nonempty with hGe | ⟨x1, hx1⟩
    · rw [hGe]; exact Nat.zero_le _
    haveI : Finite ((torsion K : Set (𝓞 K)ˣ)) := inferInstanceAs (Finite (torsion K))
    have hfin := Set.toFinite (torsion K : Set (𝓞 K)ˣ)
    calc G.card ≤ hfin.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x => u x * (u x1)⁻¹) ?_ ?_
          · intro x hx
            simp only [Set.Finite.coe_toFinset, SetLike.mem_coe]
            obtain ⟨_, hxa⟩ := Finset.mem_filter.1 hx
            obtain ⟨_, hx1a⟩ := Finset.mem_filter.1 hx1
            exact unitExp_eq_imp _ _ (hxa.trans hx1a.symm)
          · intro x hx x' hx' hxx'
            simp only at hxx'
            have : u x = u x' := mul_right_cancel hxx'
            have hxF := (Finset.mem_filter.1 hx).1
            have hx'F := (Finset.mem_filter.1 hx').1
            rw [hu x hxF, hu x' hx'F, this]
      _ = Nat.card (torsion K) := (Nat.card_eq_card_finite_toFinset hfin).symm
  have hcard : F.card ≤ Nat.card (torsion K) * (F.image κ).card :=
    Finset.card_le_mul_card_image F _ hfib
  have himg : (F.image κ).card ≤ (Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card :=
    Finset.card_le_card fun a ha => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact hκ x hx
  have hbox : ((Fintype.piFinset fun _ : Fin (rank K) => Finset.Icc (-M) M).card : ℝ) ≤
      (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K := by
    rw [card_piFinset_Icc M hM0, Fintype.card_fin]
    apply pow_le_pow_left₀ (by positivity)
    have := Int.floor_le (C0 * (4 * finrank ℚ K * Real.log R))
    rw [← hM] at this
    nlinarith
  calc (F.card : ℝ) ≤ Nat.card (torsion K) * ((F.image κ).card : ℝ) := by exact_mod_cast hcard
    _ ≤ Nat.card (torsion K) * (2 * (4 * finrank ℚ K * C0) * Real.log R + 1) ^ rank K :=
        mul_le_mul_of_nonneg_left ((by exact_mod_cast himg : ((F.image κ).card : ℝ) ≤ _).trans hbox)
          (by positivity)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorReduced ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace NumberField.Units Finset
open NumberField.Units.dirichletUnitTheorem
variable {K : Type*} [Field K] [NumberField K]
theorem absNorm_rpow_le_canNorm {a : Ideal (𝓞 K)} {x : 𝓞 K} (hx : x ∈ a) (hx0 : x ≠ 0) :
    (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) ≤ canNorm (x : K) := by
  have hle : Ideal.span {x} ≤ a := (Ideal.span_singleton_le_iff_mem a).mpr hx
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hspan0 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hx0
  have h0 : (Ideal.absNorm a : ℝ) ≤ Ideal.absNorm (Ideal.span {x}) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hspan0) hdvd
  have h1 : (Ideal.absNorm a : ℝ) ≤ canNorm (x : K) ^ finrank ℚ K :=
    h0.trans (absNorm_span_le x _ le_rfl)
  have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc := canNorm_nonneg (x : K)
  calc (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
      ≤ (canNorm (x : K) ^ finrank ℚ K) ^ ((1 : ℝ) / finrank ℚ K) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = canNorm (x : K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_one_div_cancel hn.ne', Real.rpow_one]
open scoped Classical in
theorem exists_unit_balanced : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
    ∀ w : InfinitePlace K, |Real.log (w ((x : K) * ((u : 𝓞 K) : K))) -
      Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / finrank ℚ K| ≤ C := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  set C0 : ℝ := ∑ i, ‖B i‖ with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨Fintype.card (InfinitePlace K) * C0, by positivity, fun x hx0 => ?_⟩
  have hx0' : (x : K) ≠ 0 := by exact_mod_cast hx0
  set n : ℝ := (finrank ℚ K : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast Module.finrank_pos
  set L : ℝ := Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / n with hL
  let v : logSpace K := fun w => -((mult w.val : ℝ) * (Real.log (w.val (x : K)) - L))
  let k : Fin (rank K) → ℤ := fun i => round (B.repr v i)
  let u : (𝓞 K)ˣ := ∏ i, (fundSystem K i) ^ (k i)
  refine ⟨u, ?_⟩
  have hlogu : logEmbedding K (Additive.ofMul u) = ∑ i, (k i : ℝ) • B i := by
    simp only [u, ofMul_prod, ofMul_zpow, map_sum, map_zsmul, logEmbedding_fundSystem]
    refine sum_congr rfl fun i _ => ?_
    rw [Module.Basis.ofZLatticeBasis_apply, Int.cast_smul_eq_zsmul]
  have hdiff : ‖logEmbedding K (Additive.ofMul u) - v‖ ≤ C0 := by
    have hv : v = ∑ i, B.repr v i • B i := (B.sum_repr v).symm
    rw [hlogu, hv, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have : |(k i : ℝ) - B.repr v i| ≤ 1 := by
      have h := abs_sub_round (B.repr v i)
      rw [abs_sub_comm]; simp only [k]; linarith
    calc |(k i : ℝ) - B.repr v i| * ‖B i‖ ≤ 1 * ‖B i‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖B i‖ := one_mul _
  let f : InfinitePlace K → ℝ := fun w =>
    (mult w : ℝ) * (Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L)
  have hu0 : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  have hsplit : ∀ w : InfinitePlace K, Real.log (w ((x : K) * ((u : 𝓞 K) : K))) =
      Real.log (w (x : K)) + Real.log (w ((u : 𝓞 K) : K)) := by
    intro w
    rw [map_mul, Real.log_mul (w.pos_iff.2 hx0').ne' (w.pos_iff.2 hu0).ne']
  have hf_ne : ∀ w : {w : InfinitePlace K // w ≠ w₀}, |f w.val| ≤ C0 := by
    intro w
    have hcomp : f w.val = (logEmbedding K (Additive.ofMul u) - v) w := by
      simp only [f, Pi.sub_apply, logEmbedding_component, v, hsplit]; ring
    rw [hcomp, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ w).trans hdiff
  have hsum : ∑ w, f w = 0 := by
    have h1 : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (x : K)) =
        Real.log |(Algebra.norm ℚ (x : K) : ℝ)| := by
      have := congrArg Real.log (prod_eq_abs_norm (x : K))
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (w.pos_iff.2 hx0').ne')] at this
      simp only [Real.log_pow] at this
      rw [this, Rat.cast_abs]
    have h2 := sum_mult_mul_log u
    have h3 : ∑ w : InfinitePlace K, (mult w : ℝ) = n := by
      rw [hn_def]; exact_mod_cast sum_mult_eq
    simp only [f, hsplit, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
    rw [h1, h2, h3, hL]
    field_simp
    ring
  have hf0 : |f w₀| ≤ (Fintype.card (InfinitePlace K) : ℝ) * C0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
    have : f w₀ = -∑ w : {w : InfinitePlace K // w ≠ w₀}, f w.val := by linarith
    rw [this, abs_neg]
    calc |∑ w : {w : InfinitePlace K // w ≠ w₀}, f w.val|
        ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |f w.val| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : {w : InfinitePlace K // w ≠ w₀}, C0 := sum_le_sum fun w _ => hf_ne w
      _ = (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) * C0 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hC0
          exact_mod_cast Fintype.card_subtype_le _
  intro w
  have hfw : |f w| ≤ (Fintype.card (InfinitePlace K) : ℝ) * C0 := by
    by_cases hw : w = w₀
    · rw [hw]; exact hf0
    · refine (hf_ne ⟨w, hw⟩).trans ?_
      have : (1 : ℝ) ≤ Fintype.card (InfinitePlace K) := by
        exact_mod_cast Fintype.card_pos
      nlinarith
  have hm : (1 : ℝ) ≤ mult w := one_le_mult
  have : |Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L| ≤ |f w| := by
    simp only [f, abs_mul, Nat.abs_cast]
    nlinarith [abs_nonneg (Real.log (w ((x : K) * ((u : 𝓞 K) : K))) - L)]
  exact this.trans hfw
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorNormLength ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3
open NumberField Module
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma canNorm_eq_norm (x : K) : canNorm x = ‖canonicalEmbedding K x‖ := by
  apply le_antisymm
  · exact ciSup_le fun σ => by
      have := norm_le_pi_norm (canonicalEmbedding K x) σ
      simpa [canonicalEmbedding.apply_at] using this
  · rw [canonicalEmbedding.norm_le_iff]
    intro σ
    exact le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
lemma abs_repr_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) (i : ι) :
    |(β.repr x i : ℝ)| ≤ basisSupNorm β x :=
  le_ciSup (f := fun i => |(β.repr x i : ℝ)|) (Set.finite_range _).bddAbove i
lemma basisSupNorm_nonneg {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    0 ≤ basisSupNorm β x := Real.iSup_nonneg fun _ => abs_nonneg _
noncomputable def cvec {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) : (K →+* ℂ) → ℂ :=
  canonicalEmbedding K (((β i : a) : 𝓞 K) : K)
lemma canonicalEmbedding_eq_sum {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canonicalEmbedding K (((x : a) : 𝓞 K) : K) = ∑ i, ((β.repr x i : ℤ) : ℂ) • cvec β i := by
  let f : a →+ ((K →+* ℂ) → ℂ) :=
    ((canonicalEmbedding K).toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = canonicalEmbedding K (((y : a) : 𝓞 K) : K) := fun _ => rfl
  rw [← hf]
  conv_lhs => rw [← β.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, Int.cast_smul_eq_zsmul]
  rfl
lemma span_cvec_eq_top {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ⊤ ≤ Submodule.span ℂ (Set.range (cvec β)) := by
  rw [← (canonicalEmbedding.latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  set m : ℕ := Ideal.absNorm a
  have hm : m ≠ 0 := by simpa [m, Ideal.absNorm_eq_zero_iff] using ha
  have hy : ((m : 𝓞 K) * RingOfIntegers.basis K j) ∈ a :=
    Ideal.mul_mem_right _ _ (Ideal.absNorm_mem a)
  have h1 := canonicalEmbedding_eq_sum β ⟨_, hy⟩
  have hmem : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) ∈
      Submodule.span ℂ (Set.range (cvec β)) := by
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : canonicalEmbedding K ((((⟨_, hy⟩ : a) : 𝓞 K)) : K) =
      (m : ℂ) • canonicalEmbedding.latticeBasis K j := by
    rw [canonicalEmbedding.latticeBasis_apply, integralBasis_apply]
    ext σ
    simp [canonicalEmbedding.apply_at]
  rw [h2] at hmem
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have := Submodule.smul_mem _ (m : ℂ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hmC, one_smul] at this
lemma card_eq_finrank_of_basis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Fintype.card ι = finrank ℂ ((K →+* ℂ) → ℂ) := by
  rw [Module.finrank_fintype_fun_eq_card, Embeddings.card K ℂ, ← RingOfIntegers.rank,
    Module.finrank_eq_card_chooseBasisIndex]
  exact Ideal.rank_eq (RingOfIntegers.basis K) ha β
noncomputable def cBasis {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    Basis ι ℂ ((K →+* ℂ) → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (cvec β) (span_cvec_eq_top ha β) (card_eq_finrank_of_basis ha β)
lemma cBasis_repr {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x : a) (i : ι) :
    (cBasis ha β).repr (canonicalEmbedding K (((x : a) : 𝓞 K) : K)) i = ((β.repr x i : ℤ) : ℂ) := by
  have h : canonicalEmbedding K (((x : a) : 𝓞 K) : K) =
      ∑ i, ((β.repr x i : ℤ) : ℂ) • cBasis ha β i := by
    rw [canonicalEmbedding_eq_sum β x]; simp [cBasis]
  rw [h, Basis.repr_sum_self]
theorem basisSupNorm_le_canNorm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ x : a, basisSupNorm β x ≤ C1 * canNorm (((x : a) : 𝓞 K) : K) := by
  let L : ι → (((K →+* ℂ) → ℂ) →L[ℂ] ℂ) :=
    fun i => LinearMap.toContinuousLinearMap ((cBasis ha β).coord i)
  refine ⟨∑ i, ‖L i‖, by positivity, fun x => ?_⟩
  rw [canNorm_eq_norm]
  apply Real.iSup_le _ (by positivity)
  intro i
  have h1 : |(β.repr x i : ℝ)| = ‖L i (canonicalEmbedding K (((x : a) : 𝓞 K) : K))‖ := by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, cBasis_repr]
    rw [Complex.norm_intCast]
  rw [h1]
  calc _ ≤ ‖L i‖ * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ := (L i).le_opNorm _
    _ ≤ (∑ j, ‖L j‖) * ‖canonicalEmbedding K (((x : a) : 𝓞 K) : K)‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => (L j).opNorm_nonneg)
            (Finset.mem_univ i)) (norm_nonneg _)
theorem canNorm_le_basisSupNorm {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (x : a) :
    canNorm (((x : a) : 𝓞 K) : K) ≤ (∑ i, ‖cvec β i‖) * basisSupNorm β x := by
  rw [canNorm_eq_norm, canonicalEmbedding_eq_sum β x, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact abs_repr_le_basisSupNorm β x i
theorem exists_normLengthCompatible {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ CK : ℝ, 1 < CK ∧ NormLengthCompatible CK β := by
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm ha β
  set C2 := ∑ i, ‖cvec β i‖ with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  set s : ℝ := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) with hsdef
  have hN : (0 : ℝ) < Ideal.absNorm a := by
    have : Ideal.absNorm a ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using ha
    exact_mod_cast Nat.pos_of_ne_zero this
  have hs : 0 < s := Real.rpow_pos_of_pos hN _
  have hCK : 0 < 2 + C1 * s + C2 / s := by positivity
  have hgt : 1 < 2 + C1 * s + C2 / s := by
    have : 0 ≤ C1 * s + C2 / s := by positivity
    linarith
  refine ⟨2 + C1 * s + C2 / s, hgt, fun x => ⟨?_, ?_⟩⟩
  · have hcn : 0 ≤ canNorm (((x : a) : 𝓞 K) : K) := by
      rw [canNorm_eq_norm]; exact norm_nonneg _
    rw [mul_assoc, inv_mul_le_iff₀ hCK]
    calc s * basisSupNorm β x ≤ s * (C1 * canNorm (((x : a) : 𝓞 K) : K)) :=
          mul_le_mul_of_nonneg_left (h1 x) hs.le
      _ = (C1 * s) * canNorm (((x : a) : 𝓞 K) : K) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hcn
          have : 0 ≤ C2 / s := by positivity
          linarith
  · calc canNorm (((x : a) : 𝓞 K) : K) ≤ C2 * basisSupNorm β x := canNorm_le_basisSupNorm β x
      _ ≤ (2 + C1 * s + C2 / s) * s * basisSupNorm β x := by
        apply mul_le_mul_of_nonneg_right _ (basisSupNorm_nonneg β x)
        have : (2 + C1 * s + C2 / s) * s = 2 * s + C1 * s * s + C2 := by
          field_simp
        rw [this]
        have : 0 ≤ C1 * s * s := by positivity
        linarith
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorIdeals ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Finset
variable {K : Type*} [Field K] [NumberField K]
lemma finite_dvd_ideal {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : {d : Ideal (𝓞 K) | d ∣ c}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (Ideal.absNorm c)).subset fun d hd =>
    Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
      (map_dvd Ideal.absNorm hd)
noncomputable def idealDivs (c : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  if hc : c = ⊥ then ∅ else (finite_dvd_ideal hc).toFinset
lemma mem_idealDivs {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) : d ∈ idealDivs c ↔ d ∣ c := by
  unfold idealDivs; rw [dif_neg hc, Set.Finite.mem_toFinset]; rfl
lemma ne_bot_of_dvd {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) (h : d ∣ c) : d ≠ ⊥ := by
  rintro rfl; exact hc (zero_dvd_iff.mp h)
lemma isMaximal_of_prime {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) : p.IsMaximal :=
  hp.isMaximal hp0
lemma vonMangoldtK_primePow {p : Ideal (𝓞 K)} (hp : p.IsPrime) (hp0 : p ≠ ⊥) {j : ℕ}
    (hj : 1 ≤ j) : vonMangoldtK (p ^ j) = Real.log (Ideal.absNorm p) := by
  have h : ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ p ^ j = q ^ m :=
    ⟨p, hp, hp0, j, hj, rfl⟩
  unfold vonMangoldtK
  rw [dif_pos h]
  obtain ⟨hq, hq0, m, hm, hpq⟩ := h.choose_spec
  have hle : p ≤ h.choose := by
    haveI := hq
    apply Ideal.IsPrime.le_of_pow_le (n := j)
    exact hpq.le.trans (Ideal.pow_le_self (by omega))
  exact congrArg (fun q : Ideal (𝓞 K) => Real.log (Ideal.absNorm q : ℝ)) ((isMaximal_of_prime hp hp0).eq_of_le hq.ne_top hle).symm
lemma vonMangoldtK_top : vonMangoldtK (⊤ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨q, hq, _, m, hm, hqm⟩
  apply hq.ne_top
  rw [eq_top_iff, hqm]; exact Ideal.pow_le_self (by omega)
lemma vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) :
    ∃ q : Ideal (𝓞 K), q.IsPrime ∧ q ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ d = q ^ m := by
  unfold vonMangoldtK at h
  by_contra hc; rw [dif_neg hc] at h; exact h rfl
lemma ne_top_of_vonMangoldtK_ne_zero {d : Ideal (𝓞 K)} (h : vonMangoldtK d ≠ 0) : d ≠ ⊤ := by
  rintro rfl; exact h vonMangoldtK_top
lemma absNorm_pos {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) : 0 < Ideal.absNorm c :=
  Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
lemma idealDivs_primePow {p : Ideal (𝓞 K)} (hp : Prime p) (i : ℕ) :
    idealDivs (p ^ i) = (range (i + 1)).image (p ^ ·) := by
  have hpi : p ^ i ≠ ⊥ := pow_ne_zero _ hp.ne_zero
  ext d
  rw [mem_idealDivs hpi, dvd_prime_pow hp, mem_image]
  simp only [mem_range, associated_iff_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
lemma idealDivs_top : idealDivs (⊤ : Ideal (𝓞 K)) = {⊤} := by
  ext d
  rw [mem_idealDivs (by simp), mem_singleton]
  constructor
  · intro h; exact Ideal.isUnit_iff.mp (isUnit_of_dvd_unit h (Ideal.isUnit_iff.mpr rfl))
  · rintro rfl; exact dvd_rfl
theorem sum_idealDivs_vonMangoldtK (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    ∑ d ∈ idealDivs c, vonMangoldtK d = Real.log (Ideal.absNorm c) := by
  classical
  induction c using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hc
  | h1 hu =>
    rename_i x
    rw [Ideal.isUnit_iff.mp hu, idealDivs_top, sum_singleton, vonMangoldtK_top,
      Ideal.absNorm_top]; simp
  | hpr i hp =>
    rename_i p
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hN2 : 1 < Ideal.absNorm p := by
      have h0 := absNorm_pos hp0
      have h1 : Ideal.absNorm p ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpP.ne_top
      omega
    have hinj : Set.InjOn (fun j : ℕ => p ^ j) (range (i + 1) : Set ℕ) := by
      intro a _ b _ hab
      have := congrArg Ideal.absNorm hab
      simp only [map_pow] at this
      exact Nat.pow_right_injective hN2 this
    rw [idealDivs_primePow hp, sum_image hinj, map_pow, Nat.cast_pow, Real.log_pow,
      Finset.sum_range_succ']
    have : ∀ j ∈ range i, vonMangoldtK (p ^ (j + 1)) = Real.log (Ideal.absNorm p) :=
      fun j _ => vonMangoldtK_primePow hpP hp0 (by omega)
    rw [sum_congr rfl this, sum_const, card_range, pow_zero, Ideal.one_eq_top, vonMangoldtK_top, nsmul_eq_mul]
    ring
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx0 : x ≠ ⊥ := by rintro rfl; exact hc (by simp)
    have hy0 : y ≠ ⊥ := by rintro rfl; exact hc (by simp)
    rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast (absNorm_pos hx0).ne')
      (by exact_mod_cast (absNorm_pos hy0).ne'), ← ihx hx0, ← ihy hy0]
    have hsplit : ∀ d ∈ idealDivs (x * y), vonMangoldtK d =
        (if d ∣ x then vonMangoldtK d else 0) + (if d ∣ y then vonMangoldtK d else 0) := by
      intro d hd
      rw [mem_idealDivs hc] at hd
      by_cases hΛ : vonMangoldtK d = 0
      · simp [hΛ]
      have hnot : ¬ (d ∣ x ∧ d ∣ y) := by
        rintro ⟨h1, h2⟩
        exact ne_top_of_vonMangoldtK_ne_zero hΛ (Ideal.isUnit_iff.mp (hxy h1 h2))
      obtain ⟨q, hq, hq0, m, hm, rfl⟩ := vonMangoldtK_ne_zero hΛ
      have hqprime : Prime q := (Ideal.prime_iff_isPrime hq0).mpr hq
      have hqxy : q ∣ x * y := (dvd_pow_self q (by omega)).trans hd
      rcases hqprime.dvd_or_dvd hqxy with hqx | hqy
      · have hrel : IsRelPrime (q ^ m) y := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzy; exact hxy (hzq.trans hqx) hzy
        have hdx : q ^ m ∣ x := hrel.dvd_of_dvd_mul_right hd
        have hdy : ¬ q ^ m ∣ y := fun h => hnot ⟨hdx, h⟩
        simp [hdx, hdy]
      · have hrel : IsRelPrime (q ^ m) x := by
          refine IsRelPrime.pow_left ?_
          intro z hzq hzx; exact hxy hzx (hzq.trans hqy)
        have hdy : q ^ m ∣ y := hrel.dvd_of_dvd_mul_left hd
        have hdx : ¬ q ^ m ∣ x := fun h => hnot ⟨h, hdy⟩
        simp [hdx, hdy]
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_filter, ← sum_filter]
    have hfx : (idealDivs (x * y)).filter (· ∣ x) = idealDivs x := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hx0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_right x y), h⟩⟩
    have hfy : (idealDivs (x * y)).filter (· ∣ y) = idealDivs y := by
      ext d; rw [mem_filter, mem_idealDivs hc, mem_idealDivs hy0]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left y x), h⟩⟩
    rw [hfx, hfy]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorUniformBasis ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module NumberField.InfinitePlace Finset
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma nlc_mono {C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C') {a : Ideal (𝓞 K)} {β : Basis ι ℤ a}
    (h : NormLengthCompatible C β) : NormLengthCompatible C' β := by
  intro x
  obtain ⟨h1, h2⟩ := h x
  have hs : 0 ≤ (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by positivity
  have hb := basisSupNorm_nonneg β x
  have hsb := mul_nonneg hs hb
  constructor
  · refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_right (inv_anti₀ hC hCC) hsb
    linarith
  · refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right hCC hsb
    linarith
lemma canNorm_le_mul {x z : K} {M : ℝ} (hM : 0 ≤ M) (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ M * ‖σ z‖) :
    canNorm x ≤ M * canNorm z :=
  ciSup_le fun σ => (h σ).trans (mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun σ : K →+* ℂ => ‖σ z‖) (Set.finite_range _).bddAbove σ) hM)
lemma mul_canNorm_le {x z : K} {m : ℝ} (hm : 0 < m) (h : ∀ σ : K →+* ℂ, m * ‖σ z‖ ≤ ‖σ x‖) :
    m * canNorm z ≤ canNorm x := by
  have : canNorm z ≤ canNorm x / m := ciSup_le fun σ => by
    rw [le_div_iff₀ hm]
    have := le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
    change ‖σ x‖ ≤ canNorm x at this
    linarith [h σ]
  calc m * canNorm z ≤ m * (canNorm x / m) := mul_le_mul_of_nonneg_left this hm.le
    _ = canNorm x := by field_simp
section Transfer
variable {a b : Ideal (𝓞 K)} {x y : 𝓞 K} (hxy : Ideal.span {x} * a = Ideal.span {y} * b)
include hxy
lemma transfer_exists (z : b) : ∃ t : a, x * (t : 𝓞 K) = y * z := by
  have h : y * (z : 𝓞 K) ∈ Ideal.span {y} * b :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self y) z.2
  rw [← hxy, Ideal.mem_span_singleton_mul] at h
  obtain ⟨t, ht, hteq⟩ := h
  exact ⟨⟨t, ht⟩, hteq⟩
noncomputable def transferFun (z : b) : a := (transfer_exists hxy z).choose
lemma transferFun_spec (z : b) : x * (transferFun hxy z : 𝓞 K) = y * z :=
  (transfer_exists hxy z).choose_spec
noncomputable def transferLin (hx : x ≠ 0) : b →ₗ[ℤ] a where
  toFun := transferFun hxy
  map_add' z1 z2 := by
    apply Subtype.ext; apply mul_left_cancel₀ hx
    rw [transferFun_spec hxy, Submodule.coe_add, Submodule.coe_add, mul_add, mul_add,
      transferFun_spec hxy, transferFun_spec hxy]
  map_smul' c z := by
    simp only [RingHom.id_apply]
    apply Subtype.ext; apply mul_left_cancel₀ hx
    have h1 : ((c • z : b) : 𝓞 K) = (c : 𝓞 K) * (z : 𝓞 K) := by
      rw [← zsmul_eq_mul]; rfl
    have h2 : ((c • transferFun hxy z : a) : 𝓞 K) = (c : 𝓞 K) * (transferFun hxy z : 𝓞 K) := by
      rw [← zsmul_eq_mul]; rfl
    rw [transferFun_spec hxy, h1, h2, mul_left_comm x, transferFun_spec hxy]
    ring
lemma transferLin_bijective (hx : x ≠ 0) (hy : y ≠ 0) :
    Function.Bijective (transferLin hxy hx) := by
  constructor
  · intro z1 z2 h
    have h' := congrArg (fun t : a => x * (t : 𝓞 K)) h
    simp only [transferLin, LinearMap.coe_mk, AddHom.coe_mk, transferFun_spec hxy] at h'
    exact Subtype.ext (mul_left_cancel₀ hy h')
  · intro t
    have h : x * (t : 𝓞 K) ∈ Ideal.span {x} * a :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) t.2
    rw [hxy, Ideal.mem_span_singleton_mul] at h
    obtain ⟨z, hz, hzeq⟩ := h
    refine ⟨⟨z, hz⟩, Subtype.ext (mul_left_cancel₀ hx ?_)⟩
    simp only [transferLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [transferFun_spec hxy, hzeq]
noncomputable def transferEquiv (hx : x ≠ 0) (hy : y ≠ 0) : b ≃ₗ[ℤ] a :=
  LinearEquiv.ofBijective (transferLin hxy hx) (transferLin_bijective hxy hx hy)
lemma transferEquiv_spec (hx : x ≠ 0) (hy : y ≠ 0) (z : b) :
    x * (transferEquiv hxy hx hy z : 𝓞 K) = y * z :=
  transferFun_spec hxy z
lemma norm_sigma_transfer (hx : x ≠ 0) (hy : y ≠ 0) (t : a) (σ : K →+* ℂ) :
    ‖σ (((t : 𝓞 K) : K))‖ = ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ *
      ‖σ ((((transferEquiv hxy hx hy).symm t : b) : 𝓞 K) : K)‖ := by
  set z := (transferEquiv hxy hx hy).symm t
  have h := transferEquiv_spec hxy hx hy z
  rw [LinearEquiv.apply_symm_apply] at h
  have hK : ((x : 𝓞 K) : K) * ((t : 𝓞 K) : K) = ((y : 𝓞 K) : K) * ((z : 𝓞 K) : K) := by
    exact_mod_cast h
  have hσ := congrArg (fun r => ‖σ r‖) hK
  simp only [map_mul, norm_mul] at hσ
  have hx' : ‖σ ((x : 𝓞 K) : K)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, map_ne_zero]; exact_mod_cast hx
  field_simp
  linarith
theorem nlc_transfer (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ ⊥) (hb : b ≠ ⊥) (β : Basis ι ℤ b)
    (Cb : ℝ) (hCb : 0 < Cb) (hβ : NormLengthCompatible Cb β) (D : ℝ)
    (hbal : ∀ σ : K →+* ℂ, |Real.log (‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖) -
      (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm b)) / finrank ℚ K| ≤ D) :
    NormLengthCompatible (Real.exp D * Cb) (β.map (transferEquiv hxy hx hy)) := by
  intro t
  set e := transferEquiv hxy hx hy
  set z := e.symm t
  set n : ℝ := (finrank ℚ K : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNb : (0 : ℝ) < Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  set ℓ : ℝ := (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm b)) / n
  have hsupp : basisSupNorm (β.map e) t = basisSupNorm β z := by
    unfold basisSupNorm; simp [Basis.map_repr, z]
  have hra : (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / n) =
      Real.exp ℓ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) := by
    rw [Real.rpow_def_of_pos hNa, Real.rpow_def_of_pos hNb, ← Real.exp_add]
    congr 1; simp only [ℓ]; field_simp; ring
  obtain ⟨hb1, hb2⟩ := hβ z
  have hratio : ∀ σ : K →+* ℂ, Real.exp (ℓ - D) ≤ ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ ∧
      ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ ≤ Real.exp (ℓ + D) := by
    intro σ
    have hx' : 0 < ‖σ ((x : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hx
    have hy' : 0 < ‖σ ((y : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hy
    have hq : 0 < ‖σ ((y : 𝓞 K) : K)‖ / ‖σ ((x : 𝓞 K) : K)‖ := div_pos hy' hx'
    have h := abs_le.mp (hbal σ)
    constructor
    · rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr (by simp only [ℓ, n] at h ⊢; linarith)
    · rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr (by simp only [ℓ, n] at h ⊢; linarith)
  have hsb := basisSupNorm_nonneg β z
  have hsbn : 0 ≤ (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) := by positivity
  have hcanup : canNorm (((t : a) : 𝓞 K) : K) ≤ Real.exp (ℓ + D) * canNorm (((z : b) : 𝓞 K) : K) :=
    canNorm_le_mul (Real.exp_pos _).le fun σ => by
      rw [norm_sigma_transfer hxy hx hy t σ]
      exact mul_le_mul_of_nonneg_right (hratio σ).2 (norm_nonneg _)
  have hcanlo : Real.exp (ℓ - D) * canNorm (((z : b) : 𝓞 K) : K) ≤ canNorm (((t : a) : 𝓞 K) : K) :=
    mul_canNorm_le (Real.exp_pos _) fun σ => by
      rw [norm_sigma_transfer hxy hx hy t σ]
      exact mul_le_mul_of_nonneg_right (hratio σ).1 (norm_nonneg _)
  rw [hsupp]
  have hn' : (1 : ℝ) / finrank ℚ K = 1 / n := rfl
  rw [hn'] at hb1 hb2 ⊢
  rw [hra]
  have hexpD : Real.exp (ℓ + D) = Real.exp D * Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
  have hexpD' : Real.exp (ℓ - D) = (Real.exp D)⁻¹ * Real.exp ℓ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hEl := (Real.exp_pos ℓ).le
  constructor
  · refine le_trans ?_ hcanlo
    rw [hexpD', mul_inv]
    have := mul_le_mul_of_nonneg_left hb1 (mul_nonneg (inv_nonneg.mpr (Real.exp_pos D).le) hEl)
    calc (Real.exp D)⁻¹ * Cb⁻¹ * (Real.exp ℓ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n)) *
          basisSupNorm β z
        = (Real.exp D)⁻¹ * Real.exp ℓ * (Cb⁻¹ * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) *
          basisSupNorm β z) := by ring
      _ ≤ _ := this
  · refine hcanup.trans ?_
    rw [hexpD]
    have := mul_le_mul_of_nonneg_left hb2 (mul_nonneg (Real.exp_pos D).le hEl)
    calc Real.exp D * Real.exp ℓ * canNorm (((z : b) : 𝓞 K) : K)
        ≤ Real.exp D * Real.exp ℓ * (Cb * (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / n) *
          basisSupNorm β z) := this
      _ = _ := by ring
end Transfer
lemma absNorm_span_eq_abs_norm (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = |(Algebra.norm ℚ (x : K) : ℝ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
theorem exists_uniform_normLengthCompatible : ∃ CK : ℝ, 1 < CK ∧
    ∀ a : Ideal (𝓞 K), a ≠ ⊥ →
      ∃ β : Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ a, NormLengthCompatible CK β := by
  classical
  set ι0 := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let rep : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ := fun c => (ClassGroup.mk0_surjective c).choose
  have hrep : ∀ c, ClassGroup.mk0 (rep c) = c := fun c => (ClassGroup.mk0_surjective c).choose_spec
  have hrep0 : ∀ c, ((rep c : Ideal (𝓞 K))) ≠ ⊥ := fun c =>
    nonZeroDivisors.coe_ne_zero (rep c)
  let βc : ∀ c, Basis ι0 ℤ (rep c : Ideal (𝓞 K)) := fun c =>
    Ideal.selfBasis (RingOfIntegers.basis K) _ (hrep0 c)
  have hC : ∀ c, ∃ C : ℝ, 1 < C ∧ NormLengthCompatible C (βc c) := fun c =>
    exists_normLengthCompatible (hrep0 c) (βc c)
  let Cc : ClassGroup (𝓞 K) → ℝ := fun c => (hC c).choose
  have hCc : ∀ c, 1 < Cc c ∧ NormLengthCompatible (Cc c) (βc c) := fun c => (hC c).choose_spec
  set Cmax : ℝ := ∑ c, Cc c
  have hCmax : ∀ c, Cc c ≤ Cmax := fun c =>
    Finset.single_le_sum (f := Cc) (fun c' _ => (zero_lt_one.trans (hCc c').1).le) (mem_univ c)
  obtain ⟨Cb, hCb0, hbal⟩ := exists_unit_balanced (K := K)
  set D : ℝ := 2 * Cb
  refine ⟨Real.exp D * (Cmax + 1), ?_, fun a ha => ?_⟩
  · have h1 : 1 ≤ Real.exp D := Real.one_le_exp (by positivity)
    have h2 : 1 < Cmax + 1 := by
      have := hCmax (1 : ClassGroup (𝓞 K)); have := (hCc 1).1; linarith
    nlinarith
  set a0 : (Ideal (𝓞 K))⁰ := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
  set c := ClassGroup.mk0 a0
  have hcl : ClassGroup.mk0 a0 = ClassGroup.mk0 (rep c) := (hrep c).symm
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl
  obtain ⟨u, hu⟩ := hbal x hx
  obtain ⟨u', hu'⟩ := hbal y hy
  set x' : 𝓞 K := x * (u : 𝓞 K)
  set y' : 𝓞 K := y * (u' : 𝓞 K)
  have hx' : x' ≠ 0 := mul_ne_zero hx u.ne_zero
  have hy' : y' ≠ 0 := mul_ne_zero hy u'.ne_zero
  have hxy' : Ideal.span {x'} * a = Ideal.span {y'} * (rep c : Ideal (𝓞 K)) := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, Ideal.span_singleton_mul_right_unit u'.isUnit]
    exact hxy
  have hnorm := congrArg (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ)) hxy
  simp only [map_mul, Nat.cast_mul, absNorm_span_eq_abs_norm] at hnorm
  have hNx : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| := by
    rw [← absNorm_span_eq_abs_norm]
    exact_mod_cast absNorm_pos (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hNy : 0 < |(Algebra.norm ℚ (y : K) : ℝ)| := by
    rw [← absNorm_span_eq_abs_norm]
    exact_mod_cast absNorm_pos (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNb : (0 : ℝ) < Ideal.absNorm (rep c : Ideal (𝓞 K)) := by
    exact_mod_cast absNorm_pos (hrep0 c)
  have hlog : Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm (rep c : Ideal (𝓞 K))) =
      Real.log |(Algebra.norm ℚ (y : K) : ℝ)| - Real.log |(Algebra.norm ℚ (x : K) : ℝ)| := by
    have := congrArg Real.log hnorm
    rw [Real.log_mul hNx.ne' hNa.ne', Real.log_mul hNy.ne' hNb.ne'] at this
    linarith
  have hbal' : ∀ σ : K →+* ℂ, |Real.log (‖σ ((y' : 𝓞 K) : K)‖ / ‖σ ((x' : 𝓞 K) : K)‖) -
      (Real.log (Ideal.absNorm a) - Real.log (Ideal.absNorm (rep c : Ideal (𝓞 K)))) /
        finrank ℚ K| ≤ D := by
    intro σ
    have h1 := hu (InfinitePlace.mk σ)
    have h2 := hu' (InfinitePlace.mk σ)
    rw [InfinitePlace.apply] at h1 h2
    have ex : ((x' : 𝓞 K) : K) = (x : K) * ((u : 𝓞 K) : K) := by simp [x']
    have ey : ((y' : 𝓞 K) : K) = (y : K) * ((u' : 𝓞 K) : K) := by simp [y']
    have hxpos : 0 < ‖σ ((x' : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hx'
    have hypos : 0 < ‖σ ((y' : 𝓞 K) : K)‖ := by
      rw [norm_pos_iff, map_ne_zero]; exact_mod_cast hy'
    rw [Real.log_div hypos.ne' hxpos.ne', hlog, ex, ey]
    rw [ex] at hxpos; rw [ey] at hypos
    have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    have e1 : (Real.log |(Algebra.norm ℚ (y : K) : ℝ)| - Real.log |(Algebra.norm ℚ (x : K) : ℝ)|)
        / finrank ℚ K = Real.log |(Algebra.norm ℚ (y : K) : ℝ)| / finrank ℚ K -
          Real.log |(Algebra.norm ℚ (x : K) : ℝ)| / finrank ℚ K := sub_div _ _ _
    rw [e1]
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  refine ⟨(βc c).map (transferEquiv hxy' hx' hy'), ?_⟩
  have hT := nlc_transfer hxy' hx' hy' ha (hrep0 c) (βc c) (Cc c)
    (zero_lt_one.trans (hCc c).1) (hCc c).2 D hbal'
  refine nlc_mono (mul_pos (Real.exp_pos D) (zero_lt_one.trans (hCc c).1)) ?_ hT
  exact mul_le_mul_of_nonneg_left (by linarith [hCmax c]) (Real.exp_pos D).le
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeI ===
section
namespace ManinKP.Kai
open Complex Finset
noncomputable def eK (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)
lemma eK_add (s t : ℝ) : eK (s + t) = eK s * eK t := by
  unfold eK; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma norm_eK (t : ℝ) : ‖eK t‖ = 1 := by
  unfold eK
  have : (2 * (Real.pi : ℂ) * (t : ℂ) * I) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma eK_zero : eK 0 = 1 := by simp [eK]
lemma eK_int (k : ℤ) : eK k = 1 := by
  unfold eK
  have : (2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * I) = k * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
lemma eK_sub_int (t : ℝ) (k : ℤ) : eK (t - k) = eK t := by
  rw [sub_eq_add_neg, eK_add, ← Int.cast_neg, eK_int, mul_one]
lemma eK_nat_mul (n : ℕ) (t : ℝ) : eK (n * t) = eK t ^ n := by
  induction n with
  | zero => simp [eK]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, eK_add, ih, pow_succ]
lemma conj_eK (t : ℝ) : (starRingEnd ℂ) (eK t) = eK (-t) := by
  unfold eK
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring
noncomputable def distZ (α : ℝ) : ℝ := |α - round α|
lemma distZ_nonneg (α : ℝ) : 0 ≤ distZ α := abs_nonneg _
lemma distZ_le_half (α : ℝ) : distZ α ≤ 1 / 2 := abs_sub_round α
lemma four_distZ_le_norm_eK_sub_one (α : ℝ) : 4 * distZ α ≤ ‖eK α - 1‖ := by
  have h1 : eK α = eK (α - round α) := (eK_sub_int α (round α)).symm
  have ht : |α - round α| ≤ 1 / 2 := abs_sub_round α
  set t := α - round α with ht_def
  have hform : eK t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold eK; congr 1; push_cast; ring
  rw [h1, hform, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have harg : 2 * Real.pi * t / 2 = Real.pi * t := by ring
  rw [harg, abs_mul, abs_two]
  have hsin : Real.sin (Real.pi * |t|) ≤ |Real.sin (Real.pi * t)| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_abs_self _
    · rw [h, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have hjordan : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg t])
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  show 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)|
  linarith
theorem norm_sum_range_eK_le (L : ℕ) (α c : ℝ) (h : 0 < distZ α) :
    ‖∑ k ∈ range L, eK (c + k * α)‖ ≤ 1 / (2 * distZ α) := by
  have hch := four_distZ_le_norm_eK_sub_one α
  have hpos : 0 < ‖eK α - 1‖ := by linarith
  have hz : eK α ≠ 1 := by
    intro h1; rw [h1, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hsum : ∑ k ∈ range L, eK (c + k * α) = eK c * ((eK α ^ L - 1) / (eK α - 1)) := by
    rw [← geom_sum_eq hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eK_add, eK_nat_mul]
  rw [hsum, norm_mul, norm_eK, one_mul, norm_div]
  have hnum : ‖eK α ^ L - 1‖ ≤ 2 := by
    calc ‖eK α ^ L - 1‖ ≤ ‖eK α ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eK, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * distZ α)]
lemma norm_sum_eK_le_card {α : Type*} (s : Finset α) (f : α → ℝ) :
    ‖∑ x ∈ s, eK (f x)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eK]
noncomputable def cap (L α : ℝ) : ℝ := if 0 < distZ α then min L (1 / (2 * distZ α)) else L
lemma cap_mono {L L' : ℝ} (h : L ≤ L') (α : ℝ) : cap L α ≤ cap L' α := by
  unfold cap; split_ifs
  · exact min_le_min_right _ h
  · exact h
lemma cap_le (L α : ℝ) : cap L α ≤ L := by
  unfold cap; split_ifs
  · exact min_le_left _ _
  · exact le_rfl
lemma cap_le_inv (L α : ℝ) (h : 0 < distZ α) : cap L α ≤ 1 / (2 * distZ α) := by
  unfold cap; rw [if_pos h]; exact min_le_right _ _
def OrdConnZ (F : Finset ℤ) : Prop := ∀ x ∈ F, ∀ y ∈ F, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ F
theorem norm_sum_ordConn_eK_le_cap (F : Finset ℤ) (hF : OrdConnZ F) (α c : ℝ) :
    ‖∑ k ∈ F, eK (c + k * α)‖ ≤ cap F.card α := by
  unfold cap
  split_ifs with h
  · refine le_min (norm_sum_eK_le_card _ _) ?_
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty, norm_zero]; positivity
    set m := F.min' hne
    set M := F.max' hne
    have hFeq : F = (range (M - m + 1).toNat).image (fun k : ℕ => m + (k : ℤ)) := by
      ext z; simp only [mem_image, mem_range]; constructor
      · intro hz
        have h1 := F.min'_le z hz
        have h2 := F.le_max' z hz
        exact ⟨(z - m).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        exact hF m (F.min'_mem hne) M (F.max'_mem hne) _ (by omega) (by omega)
    rw [hFeq, sum_image (by intro a _ b _ hab; simpa using hab)]
    have hre : ∀ k : ℕ, eK (c + (((m + (k : ℤ)) : ℤ) : ℝ) * α) =
        eK (c + (m : ℝ) * α + (k : ℝ) * α) := by
      intro k; congr 1; push_cast; ring
    simp only [hre]
    exact norm_sum_range_eK_le _ α _ h
  · exact norm_sum_eK_le_card _ _
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def ph (θ : ι → ℝ) (v : ι → ℤ) : ℝ := ∑ j, θ j * (v j : ℝ)
lemma ph_update (θ : ι → ℝ) (w : ι → ℤ) (i : ι) (k : ℤ) :
    ph θ (Function.update w i k) = ph θ w + θ i * ((k : ℝ) - w i) := by
  unfold ph
  have : ∑ j, θ j * ((Function.update w i k j : ℤ) : ℝ) =
      ∑ j, (θ j * (w j : ℝ) + if j = i then θ i * ((k : ℝ) - w i) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, if_true]; ring
    · simp only [Function.update_of_ne hj, hj, if_false, add_zero]
  rw [this, Finset.sum_add_distrib]
  simp
def LineConvex (B : Finset (ι → ℤ)) (i : ι) : Prop :=
  ∀ v ∈ B, ∀ w ∈ B, (∀ j, j ≠ i → v j = w j) → ∀ k : ℤ, v i ≤ k → k ≤ w i →
    Function.update v i k ∈ B
lemma card_Icc_neg_real (R : ℤ) (hR : 0 ≤ R) : ((Finset.Icc (-R) R).card : ℝ) = 2 * R + 1 := by
  rw [Int.card_Icc]
  have : R + 1 - -R = 2 * R + 1 := by ring
  rw [this]
  have h2 : (((2 * R + 1).toNat : ℕ) : ℝ) = ((2 * R + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 2 * R + 1 by omega)
  rw [h2]; push_cast; ring
lemma card_hyperplane_box (i : ι) (R : ℤ) (hR : 0 ≤ R) :
    ((Fintype.piFinset fun j : ι => if j = i then ({0} : Finset ℤ) else Finset.Icc (-R) R).card
      : ℝ) = (2 * R + 1) ^ (Fintype.card ι - 1) := by
  rw [Fintype.card_piFinset]; push_cast
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [if_pos rfl, Finset.card_singleton, Nat.cast_one, mul_one]
  rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)])]
  rw [Finset.prod_congr rfl (fun j _ => card_Icc_neg_real R hR), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
theorem norm_sum_eK_le_of_lineConvex (B : Finset (ι → ℤ)) (i : ι) (hB : LineConvex B i)
    (R : ℤ) (hR : 0 ≤ R) (hbox : ∀ v ∈ B, ∀ j, |v j| ≤ R) (θ : ι → ℝ) :
    ‖∑ v ∈ B, eK (ph θ v)‖ ≤ (2 * R + 1) ^ (Fintype.card ι - 1) * cap (2 * R + 1) (θ i) := by
  set g : (ι → ℤ) → (ι → ℤ) := fun v => Function.update v i 0 with hg
  set T := B.image g
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := T) (fun v hv => mem_image_of_mem g hv)]
  have hfib : ∀ w ∈ T, ‖∑ v ∈ B with g v = w, eK (ph θ v)‖ ≤ cap (2 * R + 1) (θ i) := by
    intro w hw
    have hwi : w i = 0 := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hw; simp [hg]
    set Fv := B.filter (fun v => g v = w)
    have hrec : ∀ v ∈ Fv, v = Function.update w i (v i) := by
      intro v hv
      have hv' : g v = w := (mem_filter.mp hv).2
      rw [← hv', hg]; simp
    have hinj : Set.InjOn (fun v : ι → ℤ => v i) Fv := by
      intro v1 h1 v2 h2 heq
      rw [hrec v1 h1, hrec v2 h2]; simp only at heq; rw [heq]
    · have hsum : ∑ v ∈ Fv, eK (ph θ v) = ∑ k ∈ Fv.image (fun v => v i), eK (ph θ w + k * θ i) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun v hv => ?_
        conv_lhs => rw [hrec v hv]
        rw [ph_update, hwi]; congr 1; push_cast; ring
      rw [hsum]
      have hconn : OrdConnZ (Fv.image fun v => v i) := by
        intro x hx y hy z hxz hzy
        obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx
        obtain ⟨v2, hv2, rfl⟩ := mem_image.mp hy
        have hv1B := (mem_filter.mp hv1).1
        have hv2B := (mem_filter.mp hv2).1
        have hagree : ∀ j, j ≠ i → v1 j = v2 j := by
          intro j hj
          rw [hrec v1 hv1, hrec v2 hv2]; simp [Function.update_of_ne hj]
        have hmem := hB v1 hv1B v2 hv2B hagree z hxz hzy
        refine mem_image.mpr ⟨Function.update v1 i z, mem_filter.mpr ⟨hmem, ?_⟩, by simp⟩
        have hg1 : g v1 = w := (mem_filter.mp hv1).2
        rw [← hg1, hg]; simp
      refine (norm_sum_ordConn_eK_le_cap _ hconn _ _).trans (cap_mono ?_ _)
      have hsub : (Fv.image fun v => v i) ⊆ Finset.Icc (-R) R := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
        have := hbox v (mem_filter.mp hv).1 i
        rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.mp this]
      rw [← card_Icc_neg_real R hR]
      exact_mod_cast Finset.card_le_card hsub
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcapnn : 0 ≤ cap (2 * R + 1) (θ i) := by
    unfold cap; split_ifs
    · exact le_min (by have : (0 : ℝ) ≤ R := by exact_mod_cast hR
                       linarith) (by positivity)
    · have : (0 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
  refine mul_le_mul_of_nonneg_right ?_ hcapnn
  have hTsub : T ⊆ Fintype.piFinset fun j : ι =>
      if j = i then ({0} : Finset ℤ) else Finset.Icc (-R) R := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    rw [Fintype.mem_piFinset]; intro j
    by_cases hj : j = i
    · subst hj; simp [hg]
    · rw [if_neg hj]; simp only [hg, Function.update_of_ne hj]
      have := hbox v hv j
      rw [Finset.mem_Icc]; constructor <;> linarith [abs_le.mp this]
  rw [← card_hyperplane_box i R hR]
  exact_mod_cast Finset.card_le_card hTsub
noncomputable def latticeIn (S : Set (ι → ℝ)) (R : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : ι => Finset.Icc (-R) R).filter
    fun v => (fun j => (v j : ℝ)) ∈ S
lemma mem_latticeIn {S : Set (ι → ℝ)} {R : ℤ} {v : ι → ℤ} :
    v ∈ latticeIn S R ↔ (∀ j, |v j| ≤ R) ∧ (fun j => (v j : ℝ)) ∈ S := by
  classical
  unfold latticeIn
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]
lemma lineConvex_latticeIn {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (i : ι) :
    LineConvex (latticeIn S R) i := by
  intro v hv w hw hagree k hvk hkw
  rw [mem_latticeIn] at hv hw ⊢
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      have h1 := abs_le.mp (hv.1 j); have h2 := abs_le.mp (hw.1 j)
      rw [abs_le]; constructor <;> linarith
    · rw [Function.update_of_ne hj]; exact hv.1 j
  · rcases eq_or_lt_of_le hvk with heq | hlt
    · subst heq; simpa using hv.2
    have hlt' : v i < w i := lt_of_lt_of_le hlt hkw
    have hd : (0 : ℝ) < (w i : ℝ) - v i := by
      have : ((v i : ℤ) : ℝ) < (w i : ℝ) := by exact_mod_cast hlt'
      linarith
    set a : ℝ := ((w i : ℝ) - k) / ((w i : ℝ) - v i)
    set b : ℝ := ((k : ℝ) - v i) / ((w i : ℝ) - v i)
    have ha : 0 ≤ a := div_nonneg (by have : ((k : ℤ) : ℝ) ≤ w i := by exact_mod_cast hkw
                                      linarith) hd.le
    have hb : 0 ≤ b := div_nonneg (by have : ((v i : ℤ) : ℝ) ≤ k := by exact_mod_cast hvk
                                      linarith) hd.le
    have hab : a + b = 1 := by
      simp only [a, b]; field_simp; ring
    have hcomb := hS hv.2 hw.2 ha hb hab
    convert hcomb using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, a, b]
      field_simp; ring
    · rw [Function.update_of_ne hj, hagree j hj]
      have : a * (w j : ℝ) + b * (w j : ℝ) = (a + b) * w j := by ring
      rw [this, hab, one_mul]
theorem norm_sum_convex_eK_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R)
    (θ : ι → ℝ) (i : ι) :
    ‖∑ v ∈ latticeIn S R, eK (ph θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι - 1) * cap (2 * R + 1) (θ i) :=
  norm_sum_eK_le_of_lineConvex _ i (lineConvex_latticeIn hS R i) R hR
    (fun v hv => (mem_latticeIn.mp hv).1) θ
theorem norm_sum_convex_eK_le_inv {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R)
    (θ : ι → ℝ) (i : ι) (hθ : 0 < distZ (θ i)) :
    ‖∑ v ∈ latticeIn S R, eK (ph θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι - 1) * (1 / (2 * distZ (θ i))) :=
  (norm_sum_convex_eK_le hS R hR θ i).trans
    (mul_le_mul_of_nonneg_left (cap_le_inv _ _ hθ) (by
      have : (0 : ℝ) ≤ R := by exact_mod_cast hR
      positivity))
lemma ph_mulVec (θ : ι → ℝ) (M : Matrix ι ι ℤ) (u : ι → ℤ) :
    ph θ (M.mulVec u) = ph (fun j => ∑ k, θ k * (M k j : ℝ)) u := by
  unfold ph Matrix.mulVec dotProduct
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeII ===
section
namespace ManinKP.Kai
open Complex Finset
theorem norm_bilinear_sq_le {α β : Type*} (X : Finset α) (Y : Finset β) (a : α → ℂ)
    (b : β → ℂ) (g : α → β → ℂ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, b y * g x y‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ *
          ‖∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by
  set B : α → ℂ := fun x => ∑ y ∈ Y, b y * g x y with hB
  have h1 : ‖∑ x ∈ X, a x * B x‖ ≤ ∑ x ∈ X, ‖a x‖ * ‖B x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
  have h2 : (∑ x ∈ X, ‖a x‖ * ‖B x‖) ^ 2 ≤ (∑ x ∈ X, ‖a x‖ ^ 2) * ∑ x ∈ X, ‖B x‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x ∈ X, ‖B x‖ ^ 2 ≤
      ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ * ‖∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by
    have hexp : ((∑ x ∈ X, ‖B x‖ ^ 2 : ℝ) : ℂ) =
        ∑ y ∈ Y, ∑ y' ∈ Y, b y * (starRingEnd ℂ) (b y') *
          ∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y') := by
      push_cast
      simp_rw [← Complex.mul_conj']
      simp only [hB, map_sum, map_mul, Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      conv_lhs => rw [Finset.sum_comm]
      exact sum_congr rfl fun y' _ => sum_congr rfl fun x _ => by ring
    have hnn : 0 ≤ ∑ x ∈ X, ‖B x‖ ^ 2 := by positivity
    calc ∑ x ∈ X, ‖B x‖ ^ 2 = ‖((∑ x ∈ X, ‖B x‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ y ∈ Y, ∑ y' ∈ Y, b y * (starRingEnd ℂ) (b y') *
          ∑ x ∈ X, g x y * (starRingEnd ℂ) (g x y')‖ := by rw [hexp]
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => (norm_sum_le _ _).trans
          (sum_le_sum fun y' _ => le_of_eq ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj]
  calc ‖∑ x ∈ X, a x * B x‖ ^ 2 ≤ (∑ x ∈ X, ‖a x‖ * ‖B x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
theorem norm_bilinear_eK_sq_le {α β : Type*} (X : Finset α) (Y : Finset β) (a : α → ℂ)
    (b : β → ℂ) (T : α → β → Prop) [∀ x y, Decidable (T x y)] (Φ : α → β → ℝ) :
    ‖∑ x ∈ X, a x * ∑ y ∈ Y, b y * (if T x y then eK (Φ x y) else 0)‖ ^ 2 ≤
      (∑ x ∈ X, ‖a x‖ ^ 2) *
        ∑ y ∈ Y, ∑ y' ∈ Y, ‖b y‖ * ‖b y'‖ *
          ‖∑ x ∈ X with T x y ∧ T x y', eK (Φ x y - Φ x y')‖ := by
  refine (norm_bilinear_sq_le X Y a b _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  congr 2
  rw [Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : T x y <;> by_cases h2 : T x y' <;> simp [h1, h2, conj_eK, ← eK_add, sub_eq_add_neg]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorArcBridge ===
section
namespace ManinKP.Kai
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma eK_eq_eC (t : ℝ) : eK t = ManinKP.PrimeAP3.eC t := by
  unfold eK ManinKP.PrimeAP3.eC; congr 1; ring
lemma ph_eq_dot (θ : ι → ℝ) (v : ι → ℤ) : ph θ v = dot θ v := rfl
lemma boxPts_one_zero (N : ℝ) (S : Set (ι → ℝ)) : boxPts N S 1 0 = latticeIn S ⌊N⌋ := by
  classical
  ext v
  unfold boxPts latticeIn
  simp only [Finset.mem_filter, Nat.cast_one, one_dvd, implies_true, and_true]
  try (constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by convert h2⟩)
theorem norm_sum_boxPts_eC_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (hN : 0 ≤ N)
    (θ : ι → ℝ) (i : ι) :
    ‖∑ v ∈ boxPts N S 1 0, ManinKP.PrimeAP3.eC (dot θ v)‖ ≤
      (2 * ⌊N⌋ + 1) ^ (Fintype.card ι - 1) * cap (2 * ⌊N⌋ + 1) (θ i) := by
  rw [boxPts_one_zero]
  simp_rw [← eK_eq_eC, ← ph_eq_dot]
  have := norm_sum_convex_eK_le hS ⌊N⌋ (Int.floor_nonneg.mpr hN) θ i
  simpa using this
theorem exists_simultaneous_dirichlet (θ : ι → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, distZ (q * θ i) < 1 / Q := by
  classical
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let cell : ℕ → (ι → ℕ) := fun k i => ⌊Int.fract ((k : ℝ) * θ i) * Q⌋₊
  have hmaps : ∀ k ∈ range (Q ^ Fintype.card ι + 1),
      cell k ∈ Fintype.piFinset (fun _ : ι => range Q) := by
    intro k _
    rw [Fintype.mem_piFinset]; intro i; rw [mem_range]
    refine (Nat.floor_lt (by have := Int.fract_nonneg ((k : ℝ) * θ i); positivity)).mpr ?_
    have := Int.fract_lt_one ((k : ℝ) * θ i)
    nlinarith
  have hcard : (Fintype.piFinset (fun _ : ι => range Q)).card <
      (range (Q ^ Fintype.card ι + 1)).card := by
    simp [Fintype.card_piFinset]
  obtain ⟨k1, hk1, k2, hk2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have key : ∀ a b : ℕ, a < b → b ≤ Q ^ Fintype.card ι → cell a = cell b →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, distZ (q * θ i) < 1 / Q := by
    intro a b hab hb hcell
    refine ⟨b - a, by omega, by omega, fun i => ?_⟩
    set x1 := (a : ℝ) * θ i
    set x2 := (b : ℝ) * θ i
    have hc : ⌊Int.fract x1 * Q⌋₊ = ⌊Int.fract x2 * Q⌋₊ := congrFun hcell i
    have f1 := Int.fract_nonneg x1
    have f2 := Int.fract_nonneg x2
    have h1 := Nat.floor_le (show 0 ≤ Int.fract x1 * Q by positivity)
    have h1' := Nat.lt_floor_add_one (Int.fract x1 * Q)
    have h2 := Nat.floor_le (show 0 ≤ Int.fract x2 * Q by positivity)
    have h2' := Nat.lt_floor_add_one (Int.fract x2 * Q)
    rw [hc] at h1 h1'
    have hdiff : |Int.fract x2 - Int.fract x1| * Q < 1 := by
      rw [← abs_of_pos hQ', ← abs_mul, sub_mul, abs_sub_lt_iff]
      constructor <;> linarith
    have hq : (((b - a : ℕ) : ℝ)) * θ i = x2 - x1 := by
      rw [Nat.cast_sub hab.le]; simp only [x1, x2]; ring
    unfold distZ
    rw [hq]
    refine lt_of_le_of_lt (round_le _ (⌊x2⌋ - ⌊x1⌋)) ?_
    have : x2 - x1 - ((⌊x2⌋ - ⌊x1⌋ : ℤ) : ℝ) = Int.fract x2 - Int.fract x1 := by
      push_cast; rw [Int.fract, Int.fract]; ring
    rw [this, lt_div_iff₀ hQ']
    exact hdiff
  rw [mem_range] at hk1 hk2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k1 k2 h (by omega) heq
  · exact key k2 k1 h (by omega) heq.symm
theorem minorArc_dirichlet (L N : ℝ) (θ : ι → ℝ) (hmin : ¬ MajorArc L N θ) (Q : ℕ)
    (hQ : 0 < Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ (∀ i, distZ (q * θ i) < 1 / Q) ∧
      (L < q ∨ ∃ i, L / N < distZ (q * θ i) / q) := by
  obtain ⟨q, hq1, hqQ, hd⟩ := exists_simultaneous_dirichlet θ Q hQ
  refine ⟨q, hq1, hqQ, hd, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨hqL, hfar⟩ := hcon
  apply hmin
  refine ⟨q, hq1, hqL, fun i => round ((q : ℝ) * θ i), fun i => ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have : θ i - (round ((q : ℝ) * θ i) : ℝ) / q = ((q : ℝ) * θ i - round ((q : ℝ) * θ i)) / q := by
    field_simp
  rw [this, abs_div, abs_of_pos hqpos]
  exact hfar i
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeIPerIdeal ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']
section PerIdeal
variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)
noncomputable def inclZ : b →ₗ[ℤ] a := (Submodule.inclusion hba).restrictScalars ℤ
lemma coe_inclZ (y : b) : ((inclZ hba y : a) : 𝓞 K) = (y : 𝓞 K) := rfl
noncomputable def Tmat (j : ι') : ι → ℤ := β.equivFun (inclZ hba (γ j))
noncomputable def dualPhase (θ : ι → ℝ) (j : ι') : ℝ := dot θ (Tmat hba β γ j)
noncomputable def toBeta (u : ι' → ℤ) : ι → ℤ := β.equivFun (inclZ hba (γ.equivFun.symm u))
lemma toBeta_eq (u : ι' → ℤ) : toBeta hba β γ u = ∑ j, u j • Tmat hba β γ j := by
  unfold toBeta Tmat
  rw [Basis.equivFun_symm_apply, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul]
lemma toBeta_apply (u : ι' → ℤ) (i : ι) :
    ((toBeta hba β γ u i : ℤ) : ℝ) = ∑ j, (u j : ℝ) * (Tmat hba β γ j i : ℝ) := by
  rw [toBeta_eq, Finset.sum_apply]
  push_cast
  simp [smul_eq_mul]
lemma pt_toBeta (u : ι' → ℤ) :
    pt β (toBeta hba β γ u) = ((γ.equivFun.symm u : b) : 𝓞 K) := by
  unfold pt toBeta
  rw [LinearEquiv.symm_apply_apply, coe_inclZ]
lemma dot_toBeta (θ : ι → ℝ) (u : ι' → ℤ) :
    dot θ (toBeta hba β γ u) = ph (dualPhase hba β γ θ) u := by
  unfold dot ph dualPhase dot
  simp_rw [toBeta_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring
noncomputable def Tlin : (ι' → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (Matrix.of fun i j => (Tmat hba β γ j i : ℝ)).mulVecLin
lemma Tlin_apply (w : ι' → ℝ) (i : ι) :
    Tlin hba β γ w i = ∑ j, w j * (Tmat hba β γ j i : ℝ) := by
  simp [Tlin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm]
lemma convex_box (M : ℝ) : Convex ℝ {v : ι → ℝ | ∀ i, |v i| ≤ M} := by
  intro v hv w hw s t hs ht hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |s * v i + t * w i| ≤ |s * v i| + |t * w i| := abs_add_le _ _
    _ = s * |v i| + t * |w i| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * M + t * M := by gcongr; exacts [hv i, hw i]
    _ = M := by rw [← add_mul, hst, one_mul]
noncomputable def Sprime (S : Set (ι → ℝ)) (N : ℝ) : Set (ι' → ℝ) :=
  Tlin hba β γ ⁻¹' (S ∩ {v : ι → ℝ | ∀ i, |v i| ≤ (⌊N⌋ : ℝ)})
lemma convex_Sprime {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) :
    Convex ℝ (Sprime hba β γ S N) :=
  (hS.inter (convex_box _)).linear_preimage _
open Classical in
theorem norm_sum_sublattice_le {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ) (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) (j0 : ι') :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * R + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) (dualPhase hba β γ θ j0) := by
  have hsum : ∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v) =
      ∑ u ∈ latticeIn (Sprime hba β γ S N) R, eK (ph (dualPhase hba β γ θ) u) := by
    refine Finset.sum_nbij'
      (fun v => if h : pt β v ∈ b then γ.equivFun ⟨pt β v, h⟩ else 0)
      (toBeta hba β γ) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [mem_filter] at hv
      obtain ⟨hvbox, hvb⟩ := hv
      simp only [dif_pos hvb]
      rw [mem_latticeIn]
      refine ⟨hRbound v hvbox hvb, ?_⟩
      have hinv : toBeta hba β γ (γ.equivFun ⟨pt β v, hvb⟩) = v := by
        unfold toBeta
        rw [LinearEquiv.symm_apply_apply]
        have : inclZ hba ⟨pt β v, hvb⟩ = β.equivFun.symm v := Subtype.ext rfl
        rw [this, LinearEquiv.apply_symm_apply]
      unfold boxPts at hvbox
      rw [mem_filter, Fintype.mem_piFinset] at hvbox
      unfold Sprime; rw [Set.mem_preimage]
      have hT : Tlin hba β γ (fun j => ((γ.equivFun ⟨pt β v, hvb⟩ j : ℤ) : ℝ)) =
          fun i => (v i : ℝ) := by
        funext i
        rw [Tlin_apply, ← toBeta_apply, hinv]
      rw [hT]
      refine ⟨hvbox.2.1, fun i => ?_⟩
      have := hvbox.1 i
      rw [Finset.mem_Icc] at this
      have h1 : ((-⌊N⌋ : ℤ) : ℝ) ≤ (v i : ℝ) := by exact_mod_cast this.1
      have h2 : (v i : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast this.2
      show |(v i : ℝ)| ≤ (⌊N⌋ : ℝ)
      rw [abs_le]; push_cast at h1; exact ⟨h1, h2⟩
    · intro u hu
      rw [mem_latticeIn] at hu
      obtain ⟨_, hS'⟩ := hu
      have hT : Tlin hba β γ (fun j => (u j : ℝ)) = fun i => ((toBeta hba β γ u i : ℤ) : ℝ) := by
        funext i; rw [Tlin_apply, toBeta_apply]
      unfold Sprime at hS'
      rw [Set.mem_preimage, hT] at hS'
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · unfold boxPts
        rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => ?_, hS'.1, fun i => by simp⟩
        have h := abs_le.mp (show |((toBeta hba β γ u i : ℤ) : ℝ)| ≤ (⌊N⌋ : ℝ) from hS'.2 i)
        rw [Finset.mem_Icc]
        constructor
        · have : ((-⌊N⌋ : ℤ) : ℝ) ≤ ((toBeta hba β γ u i : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · exact_mod_cast h.2
      · rw [pt_toBeta]; exact (γ.equivFun.symm u).2
    · intro v hv
      rw [mem_filter] at hv
      simp only [dif_pos hv.2]
      unfold toBeta
      rw [LinearEquiv.symm_apply_apply]
      have : inclZ hba ⟨pt β v, hv.2⟩ = β.equivFun.symm v := Subtype.ext rfl
      rw [this, LinearEquiv.apply_symm_apply]
    · intro u _
      have hmem : pt β (toBeta hba β γ u) ∈ b := by rw [pt_toBeta]; exact (γ.equivFun.symm u).2
      simp only [dif_pos hmem]
      have : (⟨pt β (toBeta hba β γ u), hmem⟩ : b) = γ.equivFun.symm u :=
        Subtype.ext (pt_toBeta hba β γ u)
      rw [this, LinearEquiv.apply_symm_apply]
    · intro v hv
      rw [mem_filter] at hv
      simp only [dif_pos hv.2]
      have hinv : toBeta hba β γ (γ.equivFun ⟨pt β v, hv.2⟩) = v := by
        unfold toBeta
        rw [LinearEquiv.symm_apply_apply]
        have : inclZ hba ⟨pt β v, hv.2⟩ = β.equivFun.symm v := Subtype.ext rfl
        rw [this, LinearEquiv.apply_symm_apply]
      conv_lhs => rw [← hinv]
      rw [dot_toBeta, eK_eq_eC]
  rw [hsum]
  exact norm_sum_convex_eK_le (convex_Sprime hba β γ hS N) R hR _ j0
theorem abs_coord_le_of_nlc {CK CK' : ℝ} (hCK : 0 ≤ CK) (hCK' : 0 < CK')
    (hβ : NormLengthCompatible CK β)
    (hγ : NormLengthCompatible CK' γ) (hb : b ≠ ⊥) (N : ℝ) (hN : 0 ≤ N) (v : ι → ℤ)
    (hv : ∀ i, |v i| ≤ ⌊N⌋) (h : pt β v ∈ b) (j : ι') :
    |((γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℝ)| ≤
      CK * CK' * ⌊N⌋ * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
        (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / finrank ℚ K)) := by
  set x : a := β.equivFun.symm v
  set y : b := ⟨pt β v, h⟩
  have hxy : ((x : a) : 𝓞 K) = (y : 𝓞 K) := rfl
  have hNb : (0 : ℝ) < Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  have hup := (hβ x).2
  have hlo := (hγ y).1
  rw [← hxy] at hlo
  set sb := (Ideal.absNorm b : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  set sa := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  have hsb : 0 < sb := Real.rpow_pos_of_pos hNb _
  have hsa : 0 ≤ sa := by positivity
  have hfl : (0 : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hN
  have hbx : basisSupNorm β x ≤ ⌊N⌋ := by
    unfold basisSupNorm
    refine Real.iSup_le (fun i => ?_) hfl
    have : β.repr x i = v i := by
      rw [← Basis.equivFun_apply]; exact congrFun (β.equivFun.apply_symm_apply v) i
    rw [this]; exact_mod_cast hv i
  have hcy : |((γ.equivFun y j : ℤ) : ℝ)| ≤ basisSupNorm γ y := by
    rw [Basis.equivFun_apply]; exact abs_repr_le_basisSupNorm γ y j
  have h1 : basisSupNorm γ y ≤ CK' * canNorm (((x : a) : 𝓞 K) : K) / sb := by
    rw [le_div_iff₀ hsb]
    have := mul_le_mul_of_nonneg_left hlo hCK'.le
    have e : CK' * (CK'⁻¹ * sb * basisSupNorm γ y) = basisSupNorm γ y * sb := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hCK'.ne', one_mul, mul_comm]
    linarith
  calc |((γ.equivFun y j : ℤ) : ℝ)| ≤ basisSupNorm γ y := hcy
    _ ≤ CK' * canNorm (((x : a) : 𝓞 K) : K) / sb := h1
    _ ≤ CK' * (CK * sa * ⌊N⌋) / sb := by
        gcongr
        exact hup.trans (mul_le_mul_of_nonneg_left hbx (by positivity))
    _ = CK * CK' * ⌊N⌋ * (sa / sb) := by ring
end PerIdeal
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorDualApprox ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']
section Approx
variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)
noncomputable def toBetaL : (ι' → ℤ) →ₗ[ℤ] (ι → ℤ) :=
  β.equivFun.toLinearMap ∘ₗ inclZ hba ∘ₗ γ.equivFun.symm.toLinearMap
lemma toBetaL_apply (u : ι' → ℤ) : toBetaL hba β γ u = toBeta hba β γ u := rfl
lemma toBeta_injective : Function.Injective (toBeta hba β γ) := by
  intro u w h
  unfold toBeta at h
  have h1 := β.equivFun.injective h
  have h2 : (γ.equivFun.symm u : b) = γ.equivFun.symm w := by
    apply Subtype.ext
    have := congrArg (fun z : a => (z : 𝓞 K)) h1
    simpa [coe_inclZ] using this
  exact γ.equivFun.symm.injective h2
lemma toBeta_gcoord (v : ι → ℤ) (h : pt β v ∈ b) :
    toBeta hba β γ (γ.equivFun ⟨pt β v, h⟩) = v := by
  unfold toBeta
  rw [LinearEquiv.symm_apply_apply]
  have : inclZ hba ⟨pt β v, h⟩ = β.equivFun.symm v := Subtype.ext rfl
  rw [this, LinearEquiv.apply_symm_apply]
variable (D : ℕ) (hD : ∀ i, pt β (Pi.single i (D : ℤ)) ∈ b)
noncomputable def Ucoord (i : ι) : ι' → ℤ := γ.equivFun ⟨pt β (Pi.single i (D : ℤ)), hD i⟩
noncomputable def approx (k : ι' → ℤ) (i : ι) : ℚ :=
  (∑ j, (Ucoord β γ D hD i j : ℚ) * k j) / D
include hba in
lemma sum_smul_Ucoord (v : ι → ℤ) (h : pt β v ∈ b) :
    ∑ i, v i • Ucoord β γ D hD i = (D : ℤ) • γ.equivFun ⟨pt β v, h⟩ := by
  apply toBeta_injective hba β γ
  rw [← toBetaL_apply, ← toBetaL_apply, map_sum, map_zsmul, toBetaL_apply, toBeta_gcoord]
  simp_rw [map_zsmul, toBetaL_apply, Ucoord, toBeta_gcoord]
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]
include hba in
theorem approx_dot_int (hD0 : D ≠ 0) (k : ι' → ℤ) (v : ι → ℤ) (h : pt β v ∈ b) :
    ∑ i, approx β γ D hD k i * (v i : ℚ) = ((∑ j, k j * γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℚ) := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have key := congrArg (fun w : ι' → ℤ => ∑ j, k j * w j) (sum_smul_Ucoord hba β γ D hD v h)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at key
  have key' : ((∑ j, k j * ∑ i, v i * Ucoord β γ D hD i j : ℤ) : ℚ) =
      ((∑ j, k j * ((D : ℤ) * γ.equivFun ⟨pt β v, h⟩ j) : ℤ) : ℚ) := by
    exact_mod_cast key
  push_cast at key' ⊢
  unfold approx
  rw [eq_comm, ← mul_right_inj' hD']
  calc (D : ℚ) * ∑ j, (k j : ℚ) * (γ.equivFun ⟨pt β v, h⟩ j : ℚ)
      = ∑ j, (k j : ℚ) * ((D : ℚ) * (γ.equivFun ⟨pt β v, h⟩ j : ℚ)) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ = ∑ j, (k j : ℚ) * ∑ i, (v i : ℚ) * (Ucoord β γ D hD i j : ℚ) := key'.symm
    _ = (D : ℚ) * ∑ i, (∑ j, (Ucoord β γ D hD i j : ℚ) * (k j : ℚ)) / D * (v i : ℚ) := by
        simp_rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        field_simp
theorem theta_sub_approx (hD0 : D ≠ 0) (θ : ι → ℝ) (k : ι' → ℤ) (i : ι) :
    θ i - (approx β γ D hD k i : ℝ) =
      (∑ j, (Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)) / D := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hdot := dot_toBeta hba β γ θ (Ucoord β γ D hD i)
  rw [Ucoord, toBeta_gcoord] at hdot
  have hlhs : dot θ (Pi.single i (D : ℤ)) = θ i * D := by
    unfold dot
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  rw [hlhs] at hdot
  unfold ph at hdot
  unfold approx
  push_cast
  rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD', hdot]
  simp only [Ucoord]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => by ring
end Approx
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorDual ===
section
namespace ManinKP.Kai
open NumberField
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
theorem mem_dual_iff {I : (FractionalIdeal (𝓞 K)⁰ K)} (hI : I ≠ 0) (ξ : K) :
    ξ ∈ FractionalIdeal.dual ℤ ℚ I ↔
      ∀ x ∈ I, Algebra.trace ℚ K (ξ * x) ∈ (algebraMap ℤ ℚ).range := by
  rw [FractionalIdeal.mem_dual hI]
  rfl
theorem dual_eq_different_inv_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)) :
    FractionalIdeal.dual ℤ ℚ I =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K))⁻¹ * I⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv, coeIdeal_differentIdeal ℤ ℚ, inv_inv]
theorem dual_coeIdeal_mul (d a : Ideal (𝓞 K)) :
    FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K))⁻¹ * (d : (FractionalIdeal (𝓞 K)⁰ K))⁻¹ * (a : (FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  rw [dual_eq_different_inv_mul_inv, FractionalIdeal.coeIdeal_mul, mul_inv, mul_assoc]
theorem dual_le_dual_mul (d a : Ideal (𝓞 K)) (hd : d ≠ ⊥) (ha : a ≠ ⊥) :
    FractionalIdeal.dual ℤ ℚ (a : (FractionalIdeal (𝓞 K)⁰ K)) ≤
      FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) := by
  have ha' : (a : (FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  have hda : ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd ha)
  rw [FractionalIdeal.dual_le_dual ℤ ℚ ha' hda]
  rw [FractionalIdeal.coeIdeal_le_coeIdeal]
  exact Ideal.mul_le_right (I := d) (J := a)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorSpacing ===
section
namespace ManinKP.Kai
open NumberField Module ManinKP.PrimeAP3
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
theorem one_le_absNorm_of_le_one {I : (FractionalIdeal (𝓞 K)⁰ K)} (hI : I ≤ 1) (h0 : I ≠ 0) :
    1 ≤ FractionalIdeal.absNorm I := by
  obtain ⟨I₀, rfl⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hI
  rw [FractionalIdeal.coeIdeal_absNorm]
  have hI₀ : I₀ ≠ ⊥ := by
    rintro rfl; exact h0 (by simp)
  have : Ideal.absNorm I₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
theorem absNorm_le_abs_norm_of_mem {J : (FractionalIdeal (𝓞 K)⁰ K)} {x : K} (hx : x ∈ J) (hx0 : x ≠ 0) :
    FractionalIdeal.absNorm J ≤ |Algebra.norm ℚ x| := by
  have hJ : J ≠ 0 := by
    rintro rfl; exact hx0 ((FractionalIdeal.mem_zero_iff _).mp hx)
  have hs0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≠ 0 :=
    (FractionalIdeal.spanSingleton_ne_zero_iff).mpr hx0
  set I : (FractionalIdeal (𝓞 K)⁰ K) := J⁻¹ * FractionalIdeal.spanSingleton (𝓞 K)⁰ x with hIdef
  have hsJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≤ J :=
    (FractionalIdeal.spanSingleton_le_iff_mem).mpr hx
  have hI1 : I ≤ 1 := by
    calc I ≤ J⁻¹ * J := by rw [hIdef]; gcongr
      _ = 1 := inv_mul_cancel₀ hJ
  have hI0 : I ≠ 0 := mul_ne_zero (inv_ne_zero hJ) hs0
  have hJI : J * I = FractionalIdeal.spanSingleton (𝓞 K)⁰ x := by
    rw [hIdef, mul_inv_cancel_left₀ hJ]
  have h := congrArg FractionalIdeal.absNorm hJI
  rw [map_mul, FractionalIdeal.absNorm_span_singleton] at h
  rw [← h]
  exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg _)
    (one_le_absNorm_of_le_one hI1 hI0)
theorem absNorm_dual_coeIdeal (I : Ideal (𝓞 K)) :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (I : (FractionalIdeal (𝓞 K)⁰ K))) =
      ((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * Ideal.absNorm I : ℕ) : ℚ)⁻¹ := by
  rw [dual_eq_different_inv_mul_inv, map_mul, map_inv₀, map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm, Nat.cast_mul, mul_inv]
theorem abs_norm_le_canNorm_pow (x : K) :
    |((Algebra.norm ℚ x : ℚ) : ℝ)| ≤ canNorm x ^ finrank ℚ K := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (place_le_canNorm w x) _
theorem dual_spacing {d₁ d₂ a : Ideal (𝓞 K)} (hd₁ : d₁ ≠ ⊥) (hd₂ : d₂ ≠ ⊥) (ha : a ≠ ⊥)
    {ξ₁ ξ₂ : K} (h₁ : ξ₁ ∈ FractionalIdeal.dual ℤ ℚ ((d₁ * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)))
    (h₂ : ξ₂ ∈ FractionalIdeal.dual ℤ ℚ ((d₂ * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K))) (hne : ξ₁ ≠ ξ₂) :
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ * Ideal.absNorm d₂ *
        Ideal.absNorm a) : ℕ) : ℝ))⁻¹ ≤ canNorm (ξ₁ - ξ₂) ^ finrank ℚ K := by
  set J : Ideal (𝓞 K) := d₂ * (d₁ * a)
  have hJ' : J = d₁ * (d₂ * a) := mul_left_comm _ _ _
  have m₁ : ξ₁ ∈ FractionalIdeal.dual ℤ ℚ (J : (FractionalIdeal (𝓞 K)⁰ K)) :=
    dual_le_dual_mul d₂ (d₁ * a) hd₂ (mul_ne_zero hd₁ ha) h₁
  have m₂ : ξ₂ ∈ FractionalIdeal.dual ℤ ℚ (J : (FractionalIdeal (𝓞 K)⁰ K)) := by
    rw [hJ']; exact dual_le_dual_mul d₁ (d₂ * a) hd₁ (mul_ne_zero hd₂ ha) h₂
  have hsub : ξ₁ - ξ₂ ∈ FractionalIdeal.dual ℤ ℚ (J : (FractionalIdeal (𝓞 K)⁰ K)) :=
    (FractionalIdeal.dual ℤ ℚ (J : (FractionalIdeal (𝓞 K)⁰ K)) : Submodule (𝓞 K) K).sub_mem m₁ m₂
  have hle := absNorm_le_abs_norm_of_mem hsub (sub_ne_zero.mpr hne)
  rw [absNorm_dual_coeIdeal] at hle
  have hNJ : Ideal.absNorm J = Ideal.absNorm d₁ * Ideal.absNorm d₂ * Ideal.absNorm a := by
    simp only [J, map_mul]; ring
  rw [hNJ] at hle
  have hle' : ((((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ *
      Ideal.absNorm d₂ * Ideal.absNorm a) : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) ≤
      ((|Algebra.norm ℚ (ξ₁ - ξ₂)| : ℚ) : ℝ) := by exact_mod_cast hle
  push_cast at hle'
  refine le_trans ?_ (abs_norm_le_canNorm_pow (ξ₁ - ξ₂))
  push_cast
  exact hle'
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTvec ===
section
namespace ManinKP.Kai
open NumberField Module ManinKP.PrimeAP3 Finset
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
section Tvec
variable {a : Ideal (𝓞 K)} (β : Basis ι ℤ a)
noncomputable def tvec : K →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun i => (Algebra.trace ℚ K).comp (LinearMap.mulRight ℚ (((β i : a) : 𝓞 K) : K))
lemma tvec_apply (ξ : K) (i : ι) :
    tvec β ξ i = Algebra.trace ℚ K (ξ * (((β i : a) : 𝓞 K) : K)) := rfl
lemma pt_eq_sum (v : ι → ℤ) :
    ((pt β v : 𝓞 K) : K) = ∑ i, (v i : K) * (((β i : a) : 𝓞 K) : K) := by
  have h : ((β.equivFun.symm v : a) : 𝓞 K) = ∑ i, v i • ((β i : a) : 𝓞 K) := by
    rw [Basis.equivFun_symm_apply]; simp
  unfold pt
  rw [h]
  push_cast
  simp [zsmul_eq_mul]
lemma trace_mul_pt (ξ : K) (v : ι → ℤ) :
    Algebra.trace ℚ K (ξ * (pt β v : K)) = ∑ i, (v i : ℚ) * tvec β ξ i := by
  rw [pt_eq_sum, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ξ * ((v i : K) * (((β i : a) : 𝓞 K) : K)) =
      (v i : ℚ) • (ξ * (((β i : a) : 𝓞 K) : K)) := by
    rw [Algebra.smul_def, map_intCast]; ring
  rw [this, map_smul, smul_eq_mul, tvec_apply]
include β in
lemma card_eq_finrank_Q (ha : a ≠ ⊥) : Fintype.card ι = finrank ℚ K := by
  rw [card_eq_finrank_of_basis ha β, Module.finrank_fintype_fun_eq_card, Embeddings.card K ℂ]
theorem tvec_injective (ha : a ≠ ⊥) : Function.Injective (tvec β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have hall : ∀ x ∈ a, Algebra.trace ℚ K (ξ * (x : K)) = 0 := by
    intro x hx
    have h := trace_mul_pt β ξ (β.equivFun ⟨x, hx⟩)
    rw [hξ] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    unfold pt at h
    rwa [LinearEquiv.symm_apply_apply] at h
  apply (traceForm_nondegenerate ℚ K).1 ξ
  intro y
  rw [Algebra.traceForm_apply]
  obtain ⟨m, hm0, hint⟩ := exists_integral_multiples ℤ ℚ (L := K) {y}
  have hy := hint y (Finset.mem_singleton_self y)
  let z : 𝓞 K := ⟨m • y, hy⟩
  let c : 𝓞 K := (Ideal.absNorm a : 𝓞 K)
  have hc : c ∈ a := Ideal.absNorm_mem a
  have hcz : c * z ∈ a := Ideal.mul_mem_right z a hc
  have h := hall _ hcz
  have hcz' : ((c * z : 𝓞 K) : K) = ((Ideal.absNorm a : ℚ) * m) • y := by
    change algebraMap (𝓞 K) K (c * z) = _
    rw [map_mul, map_natCast]
    change (Ideal.absNorm a : K) * (m • y) = _
    rw [zsmul_eq_mul, Algebra.smul_def, map_mul, map_natCast, map_intCast]; ring
  rw [hcz', mul_smul_comm, map_smul, smul_eq_mul] at h
  have hN : (Ideal.absNorm a : ℚ) ≠ 0 := by
    have : Ideal.absNorm a ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    exact_mod_cast this
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hN hm)
theorem tvec_bijective (ha : a ≠ ⊥) : Function.Bijective (tvec β) := by
  refine ⟨tvec_injective β ha, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact tvec_injective β ha
  · rw [Module.finrank_fintype_fun_eq_card, card_eq_finrank_Q β ha]
noncomputable def tvecEquiv (ha : a ≠ ⊥) : K ≃ₗ[ℚ] (ι → ℚ) :=
  LinearEquiv.ofBijective (tvec β) (tvec_bijective β ha)
lemma tvec_tvecEquiv_symm (ha : a ≠ ⊥) (y : ι → ℚ) :
    tvec β ((tvecEquiv β ha).symm y) = y :=
  (tvecEquiv β ha).apply_symm_apply y
lemma norm_embedding_le_canNorm (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ canNorm x :=
  le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
theorem canNorm_sum_smul_le {s : Finset ι} (q : ι → ℚ) (z : ι → K) :
    canNorm (∑ i ∈ s, q i • z i) ≤ ∑ i ∈ s, |(q i : ℝ)| * canNorm (z i) := by
  unfold canNorm
  refine Real.iSup_le (fun σ => ?_) (sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _))
  rw [map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def, map_mul, norm_mul]
  have h1 : ‖σ (algebraMap ℚ K (q i))‖ = |(q i : ℝ)| := by
    rw [eq_ratCast (algebraMap ℚ K), map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (norm_embedding_le_canNorm σ (z i)) (abs_nonneg _)
noncomputable def tvecConst (ha : a ≠ ⊥) (i : ι) : ℝ :=
  canNorm ((tvecEquiv β ha).symm (Pi.single i 1))
theorem canNorm_tvecEquiv_symm_le (ha : a ≠ ⊥) (y : ι → ℚ) :
    canNorm ((tvecEquiv β ha).symm y) ≤ ∑ i, |(y i : ℝ)| * tvecConst β ha i := by
  have hy : y = ∑ i, y i • Pi.single i (1 : ℚ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  simp_rw [map_smul]
  exact canNorm_sum_smul_le _ _
theorem mem_dual_of_dot_int (ha : a ≠ ⊥) {d : Ideal (𝓞 K)} (hd : d ≠ ⊥) (x : ι → ℚ)
    (hx : ∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) :
    (tvecEquiv β ha).symm x ∈ FractionalIdeal.dual ℤ ℚ ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) := by
  have h0 : ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd ha)
  rw [mem_dual_iff h0]
  intro y hy
  obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  have hya : y' ∈ a := Ideal.mul_le_right hy'
  obtain ⟨z, hz⟩ := hx (β.equivFun ⟨y', hya⟩) (by unfold pt; rw [LinearEquiv.symm_apply_apply]; exact hy')
  refine ⟨z, ?_⟩
  have ht := trace_mul_pt β ((tvecEquiv β ha).symm x) (β.equivFun ⟨y', hya⟩)
  unfold pt at ht
  rw [LinearEquiv.symm_apply_apply, tvec_tvecEquiv_symm] at ht
  rw [eq_intCast, ← hz]
  simp only [IsFractionRing.coe_inj] at ht ⊢
  rw [show (algebraMap (𝓞 K) K y') = ((y' : 𝓞 K) : K) from rfl, ht]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem vec_spacing (ha : a ≠ ⊥) {d₁ d₂ : Ideal (𝓞 K)} (hd₁ : d₁ ≠ ⊥) (hd₂ : d₂ ≠ ⊥)
    (x₁ x₂ : ι → ℚ)
    (h₁ : ∀ v : ι → ℤ, pt β v ∈ d₁ * a → ∃ z : ℤ, ∑ i, x₁ i * (v i : ℚ) = z)
    (h₂ : ∀ v : ι → ℤ, pt β v ∈ d₂ * a → ∃ z : ℤ, ∑ i, x₂ i * (v i : ℚ) = z)
    (hne : x₁ ≠ x₂) :
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d₁ * Ideal.absNorm d₂ *
        Ideal.absNorm a) : ℕ) : ℝ))⁻¹ ≤
      (∑ i, |((x₁ i - x₂ i : ℚ) : ℝ)| * tvecConst β ha i) ^ finrank ℚ K := by
  have m₁ := mem_dual_of_dot_int β ha hd₁ x₁ h₁
  have m₂ := mem_dual_of_dot_int β ha hd₂ x₂ h₂
  have hne' : (tvecEquiv β ha).symm x₁ ≠ (tvecEquiv β ha).symm x₂ :=
    fun h => hne ((tvecEquiv β ha).symm.injective h)
  refine (dual_spacing hd₁ hd₂ ha m₁ m₂ hne').trans ?_
  rw [← map_sub]
  have hb := canNorm_tvecEquiv_symm_le β ha (x₁ - x₂)
  simp only [Pi.sub_apply] at hb
  exact pow_le_pow_left₀ (canNorm_nonneg _) hb _
end Tvec
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorIdealCount ===
section
namespace ManinKP.Kai
open NumberField Finset Filter Topology
variable {K : Type*} [Field K] [NumberField K]
lemma mem_idealsNormLe {U : ℝ} (hU : 0 ≤ U) {d : Ideal (𝓞 K)} :
    d ∈ idealsNormLe K U ↔ d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U := by
  unfold idealsNormLe
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Nat.le_floor_iff hU]
  tauto
lemma card_idealsNormLe_le_natCard {s : ℝ} (hs : 0 ≤ s) :
    ((idealsNormLe K s).card : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) := by
  have hfin : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ s}.Finite := by
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) ⌊s⌋₊).subset fun I hI => ?_
    simp only [Set.mem_setOf_eq] at hI ⊢
    exact Nat.le_floor hI
  have hsub : ((idealsNormLe K s : Finset (Ideal (𝓞 K))) : Set (Ideal (𝓞 K))) ⊆
      {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ s} := fun I hI =>
    ((mem_idealsNormLe hs).mp hI).2
  have h := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h
  rw [← Nat.card_coe_set_eq] at h
  exact_mod_cast h
theorem exists_card_idealsNormLe_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ((idealsNormLe K s).card : ℝ) ≤ C * s := by
  obtain ⟨c, h⟩ : ∃ c : ℝ, Tendsto (fun s : ℝ ↦
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ s} : ℝ) / s) atTop (𝓝 c) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (lt_add_one c)))
  set X := max X0 1
  have hX1 : 1 ≤ X := le_max_right _ _
  have hbound : ∀ s, X ≤ s → ((idealsNormLe K s).card : ℝ) ≤ (|c| + 1) * s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le one_pos (hX1.trans hs)
    have h1 := hX0 s ((le_max_left _ _).trans hs)
    rw [div_lt_iff₀ hs0] at h1
    calc ((idealsNormLe K s).card : ℝ) ≤ _ := card_idealsNormLe_le_natCard hs0.le
      _ ≤ (c + 1) * s := h1.le
      _ ≤ (|c| + 1) * s := by gcongr; exact le_abs_self c
  refine ⟨(|c| + 1) * X, by positivity, fun s hs => ?_⟩
  rcases le_total X s with hXs | hsX
  · calc ((idealsNormLe K s).card : ℝ) ≤ (|c| + 1) * s := hbound s hXs
      _ ≤ (|c| + 1) * X * s := by
        rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) hX1
  · have hmono : idealsNormLe K s ⊆ idealsNormLe K X := fun d hd => by
      rw [mem_idealsNormLe (by linarith)] at hd
      rw [mem_idealsNormLe (by linarith)]
      exact ⟨hd.1, hd.2.trans hsX⟩
    calc ((idealsNormLe K s).card : ℝ) ≤ (idealsNormLe K X).card := by
          exact_mod_cast card_le_card hmono
      _ ≤ (|c| + 1) * X := hbound X le_rfl
      _ ≤ (|c| + 1) * X * s := le_mul_of_one_le_right (by positivity) hs
lemma inv_le_two_mul_pow_clog (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ))⁻¹ ≤ 2 * ((2 : ℝ) ^ Nat.clog 2 m)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : (2 : ℝ) ^ Nat.clog 2 m ≤ 2 * m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h1
      obtain ⟨p, hp⟩ : ∃ p, Nat.clog 2 m = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hp, Nat.pred_succ] at h
      rw [hp, pow_succ]
      have h' : ((2 ^ p : ℕ) : ℝ) < m := by exact_mod_cast h
      push_cast at h'
      linarith
    · have : m = 1 := le_antisymm h1 hm
      subst this; simp
  rw [inv_le_comm₀ hm0 (by positivity), mul_inv, inv_inv]
  calc (2 : ℝ)⁻¹ * 2 ^ Nat.clog 2 m ≤ 2⁻¹ * (2 * m) := by gcongr
    _ = m := by ring
theorem exists_harmonic_idealsNormLe_le :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 1 ≤ U →
      ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤ C * (1 + Real.log U) := by
  obtain ⟨C, hC, hcard⟩ := exists_card_idealsNormLe_le (K := K)
  refine ⟨2 * C * (2 + (Real.log 2)⁻¹), by have := Real.log_pos one_lt_two; positivity, fun U hU => ?_⟩
  set J := Nat.clog 2 ⌊U⌋₊
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hterm : ∀ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤
      2 * ∑ j ∈ range (J + 1),
        (if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) := by
    intro d hd
    rw [mem_idealsNormLe hU0] at hd
    have hN1 : 1 ≤ Ideal.absNorm d := by
      rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hd.1
    set j0 := Nat.clog 2 (Ideal.absNorm d)
    have hj0 : j0 ∈ range (J + 1) := by
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.clog_mono_right 2 (Nat.le_floor hd.2)
    have hle : (Ideal.absNorm d : ℝ) ≤ 2 ^ j0 := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    refine (inv_le_two_mul_pow_clog _ hN1).trans ?_
    gcongr
    refine le_trans ?_ (single_le_sum (f := fun j => if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then
      ((2 : ℝ) ^ j)⁻¹ else 0) (fun j _ => by split_ifs <;> positivity) hj0)
    rw [if_pos hle]
  have hcount : ∀ j : ℕ, ((idealsNormLe K U).filter
      (fun d => (Ideal.absNorm d : ℝ) ≤ 2 ^ j)).card ≤ (idealsNormLe K (2 ^ j)).card := by
    intro j
    refine card_le_card fun d hd => ?_
    rw [mem_filter, mem_idealsNormLe hU0] at hd
    rw [mem_idealsNormLe (by positivity)]
    exact ⟨hd.1.1, hd.2⟩
  calc ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹
      ≤ ∑ d ∈ idealsNormLe K U, 2 * ∑ j ∈ range (J + 1),
          (if (Ideal.absNorm d : ℝ) ≤ 2 ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) := sum_le_sum hterm
    _ = 2 * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ *
          (((idealsNormLe K U).filter (fun d => (Ideal.absNorm d : ℝ) ≤ 2 ^ j)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 2 * ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ * (C * 2 ^ j) := by
        gcongr with j _
        exact (by exact_mod_cast hcount j : _ ≤ ((idealsNormLe K (2 ^ j)).card : ℝ)).trans
          (hcard _ (one_le_pow₀ (by norm_num)))
    _ = 2 * C * (J + 1) := by
        rw [mul_assoc]
        congr 1
        rw [show ∑ j ∈ range (J + 1), ((2 : ℝ) ^ j)⁻¹ * (C * 2 ^ j) =
            ∑ j ∈ range (J + 1), C from sum_congr rfl fun j _ => by field_simp]
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * C * (2 + (Real.log 2)⁻¹) * (1 + Real.log U) := by
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog := Real.log_nonneg hU
        have hJ : (J : ℝ) ≤ 1 + Real.log U / Real.log 2 := by
          rcases Nat.lt_or_ge 1 ⌊U⌋₊ with h1 | h1
          · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
            have hpred : ((J.pred : ℕ) : ℝ) * Real.log 2 < Real.log U := by
              rw [← Real.log_pow]
              have h' : ((2 ^ J.pred : ℕ) : ℝ) < ⌊U⌋₊ := by exact_mod_cast h
              have h'' : ((2 : ℝ) ^ J.pred) < U :=
                (by exact_mod_cast h' : (2 : ℝ) ^ J.pred < ⌊U⌋₊).trans_le (Nat.floor_le hU0)
              exact Real.log_lt_log (by positivity) h''
            have hJp : (J : ℝ) ≤ J.pred + 1 := by
              have : J ≤ J.pred + 1 := by cases J <;> simp
              exact_mod_cast this
            have : ((J.pred : ℕ) : ℝ) ≤ Real.log U / Real.log 2 := by
              rw [le_div_iff₀ hl2]; exact hpred.le
            linarith
          · have : J = 0 := Nat.clog_of_right_le_one h1 2
            rw [this]; push_cast; have := div_nonneg hlog hl2.le; linarith
        have hinv : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hl2
        have hdiv : Real.log U / Real.log 2 = (Real.log 2)⁻¹ * Real.log U := by
          rw [div_eq_inv_mul]
        rw [hdiv] at hJ
        have : (J : ℝ) + 1 ≤ (2 + (Real.log 2)⁻¹) * (1 + Real.log U) := by nlinarith
        calc 2 * C * ((J : ℝ) + 1) ≤ 2 * C * ((2 + (Real.log 2)⁻¹) * (1 + Real.log U)) := by
              gcongr
          _ = _ := by ring
open Classical in
theorem sum_multiples_le {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) {U : ℝ} (hU : 0 ≤ U) :
    ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ ≤
      ((Ideal.absNorm q : ℝ))⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ := by
  classical
  have hsub : (idealsNormLe K U).filter (fun d => d ≤ q) ⊆
      ((idealsNormLe K U).image (q * ·)) := by
    intro d hd
    rw [mem_filter, mem_idealsNormLe hU] at hd
    obtain ⟨e, rfl⟩ := Ideal.dvd_iff_le.mpr hd.2
    have he : e ≠ ⊥ := fun h => hd.1.1 (by rw [h, Ideal.mul_bot])
    refine mem_image.mpr ⟨e, ?_, rfl⟩
    rw [mem_idealsNormLe hU]
    refine ⟨he, le_trans ?_ hd.1.2⟩
    rw [map_mul, Nat.cast_mul]
    have h1 : (1 : ℝ) ≤ Ideal.absNorm q := by
      have : Ideal.absNorm q ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have hinj : Set.InjOn (q * ·) (idealsNormLe K U : Set (Ideal (𝓞 K))) :=
    fun x _ y _ h => mul_left_cancel₀ hq h
  calc ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹
      ≤ ∑ d ∈ (idealsNormLe K U).image (q * ·), ((Ideal.absNorm d : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm (q * e) : ℝ))⁻¹ := sum_image hinj
    _ = ((Ideal.absNorm q : ℝ))⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [map_mul, Nat.cast_mul, mul_inv]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeIBad ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι']
lemma pt_single {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) (c : ℤ) :
    pt β (Pi.single i c) = c • ((β i : a) : 𝓞 K) := by
  unfold pt
  rw [Basis.equivFun_symm_apply, Finset.sum_eq_single i
    (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp
lemma pt_single_mem {d a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (i : ι) :
    pt β (Pi.single i ((Ideal.absNorm d : ℕ) : ℤ)) ∈ d * a := by
  rw [pt_single]
  have : (((Ideal.absNorm d : ℕ) : ℤ) • ((β i : a) : 𝓞 K)) =
      ((Ideal.absNorm d : ℕ) : 𝓞 K) * ((β i : a) : 𝓞 K) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.absNorm_mem d) (β i).2
section Bounds
variable {a b : Ideal (𝓞 K)} (hba : b ≤ a) (β : Basis ι ℤ a) (γ : Basis ι' ℤ b)
include hba in
open Classical in
theorem sublattice_le_trivial [Nonempty ι'] {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ)
    (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * (R : ℝ) + 1) ^ Fintype.card ι' := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  refine (norm_sum_sublattice_le hba β γ hS N R hR hRbound θ (Classical.arbitrary ι')).trans ?_
  have hc : 1 ≤ Fintype.card ι' := Fintype.card_pos
  calc (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) _
      ≤ (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * (2 * R + 1) := by
        gcongr; exact cap_le _ _
    _ = (2 * (R : ℝ) + 1) ^ Fintype.card ι' := by
        rw [← pow_succ, Nat.sub_add_cancel hc]
open Classical in
theorem sublattice_le_good [Nonempty ι'] {S : Set (ι → ℝ)} (hS : Convex ℝ S) (N : ℝ) (R : ℤ)
    (hR : 0 ≤ R)
    (hRbound : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ b, ∀ j, |γ.equivFun ⟨pt β v, h⟩ j| ≤ R)
    (θ : ι → ℝ) (L : ℝ) (hL : 0 < L) (j : ι')
    (hj : L < distZ (dualPhase hba β γ θ j) * (2 * R + 1)) :
    ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ b), eC (dot θ v)‖ ≤
      (2 * (R : ℝ) + 1) ^ Fintype.card ι' / L := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hT : (0 : ℝ) < 2 * R + 1 := by linarith
  have hd : 0 < distZ (dualPhase hba β γ θ j) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_right h hT.le
    linarith [distZ_nonneg (dualPhase hba β γ θ j)]
  refine (norm_sum_sublattice_le hba β γ hS N R hR hRbound θ j).trans ?_
  have hc : 1 ≤ Fintype.card ι' := Fintype.card_pos
  have hcap := cap_le_inv (2 * R + 1) _ hd
  have h2 : 1 / (2 * distZ (dualPhase hba β γ θ j)) ≤ (2 * (R : ℝ) + 1) / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    nlinarith
  calc (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * cap (2 * R + 1) _
      ≤ (2 * (R : ℝ) + 1) ^ (Fintype.card ι' - 1) * ((2 * R + 1) / L) := by
        gcongr; exact hcap.trans h2
    _ = (2 * (R : ℝ) + 1) ^ Fintype.card ι' / L := by
        rw [mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hc]
end Bounds
theorem bad_approx {a d : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hd : d ≠ ⊥) (β : Basis ι ℤ a)
    (γ : Basis ι' ℤ (d * a : Ideal (𝓞 K))) {CK CK' : ℝ} (hCK : 0 ≤ CK) (hCK' : 0 < CK')
    (hβ : NormLengthCompatible CK β) (hγ : NormLengthCompatible CK' γ) (θ : ι → ℝ) (ε : ℝ)
    (hbad : ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a)) β γ θ j) ≤ ε) :
    ∃ x : ι → ℚ, (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ Fintype.card ι' * (CK * CK' * (Ideal.absNorm d : ℝ) *
        ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
          (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))) * ε / Ideal.absNorm d := by
  set hba : d * a ≤ a := Ideal.mul_le_right (I := d) (J := a)
  set D : ℕ := Ideal.absNorm d
  have hD : ∀ i, pt β (Pi.single i (D : ℤ)) ∈ d * a := fun i => pt_single_mem β i
  have hD0 : D ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hd
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  set k : ι' → ℤ := fun j => round (dualPhase hba β γ θ j)
  refine ⟨approx β γ D hD k, fun v hv => ⟨_, approx_dot_int hba β γ D hD hD0 k v hv⟩,
    fun i => ?_⟩
  rw [theta_sub_approx hba β γ D hD hD0 θ k i, abs_div, abs_of_pos hDpos]
  gcongr
  set M := CK * CK' * (D : ℝ) * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))
  have hU : ∀ j, |(Ucoord β γ D hD i j : ℝ)| ≤ M := by
    intro j
    have hv : ∀ i', |(Pi.single i (D : ℤ) : ι → ℤ) i'| ≤ ⌊(D : ℝ)⌋ := by
      intro i'
      rw [Int.floor_natCast]
      by_cases h : i' = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    have h := abs_coord_le_of_nlc β γ hCK hCK' hβ hγ (mul_ne_zero hd ha) (D : ℝ)
      (Nat.cast_nonneg _) (Pi.single i (D : ℤ)) hv (hD i) j
    rw [Int.floor_natCast] at h
    exact h
  calc |∑ j, (Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)|
      ≤ ∑ j, |(Ucoord β γ D hD i j : ℝ) * (dualPhase hba β γ θ j - k j)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι', M * ε := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h2 : |dualPhase hba β γ θ j - (k j : ℝ)| ≤ ε := hbad j
        have hM : 0 ≤ M := (abs_nonneg _).trans (hU j)
        exact mul_le_mul (hU j) h2 (abs_nonneg _) hM
    _ = Fintype.card ι' * M * ε := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdeal ===
section
namespace ManinKP.Kai.TypeII
open Complex Finset
open scoped Classical
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma ph_add (θ : ι → ℝ) (v w : ι → ℤ) : ph θ (v + w) = ph θ v + ph θ w := by
  unfold ph
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
lemma ph_sub (θ : ι → ℝ) (v w : ι → ℤ) : ph θ (v - w) = ph θ v - ph θ w := by
  unfold ph
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
lemma ph_zsmul (θ : ι → ℝ) (c : ℤ) (v : ι → ℤ) : ph θ (c • v) = c * ph θ v := by
  unfold ph
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring
lemma ph_sum {α : Type*} (θ : ι → ℝ) (s : Finset α) (f : α → ι → ℤ) :
    ph θ (∑ x ∈ s, f x) = ∑ x ∈ s, ph θ (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [ph]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ph_add, ih]
lemma cap_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ) : 0 ≤ cap L α := by
  unfold cap; split_ifs
  · exact le_min hL (by positivity)
  · exact hL
noncomputable def boxZ (R : ℤ) : Finset (κ → ℤ) := Fintype.piFinset fun _ : κ => Finset.Icc (-R) R
lemma mem_boxZ {R : ℤ} {v : κ → ℤ} : v ∈ boxZ R ↔ ∀ j, |v j| ≤ R := by
  unfold boxZ
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]
noncomputable def dualPhase (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ)
    (w : μ → ℤ) : κ → ℝ :=
  fun k => ph θ (m (Pi.single k 1) w)
lemma pi_eq_sum_single (y : κ → ℤ) : y = ∑ k, y k • (Pi.single k (1 : ℤ) : κ → ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]
lemma bilin_expand (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (y : κ → ℤ) (w : μ → ℤ) :
    m y w = ∑ k, y k • m (Pi.single k 1) w := by
  conv_lhs => rw [pi_eq_sum_single y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
lemma ph_bilin (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ) (y : κ → ℤ)
    (w : μ → ℤ) : ph θ (m y w) = ph (dualPhase m θ w) y := by
  rw [bilin_expand, ph_sum]
  simp_rw [ph_zsmul]
  show _ = ∑ k, ph θ (m (Pi.single k 1) w) * (y k : ℝ)
  exact sum_congr rfl fun k _ => mul_comm _ _
lemma dualPhase_neg (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (θ : ι → ℝ) (w : μ → ℤ)
    (k : κ) : dualPhase m θ (-w) k = -dualPhase m θ w k := by
  unfold dualPhase
  rw [map_neg, show (-(m (Pi.single k 1) w) : ι → ℤ) = (-1 : ℤ) • m (Pi.single k 1) w by simp,
    ph_zsmul]
  push_cast; ring
def preS (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ)) (z : μ → ℤ) :
    Set (κ → ℝ) :=
  {u | (fun i => ∑ k, u k * (m (Pi.single k 1) z i : ℝ)) ∈ S}
lemma convex_preS (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (z : μ → ℤ) : Convex ℝ (preS m S z) := by
  intro u hu v hv a b ha hb hab
  have h := hS hu hv ha hb hab
  show (fun i => ∑ k, (a • u + b • v) k * (m (Pi.single k 1) z i : ℝ)) ∈ S
  convert h using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]
lemma mem_preS_cast (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ))
    (z : μ → ℤ) (y : κ → ℤ) :
    (fun k => (y k : ℝ)) ∈ preS m S z ↔ (fun i => ((m y z i : ℤ) : ℝ)) ∈ S := by
  have h : (fun i => ∑ k, (y k : ℝ) * (m (Pi.single k 1) z i : ℝ)) =
      fun i => ((m y z i : ℤ) : ℝ) := by
    funext i
    rw [bilin_expand m y z]
    simp [Finset.sum_apply]
  show (fun i => ∑ k, (y k : ℝ) * (m (Pi.single k 1) z i : ℝ)) ∈ S ↔ _
  rw [h]
theorem typeII_coord_sq_le (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R) (Z : Finset (μ → ℤ)) (a : (κ → ℤ) → ℂ)
    (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (g : (μ → ℤ) → ℝ)
    (hg : ∀ w, ∃ k, cap (2 * R + 1) (dualPhase m θ w k) ≤ g w) (E : ℝ)
    (hE1 : ∀ z ∈ Z, ∑ z' ∈ Z, g (z - z') ≤ E) (hE2 : ∀ z' ∈ Z, ∑ z ∈ Z, g (z - z') ≤ E) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) *
        ((2 * R + 1) ^ (Fintype.card κ - 1) * E) := by
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : (0 : ℝ) ≤ 2 * R + 1 := by linarith
  set P : ℝ := (2 * R + 1) ^ (Fintype.card κ - 1) with hP
  have hPnn : 0 ≤ P := pow_nonneg hL _
  have hgnn : ∀ w, 0 ≤ g w := fun w => by
    obtain ⟨k, hk⟩ := hg w
    exact (cap_nonneg hL _).trans hk
  have h0 := norm_bilinear_eK_sq_le (boxZ R) Z a b
    (fun y z => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S) (fun y z => ph θ (m y z))
  refine h0.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
  have hin : ∀ z z' : μ → ℤ,
      ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖ ≤
        P * g (z - z') := by
    intro z z'
    obtain ⟨k, hk⟩ := hg (z - z')
    have hset : (boxZ R).filter (fun y => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S) = latticeIn (preS m S z ∩ preS m S z') R := by
      ext y
      rw [mem_filter, mem_latticeIn, mem_boxZ, Set.mem_inter_iff, mem_preS_cast, mem_preS_cast]
    rw [hset]
    have hph : ∀ y : κ → ℤ, ph θ (m y z) - ph θ (m y z') = ph (dualPhase m θ (z - z')) y := by
      intro y
      rw [← ph_bilin, map_sub, ← ph_sub]
    simp_rw [hph]
    refine (norm_sum_convex_eK_le ((convex_preS m hS z).inter (convex_preS m hS z')) R hR
      _ k).trans ?_
    exact mul_le_mul_of_nonneg_left hk hPnn
  set B : ℝ := ∑ z ∈ Z, ‖b z‖ ^ 2 with hB
  calc ∑ z ∈ Z, ∑ z' ∈ Z, ‖b z‖ * ‖b z'‖ *
        ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, (‖b z‖ ^ 2 / 2 + ‖b z'‖ ^ 2 / 2) * (P * g (z - z')) := by
        refine sum_le_sum fun z _ => sum_le_sum fun z' _ => ?_
        refine mul_le_mul ?_ (hin z z') (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖b z‖ - ‖b z'‖)]
    _ = P / 2 * (∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, g (z - z')) +
          P / 2 * (∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, g (z - z')) := by
        simp_rw [add_mul, sum_add_distrib]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z' _ => by ring
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun z' _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z _ => by ring
    _ ≤ P / 2 * (B * E) + P / 2 * (B * E) := by
        have h1 : ∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, g (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hE1 z hz) (by positivity)
        have h2 : ∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, g (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (hE2 z' hz') (by positivity)
        have hP2 : 0 ≤ P / 2 := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hP2) (mul_le_mul_of_nonneg_left h2 hP2)
    _ = B * (P * E) := by ring
theorem typeII_coord_sq_le_box (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (hR : 0 ≤ R) (R₂ : ℤ) (Z : Finset (μ → ℤ)) (hZ : Z ⊆ boxZ R₂)
    (a : (κ → ℤ) → ℂ) (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (g : (μ → ℤ) → ℝ)
    (hg : ∀ w, ∃ k, cap (2 * R + 1) (dualPhase m θ w k) ≤ g w) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) *
        ((2 * R + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), g w) := by
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : (0 : ℝ) ≤ 2 * R + 1 := by linarith
  have hgnn : ∀ w, 0 ≤ g w := fun w => by
    obtain ⟨k, hk⟩ := hg w
    exact (cap_nonneg hL _).trans hk
  have hdiff : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)) := by
    intro z hz z' hz'
    have h1 := mem_boxZ.mp (hZ hz)
    have h2 := mem_boxZ.mp (hZ hz')
    rw [mem_boxZ]
    intro j
    have h1j := abs_le.mp (h1 j)
    have h2j := abs_le.mp (h2 j)
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  refine typeII_coord_sq_le m hS R hR Z a b θ g hg _ (fun z hz => ?_) (fun z' hz' => ?_)
  · rw [← sum_image (f := g) (g := fun z' => z - z') (fun x _ y _ h => sub_right_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z', hz', rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
  · rw [← sum_image (f := g) (g := fun z => z - z') (fun x _ y _ h => sub_left_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealGen ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma pt_mem {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : pt β v ∈ a :=
  (β.equivFun.symm v).2
lemma pt_injective {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : Function.Injective (pt β) :=
  fun _ _ h => β.equivFun.symm.injective (Subtype.ext h)
lemma exists_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {x : 𝓞 K} (hx : x ∈ a) :
    ∃ v, pt β v = x :=
  ⟨β.equivFun ⟨x, hx⟩, by unfold pt; rw [LinearEquiv.symm_apply_apply]⟩
def Sbox (S : Set (ι → ℝ)) (R : ℤ) : Set (ι → ℝ) := S ∩ {u | ∀ j, |u j| ≤ (R : ℝ)}
lemma convex_Sbox {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R : ℤ) : Convex ℝ (Sbox S R) := by
  refine hS.inter ?_
  intro u hu v hv p q hp hq hpq j
  have huj : |u j| ≤ (R : ℝ) := hu j
  have hvj : |v j| ≤ (R : ℝ) := hv j
  show |p * u j + q * v j| ≤ (R : ℝ)
  calc |p * u j + q * v j| ≤ |p * u j| + |q * v j| := abs_add_le _ _
    _ = p * |u j| + q * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    _ ≤ p * R + q * R :=
        add_le_add (mul_le_mul_of_nonneg_left huj hp) (mul_le_mul_of_nonneg_left hvj hq)
    _ = R := by rw [← add_mul, hpq, one_mul]
lemma mem_Sbox_cast {S : Set (ι → ℝ)} {R : ℤ} {v : ι → ℤ} :
    (fun i => ((v i : ℤ) : ℝ)) ∈ Sbox S R ↔ v ∈ latticeIn S R := by
  rw [mem_latticeIn]
  unfold Sbox
  rw [Set.mem_inter_iff]
  show _ ∧ (∀ j, |((v j : ℤ) : ℝ)| ≤ (R : ℝ)) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, h1⟩
    have h2j : |((v j : ℤ) : ℝ)| ≤ (R : ℝ) := h2 j
    exact_mod_cast h2j
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun j => ?_⟩
    show |((v j : ℤ) : ℝ)| ≤ (R : ℝ)
    exact_mod_cast h1 j
section MulDiv
variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}
lemma exists_mulDiv (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) :
    ∃ t : a, g * (t : 𝓞 K) = y * z := by
  have hmem : (y : 𝓞 K) * z ∈ Ideal.span {g} * a := h (Ideal.mul_mem_mul y.2 z.2)
  obtain ⟨t, ht, e⟩ := Ideal.mem_span_singleton_mul.mp hmem
  exact ⟨⟨t, ht⟩, e⟩
noncomputable def mulDivFun (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) : a :=
  (exists_mulDiv h y z).choose
lemma mulDivFun_spec (h : b * c ≤ Ideal.span {g} * a) (y : b) (z : c) :
    g * (mulDivFun h y z : 𝓞 K) = y * z :=
  (exists_mulDiv h y z).choose_spec
noncomputable def mulDiv (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) : b →ₗ[ℤ] c →ₗ[ℤ] a :=
  LinearMap.mk₂ ℤ (mulDivFun h)
    (fun y y' z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((y + y' : b) : 𝓞 K) = (y : 𝓞 K) + y' := rfl
      have e2 : ((mulDivFun h y z + mulDivFun h y' z : a) : 𝓞 K) =
          (mulDivFun h y z : 𝓞 K) + mulDivFun h y' z := rfl
      rw [mulDivFun_spec, e1, e2, mul_add g, mulDivFun_spec, mulDivFun_spec, add_mul])))
    (fun n y z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((n • y : b) : 𝓞 K) = n • (y : 𝓞 K) := rfl
      have e2 : ((n • mulDivFun h y z : a) : 𝓞 K) = n • (mulDivFun h y z : 𝓞 K) := rfl
      rw [mulDivFun_spec, e1, e2, mul_smul_comm n g, mulDivFun_spec, smul_mul_assoc])))
    (fun y z z' => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((z + z' : c) : 𝓞 K) = (z : 𝓞 K) + z' := rfl
      have e2 : ((mulDivFun h y z + mulDivFun h y z' : a) : 𝓞 K) =
          (mulDivFun h y z : 𝓞 K) + mulDivFun h y z' := rfl
      rw [mulDivFun_spec, e1, e2, mul_add g, mulDivFun_spec, mulDivFun_spec, mul_add])))
    (fun n y z => Subtype.ext (mul_left_cancel₀ hg (by
      have e1 : ((n • z : c) : 𝓞 K) = n • (z : 𝓞 K) := rfl
      have e2 : ((n • mulDivFun h y z : a) : 𝓞 K) = n • (mulDivFun h y z : 𝓞 K) := rfl
      rw [mulDivFun_spec, e1, e2, mul_smul_comm n g, mulDivFun_spec, mul_smul_comm])))
noncomputable def mulDivCoord (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ) :=
  ((mulDiv hg h).compl₁₂ γ.equivFun.symm.toLinearMap δ.equivFun.symm.toLinearMap).compr₂
    β.equivFun.toLinearMap
lemma mulDivCoord_spec (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (y : κ → ℤ) (z : μ → ℤ) :
    g * pt β (mulDivCoord hg h γ δ β y z) = pt γ y * pt δ z := by
  have e : mulDivCoord hg h γ δ β y z =
      β.equivFun (mulDivFun h (γ.equivFun.symm y) (δ.equivFun.symm z)) := rfl
  unfold pt
  rw [e, LinearEquiv.symm_apply_apply]
  exact mulDivFun_spec h _ _
theorem exists_mulDivCoord (hg : g ≠ 0) (h : b * c ≤ Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) :
    ∃ m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ),
      ∀ y z, g * pt β (m y z) = pt γ y * pt δ z :=
  ⟨mulDivCoord hg h γ δ β, mulDivCoord_spec hg h γ δ β⟩
end MulDiv
lemma mul4_a {M : Type*} [CommMonoid M] (m b c e : M) : m * b * (c * e) = (b * c) * m * e := by
  simp only [mul_comm, mul_left_comm, mul_assoc]
lemma mul4_b {M : Type*} [CommMonoid M] (g a m e : M) : g * (a * m * e) = g * a * m * e := by
  simp only [mul_assoc]
section Generators
variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}
lemma span_mulDiv (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {𝔪 𝔢 : Ideal (𝓞 K)} {y : κ → ℤ}
    {z : μ → ℤ} (hy : Ideal.span {pt γ y} = 𝔪 * b) (hz : Ideal.span {pt δ z} = c * 𝔢) :
    Ideal.span {pt β (m y z)} = a * 𝔪 * 𝔢 := by
  have hgne : (Ideal.span {g} : Ideal (𝓞 K)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hg0
  refine mul_left_cancel₀ hgne ?_
  rw [Ideal.span_singleton_mul_span_singleton, hm, ← Ideal.span_singleton_mul_span_singleton,
    hy, hz]
  calc 𝔪 * b * (c * 𝔢) = (b * c) * 𝔪 * 𝔢 := mul4_a _ _ _ _
    _ = Ideal.span {g} * (a * 𝔪 * 𝔢) := by rw [hbc, mul4_b]
noncomputable def kern (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (S : Set (ι → ℝ)) (R : ℤ)
    (θ : ι → ℝ) (y : κ → ℤ) (z : μ → ℤ) : ℂ :=
  if (fun i => ((m y z i : ℤ) : ℝ)) ∈ Sbox S R then eK (ph θ (m y z)) else 0
theorem sum_generators_eq (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {𝔪 𝔢 : Ideal (𝓞 K)} {y : κ → ℤ}
    (hy : Ideal.span {pt γ y} = 𝔪 * b) (hy0 : pt γ y ≠ 0) (S : Set (ι → ℝ)) (R R₂ : ℤ)
    (hzbox : ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) → z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (θ : ι → ℝ) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ z ∈ (boxZ R₂).filter (fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢),
        kern m S R θ y z := by
  unfold kern
  rw [← sum_filter]
  symm
  refine sum_nbij (fun z => m y z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    rw [mem_filter, mem_filter] at hz
    rw [mem_filter]
    exact ⟨mem_Sbox_cast.mp hz.2, span_mulDiv hg0 hbc γ δ β m hm hy hz.1.2⟩
  · intro z _ z' _ h
    have h' : m y z = m y z' := h
    have h1 : pt γ y * pt δ z = pt γ y * pt δ z' := by
      rw [← hm y z, ← hm y z', h']
    exact pt_injective δ (mul_left_cancel₀ hy0 h1)
  · intro v hv
    rw [mem_coe, mem_filter] at hv
    obtain ⟨hvS, hvspan⟩ := hv
    have hspan : Ideal.span {g * pt β v} = Ideal.span {pt γ y} * (c * 𝔢) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hvspan, hy]
      calc Ideal.span {g} * (a * 𝔪 * 𝔢) = (Ideal.span {g} * a) * 𝔪 * 𝔢 := mul4_b _ _ _ _
        _ = 𝔪 * b * (c * 𝔢) := by rw [← hbc, mul4_a]
    have hmem : g * pt β v ∈ Ideal.span {pt γ y} * (c * 𝔢) := by
      rw [← hspan]; exact Ideal.mem_span_singleton_self _
    obtain ⟨z0, hz0, hz0e⟩ := Ideal.mem_span_singleton_mul.mp hmem
    have hle : c * 𝔢 ≤ c := Ideal.mul_le_left
    have hz0c : z0 ∈ c := hle hz0
    obtain ⟨z, hz⟩ := exists_pt_eq δ hz0c
    have hmz : m y z = v := by
      apply pt_injective β
      apply mul_left_cancel₀ hg0
      rw [hm, hz, hz0e]
    have hyne : (Ideal.span {pt γ y} : Ideal (𝓞 K)) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hy0
    have hzspan : Ideal.span {pt δ z} = c * 𝔢 := by
      refine mul_left_cancel₀ hyne ?_
      rw [Ideal.span_singleton_mul_span_singleton, hz, hz0e, hspan]
    refine ⟨z, ?_, hmz⟩
    rw [mem_coe, mem_filter, mem_filter]
    refine ⟨⟨hzbox z ?_, hzspan⟩, ?_⟩
    · rw [hmz]; exact mem_boxZ.mpr (mem_latticeIn.mp hvS).1
    · rw [hmz]; exact mem_Sbox_cast.mpr hvS
end Generators
noncomputable def relSum {α β : Type*} (s : Finset α) (P : β → α → Prop) (B : α → ℂ) (z : β) : ℂ :=
  ∑ x ∈ s.filter (P z), B x
lemma relSum_swap {α β : Type*} (s : Finset α) (t : Finset β) (P : β → α → Prop) (B : α → ℂ)
    (H : β → ℂ) :
    ∑ x ∈ s, B x * ∑ z ∈ t.filter (fun z => P z x), H z = ∑ z ∈ t, relSum s P B z * H z := by
  unfold relSum
  simp_rw [sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  split_ifs <;> simp
lemma norm_sq_relSum_le {α β : Type*} (s : Finset α) (t : Finset β) (P : β → α → Prop)
    (B : α → ℂ) (huniq : ∀ z ∈ t, ∀ x ∈ s, ∀ x' ∈ s, P z x → P z x' → x = x') :
    ∑ z ∈ t, ‖relSum s P B z‖ ^ 2 ≤
      ∑ x ∈ s, ‖B x‖ ^ 2 * ((t.filter (fun z => P z x)).card : ℝ) := by
  have h1 : ∀ z ∈ t, ‖relSum s P B z‖ ^ 2 ≤ ∑ x ∈ s.filter (P z), ‖B x‖ ^ 2 := by
    intro z hz
    unfold relSum
    rcases (s.filter (P z)).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
    · rw [he]; simp
    · have hs : s.filter (P z) = {x0} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hx0, fun x hx => ?_⟩
        rw [mem_filter] at hx hx0
        exact huniq z hz x hx.1 x0 hx0.1 hx.2 hx0.2
      rw [hs, sum_singleton, sum_singleton]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
lemma sum_filter_eq_single {β : Type*} (t : Finset β) (y0 : β) (h : y0 ∈ t) (H : β → ℂ) :
    ∑ y ∈ t.filter (fun y => y0 = y), H y = H y0 := by
  have hs : t.filter (fun y => y0 = y) = {y0} := by
    ext y
    rw [mem_filter, mem_singleton]
    exact ⟨fun hy => hy.2.symm, fun e => ⟨e ▸ h, e.symm⟩⟩
  rw [hs, sum_singleton]
lemma card_filter_le_one {β : Type*} (t : Finset β) (y0 : β) (P : β → Prop) (inst : DecidablePred P)
    (hP : ∀ y, P y → y0 = y) : ((@Finset.filter β P inst t).card : ℝ) ≤ 1 := by
  have h : (@Finset.filter β P inst t).card ≤ 1 := Finset.card_le_one.mpr fun y hy y' hy' => by
    rw [← hP y ((@Finset.mem_filter β P inst t y).mp hy).2,
      ← hP y' ((@Finset.mem_filter β P inst t y').mp hy').2]
  exact_mod_cast h
theorem typeII_ideal_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (M E : Finset (Ideal (𝓞 K))) (hM0 : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥) (G : Ideal (𝓞 K) → κ → ℤ)
    (hG : ∀ 𝔪 ∈ M, Ideal.span {pt γ (G 𝔪)} = 𝔪 * b)
    (A B : Ideal (𝓞 K) → ℂ) {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₁ R₂ : ℤ) (hR₁ : 0 ≤ R₁)
    (hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)))
    (hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (W : ℝ) (hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤ W)
    (θ : ι → ℝ) (gg : (μ → ℤ) → ℝ)
    (hgg : ∀ w, ∃ k, cap (2 * R₁ + 1) (dualPhase m θ w k) ≤ gg w) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
        ((2 * R₁ + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), gg w) := by
  have hRr : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hL : (0 : ℝ) ≤ 2 * R₁ + 1 := by linarith
  have hggnn : ∀ w, 0 ≤ gg w := fun w => by
    obtain ⟨k, hk⟩ := hgg w
    exact (cap_nonneg hL _).trans hk
  set PM : (κ → ℤ) → Ideal (𝓞 K) → Prop := fun y 𝔪 => G 𝔪 = y with hPM
  set PE : (μ → ℤ) → Ideal (𝓞 K) → Prop := fun z 𝔢 => Ideal.span {pt δ z} = c * 𝔢 with hPE
  have hT : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ y ∈ boxZ R₁, relSum M PM A y * ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z := by
    rw [← relSum_swap M (boxZ R₁) PM A
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    refine sum_congr rfl fun 𝔪 h𝔪 => ?_
    have hy0 : pt γ (G 𝔪) ≠ 0 := by
      intro h0
      have h1 := hG 𝔪 h𝔪
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
      exact mul_ne_zero (hM0 𝔪 h𝔪) hb h1.symm
    rw [sum_filter_eq_single (boxZ R₁) (G 𝔪) (hGbox 𝔪 h𝔪)
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    rw [← relSum_swap E (boxZ R₂) PE B (fun z => kern m S R θ (G 𝔪) z), mul_sum]
    refine sum_congr rfl fun 𝔢 _ => ?_
    rw [sum_generators_eq hg0 hbc γ δ β m hm (hG 𝔪 h𝔪) hy0 S R R₂ (hzbox 𝔪 h𝔪) θ, mul_assoc]
    rfl
  rw [hT]
  have hcore := typeII_coord_sq_le_box m (convex_Sbox hS R) R₁ hR₁ R₂ (boxZ R₂) (Subset.refl _)
    (relSum M PM A) (relSum E PE B) θ gg hgg
  refine le_trans hcore ?_
  have hA : ∑ y ∈ boxZ R₁, ‖relSum M PM A y‖ ^ 2 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := by
    refine (norm_sq_relSum_le M (boxZ R₁) PM A ?_).trans ?_
    · intro y _ 𝔪 h𝔪 𝔪' h𝔪' h1 h2
      have h1' : G 𝔪 = y := h1
      have h2' : G 𝔪' = y := h2
      have e : 𝔪 * b = 𝔪' * b := by rw [← hG 𝔪 h𝔪, ← hG 𝔪' h𝔪', h1', h2']
      exact mul_right_cancel₀ (show b ≠ 0 from hb) e
    · refine sum_le_sum fun 𝔪 _ => ?_
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq (mul_one _))
      exact card_filter_le_one (boxZ R₁) (G 𝔪) _ _ (fun y hy => hy)
  have hB : ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    refine (norm_sq_relSum_le E (boxZ R₂) PE B ?_).trans ?_
    · intro z _ 𝔢 _ 𝔢' _ h1 h2
      have h1' : Ideal.span {pt δ z} = c * 𝔢 := h1
      have h2' : Ideal.span {pt δ z} = c * 𝔢' := h2
      exact mul_left_cancel₀ (show c ≠ 0 from hc) (h1'.symm.trans h2')
    · rw [mul_sum]
      refine sum_le_sum fun 𝔢 h𝔢 => ?_
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left (hW 𝔢 h𝔢) (by positivity)
  have hBnn : 0 ≤ ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hFnn : 0 ≤ (2 * (R₁ : ℝ) + 1) ^ (Fintype.card κ - 1) * ∑ w ∈ boxZ (2 * R₂), gg w :=
    mul_nonneg (pow_nonneg hL _) (sum_nonneg fun w _ => hggnn w)
  exact mul_le_mul (mul_le_mul hA hB hBnn hAnn) le_rfl hFnn
    (mul_nonneg hAnn (hBnn.trans hB))
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealSup ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
theorem typeII_coord_sq_le_gen (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (R : ℤ) (Z : Finset (μ → ℤ)) (a : (κ → ℤ) → ℂ)
    (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R, eK (ph θ (m y w))‖ ≤ Gw w) (E : ℝ)
    (hE1 : ∀ z ∈ Z, ∑ z' ∈ Z, Gw (z - z') ≤ E) (hE2 : ∀ z' ∈ Z, ∑ z ∈ Z, Gw (z - z') ≤ E) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) * E := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  have h0 := norm_bilinear_eK_sq_le (boxZ R) Z a b
    (fun y z => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S) (fun y z => ph θ (m y z))
  refine h0.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
  have hin' : ∀ z z' : μ → ℤ,
      ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖ ≤
        Gw (z - z') := by
    intro z z'
    have hset : (boxZ R).filter (fun y => (fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S) = latticeIn (preS m S z ∩ preS m S z') R := by
      ext y
      rw [mem_filter, mem_latticeIn, mem_boxZ, Set.mem_inter_iff, mem_preS_cast, mem_preS_cast]
    rw [hset]
    have hph : ∀ y : κ → ℤ, ph θ (m y z) - ph θ (m y z') = ph θ (m y (z - z')) := by
      intro y
      rw [map_sub, ph_sub]
    simp_rw [hph]
    exact hin _ _ ((convex_preS m hS z).inter (convex_preS m hS z'))
  set B : ℝ := ∑ z ∈ Z, ‖b z‖ ^ 2 with hB
  calc ∑ z ∈ Z, ∑ z' ∈ Z, ‖b z‖ * ‖b z'‖ *
        ‖∑ y ∈ boxZ R with ((fun i => ((m y z i : ℤ) : ℝ)) ∈ S ∧
          (fun i => ((m y z' i : ℤ) : ℝ)) ∈ S), eK (ph θ (m y z) - ph θ (m y z'))‖
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, (‖b z‖ ^ 2 / 2 + ‖b z'‖ ^ 2 / 2) * Gw (z - z') := by
        refine sum_le_sum fun z _ => sum_le_sum fun z' _ => ?_
        refine mul_le_mul ?_ (hin' z z') (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖b z‖ - ‖b z'‖)]
    _ = 1 / 2 * (∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, Gw (z - z')) +
          1 / 2 * (∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, Gw (z - z')) := by
        simp_rw [add_mul, sum_add_distrib]
        congr 1
        · rw [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z' _ => by ring
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun z' _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun z _ => by ring
    _ ≤ 1 / 2 * (B * E) + 1 / 2 * (B * E) := by
        have h1 : ∑ z ∈ Z, ‖b z‖ ^ 2 * ∑ z' ∈ Z, Gw (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hE1 z hz) (by positivity)
        have h2 : ∑ z' ∈ Z, ‖b z'‖ ^ 2 * ∑ z ∈ Z, Gw (z - z') ≤ B * E := by
          rw [hB, sum_mul]
          exact sum_le_sum fun z' hz' => mul_le_mul_of_nonneg_left (hE2 z' hz') (by positivity)
        linarith
    _ = B * E := by ring
theorem typeII_coord_sq_le_box_gen (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₂ : ℤ) (Z : Finset (μ → ℤ)) (hZ : Z ⊆ boxZ R₂)
    (a : (κ → ℤ) → ℂ) (b : (μ → ℤ) → ℂ) (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R, eK (ph θ (m y w))‖ ≤ Gw w) :
    ‖∑ y ∈ boxZ R, a y * ∑ z ∈ Z, b z *
        (if (fun i => ((m y z i : ℤ) : ℝ)) ∈ S then eK (ph θ (m y z)) else 0)‖ ^ 2 ≤
      (∑ y ∈ boxZ R, ‖a y‖ ^ 2) * (∑ z ∈ Z, ‖b z‖ ^ 2) * ∑ w ∈ boxZ (2 * R₂), Gw w := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  have hdiff : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)) := by
    intro z hz z' hz'
    have h1 := mem_boxZ.mp (hZ hz)
    have h2 := mem_boxZ.mp (hZ hz')
    rw [mem_boxZ]
    intro j
    have h1j := abs_le.mp (h1 j)
    have h2j := abs_le.mp (h2 j)
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  refine typeII_coord_sq_le_gen m hS R Z a b θ Gw hin _ (fun z hz => ?_) (fun z' hz' => ?_)
  · rw [← sum_image (f := Gw) (g := fun z' => z - z') (fun x _ y _ h => sub_right_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z', hz', rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
  · rw [← sum_image (f := Gw) (g := fun z => z - z') (fun x _ y _ h => sub_left_injective h)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => by
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        exact hdiff z hz z' hz')
      (fun w _ _ => hgnn w)
theorem typeII_ideal_sq_le_gen {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (M E : Finset (Ideal (𝓞 K))) (hM0 : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥) (G : Ideal (𝓞 K) → κ → ℤ)
    (hG : ∀ 𝔪 ∈ M, Ideal.span {pt γ (G 𝔪)} = 𝔪 * b)
    (A B : Ideal (𝓞 K) → ℂ) {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₁ R₂ : ℤ)
    (hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)))
    (hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (W : ℝ) (hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤ W)
    (θ : ι → ℝ) (Gw : (μ → ℤ) → ℝ)
    (hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R₁, eK (ph θ (m y w))‖ ≤ Gw w) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) * ∑ w ∈ boxZ (2 * R₂), Gw w := by
  have hgnn : ∀ w, 0 ≤ Gw w := fun w => (norm_nonneg _).trans (hin w Set.univ convex_univ)
  set PM : (κ → ℤ) → Ideal (𝓞 K) → Prop := fun y 𝔪 => G 𝔪 = y with hPM
  set PE : (μ → ℤ) → Ideal (𝓞 K) → Prop := fun z 𝔢 => Ideal.span {pt δ z} = c * 𝔢 with hPE
  have hT : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
      ∑ y ∈ boxZ R₁, relSum M PM A y * ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z := by
    rw [← relSum_swap M (boxZ R₁) PM A
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    refine sum_congr rfl fun 𝔪 h𝔪 => ?_
    have hy0 : pt γ (G 𝔪) ≠ 0 := by
      intro h0
      have h1 := hG 𝔪 h𝔪
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at h1
      exact mul_ne_zero (hM0 𝔪 h𝔪) hb h1.symm
    rw [sum_filter_eq_single (boxZ R₁) (G 𝔪) (hGbox 𝔪 h𝔪)
      (fun y => ∑ z ∈ boxZ R₂, relSum E PE B z * kern m S R θ y z)]
    rw [← relSum_swap E (boxZ R₂) PE B (fun z => kern m S R θ (G 𝔪) z), mul_sum]
    refine sum_congr rfl fun 𝔢 _ => ?_
    rw [sum_generators_eq hg0 hbc γ δ β m hm (hG 𝔪 h𝔪) hy0 S R R₂ (hzbox 𝔪 h𝔪) θ, mul_assoc]
    rfl
  rw [hT]
  have hcore := typeII_coord_sq_le_box_gen m (convex_Sbox hS R) R₁ R₂ (boxZ R₂) (Subset.refl _)
    (relSum M PM A) (relSum E PE B) θ Gw hin
  refine le_trans hcore ?_
  have hA : ∑ y ∈ boxZ R₁, ‖relSum M PM A y‖ ^ 2 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := by
    refine (norm_sq_relSum_le M (boxZ R₁) PM A ?_).trans ?_
    · intro y _ 𝔪 h𝔪 𝔪' h𝔪' h1 h2
      have h1' : G 𝔪 = y := h1
      have h2' : G 𝔪' = y := h2
      have e : 𝔪 * b = 𝔪' * b := by rw [← hG 𝔪 h𝔪, ← hG 𝔪' h𝔪', h1', h2']
      exact mul_right_cancel₀ (show b ≠ 0 from hb) e
    · refine sum_le_sum fun 𝔪 _ => ?_
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (le_of_eq (mul_one _))
      exact card_filter_le_one (boxZ R₁) (G 𝔪) _ _ (fun y hy => hy)
  have hB : ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    refine (norm_sq_relSum_le E (boxZ R₂) PE B ?_).trans ?_
    · intro z _ 𝔢 _ 𝔢' _ h1 h2
      have h1' : Ideal.span {pt δ z} = c * 𝔢 := h1
      have h2' : Ideal.span {pt δ z} = c * 𝔢' := h2
      exact mul_left_cancel₀ (show c ≠ 0 from hc) (h1'.symm.trans h2')
    · rw [mul_sum]
      refine sum_le_sum fun 𝔢 h𝔢 => ?_
      rw [mul_comm W]
      exact mul_le_mul_of_nonneg_left (hW 𝔢 h𝔢) (by positivity)
  have hBnn : 0 ≤ ∑ z ∈ boxZ R₂, ‖relSum E PE B z‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hFnn : 0 ≤ ∑ w ∈ boxZ (2 * R₂), Gw w := sum_nonneg fun w _ => hgnn w
  exact mul_le_mul (mul_le_mul hA hB hBnn hAnn) le_rfl hFnn
    (mul_nonneg hAnn (hBnn.trans hB))
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealTypeI ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma pt_zero {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) : pt β 0 = 0 := by
  unfold pt
  rw [map_zero]
  rfl
lemma card_boxZ (R : ℤ) (hR : 0 ≤ R) :
    ((boxZ R : Finset (κ → ℤ)).card : ℝ) = (2 * R + 1) ^ Fintype.card κ := by
  unfold boxZ
  rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
    card_Icc_neg_real R hR]
lemma norm_sum_latticeIn_le (C : Set (κ → ℝ)) (R : ℤ) (hR : 0 ≤ R) (f : (κ → ℤ) → ℝ) :
    ‖∑ y ∈ latticeIn C R, eK (f y)‖ ≤ (2 * R + 1) ^ Fintype.card κ := by
  refine (norm_sum_eK_le_card _ _).trans ?_
  have hsub : latticeIn C R ⊆ (boxZ R : Finset (κ → ℤ)) :=
    fun y hy => mem_boxZ.mpr (mem_latticeIn.mp hy).1
  calc ((latticeIn C R).card : ℝ) ≤ ((boxZ R : Finset (κ → ℤ)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ = (2 * R + 1) ^ Fintype.card κ := card_boxZ R hR
lemma mul3_c {M : Type*} [CommMonoid M] (G F A : M) : G * (F * A) = (G * A) * F := by
  simp only [mul_comm, mul_left_comm, mul_assoc]
section CoV
variable {a b c : Ideal (𝓞 K)} {g : 𝓞 K}
theorem exists_coordInverse (hbc : b * c = Ideal.span {g} * a) (γ : Basis κ ℤ b)
    (δ : Basis μ ℤ c) (β : Basis ι ℤ a) (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {w : μ → ℤ} (hw : pt δ w ≠ 0) :
    ∃ (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ), Nw ≠ 0 ∧ ∀ y, ψ (m y w) = Nw • y := by
  have hI : ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : 𝓞 K) ∈ Ideal.span {pt δ w} :=
    Ideal.absNorm_mem _
  obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.mp hI
  have hN0 : Ideal.absNorm (Ideal.span {pt δ w}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hw
  have hmem : ∀ x : a, g * (x : 𝓞 K) * w' ∈ b := by
    intro x
    have h1 : g * (x : 𝓞 K) ∈ Ideal.span {g} * a :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) x.2
    rw [← hbc] at h1
    have hle : b * c ≤ b := Ideal.mul_le_left
    exact b.mul_mem_right w' (hle h1)
  let φ : a →ₗ[ℤ] b :=
    { toFun := fun x => ⟨g * (x : 𝓞 K) * w', hmem x⟩
      map_add' := fun x x' => Subtype.ext (by
        show g * ((x + x' : a) : 𝓞 K) * w' = g * (x : 𝓞 K) * w' + g * (x' : 𝓞 K) * w'
        rw [show ((x + x' : a) : 𝓞 K) = (x : 𝓞 K) + x' from rfl]
        ring)
      map_smul' := fun n x => Subtype.ext (by
        show g * ((n • x : a) : 𝓞 K) * w' = n • (g * (x : 𝓞 K) * w')
        rw [show ((n • x : a) : 𝓞 K) = n • (x : 𝓞 K) from rfl, mul_smul_comm, smul_mul_assoc]) }
  refine ⟨γ.equivFun.toLinearMap ∘ₗ φ ∘ₗ β.equivFun.symm.toLinearMap,
    ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ), by exact_mod_cast hN0, fun y => ?_⟩
  have h1 : φ (β.equivFun.symm (m y w)) =
      ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ) • γ.equivFun.symm y := by
    refine Subtype.ext ?_
    show g * pt β (m y w) * w' =
      ((Ideal.absNorm (Ideal.span {pt δ w}) : ℕ) : ℤ) • pt γ y
    rw [hm, zsmul_eq_mul, Int.cast_natCast, ← hw']
    ring
  show γ.equivFun (φ (β.equivFun.symm (m y w))) = _
  rw [h1, map_zsmul, LinearEquiv.apply_symm_apply]
def covSet (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ) (C : Set (κ → ℝ)) (R₁ : ℤ) : Set (ι → ℝ) :=
  {x | ∃ u ∈ Sbox C R₁, ∀ k, ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = Nw * u k}
lemma mem_covSet {ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)} {Nw : ℤ} {C : Set (κ → ℝ)} {R₁ : ℤ}
    {x : ι → ℝ} : x ∈ covSet ψ Nw C R₁ ↔
      ∃ u ∈ Sbox C R₁, ∀ k, ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = Nw * u k :=
  Iff.rfl
lemma convex_covSet (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (Nw : ℤ) {C : Set (κ → ℝ)}
    (hC : Convex ℝ C) (R₁ : ℤ) : Convex ℝ (covSet ψ Nw C R₁) := by
  rintro x ⟨u, hu, hxu⟩ x' ⟨u', hu', hxu'⟩ p q hp hq hpq
  refine ⟨p • u + q • u', (convex_Sbox hC R₁) hu hu' hp hq hpq, fun k => ?_⟩
  have e : ∑ i, (p • x + q • x') i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) =
      p * ∑ i, x i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) +
        q * ∑ i, x' i * ((ψ (Pi.single i 1) k : ℤ) : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hxu k, hxu' k]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma sum_cast_mul_single (ψ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (v : ι → ℤ) (k : κ) :
    ∑ i, (v i : ℝ) * ((ψ (Pi.single i 1) k : ℤ) : ℝ) = ((ψ v k : ℤ) : ℝ) := by
  have h : ψ v = ∑ i, v i • ψ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_single v]
    simp only [map_sum, map_smul]
  rw [h]
  simp [Finset.sum_apply]
theorem sum_latticeIn_eq_typeI (hg0 : g ≠ 0) (hbc : b * c = Ideal.span {g} * a)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) {w : μ → ℤ} (hw : pt δ w ≠ 0)
    {𝔣 : Ideal (𝓞 K)} (h𝔣 : Ideal.span {pt δ w} = c * 𝔣) {C : Set (κ → ℝ)} (hC : Convex ℝ C)
    (R₁ R' : ℤ)
    (hR' : ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)), m y w ∈ (boxZ R' : Finset (ι → ℤ)))
    (θ : ι → ℝ) :
    ∃ S'' : Set (ι → ℝ), Convex ℝ S'' ∧
      ∑ y ∈ latticeIn C R₁, eK (ph θ (m y w)) =
        ∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v) := by
  obtain ⟨ψ, Nw, hNw, hψ⟩ := exists_coordInverse hbc γ δ β m hm hw
  have hNwr : (Nw : ℝ) ≠ 0 := by exact_mod_cast hNw
  have e : Ideal.span {g} * (𝔣 * a) = b * Ideal.span {pt δ w} := by
    calc Ideal.span {g} * (𝔣 * a) = (Ideal.span {g} * a) * 𝔣 := mul3_c _ _ _
      _ = (b * c) * 𝔣 := by rw [hbc]
      _ = b * (c * 𝔣) := mul_assoc _ _ _
      _ = b * Ideal.span {pt δ w} := by rw [h𝔣]
  refine ⟨covSet ψ Nw C R₁, convex_covSet ψ Nw hC R₁, ?_⟩
  refine sum_nbij (fun y => m y w) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    have hy' := mem_latticeIn.mp hy
    rw [mem_filter, mem_latticeIn]
    refine ⟨⟨mem_boxZ.mp (hR' y (mem_boxZ.mpr hy'.1)), ?_⟩, ?_⟩
    · refine mem_covSet.mpr ⟨fun k => (y k : ℝ), mem_Sbox_cast.mpr hy, fun k => ?_⟩
      have h1 := sum_cast_mul_single ψ (m y w) k
      rw [hψ] at h1
      exact h1.trans (by simp)
    · have h1 : pt γ y * pt δ w ∈ b * Ideal.span {pt δ w} :=
        Ideal.mul_mem_mul (pt_mem γ y) (Ideal.mem_span_singleton_self _)
      rw [← hm, ← e] at h1
      obtain ⟨t, ht, hte⟩ := Ideal.mem_span_singleton_mul.mp h1
      have htv : t = pt β (m y w) := mul_left_cancel₀ hg0 hte
      rwa [htv] at ht
  · intro y _ y' _ h
    have h' : m y w = m y' w := h
    have h1 : pt γ y * pt δ w = pt γ y' * pt δ w := by rw [← hm, ← hm, h']
    exact pt_injective γ (mul_right_cancel₀ hw h1)
  · intro v hv
    rw [mem_coe, mem_filter, mem_latticeIn] at hv
    obtain ⟨⟨_, hvS⟩, hvI⟩ := hv
    obtain ⟨u, hu, hvu⟩ := mem_covSet.mp hvS
    have hmem : g * pt β v ∈ b * Ideal.span {pt δ w} := by
      have h1 : g * pt β v ∈ Ideal.span {g} * (𝔣 * a) :=
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) hvI
      rwa [e] at h1
    obtain ⟨y0, hy0b, hy0e⟩ := Ideal.mem_mul_span_singleton.mp hmem
    obtain ⟨y, hy⟩ := exists_pt_eq γ hy0b
    have hmy : m y w = v := by
      apply pt_injective β
      apply mul_left_cancel₀ hg0
      rw [hm, hy, hy0e]
    refine ⟨y, ?_, hmy⟩
    have hψv : ψ v = Nw • y := by rw [← hmy, hψ]
    have hyu : ∀ k, u k = (y k : ℝ) := by
      intro k
      have h1 := sum_cast_mul_single ψ v k
      rw [hψv] at h1
      have h2 : (Nw : ℝ) * u k = (Nw : ℝ) * (y k : ℝ) := by
        rw [← hvu k]
        exact h1.trans (by simp)
      exact mul_left_cancel₀ hNwr h2
    have hucast : u = fun k => (y k : ℝ) := funext hyu
    rw [hucast] at hu
    exact mem_coe.mpr (mem_Sbox_cast.mp hu)
end CoV
noncomputable def GwT {c : Ideal (𝓞 K)} (δ : Basis μ ℤ c) (R₂ : ℤ)
    (F : Finset (Ideal (𝓞 K))) (T : Ideal (𝓞 K) → ℝ) (P : ℝ) (w : μ → ℤ) : ℝ :=
  if pt δ w = 0 ∨ w ∉ (boxZ (2 * R₂) : Finset (μ → ℤ)) then P
  else ∑ 𝔣 ∈ F.filter (fun 𝔣 => Ideal.span {pt δ w} = c * 𝔣), T 𝔣
theorem typeII_ideal_sq_le_typeI {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (M E : Finset (Ideal (𝓞 K))) (hM0 : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥) (G : Ideal (𝓞 K) → κ → ℤ)
    (hG : ∀ 𝔪 ∈ M, Ideal.span {pt γ (G 𝔪)} = 𝔪 * b)
    (A B : Ideal (𝓞 K) → ℂ) {S : Set (ι → ℝ)} (hS : Convex ℝ S) (R R₁ R₂ : ℤ) (hR₁ : 0 ≤ R₁)
    (hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)))
    (hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)))
    (W : ℝ) (hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤ W)
    (θ : ι → ℝ) (R' : ℤ)
    (hR' : ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)), ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
      m y w ∈ (boxZ R' : Finset (ι → ℤ)))
    (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    (F : Finset (Ideal (𝓞 K))) (hF0 : ∀ 𝔣 ∈ F, 𝔣 ≠ ⊥)
    (hF : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), pt δ w ≠ 0 →
      ∀ 𝔣 : Ideal (𝓞 K), Ideal.span {pt δ w} = c * 𝔣 → 𝔣 ∈ F)
    (W₂ : ℝ) (hW₂ : ∀ 𝔣 ∈ F,
      (((boxZ (2 * R₂)).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔣).card : ℝ) ≤ W₂) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) * (W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
        ((2 * R₁ + 1) ^ Fintype.card κ + W₂ * ∑ 𝔣 ∈ F, T 𝔣) := by
  have hRr : (0 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  set P : ℝ := (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ with hP
  have hP0 : 0 ≤ P := pow_nonneg (by linarith) _
  have hT0 : ∀ 𝔣 ∈ F, 0 ≤ T 𝔣 := fun 𝔣 h =>
    (norm_nonneg _).trans (hT 𝔣 (hF0 𝔣 h) ∅ convex_empty)
  have hin : ∀ w, ∀ C : Set (κ → ℝ), Convex ℝ C →
      ‖∑ y ∈ latticeIn C R₁, eK (ph θ (m y w))‖ ≤ GwT δ R₂ F T P w := by
    intro w C hC
    unfold GwT
    split_ifs with h
    · exact norm_sum_latticeIn_le C R₁ hR₁ _
    · obtain ⟨hw0, hwbox'⟩ := not_or.mp h
      have hwbox : w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)) := not_not.mp hwbox'
      have hle : Ideal.span {pt δ w} ≤ c :=
        (Ideal.span_singleton_le_iff_mem c).mpr (pt_mem δ w)
      obtain ⟨𝔣, h𝔣⟩ := Ideal.dvd_iff_le.mpr hle
      have h𝔣F := hF w hwbox hw0 𝔣 h𝔣
      obtain ⟨S'', hS'', heq⟩ := sum_latticeIn_eq_typeI hg0 hbc γ δ β m hm hw0 h𝔣 hC R₁ R'
        (fun y hy => hR' y hy w hwbox) θ
      rw [heq]
      refine (hT 𝔣 (hF0 𝔣 h𝔣F) S'' hS'').trans ?_
      exact single_le_sum (f := T) (fun 𝔣' h' => hT0 𝔣' (mem_filter.mp h').1)
        (mem_filter.mpr ⟨h𝔣F, h𝔣⟩)
  have hmain := typeII_ideal_sq_le_gen hg0 hbc hb hc γ δ β m hm M E hM0 G hG A B hS R R₁ R₂
    hGbox hzbox W hW θ (GwT δ R₂ F T P) hin
  have hWB : 0 ≤ W * ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := by
    rcases E.eq_empty_or_nonempty with hE | ⟨𝔢, h𝔢⟩
    · rw [hE, sum_empty, mul_zero]
    · exact mul_nonneg ((Nat.cast_nonneg _).trans (hW 𝔢 h𝔢))
        (sum_nonneg fun _ _ => by positivity)
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hAnn hWB))
  have hpt : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), GwT δ R₂ F T P w ≤
      (if pt δ w = 0 then P else 0) +
        ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0 := by
    intro w hw
    have hsum0 : 0 ≤ ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0 :=
      sum_nonneg fun 𝔣 h => by
        split_ifs
        · exact hT0 𝔣 h
        · exact le_rfl
    unfold GwT
    by_cases h0 : pt δ w = 0
    · rw [if_pos (Or.inl h0), if_pos h0]
      linarith
    · have hne : ¬(pt δ w = 0 ∨ w ∉ (boxZ (2 * R₂) : Finset (μ → ℤ))) := by
        rintro (h | h)
        · exact h0 h
        · exact h hw
      rw [if_neg hne, if_neg h0, zero_add, sum_filter]
  have h1 : ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), (if pt δ w = 0 then P else 0) ≤ P := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (((boxZ (2 * R₂) : Finset (μ → ℤ)).filter (fun w => pt δ w = 0)).card : ℝ) ≤ 1 := card_filter_le_one (boxZ (2 * R₂) : Finset (μ → ℤ)) 0
      (fun w => pt δ w = 0) _ (fun w hw => pt_injective δ ((pt_zero δ).trans hw.symm))
    calc _ ≤ 1 * P := mul_le_mul_of_nonneg_right hcard hP0
      _ = P := one_mul P
  have h2 : ∑ 𝔣 ∈ F, ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
      (if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) ≤ W₂ * ∑ 𝔣 ∈ F, T 𝔣 := by
    rw [mul_sum]
    refine sum_le_sum fun 𝔣 h𝔣 => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hW₂ 𝔣 h𝔣) (hT0 𝔣 h𝔣)
  calc ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), GwT δ R₂ F T P w
      ≤ ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), ((if pt δ w = 0 then P else 0) +
          ∑ 𝔣 ∈ F, if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) := sum_le_sum hpt
    _ = ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), (if pt δ w = 0 then P else 0) +
          ∑ 𝔣 ∈ F, ∑ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)),
            (if Ideal.span {pt δ w} = c * 𝔣 then T 𝔣 else 0) := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ P + W₂ * ∑ 𝔣 ∈ F, T 𝔣 := add_le_add h1 h2
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealBox ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma absNorm_span_singleton_real (x : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = |(Algebra.norm ℚ (x : K) : ℝ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  simp only [Rat.cast_abs, Int.cast_abs, Rat.cast_intCast]
lemma norm_le_canNorm (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ canNorm x :=
  le_ciSup (f := fun σ : K →+* ℂ => ‖σ x‖) (Set.finite_range _).bddAbove σ
theorem exists_unit_balanced_sigma : ∃ D : ℝ, 1 ≤ D ∧ ∀ x : 𝓞 K, x ≠ 0 → ∃ u : (𝓞 K)ˣ,
    ∀ σ : K →+* ℂ,
      D⁻¹ * (Ideal.absNorm (Ideal.span {x}) : ℝ) ^ ((1 : ℝ) / finrank ℚ K) ≤
          ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ ∧
        ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ ≤
          D * (Ideal.absNorm (Ideal.span {x}) : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by
  obtain ⟨C, hC, h⟩ := exists_unit_balanced (K := K)
  refine ⟨Real.exp C, Real.one_le_exp hC, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := h x hx
  refine ⟨u, fun σ => ?_⟩
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  have hu' : ((u : 𝓞 K) : K) ≠ 0 := by
    have := u.ne_zero; exact_mod_cast this
  set t : ℝ := ‖σ ((x : K) * ((u : 𝓞 K) : K))‖ with ht
  have htw : InfinitePlace.mk σ ((x : K) * ((u : 𝓞 K) : K)) = t := InfinitePlace.apply σ _
  have htpos : 0 < t := by
    rw [ht, norm_pos_iff, map_ne_zero]; exact mul_ne_zero hx' hu'
  set T : ℝ := (Ideal.absNorm (Ideal.span {x}) : ℝ) with hT
  have hTpos : 0 < T := by
    rw [hT]
    exact_mod_cast absNorm_pos (c := Ideal.span {x}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have hkey := hu (InfinitePlace.mk σ)
  rw [htw, ← absNorm_span_singleton_real, ← hT] at hkey
  have hTn : T ^ ((1 : ℝ) / finrank ℚ K) = Real.exp (Real.log T / finrank ℚ K) := by
    rw [Real.rpow_def_of_pos hTpos]; congr 1; ring
  rw [hTn]
  obtain ⟨h1, h2⟩ := abs_le.mp hkey
  constructor
  · rw [← Real.exp_neg, ← Real.exp_add]
    calc Real.exp (-C + Real.log T / finrank ℚ K) ≤ Real.exp (Real.log t) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = t := Real.exp_log htpos
  · rw [← Real.exp_add]
    calc t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
lemma repr_pt {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    β.repr ⟨pt β v, pt_mem β v⟩ i = v i := by
  show β.equivFun (β.equivFun.symm v) i = v i
  rw [LinearEquiv.apply_symm_apply]
lemma abs_coord_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) (i : ι) :
    |(v i : ℝ)| ≤ basisSupNorm β ⟨pt β v, pt_mem β v⟩ := by
  have h := abs_repr_le_basisSupNorm β ⟨pt β v, pt_mem β v⟩ i
  rwa [repr_pt] at h
lemma basisSupNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |(v i : ℝ)| ≤ R) : basisSupNorm β ⟨pt β v, pt_mem β v⟩ ≤ R := by
  unfold basisSupNorm
  refine Real.iSup_le (fun i => ?_) hR
  rw [repr_pt]; exact h i
lemma canNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, |(v i : ℝ)| ≤ R) :
    canNorm ((pt β v : 𝓞 K) : K) ≤ (∑ i, ‖cvec β i‖) * R :=
  (canNorm_le_basisSupNorm β ⟨pt β v, pt_mem β v⟩).trans
    (mul_le_mul_of_nonneg_left (basisSupNorm_pt_le β v hR h)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
lemma abs_cast_le_of_mem_boxZ {R : ℤ} {v : ι → ℤ} (h : v ∈ (boxZ R : Finset (ι → ℤ))) (i : ι) :
    |(v i : ℝ)| ≤ (R : ℝ) := by
  have := mem_boxZ.mp h i
  exact_mod_cast this
theorem exists_typeII_generator {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → Submodule.IsPrincipal (𝔪 * b) →
      ∃ y : κ → ℤ, Ideal.span {pt γ y} = 𝔪 * b ∧
        (∀ k, |(y k : ℝ)| ≤ C * (Ideal.absNorm 𝔪 : ℝ) ^ ((1 : ℝ) / finrank ℚ K)) ∧
        ∀ R : ℤ, 0 ≤ R → ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) →
          ∀ j, |(z j : ℝ)| ≤ C * R / (Ideal.absNorm 𝔪 : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by
  obtain ⟨D, hD, hbal⟩ := exists_unit_balanced_sigma (K := K)
  obtain ⟨C1, hC1, h1⟩ := basisSupNorm_le_canNorm hb γ
  obtain ⟨C1', hC1', h1'⟩ := basisSupNorm_le_canNorm hc δ
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  set C2 : ℝ := ∑ i, ‖cvec β i‖ with hC2
  have hC2nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set cg : ℝ := canNorm (g : K) with hcg
  have hcgnn : 0 ≤ cg := canNorm_nonneg _
  set e : ℝ := (1 : ℝ) / finrank ℚ K with he
  have hepos : 0 < e := by
    rw [he]
    have : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
    positivity
  set nb : ℝ := (Ideal.absNorm b : ℝ) ^ e with hnb
  have hNb : (1 : ℝ) ≤ Ideal.absNorm b := by exact_mod_cast absNorm_pos hb
  have hnb1 : 1 ≤ nb := Real.one_le_rpow hNb hepos.le
  set Ca : ℝ := C1 * D * nb with hCa
  set Cb : ℝ := C1' * (cg * C2 * D) with hCb
  have hCann : 0 ≤ Ca := by positivity
  have hCbnn : 0 ≤ Cb := by positivity
  refine ⟨1 + Ca + Cb, by linarith, fun 𝔪 h𝔪 hP => ?_⟩
  haveI := hP
  set y0 : 𝓞 K := Submodule.IsPrincipal.generator (𝔪 * b) with hy0def
  have hy0 : Ideal.span {y0} = 𝔪 * b := Ideal.span_singleton_generator _
  have hmb : 𝔪 * b ≠ ⊥ := mul_ne_zero h𝔪 hb
  have hy0ne : y0 ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hy0
    exact hmb hy0.symm
  obtain ⟨u, hu⟩ := hbal y0 hy0ne
  have hspan1 : Ideal.span {y0 * (u : 𝓞 K)} = 𝔪 * b := by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit, hy0]
  have hy1b : y0 * (u : 𝓞 K) ∈ b := by
    have h2 : y0 * (u : 𝓞 K) ∈ 𝔪 * b := by
      rw [← hspan1]; exact Ideal.mem_span_singleton_self _
    have hle : 𝔪 * b ≤ b := Ideal.mul_le_right
    exact hle h2
  obtain ⟨y, hy⟩ := exists_pt_eq γ hy1b
  have hyK : ((pt γ y : 𝓞 K) : K) = (y0 : K) * ((u : 𝓞 K) : K) := by
    rw [hy]; exact map_mul (algebraMap (𝓞 K) K) y0 (u : 𝓞 K)
  set tm : ℝ := (Ideal.absNorm 𝔪 : ℝ) ^ e with htm
  have hNm : (1 : ℝ) ≤ Ideal.absNorm 𝔪 := by exact_mod_cast absNorm_pos h𝔪
  have htm1 : 1 ≤ tm := Real.one_le_rpow hNm hepos.le
  have htm0 : 0 < tm := lt_of_lt_of_le one_pos htm1
  have hT : (Ideal.absNorm (Ideal.span {y0}) : ℝ) ^ e = tm * nb := by
    rw [hy0, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have hlow : ∀ σ : K →+* ℂ, D⁻¹ * tm ≤ ‖σ ((pt γ y : 𝓞 K) : K)‖ := by
    intro σ
    rw [hyK]
    refine le_trans ?_ (hu σ).1
    rw [hT]
    have : tm ≤ tm * nb := le_mul_of_one_le_right htm0.le hnb1
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hup : canNorm ((pt γ y : 𝓞 K) : K) ≤ D * (tm * nb) := by
    refine ciSup_le fun σ => ?_
    rw [hyK, ← hT]
    exact (hu σ).2
  refine ⟨y, by rw [hy, hspan1], fun k => ?_, fun R hR z hz j => ?_⟩
  · calc |(y k : ℝ)| ≤ basisSupNorm γ ⟨pt γ y, pt_mem γ y⟩ := abs_coord_le γ y k
      _ ≤ C1 * canNorm ((pt γ y : 𝓞 K) : K) := h1 ⟨pt γ y, pt_mem γ y⟩
      _ ≤ C1 * (D * (tm * nb)) := mul_le_mul_of_nonneg_left hup hC1
      _ = Ca * tm := by rw [hCa]; ring
      _ ≤ (1 + Ca + Cb) * tm := by
          apply mul_le_mul_of_nonneg_right _ htm0.le
          linarith
  · have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have hx : canNorm ((pt β (m y z) : 𝓞 K) : K) ≤ C2 * R :=
      canNorm_pt_le β (m y z) hRr (abs_cast_le_of_mem_boxZ hz)
    have hK : ((g : 𝓞 K) : K) * ((pt β (m y z) : 𝓞 K) : K) =
        ((pt γ y : 𝓞 K) : K) * ((pt δ z : 𝓞 K) : K) := by
      exact_mod_cast hm y z
    have hz' : canNorm ((pt δ z : 𝓞 K) : K) ≤ cg * C2 * D * R / tm := by
      refine ciSup_le fun σ => ?_
      have hσ := congrArg (fun r => ‖σ r‖) hK
      simp only [map_mul, norm_mul] at hσ
      have h3 : ‖σ ((pt δ z : 𝓞 K) : K)‖ * (D⁻¹ * tm) ≤ cg * (C2 * R) := by
        calc ‖σ ((pt δ z : 𝓞 K) : K)‖ * (D⁻¹ * tm)
            ≤ ‖σ ((pt δ z : 𝓞 K) : K)‖ * ‖σ ((pt γ y : 𝓞 K) : K)‖ :=
              mul_le_mul_of_nonneg_left (hlow σ) (norm_nonneg _)
          _ = ‖σ ((g : 𝓞 K) : K)‖ * ‖σ ((pt β (m y z) : 𝓞 K) : K)‖ := by rw [hσ, mul_comm]
          _ ≤ cg * (C2 * R) :=
              mul_le_mul (norm_le_canNorm σ _) ((norm_le_canNorm σ _).trans hx) (norm_nonneg _)
                hcgnn
      have h4 : 0 < D⁻¹ * tm := by positivity
      calc ‖σ ((pt δ z : 𝓞 K) : K)‖ ≤ cg * (C2 * R) / (D⁻¹ * tm) := (le_div_iff₀ h4).mpr h3
        _ = cg * C2 * D * R / tm := by field_simp
    calc |(z j : ℝ)| ≤ basisSupNorm δ ⟨pt δ z, pt_mem δ z⟩ := abs_coord_le δ z j
      _ ≤ C1' * canNorm ((pt δ z : 𝓞 K) : K) := h1' ⟨pt δ z, pt_mem δ z⟩
      _ ≤ C1' * (cg * C2 * D * R / tm) := mul_le_mul_of_nonneg_left hz' hC1'
      _ = Cb * R / tm := by rw [hCb]; ring
      _ ≤ (1 + Ca + Cb) * R / tm := by
          apply div_le_div_of_nonneg_right _ htm0.le
          apply mul_le_mul_of_nonneg_right _ hRr
          linarith
theorem exists_typeII_fibre {c : Ideal (𝓞 K)} (δ : Basis μ ℤ c) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 1 ≤ C' ∧ ∀ R₂ : ℤ, 1 ≤ R₂ → ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      (((boxZ R₂ : Finset (μ → ℤ)).filter fun z => Ideal.span {pt δ z} = J).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log (C' * R₂) + 1) ^ NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  set C2 : ℝ := ∑ i, ‖cvec δ i‖ with hC2
  have hC2nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, max C2 1, hC, le_max_right _ _, fun R₂ hR₂ J hJ => ?_⟩
  have hRr : (1 : ℝ) ≤ R₂ := by exact_mod_cast hR₂
  have hR1 : (1 : ℝ) ≤ max C2 1 * R₂ := by
    have := le_max_right C2 1
    nlinarith
  have hs : ∀ x ∈ (boxZ R₂ : Finset (μ → ℤ)).image (pt δ), canNorm (x : K) ≤ max C2 1 * R₂ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    refine (canNorm_pt_le δ z (by linarith) (abs_cast_le_of_mem_boxZ hz)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hcard := h (max C2 1 * R₂) hR1 ((boxZ R₂ : Finset (μ → ℤ)).image (pt δ)) J hJ hs
  refine le_trans (le_of_eq ?_) hcard
  rw [Finset.filter_image, Finset.card_image_of_injective _ (pt_injective δ)]
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorMobius ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Finset UniqueFactorizationMonoid
variable {K : Type*} [Field K] [NumberField K]
lemma sup_eq_top_of_isRelPrime {x y : Ideal (𝓞 K)} (h : IsRelPrime x y) : x ⊔ y = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))
lemma mul_sup_mul_sup {x y f : Ideal (𝓞 K)} (hxy : x ⊔ y = ⊤) (hf : x * y ≤ f) :
    (f ⊔ x) * (f ⊔ y) = f := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hf)
  · calc f = f * (x ⊔ y) := by rw [hxy, Ideal.mul_top]
      _ = f * x ⊔ f * y := Ideal.mul_sup _ _ _
      _ ≤ _ := by
        refine sup_le ?_ ?_
        · rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left
        · exact Ideal.mul_mono le_sup_left le_sup_right
theorem sum_idealDivs_mul {x y : Ideal (𝓞 K)} (hxy : IsRelPrime x y) (hx : x ≠ ⊥) (hy : y ≠ ⊥)
    (F : Ideal (𝓞 K) → ℝ) :
    ∑ f ∈ idealDivs (x * y), F f = ∑ d ∈ idealDivs x, ∑ e ∈ idealDivs y, F (d * e) := by
  have hxy0 : x * y ≠ ⊥ := mul_ne_zero hx hy
  have htop := sup_eq_top_of_isRelPrime hxy
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun f => (f ⊔ x, f ⊔ y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, e⟩ hp
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy] at hp
    rw [mem_idealDivs hxy0]; exact mul_dvd_mul hp.1 hp.2
  · intro f hf
    rw [mem_idealDivs hxy0] at hf
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy]
    exact ⟨Ideal.dvd_iff_le.mpr le_sup_right, Ideal.dvd_iff_le.mpr le_sup_right⟩
  · rintro ⟨d, e⟩ hp
    rw [mem_product, mem_idealDivs hx, mem_idealDivs hy] at hp
    have hdx : x ≤ d := Ideal.dvd_iff_le.mp hp.1
    have hey : y ≤ e := Ideal.dvd_iff_le.mp hp.2
    have h1 : e ⊔ x = ⊤ := by
      rw [eq_top_iff, ← htop]; exact sup_le le_sup_right (hey.trans le_sup_left)
    have h2 : d ⊔ y = ⊤ := by
      rw [eq_top_iff, ← htop]; exact sup_le (hdx.trans le_sup_left) le_sup_right
    simp only [Prod.mk.injEq]
    constructor
    · apply le_antisymm (sup_le Ideal.mul_le_left hdx)
      calc d = d * (e ⊔ x) := by rw [h1, Ideal.mul_top]
        _ = d * e ⊔ d * x := Ideal.mul_sup _ _ _
        _ ≤ d * e ⊔ x := sup_le_sup_left Ideal.mul_le_right _
    · apply le_antisymm (sup_le Ideal.mul_le_right hey)
      calc e = (d ⊔ y) * e := by rw [h2, Ideal.top_mul]
        _ = d * e ⊔ y * e := Ideal.sup_mul _ _ _
        _ ≤ d * e ⊔ y := sup_le_sup_left Ideal.mul_le_left _
  · intro f hf
    rw [mem_idealDivs hxy0] at hf
    exact mul_sup_mul_sup htop (Ideal.dvd_iff_le.mp hf)
  · intro _ _; rfl
open Classical in
noncomputable def mobiusK (c : Ideal (𝓞 K)) : ℝ :=
  if c ≠ ⊥ ∧ Squarefree c then (-1) ^ Multiset.card (normalizedFactors c) else 0
lemma abs_mobiusK_le (c : Ideal (𝓞 K)) : |mobiusK c| ≤ 1 := by
  unfold mobiusK; split_ifs <;> simp
lemma mobiusK_top : mobiusK (⊤ : Ideal (𝓞 K)) = 1 := by
  unfold mobiusK
  rw [if_pos ⟨by simp, by rw [← Ideal.one_eq_top]; exact squarefree_one⟩, ← Ideal.one_eq_top,
    normalizedFactors_one]
  simp
lemma mobiusK_prime {p : Ideal (𝓞 K)} (hp : Prime p) : mobiusK p = -1 := by
  unfold mobiusK
  rw [if_pos ⟨hp.ne_zero, hp.squarefree⟩, normalizedFactors_irreducible hp.irreducible]
  simp
lemma mobiusK_primePow {p : Ideal (𝓞 K)} (hp : Prime p) {j : ℕ} (hj : 2 ≤ j) :
    mobiusK (p ^ j) = 0 := by
  unfold mobiusK
  rw [if_neg]
  rintro ⟨_, hsq⟩
  have : p * p ∣ p ^ j := by
    rw [← pow_two]; exact pow_dvd_pow p hj
  exact hp.not_unit (hsq p this)
lemma mobiusK_mul {x y : Ideal (𝓞 K)} (hxy : IsRelPrime x y) :
    mobiusK (x * y) = mobiusK x * mobiusK y := by
  unfold mobiusK
  by_cases hx : x = ⊥
  · subst hx; simp
  by_cases hy : y = ⊥
  · subst hy; simp
  have hxy0 : x * y ≠ ⊥ := mul_ne_zero hx hy
  by_cases hsx : Squarefree x <;> by_cases hsy : Squarefree y
  · rw [if_pos ⟨hxy0, squarefree_mul_iff.mpr ⟨hxy, hsx, hsy⟩⟩, if_pos ⟨hx, hsx⟩,
      if_pos ⟨hy, hsy⟩, normalizedFactors_mul hx hy, Multiset.card_add, pow_add]
  all_goals
    rw [if_neg (fun h => by
      have := squarefree_mul_iff.mp h.2
      first | exact hsx this.2.1 | exact hsy this.2.2)]
    simp [hsx, hsy, hx, hy]
lemma isRelPrime_of_dvd {x y d e : Ideal (𝓞 K)} (hxy : IsRelPrime x y) (hd : d ∣ x)
    (he : e ∣ y) : IsRelPrime d e :=
  fun _ hzd hze => hxy (hzd.trans hd) (hze.trans he)
theorem sum_idealDivs_mobiusK (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) :
    ∑ d ∈ idealDivs c, mobiusK d = if c = ⊤ then 1 else 0 := by
  classical
  induction c using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact absurd rfl hc
  | h1 hu =>
    rw [Ideal.isUnit_iff.mp hu, idealDivs_top, sum_singleton, mobiusK_top, if_pos rfl]
  | hpr i hp =>
    rename_i p
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := Ideal.isPrime_of_prime hp
    have hN2 : 1 < Ideal.absNorm p := by
      have h0 := absNorm_pos hp0
      have h1 : Ideal.absNorm p ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hpP.ne_top
      omega
    have hinj : Set.InjOn (fun j : ℕ => p ^ j) (range (i + 1) : Set ℕ) := by
      intro a _ b _ hab
      have := congrArg Ideal.absNorm hab
      simp only [map_pow] at this
      exact Nat.pow_right_injective hN2 this
    rw [idealDivs_primePow hp, sum_image hinj]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [mobiusK_top]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hne : p ^ (k + 1) ≠ ⊤ := by
      intro h
      apply hpP.ne_top
      rw [eq_top_iff, ← h]; exact Ideal.pow_le_self (by omega)
    have hz : ∑ j ∈ range k, mobiusK (p ^ (j + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun j _ => mobiusK_primePow hp (by omega)
    rw [if_neg hne, Finset.sum_range_succ', Finset.sum_range_succ', hz, zero_add, pow_one,
      pow_zero, mobiusK_prime hp, Ideal.one_eq_top, mobiusK_top]
    norm_num
  | hcp hxy ihx ihy =>
    rename_i x y
    have hx0 : x ≠ ⊥ := by rintro rfl; exact hc (by simp)
    have hy0 : y ≠ ⊥ := by rintro rfl; exact hc (by simp)
    rw [sum_idealDivs_mul hxy hx0 hy0]
    have hm : ∀ d ∈ idealDivs x, ∑ e ∈ idealDivs y, mobiusK (d * e) =
        mobiusK d * ∑ e ∈ idealDivs y, mobiusK e := by
      intro d hd
      rw [Finset.mul_sum]
      refine sum_congr rfl fun e he => mobiusK_mul (isRelPrime_of_dvd hxy
        ((mem_idealDivs hx0).mp hd) ((mem_idealDivs hy0).mp he))
    rw [sum_congr rfl hm, ← Finset.sum_mul, ihx hx0, ihy hy0]
    have hiff : x * y = ⊤ ↔ x = ⊤ ∧ y = ⊤ := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [eq_top_iff, ← h]; exact Ideal.mul_le_left
        · rw [eq_top_iff, ← h]; exact Ideal.mul_le_right
      · rintro ⟨rfl, rfl⟩; simp
    by_cases h1 : x = ⊤ <;> by_cases h2 : y = ⊤ <;> simp [h1, h2, hiff]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorVaughan ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Finset
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical
lemma filter_mul_dvd_eq {c e g : Ideal (𝓞 K)} (hc : c ≠ ⊥) (hceg : c = e * g) :
    (idealDivs c).filter (fun d => d * e ∣ c) = idealDivs g := by
  have he : e ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  have hg : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  ext d
  rw [mem_filter, mem_idealDivs hc, mem_idealDivs hg, hceg, mul_comm d e,
    mul_dvd_mul_iff_left he]
  exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left g e), h⟩⟩
theorem sum_idealDivs_mobiusK_mul_dvd {c e : Ideal (𝓞 K)} (hc : c ≠ ⊥) (he : e ∣ c) :
    ∑ d ∈ idealDivs c, (if d * e ∣ c then mobiusK d else 0) = if e = c then 1 else 0 := by
  obtain ⟨g, hceg⟩ := he
  have he0 : e ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  have hg0 : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hceg]; simp)
  rw [← sum_filter, filter_mul_dvd_eq hc hceg, sum_idealDivs_mobiusK g hg0]
  have hiff : g = ⊤ ↔ e = c := by
    constructor
    · rintro rfl; rw [hceg, Ideal.mul_top]
    · intro h
      have : e * g = e * 1 := by rw [mul_one, ← hceg, h]
      rw [mul_left_cancel₀ he0 this, Ideal.one_eq_top]
  by_cases h : g = ⊤
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
theorem sum_idealDivs_vonMangoldtK_mul_dvd {c d : Ideal (𝓞 K)} (hc : c ≠ ⊥) (hd : d ∣ c) :
    ∑ e ∈ idealDivs c, (if d * e ∣ c then vonMangoldtK e else 0) =
      Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d) := by
  obtain ⟨g, hcdg⟩ := hd
  have hd0 : d ≠ ⊥ := by rintro rfl; exact hc (by rw [hcdg]; simp)
  have hg0 : g ≠ ⊥ := by rintro rfl; exact hc (by rw [hcdg]; simp)
  have hfilt : (idealDivs c).filter (fun e => d * e ∣ c) = idealDivs g := by
    ext e
    rw [mem_filter, mem_idealDivs hc, mem_idealDivs hg0, hcdg, mul_dvd_mul_iff_left hd0]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (dvd_mul_left g d), h⟩⟩
  rw [← sum_filter, hfilt, sum_idealDivs_vonMangoldtK g hg0, hcdg, map_mul, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (absNorm_pos hd0).ne')
      (by exact_mod_cast (absNorm_pos hg0).ne')]
  ring
noncomputable def truncLe (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) : ℝ :=
  if (Ideal.absNorm d : ℝ) ≤ X then f d else 0
noncomputable def truncGt (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) : ℝ :=
  if X < (Ideal.absNorm d : ℝ) then f d else 0
lemma truncGt_eq (X : ℝ) (f : Ideal (𝓞 K) → ℝ) (d : Ideal (𝓞 K)) :
    truncGt X f d = f d - truncLe X f d := by
  unfold truncGt truncLe
  by_cases h : X < (Ideal.absNorm d : ℝ)
  · rw [if_pos h, if_neg (not_le.mpr h)]; ring
  · rw [if_neg h, if_pos (not_lt.mp h)]; ring
noncomputable def conv3 (c : Ideal (𝓞 K)) (f g : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c, if d * e ∣ c then f d * g e else 0
theorem vaughan_identity_ideal (c : Ideal (𝓞 K)) (hc : c ≠ ⊥) (U V : ℝ) :
    vonMangoldtK c =
      truncLe V vonMangoldtK c
      + ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
      - conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK)
      + conv3 c (truncGt U mobiusK) (truncGt V vonMangoldtK) := by
  have hcc : c ∈ idealDivs c := (mem_idealDivs hc).mpr dvd_rfl
  have hpt : ∀ d e : Ideal (𝓞 K),
      (if d * e ∣ c then truncGt U mobiusK d * truncGt V vonMangoldtK e else 0) =
        (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e
        - truncLe U mobiusK d * (if d * e ∣ c then vonMangoldtK e else 0)
        + (if d * e ∣ c then truncLe U mobiusK d * truncLe V vonMangoldtK e else 0) := by
    intro d e
    rw [truncGt_eq U mobiusK, truncGt_eq V vonMangoldtK]
    split_ifs <;> ring
  have h1 : ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c,
      (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e =
        truncGt V vonMangoldtK c := by
    rw [Finset.sum_comm]
    have : ∀ e ∈ idealDivs c, ∑ d ∈ idealDivs c,
        (if d * e ∣ c then mobiusK d else 0) * truncGt V vonMangoldtK e =
          if e = c then truncGt V vonMangoldtK e else 0 := by
      intro e he
      rw [← Finset.sum_mul, sum_idealDivs_mobiusK_mul_dvd hc ((mem_idealDivs hc).mp he)]
      split_ifs <;> ring
    rw [sum_congr rfl this, sum_ite_eq', if_pos hcc]
  have h2 : ∑ d ∈ idealDivs c, ∑ e ∈ idealDivs c,
      truncLe U mobiusK d * (if d * e ∣ c then vonMangoldtK e else 0) =
        ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d)) := by
    refine sum_congr rfl fun d hd => ?_
    rw [← Finset.mul_sum, sum_idealDivs_vonMangoldtK_mul_dvd hc ((mem_idealDivs hc).mp hd)]
  have hconv : conv3 c (truncGt U mobiusK) (truncGt V vonMangoldtK) =
      truncGt V vonMangoldtK c
      - ∑ d ∈ idealDivs c, truncLe U mobiusK d *
          (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
      + conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK) := by
    unfold conv3
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2]
  rw [hconv, truncGt_eq V vonMangoldtK c]
  ring
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealMoment ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Finset Filter Topology
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
lemma mem_idealsNormLe {X : ℝ} (hX : 0 ≤ X) {𝔞 : Ideal (𝓞 K)} :
    𝔞 ∈ idealsNormLe K X ↔ 𝔞 ≠ ⊥ ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ X := by
  unfold idealsNormLe
  rw [mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : Ideal.absNorm 𝔞 ≤ ⌊X⌋₊ := h1
    exact ⟨h2, (Nat.le_floor_iff hX).mp h1'⟩
  · rintro ⟨h1, h2⟩
    have h2' : Ideal.absNorm 𝔞 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX).mpr h2
    exact ⟨h2', h1⟩
lemma idealsNormLe_mono {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    idealsNormLe K X ⊆ idealsNormLe K Y := by
  intro 𝔞 h
  rw [mem_idealsNormLe hX] at h
  rw [mem_idealsNormLe (hX.trans hXY)]
  exact ⟨h.1, h.2.trans hXY⟩
lemma one_le_absNorm {𝔞 : Ideal (𝓞 K)} (h : 𝔞 ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
  exact_mod_cast absNorm_pos h
lemma idealsNormLe_eq_empty {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 1) : idealsNormLe K X = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun 𝔞 h => ?_
  rw [mem_idealsNormLe hX0] at h
  linarith [one_le_absNorm h.1]
lemma finite_absNorm_le_real (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    Finite {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} := by
  have h := Ring.HasFiniteQuotients.finite_absNorm_le (R := 𝓞 K) ⌊s⌋₊
  refine Finite.of_injective
    (fun I => (⟨I.1, h.mem_toFinset.mpr (Nat.le_floor I.2)⟩ : h.toFinset)) ?_
  intro I J hIJ
  exact Subtype.ext (congrArg (fun x : h.toFinset => (x : Ideal (𝓞 K))) hIJ)
lemma card_le_natCard {α : Type*} (F : Finset α) (p : α → Prop) (hfin : Finite {x // p x})
    (h : ∀ x ∈ F, p x) : F.card ≤ Nat.card {x // p x} := by
  haveI := Fintype.ofFinite {x // p x}
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe F]
  exact Fintype.card_le_of_injective (fun x : F => (⟨x.1, h x.1 x.2⟩ : {x // p x}))
    (fun x y hxy => Subtype.ext (congrArg (fun z : {x // p x} => (z : α)) hxy))
theorem exists_card_idealsNormLe_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C * X := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun s : ℝ =>
      (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s) atTop (𝓝 L) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  have hev := (tendsto_order.1 hL).2 (L + 1) (lt_add_one L)
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hev
  set s1 : ℝ := max s0 1 with hs1def
  have hs1pos : 0 < s1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set D : ℝ := (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} : ℝ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨max D (|L| + 1) + 1, by positivity, fun X hX => ?_⟩
  have hCD : D ≤ max D (|L| + 1) + 1 := by linarith [le_max_left D (|L| + 1)]
  have hCL : L + 1 ≤ max D (|L| + 1) + 1 := by
    linarith [le_max_right D (|L| + 1), le_abs_self L]
  by_cases hX1 : X < 1
  · rw [idealsNormLe_eq_empty hX hX1, card_empty, Nat.cast_zero]
    positivity
  · push_neg at hX1
    have hcard : ((idealsNormLe K X).card : ℝ) ≤
        Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} := by
      exact_mod_cast card_le_natCard _ _ (finite_absNorm_le_real K X)
        (fun I hI => ((mem_idealsNormLe hX).mp hI).2)
    by_cases hXs : X ≤ s1
    · haveI := finite_absNorm_le_real K s1
      have hmono : Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} ≤
          Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} :=
        Nat.card_le_card_of_injective
          (fun I => (⟨I.1, I.2.trans hXs⟩ : {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1}))
          (fun I J h => Subtype.ext (congrArg
            (fun z : {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ s1} => (z : Ideal (𝓞 K))) h))
      have hmono' : (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) ≤ D := by
        rw [hD]; exact_mod_cast hmono
      calc ((idealsNormLe K X).card : ℝ) ≤ D := hcard.trans hmono'
        _ ≤ D * X := le_mul_of_one_le_right hD0 hX1
        _ ≤ (max D (|L| + 1) + 1) * X := mul_le_mul_of_nonneg_right hCD hX
    · push_neg at hXs
      have hXpos : 0 < X := by linarith
      have h1 := hs0 X ((le_max_left s0 1).trans hXs.le)
      rw [div_lt_iff₀ hXpos] at h1
      calc ((idealsNormLe K X).card : ℝ) ≤ (L + 1) * X := hcard.trans h1.le
        _ ≤ (max D (|L| + 1) + 1) * X := mul_le_mul_of_nonneg_right hCL hX
noncomputable def harm (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  ∑ 𝔞 ∈ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞
lemma harm_nonneg (X : ℝ) : 0 ≤ harm K X := sum_nonneg fun _ _ => by positivity
lemma harm_mono {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) : harm K X ≤ harm K Y :=
  sum_le_sum_of_subset_of_nonneg (idealsNormLe_mono hX hXY) (fun _ _ _ => by positivity)
lemma harm_double {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) {X : ℝ} (hX : 1 ≤ X) :
    harm K (2 * X) ≤ harm K X + 2 * C0 := by
  have hX0 : 0 ≤ X := by linarith
  have h2X0 : 0 ≤ 2 * X := by linarith
  have hsub := idealsNormLe_mono (K := K) hX0 (by linarith : X ≤ 2 * X)
  have hsd : ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 ≤
      2 * C0 := by
    calc ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞
        ≤ ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, 1 / X := by
          refine sum_le_sum fun 𝔞 h𝔞 => ?_
          rw [Finset.mem_sdiff, mem_idealsNormLe h2X0, mem_idealsNormLe hX0] at h𝔞
          have hgt : X < Ideal.absNorm 𝔞 := by
            by_contra hle
            push_neg at hle
            exact h𝔞.2 ⟨h𝔞.1.1, hle⟩
          exact one_div_le_one_div_of_le (by linarith) hgt.le
      _ = ((idealsNormLe K (2 * X) \ idealsNormLe K X).card : ℝ) * (1 / X) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((idealsNormLe K (2 * X)).card : ℝ) * (1 / X) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_le_card sdiff_subset
      _ ≤ (C0 * (2 * X)) * (1 / X) :=
          mul_le_mul_of_nonneg_right (hC0 _ h2X0) (by positivity)
      _ = 2 * C0 := by field_simp
  calc harm K (2 * X)
      = ∑ 𝔞 ∈ idealsNormLe K (2 * X) \ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 +
          ∑ 𝔞 ∈ idealsNormLe K X, (1 : ℝ) / Ideal.absNorm 𝔞 := (sum_sdiff hsub).symm
    _ ≤ 2 * C0 + harm K X := add_le_add hsd le_rfl
    _ = harm K X + 2 * C0 := add_comm _ _
lemma harm_pow {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) (k : ℕ) :
    harm K ((2 : ℝ) ^ k) ≤ C0 + 2 * C0 * k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, add_zero]
    calc harm K 1 ≤ ∑ 𝔞 ∈ idealsNormLe K 1, (1 : ℝ) := by
          refine sum_le_sum fun 𝔞 h𝔞 => ?_
          have h := (mem_idealsNormLe (zero_le_one)).mp h𝔞
          rw [div_le_one (by linarith [one_le_absNorm h.1])]
          exact one_le_absNorm h.1
      _ = ((idealsNormLe K 1).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ C0 * 1 := hC0 1 zero_le_one
      _ = C0 := mul_one _
  | succ k ih =>
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    have := harm_double hC0 (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ k)
    push_cast
    linarith
theorem exists_harm_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → harm K X ≤ C * (1 + Real.log X) := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  refine ⟨4 * C0, by positivity, fun X hX => ?_⟩
  have hXpos : 0 < X := by linarith
  set k : ℕ := ⌈Real.logb 2 X⌉₊ with hk
  have hk1 : Real.logb 2 X ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < Real.logb 2 X + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hX)
  have hXk : X ≤ (2 : ℝ) ^ k := by
    calc X = (2 : ℝ) ^ (Real.logb 2 X) :=
          (Real.rpow_logb two_pos (by norm_num) hXpos).symm
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hk1
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have hlx : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlog : Real.logb 2 X ≤ 2 * Real.log X := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hk3 : (k : ℝ) ≤ 2 * Real.log X + 1 := by linarith
  have h4 := mul_le_mul_of_nonneg_left hk3 (by positivity : (0 : ℝ) ≤ 2 * C0)
  calc harm K X ≤ harm K ((2 : ℝ) ^ k) := harm_mono hXpos.le hXk
    _ ≤ C0 + 2 * C0 * k := harm_pow hC0 k
    _ ≤ 4 * C0 * (1 + Real.log X) := by nlinarith
theorem sum_divisors_reindex {X : ℝ} (hX : 0 ≤ X) (G : Ideal (𝓞 K) → Ideal (𝓞 K) → ℝ) :
    ∑ 𝔪 ∈ idealsNormLe K X, ∑ d ∈ idealDivs 𝔪, G d 𝔪 =
      ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), G d (d * h) := by
  have h1 : ∀ 𝔪 ∈ idealsNormLe K X, ∑ d ∈ idealDivs 𝔪, G d 𝔪 =
      ∑ d ∈ idealsNormLe K X, if d ∣ 𝔪 then G d 𝔪 else 0 := by
    intro 𝔪 h𝔪
    have hm := (mem_idealsNormLe hX).mp h𝔪
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    rw [mem_idealDivs hm.1, mem_filter, mem_idealsNormLe hX]
    constructor
    · intro hd
      refine ⟨⟨ne_bot_of_dvd hm.1 hd, ?_⟩, hd⟩
      have hle : Ideal.absNorm d ≤ Ideal.absNorm 𝔪 :=
        Nat.le_of_dvd (absNorm_pos hm.1) (map_dvd Ideal.absNorm hd)
      have hle' : (Ideal.absNorm d : ℝ) ≤ Ideal.absNorm 𝔪 := by exact_mod_cast hle
      exact hle'.trans hm.2
    · exact fun h => h.2
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_idealsNormLe hX).mp hd
  have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith [one_le_absNorm hd'.1]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun h => d * h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    rw [mem_idealsNormLe (div_nonneg hX hNd.le)] at hh
    rw [mem_filter, mem_idealsNormLe hX]
    refine ⟨⟨mul_ne_zero hd'.1 hh.1, ?_⟩, dvd_mul_right d h⟩
    rw [map_mul, Nat.cast_mul]
    have h3 := (le_div_iff₀ hNd).mp hh.2
    linarith [mul_comm (Ideal.absNorm h : ℝ) (Ideal.absNorm d : ℝ)]
  · intro h _ h' _ e
    exact mul_left_cancel₀ (show d ≠ 0 from hd'.1) e
  · intro 𝔪 h𝔪
    rw [mem_coe, mem_filter, mem_idealsNormLe hX] at h𝔪
    obtain ⟨⟨hm0, hmX⟩, h, rfl⟩ := h𝔪
    have hh0 : h ≠ ⊥ := by
      rintro rfl
      exact hm0 (by simp)
    refine ⟨h, ?_, rfl⟩
    rw [mem_coe, mem_idealsNormLe (div_nonneg hX hNd.le)]
    refine ⟨hh0, ?_⟩
    rw [map_mul, Nat.cast_mul] at hmX
    rw [le_div_iff₀ hNd]
    linarith [mul_comm (Ideal.absNorm h : ℝ) (Ideal.absNorm d : ℝ)]
noncomputable def tauK (𝔪 : Ideal (𝓞 K)) : ℝ := ((idealDivs 𝔪).card : ℝ)
lemma tauK_nonneg (𝔪 : Ideal (𝓞 K)) : 0 ≤ tauK 𝔪 := by unfold tauK; positivity
theorem tauK_mul_le {d h : Ideal (𝓞 K)} (hd : d ≠ ⊥) (hh : h ≠ ⊥) :
    tauK (d * h) ≤ tauK d * tauK h := by
  unfold tauK
  rw [← Nat.cast_mul, ← card_product]
  have hsurj : Set.SurjOn (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) => p.1 * p.2)
      (↑(idealDivs d ×ˢ idealDivs h)) (↑(idealDivs (d * h))) := by
    intro t ht
    rw [mem_coe, mem_idealDivs (mul_ne_zero hd hh)] at ht
    have hut : t ⊔ d ∣ t := Ideal.dvd_iff_le.mpr le_sup_left
    have hud : t ⊔ d ∣ d := Ideal.dvd_iff_le.mpr le_sup_right
    obtain ⟨v, hv⟩ := hut
    obtain ⟨d', hd'⟩ := hud
    have hu0 : t ⊔ d ≠ 0 := ne_bot_of_dvd hd ⟨d', hd'⟩
    have hsup : v ⊔ d' = ⊤ := by
      have h1 : (t ⊔ d) * (v ⊔ d') = (t ⊔ d) * ⊤ := by
        rw [Ideal.mul_sup, ← hv, ← hd', Ideal.mul_top]
      exact mul_left_cancel₀ hu0 h1
    have hvdh : v ∣ d' * h := by
      have h1 : (t ⊔ d) * v ∣ (t ⊔ d) * (d' * h) := by
        rw [← hv, ← mul_assoc, ← hd']; exact ht
      exact (mul_dvd_mul_iff_left hu0).mp h1
    have hvh : v ∣ h := by
      rw [Ideal.dvd_iff_le]
      have h2 : h * d' ≤ v := by
        rw [mul_comm]; exact Ideal.dvd_iff_le.mp hvdh
      have h3 : h * v ≤ v := Ideal.mul_le_right
      calc h = h * (v ⊔ d') := by rw [hsup, Ideal.mul_top]
        _ = h * v ⊔ h * d' := Ideal.mul_sup _ _ _
        _ ≤ v := sup_le h3 h2
    refine ⟨(t ⊔ d, v), ?_, hv.symm⟩
    rw [mem_coe, mem_product, mem_idealDivs hd, mem_idealDivs hh]
    exact ⟨⟨d', hd'⟩, hvh⟩
  exact_mod_cast card_le_card_of_surjOn _ hsurj
lemma sum_tauK_le {C0 : ℝ}
    (hC0 : ∀ X : ℝ, 0 ≤ X → ((idealsNormLe K X).card : ℝ) ≤ C0 * X) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ 𝔪 ∈ idealsNormLe K Y, tauK 𝔪 ≤ C0 * Y * harm K Y := by
  have e : ∑ 𝔪 ∈ idealsNormLe K Y, tauK 𝔪 =
      ∑ 𝔪 ∈ idealsNormLe K Y, ∑ _d ∈ idealDivs 𝔪, (1 : ℝ) := by
    refine sum_congr rfl fun 𝔪 _ => ?_
    unfold tauK
    rw [sum_const, nsmul_eq_mul, mul_one]
  have hre := sum_divisors_reindex hY (fun (_ _ : Ideal (𝓞 K)) => (1 : ℝ))
  beta_reduce at hre
  rw [e, hre]
  unfold harm
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_idealsNormLe hY).mp hd
  have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith [one_le_absNorm hd'.1]
  rw [sum_const, nsmul_eq_mul, mul_one]
  calc ((idealsNormLe K (Y / Ideal.absNorm d)).card : ℝ)
      ≤ C0 * (Y / Ideal.absNorm d) := hC0 _ (div_nonneg hY hNd.le)
    _ = C0 * Y * (1 / Ideal.absNorm d) := by ring
theorem exists_sum_tauK_sq_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3 := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  obtain ⟨Ch, hChpos, hCh⟩ := exists_harm_le K
  refine ⟨C0 * Ch ^ 3, by positivity, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hC0nn : 0 ≤ C0 := hC0pos.le
  set Hh : ℝ := harm K X with hHh
  have hH : Hh ≤ Ch * (1 + Real.log X) := hCh X hX
  have hH0 : 0 ≤ Hh := harm_nonneg X
  have hA : ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2 =
      ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) := by
    have hre := sum_divisors_reindex hX0 (fun (_ 𝔪 : Ideal (𝓞 K)) => tauK 𝔪)
    beta_reduce at hre
    rw [← hre]
    refine sum_congr rfl fun 𝔪 _ => ?_
    rw [sum_const, nsmul_eq_mul, sq]
    rfl
  have hB : ∀ d ∈ idealsNormLe K X,
      ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) ≤
        tauK d * (C0 * (X / Ideal.absNorm d) * Hh) := by
    intro d hd
    have hd' := (mem_idealsNormLe hX0).mp hd
    have hNd1 : (1 : ℝ) ≤ Ideal.absNorm d := one_le_absNorm hd'.1
    have hNd : (0 : ℝ) < Ideal.absNorm d := by linarith
    have hq0 : 0 ≤ X / Ideal.absNorm d := div_nonneg hX0 hNd.le
    have hqX : X / Ideal.absNorm d ≤ X := div_le_self hX0 hNd1
    calc ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h)
        ≤ ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK d * tauK h :=
          sum_le_sum fun h hh => tauK_mul_le hd'.1 ((mem_idealsNormLe hq0).mp hh).1
      _ = tauK d * ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK h := (mul_sum _ _ _).symm
      _ ≤ tauK d * (C0 * (X / Ideal.absNorm d) * harm K (X / Ideal.absNorm d)) :=
          mul_le_mul_of_nonneg_left (sum_tauK_le hC0 hq0) (tauK_nonneg d)
      _ ≤ tauK d * (C0 * (X / Ideal.absNorm d) * Hh) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (harm_mono hq0 hqX) (mul_nonneg hC0nn hq0))
            (tauK_nonneg d)
  have hC : ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) ≤ Hh ^ 2 := by
    have e : ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) =
        ∑ d ∈ idealsNormLe K X, ∑ _u ∈ idealDivs d, 1 / (Ideal.absNorm d : ℝ) := by
      refine sum_congr rfl fun d _ => ?_
      rw [sum_const, nsmul_eq_mul]
      rfl
    have hre := sum_divisors_reindex hX0
      (fun (_ d : Ideal (𝓞 K)) => 1 / (Ideal.absNorm d : ℝ))
    beta_reduce at hre
    rw [e, hre]
    calc ∑ u ∈ idealsNormLe K X, ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u),
          1 / (Ideal.absNorm (u * v) : ℝ)
        ≤ ∑ u ∈ idealsNormLe K X, 1 / (Ideal.absNorm u : ℝ) * Hh := by
          refine sum_le_sum fun u hu => ?_
          have hu' := (mem_idealsNormLe hX0).mp hu
          have hNu1 : (1 : ℝ) ≤ Ideal.absNorm u := one_le_absNorm hu'.1
          have hNu : (0 : ℝ) < Ideal.absNorm u := by linarith
          have hq0 : 0 ≤ X / Ideal.absNorm u := div_nonneg hX0 hNu.le
          have hqX : X / Ideal.absNorm u ≤ X := div_le_self hX0 hNu1
          calc ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u), 1 / (Ideal.absNorm (u * v) : ℝ)
              = ∑ v ∈ idealsNormLe K (X / Ideal.absNorm u),
                  1 / (Ideal.absNorm u : ℝ) * (1 / (Ideal.absNorm v : ℝ)) := by
                refine sum_congr rfl fun v _ => ?_
                rw [map_mul, Nat.cast_mul]
                ring
            _ = 1 / (Ideal.absNorm u : ℝ) * harm K (X / Ideal.absNorm u) :=
                (mul_sum _ _ _).symm
            _ ≤ 1 / (Ideal.absNorm u : ℝ) * Hh :=
                mul_le_mul_of_nonneg_left (harm_mono hq0 hqX) (by positivity)
      _ = Hh * Hh := by rw [← sum_mul]; rfl
      _ = Hh ^ 2 := (sq Hh).symm
  calc ∑ 𝔪 ∈ idealsNormLe K X, tauK 𝔪 ^ 2
      = ∑ d ∈ idealsNormLe K X, ∑ h ∈ idealsNormLe K (X / Ideal.absNorm d), tauK (d * h) := hA
    _ ≤ ∑ d ∈ idealsNormLe K X, tauK d * (C0 * (X / Ideal.absNorm d) * Hh) := sum_le_sum hB
    _ = C0 * X * Hh * ∑ d ∈ idealsNormLe K X, tauK d * (1 / (Ideal.absNorm d : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by ring
    _ ≤ C0 * X * Hh * Hh ^ 2 := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = C0 * X * Hh ^ 3 := by ring
    _ ≤ C0 * X * (Ch * (1 + Real.log X)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 hH 3) (by positivity)
    _ = C0 * Ch ^ 3 * X * (1 + Real.log X) ^ 3 := by ring
theorem exists_sum_sq_le_of_norm_le_tauK (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ A : Ideal (𝓞 K) → ℂ,
      (∀ 𝔪 ∈ idealsNormLe K X, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∑ 𝔪 ∈ idealsNormLe K X, ‖A 𝔪‖ ^ 2 ≤ C * X * (1 + Real.log X) ^ 3 := by
  obtain ⟨C, hC, h⟩ := exists_sum_tauK_sq_le K
  exact ⟨C, hC, fun X hX A hA => (sum_le_sum fun 𝔪 h𝔪 =>
    pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2).trans (h X hX)⟩
lemma norm_divisorSum_truncGt_mobiusK_le (U : ℝ) (𝔪 : Ideal (𝓞 K)) :
    ‖((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ)‖ ≤ tauK 𝔪 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold tauK
  rw [← nsmul_one, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  unfold truncGt
  split_ifs
  · exact abs_mobiusK_le d
  · simp
lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl
lemma vonMangoldtK_le_log {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) :
    vonMangoldtK c ≤ Real.log (Ideal.absNorm c) := by
  rw [← sum_idealDivs_vonMangoldtK c hc]
  exact single_le_sum (f := vonMangoldtK) (fun d _ => vonMangoldtK_nonneg d)
    ((mem_idealDivs hc).mpr dvd_rfl)
theorem exists_sum_vonMangoldtK_sq_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2 ≤ C * X * Real.log X ^ 2 := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_card_idealsNormLe_le K
  refine ⟨C0, hC0pos, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  calc ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2
      ≤ ∑ 𝔢 ∈ idealsNormLe K X, Real.log X ^ 2 := by
        refine sum_le_sum fun 𝔢 h𝔢 => ?_
        have h := (mem_idealsNormLe hX0).mp h𝔢
        have h1 : vonMangoldtK 𝔢 ≤ Real.log X :=
          (vonMangoldtK_le_log h.1).trans
            (Real.log_le_log (by linarith [one_le_absNorm h.1]) h.2)
        exact pow_le_pow_left₀ (vonMangoldtK_nonneg 𝔢) h1 2
    _ = ((idealsNormLe K X).card : ℝ) * Real.log X ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C0 * X * Real.log X ^ 2 := mul_le_mul_of_nonneg_right (hC0 X hX0) (by positivity)
theorem conv3_eq_sum_pairs {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (f g : Ideal (𝓞 K) → ℝ) :
    conv3 c f g = ∑ 𝔪 ∈ idealDivs c, ∑ 𝔢 ∈ idealDivs c,
      if 𝔪 * 𝔢 = c then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 := by
  unfold conv3
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨m0, hm0⟩ := (mem_idealDivs hc).mp he
  have he0 : e ≠ ⊥ := ne_bot_of_dvd hc ((mem_idealDivs hc).mp he)
  have hm00 : m0 ≠ ⊥ := by
    rintro rfl
    exact hc (by rw [hm0]; simp)
  have hm0c : m0 ∈ idealDivs c := (mem_idealDivs hc).mpr ⟨e, by rw [hm0, mul_comm]⟩
  have hL : ∑ d ∈ idealDivs c, (if d * e ∣ c then f d * g e else 0) =
      (∑ d ∈ idealDivs m0, f d) * g e := by
    rw [← sum_filter, filter_mul_dvd_eq hc hm0, sum_mul]
  have hR : ∑ 𝔪 ∈ idealDivs c, (if 𝔪 * e = c then (∑ d ∈ idealDivs 𝔪, f d) * g e else 0) =
      (∑ d ∈ idealDivs m0, f d) * g e := by
    rw [sum_eq_single_of_mem m0 hm0c]
    · rw [if_pos (by rw [hm0, mul_comm])]
    · intro 𝔪 _ hne
      rw [if_neg]
      intro h
      apply hne
      have h2 : e * 𝔪 = e * m0 := by rw [mul_comm, h, hm0]
      exact mul_left_cancel₀ (show e ≠ 0 from he0) h2
  rw [hL, hR]
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealVaughan ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma absNorm_le_of_dvd {d c : Ideal (𝓞 K)} (hc : c ≠ ⊥) (h : d ∣ c) :
    (Ideal.absNorm d : ℝ) ≤ Ideal.absNorm c := by
  have hle : Ideal.absNorm d ≤ Ideal.absNorm c :=
    Nat.le_of_dvd (absNorm_pos hc) (map_dvd Ideal.absNorm h)
  exact_mod_cast hle
lemma divisorSum_truncGt_eq_zero {U : ℝ} {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥)
    (h : (Ideal.absNorm 𝔪 : ℝ) ≤ U) (f : Ideal (𝓞 K) → ℝ) :
    ∑ d ∈ idealDivs 𝔪, truncGt U f d = 0 := by
  refine sum_eq_zero fun d hd => ?_
  unfold truncGt
  rw [if_neg]
  rw [not_lt]
  exact (absNorm_le_of_dvd h𝔪 ((mem_idealDivs h𝔪).mp hd)).trans h
theorem typeII_vaughan_swap {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (S : Set (ι → ℝ)) (R : ℤ) (Jf : (ι → ℤ) → Ideal (𝓞 K))
    (hJ : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → Ideal.span {pt β v} = a * Jf v)
    {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → (Ideal.absNorm (Jf v) : ℝ) ≤ X)
    (f g : Ideal (𝓞 K) → ℝ) (θ : ι → ℝ) :
    ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (Jf v) f g : ℝ) : ℂ) * eK (ph θ v) =
      ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
        ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) *
          ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
            eK (ph θ v) := by
  have ha0 : a ≠ 0 := ha
  have hpt : ∀ v ∈ latticeIn S R, pt β v ≠ 0 →
      conv3 (Jf v) f g = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
        if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 := by
    intro v hv hv0
    have hJ0 : Jf v ≠ ⊥ := by
      intro h0
      have h1 := hJ v hv hv0
      rw [h0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
      exact hv0 h1
    have hsub : idealDivs (Jf v) ⊆ idealsNormLe K X := by
      intro d hd
      have hd' := (mem_idealDivs hJ0).mp hd
      rw [mem_idealsNormLe hX0]
      exact ⟨ne_bot_of_dvd hJ0 hd', (absNorm_le_of_dvd hJ0 hd').trans (hX v hv hv0)⟩
    have hiff : ∀ 𝔪 𝔢 : Ideal (𝓞 K),
        𝔪 * 𝔢 = Jf v ↔ Ideal.span {pt β v} = a * 𝔪 * 𝔢 := by
      intro 𝔪 𝔢
      rw [hJ v hv hv0, mul_assoc]
      constructor
      · intro h; rw [h]
      · intro h; exact (mul_left_cancel₀ ha0 h).symm
    calc conv3 (Jf v) f g
        = ∑ 𝔪 ∈ idealDivs (Jf v), ∑ 𝔢 ∈ idealDivs (Jf v),
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          conv3_eq_sum_pairs hJ0 f g
      _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealDivs (Jf v),
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          sum_subset hsub fun 𝔪 _ hnot => sum_eq_zero fun 𝔢 _ =>
            if_neg fun h => hnot ((mem_idealDivs hJ0).mpr ⟨𝔢, h.symm⟩)
      _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
            if 𝔪 * 𝔢 = Jf v then (∑ d ∈ idealDivs 𝔪, f d) * g 𝔢 else 0 :=
          sum_congr rfl fun 𝔪 _ => sum_subset hsub fun 𝔢 _ hnot =>
            if_neg fun h => hnot ((mem_idealDivs hJ0).mpr ⟨𝔪, by rw [← h, mul_comm]⟩)
      _ = _ := sum_congr rfl fun 𝔪 _ => sum_congr rfl fun 𝔢 _ => by
          rw [if_congr (hiff 𝔪 𝔢) rfl rfl]
  have hF : ∀ 𝔪 ∈ idealsNormLe K X, ∀ 𝔢 ∈ idealsNormLe K X,
      ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then eK (ph θ v) else 0 := by
    intro 𝔪 h𝔪 𝔢 h𝔢
    have hm0 := ((mem_idealsNormLe hX0).mp h𝔪).1
    have he0 := ((mem_idealsNormLe hX0).mp h𝔢).1
    rw [← sum_filter, filter_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext v
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hv, hs⟩
      refine ⟨hv, ?_, hs⟩
      intro h0
      rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hs
      exact mul_ne_zero (mul_ne_zero ha hm0) he0 hs.symm
    · rintro ⟨hv, _, hs⟩
      exact ⟨hv, hs⟩
  calc ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (Jf v) f g : ℝ) : ℂ) * eK (ph θ v)
      = ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
            if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then
              ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) * eK (ph θ v) else 0 := by
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨hvl, hv0⟩ := mem_filter.mp hv
        rw [hpt v hvl hv0, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun 𝔪 _ => ?_
        rw [Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun 𝔢 _ => ?_
        split_ifs <;> simp
    _ = ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
          ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            if Ideal.span {pt β v} = a * 𝔪 * 𝔢 then
              ((∑ d ∈ idealDivs 𝔪, f d : ℝ) : ℂ) * ((g 𝔢 : ℝ) : ℂ) * eK (ph θ v) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun 𝔪 _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun 𝔪 h𝔪 => sum_congr rfl fun 𝔢 h𝔢 => ?_
        rw [hF 𝔪 h𝔪 𝔢 h𝔢, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealBlock ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma lin_expand (f : (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) (w : μ → ℤ) :
    f w = ∑ j, w j • f (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_single w]
  simp only [map_sum, map_smul]
theorem exists_bilin_box (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ)) :
    ∃ Cm : ℤ, 0 ≤ Cm ∧ ∀ R₁ R₂ : ℤ, ∀ y ∈ (boxZ R₁ : Finset (κ → ℤ)),
      ∀ w ∈ (boxZ R₂ : Finset (μ → ℤ)), m y w ∈ (boxZ (Cm * R₁ * R₂) : Finset (ι → ℤ)) := by
  refine ⟨∑ k, ∑ j, ∑ i, |m (Pi.single k 1) (Pi.single j 1) i|,
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro R₁ R₂ y hy w hw
  have hy' := mem_boxZ.mp hy
  have hw' := mem_boxZ.mp hw
  rw [mem_boxZ]
  intro i
  have e : m y w i = ∑ k, ∑ j, y k * (w j * m (Pi.single k 1) (Pi.single j 1) i) := by
    rw [bilin_expand m y w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [lin_expand (m (Pi.single k 1)) w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [e]
  calc |∑ k, ∑ j, y k * (w j * m (Pi.single k 1) (Pi.single j 1) i)|
      ≤ ∑ k, ∑ j, |y k * (w j * m (Pi.single k 1) (Pi.single j 1) i)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k, ∑ j, R₁ * R₂ * ∑ i', |m (Pi.single k 1) (Pi.single j 1) i'| :=
        sum_le_sum fun k _ => sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul, ← mul_assoc]
          have h1 := hy' k
          have h2 := hw' j
          have h3 : |m (Pi.single k 1) (Pi.single j 1) i| ≤
              ∑ i', |m (Pi.single k 1) (Pi.single j 1) i'| :=
            single_le_sum (f := fun i' => |m (Pi.single k 1) (Pi.single j 1) i'|)
              (fun _ _ => abs_nonneg _) (mem_univ i)
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3
            (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))
    _ = (∑ k, ∑ j, ∑ i, |m (Pi.single k 1) (Pi.single j 1) i|) * R₁ * R₂ := by
        simp only [← mul_sum]
        ring
theorem exists_absNorm_pt_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K := by
  refine ⟨max 1 ((∑ i, ‖cvec β i‖) ^ finrank ℚ K), le_max_left _ _, fun R hR v hv => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := canNorm_pt_le β v hRr (fun i => abs_cast_le_of_mem_boxZ hv i)
  rw [absNorm_span_singleton_real]
  calc |((Algebra.norm ℚ ((pt β v : 𝓞 K) : K) : ℚ) : ℝ)|
      ≤ canNorm ((pt β v : 𝓞 K) : K) ^ finrank ℚ K := abs_norm_le_canNorm_pow _
    _ ≤ ((∑ i, ‖cvec β i‖) * R) ^ finrank ℚ K := pow_le_pow_left₀ (canNorm_nonneg _) h1 _
    _ = (∑ i, ‖cvec β i‖) ^ finrank ℚ K * (R : ℝ) ^ finrank ℚ K := mul_pow _ _ _
    _ ≤ max 1 ((∑ i, ‖cvec β i‖) ^ finrank ℚ K) * (R : ℝ) ^ finrank ℚ K :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hRr _)
theorem typeII_block_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₅ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 1 ≤ C₅ ∧ 0 ≤ Cm ∧
      ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ,
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a),
            eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2) *
            ((Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
            ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
              (Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣) := by
  obtain ⟨C₁, hC₁, hgen⟩ := exists_typeII_generator (a := a) hb hc γ δ β m hm
  obtain ⟨C₂, C₃, hC₂, hC₃, hfib⟩ := exists_typeII_fibre (K := K) δ
  obtain ⟨C₅, hC₅, hnorm⟩ := exists_absNorm_pt_le δ
  obtain ⟨Cm, hCm, hbox⟩ := exists_bilin_box m
  refine ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, ?_⟩
  intro P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B S hS θ T hT
  set e : ℝ := (1 : ℝ) / finrank ℚ K with he
  have hn : (1 : ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one (by linarith)]; exact hn
  have hP0 : 0 < P := by linarith
  set pe : ℝ := P ^ e with hpe
  have hpe1 : 1 ≤ pe := Real.one_le_rpow hP he0.le
  have hpe0 : 0 < pe := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁0 : 0 ≤ R₁ := by
    have : (0 : ℝ) ≤ R₁ := le_trans (mul_nonneg (mul_nonneg zero_le_two hC₁0.le) hpe0.le) hR₁le
    exact_mod_cast this
  have hR₂1 : 1 ≤ R₂ := by
    have hpos : (0 : ℝ) < R₂ := lt_of_lt_of_le (div_pos (mul_pos hC₁0 (by linarith)) hpe0) hR₂le
    have : (0 : ℤ) < R₂ := by exact_mod_cast hpos
    omega
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ y : κ → ℤ, 𝔪 ∈ M →
      (Ideal.span {pt γ y} = 𝔪 * b ∧
        (∀ k, |(y k : ℝ)| ≤ C₁ * (Ideal.absNorm 𝔪 : ℝ) ^ e) ∧
        ∀ R : ℤ, 0 ≤ R → ∀ z : μ → ℤ, m y z ∈ (boxZ R : Finset (ι → ℤ)) →
          ∀ j, |(z j : ℝ)| ≤ C₁ * R / (Ideal.absNorm 𝔪 : ℝ) ^ e) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨y, hy⟩ := hgen 𝔪 (hM 𝔪 h𝔪).1 (hM 𝔪 h𝔪).2.2.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h h𝔪⟩
  choose G hG using hex
  have hNe : ∀ 𝔪 ∈ M, pe ≤ (Ideal.absNorm 𝔪 : ℝ) ^ e ∧ (Ideal.absNorm 𝔪 : ℝ) ^ e ≤ 2 * pe := by
    intro 𝔪 h𝔪
    obtain ⟨_, h1, h2, _⟩ := hM 𝔪 h𝔪
    refine ⟨Real.rpow_le_rpow hP0.le h1 he0.le, ?_⟩
    calc (Ideal.absNorm 𝔪 : ℝ) ^ e ≤ (2 * P) ^ e :=
          Real.rpow_le_rpow (by positivity) h2 he0.le
      _ = (2 : ℝ) ^ e * pe := Real.mul_rpow (by norm_num) hP0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * pe :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le one_le_two he1) hpe0.le
      _ = 2 * pe := by rw [Real.rpow_one]
  have hGbox : ∀ 𝔪 ∈ M, G 𝔪 ∈ (boxZ R₁ : Finset (κ → ℤ)) := by
    intro 𝔪 h𝔪
    rw [mem_boxZ]
    intro k
    have h1 := (hG 𝔪 h𝔪).2.1 k
    have h2 := (hNe 𝔪 h𝔪).2
    have h3 : |((G 𝔪 k : ℤ) : ℝ)| ≤ (R₁ : ℝ) := by
      calc |((G 𝔪 k : ℤ) : ℝ)| ≤ C₁ * (Ideal.absNorm 𝔪 : ℝ) ^ e := h1
        _ ≤ C₁ * (2 * pe) := mul_le_mul_of_nonneg_left h2 hC₁0.le
        _ = 2 * C₁ * pe := by ring
        _ ≤ R₁ := hR₁le
    exact_mod_cast h3
  have hzbox : ∀ 𝔪 ∈ M, ∀ z : μ → ℤ, m (G 𝔪) z ∈ (boxZ R : Finset (ι → ℤ)) →
      z ∈ (boxZ R₂ : Finset (μ → ℤ)) := by
    intro 𝔪 h𝔪 z hz
    rw [mem_boxZ]
    intro j
    have h1 := (hG 𝔪 h𝔪).2.2 R (by omega) z hz j
    have h2 := (hNe 𝔪 h𝔪).1
    have h3 : |((z j : ℤ) : ℝ)| ≤ (R₂ : ℝ) := by
      calc |((z j : ℤ) : ℝ)| ≤ C₁ * R / (Ideal.absNorm 𝔪 : ℝ) ^ e := h1
        _ ≤ C₁ * R / pe := div_le_div_of_nonneg_left (mul_nonneg hC₁0.le (by linarith)) hpe0 h2
        _ ≤ R₂ := hR₂le
    exact_mod_cast h3
  have hW : ∀ 𝔢 ∈ E,
      (((boxZ R₂).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔢).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C₂ * Real.log (C₃ * R₂) + 1) ^ NumberField.Units.rank K :=
    fun 𝔢 h𝔢 => hfib R₂ hR₂1 (c * 𝔢) (mul_ne_zero hc (hE 𝔢 h𝔢))
  have h2R₂ : 1 ≤ 2 * R₂ := by omega
  have h2R₂0 : 0 ≤ 2 * R₂ := by omega
  have h2R₂r : (0 : ℝ) ≤ ((2 * R₂ : ℤ) : ℝ) := by exact_mod_cast h2R₂0
  set Y : ℝ := C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K with hY
  have hY0 : 0 ≤ Y := mul_nonneg (by linarith) (pow_nonneg h2R₂r _)
  have hF0 : ∀ 𝔣 ∈ idealsNormLe K Y, 𝔣 ≠ ⊥ := fun 𝔣 h => ((mem_idealsNormLe hY0).mp h).1
  have hF : ∀ w ∈ (boxZ (2 * R₂) : Finset (μ → ℤ)), pt δ w ≠ 0 →
      ∀ 𝔣 : Ideal (𝓞 K), Ideal.span {pt δ w} = c * 𝔣 → 𝔣 ∈ idealsNormLe K Y := by
    intro w hw hw0 𝔣 h𝔣
    have hcf : c * 𝔣 ≠ ⊥ := by
      rw [← h𝔣, Ne, Ideal.span_singleton_eq_bot]; exact hw0
    have h𝔣0 : 𝔣 ≠ ⊥ := right_ne_zero_of_mul (show c * 𝔣 ≠ 0 from hcf)
    rw [mem_idealsNormLe hY0]
    refine ⟨h𝔣0, ?_⟩
    calc (Ideal.absNorm 𝔣 : ℝ) ≤ Ideal.absNorm (c * 𝔣) :=
          absNorm_le_of_dvd hcf (Dvd.intro_left c rfl)
      _ = Ideal.absNorm (Ideal.span {pt δ w}) := by rw [h𝔣]
      _ ≤ Y := hnorm (2 * R₂) h2R₂0 w hw
  have hW₂ : ∀ 𝔣 ∈ idealsNormLe K Y,
      (((boxZ (2 * R₂)).filter fun z : μ → ℤ => Ideal.span {pt δ z} = c * 𝔣).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K :=
    fun 𝔣 h => hfib (2 * R₂) h2R₂ (c * 𝔣) (mul_ne_zero hc (hF0 𝔣 h))
  exact typeII_ideal_sq_le_typeI hg0 hbc hb hc γ δ β m hm M E (fun 𝔪 h𝔪 => (hM 𝔪 h𝔪).1) G
    (fun 𝔪 h𝔪 => (hG 𝔪 h𝔪).1) A B hS R R₁ R₂ hR₁0 hGbox hzbox _ hW θ (Cm * R₁ * (2 * R₂))
    (fun y hy w hw => hbox R₁ (2 * R₂) y hy w hw) T hT (idealsNormLe K Y) hF0 hF _ hW₂
theorem typeII_block_tau_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₄ C₅ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 < C₄ ∧ 1 ≤ C₅ ∧ 0 ≤ Cm ∧
      ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a),
            eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3) *
            ((Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2) *
            ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
              (Nat.card (NumberField.Units.torsion K) *
                (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣) := by
  obtain ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, h⟩ :=
    typeII_block_sq_le hg0 hbc hb hc γ δ β m hm
  obtain ⟨C₄, hC₄, hmom⟩ := exists_sum_tauK_sq_le K
  refine ⟨C₁, C₂, C₃, C₄, C₅, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hCm, ?_⟩
  intro P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B hA S hS θ T hT
  refine (h P hP R hR R₁ R₂ hR₁le hR₂le M hM E hE A B S hS θ T hT).trans ?_
  have hP0 : 0 < P := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hpe0 : 0 < P ^ ((1 : ℝ) / finrank ℚ K) := Real.rpow_pos_of_pos hP0 _
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR₁r : (0 : ℝ) ≤ R₁ :=
    le_trans (mul_nonneg (mul_nonneg zero_le_two hC₁0.le) hpe0.le) hR₁le
  have hR₂pos : (0 : ℝ) < R₂ :=
    lt_of_lt_of_le (div_pos (mul_pos hC₁0 (by linarith)) hpe0) hR₂le
  have hR₂1 : (1 : ℝ) ≤ R₂ := by
    have : (0 : ℤ) < R₂ := by exact_mod_cast hR₂pos
    have h1 : (1 : ℤ) ≤ R₂ := by omega
    exact_mod_cast h1
  have h2R₂1 : (1 : ℝ) ≤ ((2 * R₂ : ℤ) : ℝ) := by push_cast; linarith
  have h2P : (1 : ℝ) ≤ 2 * P := by linarith
  have hMsub : M ⊆ idealsNormLe K (2 * P) := by
    intro 𝔪 h𝔪
    rw [mem_idealsNormLe (by linarith)]
    exact ⟨(hM 𝔪 h𝔪).1, (hM 𝔪 h𝔪).2.2.1⟩
  have hAnn : 0 ≤ ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hAm : ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3 := by
    calc ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ ∑ 𝔪 ∈ M, tauK 𝔪 ^ 2 :=
          sum_le_sum fun 𝔪 h𝔪 => pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2
      _ ≤ ∑ 𝔪 ∈ idealsNormLe K (2 * P), tauK 𝔪 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)
      _ ≤ C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3 := hmom (2 * P) h2P
  have hlog : ∀ x : ℝ, 1 ≤ x → 0 ≤ (Nat.card (NumberField.Units.torsion K) : ℝ) *
      (2 * C₂ * Real.log (C₃ * x) + 1) ^ NumberField.Units.rank K := by
    intro x hx
    have hl : 0 ≤ Real.log (C₃ * x) := Real.log_nonneg (by nlinarith)
    exact mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (by have := mul_nonneg hC₂ hl; linarith) _)
  have hBnn : 0 ≤ ∑ 𝔢 ∈ E, ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hTnn : 0 ≤ ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 := by
    have hY0 : 0 ≤ C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    exact sum_nonneg fun 𝔣 h𝔣 =>
      (norm_nonneg _).trans (hT 𝔣 ((mem_idealsNormLe hY0).mp h𝔣).1 ∅ convex_empty)
  have hFnn : 0 ≤ (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
      (Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K) *
      ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 :=
    add_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (hlog _ h2R₂1) hTnn)
  have hWB := mul_nonneg (hlog _ hR₂1) hBnn
  exact mul_le_mul (mul_le_mul hAm le_rfl hWB (hAnn.trans hAm)) le_rfl hFnn
    (mul_nonneg (hAnn.trans hAm) hWB)
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealLam ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma exists_span_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    ∃ J : Ideal (𝓞 K), Ideal.span {pt β v} = a * J :=
  Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem a).mpr (pt_mem β v))
noncomputable def quoI {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) : Ideal (𝓞 K) :=
  (exists_span_pt_eq β v).choose
lemma span_pt_eq {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (v : ι → ℤ) :
    Ideal.span {pt β v} = a * quoI β v :=
  (exists_span_pt_eq β v).choose_spec
lemma lam_eq_of_span {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ)
    {J : Ideal (𝓞 K)} (h : Ideal.span {pt β v} = a * J) : lam β v = vonMangoldtK J := by
  have hex : ∃ J : Ideal (𝓞 K), Ideal.span {pt β v} = a * J := ⟨J, h⟩
  unfold lam vonMangoldtA
  rw [dif_pos hex]
  congr 1
  exact mul_left_cancel₀ (show a ≠ 0 from ha) (hex.choose_spec.symm.trans h)
lemma lam_eq {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) :
    lam β v = vonMangoldtK (quoI β v) :=
  lam_eq_of_span ha β v (span_pt_eq β v)
lemma vonMangoldtK_bot' : vonMangoldtK (⊥ : Ideal (𝓞 K)) = 0 := by
  unfold vonMangoldtK
  rw [dif_neg]
  rintro ⟨p, _, hp0, m, hm, hpm⟩
  have : p ^ m ≠ ⊥ := pow_ne_zero _ hp0
  exact this hpm.symm
lemma lam_of_pt_eq_zero {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {v : ι → ℤ}
    (h : pt β v = 0) : lam β v = 0 := by
  have hs : Ideal.span {pt β v} = a * ⊥ := by
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot]
  rw [lam_eq_of_span ha β v hs, vonMangoldtK_bot']
lemma quoI_ne_bot {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {v : ι → ℤ} (h : pt β v ≠ 0) :
    quoI β v ≠ ⊥ := by
  intro h0
  have h1 := span_pt_eq β v
  rw [h0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
  exact h h1
noncomputable def vaughanRest (U V : ℝ) (c : Ideal (𝓞 K)) : ℝ :=
  truncLe V vonMangoldtK c
    + ∑ d ∈ idealDivs c, truncLe U mobiusK d *
        (Real.log (Ideal.absNorm c) - Real.log (Ideal.absNorm d))
    - conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK)
theorem lam_sum_vaughan {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ (S : Set (ι → ℝ)) (U V X : ℝ),
      C * (R : ℝ) ^ finrank ℚ K ≤ X → ∀ θ : ι → ℝ,
      ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            ((vaughanRest U V (quoI β v) : ℝ) : ℂ) * eK (ph θ v)
          + ∑ 𝔪 ∈ idealsNormLe K X, ∑ 𝔢 ∈ idealsNormLe K X,
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v) := by
  obtain ⟨C, hC, hnorm⟩ := exists_absNorm_pt_le β
  refine ⟨C, hC, fun R hR S U V X hXle θ => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hX0 : 0 ≤ X := (mul_nonneg (by linarith) (pow_nonneg hRr _)).trans hXle
  have hJ : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → Ideal.span {pt β v} = a * quoI β v :=
    fun v _ _ => span_pt_eq β v
  have hX : ∀ v ∈ latticeIn S R, pt β v ≠ 0 → (Ideal.absNorm (quoI β v) : ℝ) ≤ X := by
    intro v hv hv0
    have hs : Ideal.span {pt β v} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hv0
    calc (Ideal.absNorm (quoI β v) : ℝ) ≤ Ideal.absNorm (Ideal.span {pt β v}) :=
          absNorm_le_of_dvd hs ⟨a, by rw [span_pt_eq β v, mul_comm]⟩
      _ ≤ C * (R : ℝ) ^ finrank ℚ K :=
          hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hv).1)
      _ ≤ X := hXle
  have hsw := typeII_vaughan_swap ha β S R (quoI β) hJ hX0 hX (truncGt U mobiusK)
    (truncGt V vonMangoldtK) θ
  have h0 : ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0), (lam β v : ℂ) * eK (ph θ v) := by
    symm
    refine sum_filter_of_ne fun v _ hne h0 => hne ?_
    rw [lam_of_pt_eq_zero ha β h0]; simp
  rw [← hsw, ← sum_add_distrib, h0]
  refine sum_congr rfl fun v hv => ?_
  have hv0 := (mem_filter.mp hv).2
  have hl : lam β v = vaughanRest U V (quoI β v) +
      conv3 (quoI β v) (truncGt U mobiusK) (truncGt V vonMangoldtK) := by
    rw [lam_eq ha]
    unfold vaughanRest
    exact vaughan_identity_ideal (quoI β v) (quoI_ne_bot β hv0) U V
  rw [hl, Complex.ofReal_add, add_mul]
lemma typeII_coeff_A_le (U : ℝ) {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) :
    ‖((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ)‖ ≤ tauK 𝔪 := by
  exact norm_divisorSum_truncGt_mobiusK_le U 𝔪
lemma typeII_coeff_A_eq_zero {U : ℝ} {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥)
    (h : (Ideal.absNorm 𝔪 : ℝ) ≤ U) :
    ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) = 0 := by
  rw [divisorSum_truncGt_eq_zero h𝔪 h, Complex.ofReal_zero]
lemma typeII_coeff_B_eq_zero {V : ℝ} {𝔢 : Ideal (𝓞 K)} (h : (Ideal.absNorm 𝔢 : ℝ) ≤ V) :
    truncGt V vonMangoldtK 𝔢 = 0 := by
  unfold truncGt
  rw [if_neg (not_lt.mpr h)]
lemma typeII_coeff_B_nonneg (V : ℝ) (𝔢 : Ideal (𝓞 K)) : 0 ≤ truncGt V vonMangoldtK 𝔢 := by
  unfold truncGt
  split_ifs
  · exact vonMangoldtK_nonneg 𝔢
  · exact le_rfl
lemma typeII_coeff_B_le (V : ℝ) (𝔢 : Ideal (𝓞 K)) :
    truncGt V vonMangoldtK 𝔢 ≤ vonMangoldtK 𝔢 := by
  unfold truncGt
  split_ifs
  · exact le_rfl
  · exact vonMangoldtK_nonneg 𝔢
theorem lam_sum_vaughan_restricted {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℤ, 0 ≤ R → ∀ (S : Set (ι → ℝ)) (U V X : ℝ),
      C * (R : ℝ) ^ finrank ℚ K ≤ X → ∀ θ : ι → ℝ,
      ∑ v ∈ latticeIn S R, (lam β v : ℂ) * eK (ph θ v) =
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
            ((vaughanRest U V (quoI β v) : ℝ) : ℂ) * eK (ph θ v)
          + ∑ 𝔪 ∈ (idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)),
              ∑ 𝔢 ∈ (idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)),
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v) := by
  obtain ⟨C, hC, h⟩ := lam_sum_vaughan ha β
  refine ⟨C, hC, fun R hR S U V X hXle θ => ?_⟩
  have hRr : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hX0 : 0 ≤ X := (mul_nonneg (by linarith) (pow_nonneg hRr _)).trans hXle
  rw [h R hR S U V X hXle θ]
  congr 1
  symm
  rw [sum_filter]
  refine sum_congr rfl fun 𝔪 h𝔪 => ?_
  have h𝔪0 := ((mem_idealsNormLe hX0).mp h𝔪).1
  split_ifs with hU
  · rw [sum_filter]
    refine sum_congr rfl fun 𝔢 _ => ?_
    split_ifs with hV
    · rfl
    · rw [typeII_coeff_B_eq_zero (not_lt.mp hV), Complex.ofReal_zero, mul_zero, zero_mul]
  · symm
    refine sum_eq_zero fun 𝔢 _ => ?_
    rw [typeII_coeff_A_eq_zero h𝔪0 (not_lt.mp hU), zero_mul, zero_mul]
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealFinal ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open Classical in
def TypeIIFinal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B c C N₀ : ℝ, 0 < B ∧ 0 < c ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ U V : ℝ, Real.log N ^ c ≤ U → Real.log N ^ c ≤ V →
      ∀ (X : ℝ) (S : Set (ι → ℝ)), Convex ℝ S →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
        ‖∑ 𝔪 ∈ (idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)),
            ∑ 𝔢 ∈ (idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)),
              ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ) *
                ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ) *
              ∑ v ∈ (latticeIn S ⌊N⌋).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
                eK (ph θ v)‖ ≤
          C * N ^ Fintype.card ι * Real.log N ^ (-A)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem card_le_of_separated (θ : ι → ℝ) {E s : ℝ} (hs : 0 < s) (hE : 0 ≤ E)
    (X : Finset (ι → ℝ)) (hX : ∀ x ∈ X, ∀ i, |x i - θ i| ≤ E)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i, s ≤ |x i - y i|) :
    (X.card : ℝ) ≤ (2 * E / s + 1) ^ Fintype.card ι := by
  set L : ℤ := ⌊2 * E / s⌋ with hL
  have hL0 : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  have hL0r : (0 : ℝ) ≤ L := by exact_mod_cast hL0
  set f : (ι → ℝ) → (ι → ℤ) := fun x i => ⌊(x i - θ i + E) / s⌋ with hf
  have hmaps : ∀ x ∈ X, f x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (0 : ℤ) L) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := abs_le.mp (hX x hx i)
    rw [Finset.mem_Icc]
    refine ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hs.le), Int.floor_le_floor ?_⟩
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hinj : Set.InjOn f X := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    have h1 : ⌊(x i - θ i + E) / s⌋ = ⌊(y i - θ i + E) / s⌋ := congrFun hxy i
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    have h3 : (x i - θ i + E) / s - (y i - θ i + E) / s = (x i - y i) / s := by ring
    rw [h3, abs_div, abs_of_pos hs, div_lt_one hs] at h2
    linarith
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hcard
  have h4 : ((L + 1 - 0).toNat : ℝ) = (L : ℝ) + 1 := by
    have : ((L + 1 - 0).toNat : ℤ) = L + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  calc (X.card : ℝ) ≤ (((L + 1 - 0).toNat ^ Fintype.card ι : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ((L : ℝ) + 1) ^ Fintype.card ι := by rw [Nat.cast_pow, h4]
    _ ≤ (2 * E / s + 1) ^ Fintype.card ι :=
        pow_le_pow_left₀ (by linarith) (by have := Int.floor_le (2 * E / s); linarith) _
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorTypeIWideMain ===
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors
open Classical in
def TypeICountHalf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ (N * Real.log N ^ (-B)) ^ Fintype.card ι →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)
section Aux
variable {K : Type*} [Field K] [NumberField K]
lemma xd_pow {a d : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hd : d ≠ ⊥) (κ F : ℝ) :
    (κ * F * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
      (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))) ^ finrank ℚ K =
      κ ^ finrank ℚ K * F ^ finrank ℚ K / Ideal.absNorm d := by
  have hn : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd
  rw [mul_pow, div_pow, one_div, Real.rpow_inv_natCast_pow hNa.le hn,
    Real.rpow_inv_natCast_pow (by positivity) hn, map_mul, Nat.cast_mul, mul_pow]
  field_simp
lemma two_ceil_add_one_le {x : ℝ} (hx : 1 ≤ x) : 2 * (⌈x⌉ : ℝ) + 1 ≤ 5 * x := by
  have := Int.ceil_lt_add_one x
  linarith
lemma le_two_ceil_add_one {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 * (⌈x⌉ : ℝ) + 1 := by
  have := Int.le_ceil x
  have h0 : (0 : ℝ) ≤ ⌈x⌉ := by exact_mod_cast Int.ceil_nonneg hx
  linarith
open Classical in
lemma abs_le_floor_of_mem_boxPts {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℝ}
    {S : Set (ι → ℝ)} {v : ι → ℤ} (hv : v ∈ boxPts N S 1 0) (i : ι) : |v i| ≤ ⌊N⌋ := by
  unfold boxPts at hv
  rw [mem_filter, Fintype.mem_piFinset] at hv
  have := hv.1 i
  rw [Finset.mem_Icc] at this
  exact abs_le.mpr this
noncomputable def colonIdeal (J : Submodule (𝓞 K) K) (ζ : K) : Ideal (𝓞 K) :=
  J.comap (LinearMap.toSpanSingleton (𝓞 K) K ζ)
lemma mem_colonIdeal {J : Submodule (𝓞 K) K} {ζ : K} {x : 𝓞 K} :
    x ∈ colonIdeal J ζ ↔ (x : K) * ζ ∈ J := by
  unfold colonIdeal
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def]
end Aux
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
section Aux2
variable {K : Type*} [Field K] [NumberField K]
lemma mem_idealsNormLe' {U : ℝ} {d : Ideal (𝓞 K)} (hd : d ∈ idealsNormLe K U) :
    d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ∧ 1 ≤ U := by
  unfold idealsNormLe at hd
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hd
  have h1 : 1 ≤ Ideal.absNorm d := by
    rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hd.2
  have hU1 : 1 ≤ ⌊U⌋₊ := h1.trans hd.1
  have hU : 1 ≤ U := by
    have := Nat.floor_pos.mp hU1
    exact this
  exact ⟨hd.2, (Nat.le_floor_iff (by linarith)).mp hd.1, hU⟩
lemma mul_rpow_neg_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (A : ℝ) :
    ℓ * ℓ ^ (-(A + 1)) = ℓ ^ (-A) := by
  rw [show ℓ ^ (-A) = ℓ ^ ((1 : ℝ) + -(A + 1)) by congr 1; ring, Real.rpow_add hℓ, Real.rpow_one]
end Aux2
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors
open Classical in
def TypeICountWide : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∀ c : ℝ, 0 ≤ c →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ N ^ Fintype.card ι * Real.log N ^ c →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)
section Wide
variable {K : Type*} [Field K] [NumberField K]
theorem approx_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x0 : ι → ℚ) :
    ∃ q : Ideal (𝓞 K),
      (∀ d : Ideal (𝓞 K), d ≠ ⊥ →
        (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x0 i * (v i : ℚ) = z) → d ≤ q) ∧
      ∀ i, ∃ r : ℤ, (r : ℚ) = (Ideal.absNorm q : ℚ) * x0 i := by
  set ζ := (tvecEquiv β ha).symm x0
  set J : Submodule (𝓞 K) K := (FractionalIdeal.dual ℤ ℚ (a : (FractionalIdeal (𝓞 K)⁰ K)) : Submodule (𝓞 K) K)
  set q := colonIdeal J ζ
  have ha0 : (a : (FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  refine ⟨q, ?_, ?_⟩
  · intro d hd0 hxint y hy
    have hζ := mem_dual_of_dot_int β ha hd0 x0 hxint
    rw [mem_colonIdeal]
    show (y : K) * ζ ∈ FractionalIdeal.dual ℤ ℚ (a : (FractionalIdeal (𝓞 K)⁰ K))
    rw [mem_dual_iff ha0]
    intro w hw
    obtain ⟨w', hw', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    have hda0 : ((d * a : Ideal (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd0 ha)
    have := (mem_dual_iff hda0 ζ).mp hζ (algebraMap (𝓞 K) K (y * w'))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y * w', Ideal.mul_mem_mul hy hw', rfl⟩)
    convert this using 2
    rw [map_mul]
    show (y : K) * ζ * (w' : K) = ζ * ((y : K) * (w' : K))
    ring
  · have hNq : ((Ideal.absNorm q : ℕ) : 𝓞 K) ∈ q := Ideal.absNorm_mem q
    rw [mem_colonIdeal] at hNq
    intro i
    have h1 := (mem_dual_iff ha0 _).mp hNq (algebraMap (𝓞 K) K ((β i : a) : 𝓞 K))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨_, (β i).2, rfl⟩)
    obtain ⟨r, hr⟩ := h1
    refine ⟨r, ?_⟩
    rw [eq_intCast] at hr
    rw [hr]
    have hx := congrFun (tvec_tvecEquiv_symm β ha x0) i
    rw [tvec_apply] at hx
    rw [← hx]
    have : (((Ideal.absNorm q : ℕ) : 𝓞 K) : K) * ζ * algebraMap (𝓞 K) K ((β i : a) : 𝓞 K) =
        (Ideal.absNorm q : ℚ) • (ζ * (((β i : a) : 𝓞 K) : K)) := by
      rw [Algebra.smul_def]; push_cast; ring
    rw [this, map_smul, smul_eq_mul]
theorem bad_harmonic_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) {U : ℝ} (hU : 0 ≤ U) (θ : ι → ℝ) {E s Q : ℝ}
    (hE : 0 ≤ E) (hs : 0 < s) (hQ : 0 < Q) (Bd : Finset (Ideal (𝓞 K)))
    (hBd : Bd ⊆ idealsNormLe K U)
    (happrox : ∀ d ∈ Bd, ∃ x : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E)
    (hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K <
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) * (U * U * Ideal.absNorm a)))⁻¹)
    (hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      Q ≤ Ideal.absNorm q) :
    ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹ ≤ (2 * E / s + 1) ^ Fintype.card ι *
      (Q⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹) := by
  classical
  have hI : ∀ d ∈ Bd, d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U := fun d hd =>
    ⟨(mem_idealsNormLe' (hBd hd)).1, (mem_idealsNormLe' (hBd hd)).2.1⟩
  have happ' : ∀ d : Ideal (𝓞 K), ∃ x : ι → ℚ, d ∈ Bd →
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E := by
    intro d
    by_cases h : d ∈ Bd
    · obtain ⟨x, hx⟩ := happrox d h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xa hxa using happ'
  let g : Ideal (𝓞 K) → ι → ℝ := fun d i => (xa d i : ℝ)
  have hginj : ∀ d d', g d = g d' → xa d = xa d' := by
    intro d d' h
    funext i
    have h2 : (xa d i : ℝ) = (xa d' i : ℝ) := congrFun h i
    exact_mod_cast h2
  have hc : ∀ i, 0 ≤ tvecConst β ha i := fun i => canNorm_nonneg _
  set H : ℝ := ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hcard : (((Bd.image g).card : ℕ) : ℝ) ≤ (2 * E / s + 1) ^ Fintype.card ι := by
    refine TypeII.card_le_of_separated θ hs hE (Bd.image g) ?_ ?_
    · intro x hx i
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rw [abs_sub_comm]
      exact (hxa d hd).2 i
    · intro x hx y hy hne
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hy
      by_contra hno
      push_neg at hno
      have hne' : xa d ≠ xa d' := by
        intro h
        apply hne
        funext i
        show (xa d i : ℝ) = (xa d' i : ℝ)
        rw [h]
      have hsp := vec_spacing β ha (hI d hd).1 (hI d' hd').1 (xa d) (xa d') (hxa d hd).1
        (hxa d' hd').1 hne'
      have hle : (∑ i, |((xa d i - xa d' i : ℚ) : ℝ)| * tvecConst β ha i) ≤
          ∑ i, s * tvecConst β ha i := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
        push_cast
        exact (hno i).le
      have hpow := pow_le_pow_left₀ (sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (hc i)) hle (finrank ℚ K)
      have hNd := (hI d hd).2
      have hNd0 := (hI d' hd').2
      have hpd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos (hI d hd).1
      have hpd0 : (0 : ℝ) < Ideal.absNorm d' := by exact_mod_cast absNorm_pos (hI d' hd').1
      have hpa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
      have hmono : (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) *
          (U * U * Ideal.absNorm a)))⁻¹ ≤
          (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d * Ideal.absNorm d' *
            Ideal.absNorm a) : ℕ) : ℝ))⁻¹ := by
        push_cast
        rcases (Nat.cast_nonneg (Ideal.absNorm (differentIdeal ℤ (𝓞 K))) :
          (0 : ℝ) ≤ _).eq_or_lt with hD | hD
        · rw [← hD]; simp
        apply inv_anti₀ (by positivity)
        gcongr
      linarith
  have hfib : ∀ y ∈ Bd.image g,
      ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ ≤ Q⁻¹ * H := by
    intro y hy
    obtain ⟨d0, hd0, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, hr⟩ := approx_denominator ha β (xa d0)
    have hle : ∀ d ∈ Bd, g d = g d0 → d ≤ q := by
      intro d hd h
      refine hq d (hI d hd).1 ?_
      rw [← hginj d d0 h]
      exact (hxa d hd).1
    have hq0 : q ≠ ⊥ := by
      intro h
      have := hle d0 hd0 rfl
      rw [h, le_bot_iff] at this
      exact (hI d0 hd0).1 this
    choose r hr using hr
    have hq' : (0 : ℝ) < Ideal.absNorm q := by exact_mod_cast absNorm_pos hq0
    have hQq : Q ≤ Ideal.absNorm q := by
      refine hQle q hq0 ⟨r, fun i => ?_⟩
      have : (r i : ℝ) / Ideal.absNorm q = (xa d0 i : ℝ) := by
        rw [div_eq_iff hq'.ne']
        have := congrArg (fun t : ℚ => (t : ℝ)) (hr i)
        push_cast at this
        rw [this]; ring
      rw [this]
      exact (hxa d0 hd0).2 i
    calc ∑ d ∈ Bd.filter (fun d => g d = g d0), ((Ideal.absNorm d : ℝ))⁻¹
        ≤ ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rw [mem_filter] at hd ⊢
            exact ⟨hBd hd.1, hle d hd.1 hd.2⟩
          · intro d _ _
            positivity
      _ ≤ ((Ideal.absNorm q : ℝ))⁻¹ * H := sum_multiples_le hq0 hU
      _ ≤ Q⁻¹ * H := mul_le_mul_of_nonneg_right (inv_anti₀ hQ hQq) hH0
  have hQH : 0 ≤ Q⁻¹ * H := mul_nonneg (inv_pos.mpr hQ).le hH0
  calc ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹
      = ∑ y ∈ Bd.image g, ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ :=
        (sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem g hd) _).symm
    _ ≤ ∑ _y ∈ Bd.image g, Q⁻¹ * H := sum_le_sum hfib
    _ = ((Bd.image g).card : ℝ) * (Q⁻¹ * H) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * E / s + 1) ^ Fintype.card ι * (Q⁻¹ * H) :=
        mul_le_mul_of_nonneg_right hcard hQH
lemma log_pow_le_mul (k : ℕ) (hk : 0 < k) {N : ℝ} (hN : 0 < N) (hl : 0 ≤ Real.log N) :
    Real.log N ^ k ≤ (k : ℝ) ^ k * N := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * (Real.log N / k) = Real.log N := by field_simp
  have h1 : Real.log N / k ≤ Real.exp (Real.log N / k) := by
    linarith [Real.add_one_le_exp (Real.log N / k)]
  have h2 : (Real.log N / k) ^ k ≤ Real.exp (Real.log N / k) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul, e, Real.exp_log hN] at h2
  calc Real.log N ^ k = (k : ℝ) ^ k * (Real.log N / k) ^ k := by rw [← mul_pow, e]
    _ ≤ (k : ℝ) ^ k * N := by gcongr
end Wide
end ManinKP.Kai
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset
open Classical in
private lemma typeICountWide_finish
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (CH κ A G B C1 C2 Cfin N U ℓ L' F M E s : ℝ) (n m : ℕ)
    (hκ0 : 0 ≤ κ) (hn_def : n = Fintype.card ι) (hnR : (1 : ℝ) ≤ n)
    (hCH : 0 ≤ CH) (hharm : ∀ U : ℝ, 1 ≤ U → ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (1 + Real.log U))
    (hG : G = A + 1 + m) (hG1 : 1 ≤ G) (hB : B = G * n + A + 1)
    (hC11 : 1 ≤ C1) (hC1pos : 0 < C1) (hC2 : C2 = (5 * n * C1) ^ n)
    (hCfin : Cfin = (5 * κ) ^ n * (CH * (2 + n)) * (C2 + 1))
    (hNpos : 0 < N) (hℓ : ℓ = Real.log N) (hℓ1 : 1 ≤ ℓ) (hℓpos : 0 < ℓ)
    (hL' : L' = ℓ ^ (A + 1)) (hL'pos : 0 < L') (hFlo : N / 2 ≤ F) (hFpos : 0 < F)
    (hℓmN : 4 * ℓ ^ m ≤ N)
    (I : Finset (Ideal (𝓞 K))) (hI_def : I = idealsNormLe K U)
    (hU1 : 1 ≤ U) (hUN : U ^ 2 ≤ N ^ n * ℓ ^ m)
    (hM : M = (5 * κ) ^ n * N ^ n)
    {R : Ideal (𝓞 K) → ℤ}
    (hTbound : ∀ d ∈ I, (2 * (R d : ℝ) + 1) ^ n ≤ M / Ideal.absNorm d)
    (P : Ideal (𝓞 K) → Prop) (T : Ideal (𝓞 K) → ℝ)
    (hTdef : T = fun d => if P d then (2 * (R d : ℝ) + 1) ^ n else (2 * (R d : ℝ) + 1) ^ n / L')
    (hE : E = n * L' / F) (hE0 : 0 ≤ E) (hs_def : s = 1 / (N * ℓ ^ m * C1)) (hspos : 0 < s)
    (hQpos : 0 < ℓ ^ B)
    (hbad : ∑ d ∈ I.filter P, ((Ideal.absNorm d : ℝ))⁻¹ ≤
      (2 * E / s + 1) ^ Fintype.card ι * ((ℓ ^ B)⁻¹ * ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹)) :
    ∑ d ∈ I, T d ≤ Cfin * N ^ n * Real.log N ^ (-A) := by
  have hLG : L' * ℓ ^ m = ℓ ^ G := by
    rw [hL', hG, Real.rpow_add hℓpos (A + 1) (m : ℝ), Real.rpow_natCast]
  have hℓG1 : 1 ≤ ℓ ^ G := Real.one_le_rpow hℓ1 (by linarith only [hG1])
  have hcnt : (2 * E / s + 1) ^ n ≤ C2 * ℓ ^ (G * n) := by
    have h1 : 2 * E / s = (2 * n * L' * ℓ ^ m * C1) * (N / F) := by
      rw [hs_def, hE]; field_simp
    have h2 : N / F ≤ 2 := by rw [div_le_iff₀ hFpos]; linarith only [hFlo]
    have h3 : 2 * E / s ≤ 4 * n * C1 * ℓ ^ G := by
      rw [h1]
      calc (2 * n * L' * ℓ ^ m * C1) * (N / F) ≤ (2 * n * L' * ℓ ^ m * C1) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * n * C1 * (L' * ℓ ^ m) := by ring
        _ = 4 * n * C1 * ℓ ^ G := by rw [hLG]
    have h4 : 1 ≤ n * C1 * ℓ ^ G := by
      have : 1 ≤ (n : ℝ) * C1 := by nlinarith only [hnR, hC11]
      nlinarith only [this, hℓG1]
    have h5 : 2 * E / s + 1 ≤ 5 * n * C1 * ℓ ^ G := by linarith only [h3, h4]
    have h6 : 0 ≤ 2 * E / s + 1 := by
      have : 0 ≤ 2 * E / s := by positivity
      linarith only [this]
    calc (2 * E / s + 1) ^ n ≤ (5 * n * C1 * ℓ ^ G) ^ n := pow_le_pow_left₀ h6 h5 n
      _ = C2 * ℓ ^ (G * n) := by
          rw [mul_pow, hC2, Real.rpow_mul_natCast hℓpos.le]
  have hH : ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (2 + n) * ℓ := by
    rw [hI_def]; refine (hharm U hU1).trans ?_
    have hlogU : 2 * Real.log U ≤ (n + 1 : ℕ) * ℓ := by
      have h1 : U ^ 2 ≤ N ^ (n + 1) := by
        calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
          _ ≤ N ^ n * N := by gcongr; linarith only [hℓmN, hNpos]
          _ = N ^ (n + 1) := (pow_succ N n).symm
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow, ← hℓ] at h2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
    have : 1 + Real.log U ≤ (2 + n) * ℓ := by
      push_cast at hlogU
      have h3 : Real.log U ≤ (n + 1) * ℓ := by linarith only [hlogU, hlogU0]
      linarith only [h3, hℓ1, show (2 + (n : ℝ)) * ℓ = ℓ + (n + 1) * ℓ by ring]
    calc CH * (1 + Real.log U) ≤ CH * ((2 + n) * ℓ) := by gcongr
      _ = CH * (2 + n) * ℓ := by ring
  set Hs : ℝ := ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ with hHs
  have hHnn : 0 ≤ Hs := sum_nonneg fun _ _ => by positivity
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hQinv : 0 ≤ (ℓ ^ B)⁻¹ := (inv_pos.mpr hQpos).le
  have hexp1 : ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (-A) := by
    calc ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (1 : ℝ) * ℓ ^ (G * n) * ℓ ^ (-B) := by
          rw [Real.rpow_one, Real.rpow_neg hℓpos.le]
      _ = ℓ ^ ((1 : ℝ) + G * n + -B) := by rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos]
      _ = ℓ ^ (-A) := by congr 1; rw [hB]; ring
  have hexp2 : ℓ * L'⁻¹ = ℓ ^ (-A) := by
    rw [hL', ← Real.rpow_neg hℓpos.le, mul_rpow_neg_succ hℓpos]
  have hterm : ∀ d ∈ I, T d ≤ (if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
      M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by
    intro d hd
    have hnn : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ := by positivity
    have hb := hTbound d hd
    rw [div_eq_mul_inv] at hb
    by_cases hP : P d
    · simp only [hTdef, if_pos hP]
      have : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by positivity
      linarith only [hb, this]
    · simp only [hTdef, if_neg hP]
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hb (inv_pos.mpr hL'pos).le
      linarith only [this]
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  calc ∑ d ∈ I, T d ≤ ∑ d ∈ I, ((if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
        M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹) := sum_le_sum hterm
    _ = M * ∑ d ∈ I.filter P, ((Ideal.absNorm d : ℝ))⁻¹ + M * Hs * L'⁻¹ := by
        rw [sum_add_distrib, ← sum_filter, hHs]
        simp only [mul_sum, sum_mul]
    _ ≤ M * ((2 * E / s + 1) ^ n * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        rw [← hn_def, ← hI_def, ← hHs] at hbad
        gcongr
    _ ≤ M * (C2 * ℓ ^ (G * n) * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        have : 0 ≤ (ℓ ^ B)⁻¹ * Hs := mul_nonneg hQinv hHnn
        gcongr
    _ = M * Hs * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by ring
    _ ≤ M * (CH * (2 + n) * ℓ) * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by
        have h1 : 0 ≤ ℓ ^ (G * n) := (Real.rpow_pos_of_pos hℓpos _).le
        have h2 : 0 ≤ L'⁻¹ := (inv_pos.mpr hL'pos).le
        have h3 : 0 ≤ C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹ := by positivity
        gcongr
    _ = M * (CH * (2 + n)) * (C2 * (ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + ℓ * L'⁻¹) := by ring
    _ = M * (CH * (2 + n)) * (C2 * ℓ ^ (-A) + ℓ ^ (-A)) := by rw [hexp1, hexp2]
    _ = Cfin * N ^ n * Real.log N ^ (-A) := by rw [hM, hCfin, ← hℓ]; ring

open Classical in
private lemma typeICountWide_sum_le
    {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (CK CK' CH κ sc ND NA A G B D C1 K0 C2 Cfin N U ℓ L' F M : ℝ)
    (n m : ℕ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (β : Basis ι ℤ a)
    (hCK : 1 ≤ CK) (hCK'1 : 1 ≤ CK') (hκ0 : 0 ≤ κ) (hsc0 : 0 ≤ sc) (hβ : NormLengthCompatible CK β)
    (hA : 0 ≤ A) (hn_def : n = Fintype.card ι) (hnK : n = finrank ℚ K) (hn0 : n ≠ 0) (hnR : (1 : ℝ) ≤ n)
    (hCH : 0 ≤ CH) (hharm : ∀ U : ℝ, 1 ≤ U → ∑ d ∈ idealsNormLe K U, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (1 + Real.log U))
    (hsc_def : sc = ∑ i, tvecConst β ha i) (hNA : 0 < NA) (hND : 0 < ND)
    (hNA_def : NA = (Ideal.absNorm a : ℝ)) (hND_def : ND = (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ))
    (hG : G = A + 1 + m) (hG1 : 1 ≤ G) (hB : B = G * n + A + 1) (hBA : A + 2 ≤ B)
    (hD : D = ND * NA + 1) (hD1 : 1 ≤ D) (hC1 : C1 = (sc + 1) * D) (hC11 : 1 ≤ C1) (hC1pos : 0 < C1)
    (hK0pos : 0 < K0) (hC2 : C2 = (5 * n * C1) ^ n) (hC2nn : 0 ≤ C2)
    (hCfin : Cfin = (5 * κ) ^ n * (CH * (2 + n)) * (C2 + 1))
    (hNpos : 0 < N) (hℓ : ℓ = Real.log N) (hℓbig : 2 * n + 4 * K0 + 1 ≤ ℓ) (hℓ1 : 1 ≤ ℓ) (hℓpos : 0 < ℓ)
    (hL' : L' = ℓ ^ (A + 1)) (hL'pos : 0 < L') (hFlo : N / 2 ≤ F) (hFpos : 0 < F)
    (hℓm1 : 1 ≤ ℓ ^ m) (hℓmN : 4 * ℓ ^ m ≤ N)
    (I : Finset (Ideal (𝓞 K))) (hI_def : I = idealsNormLe K U)
    (hU1 : 1 ≤ U) (hU0 : 0 ≤ U) (hUN : U ^ 2 ≤ N ^ n * ℓ ^ m)
    (θ : ι → ℝ)
    (hθ : ¬ ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log N ^ B ∧ ∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / q| ≤ Real.log N ^ B / N)
    (ρ x : Ideal (𝓞 K) → ℝ) (R : Ideal (𝓞 K) → ℤ)
    (hρdef : ρ = fun d => (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
      (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))
    (hxdef : x = fun d => CK * CK' * F * ρ d) (hRdef : R = fun d => ⌈x d⌉)
    (hρpos : ∀ d, d ≠ ⊥ → 0 < ρ d) (hx1 : ∀ d ∈ I, 1 ≤ x d)
    (hM : M = (5 * κ) ^ n * N ^ n)
    (hTbound : ∀ d ∈ I, (2 * (R d : ℝ) + 1) ^ n ≤ M / Ideal.absNorm d)
    (P : Ideal (𝓞 K) → Prop)
    (hPdef : P = fun d => ∃ hd : d ≠ ⊥,
      ∃ γ : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (d * a : Ideal (𝓞 K)),
        NormLengthCompatible CK' γ ∧ ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a))
          β γ θ j) * (2 * R d + 1) ≤ L')
    (T : Ideal (𝓞 K) → ℝ)
    (hTdef : T = fun d => if P d then (2 * (R d : ℝ) + 1) ^ n else (2 * (R d : ℝ) + 1) ^ n / L')
    (hcard0 : ∀ d : Ideal (𝓞 K), d ≠ ⊥ → Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = n) :
    ∑ d ∈ I, T d ≤ Cfin * N ^ n * Real.log N ^ (-A) := by
  set E : ℝ := n * L' / F with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have happrox : ∀ d ∈ I.filter P, ∃ x' : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x' i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x' i : ℝ)| ≤ E := by
    intro d hdP
    obtain ⟨hd, hP⟩ := mem_filter.mp hdP
    rw [hPdef] at hP; obtain ⟨hd0, γ, hγ, hsmall⟩ := hP
    have hTpos : 0 < 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by rw [hRdef]; exact_mod_cast Int.ceil_nonneg (by linarith only [hx1 d hd])
      linarith only [this]
    obtain ⟨x', hx'int, hx'⟩ := bad_approx ha hd0 β γ (by linarith only [hCK, hCK'1]) (by linarith only [hCK, hCK'1]) hβ hγ θ
      (L' / (2 * R d + 1)) (fun j => by rw [le_div_iff₀ hTpos]; exact hsmall j)
    refine ⟨x', hx'int, fun i => (hx' i).trans ?_⟩
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hρ := hρpos d hd0
    have hxle : x d ≤ 2 * (R d : ℝ) + 1 := by rw [hRdef]; exact le_two_ceil_add_one (by linarith only [hx1 d hd])
    have hxdpos : 0 < x d := by linarith only [hx1 d hd]
    rw [hcard0 d hd0]
    have hκρ : 0 < CK * CK' * ρ d := by positivity
    have hρ_eq : ρ d = (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) / (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K) := by rw [hρdef]
    rw [← hρ_eq]
    calc (n : ℝ) * (CK * CK' * (Ideal.absNorm d : ℝ) * ρ d) * (L' / (2 * R d + 1)) /
          Ideal.absNorm d
        = n * (CK * CK' * ρ d) * (L' / (2 * R d + 1)) := by field_simp
      _ ≤ n * (CK * CK' * ρ d) * (L' / x d) := by
          gcongr
      _ = E := by
          simp only [hE, hxdef]; field_simp
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 / (N * ℓ ^ m * C1) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs_def]; positivity
  have hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K < (ND * (U * U * NA))⁻¹ := by
    rw [← mul_sum, ← hsc_def, ← hnK]
    have hW : 0 < N * ℓ ^ m * D := by positivity
    have hssc : s * sc ≤ 1 / (N * ℓ ^ m * D) := by
      rw [hs_def, hC1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hW]
      nlinarith only [hW]
    have h1 : (s * sc) ^ n ≤ 1 / (N ^ n * ℓ ^ m * D) := by
      calc (s * sc) ^ n ≤ (1 / (N * ℓ ^ m * D)) ^ n :=
            pow_le_pow_left₀ (by positivity) hssc n
        _ = (N ^ n * (ℓ ^ m) ^ n * D ^ n)⁻¹ := by rw [one_div, inv_pow, mul_pow, mul_pow]
        _ ≤ (N ^ n * ℓ ^ m * D)⁻¹ := by
            apply inv_anti₀ (by positivity)
            have h2 : ℓ ^ m ≤ (ℓ ^ m) ^ n := le_self_pow₀ hℓm1 hn0
            have h3 : D ≤ D ^ n := le_self_pow₀ hD1 hn0
            gcongr
        _ = 1 / (N ^ n * ℓ ^ m * D) := by rw [one_div]
    have hpos : 0 < ND * (U * U * NA) := by positivity
    have h4 : ND * (U * U * NA) < N ^ n * ℓ ^ m * D := by
      have hUU : U * U ≤ N ^ n * ℓ ^ m := by rw [← sq]; exact hUN
      have hP0 : 0 < N ^ n * ℓ ^ m := by positivity
      calc ND * (U * U * NA) ≤ ND * (N ^ n * ℓ ^ m * NA) := by gcongr
        _ = N ^ n * ℓ ^ m * (ND * NA) := by ring
        _ < N ^ n * ℓ ^ m * D := by
            apply mul_lt_mul_of_pos_left _ hP0
            rw [hD]; linarith
    refine lt_of_le_of_lt h1 ?_
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hpos h4
  have hℓL : ℓ * L' ≤ ℓ ^ B := by
    have h1 : ℓ * L' = ℓ ^ (A + 2) := by
      rw [hL', show A + 2 = 1 + (A + 1) by ring, Real.rpow_add hℓpos 1 (A + 1), Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 hBA
  have hQpos : 0 < ℓ ^ B := Real.rpow_pos_of_pos hℓpos _
  have hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      ℓ ^ B ≤ Ideal.absNorm q := by
    intro q hq0 hr
    obtain ⟨r, hr⟩ := hr
    by_contra hlt
    push Not at hlt
    apply hθ
    refine ⟨Ideal.absNorm q, ?_, by rw [← hℓ]; exact hlt.le, r, fun i => (hr i).trans ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hq0
    · rw [← hℓ, hE, div_le_div_iff₀ hFpos hNpos]
      have h2 : (n : ℝ) * N ≤ ℓ * (N / 2) := by nlinarith only [hNpos, hℓbig, hK0pos]
      calc (n : ℝ) * L' * N = L' * (n * N) := by ring
        _ ≤ L' * (ℓ * (N / 2)) := mul_le_mul_of_nonneg_left h2 hL'pos.le
        _ = ℓ * L' * (N / 2) := by ring
        _ ≤ ℓ ^ B * F := mul_le_mul hℓL hFlo (by linarith only [hNpos]) hQpos.le
  have hbad := bad_harmonic_le ha β hU0 θ hE0 hspos hQpos (I.filter P) (by rw [hI_def]; exact filter_subset _ _)
    happrox (by rwa [← hNA_def, ← hND_def]) hQle
  exact typeICountWide_finish CH κ A G B C1 C2 Cfin N U ℓ L' F M E s n m hκ0 hn_def hnR hCH hharm
    hG hG1 hB hC11 hC1pos hC2 hCfin hNpos hℓ hℓ1 hℓpos hL' hL'pos hFlo hFpos hℓmN I hI_def hU1 hUN
    hM hTbound P T hTdef hE hE0 hs_def hspos hQpos hbad
theorem typeICountWide : TypeICountWide := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA c hc
  classical
  set n := Fintype.card ι with hn_def
  have hnK : n = finrank ℚ K := card_eq_finrank_Q β ha
  have hn1 : 1 ≤ n := by rw [hnK]; exact Module.finrank_pos
  have hn0 : n ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨CK', hCK'1, hunif⟩ := exists_uniform_normLengthCompatible (K := K)
  obtain ⟨CH, hCH, hharm⟩ := exists_harmonic_idealsNormLe_le (K := K)
  set κ := CK * CK' with hκ
  have hκ1 : 1 ≤ κ := by nlinarith only [hCK, hCK'1, hκ]
  set sc := ∑ i, tvecConst β ha i with hsc_def
  have hsc : 0 ≤ sc := sum_nonneg fun i _ => canNorm_nonneg _
  set ND : ℝ := (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) with hND_def
  set NA : ℝ := (Ideal.absNorm a : ℝ) with hNA_def
  have hNA : 0 < NA := by rw [hNA_def]; exact_mod_cast absNorm_pos ha
  have hND : 0 < ND := by
    have : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    rw [hND_def]; exact_mod_cast absNorm_pos this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈c⌉₊ := ⟨_, rfl⟩
  have hcm : c ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = A + 1 + m := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith only [hG, hA, this]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G * n + A + 1 := ⟨_, rfl⟩
  have hGn : 1 ≤ G * n := by nlinarith only [hG1, hnR]
  have hBA : A + 2 ≤ B := by linarith only [hB, hGn]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ND * NA + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ND * NA := by positivity
    linarith only [hD, this]
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (sc + 1) * D := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by rw [hC1]; nlinarith only [hsc, hD1]
  have hC1pos : 0 < C1 := by linarith only [hC11]
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (((m + 1 : ℕ) : ℝ)) ^ (m + 1) := ⟨_, rfl⟩
  have hK0pos : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = (5 * n * C1) ^ n := ⟨_, rfl⟩
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = (5 * κ) ^ n * (CH * (2 + n)) * (C2 + 1) :=
    ⟨_, rfl⟩
  have hCfin0 : 0 ≤ Cfin := by rw [hCfin]; positivity
  refine ⟨B, Cfin, Real.exp (2 * n + 4 * K0 + 1) + 3, by linarith only [hBA, hA], ?_⟩
  intro N hN U hU θ hθ
  have hN3 : 3 ≤ N := by have := Real.exp_pos (2 * n + 4 * K0 + 1); linarith only [hN, this]
  have hNpos : 0 < N := by linarith only [hN3]
  set ℓ := Real.log N with hℓ
  have hℓbig : 2 * n + 4 * K0 + 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]; linarith only [hN]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓbig, hnR, hK0pos]
  have hℓpos : 0 < ℓ := by linarith only [hℓ1]
  set L' := ℓ ^ (A + 1) with hL'
  have hL'pos : 0 < L' := Real.rpow_pos_of_pos hℓpos _
  set F : ℝ := (⌊N⌋ : ℝ) with hF
  have hFlo : N / 2 ≤ F := by have := Int.sub_one_lt_floor N; linarith only [this, hF, hN3]
  have hFhi : F ≤ N := Int.floor_le N
  have hFpos : 0 < F := by linarith only [hFlo, hNpos]
  have hℓm1 : 1 ≤ ℓ ^ m := one_le_pow₀ hℓ1
  have hℓmpos : 0 < ℓ ^ m := by linarith only [hℓm1]
  have hℓmN : 4 * ℓ ^ m ≤ N := by
    have hlog := log_pow_le_mul (m + 1) (Nat.succ_pos m) hNpos hℓpos.le
    rw [← hℓ, ← hK0, pow_succ] at hlog
    have h1 : ℓ ^ m * (4 * K0) ≤ ℓ ^ m * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hℓbig, hnR]) hℓmpos.le
    have h2 : K0 * (4 * ℓ ^ m) ≤ K0 * N := by linarith only [hlog, h1]
    exact le_of_mul_le_mul_left h2 hK0pos
  set I := idealsNormLe K U with hI_def
  by_cases hIe : I = ∅
  · refine ⟨fun _ => 0, fun d hd => by rw [hIe] at hd; simp at hd, ?_⟩
    rw [sum_const_zero]
    have : 0 ≤ Real.log N ^ (-A) := (Real.rpow_pos_of_pos hℓpos _).le
    positivity
  obtain ⟨d00, hd00⟩ := nonempty_iff_ne_empty.mpr hIe
  have hU1 : 1 ≤ U := (mem_idealsNormLe' hd00).2.2
  have hU0 : 0 ≤ U := by linarith only [hU1]
  have hUN : U ^ 2 ≤ N ^ n * ℓ ^ m := by
    refine hU.trans ?_
    have : ℓ ^ c ≤ ℓ ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 hcm
    gcongr
  have hNlF : N * ℓ ^ m ≤ F ^ 2 := by
    have h1 : (N / 2) * (N / 2) ≤ F * F := mul_le_mul hFlo hFlo (by linarith only [hNpos]) hFpos.le
    have h2 : N * ℓ ^ m ≤ N * (N / 4) := mul_le_mul_of_nonneg_left (by linarith only [hℓmN]) hNpos.le
    nlinarith only [h1, h2]
  have hUF : U ≤ F ^ n := by
    have h1 : U ^ 2 ≤ (F ^ n) ^ 2 := by
      calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
        _ ≤ N ^ n * (ℓ ^ m) ^ n := by gcongr; exact le_self_pow₀ hℓm1 hn0
        _ = (N * ℓ ^ m) ^ n := by rw [mul_pow]
        _ ≤ (F ^ 2) ^ n := by gcongr
        _ = (F ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) two_ne_zero).mp h1
  let ρ : Ideal (𝓞 K) → ℝ := fun d => (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  let x : Ideal (𝓞 K) → ℝ := fun d => CK * CK' * F * ρ d
  let R : Ideal (𝓞 K) → ℤ := fun d => ⌈x d⌉
  have hρpos : ∀ d, d ≠ ⊥ → 0 < ρ d := by
    intro d hd
    have h1 : (0 : ℝ) < Ideal.absNorm (d * a) := by exact_mod_cast absNorm_pos (mul_ne_zero hd ha)
    exact div_pos (Real.rpow_pos_of_pos hNA _) (Real.rpow_pos_of_pos h1 _)
  have hxpow : ∀ d, d ≠ ⊥ → x d ^ n = κ ^ n * F ^ n / Ideal.absNorm d := by
    intro d hd
    rw [hnK]; exact xd_pow ha hd (CK * CK') F
  have hx1 : ∀ d ∈ I, 1 ≤ x d := by
    intro d hd
    obtain ⟨hd0, hdU, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hx0 : 0 ≤ x d := by
      have := hρpos d hd0; positivity
    by_contra hlt; push_neg at hlt
    have h1 : x d ^ n < 1 := pow_lt_one₀ hx0 hlt (by omega)
    rw [hxpow d hd0, div_lt_one hNd] at h1
    have h2 : F ^ n ≤ κ ^ n * F ^ n := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hκ1)
    linarith only [h1, h2, hdU, hUF]
  set M : ℝ := (5 * κ) ^ n * N ^ n with hM
  have hTbound : ∀ d ∈ I, (2 * (R d : ℝ) + 1) ^ n ≤ M / Ideal.absNorm d := by
    intro d hd
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have h5 := two_ceil_add_one_le (hx1 d hd)
    have h0 : 0 ≤ 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by exact_mod_cast Int.ceil_nonneg (by linarith only [hx1 d hd])
      linarith only [this]
    calc (2 * (R d : ℝ) + 1) ^ n ≤ (5 * x d) ^ n := pow_le_pow_left₀ h0 h5 n
      _ = 5 ^ n * (κ ^ n * F ^ n / Ideal.absNorm d) := by rw [mul_pow, hxpow d hd0]
      _ ≤ 5 ^ n * (κ ^ n * N ^ n / Ideal.absNorm d) := by gcongr
      _ = M / Ideal.absNorm d := by rw [hM, mul_pow]; ring
  let P : Ideal (𝓞 K) → Prop := fun d => ∃ hd : d ≠ ⊥,
    ∃ γ : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (d * a : Ideal (𝓞 K)),
      NormLengthCompatible CK' γ ∧ ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a))
        β γ θ j) * (2 * R d + 1) ≤ L'
  let T : Ideal (𝓞 K) → ℝ := fun d =>
    if P d then (2 * (R d : ℝ) + 1) ^ n else (2 * (R d : ℝ) + 1) ^ n / L'
  have hcard0 : ∀ d : Ideal (𝓞 K), d ≠ ⊥ → Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    intro d hd
    obtain ⟨γ, -⟩ := hunif (d * a) (mul_ne_zero hd ha)
    rw [card_eq_finrank_Q γ (mul_ne_zero hd ha), hnK]
  have hA_ : ∀ d ∈ I, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d := by
    intro d hd S hS
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    obtain ⟨γ, hγ⟩ := hunif (d * a) (mul_ne_zero hd0 ha)
    have hc := hcard0 d hd0
    haveI : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 K)) :=
      Fintype.card_pos_iff.mp (by rw [hc]; omega)
    have hR0 : 0 ≤ R d := Int.ceil_nonneg (by linarith only [hx1 d hd])
    have hRb : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ d * a, ∀ j,
        |γ.equivFun ⟨pt β v, h⟩ j| ≤ R d := by
      intro v hv h j
      have h1 := abs_coord_le_of_nlc β γ (by linarith only [hCK, hCK'1]) (by linarith only [hCK, hCK'1]) hβ hγ
        (mul_ne_zero hd0 ha) N hNpos.le v (abs_le_floor_of_mem_boxPts hv) h j
      have h2 : |((γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℝ)| ≤ (R d : ℝ) := h1.trans (Int.le_ceil _)
      exact_mod_cast h2
    by_cases hP : P d
    · have := sublattice_le_trivial (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ
      simp only [T, if_pos hP]
      rwa [hc] at this
    · simp only [T, if_neg hP]
      have hex : ∃ j, L' < distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a)) β γ θ j) *
          (2 * R d + 1) := by
        by_contra hno; push Not at hno
        exact hP ⟨hd0, γ, hγ, hno⟩
      obtain ⟨j, hj⟩ := hex
      have := sublattice_le_good (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ L' hL'pos j hj
      rwa [hc] at this
  refine ⟨T, hA_, ?_⟩
  exact typeICountWide_sum_le CK CK' CH κ sc ND NA A G B D C1 K0 C2 Cfin N U ℓ L' F M
    n m a ha β hCK.le hCK'1.le (by linarith only [hκ1]) hsc hβ hA.le hn_def hnK hn0 hnR hCH.le hharm hsc_def hNA hND hNA_def hND_def
    hG hG1 hB hBA hD hD1 hC1 hC11 hC1pos hK0pos hC2 hC2nn hCfin hNpos hℓ hℓbig hℓ1 hℓpos
    hL' hL'pos hFlo hFpos hℓm1 hℓmN I hI_def hU1 hU0 hUN θ hθ ρ x R rfl rfl rfl hρpos hx1
    hM hTbound P rfl T (by funext d; by_cases h : P d <;> simp [T, h]) hcard0
end ManinKP.Kai
namespace ManinKP.Kai
theorem typeICountHalf : TypeICountHalf := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  obtain ⟨B, C, N₀, hB, hwide⟩ := typeICountWide K CK hCK a ha β hβ A hA 0 le_rfl
  refine ⟨B, C, max N₀ (Real.exp 1), hB, ?_⟩
  intro N hN U hU
  obtain ⟨hN₀, hNexp⟩ := max_le_iff.mp hN
  have hn : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hl : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hn).mpr hNexp
  refine hwide N hN₀ U ?_
  rw [Real.rpow_zero, mul_one]
  have hl0 : 0 ≤ Real.log N := zero_le_one.trans hl
  exact hU.trans (pow_le_pow_left₀ (mul_nonneg hn.le (Real.rpow_nonneg hl0 _))
    (mul_le_of_le_one_right hn.le (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hB.le))) _)
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.CramerMinorArcHalf ===
section
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset Filter
lemma cramW_le {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (K₀ : ℕ) (Q : ℝ) (hQ : Q ≤ 2 ^ K₀) :
    cramW K Q ≤ (dedekindZeta_residue K)⁻¹ *
      (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
        Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have h := cramerA_le b hn K₀ Q hQ ⊤ 1
  rw [cramerA_eq, if_pos] at h
  · exact h
  · unfold Sifted
    rw [Ideal.span_singleton_one, top_sup_eq]
lemma exp_log_le (n : ℕ) (K₀ : ℕ) (ℓ : ℝ) (hK0 : 0 < K₀) (hK : (K₀ : ℝ) ≤ 2 * ℓ) :
    Real.exp (n * (8 * (1 + Real.log K₀))) ≤
      Real.exp (8 * n) * (2 : ℝ) ^ ((8 * n : ℕ) : ℝ) * ℓ ^ ((8 * n : ℕ) : ℝ) := by
  have hK0' : (0 : ℝ) < K₀ := by exact_mod_cast hK0
  have hℓ : 0 < ℓ := by linarith
  have hlog : Real.log K₀ ≤ Real.log (2 * ℓ) := Real.log_le_log hK0' hK
  have e1 : Real.exp (n * (8 * (1 + Real.log (2 * ℓ)))) =
      Real.exp (8 * n) * (2 * ℓ) ^ ((8 * n : ℕ) : ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc Real.exp (n * (8 * (1 + Real.log K₀)))
      ≤ Real.exp (n * (8 * (1 + Real.log (2 * ℓ)))) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
    _ = _ := by
        rw [e1, Real.mul_rpow (by norm_num) hℓ.le]
        ring
end ManinKP.Kai
end
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset Filter
lemma goodW_le_cramW {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Q : ℝ) {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (q : ℕ) (c : ι → ℤ) :
    goodW Q β q c ≤ cramW K Q := by
  unfold goodW
  split_ifs
  · exact le_rfl
  · exact cramW_nonneg Q
theorem cramerBoxCount : CramerBoxCount := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A B hA hB
  classical
  set n := Fintype.card ι with hn_def
  have hrank : finrank ℤ (𝓞 K) = n :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  have hn1 : 1 ≤ n := by
    rw [← hrank, RingOfIntegers.rank]
    exact Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Basis ι ℤ (𝓞 K) :=
    (Module.Free.chooseBasis ℤ (𝓞 K)).reindex (Fintype.equivOfCardEq hcard)
  have hres := dedekindZeta_residue_pos K
  set W₀ : ℝ := (dedekindZeta_residue K)⁻¹ * (((2 * n : ℝ) ^ n) ^ (2 * n)) with hW₀def
  have hW₀ : 0 < W₀ := by
    rw [hW₀def]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact mul_pos (inv_pos.2 hres) (by positivity)
  set V : ℝ := Real.exp (8 * n) * (2 : ℝ) ^ ((8 * n : ℕ) : ℝ) with hVdef
  have hV : 0 < V := by rw [hVdef]; positivity
  set e : ℝ := A + 8 * n with he_def
  set cn : ℝ := (2 * n * (2 * n + 3) : ℝ) with hcn_def
  have hcn : 0 ≤ cn := by rw [hcn_def]; positivity
  set E₁ : ℝ := 2 * cn * 8 ^ n with hE₁
  set E₂ : ℝ := 2 * 2 ^ n * V with hE₂
  have ev : ∀ᶠ ℓ : ℝ in atTop,
      1 ≤ ℓ ∧ (8 * n) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (8 * n) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      (1 / Real.log 2) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      16 * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (16 * Real.log (4 * n)) * ℓ ^ ((1 : ℝ) / 2) ≤ ℓ ∧
      16 * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ 16 * Real.log (4 * n) ≤ ℓ ∧
      E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) ∧ 1 * ℓ ^ B ≤ Real.exp (1 / 2 * ℓ) ∧
      E₂ * ℓ ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 1,
      ev_le_of_rpow_lt (8 * n) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (8 * n) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt (1 / Real.log 2) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt 16 (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (16 * Real.log (4 * n)) (1 / 2) (by norm_num),
      ev_le_of_rpow_lt 16 (1 / 3) (by norm_num), eventually_ge_atTop (16 * Real.log (4 * n)),
      ev_mul_rpow_le_exp e (1 / 2) E₁ (by norm_num),
      ev_mul_rpow_le_exp B (1 / 2) 1 (by norm_num),
      ev_mul_rpow_le_two_rpow_sqrt (((8 * n : ℕ) : ℝ) + e) E₂] with ℓ h0 h1 h2 h3 h4 h5 h6 h7
        h8 h9 h10
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually ev))
  refine ⟨W₀ * V, N₀, ?_⟩
  intro N hN Q hQlo hQhi S hS hSN q hq hqB c
  obtain ⟨hNpos, h0, h1, h2, h3, h4, h5, h6, h7, h8, h8B, h10⟩ := hN₀ N hN
  set ℓ := Real.log N with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hNexp : N = Real.exp ℓ := (Real.exp_log hNpos).symm
  have hN0 : 0 ≤ N := hNpos.le
  have hQ1 : 1 < Q := lt_trans (Real.one_lt_exp_iff.2 (by positivity)) hQlo
  have hQpos : 0 < Q := by linarith
  have hlogQ : Real.log Q < ℓ ^ ((1 : ℝ) / 3) := (Real.log_lt_iff_lt_exp hQpos).2 hQhi
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1.le
  set K₀ : ℕ := ⌈ℓ⌉₊ with hK₀_def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 hℓ0
  have hK₀le : (K₀ : ℝ) ≤ 2 * ℓ := by
    have := (Nat.ceil_lt_add_one hℓ0.le).le
    linarith
  have hK₀ge : ℓ ≤ (K₀ : ℝ) := Nat.le_ceil ℓ
  have hQK : Q ≤ 2 ^ K₀ := by
    have h2 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ * Real.log 2 := by
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := h3
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hl2] at this
      exact this
    calc Q ≤ Real.exp (ℓ ^ ((1 : ℝ) / 3)) := hQhi.le
      _ ≤ Real.exp (ℓ * Real.log 2) := Real.exp_le_exp.2 h2
      _ = (2 : ℝ) ^ ℓ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (K₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK₀ge
      _ = 2 ^ K₀ := Real.rpow_natCast 2 K₀
  set s : ℝ := ℓ ^ ((1 : ℝ) / 2) with hs_def
  set L : ℕ := 2 * ⌊s⌋₊ + 1 with hL_def
  have hLodd : Odd L := ⟨⌊s⌋₊, rfl⟩
  have hs0 : 0 ≤ s := Real.rpow_nonneg hℓ0.le _
  have hfl : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
  have hfl2 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL1le : ((L + 1 : ℕ) : ℝ) ≤ 2 * s + 2 := by
    rw [hL_def]; push_cast; linarith
  have hL1ge : s ≤ ((L + 1 : ℕ) : ℝ) := by
    rw [hL_def]; push_cast; linarith
  have h56 : s * ℓ ^ ((1 : ℝ) / 3) = ℓ ^ ((5 : ℝ) / 6) := by
    rw [hs_def, ← Real.rpow_add hℓ0]; norm_num
  have hr0 : 0 ≤ ℓ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hℓ0.le _
  have h5' : (0 : ℝ) ≤ ℓ ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hℓ0.le _
  have hQpow : ∀ k : ℕ, Q ^ k = Real.exp (k * Real.log Q) := fun k => by
    rw [← Real.exp_log hQpos, ← Real.exp_nat_mul, Real.log_exp]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hMN : (q : ℝ) * Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N := by
    rw [hrank, hQpow, hNexp]
    have hqe : (q : ℝ) ≤ Real.exp (1 / 2 * ℓ) := by
      have : (q : ℝ) ≤ ℓ ^ B := hqB
      linarith
    have hexp : ((n * (L + 1) : ℕ) : ℝ) * Real.log Q ≤ 1 / 2 * ℓ := by
      have hb : ((L + 1 : ℕ) : ℝ) * Real.log Q ≤ (2 * s + 2) * ℓ ^ ((1 : ℝ) / 3) :=
        mul_le_mul hL1le hlogQ.le hlogQ0 (by positivity)
      have e : (n : ℝ) * ((2 * s + 2) * ℓ ^ ((1 : ℝ) / 3)) =
          2 * ((n : ℝ) * ℓ ^ ((5 : ℝ) / 6)) + 2 * ((n : ℝ) * ℓ ^ ((1 : ℝ) / 3)) := by
        rw [← h56]; ring
      have hb' := mul_le_mul_of_nonneg_left hb hn0
      rw [e] at hb'
      push_cast at hb' ⊢
      linarith
    calc (q : ℝ) * Real.exp (((n * (L + 1) : ℕ) : ℝ) * Real.log Q)
        ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
          mul_le_mul hqe (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
  have hcore := abs_sum_cram_sub_mainTerm_le Q hQ1.le ha β hq S hS hSN c L hLodd K₀ hQK hMN
  have hw0 : 0 ≤ goodW Q β q c := goodW_nonneg Q β q c
  have hcw : cramW K Q ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
    have h := cramW_le b (by rw [← hn_def]; exact hn1) K₀ Q hQK
    have h' := exp_log_le n K₀ ℓ hK₀pos hK₀le
    rw [← hn_def] at h
    calc cramW K Q ≤ _ := h
      _ ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
          rw [hW₀def, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hres.le)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hVdef]
          exact h'
  have hw : goodW Q β q c ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) :=
    (goodW_le_cramW Q β q c).trans hcw
  have hvolS : (MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹ ≤ (2 * N) ^ n := by
    have hbox : MeasureTheory.volume {x : ι → ℝ | ∀ i, |x i| ≤ N} ≠ ⊤ := by
      have : {x : ι → ℝ | ∀ i, |x i| ≤ N} = Set.Icc (fun _ => -N) (fun _ => N) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def, abs_le]
        exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
      rw [this]
      exact measure_Icc_lt_top.ne
    have h1 : (MeasureTheory.volume S).toReal ≤ (2 * N) ^ n := by
      rw [← volume_real_box N hN0, MeasureTheory.measureReal_def]
      exact ENNReal.toReal_mono hbox (MeasureTheory.measure_mono hSN)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hq)
    have hinv : ((q : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have h0' : 0 ≤ (MeasureTheory.volume S).toReal := ENNReal.toReal_nonneg
    calc (MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹
        ≤ (MeasureTheory.volume S).toReal * 1 :=
          mul_le_mul_of_nonneg_left hinv h0'
      _ ≤ (2 * N) ^ n := by rw [mul_one]; exact h1
  have hlpe : 0 < ℓ ^ (-e) := Real.rpow_pos_of_pos hℓ0 _
  have hee : ℓ ^ e * ℓ ^ (-e) = 1 := by
    rw [← Real.rpow_add hℓ0, add_neg_cancel, Real.rpow_zero]
  have hpow_split : ℓ ^ (((8 * n : ℕ) : ℝ) + e) = ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e :=
    Real.rpow_add hℓ0 _ _
  have hG : Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) ≤
      V * ℓ ^ ((8 * n : ℕ) : ℝ) := by
    have := exp_log_le n K₀ ℓ hK₀pos hK₀le
    rw [hVdef, mul_assoc] at *
    calc _ = Real.exp (n * (8 * (1 + Real.log K₀))) := by congr 1; ring
      _ ≤ _ := this
  have h2L : (2 : ℝ) ^ s ≤ 2 ^ (L + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1ge
  have hfirst : (2 * N) ^ n *
      (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) ≤
      N ^ n * ℓ ^ (-e) / 2 := by
    have h2pos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
    rw [mul_pow, mul_div_assoc', div_le_div_iff₀ h2pos (by norm_num)]
    have key : 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) ≤ 2 ^ (L + 1) * ℓ ^ (-e) := by
      have := h10
      rw [hE₂, hpow_split] at this
      have h' : 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) ≤
          2 ^ (L + 1) * ℓ ^ (-e) :=
        mul_le_mul_of_nonneg_right (this.trans h2L) hlpe.le
      calc 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ))
          = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * (ℓ ^ e * ℓ ^ (-e))) := by
            rw [hee]; ring
        _ = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) := by ring
        _ ≤ _ := h'
    have hNn : 0 ≤ N ^ n := pow_nonneg hN0 _
    have hGe := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * 2 ^ n * N ^ n)
    have hk := mul_le_mul_of_nonneg_left key hNn
    linarith
  have hsecond : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1)) ≤
      N ^ n * ℓ ^ (-e) / 2 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog4n : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
    have h4nQ : 2 * (n : ℝ) * Q + 1 ≤ 4 * n * Q := by
      have := one_le_mul_of_one_le_of_one_le hn1' hQ1.le
      linarith
    have hP : (2 * (n : ℝ) * Q + 1) ^ (L + 1) ≤ Real.exp (1 / 2 * ℓ) := by
      have hpos : 0 < 4 * (n : ℝ) * Q := by positivity
      calc (2 * (n : ℝ) * Q + 1) ^ (L + 1) ≤ (4 * (n : ℝ) * Q) ^ (L + 1) :=
            pow_le_pow_left₀ (by positivity) h4nQ _
        _ ≤ Real.exp (1 / 2 * ℓ) := by
          rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          rw [Real.log_mul (by positivity) hQpos.ne']
          have hb : ((L + 1 : ℕ) : ℝ) * (Real.log (4 * n) + Real.log Q) ≤
              (2 * s + 2) * (Real.log (4 * n) + ℓ ^ ((1 : ℝ) / 3)) :=
            mul_le_mul hL1le (by linarith) (by positivity) (by positivity)
          have e : (2 * s + 2) * (Real.log (4 * n) + ℓ ^ ((1 : ℝ) / 3)) =
              2 * (Real.log (4 * n) * s) + 2 * ℓ ^ ((5 : ℝ) / 6) + 2 * Real.log (4 * n) +
                2 * ℓ ^ ((1 : ℝ) / 3) := by
            rw [← h56]; ring
          rw [e] at hb
          have : Real.log (4 * n) * s = Real.log (4 * n) * ℓ ^ ((1 : ℝ) / 2) := rfl
          linarith
    have hprod : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (E₁ * ℓ ^ e) ≤ N := by
      rw [hNexp]
      calc _ ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
            mul_le_mul hP h8 (by positivity) (Real.exp_pos _).le
        _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
    have h8N : (8 * N) ^ (n - 1) ≤ 8 ^ n * N ^ (n - 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (pow_nonneg hN0 _)
    have hNn : N ^ n = N * N ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    have hPpos : 0 ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) := by positivity
    have hfin := mul_le_mul_of_nonneg_right hprod
      (by positivity : (0 : ℝ) ≤ N ^ (n - 1) * ℓ ^ (-e) / 2)
    rw [hE₁] at hfin
    calc (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))
        ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 ^ n * N ^ (n - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hPpos
          exact mul_le_mul_of_nonneg_left h8N hcn
      _ = (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (2 * cn * 8 ^ n * ℓ ^ e) *
            (N ^ (n - 1) * ℓ ^ (-e) / 2) := by
          linear_combination (-((2 * (n : ℝ) * Q + 1) ^ (L + 1) * cn * 8 ^ n * N ^ (n - 1))) * hee
      _ ≤ N * (N ^ (n - 1) * ℓ ^ (-e) / 2) := hfin
      _ = N ^ n * ℓ ^ (-e) / 2 := by rw [hNn]; ring
  set w := goodW Q β q c
  set Wl := W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ))
  have hWl : 0 ≤ Wl := mul_nonneg hW₀.le (mul_nonneg hV.le (Real.rpow_nonneg hℓ0.le _))
  have hX : (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹ ≤ (2 * N) ^ n * Wl := by
    calc (MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹
        = ((MeasureTheory.volume S).toReal * ((q : ℝ) ^ n)⁻¹) * w := by ring
      _ ≤ (2 * N) ^ n * Wl := mul_le_mul hvolS hw hw0 (by positivity)
  have hexpq : 0 ≤ Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1) := by
    positivity
  have t1 := mul_le_mul_of_nonneg_right hX hexpq
  have t2 : (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (w * (cn * (8 * N) ^ (n - 1))) ≤
      Wl * ((2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))) := by
    have : 0 ≤ (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1)) := by positivity
    calc _ = w * ((2 * (n : ℝ) * Q + 1) ^ (L + 1) * (cn * (8 * N) ^ (n - 1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw this
  have hfinal : Wl * (N ^ n * ℓ ^ (-e)) = W₀ * V * N ^ n * ℓ ^ (-A) := by
    have h8e : ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e) = ℓ ^ (-A) := by
      rw [← Real.rpow_add hℓ0, he_def]
      congr 1
      push_cast
      ring
    show W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) * (N ^ n * ℓ ^ (-e)) = _
    rw [← h8e]; ring
  have hWf := mul_le_mul_of_nonneg_left hfirst hWl
  have hWs := mul_le_mul_of_nonneg_left hsecond hWl
  have hcore' : |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤
      ((MeasureTheory.volume S).toReal * w * ((q : ℝ) ^ n)⁻¹) *
        (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
      (2 * (n : ℝ) * Q + 1) ^ (L + 1) * (w * (cn * (8 * N) ^ (n - 1))) := by
    rw [hrank] at hcore; exact hcore
  calc |∑ v ∈ boxPts N S q c, cram Q β v - mainTerm Q β S q c| ≤ _ := hcore'
    _ ≤ W₀ * V * N ^ n * ℓ ^ (-A) := by
        rw [← hfinal]
        linarith
end ManinKP.Kai
end
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset Filter
theorem cramerMinorArc : CramerMinorArc := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  classical
  set n := Fintype.card ι with hn_def
  have hrank : finrank ℤ (𝓞 K) = n :=
    (Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) a ha).symm.trans
      (Module.finrank_eq_card_basis β)
  have hn1 : 1 ≤ n := by
    rw [← hrank, RingOfIntegers.rank]
    exact Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Basis ι ℤ (𝓞 K) :=
    (Module.Free.chooseBasis ℤ (𝓞 K)).reindex (Fintype.equivOfCardEq hcard)
  have hres := dedekindZeta_residue_pos K
  set W₀ : ℝ := (dedekindZeta_residue K)⁻¹ * (((2 * n : ℝ) ^ n) ^ (2 * n)) with hW₀def
  have hW₀ : 0 < W₀ := by
    rw [hW₀def]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact mul_pos (inv_pos.2 hres) (by positivity)
  set V : ℝ := Real.exp (8 * n) * (2 : ℝ) ^ ((8 * n : ℕ) : ℝ) with hVdef
  have hV : 0 < V := by rw [hVdef]; positivity
  obtain ⟨B, C₁, N₁, hB, hTy⟩ := typeICountHalf K CK hCK a ha β hβ (A + 8 * n) (by positivity)
  set e : ℝ := A + 8 * n with he_def
  set cn : ℝ := (2 * n * (2 * n + 3) : ℝ) with hcn_def
  have hcn : 0 ≤ cn := by rw [hcn_def]; positivity
  set E₁ : ℝ := 2 * cn * 8 ^ n with hE₁
  set E₂ : ℝ := 2 * 2 ^ n * V with hE₂
  have ev : ∀ᶠ ℓ : ℝ in atTop,
      1 ≤ ℓ ∧ (3 / 2) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (2 * n) * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧
      (2 * n) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ (1 / Real.log 2) * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧
      8 * ℓ ^ ((5 : ℝ) / 6) ≤ ℓ ∧ (8 * Real.log (2 * n)) * ℓ ^ ((1 : ℝ) / 2) ≤ ℓ ∧
      8 * ℓ ^ ((1 : ℝ) / 3) ≤ ℓ ∧ 8 * Real.log (2 * n) ≤ ℓ ∧
      E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) ∧
      E₂ * ℓ ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) := by
    filter_upwards [eventually_ge_atTop 1, ev_le_of_rpow_lt (3 / 2) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (2 * n) (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (2 * n) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt (1 / Real.log 2) (1 / 3) (by norm_num),
      ev_le_of_rpow_lt 8 (5 / 6) (by norm_num),
      ev_le_of_rpow_lt (8 * Real.log (2 * n)) (1 / 2) (by norm_num),
      ev_le_of_rpow_lt 8 (1 / 3) (by norm_num), eventually_ge_atTop (8 * Real.log (2 * n)),
      ev_mul_rpow_le_exp e (1 / 2) E₁ (by norm_num),
      ev_mul_rpow_le_two_rpow_sqrt (((8 * n : ℕ) : ℝ) + e) E₂] with ℓ h0 h1 h2 h3 h4 h5 h6 h7 h8
        h9 h10
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have evN : ∀ᶠ N : ℝ in atTop, (0 < N ∧ N₁ ≤ N) ∧
      (1 ≤ Real.log N ∧ (3 / 2) * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (2 * n) * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (2 * n) * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧
      (1 / Real.log 2) * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧
      8 * Real.log N ^ ((5 : ℝ) / 6) ≤ Real.log N ∧
      (8 * Real.log (2 * n)) * Real.log N ^ ((1 : ℝ) / 2) ≤ Real.log N ∧
      8 * Real.log N ^ ((1 : ℝ) / 3) ≤ Real.log N ∧ 8 * Real.log (2 * n) ≤ Real.log N ∧
      E₁ * Real.log N ^ e ≤ Real.exp (1 / 2 * Real.log N) ∧
      E₂ * Real.log N ^ (((8 * n : ℕ) : ℝ) + e) ≤ (2 : ℝ) ^ (Real.log N ^ ((1 : ℝ) / 2))) :=
    ((eventually_gt_atTop 0).and (eventually_ge_atTop N₁)).and
      (Real.tendsto_log_atTop.eventually ev)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (evN.and
    (Real.tendsto_log_atTop.eventually (ev_le_of_rpow_lt (4 * B) (1 / 2) (by norm_num))))
  refine ⟨B, W₀ * V * (C₁ + 1), N₀, hB, ?_⟩
  intro N hN Q hQlo hQhi S hS hSN θ hθ
  obtain ⟨⟨⟨hNpos, hN₁⟩, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hBl⟩ := hN₀ N hN
  set ℓ := Real.log N with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hNexp : N = Real.exp ℓ := (Real.exp_log hNpos).symm
  have hN0 : 0 ≤ N := hNpos.le
  have hQ1 : 1 < Q := lt_trans (Real.one_lt_exp_iff.2 (by positivity)) hQlo
  have hQpos : 0 < Q := by linarith
  have hlogQ : Real.log Q < ℓ ^ ((1 : ℝ) / 3) := (Real.log_lt_iff_lt_exp hQpos).2 hQhi
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1.le
  set K₀ : ℕ := ⌈ℓ⌉₊ with hK₀_def
  have hK₀pos : 0 < K₀ := Nat.ceil_pos.2 hℓ0
  have hK₀le : (K₀ : ℝ) ≤ 2 * ℓ := by
    have := (Nat.ceil_lt_add_one hℓ0.le).le
    linarith
  have hK₀ge : ℓ ≤ (K₀ : ℝ) := Nat.le_ceil ℓ
  have hQK : Q ≤ 2 ^ K₀ := by
    have h2 : ℓ ^ ((1 : ℝ) / 3) ≤ ℓ * Real.log 2 := by
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := h4
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hl2] at this
      exact this
    calc Q ≤ Real.exp (ℓ ^ ((1 : ℝ) / 3)) := hQhi.le
      _ ≤ Real.exp (ℓ * Real.log 2) := Real.exp_le_exp.2 h2
      _ = (2 : ℝ) ^ ℓ := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (K₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK₀ge
      _ = 2 ^ K₀ := Real.rpow_natCast 2 K₀
  set L : ℕ := ⌊ℓ ^ ((1 : ℝ) / 2)⌋₊ with hL_def
  have hs0 : 0 ≤ ℓ ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hℓ0.le _
  have hLle : (L : ℝ) ≤ ℓ ^ ((1 : ℝ) / 2) := Nat.floor_le hs0
  have hLlt : ℓ ^ ((1 : ℝ) / 2) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have h56 : ℓ ^ ((1 : ℝ) / 2) * ℓ ^ ((1 : ℝ) / 3) = ℓ ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  have hr0 : 0 ≤ ℓ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hℓ0.le _
  have hQpow : ∀ k : ℕ, Q ^ k = Real.exp (k * Real.log Q) := fun k => by
    rw [← Real.exp_log hQpos, ← Real.exp_nat_mul, Real.log_exp]
  set X : ℝ := Q ^ (finrank ℤ (𝓞 K) * L) with hX_def
  have hX2 : X ^ 2 ≤ (N * ℓ ^ (-B)) ^ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hlogl : Real.log ℓ ≤ ℓ ^ ((1 : ℝ) / 2) / (1 / 2) :=
      Real.log_le_rpow_div hℓ0.le (by norm_num)
    have hBlog : B * Real.log ℓ ≤ B * (ℓ ^ ((1 : ℝ) / 2) / (1 / 2)) :=
      mul_le_mul_of_nonneg_left hlogl hB.le
    have hBhalf : B * Real.log ℓ ≤ ℓ / 2 := by linarith
    have e1 : N * ℓ ^ (-B) = Real.exp (ℓ - B * Real.log ℓ) := by
      rw [Real.rpow_def_of_pos hℓ0, hNexp, ← Real.exp_add]
      congr 1
      ring
    rw [e1, ← Real.exp_nat_mul, hX_def, hrank, hQpow, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : ((n * L : ℕ) : ℝ) * Real.log Q ≤ n * ℓ ^ ((5 : ℝ) / 6) := by
      push_cast
      rw [← h56, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn0
      exact mul_le_mul hLle hlogQ.le hlogQ0 hs0
    have h5' : (0 : ℝ) ≤ ℓ ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hℓ0.le _
    have hp := mul_nonneg hn0 h5'
    have h5n := mul_le_mul_of_nonneg_left h5 hn0
    have hBn := mul_le_mul_of_nonneg_left hBhalf hn0
    push_cast at this ⊢
    linarith
  have hMN : Q ^ (finrank ℤ (𝓞 K) * (L + 1)) ≤ N := by
    rw [hrank, hQpow, hNexp]
    apply Real.exp_le_exp.2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast
    have hb : ((L : ℝ) + 1) * Real.log Q ≤ (ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3) :=
      mul_le_mul (by linarith) hlogQ.le hlogQ0 (by positivity)
    have : (n : ℝ) * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) ≤ ℓ := by
      have e : (n : ℝ) * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) =
          (n : ℝ) * ℓ ^ ((5 : ℝ) / 6) + (n : ℝ) * ℓ ^ ((1 : ℝ) / 3) := by
        rw [← h56]; ring
      rw [e]
      have h5' : (0 : ℝ) ≤ ℓ ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hℓ0.le _
      linarith
    calc (n : ℝ) * ((L : ℝ) + 1) * Real.log Q = n * (((L : ℝ) + 1) * Real.log Q) := by ring
      _ ≤ n * ((ℓ ^ ((1 : ℝ) / 2) + 1) * ℓ ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hb hn0
      _ ≤ ℓ := this
  have hcore := norm_sum_cram_eC_le Q hQ1.le ha β N S θ L X le_rfl
  have hrem := sieve_remainder_le ha β hN0 S hSN Q hQ1.le K₀ hQK L hMN
  obtain ⟨T, hT1, hT2⟩ := hTy N hN₁ X hX2 θ hθ
  have htyp := (Finset.sum_le_sum fun d hd => hT1 d hd S hS).trans hT2
  have hcw : cramW K Q ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
    have h := cramW_le b (by rw [← hn_def]; exact hn1) K₀ Q hQK
    have h' := exp_log_le n K₀ ℓ hK₀pos hK₀le
    rw [← hn_def] at h
    calc cramW K Q ≤ _ := h
      _ ≤ W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) := by
          rw [hW₀def, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hres.le)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hVdef]
          exact h'
  have hlpe : 0 < ℓ ^ (-e) := Real.rpow_pos_of_pos hℓ0 _
  have hRem : (2 * N) ^ n *
        (Real.exp (2 * (finrank ℤ (𝓞 K) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) +
      (2 * finrank ℤ (𝓞 K) * Q) ^ (L + 1) *
        ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)) ≤ N ^ n * ℓ ^ (-e) := by
    rw [hrank]
    have hG : Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) ≤
        V * ℓ ^ ((8 * n : ℕ) : ℝ) := by
      have := exp_log_le n K₀ ℓ hK₀pos hK₀le
      rw [hVdef, mul_assoc] at *
      calc _ = Real.exp (n * (8 * (1 + Real.log K₀))) := by congr 1; ring
        _ ≤ _ := this
    have h2L : (2 : ℝ) ^ (ℓ ^ ((1 : ℝ) / 2)) ≤ 2 ^ (L + 1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      exact hLlt.le
    have hpow_split : ℓ ^ (((8 * n : ℕ) : ℝ) + e) = ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e :=
      Real.rpow_add hℓ0 _ _
    have hee : ℓ ^ e * ℓ ^ (-e) = 1 := by
      rw [← Real.rpow_add hℓ0, add_neg_cancel, Real.rpow_zero]
    have hfirst : (2 * N) ^ n *
        (Real.exp (2 * ((n : ℝ) * (4 * (1 + Real.log K₀)))) / 2 ^ (L + 1)) ≤
        N ^ n * ℓ ^ (-e) / 2 := by
      have h2pos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
      rw [mul_pow, mul_div_assoc', div_le_div_iff₀ h2pos (by norm_num)]
      have hNn : 0 ≤ N ^ n := pow_nonneg hN0 _
      have key : 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ)) ≤ 2 ^ (L + 1) * ℓ ^ (-e) := by
        have := h10
        rw [hE₂, hpow_split] at this
        have h' : 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) ≤
            2 ^ (L + 1) * ℓ ^ (-e) :=
          mul_le_mul_of_nonneg_right (this.trans h2L) hlpe.le
        calc 2 * 2 ^ n * (V * ℓ ^ ((8 * n : ℕ) : ℝ))
            = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * (ℓ ^ e * ℓ ^ (-e))) := by
              rw [hee]; ring
          _ = 2 * 2 ^ n * V * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ e) * ℓ ^ (-e) := by ring
          _ ≤ _ := h'
      have hGe := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * 2 ^ n * N ^ n)
      have hk := mul_le_mul_of_nonneg_left key hNn
      linarith
    have hsecond : (2 * (n : ℝ) * Q) ^ (L + 1) *
        ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1)) ≤ N ^ n * ℓ ^ (-e) / 2 := by
      have hlog2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith)
      have hP : (2 * (n : ℝ) * Q) ^ (L + 1) ≤ Real.exp (1 / 2 * ℓ) := by
        have h2nQ : 0 < 2 * (n : ℝ) * Q := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          positivity
        rw [← Real.exp_log h2nQ, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        rw [Real.log_mul (by positivity) hQpos.ne']
        have hb : ((L + 1 : ℕ) : ℝ) * (Real.log (2 * n) + Real.log Q) ≤
            (ℓ ^ ((1 : ℝ) / 2) + 1) * (Real.log (2 * n) + ℓ ^ ((1 : ℝ) / 3)) := by
          push_cast
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have e : (ℓ ^ ((1 : ℝ) / 2) + 1) * (Real.log (2 * n) + ℓ ^ ((1 : ℝ) / 3)) =
            Real.log (2 * n) * ℓ ^ ((1 : ℝ) / 2) + ℓ ^ ((5 : ℝ) / 6) + Real.log (2 * n) +
              ℓ ^ ((1 : ℝ) / 3) := by
          rw [← h56]; ring
        rw [e] at hb
        linarith
      have hE : E₁ * ℓ ^ e ≤ Real.exp (1 / 2 * ℓ) := h9
      have hprod : (2 * (n : ℝ) * Q) ^ (L + 1) * (E₁ * ℓ ^ e) ≤ N := by
        rw [hNexp]
        calc _ ≤ Real.exp (1 / 2 * ℓ) * Real.exp (1 / 2 * ℓ) :=
              mul_le_mul hP hE (by positivity) (Real.exp_pos _).le
          _ = Real.exp ℓ := by rw [← Real.exp_add]; ring_nf
      have h8N : (8 * N) ^ (n - 1) ≤ 8 ^ n * N ^ (n - 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) (pow_nonneg hN0 _)
      have hNn : N ^ n = N * N ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]
      have hPpos : 0 ≤ (2 * (n : ℝ) * Q) ^ (L + 1) := by positivity
      have hNn1 : 0 ≤ N ^ (n - 1) := pow_nonneg hN0 _
      have hfin := mul_le_mul_of_nonneg_right hprod
        (by positivity : (0 : ℝ) ≤ N ^ (n - 1) * ℓ ^ (-e) / 2)
      rw [hE₁] at hfin
      calc (2 * (n : ℝ) * Q) ^ (L + 1) * ((2 * n * (2 * n + 3) : ℝ) * (8 * N) ^ (n - 1))
          ≤ (2 * (n : ℝ) * Q) ^ (L + 1) * (cn * (8 ^ n * N ^ (n - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hPpos
            exact mul_le_mul_of_nonneg_left h8N hcn
        _ = (2 * (n : ℝ) * Q) ^ (L + 1) * (2 * cn * 8 ^ n * ℓ ^ e) *
              (N ^ (n - 1) * ℓ ^ (-e) / 2) := by
            linear_combination (-((2 * (n : ℝ) * Q) ^ (L + 1) * cn * 8 ^ n * N ^ (n - 1))) * hee
        _ ≤ N * (N ^ (n - 1) * ℓ ^ (-e) / 2) := hfin
        _ = N ^ n * ℓ ^ (-e) / 2 := by rw [hNn]; ring
    linarith
  have hcw0 : 0 ≤ cramW K Q := cramW_nonneg Q
  have hsum : (∑ 𝔡 ∈ idealsNormLe K X,
        ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖) +
      ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) ≤
      (C₁ + 1) * (N ^ n * ℓ ^ (-e)) := by
    clear hcore
    have h1 : _ ≤ C₁ * N ^ n * ℓ ^ (-e) := htyp
    have := add_le_add h1 (hrem.trans hRem)
    linarith
  have hsum0 : 0 ≤ (∑ 𝔡 ∈ idealsNormLe K X,
        ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ 𝔡 * a), eC (dot θ v)‖) +
      ∑ U ∈ (sievePrimes K Q).powerset, (if U.card = L + 1 then (1 : ℝ) else 0) *
        (((boxPts N S 1 0).filter (fun v => ∀ 𝔭 ∈ U, pt β v ∈ 𝔭 * a)).card : ℝ) := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun U _ => ?_)
    exact mul_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have h8e : ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e) = ℓ ^ (-A) := by
    rw [← Real.rpow_add hℓ0, he_def]
    congr 1
    push_cast
    ring
  calc ‖∑ v ∈ boxPts N S 1 0, (cram Q β v : ℂ) * eC (dot θ v)‖
      ≤ cramW K Q * _ := hcore
    _ ≤ (W₀ * (V * ℓ ^ ((8 * n : ℕ) : ℝ))) * ((C₁ + 1) * (N ^ n * ℓ ^ (-e))) :=
        mul_le_mul hcw hsum hsum0 (by positivity)
    _ = W₀ * V * (C₁ + 1) * N ^ n * (ℓ ^ ((8 * n : ℕ) : ℝ) * ℓ ^ (-e)) := by ring
    _ = W₀ * V * (C₁ + 1) * N ^ n * Real.log N ^ (-A) := by rw [h8e]
end ManinKP.Kai
end
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorAssemblyAbel ===
section
namespace ManinKP.Kai
open Finset
theorem sum_eq_of_support {α M : Type*} [AddCommMonoid M] [DecidableEq α] {A B : Finset α}
    (H : α → M) (hA : ∀ x ∈ A, x ∉ B → H x = 0) (hB : ∀ x ∈ B, x ∉ A → H x = 0) :
    ∑ x ∈ A, H x = ∑ x ∈ B, H x := by
  have h1 : ∑ x ∈ A.filter (fun x => x ∈ B), H x = ∑ x ∈ A, H x :=
    sum_filter_of_ne fun x hx hne => by
      by_contra h; exact hne (hA x hx h)
  have h2 : ∑ x ∈ B.filter (fun x => x ∈ A), H x = ∑ x ∈ B, H x :=
    sum_filter_of_ne fun x hx hne => by
      by_contra h; exact hne (hB x hx h)
  rw [← h1, ← h2]
  congr 1
  ext x
  simp only [mem_filter]
  tauto
theorem norm_sum_mul_monotone_le {α : Type*} (s : Finset α) (c : α → ℂ) (y : α → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (Bd a b : ℝ) (hab : a ≤ b)
    (hya : ∀ v ∈ s, a ≤ y v) (hyb : ∀ v ∈ s, y v ≤ b)
    (hge : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ y v), c v‖ ≤ Bd)
    (hgt : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < y v), c v‖ ≤ Bd) :
    ‖∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ)‖ ≤ Bd * (|f a| + (f b - f a)) := by
  classical
  have hBd : 0 ≤ Bd := (norm_nonneg _).trans (hge 0)
  suffices H : ∀ n : ℕ, ∀ s : Finset α, s.card = n → ∀ f : ℝ → ℝ, Monotone f → ∀ a : ℝ, a ≤ b →
      (∀ v ∈ s, a ≤ y v) → (∀ v ∈ s, y v ≤ b) →
      (∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ y v), c v‖ ≤ Bd) →
      (∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < y v), c v‖ ≤ Bd) →
      ‖∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ)‖ ≤ Bd * (|f a| + (f b - f a)) from
    H s.card s rfl f hf a hab hya hyb hge hgt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn f hf a hab hya hyb hge hgt
    have hfab : f a ≤ f b := hf hab
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty, norm_zero]
      exact mul_nonneg hBd (by have := abs_nonneg (f a); linarith)
    obtain ⟨v0, hv0, hmin⟩ := exists_min_image s y hne
    obtain ⟨m, hm⟩ : ∃ m, m = y v0 := ⟨_, rfl⟩
    have hmin' : ∀ v ∈ s, m ≤ y v := fun v hv => hm ▸ hmin v hv
    obtain ⟨s', hs'⟩ : ∃ s', s' = s.filter (fun v => m < y v) := ⟨_, rfl⟩
    have hcard : s'.card < n := by
      rw [← hn, hs']
      exact card_lt_card (filter_ssubset.mpr ⟨v0, hv0, by rw [hm]; exact lt_irrefl _⟩)
    have hma : a ≤ m := hm ▸ hya v0 hv0
    have hmb : m ≤ b := hm ▸ hyb v0 hv0
    have hg : Monotone (fun t => f t - f m) := fun x z hxz => sub_le_sub_right (hf hxz) _
    have hge' : ∀ t : ℝ, ‖∑ v ∈ s'.filter (fun v => t ≤ y v), c v‖ ≤ Bd := by
      intro t
      rw [hs', filter_filter]
      by_cases ht : t ≤ m
      · have : s.filter (fun v => m < y v ∧ t ≤ y v) = s.filter (fun v => m < y v) :=
          filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, ht.trans h.le⟩⟩
        rw [this]; exact hgt m
      · have : s.filter (fun v => m < y v ∧ t ≤ y v) = s.filter (fun v => t ≤ y v) :=
          filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨(not_le.mp ht).trans_le h, h⟩⟩
        rw [this]; exact hge t
    have hgt' : ∀ t : ℝ, ‖∑ v ∈ s'.filter (fun v => t < y v), c v‖ ≤ Bd := by
      intro t
      rw [hs', filter_filter]
      by_cases ht : t ≤ m
      · have : s.filter (fun v => m < y v ∧ t < y v) = s.filter (fun v => m < y v) :=
          filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt ht h⟩⟩
        rw [this]; exact hgt m
      · have : s.filter (fun v => m < y v ∧ t < y v) = s.filter (fun v => t < y v) :=
          filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨(not_le.mp ht).trans h, h⟩⟩
        rw [this]; exact hgt t
    have hIH := ih s'.card hcard s' rfl (fun t => f t - f m) hg m hmb
      (fun v hv => by rw [hs'] at hv; exact (mem_filter.mp hv).2.le)
      (fun v hv => by rw [hs'] at hv; exact hyb v (mem_filter.mp hv).1) hge' hgt'
    have hIH' : ‖∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ)‖ ≤
        Bd * (|f m - f m| + ((f b - f m) - (f m - f m))) := hIH
    rw [sub_self, abs_zero, zero_add, sub_zero] at hIH'
    have h1 : s.filter (fun v => m ≤ y v) = s := filter_true_of_mem hmin'
    have h2 : ∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ) =
        ∑ v ∈ s, c v * ((f (y v) - f m : ℝ) : ℂ) := by
      rw [hs']
      refine sum_filter_of_ne fun v hv hne => ?_
      by_contra hlt
      apply hne
      have : y v = m := le_antisymm (not_lt.mp hlt) (hmin' v hv)
      rw [this, sub_self]; simp
    have hsplit : ∑ v ∈ s, c v * ((f (y v) : ℝ) : ℂ) =
        ((f m : ℝ) : ℂ) * ∑ v ∈ s.filter (fun v => m ≤ y v), c v +
          ∑ v ∈ s', c v * ((f (y v) - f m : ℝ) : ℂ) := by
      rw [h1, h2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      push_cast; ring
    have h3 : ‖((f m : ℝ) : ℂ) * ∑ v ∈ s.filter (fun v => m ≤ y v), c v‖ ≤ |f m| * Bd := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hge m) (abs_nonneg _)
    have key : |f m| - f m ≤ |f a| - f a := by
      have hfm := hf hma
      rcases abs_cases (f m) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases abs_cases (f a) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left key hBd]
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.MinorAssembly ===
section
section
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : Ideal (𝓞 K)}
lemma pt_zero (β : Basis ι ℤ a) : pt β (0 : ι → ℤ) = 0 := by
  unfold pt; simp
lemma pt_eq_zero_iff (β : Basis ι ℤ a) {v : ι → ℤ} : pt β v = 0 ↔ v = 0 :=
  ⟨fun h => TypeII.pt_injective β (h.trans (pt_zero β).symm), fun h => h ▸ pt_zero β⟩
lemma dvd_quoI_iff (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) (d : Ideal (𝓞 K)) :
    d ∣ TypeII.quoI β v ↔ pt β v ∈ d * a := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, TypeII.span_pt_eq β v, mul_comm d a]
  exact (mul_dvd_mul_iff_left (show a ≠ 0 from ha)).symm
noncomputable def embLin (β : Basis ι ℤ a) (w : InfinitePlace K) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, (x i : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' r x := by simp [mul_sum, mul_assoc]
lemma place_pt (β : Basis ι ℤ a) (w : InfinitePlace K) (v : ι → ℤ) :
    w ((pt β v : 𝓞 K) : K) = ‖embLin β w (fun i => (v i : ℝ))‖ := by
  rw [← InfinitePlace.norm_embedding_eq]
  congr 1
  let f : a →+ ℂ :=
    (w.embedding.toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = w.embedding (((y : a) : 𝓞 K) : K) := fun _ => rfl
  have hp : pt β v = ((∑ i, v i • β i : a) : 𝓞 K) := by
    unfold pt; rw [Basis.equivFun_symm_apply]
  rw [hp, ← hf, map_sum]
  show _ = ∑ i, (((v i : ℤ) : ℝ) : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, zsmul_eq_mul]
  push_cast
  rfl
lemma convex_embLin_lt (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ < t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ < t} = embLin β w ⁻¹' Metric.ball 0 t := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [h]
  exact (convex_ball (0 : ℂ) t).linear_preimage (embLin β w)
lemma convex_embLin_le (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ ≤ t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ ≤ t} = embLin β w ⁻¹' Metric.closedBall 0 t := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (convex_closedBall (0 : ℂ) t).linear_preimage (embLin β w)
lemma norm_tail_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S P : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTP : ‖∑ v ∈ (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (q : (ι → ℤ) → Prop) (hq : ∀ v, q v ↔ (fun j => (v j : ℝ)) ∉ P) :
    ‖∑ v ∈ ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q,
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (latticeIn S R).filter (fun v => pt β v ∈ J) := ⟨_, rfl⟩
  have e1 : ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q =
      (F.filter q).filter (fun v => pt β v ≠ 0) := by
    ext v; simp only [hF, mem_filter]; tauto
  have e2 : F.filter (fun v => ¬ q v) =
      (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J) := by
    ext v
    simp only [hF, mem_filter, mem_latticeIn, Set.mem_inter_iff, hq, not_not]
    tauto
  have h1 := sum_filter_add_sum_filter_not F q (fun v => eK (ph θ v))
  have h2 := sum_filter_add_sum_filter_not (F.filter q) (fun v => pt β v ≠ 0)
    (fun v => eK (ph θ v))
  have hZ : ‖∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v)‖ ≤ 1 := by
    refine (norm_sum_eK_le_card _ _).trans ?_
    have : ((F.filter q).filter (fun v => ¬ pt β v ≠ 0)).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hx0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hx).2)
      have hy0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hy).2)
      rw [hx0, hy0]
    exact_mod_cast this
  have hTS' : ‖∑ v ∈ F, eK (ph θ v)‖ ≤ Td := by rw [hF]; exact hTS
  have hTP' : ‖∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)‖ ≤ Td := by rw [e2]; exact hTP
  have key : ∑ v ∈ (F.filter q).filter (fun v => pt β v ≠ 0), eK (ph θ v) =
      ∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)
        - ∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v) := by
    rw [← h1, ← h2]; ring
  rw [e1, key]
  have n1 := norm_sub_le (∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
    (∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v))
  have n2 := norm_sub_le (∑ v ∈ F, eK (ph θ v)) (∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
  linarith
lemma norm_sum_nonzero_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTE : ‖∑ v ∈ (latticeIn (S ∩ ∅) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0), eK (ph θ v)‖ ≤
      2 * Td + 1 := by
  have := norm_tail_le β J R θ (P := ∅) Td hTS hTE (fun _ => True) (fun v => by simp)
  refine le_of_eq_of_le ?_ this
  congr 2
  ext v
  simp only [mem_filter, and_true]
lemma log_absNorm_quoI (ha : a ≠ ⊥) (β : Basis ι ℤ a) {v : ι → ℤ} (hv : pt β v ≠ 0) :
    Real.log (Ideal.absNorm (TypeII.quoI β v)) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K))
        - Real.log (Ideal.absNorm a) := by
  have hq := TypeII.quoI_ne_bot β hv
  have h1 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      (Ideal.absNorm a : ℝ) * Ideal.absNorm (TypeII.quoI β v) := by
    rw [TypeII.span_pt_eq β v, map_mul, Nat.cast_mul]
  have ha' : (Ideal.absNorm a : ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos ha).ne'
  have hq' : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≠ 0 := by
    exact_mod_cast (absNorm_pos hq).ne'
  have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv
  have h2 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      ∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w := by
    rw [TypeII.absNorm_span_singleton_real, prod_eq_abs_norm, Rat.cast_abs]
  have h3 : Real.log (∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K)) := by
    rw [Real.log_prod]
    · exact sum_congr rfl fun w _ => Real.log_pow _ _
    · intro w _; exact pow_ne_zero _ ((w.pos_iff.2 hvK).ne')
  rw [← h3, ← h2, h1, Real.log_mul ha' hq']; ring
lemma norm_sum_log_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (d : Ideal (𝓞 K)) (R : ℤ)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (Td : ℝ)
    (hT : ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ Td)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
        eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ)‖ ≤
      (2 * Td + 1) * (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
        + Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ⟩ : ∃ Λ₀ : ℝ, Λ₀ = finrank ℚ K * Real.log Rc := ⟨_, rfl⟩
  rw [← hs, ← hΛ]
  have hΛ0 : 0 ≤ Λ₀ := by rw [hΛ]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hRc1)
  have hTd : 0 ≤ Td := (norm_nonneg _).trans (hT S hS)
  have hmem : ∀ v ∈ s, v ∈ latticeIn S R ∧ pt β v ≠ 0 := fun v hv => by
    rw [hs] at hv; exact ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have htot : ‖∑ v ∈ s, eK (ph θ v)‖ ≤ 2 * Td + 1 := by
    rw [hs]
    exact norm_sum_nonzero_le β (d * a) R θ Td (hT S hS) (hT _ (hS.inter convex_empty))
  have hw : ∀ w : InfinitePlace K,
      ‖∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
        (2 * Td + 1) * (3 * Λ₀) := by
    intro w
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-Λ₀) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; exact Real.exp_pos _
    have hfm : Monotone (fun t : ℝ => Real.log (max t ε)) := fun x z hxz =>
      Real.log_le_log (lt_max_of_lt_right hεpos) (max_le_max_right ε hxz)
    have hy : ∀ v ∈ s, ε ≤ w ((pt β v : 𝓞 K) : K) ∧
        w ((pt β v : 𝓞 K) : K) ≤ Real.exp Λ₀ := by
      intro v hv
      obtain ⟨hvB, hv0⟩ := hmem v hv
      have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv0
      have hpos := w.pos_iff.2 hvK
      have hl := abs_le.mp (abs_log_place_le (pt β v) hv0 Rc hRc1 (hRc v hvB) w)
      rw [← hΛ] at hl
      constructor
      · rw [hε, ← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.1
      · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.2
    have hab : ε ≤ Real.exp Λ₀ := by rw [hε]; exact Real.exp_le_exp.mpr (by linarith)
    have hge : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ < t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_lt β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_lt.symm)
    have hgt : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ ≤ t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_le β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_le.symm)
    have hA := norm_sum_mul_monotone_le s (fun v => eK (ph θ v))
      (fun v => w ((pt β v : 𝓞 K) : K)) (fun t : ℝ => Real.log (max t ε)) hfm (2 * Td + 1) ε
      (Real.exp Λ₀) hab (fun v hv => (hy v hv).1) (fun v hv => (hy v hv).2) hge hgt
    have hfa : Real.log (max ε ε) = -Λ₀ := by rw [max_self, hε, Real.log_exp]
    have hfb : Real.log (max (Real.exp Λ₀) ε) = Λ₀ := by rw [max_eq_left hab, Real.log_exp]
    simp only [hfa, hfb, abs_neg, abs_of_nonneg hΛ0] at hA
    have hcong : ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) =
        ∑ v ∈ s, eK (ph θ v) * ((Real.log (max (w ((pt β v : 𝓞 K) : K)) ε) : ℝ) : ℂ) := by
      refine sum_congr rfl fun v hv => ?_
      rw [max_eq_left (hy v hv).1]
    rw [hcong]
    refine hA.trans (le_of_eq ?_)
    ring
  have hexp : ∑ v ∈ s, eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ) =
      ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)
        - ((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [log_absNorm_quoI ha β (hmem v hv).2]
    have hsw : ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
        (eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)) =
        eK (ph θ v) * ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hsw]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    ring
  rw [hexp]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
      ∑ w : InfinitePlace K, (mult w : ℝ) * ((2 * Td + 1) * (3 * Λ₀)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, sum_mult_eq] at hsum
  have hla : 0 ≤ Real.log (Ideal.absNorm a) := Real.log_natCast_nonneg _
  have hld : 0 ≤ Real.log (Ideal.absNorm d) := Real.log_natCast_nonneg _
  have h2 : ‖((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v)‖ ≤
      (Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) * (2 * Td + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left htot (by linarith)
  refine (add_le_add hsum h2).trans (le_of_eq ?_)
  ring
lemma truncLe_of_lt {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : U < (Ideal.absNorm d : ℝ)) : truncLe U f d = 0 := by
  unfold truncLe; rw [if_neg (not_le.mpr h)]
lemma truncLe_of_le {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : (Ideal.absNorm d : ℝ) ≤ U) : truncLe U f d = f d := by
  unfold truncLe; rw [if_pos h]
lemma sum_idealDivs_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (H H' : Ideal (𝓞 K) → ℝ)
    (h0 : ∀ d, d ∣ c → U < (Ideal.absNorm d : ℝ) → H d = 0)
    (h1 : ∀ d, ¬ d ∣ c → H d = 0) (h2 : ∀ d ∈ idealsNormLe K U, H d = H' d) :
    ∑ d ∈ idealDivs c, H d = ∑ d ∈ idealsNormLe K U, H' d := by
  refine (sum_eq_of_support H (fun d hd hdU => ?_) (fun d _ hdc => ?_)).trans (sum_congr rfl h2)
  · have hdc := (mem_idealDivs hc).mp hd
    refine h0 d hdc ?_
    by_contra hle
    exact hdU ((mem_idealsNormLe hU).mpr ⟨ne_bot_of_dvd hc hdc, not_lt.mp hle⟩)
  · exact h1 d fun h => hdc ((mem_idealDivs hc).mpr h)
lemma sum_idealDivs_truncLe {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (f g : Ideal (𝓞 K) → ℝ) :
    ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealsNormLe K U, if d ∣ c then f d * g d else 0 := by
  have h : ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealDivs c, if d ∣ c then truncLe U f d * g d else 0 :=
    sum_congr rfl fun d hd => (if_pos ((mem_idealDivs hc).mp hd)).symm
  rw [h]
  refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
  · rw [truncLe_of_lt f hlt, zero_mul, ite_self]
  · rw [if_neg hn]
  · rw [truncLe_of_le f ((mem_idealsNormLe hU).mp hd).2]
lemma conv3_trunc_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if d * e ∣ c then mobiusK d * vonMangoldtK e else 0 := by
  have inner : ∀ d : Ideal (𝓞 K),
      ∑ e ∈ idealDivs c,
          (if d * e ∣ c then truncLe U mobiusK d * truncLe V vonMangoldtK e else 0) =
        ∑ e ∈ idealsNormLe K V,
          (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) := by
    intro d
    refine sum_idealDivs_eq hc hV _ _ (fun e _ hlt => ?_) (fun e hn => ?_) (fun e he => ?_)
    · rw [truncLe_of_lt vonMangoldtK hlt, mul_zero, ite_self]
    · rw [if_neg fun h => hn (dvd_of_mul_left_dvd h)]
    · rw [truncLe_of_le vonMangoldtK ((mem_idealsNormLe hV).mp he).2]
  have outer : ∑ d ∈ idealDivs c, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then mobiusK d * vonMangoldtK e else 0) := by
    refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
    · simp only [truncLe_of_lt mobiusK hlt, zero_mul, ite_self, sum_const_zero]
    · exact sum_eq_zero fun e _ => if_neg fun h => hn (dvd_of_mul_right_dvd h)
    · rw [truncLe_of_le mobiusK ((mem_idealsNormLe hU).mp hd).2]
  unfold conv3
  rw [sum_congr rfl fun d _ => inner d]
  exact outer
lemma exists_card_gen_le (β : Basis ι ℤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Rc : ℝ, 1 ≤ Rc →
    ∀ F : Finset (ι → ℤ), (∀ v ∈ F, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) →
    ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      ((F.filter (fun v => Ideal.span {pt β v} = J)).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log Rc + 1) ^ NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  refine ⟨C, hC, fun Rc hRc F hF J hJ => ?_⟩
  have := h Rc hRc (F.image (pt β)) J hJ (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact hF v hv)
  rw [filter_image, card_image_of_injective _ (TypeII.pt_injective β)] at this
  exact this
theorem term1_le (β : Basis ι ℤ a) (R : ℤ) (S : Set (ι → ℝ)) (θ : ι → ℝ) {V : ℝ} (hV : 1 ≤ V)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G) := by
  have hV0 : 0 ≤ V := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ‖((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
        if (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V then Real.log V else 0 := by
    intro v hv
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hv).2
    rw [norm_mul, norm_eK, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V
    · rw [if_pos h, truncLe_of_le _ h, abs_of_nonneg (TypeII.vonMangoldtK_nonneg _)]
      exact (TypeII.vonMangoldtK_le_log hc).trans
        (Real.log_le_log (by exact_mod_cast absNorm_pos hc) h)
    · rw [if_neg h, truncLe_of_lt _ (not_le.mp h), abs_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hV)
  have hsub : ((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V) ⊆
      (idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)) := by
    intro v hv
    obtain ⟨hvB, hle⟩ := mem_filter.mp hv
    obtain ⟨hvL, hv0⟩ := mem_filter.mp hvB
    exact mem_biUnion.mpr ⟨TypeII.quoI β v,
      (mem_idealsNormLe hV0).mpr ⟨TypeII.quoI_ne_bot β hv0, hle⟩,
      mem_filter.mpr ⟨hvL, TypeII.span_pt_eq β v⟩⟩
  calc ((((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V)).card : ℝ)
      ≤ (((idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ idealsNormLe K V,
          (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ c ∈ idealsNormLe K V, G :=
        sum_le_sum fun c hc => hG c ((mem_idealsNormLe hV0).mp hc).1
    _ = ((idealsNormLe K V).card : ℝ) * G := by rw [sum_const, nsmul_eq_mul]
theorem term2_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U : ℝ} (hU : 1 ≤ U) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ d ∈ idealsNormLe K U, ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T d)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
        (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
          + Real.log (Ideal.absNorm a) + Real.log U) := by
  have hU0 : 0 ≤ U := by linarith
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
        ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [show (∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d))) =
        ∑ d ∈ idealsNormLe K U, if d ∣ TypeII.quoI β v then mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) else 0
        from sum_idealDivs_truncLe hc hU0 mobiusK _]
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : pt β v ∈ d * a
    · rw [if_pos h, if_pos ((dvd_quoI_iff ha β v d).mpr h), Complex.ofReal_mul]; ring
    · rw [if_neg h, if_neg (mt (dvd_quoI_iff ha β v d).mp h), Complex.ofReal_zero, zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hd : ∀ d ∈ idealsNormLe K U,
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
          else 0) =
      (mobiusK d : ℂ) *
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
          eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ) := by
    intro d _
    rw [← sum_filter, mul_sum, filter_filter]
    exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
  rw [sum_congr rfl hd]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hdU => ?_)
  have hdm := (mem_idealsNormLe hU0).mp hdU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_sum_log_le ha β d R hS θ (T d) (hT d hdU) Rc hRc1 hRc
  have hTd : 0 ≤ T d := (norm_nonneg _).trans (hT d hdU S hS)
  have hlog : Real.log (Ideal.absNorm d) ≤ Real.log U :=
    Real.log_le_log (by exact_mod_cast absNorm_pos hdm.1) hdm.2
  refine (mul_le_mul (abs_mobiusK_le d) h1 (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
lemma sum_vonMangoldt_regroup {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (F : Ideal (𝓞 K) → ℝ)
    (hF : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ F m) :
    ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V, vonMangoldtK e * F (d * e) ≤
      ∑ m ∈ idealsNormLe K (U * V), F m * Real.log (Ideal.absNorm m) := by
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  rw [sum_comm]
  have step1 : ∀ e ∈ idealsNormLe K V,
      ∑ d ∈ idealsNormLe K U, vonMangoldtK e * F (d * e) ≤
        ∑ m ∈ idealsNormLe K (U * V), if e ∣ m then vonMangoldtK e * F m else 0 := by
    intro e he
    have hem := (mem_idealsNormLe hV).mp he
    rw [← sum_filter, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (TypeII.vonMangoldtK_nonneg e)
    have hinj : Set.InjOn (fun d : Ideal (𝓞 K) => d * e)
        (idealsNormLe K U : Set (Ideal (𝓞 K))) :=
      fun x _ y _ h => mul_right_cancel₀ (show e ≠ 0 from hem.1) h
    rw [← sum_image (f := F) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => hF m (mem_filter.mp hm).1)
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    have hdm := (mem_idealsNormLe hU).mp hd
    refine mem_filter.mpr ⟨(mem_idealsNormLe hUV).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩,
      dvd_mul_left e d⟩
    rw [map_mul, Nat.cast_mul]
    exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU
  refine (sum_le_sum step1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV).mp hm
  rw [← sum_idealDivs_vonMangoldtK m hmm.1, mul_sum, ← sum_filter]
  calc ∑ e ∈ (idealsNormLe K V).filter (fun e => e ∣ m), vonMangoldtK e * F m
      ≤ ∑ e ∈ idealDivs m, vonMangoldtK e * F m :=
        sum_le_sum_of_subset_of_nonneg
          (fun e he => (mem_idealDivs hmm.1).mpr (mem_filter.mp he).2)
          (fun e _ _ => mul_nonneg (TypeII.vonMangoldtK_nonneg e) (hF m hm))
    _ = ∑ e ∈ idealDivs m, F m * vonMangoldtK e := sum_congr rfl fun _ _ => mul_comm _ _
theorem term3_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hUV0 : 0 ≤ U * V := mul_nonneg hU0 hV0
  have hTm : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT m hm S hS)
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [conv3_trunc_eq hc hU0 hV0, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : pt β v ∈ d * e * a
    · rw [if_pos h, if_pos ((dvd_quoI_iff ha β v (d * e)).mpr h), Complex.ofReal_mul]
    · rw [if_neg h, if_neg (mt (dvd_quoI_iff ha β v (d * e)).mp h), Complex.ofReal_zero,
        zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hde : ∀ d ∈ idealsNormLe K U, ∀ e ∈ idealsNormLe K V,
      ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤ vonMangoldtK e * (2 * T (d * e) + 1) := by
    intro d hd e he
    have hdm := (mem_idealsNormLe hU0).mp hd
    have hem := (mem_idealsNormLe hV0).mp he
    have hmem : d * e ∈ idealsNormLe K (U * V) := by
      refine (mem_idealsNormLe hUV0).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩
      rw [map_mul, Nat.cast_mul]
      exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU0
    have hrw : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0) =
        ((mobiusK d : ℂ) * (vonMangoldtK e : ℂ)) *
          ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v) := by
      rw [← sum_filter, mul_sum, filter_filter]
      exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
    rw [hrw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (TypeII.vonMangoldtK_nonneg e)]
    have h1 := norm_sum_nonzero_le β (d * e * a) R θ (T (d * e)) (hT _ hmem S hS)
      (hT _ hmem _ (hS.inter convex_empty))
    have hΛ := TypeII.vonMangoldtK_nonneg e
    have hμ := abs_mobiusK_le d
    have hT0 := hTm _ hmem
    calc |mobiusK d| * vonMangoldtK e *
          ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v)‖
        ≤ 1 * vonMangoldtK e * (2 * T (d * e) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ hΛ) h1 (norm_nonneg _)
            (by rw [one_mul]; exact hΛ)
      _ = vonMangoldtK e * (2 * T (d * e) + 1) := by ring
  have hstep : ‖∑ d ∈ idealsNormLe K U, ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ∑ e ∈ idealsNormLe K V,
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        vonMangoldtK e * (2 * T (d * e) + 1) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [sum_comm]
    exact (norm_sum_le _ _).trans (sum_le_sum fun e he => hde d hd e he)
  refine hstep.trans ?_
  refine (sum_vonMangoldt_regroup hU0 hV0 (fun m => 2 * T m + 1)
    (fun m hm => by have := hTm m hm; linarith)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV0).mp hm
  have h0 := hTm m hm
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast absNorm_pos hmm.1) hmm.2) (by linarith)
theorem vaughanRest_sum_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G)
        + ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
            (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
              + Real.log (Ideal.absNorm a) + Real.log U)
        + Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * V) :=
    TypeII.idealsNormLe_mono hU0 (le_mul_of_one_le_right hU0 hV)
  have hsplit : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v) =
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)
        + ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
            (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
            eK (ph θ v)
        - ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
            eK (ph θ v) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [TypeII.vaughanRest, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  rw [hsplit]
  have t1 := term1_le β R S θ hV G hG
  have t2 := term2_le ha β R hS θ hU T (fun d hd => hT d (hsub hd)) Rc hRc1 hRc
  have t3 := term3_le ha β R hS θ hU hV T hT
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
end ManinKP.Kai
end
namespace ManinKP.Kai
open ManinKP.PrimeAP3 NumberField Module Finset Filter Asymptotics
open scoped Classical
lemma majorArc_mono_minor {ι : Type*} [Fintype ι] [DecidableEq ι] {L L' N : ℝ} (hL : L ≤ L')
    (hN : 0 < N) {θ : ι → ℝ} (h : MajorArc L N θ) : MajorArc L' N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  refine ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans ?_⟩
  gcongr
lemma rpow_bound {ℓ N : ℝ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N) {P e A : ℝ} (he : e + A ≤ P)
    (hP : ℓ ^ P ≤ N) {n : ℕ} (hn : n ≠ 0) : ℓ ^ e ≤ N ^ n * ℓ ^ (-A) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : ℓ ^ e = ℓ ^ (e + A) * ℓ ^ (-A) := by
    rw [← Real.rpow_add hℓ0]; congr 1; ring
  rw [h1]
  have hz : 0 ≤ ℓ ^ (-A) := Real.rpow_nonneg hℓ0.le _
  refine mul_le_mul_of_nonneg_right ?_ hz
  exact ((Real.rpow_le_rpow_of_exponent_le hℓ he).trans hP).trans (le_self_pow₀ hN hn)
theorem minorArcPrimeBound_of_typeII (hII : TypeII.TypeIIFinal) : MinorArcPrimeBound := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  obtain ⟨B1, C1, N1, hB1, hI⟩ := typeICountHalf K CK hCK a ha β hβ (A + 1) (by linarith)
  obtain ⟨B2, c, C2, N2, hB2, hc, hIIa⟩ := hII K CK hCK a ha β hβ A (by linarith)
  obtain ⟨Cv, hCv, hvaughan⟩ := TypeII.lam_sum_vaughan_restricted ha β
  obtain ⟨Cg, hCg, hgen⟩ := exists_card_gen_le β
  obtain ⟨C0, hC0, hcard⟩ := TypeII.exists_card_idealsNormLe_le K
  have hn0 : Fintype.card ι ≠ 0 := by
    rw [card_eq_finrank_Q β ha]; exact (Module.finrank_pos).ne'
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, Cβ = ∑ i, ‖cvec β i‖ := ⟨_, rfl⟩
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; exact sum_nonneg fun _ _ => norm_nonneg _
  have hlogβ : 0 ≤ Real.log (1 + Cβ) := Real.log_nonneg (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + Real.log (1 + Cβ) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨nK, hnK⟩ : ∃ nK : ℝ, nK = (finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have hnK0 : 0 ≤ nK := by rw [hnK]; exact Nat.cast_nonneg _
  obtain ⟨lNa, hlNa⟩ : ∃ lNa : ℝ, lNa = Real.log (Ideal.absNorm a) := ⟨_, rfl⟩
  have hlNa0 : 0 ≤ lNa := by rw [hlNa]; exact Real.log_natCast_nonneg _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 3 * nK * (nK * κ) + lNa + c := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hκ0)
    linarith
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = 2 * Cg * κ + 1 := ⟨_, rfl⟩
  have hKg0 : 0 ≤ Kg := by
    rw [hKg]; have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hκ0; linarith
  obtain ⟨wt, hwt⟩ : ∃ wt : ℝ, wt = (Nat.card (NumberField.Units.torsion K) : ℝ) := ⟨_, rfl⟩
  have hwt0 : 0 ≤ wt := by rw [hwt]; exact Nat.cast_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = NumberField.Units.rank K := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 4 * c + B1 + A + 2 + r := ⟨_, rfl⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P one_pos).bound one_pos)
  refine ⟨max B1 B2, C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r,
    max (max N1 N2) (max N3 (Real.exp 1)), lt_max_of_lt_left hB1, ?_⟩
  intro N hN S hS _ θ hθ
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3' : N3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : Real.exp 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hN1' : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log N := ⟨_, rfl⟩
  have hℓ : 1 ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  rw [← hℓdef] at hθ ⊢
  have hP : ℓ ^ P ≤ N := by
    have h := hN3 N hN3'
    rw [← hℓdef, Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), Real.rpow_one,
      Real.norm_of_nonneg hNpos.le, one_mul] at h
    exact h
  have hθ1 : ¬ MajorArc (ℓ ^ B1) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left _ _)) hNpos h)
  have hθ2 : ¬ MajorArc (ℓ ^ B2) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right _ _)) hNpos h)
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = ℓ ^ c := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by rw [hUdef]; exact Real.one_le_rpow hℓ hc.le
  have hU0 : 0 < U := by linarith
  have hUU : U * U = ℓ ^ (2 * c) := by
    rw [hUdef, ← Real.rpow_add hℓ0]; congr 1; ring
  have hUU0 : 0 ≤ U * U := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N ^ Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ℓ ^ (-A) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hz0 : 0 ≤ z := by rw [hz]; exact Real.rpow_nonneg hℓ0.le _
  have hxz0 : 0 ≤ x * z := mul_nonneg hx0 hz0
  have hlevel : (U * U) ^ 2 ≤ (N * ℓ ^ (-B1)) ^ Fintype.card ι := by
    have h1 : (U * U) ^ 2 = ℓ ^ (4 * c) := by
      rw [hUU, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
    have h2 : ℓ ^ (4 * c) ≤ N * ℓ ^ (-B1) := by
      have h := rpow_bound hℓ hN1' (P := P) (e := 4 * c) (A := B1)
        (by rw [hPdef]; linarith) hP one_ne_zero
      rwa [pow_one] at h
    have h3 : 1 ≤ N * ℓ ^ (-B1) :=
      (Real.one_le_rpow hℓ (by linarith)).trans h2
    rw [h1]
    exact h2.trans (le_self_pow₀ h3 hn0)
  rw [hℓdef] at hlevel hθ1 hθ2
  obtain ⟨T, hT, hTsum⟩ := hI N hN1 (U * U) hlevel θ hθ1
  rw [← hℓdef] at hTsum
  have hT' : ∀ m ∈ idealsNormLe K (U * U), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' ⌊N⌋).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m := by
    intro m hm S' hS'
    have h := hT m hm S' hS'
    rw [boxPts_one_zero] at h
    have e : ∀ v : ι → ℤ, eK (ph θ v) = eC (dot θ v) := fun v => by
      rw [eK_eq_eC, ph_eq_dot]
    simp only [e]
    exact h
  have hTnn : ∀ m ∈ idealsNormLe K (U * U), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT' m hm S hS)
  have hfloor0 : (0 : ℤ) ≤ ⌊N⌋ := Int.floor_nonneg.mpr hNpos.le
  have hfloor0' : (0 : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast hfloor0
  have hfl : (⌊N⌋ : ℝ) ≤ N := Int.floor_le N
  obtain ⟨Rc, hRcdef⟩ : ∃ Rc : ℝ, Rc = (1 + Cβ) * N := ⟨_, rfl⟩
  have hRc1 : 1 ≤ Rc := by
    rw [hRcdef]; have hh := mul_nonneg hCβ0 hNpos.le; linarith
  have hRc : ∀ v ∈ latticeIn S ⌊N⌋, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc := by
    intro v hv
    have hb : ∀ i, |(v i : ℝ)| ≤ (⌊N⌋ : ℝ) := fun i => by
      exact_mod_cast (mem_latticeIn.mp hv).1 i
    have h := TypeII.canNorm_pt_le β v hfloor0' hb
    rw [← hCβ] at h
    rw [hRcdef]
    have hh := mul_le_mul_of_nonneg_left hfl hCβ0; linarith
  have hlogRc0 : 0 ≤ Real.log Rc := Real.log_nonneg hRc1
  have hlogRc : Real.log Rc ≤ κ * ℓ := by
    rw [hRcdef, Real.log_mul (by linarith) hNpos.ne', ← hℓdef, hκ]
    have hh := mul_le_mul_of_nonneg_left hℓ hlogβ; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = wt * (2 * Cg * Real.log Rc + 1) ^ r := ⟨_, rfl⟩
  have hbase0 : 0 ≤ 2 * Cg * Real.log Rc + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hlogRc0; linarith
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg hwt0 (pow_nonneg hbase0 _)
  have hGle : ∀ c' : Ideal (𝓞 K), c' ≠ ⊥ →
      (((latticeIn S ⌊N⌋).filter (fun v => Ideal.span {pt β v} = a * c')).card : ℝ) ≤ G := by
    intro c' hc'
    rw [hG, hwt, hr]
    exact hgen Rc hRc1 (latticeIn S ⌊N⌋) hRc (a * c') (mul_ne_zero ha hc')
  have hrest := vaughanRest_sum_le ha β ⌊N⌋ hS θ hU1 hU1 T hT' Rc hRc1 hRc G hGle
  have hid := hvaughan ⌊N⌋ hfloor0 S U U (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) le_rfl θ
  have hbil := hIIa N hN2 U U (by rw [hUdef, hℓdef]) (by rw [hUdef, hℓdef])
    (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) S hS θ hθ2
  rw [← hℓdef, ← hx, ← hz] at hbil
  have hgoal : ∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v) =
      ∑ v ∈ latticeIn S ⌊N⌋, (lam β v : ℂ) * eK (ph θ v) := by
    rw [boxPts_one_zero]
    exact sum_congr rfl fun v _ => by rw [eK_eq_eC]; rfl
  rw [hgoal, hid, ← hx, ← hz]
  refine (norm_add_le _ _).trans ?_
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * U) :=
    TypeII.idealsNormLe_mono hU0.le (le_mul_of_one_le_right hU0.le hU1)
  have hcardUU : ((idealsNormLe K (U * U)).card : ℝ) ≤ C0 * ℓ ^ (2 * c) := by
    rw [← hUU]; exact hcard _ hUU0
  have hcardU : ((idealsNormLe K U).card : ℝ) ≤ C0 * U := hcard _ hU0.le
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ m ∈ idealsNormLe K (U * U), (2 * T m + 1) := ⟨_, rfl⟩
  have hS2le : S2 ≤ 2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c) := by
    rw [hS2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    rw [← hx] at hTsum
    linarith
  have hS2nn : 0 ≤ S2 := by
    rw [hS2]; exact sum_nonneg fun m hm => by have := hTnn m hm; linarith
  have hlogℓ : Real.log ℓ ≤ ℓ := by have := Real.log_le_sub_one_of_pos hℓ0; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogU : Real.log U ≤ c * ℓ := by
    rw [hUdef, Real.log_rpow hℓ0]; exact mul_le_mul_of_nonneg_left hlogℓ hc.le
  have hlogUU : Real.log (U * U) ≤ 2 * c * ℓ := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  have hlogUU0 : 0 ≤ Real.log (U * U) := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = 3 * (finrank ℚ K : ℝ) * ((finrank ℚ K : ℝ) * Real.log Rc)
      + Real.log (Ideal.absNorm a) + Real.log U := ⟨_, rfl⟩
  rw [← hKq] at hrest
  have hKq' : Kq = 3 * nK * (nK * Real.log Rc) + lNa + Real.log U := by rw [hKq, hnK, hlNa]
  have hKq0 : 0 ≤ Kq := by
    rw [hKq']
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hlogRc0)
    linarith
  have hKqle : Kq ≤ K₁ * ℓ := by
    have a1 : 3 * nK * (nK * Real.log Rc) ≤ 3 * nK * (nK * (κ * ℓ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogRc hnK0)
        (mul_nonneg (by norm_num) hnK0)
    have a2 : lNa ≤ lNa * ℓ := le_mul_of_one_le_right hlNa0 hℓ
    have a3 : K₁ * ℓ = 3 * nK * (nK * (κ * ℓ)) + lNa * ℓ + c * ℓ := by rw [hK₁]; ring
    rw [hKq', a3]; linarith
  have hP2 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq ≤ S2 * Kq := by
    rw [← sum_mul, hS2]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by have := hTnn m hm; linarith) hKq0
  have hℓz : ℓ * ℓ ^ (-(A + 1)) = z := by
    have h1 : ℓ ^ (1 + (-(A + 1))) = ℓ * ℓ ^ (-(A + 1)) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [hz, ← h1]; congr 1; ring
  have hb : ℓ * ℓ ^ (2 * c) ≤ x * z := by
    have h1 : ℓ * ℓ ^ (2 * c) = ℓ ^ (1 + 2 * c) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [h1, hx, hz]
    exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
  have hℓS2 : ℓ * S2 ≤ (2 * C1 + C0) * (x * z) := by
    have h1 := mul_le_mul_of_nonneg_left hS2le hℓ0.le
    have e : ℓ * (2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c)) =
        2 * C1 * x * (ℓ * ℓ ^ (-(A + 1))) + C0 * (ℓ * ℓ ^ (2 * c)) := by ring
    rw [e, hℓz] at h1
    have h2 := mul_le_mul_of_nonneg_left hb hC0.le
    linarith
  have hK2 : 0 ≤ K₁ + 2 * c := by linarith
  have hP23 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq + Real.log (U * U) * S2 ≤
      (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by
    have h1 : S2 * Kq ≤ S2 * (K₁ * ℓ) := mul_le_mul_of_nonneg_left hKqle hS2nn
    have h2 : Real.log (U * U) * S2 ≤ 2 * c * ℓ * S2 := mul_le_mul_of_nonneg_right hlogUU hS2nn
    have h3 := mul_le_mul_of_nonneg_left hℓS2 hK2
    have e : S2 * (K₁ * ℓ) + 2 * c * ℓ * S2 = (K₁ + 2 * c) * (ℓ * S2) := by ring
    have e' : (K₁ + 2 * c) * ((2 * C1 + C0) * (x * z)) =
        (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by ring
    linarith
  have hP1 : Real.log U * (((idealsNormLe K U).card : ℝ) * G) ≤
      c * C0 * wt * Kg ^ r * (x * z) := by
    have hbase : 2 * Cg * Real.log Rc + 1 ≤ Kg * ℓ := by
      have h1 : 2 * Cg * Real.log Rc ≤ 2 * Cg * (κ * ℓ) :=
        mul_le_mul_of_nonneg_left hlogRc (mul_nonneg (by norm_num) hCg)
      have e : Kg * ℓ = 2 * Cg * (κ * ℓ) + ℓ := by rw [hKg]; ring
      rw [e]; linarith
    have g1 : G ≤ wt * (Kg * ℓ) ^ r := by
      rw [hG]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase r) hwt0
    have hc3 : ℓ * U * ℓ ^ r ≤ x * z := by
      have h1 : ℓ * U * ℓ ^ r = ℓ ^ (1 + c + (r : ℝ)) := by
        rw [hUdef, ← Real.rpow_natCast ℓ r, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
          Real.rpow_one]
      rw [h1, hx, hz]
      exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
    have hcℓ : 0 ≤ c * ℓ := mul_nonneg hc.le hℓ0.le
    have hC0U : 0 ≤ C0 * U := mul_nonneg hC0.le hU0.le
    calc Real.log U * (((idealsNormLe K U).card : ℝ) * G)
        ≤ (c * ℓ) * ((C0 * U) * (wt * (Kg * ℓ) ^ r)) :=
          mul_le_mul hlogU (mul_le_mul hcardU g1 hG0 hC0U)
            (mul_nonneg (Nat.cast_nonneg _) hG0) hcℓ
      _ = c * C0 * wt * Kg ^ r * (ℓ * U * ℓ ^ r) := by rw [mul_pow]; ring
      _ ≤ c * C0 * wt * Kg ^ r * (x * z) :=
          mul_le_mul_of_nonneg_left hc3
            (mul_nonneg (mul_nonneg (mul_nonneg hc.le hC0.le) hwt0) (pow_nonneg hKg0 _))
  rw [← hS2] at hrest
  have hfin : C2 * x * z + (c * C0 * wt * Kg ^ r * (x * z)
      + (K₁ + 2 * c) * (2 * C1 + C0) * (x * z)) =
      (C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r) * x * z := by ring
  rw [← hfin, add_comm]
  refine add_le_add hbil (hrest.trans ?_)
  linarith
end ManinKP.Kai
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealClass ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma latticeIn_Sbox (S : Set (ι → ℝ)) {R' N' : ℤ} (h : R' ≤ N') :
    latticeIn (Sbox S R') N' = latticeIn S R' := by
  ext v
  rw [mem_latticeIn, mem_Sbox_cast, mem_latticeIn]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨fun j => (h1.1 j).trans h, h1⟩⟩
lemma typeI_radius_mono {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (θ : ι → ℝ) {R' N' : ℤ}
    (h : R' ≤ N') (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) :
    ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' R').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣 := by
  intro 𝔣 h𝔣 S'' hS''
  have := hT 𝔣 h𝔣 (Sbox S'' R') (convex_Sbox hS'' R')
  rwa [latticeIn_Sbox S'' h] at this
lemma inner_eq_zero_of_norm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) (θ : ι → ℝ) {𝔪 𝔢 : Ideal (𝓞 K)} {P : ℝ}
    (hP : 0 < P) (h𝔪 : P ≤ (Ideal.absNorm 𝔪 : ℝ))
    (h𝔢 : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K / P) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = 0 := by
  refine sum_eq_zero fun v hv => absurd ?_ h𝔢
  obtain ⟨hvl, hvs⟩ := mem_filter.mp hv
  rw [le_div_iff₀ hP]
  calc (Ideal.absNorm 𝔢 : ℝ) * P ≤ (Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔪 : ℝ) :=
        mul_le_mul_of_nonneg_left h𝔪 (Nat.cast_nonneg _)
    _ ≤ (Ideal.absNorm a : ℝ) * ((Ideal.absNorm 𝔢 : ℝ) * (Ideal.absNorm 𝔪 : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (one_le_absNorm ha)
    _ = (Ideal.absNorm (a * 𝔪 * 𝔢) : ℝ) := by
        rw [map_mul, map_mul]; push_cast; ring
    _ = (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) := by rw [hvs]
    _ ≤ C * (R : ℝ) ^ finrank ℚ K := hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hvl).1)
lemma exists_dyadic {P₀ x : ℝ} (J : ℕ) (h1 : P₀ ≤ x) (h2 : x < 2 ^ J * P₀) :
    ∃ j, j < J ∧ 2 ^ j * P₀ ≤ x ∧ x < 2 ^ (j + 1) * P₀ := by
  induction J with
  | zero =>
    rw [pow_zero, one_mul] at h2
    exact absurd h1 (not_le.mpr h2)
  | succ J ih =>
    by_cases h : x < 2 ^ J * P₀
    · obtain ⟨j, hj, h3, h4⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, h3, h4⟩
    · exact ⟨J, Nat.lt_succ_self J, not_lt.mp h, h2⟩
noncomputable def rad1 (K : Type*) [Field K] [NumberField K] (C₁ P : ℝ) : ℤ :=
  ⌈2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K)⌉
noncomputable def rad2 (K : Type*) [Field K] [NumberField K] (C₁ : ℝ) (R : ℤ)
    (P : ℝ) : ℤ :=
  ⌈C₁ * R / P ^ ((1 : ℝ) / finrank ℚ K)⌉
noncomputable def blockBound (K : Type*) [Field K] [NumberField K] (cκ : ℕ)
    (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ) (R : ℤ) (E : Finset (Ideal (𝓞 K))) (B : Ideal (𝓞 K) → ℂ)
    (T : Ideal (𝓞 K) → ℝ) (P : ℝ) : ℝ :=
  (C₄ * (2 * P) * (1 + Real.log (2 * P)) ^ 3) *
    ((Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * (rad2 K C₁ R P : ℝ)) + 1) ^ NumberField.Units.rank K) *
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P),
        ‖B 𝔢‖ ^ 2) *
    ((2 * (rad1 K C₁ P : ℝ) + 1) ^ cκ +
      (Nat.card (NumberField.Units.torsion K) *
        (2 * C₂ * Real.log (C₃ * ((2 * rad2 K C₁ R P : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K) *
      ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * rad2 K C₁ R P : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣)
theorem typeII_class_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0) (ha : a ≠ ⊥)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z) :
    ∃ (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ) (Cm : ℤ), 1 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 < C₄ ∧ 1 ≤ C₅ ∧ 1 ≤ C₆ ∧
      0 ≤ Cm ∧
      ∀ P₀ : ℝ, 1 ≤ P₀ → ∀ (J : ℕ) (R : ℤ), 1 ≤ R → ∀ N' : ℤ,
      (∀ j < J, Cm * rad1 K C₁ (2 ^ j * P₀) * (2 * rad2 K C₁ R (2 ^ j * P₀)) ≤ N') →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ P₀ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) < 2 ^ J * P₀ ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          J * ∑ j ∈ range J,
            blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
  obtain ⟨C₁, C₂, C₃, C₄, C₅, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hCm, h⟩ :=
    typeII_block_tau_sq_le hg0 hbc hb hc γ δ β m hm
  obtain ⟨C₆, hC₆, hnormβ⟩ := exists_absNorm_pt_le β
  refine ⟨C₁, C₂, C₃, C₄, C₅, C₆, Cm, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hCm, ?_⟩
  intro P₀ hP₀ J R hR N' hN' M hM E hE A B hA S hS θ T hT
  have hR0 : 0 ≤ R := by omega
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ j : ℕ, 𝔪 ∈ M →
      (j < J ∧ 2 ^ j * P₀ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) < 2 ^ (j + 1) * P₀) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨j, hj⟩ := exists_dyadic J (hM 𝔪 h𝔪).2.1 (hM 𝔪 h𝔪).2.2.1
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h𝔪⟩
  choose idx hidx using hex
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v)
    with hterm
  set F : ℕ → ℂ := fun j => ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j), ∑ 𝔢 ∈ E, term 𝔪 𝔢 with hF
  have hsplit : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ j ∈ range J, F j :=
    (sum_fiberwise_of_maps_to (fun 𝔪 h𝔪 => mem_range.mpr (hidx 𝔪 h𝔪).1) _).symm
  have hblock : ∀ j, j < J → ‖F j‖ ^ 2 ≤
      blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
    intro j hj
    set P : ℝ := 2 ^ j * P₀ with hPdef
    have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hP₀
    have hP0 : 0 < P := by linarith
    have hMj : ∀ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j),
        𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧
          Submodule.IsPrincipal (𝔪 * b) := by
      intro 𝔪 h𝔪
      obtain ⟨h𝔪M, hij⟩ := mem_filter.mp h𝔪
      have h1 := hidx 𝔪 h𝔪M
      rw [hij] at h1
      refine ⟨(hM 𝔪 h𝔪M).1, h1.2.1, ?_, (hM 𝔪 h𝔪M).2.2.2⟩
      have h2 : (2 : ℝ) ^ (j + 1) * P₀ = 2 * P := by rw [hPdef, pow_succ]; ring
      rw [h2] at h1
      exact h1.2.2.le
    have hFE : F j = ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j),
        ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P),
          term 𝔪 𝔢 := by
      refine sum_congr rfl fun 𝔪 h𝔪 => ?_
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      have hn : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P :=
        fun h' => hnot (mem_filter.mpr ⟨h𝔢, h'⟩)
      show A 𝔪 * B 𝔢 * _ = 0
      rw [inner_eq_zero_of_norm ha β hnormβ S hR0 θ hP0 (hMj 𝔪 h𝔪).2.1 hn, mul_zero]
    have hTj := typeI_radius_mono β θ (hN' j hj) T hT
    rw [hFE]
    exact h P hP R hR (rad1 K C₁ P) (rad2 K C₁ R P) (Int.le_ceil _) (Int.le_ceil _)
      (M.filter (fun 𝔪 => idx 𝔪 = j)) hMj
      (E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P))
      (fun 𝔢 h𝔢 => hE 𝔢 (mem_filter.mp h𝔢).1) A B
      (fun 𝔪 h𝔪 => hA 𝔪 (mem_filter.mp h𝔪).1) S hS θ T hTj
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ _
  rw [hsplit]
  calc ‖∑ j ∈ range J, F j‖ ^ 2 ≤ (∑ j ∈ range J, ‖F j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((range J).card : ℝ) * ∑ j ∈ range J, ‖F j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ J * ∑ j ∈ range J,
          blockBound K (Fintype.card κ) C₁ C₂ C₃ C₄ C₅ C₆ R E B T (2 ^ j * P₀) := by
        rw [card_range]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => hblock j (mem_range.mp hj)) (Nat.cast_nonneg _)
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIIdealCover ===
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]
theorem exists_class_cover : ∃ s : Finset (Ideal (𝓞 K)), (∀ b ∈ s, b ≠ ⊥) ∧
    ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b) := by
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    ClassGroup.mk0_surjective
  choose rep hrep using hrep
  refine ⟨Finset.univ.image (fun C => (rep C : Ideal (𝓞 K))), ?_, ?_⟩
  · intro b hb
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hb
    exact mem_nonZeroDivisors_iff_ne_zero.mp (rep C).2
  · intro 𝔪 h𝔪
    have h𝔪' : 𝔪 ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h𝔪
    refine ⟨rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹,
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    have hmul : 𝔪 * (rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹ : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
      mul_mem h𝔪' (rep _).2
    rw [← ClassGroup.mk0_eq_one_iff hmul]
    have e : (⟨_, hmul⟩ : (Ideal (𝓞 K))⁰) =
        ⟨𝔪, h𝔪'⟩ * rep (ClassGroup.mk0 ⟨𝔪, h𝔪'⟩)⁻¹ := rfl
    rw [e, map_mul, hrep, mul_inv_cancel]
variable {K}
theorem exists_class_data {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) :
    ∃ s : Finset (Ideal (𝓞 K)),
      (∀ b ∈ s, b ≠ ⊥ ∧ ∃ (c : Ideal (𝓞 K)) (g : 𝓞 K), c ≠ ⊥ ∧ g ≠ 0 ∧
        b * c = Ideal.span {g} * a) ∧
      ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b) := by
  obtain ⟨s, hs0, hs⟩ := exists_class_cover K
  refine ⟨s, fun b hb => ⟨hs0 b hb, ?_⟩, hs⟩
  obtain ⟨b', hb's, hprin⟩ := hs b (hs0 b hb)
  have hb'0 := hs0 b' hb's
  obtain ⟨g, hg⟩ := hprin.principal
  have hg' : b * b' = Ideal.span {g} := hg
  have hbb : b * b' ≠ ⊥ := mul_ne_zero (hs0 b hb) hb'0
  refine ⟨a * b', g, mul_ne_zero ha hb'0, ?_, ?_⟩
  · rintro rfl
    apply hbb
    rw [hg', Ideal.span_singleton_eq_bot]
  · rw [← hg', mul_comm a b', ← mul_assoc]
end ManinKP.Kai.TypeII
end

-- === MOD: Mathproof.Manin72Full.Kai.TypeIIFinalMain ===
section
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]
lemma root_facts {n : ℕ} (hn : 0 < n) {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ P ^ ((1 : ℝ) / n) ∧ (P ^ ((1 : ℝ) / n)) ^ n = P := by
  refine ⟨Real.one_le_rpow hP (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have : (1 : ℝ) / n * n = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [this, Real.rpow_one]
lemma fibre_factor_le {C₂ C₃ G : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hG : 1 ≤ G) (r : ℕ)
    {R x : ℝ} (hR : 1 ≤ R) (hx1 : 1 ≤ x) (hx : x ≤ 2 * G * R) :
    (2 * C₂ * Real.log (C₃ * x) + 1) ^ r ≤
      (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ r * (1 + Real.log R) ^ r := by
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hα0 : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  have h1 : 0 ≤ Real.log (C₃ * x) := Real.log_nonneg (by nlinarith)
  have h2 : Real.log (C₃ * x) ≤ Real.log (2 * C₃ * G) + Real.log R := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h3 : 0 ≤ C₂ * Real.log (2 * C₃ * G) * Real.log R := by positivity
  have h4 : C₂ * Real.log (C₃ * x) ≤ C₂ * (Real.log (2 * C₃ * G) + Real.log R) :=
    mul_le_mul_of_nonneg_left h2 hC₂
  nlinarith
lemma side_alg (a₀ P cL Q b₀ C₆ Rn c W : ℝ) (hP : P ≠ 0) :
    (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) * (c * Q * W) =
      cL * C₆ * c * Q ^ 2 * (a₀ * b₀ * Rn * W) := by
  field_simp
private lemma typeII_side_sq_block {a b : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (hκ : Fintype.card κ = finrank ℚ K)
    {C₁ C₂ C₃ C₅ C₆ G w cL c₇ K₁ Cs Rn Q X D₁ V a₀ b₀ : ℝ} {Cm R N' : ℤ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₅ : 0 ≤ C₅) (hC₆ : 1 ≤ C₆)
    (hCmR : (0 : ℝ) ≤ Cm) (hn : 0 < finrank ℚ K)
    (hw : w = (Nat.card (NumberField.Units.torsion K) : ℝ)) (hw0 : 0 ≤ w)
    (hGdef : G = C₁ + C₆) (hG : 2 ≤ G)
    (hcL : cL = w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K)
    (hcL0 : 0 ≤ cL) (hc₇ : c₇ = (7 * C₁) ^ finrank ℚ K) (hc₇0 : 0 ≤ c₇)
    (hK₁ : K₁ = cL * C₆ * (c₇ * C₆ + cL)) (hK₁0 : 0 ≤ K₁)
    (hCs0 : 1 ≤ Cs) (hCs1 : 6 * Cm * C₁ * G ≤ Cs) (hCs2 : C₅ * (2 * G) ^ finrank ℚ K ≤ Cs)
    (hR : 1 ≤ R) (hR0 : 0 ≤ R) (hRr : (1 : ℝ) ≤ R) (hRn : Rn = (R : ℝ) ^ finrank ℚ K) (hRn1 : 1 ≤ Rn)
    (hQ : Q = (1 + Real.log R) ^ NumberField.Units.rank K) (hQ1 : 1 ≤ Q)
    (hD₁ : 1 ≤ D₁) (hV : 1 ≤ V) (hN' : Cs * R ≤ (N' : ℝ))
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    (M E : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧ Submodule.IsPrincipal (𝔪 * b))
    (hE : ∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ))
    (A B : Ideal (𝓞 K) → ℂ)
    (hA : ∀ P : ℝ, 1 ≤ P →
      ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P)
    (hB : ∀ Y : ℝ, 1 ≤ Y →
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y)
    (S : Set (ι → ℝ)) (hS : Convex ℝ S) (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ)
    (hT0 : ∀ 𝔣, 0 ≤ T 𝔣)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    (Ttot : ℝ) (hTtot : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot)
    (hTtot0 : 0 ≤ Ttot) (hX : X = a₀ * b₀ * Rn * (Rn / V + Ttot)) (hX0 : 0 ≤ X)
    (h : ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * (R : ℝ) / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M' : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M', 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧ Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E' : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E', 𝔢 ≠ ⊥) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (S : Set (ι → ℝ)), Convex ℝ S →
      ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E', A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (∑ 𝔪 ∈ M', ‖A 𝔪‖ ^ 2) *
          ((Nat.card (NumberField.Units.torsion K) : ℝ) *
            (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K *
            ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2) *
          ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
            (Nat.card (NumberField.Units.torsion K) : ℝ) *
              (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣))
    (term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ)
    (hterm : term = fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
      ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v)) :
    ∀ P : ℝ, 1 ≤ P → D₁ ≤ P → P ≤ C₆ * Rn → ∀ M' : Finset (Ideal (𝓞 K)),
      M' ⊆ M → (∀ 𝔪 ∈ M', P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P) →
      ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
  intro P hP hD₁P hPZ M' hM'M hM'
  have hP0 : 0 < P := by linarith
  obtain ⟨hp1, hpn⟩ := root_facts hn hP
  set p : ℝ := P ^ ((1 : ℝ) / finrank ℚ K) with hp
  have hp0 : 0 < p := by linarith
  have hpR : p ≤ C₆ * R := by
    have h1 : p ^ finrank ℚ K ≤ (C₆ * R) ^ finrank ℚ K := by
      rw [hpn, mul_pow]
      calc P ≤ C₆ * Rn := hPZ
        _ ≤ C₆ ^ finrank ℚ K * Rn :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC₆ hn.ne') (by positivity)
        _ = C₆ ^ finrank ℚ K * (R : ℝ) ^ finrank ℚ K := by rw [hRn]
    exact (pow_le_pow_iff_left₀ hp0.le (by positivity) hn.ne').mp h1
  set R₁ : ℤ := ⌈2 * C₁ * p⌉ with hR₁
  set R₂ : ℤ := ⌈C₁ * R / p⌉ with hR₂
  have hR₁ge : 2 * C₁ * p ≤ (R₁ : ℝ) := Int.le_ceil _
  have hR₂ge : C₁ * R / p ≤ (R₂ : ℝ) := Int.le_ceil _
  have hC₁p : 1 ≤ C₁ * p := one_le_mul_of_one_le_of_one_le hC₁ hp1
  have hR₁le : (R₁ : ℝ) ≤ 3 * C₁ * p := by
    have := Int.ceil_lt_add_one (2 * C₁ * p)
    linarith
  have hR₁0 : (0 : ℝ) ≤ R₁ := le_trans (by positivity) hR₁ge
  have hR₂le : (R₂ : ℝ) ≤ G * R / p := by
    have h1 := Int.ceil_lt_add_one (C₁ * R / p)
    have h2 : 1 ≤ C₆ * R / p := (one_le_div hp0).mpr hpR
    have h3 : G * R / p = C₁ * R / p + C₆ * R / p := by rw [hGdef]; ring
    rw [h3]; linarith
  have hR₂pos : (1 : ℝ) ≤ R₂ := by
    have : (1 : ℤ) ≤ R₂ := Int.one_le_ceil_iff.mpr (by positivity)
    exact_mod_cast this
  have hGR0 : 0 ≤ G * R := by positivity
  have hR₂leGR : (R₂ : ℝ) ≤ G * R := hR₂le.trans (div_le_self hGR0 hp1)
  have hrad : Cm * R₁ * (2 * R₂) ≤ N' := by
    have h1 : (Cm : ℝ) * R₁ * (2 * R₂) ≤ Cm * (3 * C₁ * p) * (2 * (G * R / p)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR₁le hCmR)
        (mul_le_mul_of_nonneg_left hR₂le zero_le_two) (by linarith) (by positivity)
    have h2 : (Cm : ℝ) * (3 * C₁ * p) * (2 * (G * R / p)) = 6 * Cm * C₁ * G * R := by
      field_simp; ring
    have h3 : 6 * Cm * C₁ * G * R ≤ Cs * R := mul_le_mul_of_nonneg_right hCs1 (by linarith)
    have h4 : ((Cm * R₁ * (2 * R₂) : ℤ) : ℝ) ≤ (N' : ℝ) := by
      push_cast; linarith
    exact_mod_cast h4
  have hTj := typeI_radius_mono β θ hrad T hT
  have hM'full : ∀ 𝔪 ∈ M', 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧ Submodule.IsPrincipal (𝔪 * b) := fun 𝔪 h𝔪 =>
    ⟨(hM 𝔪 (hM'M h𝔪)).1, (hM' 𝔪 h𝔪).1, (hM' 𝔪 h𝔪).2, (hM 𝔪 (hM'M h𝔪)).2.2.2⟩
  set E' : Finset (Ideal (𝓞 K)) :=
    E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P) with hE'
  have hFE : ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E', term 𝔪 𝔢 := by
    refine sum_congr rfl fun 𝔪 h𝔪 => ?_
    symm
    refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
    have hne : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P :=
      fun h' => hnot (mem_filter.mpr ⟨h𝔢, h'⟩)
    rw [hterm]; dsimp only
    rw [inner_eq_zero_of_norm ha β hnormβ S hR0 θ hP0 (hM' 𝔪 h𝔪).1 hne, mul_zero]
  rw [hFE]
  by_cases hVP : C₆ * Rn / P < V
  · have hempty : E' = ∅ := by
      rw [hE', filter_eq_empty_iff]
      intro 𝔢 h𝔢 hle
      have := (hE 𝔢 h𝔢).2
      rw [← hRn] at hle
      linarith
    rw [hempty]
    simp only [sum_empty, sum_const_zero, norm_zero]
    have : 0 ≤ K₁ * Q ^ 2 * X := by positivity
    simpa using this
  · have hY : V ≤ C₆ * Rn / P := not_lt.mp hVP
    have hV0 : 0 < V := by linarith
    have hPV : P ≤ C₆ * Rn / V := by
      rw [le_div_iff₀ hV0]
      have := (le_div_iff₀ hP0).mp hY
      linarith
    have hmain := h P hP R hR R₁ R₂ hR₁ge hR₂ge M' hM'full E'
      (fun 𝔢 h𝔢 => (hE 𝔢 (mem_filter.mp h𝔢).1).1) A B S hS θ T hTj
    have f1 : ∑ 𝔪 ∈ M', ‖A 𝔪‖ ^ 2 ≤ a₀ * P := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (hA P hP)
      intro 𝔪 h𝔪
      exact mem_filter.mpr ⟨hM'M h𝔪, (hM' 𝔪 h𝔪).2⟩
    have f2 : ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ b₀ * (C₆ * Rn / P) := by rw [hE', ← hRn]; exact hB _ (hV.trans hY)
    have f2' : 0 ≤ ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have g1 : (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q := by
      rw [hQ]; exact fibre_factor_le hC₂ hC₃ (by linarith) _ hRr hR₂pos (by linarith)
    have g2 : (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q := by
      rw [hQ]; refine fibre_factor_le hC₂ hC₃ (by linarith) _ hRr ?_ ?_
      · push_cast; linarith
      · push_cast; linarith
    have L1 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        cL * Q := by
      calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
            mul_le_mul_of_nonneg_left g1 hw0
        _ = cL * Q := by rw [hcL]; ring
    have L2 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
        NumberField.Units.rank K ≤ cL * Q := by
      calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
            mul_le_mul_of_nonneg_left g2 hw0
        _ = cL * Q := by rw [hcL]; ring
    have hlog1 : 0 ≤ Real.log (C₃ * (R₂ : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC₃ hR₂pos)
    have hlog2 : 0 ≤ Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) := by
      apply Real.log_nonneg; push_cast
      exact one_le_mul_of_one_le_of_one_le hC₃ (by linarith)
    have L1' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K := by
      positivity
    have L2' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
        NumberField.Units.rank K := by positivity
    have f3 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ ≤ c₇ * (C₆ * Rn / V) := by
      rw [hκ]
      calc (2 * (R₁ : ℝ) + 1) ^ finrank ℚ K ≤ (7 * C₁ * p) ^ finrank ℚ K :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = c₇ * P := by rw [mul_pow, hpn, hc₇]
        _ ≤ c₇ * (C₆ * Rn / V) := mul_le_mul_of_nonneg_left hPV hc₇0
    have f4 : ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤ Ttot := by
      rw [← hRn] at hTtot
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (idealsNormLe_mono (by positivity) ?_) fun 𝔣 _ _ => hT0 𝔣) hTtot
      have h1 : ((2 * R₂ : ℤ) : ℝ) ≤ 2 * G * R / p := by
        push_cast; rw [mul_assoc, mul_div_assoc]; linarith
      have h2 : ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G) ^ finrank ℚ K * Rn / P := by
        calc ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G * R / p) ^ finrank ℚ K :=
              pow_le_pow_left₀ (by push_cast; linarith) h1 _
          _ = (2 * G) ^ finrank ℚ K * Rn / P := by rw [div_pow, mul_pow, hpn, hRn]
      calc C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K
          ≤ C₅ * ((2 * G) ^ finrank ℚ K * Rn / P) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = C₅ * (2 * G) ^ finrank ℚ K * Rn / P := by ring
        _ ≤ Cs * Rn / D₁ :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hCs2 (by positivity))
              (by linarith) hD₁P
    have hRV0 : 0 ≤ Rn / V := by positivity
    have f5 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
        w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K *
          ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
        (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) := by
      have h1 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K *
          ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
          cL * Q * Ttot :=
        mul_le_mul L2 f4 (sum_nonneg fun 𝔣 _ => hT0 𝔣) (by positivity)
      have h2 : c₇ * (C₆ * Rn / V) ≤ c₇ * C₆ * Q * (Rn / V) := by
        have : c₇ * (C₆ * Rn / V) = c₇ * C₆ * 1 * (Rn / V) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ1 (by positivity)) hRV0
      have h3 : 0 ≤ c₇ * C₆ * Q * Ttot := by positivity
      have h4 : 0 ≤ cL * Q * (Rn / V) := by positivity
      have h5 : (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) =
          c₇ * C₆ * Q * (Rn / V) + c₇ * C₆ * Q * Ttot + cL * Q * (Rn / V) + cL * Q * Ttot := by
        ring
      rw [h5]; linarith
    have f6 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K *
        ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ cL * Q * (b₀ * (C₆ * Rn / P)) :=
      mul_le_mul L1 f2 f2' (by positivity)
    have hfin : (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) *
        ((c₇ * C₆ + cL) * Q * (Rn / V + Ttot)) = K₁ * Q ^ 2 * X := by
      rw [hK₁, hX]; exact side_alg a₀ P cL Q b₀ C₆ Rn (c₇ * C₆ + cL) (Rn / V + Ttot) hP0.ne'
    rw [← hfin, hterm]
    rw [← hw] at hmain
    refine le_trans hmain ?_
    refine mul_le_mul (mul_le_mul f1 f6 (by positivity) (by positivity)) f5 ?_ (by positivity)
    have : 0 ≤ ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 :=
      sum_nonneg fun 𝔣 _ => hT0 𝔣
    positivity

private lemma typeII_side_sq_dyadic {a b : Ideal (𝓞 K)} (β : Basis ι ℤ a)
    {C₆ cJ K₁ Cs Rn Q X D₁ V a₀ b₀ : ℝ} {R : ℤ}
    (hC₆ : 1 ≤ C₆) (hlC₆ : 0 ≤ Real.log C₆)
    (hcJ : cJ = 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ))
    (hK₁0 : 0 ≤ K₁) (hCs3 : cJ ^ 2 * K₁ ≤ Cs)
    (hR : 1 ≤ R) (hRr : (1 : ℝ) ≤ R) (hl0 : 0 ≤ Real.log R)
    (hRn : Rn = (R : ℝ) ^ finrank ℚ K) (hRn1 : 1 ≤ Rn)
    (hQ : Q = (1 + Real.log R) ^ NumberField.Units.rank K) (hQ1 : 1 ≤ Q)
    (hD₁ : 1 ≤ D₁) (hD₁R : D₁ ≤ (R : ℝ) ^ finrank ℚ K)
    (M E : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧ Submodule.IsPrincipal (𝔪 * b))
    (A B : Ideal (𝓞 K) → ℂ) (S : Set (ι → ℝ)) (θ : ι → ℝ) (Ttot : ℝ)
    (hX : X = a₀ * b₀ * Rn * (Rn / V + Ttot)) (hX0 : 0 ≤ X)
    (term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ)
    (hterm : term = fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
      ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v))
    (hblock : ∀ P : ℝ, 1 ≤ P → D₁ ≤ P → P ≤ C₆ * Rn → ∀ M' : Finset (Ideal (𝓞 K)),
      M' ⊆ M → (∀ 𝔪 ∈ M', P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P) →
      ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ K₁ * Q ^ 2 * X) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by
  set mm : ℕ := ⌊C₆ * Rn / D₁⌋₊ with hmm
  have hD₁0 : 0 < D₁ := by linarith
  have hratio : 1 ≤ C₆ * Rn / D₁ := by
    rw [← hRn] at hD₁R; rw [one_le_div hD₁0]; nlinarith
  have hmm0 : mm ≠ 0 := (Nat.floor_pos.mpr hratio).ne'
  have hmmle : (mm : ℝ) ≤ C₆ * Rn / D₁ := Nat.floor_le (by linarith)
  set J : ℕ := Nat.log 2 mm + 1 with hJ
  have hJgt : C₆ * Rn < 2 ^ J * D₁ := by
    have h1 : mm < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) mm
    have h2 : C₆ * Rn / D₁ < (mm : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (mm : ℝ) + 1 ≤ (2 : ℝ) ^ J := by exact_mod_cast h1
    have h4 : C₆ * Rn / D₁ < (2 : ℝ) ^ J := by linarith
    exact (div_lt_iff₀ hD₁0).mp h4
  have hpowle : ∀ j, j < J → (2 : ℝ) ^ j * D₁ ≤ C₆ * Rn := by
    intro j hj
    have h1 : 2 ^ j ≤ mm :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hmm0)
    have h2 : (2 : ℝ) ^ j ≤ (mm : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ hD₁0).mp (h2.trans hmmle)
  have hJle : (J : ℝ) ≤ cJ * (1 + Real.log R) := by
    have h1 : (2 : ℝ) ^ Nat.log 2 mm ≤ C₆ * Rn := by
      have := hpowle (Nat.log 2 mm) (by omega)
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (Nat.log 2 mm)]
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 mm) ≤ Real.log (C₆ * Rn) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow] at h2
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ (Nat.log 2 mm : ℝ) := Nat.cast_nonneg _
    have h5 : (Nat.log 2 mm : ℝ) ≤ 2 * (Real.log C₆ + (finrank ℚ K : ℝ) * Real.log R) := by
      nlinarith
    have h6 : (J : ℝ) = (Nat.log 2 mm : ℝ) + 1 := by rw [hJ]; push_cast; ring
    have h7 : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
    rw [h6, hcJ]
    nlinarith [mul_nonneg hlC₆ hl0]
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ j : ℕ, 𝔪 ∈ M →
      (j < J ∧ 2 ^ j * D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) < 2 ^ (j + 1) * D₁) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨j, hj⟩ := exists_dyadic J (hM 𝔪 h𝔪).2.1 (lt_of_le_of_lt (by rw [← hRn] at hM; exact (hM 𝔪 h𝔪).2.2.1) hJgt)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h𝔪⟩
  choose idx hidx using hex
  set F : ℕ → ℂ := fun j => ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j), ∑ 𝔢 ∈ E, term 𝔪 𝔢 with hF
  have hsplit : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ j ∈ range J, F j :=
    (sum_fiberwise_of_maps_to (fun 𝔪 h𝔪 => mem_range.mpr (hidx 𝔪 h𝔪).1) _).symm
  have hFj : ∀ j, j < J → ‖F j‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
    intro j hj
    have hP : (1 : ℝ) ≤ 2 ^ j * D₁ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD₁
    have hDP : D₁ ≤ 2 ^ j * D₁ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    refine hblock (2 ^ j * D₁) hP hDP (hpowle j hj) _ (filter_subset _ _) ?_
    intro 𝔪 h𝔪
    obtain ⟨h𝔪M, hij⟩ := mem_filter.mp h𝔪
    have h1 := hidx 𝔪 h𝔪M
    rw [hij] at h1
    refine ⟨h1.2.1, ?_⟩
    have h2 : (2 : ℝ) ^ (j + 1) * D₁ = 2 * (2 ^ j * D₁) := by rw [pow_succ]; ring
    rw [h2] at h1
    exact h1.2.2.le
  rw [hterm] at hsplit
  rw [hsplit]
  have hKQX : 0 ≤ K₁ * Q ^ 2 * X := by positivity
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  calc ‖∑ j ∈ range J, F j‖ ^ 2 ≤ (∑ j ∈ range J, ‖F j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((range J).card : ℝ) * ∑ j ∈ range J, ‖F j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (J : ℝ) * ∑ j ∈ range J, K₁ * Q ^ 2 * X := by
        rw [card_range]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => hFj j (mem_range.mp hj)) hJ0
    _ = (J : ℝ) ^ 2 * (K₁ * Q ^ 2 * X) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (cJ * (1 + Real.log R)) ^ 2 * (K₁ * Q ^ 2 * X) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ0 hJle 2) hKQX
    _ = cJ ^ 2 * K₁ * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) := by
        rw [hQ, pow_add, pow_mul']; ring
    _ ≤ Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) :=
        mul_le_mul_of_nonneg_right hCs3 (by positivity)
    _ = _ := by rw [hX, hRn]; ring

private lemma typeII_side_sq_consts (K : Type*) [Field K] [NumberField K]
    {C₁ C₂ C₃ C₅ C₆ : ℝ} {Cm : ℤ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₅ : 0 ≤ C₅) (hC₆ : 1 ≤ C₆) (hCm : 0 ≤ Cm) :
    ∃ (w G cL cJ c₇ K₁ Cs : ℝ),
      w = (Nat.card (NumberField.Units.torsion K) : ℝ) ∧ 0 ≤ w ∧
      G = C₁ + C₆ ∧ 2 ≤ G ∧
      cL = w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K ∧ 0 ≤ cL ∧
      0 ≤ Real.log C₆ ∧
      cJ = 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ) ∧ 0 ≤ cJ ∧
      c₇ = (7 * C₁) ^ finrank ℚ K ∧ 0 ≤ c₇ ∧
      K₁ = cL * C₆ * (c₇ * C₆ + cL) ∧ 0 ≤ K₁ ∧
      1 ≤ Cs ∧ 6 * Cm * C₁ * G ≤ Cs ∧ C₅ * (2 * G) ^ finrank ℚ K ≤ Cs ∧ cJ ^ 2 * K₁ ≤ Cs := by
  have hCmR : (0 : ℝ) ≤ Cm := by exact_mod_cast hCm
  let w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ)
  have hw0 : 0 ≤ w := by positivity
  let G : ℝ := C₁ + C₆
  have hG : 2 ≤ G := by dsimp [G]; linarith
  have hαpos : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  let cL : ℝ := w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K
  have hcL0 : 0 ≤ cL := by dsimp [cL]; positivity
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  let cJ : ℝ := 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ)
  have hcJ0 : 0 ≤ cJ := by dsimp [cJ]; positivity
  let c₇ : ℝ := (7 * C₁) ^ finrank ℚ K
  have hc₇0 : 0 ≤ c₇ := by dsimp [c₇]; positivity
  let K₁ : ℝ := cL * C₆ * (c₇ * C₆ + cL)
  have hK₁0 : 0 ≤ K₁ := by dsimp [K₁]; positivity
  let Cs : ℝ := 1 + 6 * Cm * C₁ * G + C₅ * (2 * G) ^ finrank ℚ K + cJ ^ 2 * K₁
  have h1 : 0 ≤ 6 * (Cm : ℝ) * C₁ * G := by positivity
  have h2 : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
  have h3 : 0 ≤ cJ ^ 2 * K₁ := by positivity
  exact ⟨w, G, cL, cJ, c₇, K₁, Cs, rfl, hw0, rfl, hG, rfl, hcL0, hlC₆, rfl, hcJ0, rfl, hc₇0, rfl, hK₁0,
    by dsimp [Cs]; linarith, by dsimp [Cs]; linarith, by dsimp [Cs]; linarith, by dsimp [Cs]; linarith⟩

private lemma typeII_side_sq_step {a b : Ideal (𝓞 K)} (ha : a ≠ ⊥)
    (β : Basis ι ℤ a) (hκ : Fintype.card κ = finrank ℚ K)
    {C₁ C₂ C₃ C₅ C₆ w G cL cJ c₇ K₁ Cs : ℝ} {Cm : ℤ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₅ : 0 ≤ C₅) (hC₆ : 1 ≤ C₆) (hCmR : (0 : ℝ) ≤ Cm)
    (hn : 0 < finrank ℚ K)
    (hw : w = (Nat.card (NumberField.Units.torsion K) : ℝ)) (hw0 : 0 ≤ w)
    (hGdef : G = C₁ + C₆) (hG : 2 ≤ G)
    (hcL : cL = w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K) (hcL0 : 0 ≤ cL)
    (hlC₆ : 0 ≤ Real.log C₆) (hcJ : cJ = 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ))
    (hc₇ : c₇ = (7 * C₁) ^ finrank ℚ K) (hc₇0 : 0 ≤ c₇)
    (hK₁ : K₁ = cL * C₆ * (c₇ * C₆ + cL)) (hK₁0 : 0 ≤ K₁)
    (hCs0 : 1 ≤ Cs) (hCs1 : 6 * Cm * C₁ * G ≤ Cs) (hCs2 : C₅ * (2 * G) ^ finrank ℚ K ≤ Cs) (hCs3 : cJ ^ 2 * K₁ ≤ Cs)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    (h : ∀ P : ℝ, 1 ≤ P → ∀ R : ℤ, 1 ≤ R → ∀ R₁ R₂ : ℤ,
      2 * C₁ * P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₁ : ℝ) →
      C₁ * (R : ℝ) / P ^ ((1 : ℝ) / finrank ℚ K) ≤ (R₂ : ℝ) →
      ∀ M' : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M', 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧ Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E' : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E', 𝔢 ≠ ⊥) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (S : Set (ι → ℝ)), Convex ℝ S →
      ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ),
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' (Cm * R₁ * (2 * R₂))).filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
        ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E', A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          (∑ 𝔪 ∈ M', ‖A 𝔪‖ ^ 2) *
          ((Nat.card (NumberField.Units.torsion K) : ℝ) *
            (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K *
            ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2) *
          ((2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
            (Nat.card (NumberField.Units.torsion K) : ℝ) *
              (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K *
              ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣))
    (R : ℤ) (hR : 1 ≤ R) (D₁ : ℝ) (hD₁ : 1 ≤ D₁) (hD₁R : D₁ ≤ (R : ℝ) ^ finrank ℚ K)
    (V : ℝ) (hV : 1 ≤ V) (N' : ℤ) (hN' : Cs * R ≤ (N' : ℝ))
    (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧ Submodule.IsPrincipal (𝔪 * b))
    (E : Finset (Ideal (𝓞 K))) (hE : ∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ))
    (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hA : ∀ P : ℝ, 1 ≤ P → ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P)
    (hB : ∀ Y : ℝ, 1 ≤ Y → ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y)
    (S : Set (ι → ℝ)) (hS : Convex ℝ S) (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ) (hT0 : ∀ 𝔣, 0 ≤ T 𝔣)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    (Ttot : ℝ) (hTtot : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ^ 2 ≤
      Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  have hRn1 : 1 ≤ (R : ℝ) ^ finrank ℚ K := one_le_pow₀ hRr
  have hQ1 : 1 ≤ (1 + Real.log R) ^ NumberField.Units.rank K := one_le_pow₀ (by linarith)
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  have hX0 : 0 ≤ a₀ * b₀ * (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by positivity
  exact typeII_side_sq_dyadic (b := b) β hC₆ hlC₆ hcJ hK₁0 hCs3 hR hRr hl0 rfl hRn1 rfl hQ1 hD₁ hD₁R
    M E hM A B S θ Ttot rfl hX0 _ rfl
    (typeII_side_sq_block (b := b) ha β hκ hC₁ hC₂ hC₃ hC₅ hC₆ hCmR hn hw hw0 hGdef hG hcL hcL0
      hc₇ hc₇0 hK₁ hK₁0 hCs0 hCs1 hCs2 hR hR0 hRr rfl hRn1 rfl hQ1 hD₁ hV hN' ha₀ hb₀ hnormβ M E hM hE A B hA hB
      S hS θ T hT0 hT Ttot hTtot hTtot0 rfl hX0 h _ rfl)

theorem typeII_side_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0) (ha : a ≠ ⊥)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (hκ : Fintype.card κ = finrank ℚ K) {C₆ : ℝ} (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ V : ℝ, 1 ≤ V → ∀ N' : ℤ, Cs * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ), 0 ≤ a₀ → 0 ≤ b₀ →
        (∀ P : ℝ, 1 ≤ P →
          ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P) →
        (∀ Y : ℝ, 1 ≤ Y →
          ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by
  obtain ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, h⟩ :=
    typeII_block_sq_le hg0 hbc hb hc γ δ β m hm
  obtain ⟨w, G, cL, cJ, c₇, K₁, Cs, hw, hw0, hGdef, hG, hcL, hcL0, hlC₆, hcJ, _, hc₇, hc₇0, hK₁, hK₁0,
    hCs0, hCs1, hCs2, hCs3⟩ := typeII_side_sq_consts K hC₁ hC₂ hC₃ (by linarith : 0 ≤ C₅) hC₆ hCm
  exact ⟨Cs, hCs0, typeII_side_sq_step (b := b) ha β hκ hC₁ hC₂ hC₃ (by linarith : 0 ≤ C₅) hC₆ (by exact_mod_cast hCm)
    finrank_pos hw hw0 hGdef hG hcL hcL0 hlC₆ hcJ hc₇ hc₇0 hK₁ hK₁0 hCs0 hCs1 hCs2 hCs3 hnormβ h⟩
end ManinKP.Kai.TypeII
end
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def SideBound {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (b : Ideal (𝓞 K)) (C₆ Cs : ℝ) : Prop :=
  ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ V : ℝ, 1 ≤ V → ∀ N' : ℤ, Cs * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ), 0 ≤ a₀ → 0 ≤ b₀ →
        (∀ P : ℝ, 1 ≤ P →
          ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P) →
        (∀ Y : ℝ, 1 ≤ Y →
          ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)
lemma SideBound.mono {a : Ideal (𝓞 K)} {β : Basis ι ℤ a} {b : Ideal (𝓞 K)} {C₆ Cs Cs' : ℝ}
    (h1 : 1 ≤ Cs) (hle : Cs ≤ Cs') (H : SideBound β b C₆ Cs) : SideBound β b C₆ Cs' := by
  intro R hR D₁ hD₁ hD₁R V hV N' hN' M hM E hE A B a₀ b₀ ha₀ hb₀ hA hB S hS θ T hT0 hT Ttot hTtot
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hCs0 : 0 ≤ Cs := by linarith
  have hRn0 : (0 : ℝ) ≤ (R : ℝ) ^ finrank ℚ K := by positivity
  have hD0 : 0 < D₁ := by linarith
  have hV0 : 0 < V := by linarith
  have hsub : idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁) ⊆
      idealsNormLe K (Cs' * (R : ℝ) ^ finrank ℚ K / D₁) :=
    idealsNormLe_mono (div_nonneg (mul_nonneg hCs0 hRn0) hD0.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hRn0) hD0.le)
  have hT1 : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub fun 𝔣 _ _ => hT0 𝔣) hTtot
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hT1
  have h2 := H R hR D₁ hD₁ hD₁R V hV N'
    (le_trans (mul_le_mul_of_nonneg_right hle (by linarith)) hN') M hM E hE A B a₀ b₀ ha₀ hb₀
    hA hB S hS θ T hT0 hT Ttot hT1
  refine h2.trans ?_
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  have hW : 0 ≤ (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by positivity
  calc Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)
      = Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) := by ring
    _ ≤ Cs' * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) :=
        mul_le_mul_of_nonneg_right hle hW
    _ = _ := by ring
theorem exists_sideBound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C₆ : ℝ}
    (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    {b : Ideal (𝓞 K)} (hb : b ≠ ⊥)
    (hcg : ∃ (c : Ideal (𝓞 K)) (g : 𝓞 K), c ≠ ⊥ ∧ g ≠ 0 ∧ b * c = Ideal.span {g} * a) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ SideBound β b C₆ Cs := by
  obtain ⟨c, g, hc, hg0, hbc⟩ := hcg
  let γ := Ideal.selfBasis (RingOfIntegers.basis K) b hb
  let δ := Ideal.selfBasis (RingOfIntegers.basis K) c hc
  obtain ⟨m, hm⟩ := exists_mulDivCoord hg0 hbc.le γ δ β
  have hκ : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  exact typeII_side_sq_le hg0 ha hbc hb hc γ δ β m hm hκ hC₆ hnormβ
lemma exists_uniform_const {α : Type*} (s : Finset α) (Pr : α → ℝ → Prop)
    (hmono : ∀ b C C', 1 ≤ C → C ≤ C' → Pr b C → Pr b C')
    (h : ∀ b ∈ s, ∃ C, 1 ≤ C ∧ Pr b C) : ∃ C, 1 ≤ C ∧ ∀ b ∈ s, Pr b C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun b hb => by simp at hb⟩
  | insert x s hx ih =>
    obtain ⟨C₁, h1, hC₁⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    obtain ⟨C₂, h2, hC₂⟩ := h x (mem_insert_self x s)
    refine ⟨max C₁ C₂, le_max_of_le_left h1, fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact hmono _ _ _ h2 (le_max_right _ _) hC₂
    · exact hmono _ _ _ h1 (le_max_left _ _) (hC₁ b hb')
lemma moment_le {f : Ideal (𝓞 K) → ℝ} {C : ℝ}
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) :
    ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ C * Z * (1 + Real.log Z) ^ 3 := by
  calc ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ ∑ 𝔪 ∈ M, f 𝔪 ^ 2 :=
        sum_le_sum fun 𝔪 h𝔪 => pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2
    _ ≤ ∑ 𝔪 ∈ idealsNormLe K Z, f 𝔪 ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun 𝔪 h𝔪 => (mem_idealsNormLe (by linarith)).mpr (hM 𝔪 h𝔪))
          fun _ _ _ => sq_nonneg _
    _ ≤ _ := hf Z hZ
lemma moment_filter {f : Ideal (𝓞 K) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y), ‖A 𝔪‖ ^ 2 ≤
      C * (1 + Real.log Z) ^ 3 * Y := by
  have hX : 1 ≤ min Y Z := le_min hY hZ
  have h1 := moment_le hf hX (M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y))
    (fun 𝔪 h𝔪 => ⟨(hM 𝔪 (mem_filter.mp h𝔪).1).1,
      le_min (mem_filter.mp h𝔪).2 (hM 𝔪 (mem_filter.mp h𝔪).1).2⟩) A
    (fun 𝔪 h𝔪 => hA 𝔪 (mem_filter.mp h𝔪).1)
  refine h1.trans ?_
  have hl0 : 0 ≤ Real.log (min Y Z) := Real.log_nonneg hX
  have hl1 : Real.log (min Y Z) ≤ Real.log Z :=
    Real.log_le_log (by linarith) (min_le_right _ _)
  have h2 : (1 + Real.log (min Y Z)) ^ 3 ≤ (1 + Real.log Z) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : C * min Y Z ≤ C * Y := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
  calc C * min Y Z * (1 + Real.log (min Y Z)) ^ 3 ≤ C * Y * (1 + Real.log Z) ^ 3 :=
        mul_le_mul h3 h2 (by positivity) (by nlinarith)
    _ = _ := by ring
lemma log_sq_le_cube {l : ℝ} (hl : 0 ≤ l) : l ^ 2 ≤ (1 + l) ^ 3 := by
  nlinarith [pow_nonneg hl 3, pow_nonneg hl 2]
lemma absNorm_mul_le_of_inner {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) {𝔪 𝔢 : Ideal (𝓞 K)} {v : ι → ℤ}
    (hv : v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)) :
    (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K := by
  obtain ⟨hvl, hvs⟩ := mem_filter.mp hv
  calc (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)
      ≤ (Ideal.absNorm a : ℝ) * ((Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (one_le_absNorm ha)
    _ = (Ideal.absNorm (a * 𝔪 * 𝔢) : ℝ) := by
        rw [map_mul, map_mul]; push_cast; ring
    _ = (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) := by rw [hvs]
    _ ≤ C * (R : ℝ) ^ finrank ℚ K := hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hvl).1)
lemma inner_eq_zero_of_big {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) (θ : ι → ℝ) {𝔪 𝔢 : Ideal (𝓞 K)}
    (h : C * (R : ℝ) ^ finrank ℚ K < (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = 0 :=
  sum_eq_zero fun v hv => absurd (absNorm_mul_le_of_inner ha β hnorm S hR hv) (not_le.mpr h)
lemma sum_sum_add {α γ : Type*} (s : Finset α) (t : Finset γ) (x : α → ℝ) (y : γ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (x i + y j) = t.card * ∑ i ∈ s, x i + s.card * ∑ j ∈ t, y j := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
theorem typeII_classes_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {C₆ Cs : ℝ}
    (s : Finset (Ideal (𝓞 K)))
    (hcover : ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b))
    (hSide : ∀ b ∈ s, SideBound β b C₆ Cs)
    {R : ℤ} (hR : 1 ≤ R) {D₁ : ℝ} (hD₁ : 1 ≤ D₁) (hD₁R : D₁ ≤ (R : ℝ) ^ finrank ℚ K)
    {V : ℝ} (hV : 1 ≤ V) {N' : ℤ} (hN' : Cs * R ≤ (N' : ℝ))
    (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    (E : Finset (Ideal (𝓞 K))) (hE : ∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ))
    (A B : Ideal (𝓞 K) → ℂ) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hA : ∀ P : ℝ, 1 ≤ P →
      ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P)
    (hB : ∀ Y : ℝ, 1 ≤ Y →
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ)
    (hT0 : ∀ 𝔣, 0 ≤ T 𝔣)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    {Ttot : ℝ} (hTtot : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hBd2 : Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) ≤ Bd ^ 2) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ≤ s.card * Bd := by
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ b, 𝔪 ∈ M → (b ∈ s ∧ Submodule.IsPrincipal (𝔪 * b)) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨b, hb, hp⟩ := hcover 𝔪 (hM 𝔪 h𝔪).1
      exact ⟨b, fun _ => ⟨hb, hp⟩⟩
    · exact ⟨⊥, fun h' => absurd h' h𝔪⟩
  choose cls hcls using hex
  rw [← sum_fiberwise_of_maps_to (g := cls) (t := s) (fun 𝔪 h => (hcls 𝔪 h).1)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ s, ‖∑ 𝔪 ∈ M.filter (fun 𝔪 => cls 𝔪 = b), ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
          ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
            eK (ph θ v)‖ ≤ ∑ b ∈ s, Bd := by
        refine sum_le_sum fun b hb => ?_
        have h2 := hSide b hb R hR D₁ hD₁ hD₁R V hV N' hN' (M.filter (fun 𝔪 => cls 𝔪 = b))
          (fun 𝔪 h𝔪 => by
            obtain ⟨h1, h2⟩ := mem_filter.mp h𝔪
            refine ⟨(hM 𝔪 h1).1, (hM 𝔪 h1).2.1, (hM 𝔪 h1).2.2, ?_⟩
            rw [← h2]; exact (hcls 𝔪 h1).2)
          E hE A B a₀ b₀ ha₀ hb₀
          (fun P hP => le_trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) fun _ _ _ => by positivity) (hA P hP))
          hB S hS θ T hT0 hT Ttot hTtot
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd two_ne_zero).mp (h2.trans hBd2)
    _ = s.card * Bd := by rw [sum_const, nsmul_eq_mul]
lemma bd_bridge {Cs Ct c Lr mm W1 W2 Bd2 : ℝ} {k : ℕ} (hCs : 0 ≤ Cs) (hLr : 0 ≤ Lr)
    (hmm0 : 0 ≤ mm) (hmm : mm ≤ c * Lr ^ 6) (hW1 : 0 ≤ W1) (hW : W1 ≤ W2)
    (hCt : Cs * (2 * c) ≤ Ct) (h : Ct * Lr ^ (8 + k) * W2 ≤ Bd2) :
    Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Bd2 := by
  have h0 : 0 ≤ Cs * Lr ^ (2 + k) * 2 := by positivity
  have h1 : Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmm h0) hW hW1
      (mul_nonneg h0 (hmm0.trans hmm))
  have h2 : Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 = Cs * (2 * c) * (Lr ^ (8 + k) * W2) := by
    ring
  have h3 : Cs * (2 * c) * (Lr ^ (8 + k) * W2) ≤ Ct * (Lr ^ (8 + k) * W2) :=
    mul_le_mul_of_nonneg_right hCt (mul_nonneg (pow_nonneg hLr _) (hW1.trans hW))
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = Ct * Lr ^ (8 + k) * W2 := by ring
    _ ≤ _ := h
lemma lin_aux {x c n l : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hl : 0 ≤ l) (hx : x ≤ c + n * l) :
    1 + x ≤ (1 + c + n) * (1 + l) := by
  nlinarith [mul_nonneg hc hl]
lemma ab_le (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
lemma reassoc_bd (Cs L a b R W : ℝ) (k : ℕ) :
    Cs * L ^ (2 + k) * (2 * a) * b * R * W = Cs * L ^ (2 + k) * 2 * (a * b) * (R * W) := by
  ring
lemma reassoc_bd' (Cs L a b R W : ℝ) (k : ℕ) :
    Cs * L ^ (2 + k) * (2 * b) * a * R * W = Cs * L ^ (2 + k) * 2 * (a * b) * (R * W) := by
  ring
theorem typeII_total_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → ∀ N' : ℤ, Ct * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)), (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
        (∀ 𝔢 ∈ E, ‖B 𝔢‖ ≤ vonMangoldtK 𝔢) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Ct * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
      ∀ Bd : ℝ, 0 ≤ Bd →
        Ct * (1 + Real.log R) ^ (8 + 2 * NumberField.Units.rank K) * (R : ℝ) ^ finrank ℚ K *
          ((R : ℝ) ^ finrank ℚ K / V + (R : ℝ) ^ finrank ℚ K / U + Ttot) ≤ Bd ^ 2 →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ≤
          Ct * Bd + Ct * (1 + Real.log R) ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
  obtain ⟨C₆, hC₆, hnormβ⟩ := exists_absNorm_pt_le β
  obtain ⟨s, hs, hcover⟩ := exists_class_data ha
  obtain ⟨Cs, hCs1, hSide⟩ := exists_uniform_const s (fun b C => SideBound β b C₆ C)
    (fun b C C' h1 hle H => SideBound.mono h1 hle H)
    (fun b hb => exists_sideBound ha β hC₆ hnormβ (hs b hb).1 (hs b hb).2)
  obtain ⟨Cτ, hCτ, hτ⟩ := exists_sum_tauK_sq_le K
  obtain ⟨CΛ, hCΛ, hΛ0⟩ := exists_sum_vonMangoldtK_sq_le K
  have hΛ : ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2 ≤ CΛ * X * (1 + Real.log X) ^ 3 := by
    intro X hX
    refine (hΛ0 X hX).trans ?_
    exact mul_le_mul_of_nonneg_left (log_sq_le_cube (Real.log_nonneg hX)) (by positivity)
  obtain ⟨Cc, hCc, hcard⟩ := exists_card_idealsNormLe_le K
  obtain ⟨Cf, Cf', hCf, hCf', hfib⟩ := exists_typeII_fibre β
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  set w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ) with hw
  clear_value w
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set cZ : ℝ := 1 + Real.log C₆ + (finrank ℚ K : ℝ) with hcZ
  clear_value cZ
  have hnn : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hcZ1 : 1 ≤ cZ := by rw [hcZ]; linarith
  have hlf : 0 ≤ Real.log (2 * Cf') := Real.log_nonneg (by linarith)
  set cW : ℝ := w * (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K
    with hcW
  clear_value cW
  have hcW0 : 0 ≤ cW := by rw [hcW]; positivity
  set c₁ : ℝ := Cs * (2 * (Cτ * CΛ * cZ ^ 6)) with hc₁
  clear_value c₁
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  set c₃ : ℝ := cW * Cc * (Cτ + CΛ) * cZ ^ 3 with hc₃
  clear_value c₃
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  set Ct : ℝ := 1 + Cs + c₁ + c₃ + 2 * (s.card : ℝ) with hCt
  clear_value Ct
  have hsc : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hCt1 : 1 ≤ Ct := by rw [hCt]; linarith
  have hCtCs : Cs ≤ Ct := by rw [hCt]; linarith
  have hCtc₁ : c₁ ≤ Ct := by rw [hCt]; linarith
  have hCtc₃ : c₃ ≤ Ct := by rw [hCt]; linarith
  have hCts : 2 * (s.card : ℝ) ≤ Ct := by rw [hCt]; linarith
  refine ⟨Ct, hCt1, ?_⟩
  intro R hR D₁ hD₁ hD₁R U V hU hV N' hN' M hM E hE A B hA hB S hS θ T hT0 hT Ttot hTtot Bd hBd
    hBd2
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  have hRn1 : 1 ≤ Rn := one_le_pow₀ hRr
  set Lr : ℝ := 1 + Real.log R with hLr
  clear_value Lr
  have hLr1 : 1 ≤ Lr := by rw [hLr]; linarith
  set Z : ℝ := C₆ * Rn with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hC₆ hRn1
  have hD0 : 0 < D₁ := by linarith
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  have hlogZ : 1 + Real.log Z ≤ cZ * Lr := by
    rw [hZ, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow, hcZ, hLr]
    exact lin_aux hlC₆ hnn hl0 le_rfl
  have hlogZ0 : 0 ≤ 1 + Real.log Z := by have := Real.log_nonneg hZ1; linarith
  set mτ : ℝ := Cτ * (1 + Real.log Z) ^ 3 with hmτ
  set mΛ : ℝ := CΛ * (1 + Real.log Z) ^ 3 with hmΛ
  clear_value mτ mΛ
  have hmτ0 : 0 ≤ mτ := by rw [hmτ]; positivity
  have hmΛ0 : 0 ≤ mΛ := by rw [hmΛ]; positivity
  have hmm : mτ * mΛ ≤ Cτ * CΛ * cZ ^ 6 * Lr ^ 6 := by
    have h1 : (1 + Real.log Z) ^ 6 ≤ (cZ * Lr) ^ 6 := pow_le_pow_left₀ hlogZ0 hlogZ 6
    have h2 : mτ * mΛ = Cτ * CΛ * (1 + Real.log Z) ^ 6 := by rw [hmτ, hmΛ]; ring
    rw [h2]
    calc Cτ * CΛ * (1 + Real.log Z) ^ 6 ≤ Cτ * CΛ * (cZ * Lr) ^ 6 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hTsub : ∑ 𝔣 ∈ idealsNormLe K (Cs * Rn / D₁), T 𝔣 ≤ Ttot := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (idealsNormLe_mono (by positivity) ?_)
      fun 𝔣 _ _ => hT0 𝔣) hTtot
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCtCs (by positivity)) hD0.le
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  have hN's : Cs * R ≤ (N' : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCtCs (by linarith)) hN'
  have hBd2' : Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * (Rn * (Rn / V + Rn / U + Ttot)) ≤
      Bd ^ 2 := by
    calc _ = Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * Rn * (Rn / V + Rn / U + Ttot) := by
          ring
      _ ≤ _ := hBd2
  set I : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 =>
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) with hI
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 * I 𝔪 𝔢 with hterm
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ≤ _
  have hzero : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ →
      ¬ ((Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z) → term 𝔪 𝔢 = 0 := by
    intro 𝔪 𝔢 h𝔪 h𝔢 hnot
    have h1 := one_le_absNorm h𝔪
    have h2 := one_le_absNorm h𝔢
    have hbig : C₆ * (R : ℝ) ^ finrank ℚ K <
        (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) := by
      by_contra hcon
      replace hcon := not_lt.mp hcon
      apply hnot
      constructor
      · calc (Ideal.absNorm 𝔪 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_right (by linarith) h2
          _ ≤ Z := hcon
      · calc (Ideal.absNorm 𝔢 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_left (by linarith) h1
          _ ≤ Z := hcon
    show A 𝔪 * B 𝔢 * I 𝔪 𝔢 = 0
    have : I 𝔪 𝔢 = 0 := inner_eq_zero_of_big ha β hnormβ S hR0 θ hbig
    rw [this, mul_zero]
  set M0 : Finset (Ideal (𝓞 K)) := M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Z) with hM0
  set E0 : Finset (Ideal (𝓞 K)) := E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Z) with hE0
  have hcut : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
    have h1 : ∀ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
      intro 𝔪 h𝔪
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 h𝔢).1 fun hh => hnot (mem_filter.mpr ⟨h𝔢, hh.2⟩)
    rw [sum_congr rfl h1]
    symm
    refine sum_subset (filter_subset _ _) fun 𝔪 h𝔪 hnot => ?_
    refine sum_eq_zero fun 𝔢 h𝔢 => ?_
    exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 (mem_filter.mp h𝔢).1).1
      fun hh => hnot (mem_filter.mpr ⟨h𝔪, hh.1⟩)
  set Mb : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMb
  set Ms : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => ¬ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMs
  set Eb : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEb
  set Es : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => ¬ D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEs
  have hsplit : ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 =
      ∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 + (∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 +
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢) := by
    rw [← sum_add_distrib,
      ← sum_filter_add_sum_filter_not M0 (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ))]
    congr 1
    refine sum_congr rfl fun 𝔪 _ => ?_
    exact (sum_filter_add_sum_filter_not E0 (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) _).symm
  have hM0mem : ∀ 𝔪 ∈ M0, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧
      ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM 𝔪 (mem_filter.mp h).1).1, (hM 𝔪 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hA 𝔪 (mem_filter.mp h).1⟩
  have hE0mem : ∀ 𝔢 ∈ E0, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ) ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z ∧
      ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 := fun 𝔢 h =>
    ⟨(hE 𝔢 (mem_filter.mp h).1).1, (hE 𝔢 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hB 𝔢 (mem_filter.mp h).1⟩
  have hW1 : 0 ≤ Rn * (Rn / V + Ttot) := by positivity
  have hW2 : 0 ≤ Rn * (Rn / U + Ttot) := by positivity
  have hRU : 0 ≤ Rn / U := by positivity
  have hRV : 0 ≤ Rn / V := by positivity
  have hP1 : ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hV hN's Mb
      (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
      E0 (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.1⟩) A B
      (a₀ := 2 * mτ) (b₀ := mΛ) (by positivity) hmΛ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCτ.le hτ hZ1 Mb
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mτ * P := by rw [hmτ]; ring
    · intro Y hY
      rw [hmΛ]; exact moment_filter hCΛ.le hΛ hZ1 E0
        (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 h).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW1
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / V + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        (by rw [← hc₁]; exact hCtc₁) hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / V + Ttot)) := by rw [hLr]; exact reassoc_bd _ _ _ _ _ _ _
        _ ≤ _ := this
  have hP2 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    have hswap : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 = ∑ 𝔢 ∈ Eb, ∑ 𝔪 ∈ Ms, B 𝔢 * A 𝔪 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔢 * 𝔪),
          eK (ph θ v) := by
      rw [sum_comm]
      refine sum_congr rfl fun 𝔢 _ => sum_congr rfl fun 𝔪 _ => ?_
      show A 𝔪 * B 𝔢 * ∑ v ∈ (latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = _
      rw [mul_right_comm a 𝔪 𝔢, mul_comm (A 𝔪) (B 𝔢)]
    rw [hswap]
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hU hN's Eb
      (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
      Ms (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.1⟩)
      B A (a₀ := 2 * mΛ) (b₀ := mτ) (by positivity) hmτ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCΛ.le hΛ hZ1 Eb
        (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mΛ * P := by rw [hmΛ]; ring
    · intro Y hY
      rw [hmτ]; exact moment_filter hCτ.le hτ hZ1 Ms
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW2
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / U + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        (by rw [← hc₁]; exact hCtc₁) hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / U + Ttot)) := by rw [hLr]; exact reassoc_bd' _ _ _ _ _ _ _
        _ ≤ _ := this
  set Wf : ℝ := w * (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K with hWf
  clear_value Wf
  have hWf0 : 0 ≤ Wf := by
    have : 0 ≤ Real.log (Cf' * (R : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCf' hRr)
    rw [hWf]; positivity
  have hWfle : Wf ≤ cW * Lr ^ NumberField.Units.rank K := by
    have := fibre_factor_le hCf hCf' (le_refl (1 : ℝ)) (NumberField.Units.rank K) hRr hRr
      (by linarith : (R : ℝ) ≤ 2 * 1 * R)
    have h9 : (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K := by rw [hLr]; simpa using this
    calc Wf ≤ w * ((2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K) := by rw [hWf]; exact mul_le_mul_of_nonneg_left h9 hw0
      _ = _ := by rw [hcW]; ring
  have hIle : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ → ‖I 𝔪 𝔢‖ ≤ Wf := by
    intro 𝔪 𝔢 h𝔪 h𝔢
    have h1 : ‖I 𝔪 𝔢‖ ≤ (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_eK]
    have h2 : (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) ≤
        (((boxZ R : Finset (ι → ℤ)).filter
          (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _
        (fun v hv => mem_boxZ.mpr (mem_latticeIn.mp hv).1))
    rw [hWf]; exact h1.trans (h2.trans (hfib R hR (a * 𝔪 * 𝔢) (mul_ne_zero (mul_ne_zero ha h𝔪) h𝔢)))
  have hMsmem : ∀ 𝔪 ∈ Ms, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ D₁ ∧ ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2⟩
  have hEsmem : ∀ 𝔢 ∈ Es, 𝔢 ≠ ⊥ ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ D₁ ∧ ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 :=
    fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2⟩
  have hlD0 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁
  set L3 : ℝ := (1 + Real.log D₁) ^ 3 with hL3
  clear_value L3
  have hL3le : L3 ≤ cZ ^ 3 * Lr ^ 3 := by
    have h1 : Real.log D₁ ≤ (finrank ℚ K : ℝ) * Real.log R := by
      have := Real.log_le_log hD0 hD₁R
      rwa [Real.log_pow] at this
    have h2 : 1 + Real.log D₁ ≤ cZ * Lr := by
      rw [hcZ, hLr]; exact lin_aux hlC₆ hnn hl0 (by linarith)
    rw [hL3, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 3
  have hL30 : 0 ≤ L3 := by rw [hL3]; positivity
  have hAs : ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 ≤ Cτ * D₁ * L3 := by
    rw [hL3]; exact moment_le hτ hD₁ Ms (fun 𝔪 h => ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩) A
      (fun 𝔪 h => (hMsmem 𝔪 h).2.2)
  have hBs : ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤ CΛ * D₁ * L3 := by
    rw [hL3]; exact moment_le hΛ hD₁ Es (fun 𝔢 h => ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩) B
      (fun 𝔢 h => (hEsmem 𝔢 h).2.2)
  have hcardM : (Ms.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔪 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩)
  have hcardE : (Es.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔢 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩)
  have hAs0 : 0 ≤ ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hBs0 : 0 ≤ ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hP3 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
      c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
    have h1 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔪 h𝔪 => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔢 h𝔢 => ?_)
      show ‖A 𝔪 * B 𝔢 * I 𝔪 𝔢‖ ≤ _
      rw [norm_mul, norm_mul]
      have hi := hIle 𝔪 𝔢 (hMsmem 𝔪 h𝔪).1 (hEsmem 𝔢 h𝔢).1
      have h3 : ‖A 𝔪‖ * ‖B 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 := by
        exact ab_le _ _
      calc ‖A 𝔪‖ * ‖B 𝔢‖ * ‖I 𝔪 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 * Wf :=
            mul_le_mul h3 hi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) =
        Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := by
      rw [← sum_sum_add, mul_sum]
      refine sum_congr rfl fun 𝔪 _ => ?_
      rw [mul_sum]
    have h4 : (Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 + (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤
        Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3) :=
      add_le_add (mul_le_mul hcardE hAs hAs0 (by positivity))
        (mul_le_mul hcardM hBs hBs0 (by positivity))
    have hr3 : Lr ^ NumberField.Units.rank K * Lr ^ 3 ≤ Lr ^ (NumberField.Units.rank K + 4) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hLr1 (by omega)
    calc ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖
        ≤ Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := h1.trans h2.le
      _ ≤ Wf / 2 * (Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Wf * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) := by ring
      _ ≤ cW * Lr ^ NumberField.Units.rank K * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) :=
          mul_le_mul_of_nonneg_right hWfle (by positivity)
      _ ≤ cW * Lr ^ NumberField.Units.rank K *
            (Cc * (Cτ + CΛ) * D₁ ^ 2 * (cZ ^ 3 * Lr ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h5 : Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by
            have : 0 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by positivity
            linarith
          exact mul_le_mul h5 hL3le hL30 (by positivity)
      _ = c₃ * (Lr ^ NumberField.Units.rank K * Lr ^ 3) * D₁ ^ 2 := by rw [hc₃]; ring
      _ ≤ c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3 hc₃0) (by positivity)
  rw [hcut, hsplit]
  have hfin1 : (s.card : ℝ) * Bd + (s.card : ℝ) * Bd ≤ Ct * Bd := by
    have := mul_le_mul_of_nonneg_right hCts hBd
    linarith
  have hfin2 : c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 ≤
      Ct * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtc₃ (by positivity))
      (by positivity)
  calc _ ≤ ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ + (‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ +
        ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith
end ManinKP.Kai.TypeII
end
section
namespace ManinKP.Kai.TypeII
open ManinKP.PrimeAP3 NumberField Module Finset
open scoped Classical
lemma majorArc_rescale {ι : Type*} [Fintype ι] {L L' N N' : ℝ} {θ : ι → ℝ} (hL : L' ≤ L)
    (hLN : L' / N' ≤ L / N) (h : MajorArc L' N' θ) : MajorArc L N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  exact ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans hLN⟩
lemma exists_log_rpow_le (g : ℝ) : ∃ N₂ : ℝ, ∀ N, N₂ ≤ N → Real.log N ^ g ≤ N / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop g zero_lt_one).bound (half_pos one_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h
  refine ⟨max N₂ 1, fun N hN => ?_⟩
  have h1 := hN₂ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < N)]
    at h1
  have := le_abs_self (Real.log N ^ g)
  linarith
lemma rpow_fact1 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(2 * A + (e : ℝ))) = (l ^ (-A)) ^ 2 := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl, ← Real.rpow_natCast (l ^ (-A)) 2,
    ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  ring
lemma rpow_fact2 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(A + (e : ℝ))) = l ^ (-A) := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl]
  congr 1
  ring
section Majorant
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma exists_typeI_majorant {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (θ : ι → ℝ) (N' : ℤ) (Uw : ℝ)
    (T₀ : Ideal (𝓞 K) → ℝ)
    (h₀ : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts (N' : ℝ) S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T₀ d) :
    ∃ T : Ideal (𝓞 K) → ℝ, (∀ 𝔣, 0 ≤ T 𝔣) ∧
      (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
        ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) ∧
      ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 = ∑ 𝔣 ∈ idealsNormLe K Uw, T₀ 𝔣 := by
  have key : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (latticeIn S N').filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T₀ d := by
    intro d hd S hS
    have := h₀ d hd S hS
    rw [boxPts_one_zero, Int.floor_intCast] at this
    simpa only [eK_eq_eC, ph_eq_dot] using this
  refine ⟨fun 𝔣 => if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else
    ((latticeIn (Set.univ : Set (ι → ℝ)) N').card : ℝ), ?_, ?_, ?_⟩
  · intro 𝔣
    show 0 ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact le_trans (norm_nonneg _) (key 𝔣 h Set.univ convex_univ)
    · positivity
  · intro 𝔣 h𝔣 S'' hS''
    show _ ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact key 𝔣 h S'' hS''
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), ‖eK (ph θ v)‖ =
          (((latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a)).card : ℝ) := by
        simp [norm_eK]
      rw [h1]
      have h2 : (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a) ⊆
          latticeIn (Set.univ : Set (ι → ℝ)) N' := fun v hv =>
        mem_latticeIn.mpr ⟨(mem_latticeIn.mp (mem_filter.mp hv).1).1, Set.mem_univ _⟩
      exact_mod_cast card_le_card h2
  · exact sum_congr rfl fun 𝔣 h => by simp [h]
end Majorant
theorem typeIIFinal_of_wide (hW : TypeICountWide) : TypeIIFinal := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  have hn : Fintype.card ι = finrank ℚ K := card_eq_finrank_Q β ha
  have hn0 : 0 < finrank ℚ K := finrank_pos
  obtain ⟨Ct, hCt1, hTot⟩ := typeII_total_le ha β
  have hCt0 : 0 ≤ Ct := by linarith only [hCt1]
  set e₁ : ℕ := 8 + 2 * NumberField.Units.rank K with he₁
  set e₃ : ℕ := NumberField.Units.rank K + 4 with he₃
  have he₁0 : (0 : ℝ) ≤ (e₁ : ℝ) := Nat.cast_nonneg _
  have he₃0 : (0 : ℝ) ≤ (e₃ : ℝ) := Nat.cast_nonneg _
  set A₁ : ℝ := 2 * A + (e₁ : ℝ) with hA₁def
  set g : ℝ := A + (e₃ : ℝ) with hgdef
  have hA₁ : 0 < A₁ := by rw [hA₁def]; linarith only [hA, he₁0]
  have hg : 0 < g := by rw [hgdef]; linarith only [hA, he₃0]
  obtain ⟨B₁, C₁, N₁, hB₁, H⟩ := hW K CK hCK a ha β hβ A₁ hA₁ (g + 2) (by linarith only [hg])
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le g
  set k : ℕ := ⌈Ct⌉₊ with hkdef
  have hk : Ct ≤ (k : ℝ) := Nat.le_ceil Ct
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := hCt1.trans hk
  have h2A : (0 : ℝ) < (2 : ℝ) ^ A₁ := Real.rpow_pos_of_pos two_pos _
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B₁ := Real.rpow_pos_of_pos two_pos _
  have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ g := Real.one_le_rpow one_le_two hg.le
  set τ₁ : ℝ := |C₁| * (k : ℝ) ^ finrank ℚ K * (2 : ℝ) ^ A₁ with hτ₁
  have hτ₁0 : 0 ≤ τ₁ := by rw [hτ₁]; positivity
  set Kb : ℝ := Ct * 2 ^ e₁ * (2 + τ₁) with hKb
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  set q : ℝ := (2 : ℝ) ^ g * Ct ^ 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  set L₀ : ℝ := 2 + 2 * (2 : ℝ) ^ B₁ + 4 * q with hL₀
  refine ⟨B₁ + 1, A₁, Ct * Real.sqrt Kb + Ct * 2 ^ e₃,
    max (max 4 (k : ℝ)) (max (2 * N₁) (max (Real.exp L₀) N₂)), by linarith only [hB₁], hA₁, ?_⟩
  intro N hN U V hU hV X S hS θ hθ
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNk : (k : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₁ : 2 * N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNexp : Real.exp L₀ ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith only [hN4]
  set l : ℝ := Real.log N with hl
  have hlL : L₀ ≤ l := (Real.le_log_iff_exp_le hN0).mpr hNexp
  have hl2 : 2 ≤ l := by rw [hL₀] at hlL; linarith only [hlL, h2B, hq0]
  have hlB : 2 * (2 : ℝ) ^ B₁ ≤ l := by rw [hL₀] at hlL; linarith only [hlL, hq0]
  have hlq : 4 * q ≤ l := by rw [hL₀] at hlL; linarith only [hlL, h2B]
  have hl0 : 0 < l := by linarith only [hl2]
  have hlogg : l ^ g ≤ N / 2 := hN₂ N hNN₂
  set R : ℤ := ⌊N⌋ with hRdef
  have hRle : (R : ℝ) ≤ N := Int.floor_le N
  have hRgt : N - 1 < (R : ℝ) := Int.sub_one_lt_floor N
  have hRhalf : N / 2 ≤ (R : ℝ) := by linarith only [hRgt, hN4]
  have hRr1 : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hRhalf, hN4]
  have hR : 1 ≤ R := by exact_mod_cast hRr1
  have hlR_le : Real.log R ≤ l := Real.log_le_log (by linarith only [hRr1]) hRle
  have hlR_ge : l / 2 ≤ Real.log R := by
    have h1 : Real.log (N / 2) ≤ Real.log R := Real.log_le_log (by linarith only [hN0]) hRhalf
    rw [Real.log_div (by linarith only [hN0]) (by norm_num)] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith only [h1, h2, hl2, hl]
  set N' : ℤ := (k : ℤ) * R with hN'def
  have hN'eq : (N' : ℝ) = (k : ℝ) * (R : ℝ) := by rw [hN'def]; push_cast; ring
  have hN'ge : (R : ℝ) ≤ (N' : ℝ) := by rw [hN'eq]; nlinarith only [hk1, hRr1]
  have hN'le : (N' : ℝ) ≤ N * N := by
    rw [hN'eq]; exact mul_le_mul hNk hRle (by linarith only [hRr1, hN0]) (by linarith only [hRr1, hN0])
  have hN'0 : (0 : ℝ) < (N' : ℝ) := by linarith only [hRr1, hN'ge]
  set y : ℝ := Real.log (N' : ℝ) with hy
  have hy_ge : l / 2 ≤ y := hlR_ge.trans (Real.log_le_log (by linarith only [hRr1]) hN'ge)
  have hy_le : y ≤ 2 * l := by
    have := Real.log_le_log hN'0 hN'le
    rw [Real.log_mul hN0.ne' hN0.ne'] at this
    linarith only [this, hy, hl]
  have hy0 : 0 < y := by linarith only [hy_ge, hl0]
  have hminor : ¬ MajorArc (y ^ B₁) (N' : ℝ) θ := by
    intro hmaj
    apply hθ
    have hyB : y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := by
      rw [← Real.mul_rpow (by norm_num) hl0.le]
      exact Real.rpow_le_rpow hy0.le hy_le hB₁.le
    have hlB1 : l ^ (B₁ + 1) = l ^ B₁ * l := by rw [Real.rpow_add hl0, Real.rpow_one]
    have hlB0 : 0 ≤ l ^ B₁ := Real.rpow_nonneg hl0.le _
    refine majorArc_rescale ?_ ?_ hmaj
    · rw [hlB1]
      calc y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := hyB
        _ = l ^ B₁ * (2 : ℝ) ^ B₁ := by ring
        _ ≤ l ^ B₁ * l := mul_le_mul_of_nonneg_left (by linarith only [hlB, h2B]) hlB0
    · rw [div_le_div_iff₀ hN'0 hN0]
      calc y ^ B₁ * N ≤ (2 : ℝ) ^ B₁ * l ^ B₁ * N := mul_le_mul_of_nonneg_right hyB hN0.le
        _ = l ^ B₁ * (2 * (2 : ℝ) ^ B₁) * (N / 2) := by ring
        _ ≤ l ^ B₁ * l * (N' : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlB hlB0) (hRhalf.trans hN'ge)
              (by linarith only [hN0]) (mul_nonneg hlB0 hl0.le)
        _ = l ^ (B₁ + 1) * (N' : ℝ) := by rw [hlB1]
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  set Nn : ℝ := N ^ finrank ℚ K with hNn
  have hRn0 : 0 < Rn := by rw [hRn]; positivity
  have hNn0 : 0 ≤ Nn := by rw [hNn]; positivity
  have hRnR : (R : ℝ) ≤ Rn := le_self_pow₀ hRr1 hn0.ne'
  have hRnN : Rn ≤ Nn := pow_le_pow_left₀ (by linarith only [hRr1]) hRle _
  have hlg1 : 1 ≤ l ^ g := Real.one_le_rpow (by linarith only [hl2]) hg.le
  have hlg0 : 0 < l ^ g := by linarith only [hlg1]
  have hgRn : l ^ g ≤ Rn := by linarith only [hlogg, hRhalf, hRnR]
  set D2 : ℝ := Rn * l ^ (-g) with hD2
  have hD2eq : D2 = Rn / l ^ g := by rw [hD2, Real.rpow_neg hl0.le, div_eq_mul_inv]
  have hD2ge : 1 ≤ D2 := by rw [hD2eq, one_le_div hlg0]; exact hgRn
  have hD2le : D2 ≤ Rn := by rw [hD2eq]; exact div_le_self hRn0.le hlg1
  set D₁ : ℝ := Real.sqrt D2 with hD₁def
  have hD₁ : 1 ≤ D₁ := by
    rw [hD₁def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD2ge
  have hD₁sq : D₁ ^ 2 = D2 := Real.sq_sqrt (by linarith only [hD2ge])
  have hD₁R : D₁ ≤ Rn := by nlinarith only [hD₁sq, hD₁, hD2le]
  have hD₁0 : 0 < D₁ := by linarith only [hD₁]
  set Uw : ℝ := Ct * Rn / D₁ with hUwdef
  have hUw : Uw ^ 2 ≤ (N' : ℝ) ^ Fintype.card ι * y ^ (g + 2) := by
    rw [hn]
    have h1 : Uw ^ 2 = Rn * (Ct ^ 2 * l ^ g) := by
      rw [hUwdef, div_pow, hD₁sq, hD2eq]
      field_simp
    have h2 : Rn ≤ (N' : ℝ) ^ finrank ℚ K := pow_le_pow_left₀ (by linarith only [hRr1]) hN'ge _
    have h3 : Ct ^ 2 * l ^ g ≤ y ^ (g + 2) := by
      rw [Real.rpow_add hy0, Real.rpow_two]
      have h4 : (l / 2) ^ g ≤ y ^ g := Real.rpow_le_rpow (by linarith only [hl0]) hy_ge hg.le
      rw [Real.div_rpow hl0.le (by norm_num)] at h4
      have a1 : (l / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith only [hl0]) hy_ge 2
      have a2 : q ≤ (l / 2) ^ 2 := by nlinarith only [hlq, hl2]
      have h5 : (2 : ℝ) ^ g * Ct ^ 2 ≤ y ^ 2 := a2.trans a1
      have h2g0 : (0 : ℝ) < (2 : ℝ) ^ g := by linarith only [h2g]
      calc Ct ^ 2 * l ^ g = l ^ g / (2 : ℝ) ^ g * ((2 : ℝ) ^ g * Ct ^ 2) := by field_simp
        _ ≤ y ^ g * y ^ 2 := mul_le_mul h4 h5 hq0 (Real.rpow_nonneg hy0.le _)
    rw [h1]
    exact mul_le_mul h2 h3 (mul_nonneg (sq_nonneg _) hlg0.le) (by positivity)
  have hN₁N' : N₁ ≤ (N' : ℝ) := by linarith only [hNN₁, hRhalf, hN'ge]
  obtain ⟨T₀, h₀, hsum⟩ := H (N' : ℝ) hN₁N' Uw hUw θ hminor
  obtain ⟨T, hT0, hT, hTsum⟩ := exists_typeI_majorant β θ N' Uw T₀ h₀
  set Ttot : ℝ := ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 with hTtot
  have hTtot0 : 0 ≤ Ttot := sum_nonneg fun 𝔣 _ => hT0 𝔣
  have hlA₁0 : 0 < l ^ (-A₁) := Real.rpow_pos_of_pos hl0 _
  have hlA0 : 0 < l ^ (-A) := Real.rpow_pos_of_pos hl0 _
  have hTtotle : Ttot ≤ τ₁ * Nn * l ^ (-A₁) := by
    rw [hTsum]
    refine hsum.trans ?_
    rw [hn]
    have h1 : (N' : ℝ) ^ finrank ℚ K ≤ (k : ℝ) ^ finrank ℚ K * Nn := by
      rw [hNn, ← mul_pow]
      refine pow_le_pow_left₀ hN'0.le ?_ _
      rw [hN'eq]; exact mul_le_mul_of_nonneg_left hRle (by linarith only [hk1])
    have h2 : y ^ (-A₁) ≤ (2 : ℝ) ^ A₁ * l ^ (-A₁) := by
      have h3 := Real.rpow_le_rpow_of_nonpos (by linarith only [hl0] : (0 : ℝ) < l / 2) hy_ge
        (by linarith only [hA₁] : -A₁ ≤ 0)
      rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) A₁,
        div_inv_eq_mul] at h3
      linarith only [h3]
    have hy1 : 0 ≤ y ^ (-A₁) := Real.rpow_nonneg hy0.le _
    have hN'n : 0 ≤ (N' : ℝ) ^ finrank ℚ K := by positivity
    calc C₁ * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁)
        ≤ |C₁| * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hN'n) hy1
      _ ≤ |C₁| * ((k : ℝ) ^ finrank ℚ K * Nn) * ((2 : ℝ) ^ A₁ * l ^ (-A₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 hy1 (by positivity)
      _ = τ₁ * Nn * l ^ (-A₁) := by rw [hτ₁]; ring
  have hU1 : 1 ≤ U := (Real.one_le_rpow (by linarith only [hl2]) hA₁.le).trans hU
  have hV1 : 1 ≤ V := (Real.one_le_rpow (by linarith only [hl2]) hA₁.le).trans hV
  set Bd : ℝ := Real.sqrt Kb * (Nn * l ^ (-A)) with hBd
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  have hBdsq : Bd ^ 2 = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by
    rw [hBd, mul_pow, Real.sq_sqrt hKb0, mul_pow]; ring
  have hLr : 1 + Real.log R ≤ 2 * l := by linarith only [hlR_le, hl2]
  have hLr0 : 0 ≤ 1 + Real.log R := by linarith only [hlR_ge, hl0]
  have hpow : ∀ e : ℕ, (1 + Real.log R) ^ e ≤ 2 ^ e * l ^ e := fun e => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLr0 hLr _
  have hBd2 : Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot) ≤ Bd ^ 2 := by
    have hV' : Rn / V ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hV
    have hU' : Rn / U ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hU
    have h2 : Rn / V + Rn / U + Ttot ≤ (2 + τ₁) * (Nn * l ^ (-A₁)) := by
      have : (2 + τ₁) * (Nn * l ^ (-A₁)) =
          Nn * l ^ (-A₁) + Nn * l ^ (-A₁) + τ₁ * Nn * l ^ (-A₁) := by ring
      rw [this]; linarith only [hV', hU', hTtotle]
    have h3 : 0 ≤ Rn / V + Rn / U + Ttot := by
      have hv : 0 ≤ Rn / V := div_nonneg hRn0.le (by linarith only [hV1])
      have : 0 ≤ Rn / U := div_nonneg hRn0.le (by linarith only [hU1])
      exact add_nonneg (add_nonneg hv this) hTtot0
    have hpw : l ^ e₁ * l ^ (-A₁) = (l ^ (-A)) ^ 2 := rpow_fact1 hl0 A e₁
    have hle1 : 0 ≤ l ^ e₁ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot)
        ≤ Ct * (2 ^ e₁ * l ^ e₁) * Nn * ((2 + τ₁) * (Nn * l ^ (-A₁))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₁) hCt0) hRnN hRn0.le
            (by positivity)) h2 h3 (by positivity)
      _ = Kb * Nn ^ 2 * (l ^ e₁ * l ^ (-A₁)) := by rw [hKb]; ring
      _ = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by rw [hpw]
      _ = Bd ^ 2 := hBdsq.symm
  have hmain := hTot R hR D₁ hD₁ hD₁R U V hU1 hV1 N'
    (by rw [hN'eq]; exact mul_le_mul_of_nonneg_right hk (by linarith only [hRr1]))
    ((idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)))
    (fun 𝔪 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    ((idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)))
    (fun 𝔢 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    (fun 𝔪 => ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ))
    (fun 𝔢 => ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ))
    (fun 𝔪 h => typeII_coeff_A_le U (by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2))
    (fun 𝔢 h => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (typeII_coeff_B_nonneg V 𝔢)]
      exact typeII_coeff_B_le V 𝔢)
    S hS θ T hT0 hT Ttot le_rfl Bd hBd0 hBd2
  refine hmain.trans ?_
  have htriv : Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2 ≤ Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := by
    rw [hD₁sq]
    have hpw : l ^ e₃ * l ^ (-g) = l ^ (-A) := rpow_fact2 hl0 A e₃
    have hlg' : 0 ≤ l ^ (-g) := Real.rpow_nonneg hl0.le _
    have hle3 : 0 ≤ l ^ e₃ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₃ * D2 ≤ Ct * (2 ^ e₃ * l ^ e₃) * (Nn * l ^ (-g)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₃) hCt0)
            (mul_le_mul_of_nonneg_right hRnN hlg') (by rw [hD2]; exact mul_nonneg hRn0.le hlg') (by positivity)
      _ = Ct * 2 ^ e₃ * (Nn * (l ^ e₃ * l ^ (-g))) := by ring
      _ = _ := by rw [hpw]
  rw [hn]
  calc Ct * Bd + Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2
      ≤ Ct * Bd + Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := add_le_add le_rfl htriv
    _ = (Ct * Real.sqrt Kb + Ct * 2 ^ e₃) * N ^ finrank ℚ K * l ^ (-A) := by rw [hBd]; ring
theorem typeIIFinal : TypeIIFinal := typeIIFinal_of_wide typeICountWide
end ManinKP.Kai.TypeII
end
end

section
namespace OMA_hilbert10_R2_H3_R1_H2
theorem cramerTripleLower_proved : ManinKP.PrimeAP3.CramerTripleLower :=
  ManinKP.PrimeAP3.cramerTripleLower_of_count fun K _ _ _ _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ => by
    obtain ⟨c₀, C, N₀, h0, h⟩ :=
      ManinKP.PrimeAP3.sieveTripleLower K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
    refine ⟨c₀, C, N₀, h0, fun N hN Q hQ2 hQ => (h N hN Q hQ2 hQ).trans_eq ?_⟩
    congr 3

theorem kaiCor92U2_of_box (hP : ManinKP.Kai.BoxPNTError) : ManinKP.PrimeAP3.KaiCor92U2 :=
  ManinKP.Kai.kaiCor92U2_of_arcs hP ManinKP.Kai.cramerBoxCount
    (ManinKP.Kai.minorArcPrimeBound_of_typeII ManinKP.Kai.TypeII.typeIIFinal)
    ManinKP.Kai.cramerMinorArc
end OMA_hilbert10_R2_H3_R1_H2
end

theorem OMA.solution :
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2_H3_R1.H2 :=
  fun hP => ManinKP.PrimeAP3.primeAP3NumberField_of_strongCore
    (ManinKP.PrimeAP3.circleMethodCoreStrong_of_kai
      (OMA_hilbert10_R2_H3_R1_H2.kaiCor92U2_of_box hP)
      OMA_hilbert10_R2_H3_R1_H2.cramerTripleLower_proved)

