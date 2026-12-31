import OMAReductions.R_mo_510034_R2

/-
# Proof of `mo-510034.R2.H1`: Base-Three Fermat Quotient Harmonic Sum Identity

For any prime `q ≥ 5` satisfying `3 ^ (q - 1) ≡ 1 [MOD q ^ 2]`, we prove
`∑ y ∈ Ico 1 q with y % 3 = q % 3, (y : ZMod q)⁻¹ = 0`
using Eisenstein's / Lerch's elementary Fermat quotient identity:
1. Write `3 * x = a x + q * b x` with `a x = (3 * x) % q` and `b x = (3 * x) / q` for
   `x ∈ Ico 1 q`, and expand `∏ (a x + q * b x) ≡ (∏ a x) + q * ∑ b x * ∏_{y ≠ x} a y [MOD q ^ 2]`.
2. Since `a` permutes `Ico 1 q` and `3 ^ (q - 1) ≡ 1 [MOD q ^ 2]`, dividing by `q` and then by
   `(3 : ZMod q)⁻¹ * (∏ x ∈ Ico 1 q, (x : ZMod q)) ≠ 0` yields `∑ b x * x⁻¹ = 0` in `ZMod q`.
3. Splitting by `b x ∈ {0, 1, 2}` and applying `x ↦ q - x` gives `S₁ = 0` and `S₂ = -S₀`, hence
   `-2 * S₀ = 0` and `S₀ = ∑_{3x < q} x⁻¹ = 0`.
4. The bijection `x ↦ q - 3 * x` identifies `{y ∈ Ico 1 q | y % 3 = q % 3}` with `{x ∈ Ico 1 q | 3 * x < q}`
   and scales each term by `(-3 : ZMod q)⁻¹`, yielding `0`.
-/

namespace OMA.Mo510034R2H1

open Finset

private lemma prod_add_mul_modEq {α : Type*} [DecidableEq α] (s : Finset α)
    (a b : α → ℕ) (q : ℕ) :
    (∏ x ∈ s, (a x + q * b x)) ≡
      (∏ x ∈ s, a x) + q * ∑ x ∈ s, b x * (∏ y ∈ s.erase x, a y) [MOD q ^ 2] := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx,
      Finset.erase_insert hx]
    have hmul : (a x + q * b x) * (∏ y ∈ s, (a y + q * b y)) ≡
        (a x + q * b x) * ((∏ y ∈ s, a y) + q * ∑ y ∈ s, b y * ∏ z ∈ s.erase y, a z)
        [MOD q ^ 2] :=
      Nat.ModEq.mul_left _ ih
    refine hmul.trans ?_
    have hsum : ∑ y ∈ s, b y * ∏ z ∈ (insert x s).erase y, a z =
        a x * ∑ y ∈ s, b y * ∏ z ∈ s.erase y, a z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : y ≠ x := fun h => hx (h ▸ hy)
      rw [Finset.erase_insert_of_ne hxy.symm,
        Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring
    rw [hsum]
    have hexp :
        (a x + q * b x) * ((∏ y ∈ s, a y) + q * ∑ y ∈ s, b y * ∏ z ∈ s.erase y, a z) =
        (a x * (∏ y ∈ s, a y) +
          q * (b x * (∏ y ∈ s, a y) + a x * ∑ y ∈ s, b y * ∏ z ∈ s.erase y, a z)) +
        q ^ 2 * (b x * ∑ y ∈ s, b y * ∏ z ∈ s.erase y, a z) := by
      ring
    rw [hexp, Nat.ModEq, Nat.add_mul_mod_self_left]

private lemma zmod_natCast_sub {q x : ℕ} (hx : x ≤ q) :
    ((q - x : ℕ) : ZMod q) = -(x : ZMod q) := by
  have h : ((q - x : ℕ) : ZMod q) + (x : ZMod q) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hx, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h

theorem r2_h1 : OMA.R_mo_510034_R2.H1 := by
  intro q hq hq5 hfermat
  have : Fact q.Prime := ⟨hq⟩
  have hq_pos : 0 < q := hq.pos
  have h3_not_dvd : ¬ (3 ∣ q) := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h1 | h3
    · omega
    · omega
  have hq_not_dvd_3 : ¬ (q ∣ 3) := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have hq_not_dvd_2 : ¬ (q ∣ 2) := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have h3_ne : (3 : ZMod q) ≠ 0 := by
    intro h
    exact hq_not_dvd_3 ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h))
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq_not_dvd_2 ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h))
  let s : Finset ℕ := Finset.Ico 1 q
  let a : ℕ → ℕ := fun x => (3 * x) % q
  let b : ℕ → ℕ := fun x => (3 * x) / q
  have ha_mem : ∀ x ∈ s, a x ∈ s := by
    intro x hx
    simp only [s, Finset.mem_Ico] at hx ⊢
    refine ⟨?_, Nat.mod_lt _ hq_pos⟩
    by_contra hlt
    dsimp only [a] at hlt
    have h0 : (3 * x) % q = 0 := by omega
    have hdvd : q ∣ 3 * x := Nat.dvd_of_mod_eq_zero h0
    rcases hq.dvd_mul.mp hdvd with hq3 | hqx
    · exact hq_not_dvd_3 hq3
    · have := Nat.le_of_dvd (by omega : 0 < x) hqx
      omega
  have ha_inj : Set.InjOn a (s : Set ℕ) := by
    intro x hx y hy hxy
    simp only [s, Finset.mem_coe, Finset.mem_Ico] at hx hy
    have hcast : ((3 * x : ℕ) : ZMod q) = ((3 * y : ℕ) : ZMod q) := by
      dsimp only [a] at hxy
      rw [← ZMod.natCast_mod (3 * x) q, ← ZMod.natCast_mod (3 * y) q, hxy]
    push_cast at hcast
    have hxy_z : (x : ZMod q) = (y : ZMod q) := mul_left_cancel₀ h3_ne hcast
    have hv := congrArg ZMod.val hxy_z
    rwa [ZMod.val_natCast_of_lt hx.2, ZMod.val_natCast_of_lt hy.2] at hv
  have ha_img : s.image a = s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ha_mem x hx
    · rw [Finset.card_image_of_injOn ha_inj]
  let P : ℕ := ∏ x ∈ s, x
  have hP_eq : ∏ x ∈ s, a x = P := by
    dsimp only [P]
    conv_rhs => rw [← ha_img]
    rw [Finset.prod_image (fun x hx y hy h => ha_inj hx hy h)]
  have hprod_3x : ∏ x ∈ s, (a x + q * b x) = 3 ^ (q - 1) * P := by
    have h1 : ∀ x ∈ s, a x + q * b x = 3 * x := fun x _ => Nat.mod_add_div (3 * x) q
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  let S : ℕ := ∑ x ∈ s, b x * (∏ y ∈ s.erase x, a y)
  have hmod_S : P + 0 ≡ P + q * S [MOD q ^ 2] := by
    have h1 : P ≡ 3 ^ (q - 1) * P [MOD q ^ 2] := by
      simpa using hfermat.symm.mul_right P
    have h2 : 3 ^ (q - 1) * P ≡ P + q * S [MOD q ^ 2] := by
      rw [← hprod_3x, ← hP_eq]
      exact prod_add_mul_modEq s a b q
    simpa using h1.trans h2
  have hq_dvd_S : q ∣ S := by
    have h0 : 0 ≡ q * S [MOD q ^ 2] := Nat.ModEq.add_left_cancel' P hmod_S
    have hd2 : q ^ 2 ∣ q * S := Nat.dvd_of_mod_eq_zero h0.symm
    rw [sq] at hd2
    exact (Nat.mul_dvd_mul_iff_left hq_pos).mp hd2
  have hS_zmod : (S : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff S q).mpr hq_dvd_S
  have hP_ne : (P : ZMod q) ≠ 0 := by
    simp only [P, Nat.cast_prod]
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    simp only [s, Finset.mem_Ico] at hx
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff x q).mp h0
    have := Nat.le_of_dvd (by omega : 0 < x) hd
    omega
  have hsum_b_inv : ∑ x ∈ s, (b x : ZMod q) * (x : ZMod q)⁻¹ = 0 := by
    have hterm : ∀ x ∈ s,
        (b x : ZMod q) * (∏ y ∈ s.erase x, (a y : ZMod q)) =
        ((P : ZMod q) * (3 : ZMod q)⁻¹) * ((b x : ZMod q) * (x : ZMod q)⁻¹) := by
      intro x hx
      have hax : (a x : ZMod q) = (3 : ZMod q) * (x : ZMod q) := by
        dsimp only [a]
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      have hx_ne : (x : ZMod q) ≠ 0 := by
        simp only [s, Finset.mem_Ico] at hx
        intro h0
        have := Nat.le_of_dvd (by omega : 0 < x) ((ZMod.natCast_eq_zero_iff x q).mp h0)
        omega
      have hmul : (a x : ZMod q) * (∏ y ∈ s.erase x, (a y : ZMod q)) = (P : ZMod q) := by
        rw [Finset.mul_prod_erase s (fun y => (a y : ZMod q)) hx, ← Nat.cast_prod, hP_eq]
      have hprod_erase : ∏ y ∈ s.erase x, (a y : ZMod q) =
          (P : ZMod q) * (3 : ZMod q)⁻¹ * (x : ZMod q)⁻¹ := by
        have hax_ne : (a x : ZMod q) ≠ 0 := by
          rw [hax]
          exact mul_ne_zero h3_ne hx_ne
        apply mul_left_cancel₀ hax_ne
        rw [hmul, hax]
        field_simp
      rw [hprod_erase]
      ring
    have hfactor : ((P : ZMod q) * (3 : ZMod q)⁻¹) *
        (∑ x ∈ s, (b x : ZMod q) * (x : ZMod q)⁻¹) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm]
      simpa [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod] using hS_zmod
    have hc_ne : (P : ZMod q) * (3 : ZMod q)⁻¹ ≠ 0 := mul_ne_zero hP_ne (inv_ne_zero h3_ne)
    exact (mul_eq_zero.mp hfactor).resolve_left hc_ne
  let s₀ : Finset ℕ := s.filter (fun x => 3 * x < q)
  let s₁ : Finset ℕ := s.filter (fun x => q < 3 * x ∧ 3 * x < 2 * q)
  let s₂ : Finset ℕ := s.filter (fun x => 2 * q < 3 * x)
  have hsplit : (∑ x ∈ s₁, (x : ZMod q)⁻¹) + 2 * (∑ x ∈ s₂, (x : ZMod q)⁻¹) = 0 := by
    rw [Finset.mul_sum, ← hsum_b_inv]
    have h1 : ∑ x ∈ s₁, (x : ZMod q)⁻¹ =
        ∑ x ∈ s, if q < 3 * x ∧ 3 * x < 2 * q then (x : ZMod q)⁻¹ else 0 :=
      Finset.sum_filter _ _
    have h2 : ∑ x ∈ s₂, 2 * (x : ZMod q)⁻¹ =
        ∑ x ∈ s, if 2 * q < 3 * x then 2 * (x : ZMod q)⁻¹ else 0 :=
      Finset.sum_filter _ _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [s, Finset.mem_Ico] at hx
    have hne1 : 3 * x ≠ q := fun h => h3_not_dvd ⟨x, h.symm⟩
    have hne2 : 3 * x ≠ 2 * q := fun h => by
      have : 3 ∣ 2 * q := ⟨x, h.symm⟩
      rcases (Nat.prime_three.dvd_mul).mp this with h32 | h3q
      · omega
      · exact h3_not_dvd h3q
    by_cases hc0 : 3 * x < q
    · have hb0 : b x = 0 := Nat.div_eq_of_lt hc0
      simp [hb0, show ¬ (q < 3 * x ∧ 3 * x < 2 * q) by omega, show ¬ (2 * q < 3 * x) by omega]
    · by_cases hc1 : 3 * x < 2 * q
      · have hb1 : b x = 1 :=
          Nat.div_eq_of_lt_le (by omega : 1 * q ≤ 3 * x) (by omega : 3 * x < (1 + 1) * q)
        simp [hb1, show q < 3 * x ∧ 3 * x < 2 * q by omega, show ¬ (2 * q < 3 * x) by omega]
      · have hb2 : b x = 2 :=
          Nat.div_eq_of_lt_le (by omega : 2 * q ≤ 3 * x) (by omega : 3 * x < (2 + 1) * q)
        simp [hb2, show ¬ (q < 3 * x ∧ 3 * x < 2 * q) by omega, show 2 * q < 3 * x by omega]
  have hS1_zero : ∑ x ∈ s₁, (x : ZMod q)⁻¹ = 0 := by
    have hneg : ∑ x ∈ s₁, (x : ZMod q)⁻¹ = -(∑ x ∈ s₁, (x : ZMod q)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun x _ => q - x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [s₁, s, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        omega
      · intro x hx y hy hxy
        simp only [s₁, s, Finset.mem_filter, Finset.mem_Ico] at hx hy
        omega
      · intro y hy
        simp only [s₁, s, Finset.mem_filter, Finset.mem_Ico] at hy
        exact ⟨q - y, by simp only [s₁, s, Finset.mem_filter, Finset.mem_Ico]; omega, by omega⟩
      · intro x hx
        simp only [s₁, s, Finset.mem_filter, Finset.mem_Ico] at hx
        rw [zmod_natCast_sub (by omega : x ≤ q), inv_neg, neg_neg]
    have h2S1 : (2 : ZMod q) * (∑ x ∈ s₁, (x : ZMod q)⁻¹) = 0 := by
      calc (2 : ZMod q) * (∑ x ∈ s₁, (x : ZMod q)⁻¹)
          = (∑ x ∈ s₁, (x : ZMod q)⁻¹) + (∑ x ∈ s₁, (x : ZMod q)⁻¹) := two_mul _
        _ = (∑ x ∈ s₁, (x : ZMod q)⁻¹) + -(∑ x ∈ s₁, (x : ZMod q)⁻¹) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2S1).resolve_left h2_ne
  have hS2_eq : ∑ x ∈ s₂, (x : ZMod q)⁻¹ = -(∑ x ∈ s₀, (x : ZMod q)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x _ => q - x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [s₂, s₀, s, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [s₂, s, Finset.mem_filter, Finset.mem_Ico] at hx hy
      omega
    · intro y hy
      simp only [s₀, s, Finset.mem_filter, Finset.mem_Ico] at hy
      exact ⟨q - y, by simp only [s₂, s, Finset.mem_filter, Finset.mem_Ico]; omega, by omega⟩
    · intro x hx
      simp only [s₂, s, Finset.mem_filter, Finset.mem_Ico] at hx
      rw [zmod_natCast_sub (by omega : x ≤ q), inv_neg, neg_neg]
  have hS0_zero : ∑ x ∈ s₀, (x : ZMod q)⁻¹ = 0 := by
    rw [hS1_zero, zero_add, hS2_eq] at hsplit
    have hneg0 : -(∑ x ∈ s₀, (x : ZMod q)⁻¹) = 0 := (mul_eq_zero.mp hsplit).resolve_left h2_ne
    exact neg_eq_zero.mp hneg0
  have hfinal : (∑ y ∈ Finset.Ico 1 q with y % 3 = q % 3, (y : ZMod q)⁻¹) =
      (-(3 : ZMod q))⁻¹ * (∑ x ∈ s₀, (x : ZMod q)⁻¹) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun x _ => q - 3 * x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [s₀, s, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [s₀, s, Finset.mem_filter, Finset.mem_Ico] at hx hy
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Ico] at hy
      refine ⟨(q - y) / 3, ?_, ?_⟩
      · simp only [s₀, s, Finset.mem_filter, Finset.mem_Ico]
        omega
      · omega
    · intro x hx
      simp only [s₀, s, Finset.mem_filter, Finset.mem_Ico] at hx
      rw [zmod_natCast_sub (by omega : 3 * x ≤ q)]
      push_cast
      rw [show -((3 : ZMod q) * (x : ZMod q)) = (-(3 : ZMod q)) * (x : ZMod q) by ring, mul_inv]
  rw [hfinal, hS0_zero, mul_zero]

end OMA.Mo510034R2H1

theorem OMA.solution : OMA.R_mo_510034_R2.H1 :=
  OMA.Mo510034R2H1.r2_h1
