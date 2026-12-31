import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of leaf mo-299508.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1 via dyadic_D_card_bound (Roth/Pandey differencing kit):
--   Upper-intermediate window m^(3/10) * (log m)^15 < p <= m^(37/100) for k = 5 (h = floor(m^(1/5))).
--   Uses Roth's differencing identity R_a(d) = X * a^3 / (d^2 * (d + a)^2),
--   F_a(d) spacing (which yields injectivity of rStar on D_a for a >= Delta * U^(-3/4)),
--   the exact identity F_a(d) = 2 * X^(1/4) * a^(-5/4) * R_a(d)^(3/4) * sqrt(1 + a^2 / (4*d*(d+a))),
--   and an elementary differencing + Cauchy-Schwarz + MVT fractional-part bound on C * a^(-5/4).

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4

open Filter Real Finset
open scoped Topology
open Classical

-- =====================================================================
-- PART 1: Elementary real, asymptotic, and combinatorial helpers
-- =====================================================================

lemma quad_le_imp_le {x b c : ℝ} (hb : 0 ≤ b) (h : x ^ 2 ≤ b * x + c) :
    x ≤ b + Real.sqrt c := by
  by_cases hxb : x ≤ b
  · linarith [Real.sqrt_nonneg c]
  · have hpos : 0 < x - b := by linarith
    have hsq : (x - b) ^ 2 ≤ c := by nlinarith
    have hrt : x - b ≤ Real.sqrt c := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hpos.le] at this
    linarith

lemma sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt (add_nonneg ha hb)
  have h2 : (Real.sqrt a + Real.sqrt b) ^ 2 =
      a + b + 2 * Real.sqrt a * Real.sqrt b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg (a + b)]

lemma sqrt_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  have h1 := sqrt_add_le_aux (by linarith : 0 ≤ a + b + c) hd
  have h2 := sqrt_add_le_aux (by linarith : 0 ≤ a + b) hc
  have h3 := sqrt_add_le_aux ha hb
  linarith

lemma sqrt_one_add_le {t : ℝ} (ht : 0 ≤ t) : Real.sqrt (1 + t) ≤ 1 + t / 2 := by
  have hsq : 1 + t ≤ (1 + t / 2) ^ 2 := by nlinarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by linarith)] at this

lemma eventually_log_rpow_lt_rpow (c r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ m : ℕ in atTop, c * (Real.log (m : ℝ)) ^ r < (m : ℝ) ^ s := by
  have hlim : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ r / (m : ℝ) ^ s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun m : ℕ => c * ((Real.log (m : ℝ)) ^ r / (m : ℝ) ^ s)) atTop (𝓝 0) := by
    simpa using hlim.const_mul c
  have hev : ∀ᶠ m : ℕ in atTop, c * ((Real.log (m : ℝ)) ^ r / (m : ℝ) ^ s) < 1 :=
    hmul.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow_pos : 0 < (m : ℝ) ^ s := Real.rpow_pos_of_pos hm_pos s
  have hrew : c * ((Real.log (m : ℝ)) ^ r / (m : ℝ) ^ s) =
      c * (Real.log (m : ℝ)) ^ r / (m : ℝ) ^ s := by ring
  rw [hrew, div_lt_one hpow_pos] at hm
  exact hm

lemma eventually_log_gt (C : ℝ) : ∀ᶠ m : ℕ in atTop, C < Real.log (m : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C

lemma sum_biUnion_le_aux {α β : Type*} [DecidableEq α] (s : Finset β) (t : β → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ b ∈ s, ∑ a ∈ t b, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hbs]
    have hu := Finset.sum_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ a ∈ t b ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

lemma card_le_of_gap {S : Finset ℕ} {lo hi : ℕ} {Δ : ℝ}
    (hlo : lo ≤ hi) (hΔ : 0 < Δ)
    (hmem : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → Δ ≤ (y : ℝ) - (x : ℝ)) :
    (S.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / Δ + 1 := by
  by_cases h0 : S.card = 0
  · rw [h0, Nat.cast_zero]
    positivity
  · set N := S.card
    have hN : 0 < N := Nat.pos_of_ne_zero h0
    let e : Fin N ↪o ℕ := S.orderEmbOfFin rfl
    have hind : ∀ i : ℕ, (hi' : i < N) →
        (e ⟨0, hN⟩ : ℝ) + (i : ℝ) * Δ ≤ (e ⟨i, hi'⟩ : ℝ) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi'
        have hprev := ih (by omega)
        have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi'⟩ := e.strictMono (by simp [Fin.lt_def])
        have hg := hgap _ (S.orderEmbOfFin_mem rfl ⟨i, by omega⟩)
          _ (S.orderEmbOfFin_mem rfl ⟨i + 1, hi'⟩) hlt
        push_cast
        linarith
    have hlast := hind (N - 1) (by omega)
    have h0_ge : (lo : ℝ) ≤ (e ⟨0, hN⟩ : ℝ) := by
      exact_mod_cast (hmem _ (S.orderEmbOfFin_mem rfl ⟨0, hN⟩)).1
    have hlast_le : (e ⟨N - 1, by omega⟩ : ℝ) ≤ (hi : ℝ) := by
      exact_mod_cast (hmem _ (S.orderEmbOfFin_mem rfl ⟨N - 1, by omega⟩)).2
    have hdiff : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hmul : ((N : ℝ) - 1) * Δ ≤ ((hi - lo : ℕ) : ℝ) := by rw [hN1] at hlast; linarith
    have hdiv : (N : ℝ) - 1 ≤ ((hi - lo : ℕ) : ℝ) / Δ := (le_div_iff₀ hΔ).mpr hmul
    linarith

lemma sum_inv_sq_Icc_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      positivity
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hdiff : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
        1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne', one_mul, mul_one, hsub]
      congr 1; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk1_pos hk_pos) ?_
    rw [hsub]; nlinarith
  have h1 : ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Icc (a + 1) b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => hstep k ?_
    have := (Finset.mem_Icc.mp hk).1
    omega
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ k ∈ Finset.Icc (a + 1) n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
      intro hle
      by_cases han : a = n + 1
      · have hemp : Finset.Icc (a + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, han, sub_self]
      · have han' : a ≤ n := by omega
        have hsplit : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : n + 1 ∉ Finset.Icc (a + 1) n := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ih han']
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]
        ring
  by_cases hab : a ≤ b
  · rw [htele b hab] at h1
    have hb_nn : 0 ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

lemma card_diff_lower_bound {S : Finset ℕ} {A L : ℕ}
    (hL : 1 ≤ L) (hLA : L ≤ A)
    (hS : ∀ a ∈ S, A ≤ a ∧ a ≤ 2 * A) :
    ((S.card : ℝ) ^ 2) / (2 * ((A / L + 1 : ℕ) : ℝ)) - (S.card : ℝ) / 2 ≤
      ∑ h ∈ Finset.Icc 1 L, ((S.filter (fun a => a + h ∈ S)).card : ℝ) := by
  set K := A / L + 1
  let B : ℕ → Finset ℕ := fun j => S.filter (fun a => (a - A) / L = j)
  have hpart : S = (Finset.range K).biUnion B := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
    constructor
    · intro ha
      refine ⟨(a - A) / L, ?_, ha, rfl⟩
      have h1 : a - A ≤ A := by have := hS a ha; omega
      have h2 : (a - A) / L ≤ A / L := Nat.div_le_div_right h1
      omega
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    show Disjoint (B j₁) (B j₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [B, Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)
  have hcard_sum : S.card = ∑ j ∈ Finset.range K, (B j).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  let P : ℕ → Finset (ℕ × ℕ) := fun j => (B j ×ˢ B j).filter (fun p => p.1 < p.2)
  have hP_card : ∀ j, 2 * (P j).card + (B j).card = (B j).card * (B j).card := by
    intro j
    have hsplit : (B j ×ˢ B j).card =
        ((B j ×ˢ B j).filter (fun p => p.1 < p.2)).card +
        ((B j ×ˢ B j).filter (fun p => p.1 = p.2)).card +
        ((B j ×ˢ B j).filter (fun p => p.2 < p.1)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := B j ×ˢ B j) (fun p : ℕ × ℕ => p.1 < p.2)
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (B j ×ˢ B j).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)) (fun p : ℕ × ℕ => p.1 = p.2)
      have hfilt1 : ((B j ×ˢ B j).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p => p.1 = p.2) =
          (B j ×ˢ B j).filter (fun p => p.1 = p.2) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hm, _⟩, heq⟩; exact ⟨hm, heq⟩
        · rintro ⟨hm, heq⟩; exact ⟨⟨hm, by omega⟩, heq⟩
      have hfilt2 : ((B j ×ˢ B j).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p => ¬ p.1 = p.2) =
          (B j ×ˢ B j).filter (fun p => p.2 < p.1) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hm, hnl⟩, hne⟩; exact ⟨hm, by omega⟩
        · rintro ⟨hm, hgt⟩; exact ⟨⟨hm, by omega⟩, by omega⟩
      rw [hfilt1, hfilt2] at h2
      omega
    have heq_card : ((B j ×ˢ B j).filter (fun p => p.1 = p.2)).card = (B j).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (by omega)
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hgt_card : ((B j ×ˢ B j).filter (fun p => p.2 < p.1)).card = (P j).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        have h1 : p₁.2 = p₂.2 := congrArg Prod.fst h
        have h2 : p₁.1 = p₂.1 := congrArg Prod.snd h
        exact Prod.ext h2 h1
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
    rw [Finset.card_product, heq_card, hgt_card] at hsplit
    dsimp only [P] at *
    omega
  have hP_disj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) P := by
    intro j₁ _ j₂ _ hne
    show Disjoint (P j₁) (P j₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [P, B, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    exact hne (hp₁.1.1.2.symm.trans hp₂.1.1.2)
  set U := (Finset.range K).biUnion P
  set V := (Finset.Icc 1 L).sigma (fun h => S.filter (fun a => a + h ∈ S))
  have hUV : U.card ≤ V.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p.2 - p.1, p.1⟩) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      simp only [U, Finset.mem_biUnion, Finset.mem_range, P, B, Finset.mem_filter,
        Finset.mem_product] at hp
      rcases hp with ⟨j, _, ⟨⟨haS, haj⟩, ⟨hbS, hbj⟩⟩, hlt⟩
      have haA : A ≤ p.1 := (hS p.1 haS).1
      have hbA : A ≤ p.2 := (hS p.2 hbS).1
      have hdiv_eq : (p.1 - A) / L = (p.2 - A) / L := haj.trans hbj.symm
      have hsub_lt : p.2 - p.1 < L := by
        have h1 : L * ((p.1 - A) / L) ≤ p.1 - A := Nat.mul_div_le (p.1 - A) L
        have h2 : p.2 - A < L * ((p.2 - A) / L + 1) := Nat.lt_mul_div_succ (p.2 - A) hL
        rw [← hdiv_eq, Nat.mul_add, Nat.mul_one] at h2
        omega
      simp only [V, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨⟨by omega, by omega⟩, haS, ?_⟩
      rwa [Nat.add_sub_of_le hlt.le]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      simp only [U, Finset.mem_biUnion, P, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, _, hlt₁⟩
      rcases hp₂ with ⟨_, _, _, hlt₂⟩
      have hfst : p₁.2 - p₁.1 = p₂.2 - p₂.1 := congrArg Sigma.fst heq
      have hsnd : p₁.1 = p₂.1 := congrArg (fun x : (h : ℕ) × ℕ => x.2) heq
      exact Prod.ext hsnd (by omega)
  have hU_card : U.card = ∑ j ∈ Finset.range K, (P j).card := Finset.card_biUnion hP_disj
  have hV_card : V.card = ∑ h ∈ Finset.Icc 1 L, (S.filter (fun a => a + h ∈ S)).card :=
    Finset.card_sigma _ _
  have h2U : 2 * ∑ j ∈ Finset.range K, ((P j).card : ℝ) + (S.card : ℝ) =
      ∑ j ∈ Finset.range K, ((B j).card : ℝ) ^ 2 := by
    have hnat : 2 * (∑ j ∈ Finset.range K, (P j).card) + S.card =
        ∑ j ∈ Finset.range K, (B j).card * (B j).card := by
      rw [hcard_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => hP_card j
    have hr := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, sq] using hr
  have hcs : ((S.card : ℝ)) ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.range K, ((B j).card : ℝ) ^ 2 := by
    have hcs0 := sq_sum_le_card_mul_sum_sq (s := Finset.range K) (f := fun j => ((B j).card : ℝ))
    have hsum_r : ∑ j ∈ Finset.range K, ((B j).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hcard_sum.symm
    rw [hsum_r, Finset.card_range] at hcs0
    exact hcs0
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hUV_nat : ∑ j ∈ Finset.range K, (P j).card ≤
      ∑ h ∈ Finset.Icc 1 L, (S.filter (fun a => a + h ∈ S)).card := by
    rw [← hU_card, ← hV_card]; exact hUV
  have hUV_r : (∑ j ∈ Finset.range K, ((P j).card : ℝ)) ≤
      ∑ h ∈ Finset.Icc 1 L, ((S.filter (fun a => a + h ∈ S)).card : ℝ) := by
    exact_mod_cast hUV_nat
  have hdiv_cs : ((S.card : ℝ) ^ 2) / (2 * (K : ℝ)) ≤
      (∑ j ∈ Finset.range K, ((B j).card : ℝ) ^ 2) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

-- =====================================================================
-- PART 2: Derivative fractional-part bound & power (-5/4) bound
-- =====================================================================

lemma crude_frac_bound {ψ ψ' : ℝ → ℝ} {A : ℕ} {F U η : ℝ}
    (hF : 0 < F) (hFU : F ≤ U) (hη : 0 < η) (hη2 : 2 * η ≤ 1 / 2)
    (hderiv : ∀ t ∈ Set.Icc (A : ℝ) (2 * (A : ℝ)), HasDerivAt ψ (ψ' t) t)
    (hbound : ∀ t ∈ Set.Icc (A : ℝ) (2 * (A : ℝ)), -U ≤ ψ' t ∧ ψ' t ≤ -F) :
    open Classical in
    (((Finset.Icc A (2 * A)).filter (fun a : ℕ => ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ η)).card : ℝ) ≤
      (U * (A : ℝ) + 2) * (1 + 2 * η / F) := by
  classical
  set T : Finset ℕ :=
    (Finset.Icc A (2 * A)).filter (fun a : ℕ => ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ η)
  have hcont : ContinuousOn ψ (Set.Icc (A : ℝ) (2 * (A : ℝ))) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmvt : ∀ x y : ℝ, (A : ℝ) ≤ x → x < y → y ≤ 2 * (A : ℝ) →
      F * (y - x) ≤ ψ x - ψ y ∧ ψ x - ψ y ≤ U * (y - x) := by
    intro x y hx hxy hy
    have hsub : Set.Icc x y ⊆ Set.Icc (A : ℝ) (2 * (A : ℝ)) := Set.Icc_subset_Icc hx hy
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hxy (hcont.mono hsub)
      (fun t ht => hderiv t (hsub ⟨ht.1.le, ht.2.le⟩))
    have hcb := hbound c (hsub ⟨hc.1.le, hc.2.le⟩)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have heq : ψ y - ψ x = ψ' c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    constructor <;> nlinarith
  have hvar : ψ (A : ℝ) - ψ (2 * (A : ℝ)) ≤ U * (A : ℝ) := by
    by_cases hA0 : A = 0
    · subst hA0; simp
    · have hlt : (A : ℝ) < 2 * (A : ℝ) := by
        have : (0 : ℝ) < (A : ℝ) := by positivity
        linarith
      have := (hmvt (A : ℝ) (2 * (A : ℝ)) le_rfl hlt le_rfl).2
      linarith
  let kOf : ℕ → ℤ := fun a =>
    if h : ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ η then Classical.choose h else 0
  have hkOf_spec : ∀ a ∈ T, |ψ (a : ℝ) - (kOf a : ℝ)| ≤ η := by
    intro a ha
    have hex : ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ η := (Finset.mem_filter.mp ha).2
    dsimp only [kOf]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  set Kset : Finset ℤ := T.image kOf
  have hK_card : (Kset.card : ℝ) ≤ U * (A : ℝ) + 2 := by
    by_cases hKe : Kset.Nonempty
    · set kmin := Kset.min' hKe
      set kmax := Kset.max' hKe
      have hsub : Kset ⊆ Finset.Icc kmin kmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Kset k hk, Finset.le_max' Kset k hk⟩
      have hcard_le : Kset.card ≤ (Finset.Icc kmin kmax).card := Finset.card_le_card hsub
      obtain ⟨a₁, ha₁, hk₁⟩ := Finset.mem_image.mp (Finset.min'_mem Kset hKe)
      obtain ⟨a₂, ha₂, hk₂⟩ := Finset.mem_image.mp (Finset.max'_mem Kset hKe)
      replace hk₁ : _ = kmin := hk₁
      replace hk₂ : _ = kmax := hk₂
      have ha₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1
      have ha₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1
      have hψ1_lo : ψ (2 * (A : ℝ)) ≤ ψ (a₁ : ℝ) := by
        have hle : (a₁ : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast ha₁I.2
        rcases eq_or_lt_of_le hle with h | h
        · rw [h]
        · have := (hmvt (a₁ : ℝ) (2 * (A : ℝ)) (by exact_mod_cast ha₁I.1) h le_rfl).1
          nlinarith
      have hψ2_hi : ψ (a₂ : ℝ) ≤ ψ (A : ℝ) := by
        have hle : (A : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂I.1
        rcases eq_or_lt_of_le hle with h | h
        · rw [← h]
        · have := (hmvt (A : ℝ) (a₂ : ℝ) le_rfl h (by exact_mod_cast ha₂I.2)).1
          nlinarith
      have h1 := abs_le.mp (hkOf_spec a₁ ha₁)
      have h2 := abs_le.mp (hkOf_spec a₂ ha₂)
      have hdiff_k : (kmax : ℝ) - (kmin : ℝ) ≤ U * (A : ℝ) + 2 * η := by
        rw [← hk₁, ← hk₂]; linarith
      have hkle : kmin ≤ kmax := Finset.min'_le Kset kmax (Finset.max'_mem Kset hKe)
      have hicc : ((Finset.Icc kmin kmax).card : ℝ) = (kmax : ℝ) - (kmin : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ kmax + 1 - kmin := by omega
        have hcast : ((kmax + 1 - kmin).toNat : ℝ) = ((kmax + 1 - kmin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; push_cast; ring
      have hc : (Kset.card : ℝ) ≤ ((Finset.Icc kmin kmax).card : ℝ) := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hKe
      rw [hKe, Finset.card_empty, Nat.cast_zero]
      have hU_nn : 0 ≤ U := by linarith
      have : 0 ≤ U * (A : ℝ) := mul_nonneg hU_nn (Nat.cast_nonneg A)
      linarith
  have hfib : ∀ k ∈ Kset, ((T.filter (fun a => kOf a = k)).card : ℝ) ≤ 1 + 2 * η / F := by
    intro k _
    set Fib := T.filter (fun a => kOf a = k)
    by_cases hFe : Fib.Nonempty
    · set a₁ := Fib.min' hFe
      set a₂ := Fib.max' hFe
      have hsub : Fib ⊆ Finset.Icc a₁ a₂ := fun a ha =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Fib a ha, Finset.le_max' Fib a ha⟩
      have hcard_le : Fib.card ≤ a₂ - a₁ + 1 := by
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have ha₁F := Fib.min'_mem hFe
      have ha₂F := Fib.max'_mem hFe
      have ha₁T := (Finset.mem_filter.mp ha₁F).1
      have ha₂T := (Finset.mem_filter.mp ha₂F).1
      have hk₁ : kOf a₁ = k := (Finset.mem_filter.mp ha₁F).2
      have hk₂ : kOf a₂ = k := (Finset.mem_filter.mp ha₂F).2
      have hle : a₁ ≤ a₂ := Finset.min'_le Fib a₂ ha₂F
      have hdiff_a : ((a₂ - a₁ : ℕ) : ℝ) ≤ 2 * η / F := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, Nat.sub_self, Nat.cast_zero]; positivity
        · have ha₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁T).1
          have ha₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂T).1
          have h1 := (hmvt (a₁ : ℝ) (a₂ : ℝ) (by exact_mod_cast ha₁I.1) (by exact_mod_cast hlt)
            (by exact_mod_cast ha₂I.2)).1
          have hb1 := abs_le.mp (hkOf_spec a₁ ha₁T)
          have hb2 := abs_le.mp (hkOf_spec a₂ ha₂T)
          rw [hk₁] at hb1; rw [hk₂] at hb2
          have hsub_r : ((a₂ - a₁ : ℕ) : ℝ) = (a₂ : ℝ) - (a₁ : ℝ) := Nat.cast_sub hle
          rw [hsub_r, le_div_iff₀ hF]
          linarith
      have hc : (Fib.card : ℝ) ≤ ((a₂ - a₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFe
      rw [hFe, Finset.card_empty, Nat.cast_zero]
      positivity
  have hpartT : T.card = ∑ k ∈ Kset, (T.filter (fun a => kOf a = k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := kOf) (t := Kset)]
    intro a ha; exact Finset.mem_image_of_mem kOf ha
  have hTr : (T.card : ℝ) = ∑ k ∈ Kset, ((T.filter (fun a => kOf a = k)).card : ℝ) := by
    exact_mod_cast hpartT
  rw [hTr]
  calc
    ∑ k ∈ Kset, ((T.filter (fun a => kOf a = k)).card : ℝ)
        ≤ ∑ _k ∈ Kset, (1 + 2 * η / F) := Finset.sum_le_sum hfib
    _ = (Kset.card : ℝ) * (1 + 2 * η / F) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (U * (A : ℝ) + 2) * (1 + 2 * η / F) :=
        mul_le_mul_of_nonneg_right hK_card (by positivity)

lemma power_neg54_frac_bound {C δ : ℝ} {A L : ℕ}
    (hC : 0 < C) (hL : 1 ≤ L) (hLA : L ≤ A) (hδ : 0 < δ) (hδ4 : 4 * δ ≤ 1 / 2) :
    open Classical in
    let F := C * (A : ℝ) ^ (-(5 : ℝ) / 4)
    (((Finset.Icc A (2 * A)).filter
      (fun a : ℕ => ∃ k : ℤ, |C * (a : ℝ) ^ (-(5 : ℝ) / 4) - (k : ℝ)| ≤ δ)).card : ℝ) ≤
      2 * (A : ℝ) / (L : ℝ) +
      Real.sqrt (12 * (L : ℝ) * F + 8 * (A : ℝ) + 624 * δ * (A : ℝ) ^ 2 +
        416 * δ * (A : ℝ) ^ 3 / F) := by
  classical
  intro F
  have hA_pos : (0 : ℝ) < (A : ℝ) := by
    have : 1 ≤ A := hL.trans hLA
    positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hF_pos : 0 < F := mul_pos hC (Real.rpow_pos_of_pos hA_pos _)
  set S : Finset ℕ := (Finset.Icc A (2 * A)).filter
    (fun a : ℕ => ∃ k : ℤ, |C * (a : ℝ) ^ (-(5 : ℝ) / 4) - (k : ℝ)| ≤ δ)
  have hS_mem : ∀ a ∈ S, A ≤ a ∧ a ≤ 2 * A := fun a ha => Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hlower := card_diff_lower_bound hL hLA hS_mem
  let φ : ℝ → ℝ := fun t => C * t ^ (-(5 : ℝ) / 4)
  let φ' : ℝ → ℝ := fun t => -(5 / 4 : ℝ) * C * t ^ (-(9 : ℝ) / 4)
  let φ'' : ℝ → ℝ := fun t => (45 / 16 : ℝ) * C * t ^ (-(13 : ℝ) / 4)
  have hφ1 : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 4) (Or.inl ht.ne')).const_mul C
    exact h.congr_deriv (by
      dsimp only [φ']
      rw [show -(5 : ℝ) / 4 - 1 = -(9 : ℝ) / 4 by norm_num]; ring)
  have hφ2 : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := -(9 : ℝ) / 4) (Or.inl ht.ne')).const_mul (-(5 / 4 : ℝ) * C)
    exact h.congr_deriv (by
      dsimp only [φ'']
      rw [show -(9 : ℝ) / 4 - 1 = -(13 : ℝ) / 4 by norm_num]; ring)
  have h3pow : (3 : ℝ) ^ ((13 : ℝ) / 4) ≤ 36 := by
    have h4 : ((3 : ℝ) ^ ((13 : ℝ) / 4)) ^ (4 : ℕ) ≤ (36 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    by_contra hlt
    push_neg at hlt
    have : (36 : ℝ) ^ (4 : ℕ) < ((3 : ℝ) ^ ((13 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hdiff_bound : ∀ h ∈ Finset.Icc 1 L,
      ((S.filter (fun a => a + h ∈ S)).card : ℝ) ≤
        3 * (h : ℝ) * F / (A : ℝ) + 2 + 156 * δ * (A : ℝ) +
          104 * δ * (A : ℝ) ^ 2 / F := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhL : h ≤ L := (Finset.mem_Icc.mp hh).2
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    let ψ : ℝ → ℝ := fun t => φ t - φ (t + (h : ℝ))
    let ψ' : ℝ → ℝ := fun t => φ' t - φ' (t + (h : ℝ))
    have hsub : S.filter (fun a => a + h ∈ S) ⊆
        (Finset.Icc A (2 * A)).filter (fun a : ℕ => ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ 2 * δ) := by
      intro a ha
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hahS : a + h ∈ S := (Finset.mem_filter.mp ha).2
      rcases (Finset.mem_filter.mp haS).2 with ⟨k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hahS).2 with ⟨k₂, hk₂⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, k₁ - k₂, ?_⟩
      have hcast : ((a + h : ℕ) : ℝ) = (a : ℝ) + (h : ℝ) := by push_cast; ring
      have hrew : ψ (a : ℝ) - ((k₁ - k₂ : ℤ) : ℝ) =
          (φ (a : ℝ) - (k₁ : ℝ)) - (φ ((a + h : ℕ) : ℝ) - (k₂ : ℝ)) := by
        dsimp only [ψ]; rw [hcast]; push_cast; ring
      rw [hrew]
      have htri := abs_sub (φ (a : ℝ) - (k₁ : ℝ)) (φ ((a + h : ℕ) : ℝ) - (k₂ : ℝ))
      have hk₁' : |φ (a : ℝ) - (k₁ : ℝ)| ≤ δ := hk₁
      have hk₂' : |φ ((a + h : ℕ) : ℝ) - (k₂ : ℝ)| ≤ δ := hk₂
      linarith only [htri, hk₁', hk₂']
    have hψ_deriv : ∀ t ∈ Set.Icc (A : ℝ) (2 * (A : ℝ)), HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hA_pos ht.1
      have hth_pos : 0 < t + (h : ℝ) := by positivity
      have h1 := hφ1 t ht_pos
      have h2 := (hφ1 (t + (h : ℝ)) hth_pos).comp t ((hasDerivAt_id t).add_const (h : ℝ))
      have h2' : HasDerivAt (fun x => φ (x + (h : ℝ))) (φ' (t + (h : ℝ))) t := by
        simpa only [Function.comp_def, id_eq, mul_one] using h2
      exact h1.sub h2'
    have hψ_bound : ∀ t ∈ Set.Icc (A : ℝ) (2 * (A : ℝ)),
        -(3 * (h : ℝ) * F / (A : ℝ) ^ 2) ≤ ψ' t ∧
        ψ' t ≤ -((h : ℝ) * F / (13 * (A : ℝ) ^ 2)) := by
      intro t ht
      have hlt : t < t + (h : ℝ) := by linarith
      have hcont' : ContinuousOn φ' (Set.Icc t (t + (h : ℝ))) := fun u hu =>
        (hφ2 u (lt_of_lt_of_le hA_pos (ht.1.trans hu.1))).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt hcont'
        (fun u hu => hφ2 u (lt_of_lt_of_le hA_pos (ht.1.trans hu.1.le)))
      have hψ'_eq : ψ' t = -(h : ℝ) * φ'' ξ := by
        have hden : t + (h : ℝ) - t = (h : ℝ) := by ring
        rw [hden] at hslope
        have hmul : φ' (t + (h : ℝ)) - φ' t = φ'' ξ * (h : ℝ) := by
          rw [hslope, div_mul_cancel₀ _ hh_pos.ne']
        dsimp only [ψ']; linarith
      have hA_le_ξ : (A : ℝ) ≤ ξ := ht.1.trans hξ.1.le
      have hξ_le_3A : ξ ≤ 3 * (A : ℝ) := by
        have hhA : (h : ℝ) ≤ (A : ℝ) := by exact_mod_cast (hhL.trans hLA)
        linarith [ht.2, hξ.2]
      have hξ_pos : 0 < ξ := lt_of_lt_of_le hA_pos hA_le_ξ
      have hpow_hi : ξ ^ (-(13 : ℝ) / 4) ≤ (A : ℝ) ^ (-(13 : ℝ) / 4) := by
        rw [show -(13 : ℝ) / 4 = -((13 : ℝ) / 4) by norm_num, Real.rpow_neg hξ_pos.le,
          Real.rpow_neg hA_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
          (Real.rpow_le_rpow hA_pos.le hA_le_ξ (by norm_num))
      have hpow_lo : (3 * (A : ℝ)) ^ (-(13 : ℝ) / 4) ≤ ξ ^ (-(13 : ℝ) / 4) := by
        rw [show -(13 : ℝ) / 4 = -((13 : ℝ) / 4) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
          (Real.rpow_le_rpow hξ_pos.le hξ_le_3A (by norm_num))
      have h3A_eq : (3 * (A : ℝ)) ^ (-(13 : ℝ) / 4) =
          ((3 : ℝ) ^ ((13 : ℝ) / 4))⁻¹ * (A : ℝ) ^ (-(13 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) hA_pos.le, show -(13 : ℝ) / 4 = -((13 : ℝ) / 4) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      have hFA2 : C * (A : ℝ) ^ (-(13 : ℝ) / 4) = F / (A : ℝ) ^ 2 := by
        dsimp only [F]
        rw [eq_div_iff (pow_ne_zero 2 hA_pos.ne'), mul_assoc, ← Real.rpow_natCast (A : ℝ) 2,
          ← Real.rpow_add hA_pos]
        norm_num
      have hφ''_hi : φ'' ξ ≤ 3 * (F / (A : ℝ) ^ 2) := by
        dsimp only [φ'']
        have h1 : C * ξ ^ (-(13 : ℝ) / 4) ≤ F / (A : ℝ) ^ 2 := by
          rw [← hFA2]; exact mul_le_mul_of_nonneg_left hpow_hi hC.le
        have hpos : 0 ≤ F / (A : ℝ) ^ 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 45 / 16)]
      have hφ''_lo : (1 / 13 : ℝ) * (F / (A : ℝ) ^ 2) ≤ φ'' ξ := by
        dsimp only [φ'']
        have hinv : (1 / 36 : ℝ) ≤ ((3 : ℝ) ^ ((13 : ℝ) / 4))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) h3pow
        have h1 : (1 / 36 : ℝ) * (A : ℝ) ^ (-(13 : ℝ) / 4) ≤ ξ ^ (-(13 : ℝ) / 4) := by
          have := mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hA_pos.le (-(13 : ℝ) / 4))
          linarith [hpow_lo, h3A_eq]
        have h2 : (1 / 36 : ℝ) * (F / (A : ℝ) ^ 2) ≤ C * ξ ^ (-(13 : ℝ) / 4) := by
          rw [← hFA2]
          have := mul_le_mul_of_nonneg_left h1 hC.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 45 / 16)
        have hpos : 0 ≤ F / (A : ℝ) ^ 2 := by positivity
        linarith
      rw [hψ'_eq]
      constructor
      · have := mul_le_mul_of_nonneg_left hφ''_hi hh_pos.le
        have hrew : (h : ℝ) * (3 * (F / (A : ℝ) ^ 2)) = 3 * (h : ℝ) * F / (A : ℝ) ^ 2 := by ring
        linarith
      · have := mul_le_mul_of_nonneg_left hφ''_lo hh_pos.le
        have hrew : (h : ℝ) * ((1 / 13 : ℝ) * (F / (A : ℝ) ^ 2)) =
            (h : ℝ) * F / (13 * (A : ℝ) ^ 2) := by ring
        linarith
    have hcrude := crude_frac_bound
      (F := (h : ℝ) * F / (13 * (A : ℝ) ^ 2))
      (U := 3 * (h : ℝ) * F / (A : ℝ) ^ 2)
      (η := 2 * δ)
      (by positivity)
      (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (h : ℝ) * F * (A : ℝ) ^ 2 := by positivity
        linarith)
      (by positivity)
      (by linarith)
      hψ_deriv hψ_bound
    have hsub_r : ((S.filter (fun a => a + h ∈ S)).card : ℝ) ≤
        (((Finset.Icc A (2 * A)).filter (fun a : ℕ => ∃ k : ℤ, |ψ (a : ℝ) - (k : ℝ)| ≤ 2 * δ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hexp : (3 * (h : ℝ) * F / (A : ℝ) ^ 2 * (A : ℝ) + 2) *
        (1 + 2 * (2 * δ) / ((h : ℝ) * F / (13 * (A : ℝ) ^ 2))) =
        3 * (h : ℝ) * F / (A : ℝ) + 2 + 156 * δ * (A : ℝ) +
          104 * δ * (A : ℝ) ^ 2 / ((h : ℝ) * F) := by
      field_simp [hA_pos.ne', hh_pos.ne', hF_pos.ne']
      ring
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hinv_h : 104 * δ * (A : ℝ) ^ 2 / ((h : ℝ) * F) ≤ 104 * δ * (A : ℝ) ^ 2 / F := by
      refine div_le_div_of_nonneg_left (by positivity) hF_pos ?_
      nlinarith
    linarith
  have hsum_hi : ∑ h ∈ Finset.Icc 1 L, ((S.filter (fun a => a + h ∈ S)).card : ℝ) ≤
      3 * (L : ℝ) ^ 2 * F / (A : ℝ) + 2 * (L : ℝ) + 156 * (L : ℝ) * δ * (A : ℝ) +
        104 * (L : ℝ) * δ * (A : ℝ) ^ 2 / F := by
    have h1 := Finset.sum_le_sum hdiff_bound
    have h2 : ∑ h ∈ Finset.Icc 1 L,
        (3 * (h : ℝ) * F / (A : ℝ) + 2 + 156 * δ * (A : ℝ) + 104 * δ * (A : ℝ) ^ 2 / F) ≤
        ∑ _h ∈ Finset.Icc 1 L,
        (3 * (L : ℝ) * F / (A : ℝ) + 2 + 156 * δ * (A : ℝ) + 104 * δ * (A : ℝ) ^ 2 / F) := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hhL : (h : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
      have hterm : 3 * (h : ℝ) * F / (A : ℝ) ≤ 3 * (L : ℝ) * F / (A : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hA_pos.le
        nlinarith
      linarith
    rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul] at h2
    have hrew : (L : ℝ) * (3 * (L : ℝ) * F / (A : ℝ) + 2 + 156 * δ * (A : ℝ) +
        104 * δ * (A : ℝ) ^ 2 / F) =
        3 * (L : ℝ) ^ 2 * F / (A : ℝ) + 2 * (L : ℝ) + 156 * (L : ℝ) * δ * (A : ℝ) +
        104 * (L : ℝ) * δ * (A : ℝ) ^ 2 / F := by ring
    linarith
  set K := A / L + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_le : (K : ℝ) ≤ 2 * (A : ℝ) / (L : ℝ) := by
    have hdiv_le : ((A / L : ℕ) : ℝ) ≤ (A : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos]
      exact_mod_cast Nat.div_mul_le_self A L
    have h1_le : (1 : ℝ) ≤ (A : ℝ) / (L : ℝ) := by
      rw [one_le_div hL_pos]
      exact_mod_cast hLA
    have hKc : (K : ℝ) = ((A / L : ℕ) : ℝ) + 1 := by simp only [K, Nat.cast_add, Nat.cast_one]
    have h2AL : 2 * (A : ℝ) / (L : ℝ) = 2 * ((A : ℝ) / (L : ℝ)) := by ring
    linarith
  have hquad : (S.card : ℝ) ^ 2 ≤ (2 * (A : ℝ) / (L : ℝ)) * (S.card : ℝ) +
      (12 * (L : ℝ) * F + 8 * (A : ℝ) + 624 * δ * (A : ℝ) ^ 2 +
        416 * δ * (A : ℝ) ^ 3 / F) := by
    have hmul := mul_le_mul_of_nonneg_left (hlower.trans hsum_hi) (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
    have hlhs : 2 * (K : ℝ) * ((S.card : ℝ) ^ 2 / (2 * (K : ℝ)) - (S.card : ℝ) / 2) =
        (S.card : ℝ) ^ 2 - (K : ℝ) * (S.card : ℝ) := by
      field_simp [hK_pos.ne']
    have hrhs1 : 2 * (K : ℝ) * (3 * (L : ℝ) ^ 2 * F / (A : ℝ) + 2 * (L : ℝ) +
        156 * (L : ℝ) * δ * (A : ℝ) + 104 * (L : ℝ) * δ * (A : ℝ) ^ 2 / F) ≤
        (4 * (A : ℝ) / (L : ℝ)) * (3 * (L : ℝ) ^ 2 * F / (A : ℝ) + 2 * (L : ℝ) +
        156 * (L : ℝ) * δ * (A : ℝ) + 104 * (L : ℝ) * δ * (A : ℝ) ^ 2 / F) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4 : 4 * (A : ℝ) / (L : ℝ) = 2 * (2 * (A : ℝ) / (L : ℝ)) := by ring
      linarith
    have hrhs2 : (4 * (A : ℝ) / (L : ℝ)) * (3 * (L : ℝ) ^ 2 * F / (A : ℝ) + 2 * (L : ℝ) +
        156 * (L : ℝ) * δ * (A : ℝ) + 104 * (L : ℝ) * δ * (A : ℝ) ^ 2 / F) =
        12 * (L : ℝ) * F + 8 * (A : ℝ) + 624 * δ * (A : ℝ) ^ 2 +
        416 * δ * (A : ℝ) ^ 3 / F := by
      field_simp [hA_pos.ne', hL_pos.ne', hF_pos.ne']
      ring
    have hKS : (K : ℝ) * (S.card : ℝ) ≤ (2 * (A : ℝ) / (L : ℝ)) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg _)
    have hmain := hmul.trans hrhs1
    rw [hlhs, hrhs2] at hmain
    linarith [hmain, hKS]
  exact quad_le_imp_le (by positivity) hquad

-- =====================================================================
-- PART 3: Differencing identities F_a, R_a, spacing, injectivity,
--            and approximate parametrization monomial reduction
-- =====================================================================

def qOf (m d : ℕ) : ℕ := (m + d ^ 2 - 1) / d ^ 2

def fStar (m a d : ℕ) : ℤ := (qOf m d : ℤ) - (qOf m (d + a) : ℤ)

def rStar (m a d : ℕ) : ℤ :=
  -(2 * (d : ℤ) - (a : ℤ)) * (qOf m d : ℤ) +
    (2 * (d : ℤ) + 3 * (a : ℤ)) * (qOf m (d + a) : ℤ)

noncomputable def Fa (X a d : ℝ) : ℝ := X / d ^ 2 - X / (d + a) ^ 2

noncomputable def Ra (X a d : ℝ) : ℝ := X * a ^ 3 / (d ^ 2 * (d + a) ^ 2)

noncomputable def Dset (m h D : ℕ) : Finset ℕ :=
  (Finset.Icc D (2 * D)).filter (fun d : ℕ => ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h)

lemma mem_Dset_iff {m h D d : ℕ} :
    d ∈ Dset m h D ↔ D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h := by
  unfold Dset
  simp only [Finset.mem_filter, Finset.mem_Icc]
  tauto

noncomputable def Daset (m h D a : ℕ) : Finset ℕ :=
  (Dset m h D).filter (fun d => d + a ∈ Dset m h D)

lemma qOf_eq_of_mem {m h d q : ℕ} (hd : 1 ≤ d) (hh : h < d ^ 2)
    (hlo : m ≤ q * d ^ 2) (hhi : q * d ^ 2 ≤ m + h) :
    qOf m d = q := by
  have hd2 : 0 < d ^ 2 := by positivity
  unfold qOf
  have h1 : q * d ^ 2 ≤ m + d ^ 2 - 1 := by omega
  have h2 : m + d ^ 2 - 1 < (q + 1) * d ^ 2 := by
    have : (q + 1) * d ^ 2 = q * d ^ 2 + d ^ 2 := by ring
    omega
  have hle : q ≤ (m + d ^ 2 - 1) / d ^ 2 := (Nat.le_div_iff_mul_le hd2).mpr h1
  have hlt : (m + d ^ 2 - 1) / d ^ 2 < q + 1 := (Nat.div_lt_iff_lt_mul hd2).mpr h2
  omega

lemma qOf_approx {m h d : ℕ} (hd : 1 ≤ d) (hh : h < d ^ 2)
    (hex : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h) :
    0 ≤ (qOf m d : ℝ) - (m : ℝ) / (d : ℝ) ^ 2 ∧
    (qOf m d : ℝ) - (m : ℝ) / (d : ℝ) ^ 2 ≤ (h : ℝ) / (d : ℝ) ^ 2 := by
  rcases hex with ⟨q, hlo, hhi⟩
  rw [qOf_eq_of_mem hd hh hlo hhi]
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have hlo_r : (m : ℝ) ≤ (q : ℝ) * (d : ℝ) ^ 2 := by exact_mod_cast hlo
  have hhi_r : (q : ℝ) * (d : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hhi
  constructor
  · have h1 : (m : ℝ) / (d : ℝ) ^ 2 ≤ (q : ℝ) := (div_le_iff₀ hd2).mpr hlo_r
    linarith
  · have h2 : (q : ℝ) ≤ ((m : ℝ) + (h : ℝ)) / (d : ℝ) ^ 2 := (le_div_iff₀ hd2).mpr hhi_r
    rw [add_div] at h2
    linarith

lemma abs_fStar_sub_Fa {m h D a d : ℕ} (hD : 1 ≤ D) (hd : D ≤ d) (hh : h < D ^ 2)
    (hex1 : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h)
    (hex2 : ∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + h) :
    |(fStar m a d : ℝ) - Fa (m : ℝ) (a : ℝ) (d : ℝ)| ≤ (h : ℝ) / (D : ℝ) ^ 2 := by
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hd2_ge : D ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hda2_ge : D ^ 2 ≤ (d + a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 := qOf_approx (by omega) (lt_of_lt_of_le hh hd2_ge) hex1
  have h2 := qOf_approx (by omega) (lt_of_lt_of_le hh hda2_ge) hex2
  have hmono1 : (h : ℝ) / (d : ℝ) ^ 2 ≤ (h : ℝ) / (D : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg h) hD2 (by exact_mod_cast hd2_ge)
  have hmono2 : (h : ℝ) / ((d + a : ℕ) : ℝ) ^ 2 ≤ (h : ℝ) / (D : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg h) hD2 (by exact_mod_cast hda2_ge)
  have hcast : ((d + a : ℕ) : ℝ) = (d : ℝ) + (a : ℝ) := by push_cast; ring
  have hrew : (fStar m a d : ℝ) - Fa (m : ℝ) (a : ℝ) (d : ℝ) =
      ((qOf m d : ℝ) - (m : ℝ) / (d : ℝ) ^ 2) -
      ((qOf m (d + a) : ℝ) - (m : ℝ) / ((d + a : ℕ) : ℝ) ^ 2) := by
    unfold fStar Fa; rw [hcast]; push_cast; ring
  rw [hrew, abs_le]
  constructor <;> linarith

lemma Ra_eq_comb {X a d : ℝ} (hd : d ≠ 0) (hda : d + a ≠ 0) :
    Ra X a d = -(2 * d - a) * (X / d ^ 2) + (2 * d + 3 * a) * (X / (d + a) ^ 2) := by
  unfold Ra
  field_simp [hd, hda]
  ring

lemma abs_rStar_sub_Ra {m h D a d : ℕ} (hD : 1 ≤ D) (hd : D ≤ d) (ha : a ≤ D) (hh : h < D ^ 2)
    (hex1 : ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + h)
    (hex2 : ∃ q : ℕ, m ≤ q * (d + a) ^ 2 ∧ q * (d + a) ^ 2 ≤ m + h) :
    |(rStar m a d : ℝ) - Ra (m : ℝ) (a : ℝ) (d : ℝ)| ≤ 3 * (h : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := hD.trans hd
    positivity
  have hda_pos : (0 : ℝ) < (d : ℝ) + (a : ℝ) := by positivity
  have hd2_ge : D ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hda2_ge : D ^ 2 ≤ (d + a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 := qOf_approx (by omega) (lt_of_lt_of_le hh hd2_ge) hex1
  have h2 := qOf_approx (by omega) (lt_of_lt_of_le hh hda2_ge) hex2
  have hcast : ((d + a : ℕ) : ℝ) = (d : ℝ) + (a : ℝ) := by push_cast; ring
  set ε1 := (qOf m d : ℝ) - (m : ℝ) / (d : ℝ) ^ 2
  set ε2 := (qOf m (d + a) : ℝ) - (m : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2
  have hε2_hi : ε2 ≤ (h : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2 := by
    dsimp only [ε2]; rw [← hcast]; exact h2.2
  have hε2_lo : 0 ≤ ε2 := by
    dsimp only [ε2]; rw [← hcast]; exact h2.1
  have hrew : (rStar m a d : ℝ) - Ra (m : ℝ) (a : ℝ) (d : ℝ) =
      -(2 * (d : ℝ) - (a : ℝ)) * ε1 + (2 * (d : ℝ) + 3 * (a : ℝ)) * ε2 := by
    rw [Ra_eq_comb hd_pos.ne' hda_pos.ne']
    unfold rStar
    dsimp only [ε1, ε2]
    push_cast
    ring
  have had : (a : ℝ) ≤ (d : ℝ) := by exact_mod_cast (ha.trans hd)
  have hDd : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hterm1_nn : 0 ≤ (2 * (d : ℝ) - (a : ℝ)) * ε1 := mul_nonneg (by linarith) h1.1
  have hterm1_hi : (2 * (d : ℝ) - (a : ℝ)) * ε1 ≤ 3 * (h : ℝ) / (D : ℝ) := by
    have hstep1 : (2 * (d : ℝ) - (a : ℝ)) * ε1 ≤ 2 * (d : ℝ) * ((h : ℝ) / (d : ℝ) ^ 2) := by
      have ha1 : 2 * (d : ℝ) - (a : ℝ) ≤ 2 * (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul ha1 h1.2 h1.1 (by positivity)
    have hstep2 : 2 * (d : ℝ) * ((h : ℝ) / (d : ℝ) ^ 2) = 2 * (h : ℝ) / (d : ℝ) := by
      field_simp [hd_pos.ne']
    have hstep3 : 2 * (h : ℝ) / (d : ℝ) ≤ 2 * (h : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hD_pos hDd
    have hstep4 : 2 * (h : ℝ) / (D : ℝ) ≤ 3 * (h : ℝ) / (D : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hD_pos.le; linarith [Nat.cast_nonneg (α := ℝ) h]
    linarith
  have hterm2_nn : 0 ≤ (2 * (d : ℝ) + 3 * (a : ℝ)) * ε2 := mul_nonneg (by positivity) hε2_lo
  have hterm2_hi : (2 * (d : ℝ) + 3 * (a : ℝ)) * ε2 ≤ 3 * (h : ℝ) / (D : ℝ) := by
    have hstep1 : (2 * (d : ℝ) + 3 * (a : ℝ)) * ε2 ≤
        3 * ((d : ℝ) + (a : ℝ)) * ((h : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2) :=
      mul_le_mul (by linarith) hε2_hi hε2_lo (by positivity)
    have hstep2 : 3 * ((d : ℝ) + (a : ℝ)) * ((h : ℝ) / ((d : ℝ) + (a : ℝ)) ^ 2) =
        3 * (h : ℝ) / ((d : ℝ) + (a : ℝ)) := by
      field_simp [hda_pos.ne']
    have hstep3 : 3 * (h : ℝ) / ((d : ℝ) + (a : ℝ)) ≤ 3 * (h : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hD_pos (by linarith [Nat.cast_nonneg (α := ℝ) a])
    linarith
  rw [hrew, abs_le]
  constructor <;> linarith

lemma Fa_mvt_bounds {X a D x y : ℝ}
    (hX : 0 < X) (hD : 0 < D) (ha0 : 0 < a) (haD : a ≤ D)
    (hx : D ≤ x) (hxy : x < y) (hy : y ≤ 2 * D) :
    X * a / (9 * D ^ 4) * (y - x) ≤ Fa X a x - Fa X a y ∧
    Fa X a x - Fa X a y ≤ 6 * X * a / D ^ 4 * (y - x) := by
  let f' : ℝ → ℝ := fun t => -2 * X * a * (3 * t ^ 2 + 3 * t * a + a ^ 2) / (t ^ 3 * (t + a) ^ 3)
  have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt (Fa X a) (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hD (hx.trans ht.1)
    have hta_pos : 0 < t + a := by linarith
    have h1 : HasDerivAt (fun u => X / u ^ 2) (-(2 * X) / t ^ 3) t :=
      ((hasDerivAt_const t X).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht_pos.ne')).congr_deriv
        (by simp only [Nat.reduceSub, pow_one, Pi.pow_apply]; field_simp; ring)
    have h2 : HasDerivAt (fun u => X / (u + a) ^ 2) (-(2 * X) / (t + a) ^ 3) t :=
      ((hasDerivAt_const t X).div (((hasDerivAt_id' t).add_const a).pow 2)
        (pow_ne_zero 2 hta_pos.ne')).congr_deriv
        (by simp only [Nat.reduceSub, pow_one, Pi.pow_apply]; field_simp; ring)
    have hsub := h1.sub h2
    exact hsub.congr_deriv (by dsimp only [f']; field_simp [ht_pos.ne', hta_pos.ne']; ring)
  have hcont : ContinuousOn (Fa X a) (Set.Icc x y) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Fa X a) f' hxy hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc_lo : D ≤ c := hx.trans hc.1.le
  have hc_hi : c ≤ 2 * D := hc.2.le.trans hy
  have hc_pos : 0 < c := lt_of_lt_of_le hD hc_lo
  have hca_pos : 0 < c + a := by linarith
  have hca_hi : c + a ≤ 3 * D := by linarith
  have hpos_yx : 0 < y - x := sub_pos.mpr hxy
  have hdiff : Fa X a x - Fa X a y = (-f' c) * (y - x) := by
    have : Fa X a y - Fa X a x = f' c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hpos_yx.ne']
    linear_combination -this
  have hneg_lo : X * a / (9 * D ^ 4) ≤ -f' c := by
    have hnum : 6 * X * a * c ^ 2 ≤ 2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) := by
      have hp : 0 ≤ X * a * (3 * c * a + a ^ 2) := by positivity
      nlinarith [hp]
    have h1 : 6 * X * a / (c * (c + a) ^ 3) ≤ -f' c := by
      dsimp only [f']
      rw [show -(-2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) / (c ^ 3 * (c + a) ^ 3)) =
          2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) / (c ^ 3 * (c + a) ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ X * a * (3 * c * a + a ^ 2) * (c * (c + a) ^ 3) := by positivity
      nlinarith [hp]
    have hden : c * (c + a) ^ 3 ≤ (2 * D) * (3 * D) ^ 3 := by
      have hp : (c + a) ^ 3 ≤ (3 * D) ^ 3 := pow_le_pow_left₀ hca_pos.le hca_hi 3
      exact mul_le_mul hc_hi hp (by positivity) (by positivity)
    have h2 : 6 * X * a / ((2 * D) * (3 * D) ^ 3) ≤ 6 * X * a / (c * (c + a) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hrew : 6 * X * a / ((2 * D) * (3 * D) ^ 3) = X * a / (9 * D ^ 4) := by
      field_simp [hD.ne']; ring
    linarith
  have hneg_hi : -f' c ≤ 6 * X * a / D ^ 4 := by
    have hnum : 2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) ≤ 6 * X * a * (c + a) ^ 2 := by
      have : 3 * c ^ 2 + 3 * c * a + a ^ 2 ≤ 3 * (c + a) ^ 2 := by
        nlinarith [mul_pos hc_pos ha0, sq_nonneg a]
      have hXa : 0 ≤ X * a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hXa]
    have h1 : -f' c ≤ 6 * X * a / (c ^ 3 * (c + a)) := by
      dsimp only [f']
      rw [show -(-2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) / (c ^ 3 * (c + a) ^ 3)) =
          2 * X * a * (3 * c ^ 2 + 3 * c * a + a ^ 2) / (c ^ 3 * (c + a) ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (c + a) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ c ^ 3 * (c + a))]
    have hden : D ^ 4 ≤ c ^ 3 * (c + a) := by
      have hp : D ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ hD.le hc_lo 3
      have hca_ge : D ≤ c + a := by linarith
      calc
        D ^ 4 = D ^ 3 * D := by ring
        _ ≤ c ^ 3 * (c + a) := mul_le_mul hp hca_ge hD.le (by positivity)
    have h2 : 6 * X * a / (c ^ 3 * (c + a)) ≤ 6 * X * a / D ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    linarith
  rw [hdiff]
  exact ⟨mul_le_mul_of_nonneg_right hneg_lo hpos_yx.le, mul_le_mul_of_nonneg_right hneg_hi hpos_yx.le⟩

lemma Ra_mvt_lower {X a D x y : ℝ}
    (hX : 0 < X) (hD : 0 < D) (ha0 : 0 < a) (haD : a ≤ D)
    (hx : D ≤ x) (hxy : x < y) (hy : y ≤ 2 * D) :
    X * a ^ 3 / (27 * D ^ 5) * (y - x) ≤ Ra X a x - Ra X a y := by
  let r' : ℝ → ℝ := fun t => -2 * X * a ^ 3 * (2 * t + a) / (t ^ 3 * (t + a) ^ 3)
  have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt (Ra X a) (r' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hD (hx.trans ht.1)
    have hta_pos : 0 < t + a := by linarith
    have hprod : HasDerivAt (fun u => u ^ 2 * (u + a) ^ 2)
        (2 * t * (t + a) ^ 2 + t ^ 2 * (2 * (t + a))) t := by
      have h1 : HasDerivAt (fun u => u ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun u => (u + a) ^ 2) (2 * (t + a)) t :=
        (((hasDerivAt_id' t).add_const a).pow 2).congr_deriv
          (by simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one])
      exact (h1.mul h2).congr_deriv (by ring)
    have hm := (hasDerivAt_const t (X * a ^ 3)).div hprod
      (mul_ne_zero (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hta_pos.ne'))
    exact hm.congr_deriv (by dsimp only [r']; field_simp; ring)
  have hcont : ContinuousOn (Ra X a) (Set.Icc x y) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Ra X a) r' hxy hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc_lo : D ≤ c := hx.trans hc.1.le
  have hc_hi : c ≤ 2 * D := hc.2.le.trans hy
  have hc_pos : 0 < c := lt_of_lt_of_le hD hc_lo
  have hca_pos : 0 < c + a := by linarith
  have hca_hi : c + a ≤ 3 * D := by linarith
  have hpos_yx : 0 < y - x := sub_pos.mpr hxy
  have hdiff : Ra X a x - Ra X a y = (-r' c) * (y - x) := by
    have : Ra X a y - Ra X a x = r' c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hpos_yx.ne']
    linear_combination -this
  have hneg_lo : X * a ^ 3 / (27 * D ^ 5) ≤ -r' c := by
    have h1 : 4 * X * a ^ 3 / (c ^ 2 * (c + a) ^ 3) ≤ -r' c := by
      dsimp only [r']
      rw [show -(-2 * X * a ^ 3 * (2 * c + a) / (c ^ 3 * (c + a) ^ 3)) =
          2 * X * a ^ 3 * (2 * c + a) / (c ^ 3 * (c + a) ^ 3) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ X * a ^ 3 * c ^ 2 * (c + a) ^ 3 * a := by positivity
      nlinarith [hp]
    have hden : c ^ 2 * (c + a) ^ 3 ≤ (2 * D) ^ 2 * (3 * D) ^ 3 := by
      have hp1 : c ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ hc_pos.le hc_hi 2
      have hp2 : (c + a) ^ 3 ≤ (3 * D) ^ 3 := pow_le_pow_left₀ hca_pos.le hca_hi 3
      exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
    have h2 : 4 * X * a ^ 3 / ((2 * D) ^ 2 * (3 * D) ^ 3) ≤ 4 * X * a ^ 3 / (c ^ 2 * (c + a) ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hrew : 4 * X * a ^ 3 / ((2 * D) ^ 2 * (3 * D) ^ 3) = X * a ^ 3 / (27 * D ^ 5) := by
      field_simp [hD.ne']; ring
    linarith
  rw [hdiff]
  exact mul_le_mul_of_nonneg_right hneg_lo hpos_yx.le

lemma Da_gap_spacing {m h D a d₁ d₂ : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (ha1 : 1 ≤ a) (haD : a ≤ D)
    (h4h : 4 * h ≤ D ^ 2) (h18 : 18 * h * D ^ 2 < m)
    (hd₁ : d₁ ∈ Daset m h D a) (hd₂ : d₂ ∈ Daset m h D a) (hlt : d₁ < d₂) :
    (D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ)) ≤ (d₂ : ℝ) - (d₁ : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hhD2 : h < D ^ 2 := by
    have : 1 ≤ D ^ 2 := by nlinarith
    omega
  have hd₁D := (Finset.mem_filter.mp hd₁).1
  have hd₁aD := (Finset.mem_filter.mp hd₁).2
  have hd₂D := (Finset.mem_filter.mp hd₂).1
  have hd₂aD := (Finset.mem_filter.mp hd₂).2
  have hd₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁D).1
  have hd₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂D).1
  have hf1 := abs_fStar_sub_Fa hD hd₁I.1 hhD2 (Finset.mem_filter.mp hd₁D).2 (Finset.mem_filter.mp hd₁aD).2
  have hf2 := abs_fStar_sub_Fa hD hd₂I.1 hhD2 (Finset.mem_filter.mp hd₂D).2 (Finset.mem_filter.mp hd₂aD).2
  have hmvt := Fa_mvt_bounds (x := (d₁ : ℝ)) (y := (d₂ : ℝ)) hm_pos hD_pos ha_pos (by exact_mod_cast haD)
    (by exact_mod_cast hd₁I.1) (by exact_mod_cast hlt) (by push_cast; exact_mod_cast hd₂I.2)
  have h1_le_diff : (1 : ℝ) ≤ (d₂ : ℝ) - (d₁ : ℝ) := by
    have : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hlt
    linarith
  have hne : fStar m a d₁ ≠ fStar m a d₂ := by
    intro heq
    have hfa_le : Fa (m : ℝ) (a : ℝ) (d₁ : ℝ) - Fa (m : ℝ) (a : ℝ) (d₂ : ℝ) ≤ 2 * (h : ℝ) / (D : ℝ) ^ 2 := by
      obtain ⟨h1a, h1b⟩ := abs_le.mp hf1
      obtain ⟨h2a, h2b⟩ := abs_le.mp hf2
      rw [heq] at h1a h1b
      have h2r : 2 * (h : ℝ) / (D : ℝ) ^ 2 = 2 * ((h : ℝ) / (D : ℝ) ^ 2) := by ring
      linarith
    have hfa_ge : (m : ℝ) * (a : ℝ) / (9 * (D : ℝ) ^ 4) ≤
        Fa (m : ℝ) (a : ℝ) (d₁ : ℝ) - Fa (m : ℝ) (a : ℝ) (d₂ : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1_le_diff (by positivity : 0 ≤ (m : ℝ) * (a : ℝ) / (9 * (D : ℝ) ^ 4))
      linarith [hmvt.1]
    have hlt_imp : (m : ℝ) * (a : ℝ) / (9 * (D : ℝ) ^ 4) ≤ 2 * (h : ℝ) / (D : ℝ) ^ 2 := hfa_ge.trans hfa_le
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hlt_imp
    have h18_r : 18 * (h : ℝ) * (D : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast h18
    have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    have : 18 * (h : ℝ) * (D : ℝ) ^ 4 < (m : ℝ) * (a : ℝ) * (D : ℝ) ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_right h18_r hD2_pos,
        mul_le_mul_of_nonneg_left ha_ge1 (by positivity : (0 : ℝ) ≤ (m : ℝ) * (D : ℝ) ^ 2)]
    linarith
  have hfa_pos : 0 < Fa (m : ℝ) (a : ℝ) (d₁ : ℝ) - Fa (m : ℝ) (a : ℝ) (d₂ : ℝ) := by
    have : 0 < (m : ℝ) * (a : ℝ) / (9 * (D : ℝ) ^ 4) * ((d₂ : ℝ) - (d₁ : ℝ)) := by positivity
    linarith [hmvt.1]
  have h2h_le : 2 * (h : ℝ) / (D : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 * (h : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast h4h
    linarith
  have hgt : fStar m a d₂ < fStar m a d₁ := by
    by_contra hle
    push_neg at hle
    have hle_r : (fStar m a d₁ : ℝ) ≤ (fStar m a d₂ : ℝ) := by exact_mod_cast hle
    have hlt_z : fStar m a d₁ < fStar m a d₂ := lt_of_le_of_ne hle hne
    have hgap_r : (1 : ℝ) ≤ (fStar m a d₂ : ℝ) - (fStar m a d₁ : ℝ) := by
      have : fStar m a d₁ + 1 ≤ fStar m a d₂ := by omega
      exact_mod_cast (by omega : 1 ≤ fStar m a d₂ - fStar m a d₁)
    obtain ⟨h1a, h1b⟩ := abs_le.mp hf1
    obtain ⟨h2a, h2b⟩ := abs_le.mp hf2
    have h2r : 2 * (h : ℝ) / (D : ℝ) ^ 2 = 2 * ((h : ℝ) / (D : ℝ) ^ 2) := by ring
    linarith
  have hgap_z : (1 : ℝ) ≤ (fStar m a d₁ : ℝ) - (fStar m a d₂ : ℝ) := by
    have : 1 ≤ fStar m a d₁ - fStar m a d₂ := by omega
    exact_mod_cast this
  have hfa_ge_half : (1 / 2 : ℝ) ≤ Fa (m : ℝ) (a : ℝ) (d₁ : ℝ) - Fa (m : ℝ) (a : ℝ) (d₂ : ℝ) := by
    obtain ⟨h1a, h1b⟩ := abs_le.mp hf1
    obtain ⟨h2a, h2b⟩ := abs_le.mp hf2
    have h2r : 2 * (h : ℝ) / (D : ℝ) ^ 2 = 2 * ((h : ℝ) / (D : ℝ) ^ 2) := by ring
    linarith
  have h6 : (1 / 2 : ℝ) ≤ 6 * (m : ℝ) * (a : ℝ) / (D : ℝ) ^ 4 * ((d₂ : ℝ) - (d₁ : ℝ)) :=
    hfa_ge_half.trans hmvt.2
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (D : ℝ) ^ 4)
  have hrew : 6 * (m : ℝ) * (a : ℝ) / (D : ℝ) ^ 4 * ((d₂ : ℝ) - (d₁ : ℝ)) * (D : ℝ) ^ 4 =
      6 * (m : ℝ) * (a : ℝ) * ((d₂ : ℝ) - (d₁ : ℝ)) := by
    field_simp [hD_pos.ne']
  linarith

lemma Da_card_le_Fa {m h D a : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (ha1 : 1 ≤ a) (haD : a ≤ D)
    (h4h : 4 * h ≤ D ^ 2) (h18 : 18 * h * D ^ 2 < m) :
    ((Daset m h D a).card : ℝ) ≤ 12 * (m : ℝ) * (a : ℝ) / (D : ℝ) ^ 3 + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hmem : ∀ d ∈ Daset m h D a, D ≤ d ∧ d ≤ 2 * D := fun d hd =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
  have hgap : ∀ x ∈ Daset m h D a, ∀ y ∈ Daset m h D a, x < y →
      (D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ)) ≤ (y : ℝ) - (x : ℝ) :=
    fun x hx y hy hxy => Da_gap_spacing hm hD ha1 haD h4h h18 hx hy hxy
  have hc := card_le_of_gap (by omega : D ≤ 2 * D) (by positivity) hmem hgap
  have hsub : ((2 * D - D : ℕ) : ℝ) = (D : ℝ) := by
    rw [show 2 * D - D = D by omega]
  rw [hsub] at hc
  have hrew : (D : ℝ) / ((D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ))) =
      12 * (m : ℝ) * (a : ℝ) / (D : ℝ) ^ 3 := by
    field_simp [hD_pos.ne', hm_pos.ne', ha_pos.ne']
  linarith

lemma rStar_fiber_card_le {m h D a : ℕ} (r : ℤ)
    (hm : 1 ≤ m) (hD : 1 ≤ D) (ha1 : 1 ≤ a) (haD : a ≤ D)
    (h4h : 4 * h ≤ D ^ 2) (h18 : 18 * h * D ^ 2 < m) :
    (((Daset m h D a).filter (fun d => rStar m a d = r)).card : ℝ) ≤
      1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1 := by
  set Fib := (Daset m h D a).filter (fun d => rStar m a d = r)
  by_cases hFe : Fib.Nonempty
  · set d₁ := Fib.min' hFe
    set d₂ := Fib.max' hFe
    have hd₁F := Fib.min'_mem hFe
    have hd₂F := Fib.max'_mem hFe
    have hle : d₁ ≤ d₂ := Finset.min'_le Fib d₂ hd₂F
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hsub : Fib ⊆ {d₁} := by
        intro d hd
        rw [Finset.mem_singleton]
        have h1 : d₁ ≤ d := Finset.min'_le Fib d hd
        have h2 : d ≤ d₂ := Finset.le_max' Fib d hd
        omega
      have hc : (Fib.card : ℝ) ≤ 1 := by
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        exact_mod_cast this
      have : 0 ≤ 1944 * (h : ℝ) / (a : ℝ) ^ 2 := by positivity
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have hhD2 : h < D ^ 2 := by have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD; omega
      have hd₁Da := (Finset.mem_filter.mp hd₁F).1
      have hd₂Da := (Finset.mem_filter.mp hd₂F).1
      have hr₁ : rStar m a d₁ = r := (Finset.mem_filter.mp hd₁F).2
      have hr₂ : rStar m a d₂ = r := (Finset.mem_filter.mp hd₂F).2
      have hd₁D := (Finset.mem_filter.mp hd₁Da).1
      have hd₁aD := (Finset.mem_filter.mp hd₁Da).2
      have hd₂D := (Finset.mem_filter.mp hd₂Da).1
      have hd₂aD := (Finset.mem_filter.mp hd₂Da).2
      have hd₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁D).1
      have hd₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂D).1
      have habs1 := abs_rStar_sub_Ra hD hd₁I.1 haD hhD2 (Finset.mem_filter.mp hd₁D).2 (Finset.mem_filter.mp hd₁aD).2
      have habs2 := abs_rStar_sub_Ra hD hd₂I.1 haD hhD2 (Finset.mem_filter.mp hd₂D).2 (Finset.mem_filter.mp hd₂aD).2
      have hRa_diff : Ra (m : ℝ) (a : ℝ) (d₁ : ℝ) - Ra (m : ℝ) (a : ℝ) (d₂ : ℝ) ≤ 6 * (h : ℝ) / (D : ℝ) := by
        obtain ⟨h1a, h1b⟩ := abs_le.mp habs1
        obtain ⟨h2a, h2b⟩ := abs_le.mp habs2
        rw [hr₁] at h1a h1b
        rw [hr₂] at h2a h2b
        have h6r : 6 * (h : ℝ) / (D : ℝ) = 2 * (3 * (h : ℝ) / (D : ℝ)) := by ring
        linarith
      have hmvt := Ra_mvt_lower (x := (d₁ : ℝ)) (y := (d₂ : ℝ)) hm_pos hD_pos ha_pos (by exact_mod_cast haD)
        (by exact_mod_cast hd₁I.1) (by exact_mod_cast hlt) (by push_cast; exact_mod_cast hd₂I.2)
      have hspan : ((d₂ - d₁ : ℕ) : ℝ) ≤ 162 * (h : ℝ) * (D : ℝ) ^ 4 / ((m : ℝ) * (a : ℝ) ^ 3) := by
        have hsub : ((d₂ - d₁ : ℕ) : ℝ) = (d₂ : ℝ) - (d₁ : ℝ) := Nat.cast_sub hlt.le
        rw [hsub, le_div_iff₀ (by positivity)]
        have h1 : (m : ℝ) * (a : ℝ) ^ 3 / (27 * (D : ℝ) ^ 5) * ((d₂ : ℝ) - (d₁ : ℝ)) ≤
            6 * (h : ℝ) / (D : ℝ) := hmvt.trans hRa_diff
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 27 * (D : ℝ) ^ 5)
        have hl : (m : ℝ) * (a : ℝ) ^ 3 / (27 * (D : ℝ) ^ 5) * ((d₂ : ℝ) - (d₁ : ℝ)) *
            (27 * (D : ℝ) ^ 5) = ((d₂ : ℝ) - (d₁ : ℝ)) * ((m : ℝ) * (a : ℝ) ^ 3) := by
          field_simp [hD_pos.ne']
        have hr : 6 * (h : ℝ) / (D : ℝ) * (27 * (D : ℝ) ^ 5) = 162 * (h : ℝ) * (D : ℝ) ^ 4 := by
          field_simp [hD_pos.ne']; ring
        linarith
      have hc := card_le_of_gap hlt.le
        (by positivity : 0 < (D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ)))
        (fun d hd => ⟨Finset.min'_le Fib d hd, Finset.le_max' Fib d hd⟩)
        (fun x hx y hy hxy => Da_gap_spacing hm hD ha1 haD h4h h18
          (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
      have hdiv : ((d₂ - d₁ : ℕ) : ℝ) / ((D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ))) ≤
          1944 * (h : ℝ) / (a : ℝ) ^ 2 := by
        have h1 := div_le_div_of_nonneg_right hspan (by positivity : 0 ≤ (D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ)))
        have hrew : (162 * (h : ℝ) * (D : ℝ) ^ 4 / ((m : ℝ) * (a : ℝ) ^ 3)) /
            ((D : ℝ) ^ 4 / (12 * (m : ℝ) * (a : ℝ))) = 1944 * (h : ℝ) / (a : ℝ) ^ 2 := by
          field_simp [hD_pos.ne', hm_pos.ne', ha_pos.ne']; ring
        linarith
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    rw [hFe, Finset.card_empty, Nat.cast_zero]
    positivity

lemma rStar_injOn {m h D a : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (ha1 : 1 ≤ a) (haD : a ≤ D)
    (h4h : 4 * h ≤ D ^ 2) (h18 : 18 * h * D ^ 2 < m)
    (hinj : 1944 * (h : ℝ) < (a : ℝ) ^ 2) :
    Set.InjOn (rStar m a) (Daset m h D a : Set ℕ) := by
  intro d₁ hd₁ d₂ hd₂ heq
  rw [Finset.mem_coe] at hd₁ hd₂
  by_contra hne
  set Fib := (Daset m h D a).filter (fun d => rStar m a d = rStar m a d₁)
  have hsub : ({d₁, d₂} : Finset ℕ) ⊆ Fib := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd2
    · exact Finset.mem_filter.mpr ⟨hd₁, rfl⟩
    · rw [Finset.mem_singleton.mp hd2]
      exact Finset.mem_filter.mpr ⟨hd₂, heq.symm⟩
  have hcard2 : 2 ≤ Fib.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at h1
    exact h1
  have hfib := rStar_fiber_card_le (rStar m a d₁) hm hD ha1 haD h4h h18
  have hlt1 : 1944 * (h : ℝ) / (a : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hinj
  have hcard2_r : (2 : ℝ) ≤ (Fib.card : ℝ) := by exact_mod_cast hcard2
  linarith

lemma Da_card_le_Ra {m h D a : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (ha1 : 1 ≤ a) (haD : a ≤ D)
    (h4h : 4 * h ≤ D ^ 2) (h6h : 6 * h ≤ D) (h18 : 18 * h * D ^ 2 < m) :
    ((Daset m h D a).card : ℝ) ≤
      (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) * ((m : ℝ) * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 + 2) := by
  set Da := Daset m h D a
  set Rimg : Finset ℤ := Da.image (rStar m a)
  have hhD2 : h < D ^ 2 := by have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD; omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have h3h_le : 3 * (h : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hD_pos]
    have : 6 * (h : ℝ) ≤ (D : ℝ) := by exact_mod_cast h6h
    linarith
  have hRimg_card : (Rimg.card : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 + 2 := by
    by_cases hRe : Rimg.Nonempty
    · set rmin := Rimg.min' hRe
      set rmax := Rimg.max' hRe
      have hsub : Rimg ⊆ Finset.Icc rmin rmax := fun r hr =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Rimg r hr, Finset.le_max' Rimg r hr⟩
      obtain ⟨d₁, hd₁, hr₁⟩ := Finset.mem_image.mp (Finset.min'_mem Rimg hRe)
      obtain ⟨d₂, hd₂, hr₂⟩ := Finset.mem_image.mp (Finset.max'_mem Rimg hRe)
      replace hr₁ : _ = rmin := hr₁
      replace hr₂ : _ = rmax := hr₂
      have hd₁D := (Finset.mem_filter.mp hd₁).1
      have hd₁aD := (Finset.mem_filter.mp hd₁).2
      have hd₂D := (Finset.mem_filter.mp hd₂).1
      have hd₂aD := (Finset.mem_filter.mp hd₂).2
      have hd₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁D).1
      have hd₂I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂D).1
      have habs1 := abs_rStar_sub_Ra hD hd₁I.1 haD hhD2 (Finset.mem_filter.mp hd₁D).2 (Finset.mem_filter.mp hd₁aD).2
      have habs2 := abs_rStar_sub_Ra hD hd₂I.1 haD hhD2 (Finset.mem_filter.mp hd₂D).2 (Finset.mem_filter.mp hd₂aD).2
      have hRa1_nn : 0 ≤ Ra (m : ℝ) (a : ℝ) (d₁ : ℝ) := by unfold Ra; positivity
      have hRa2_hi : Ra (m : ℝ) (a : ℝ) (d₂ : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 := by
        unfold Ra
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hD_le_d2 : (D : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂I.1
        have h1 : (D : ℝ) ^ 2 ≤ (d₂ : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le_d2 2
        have h2 : (D : ℝ) ^ 2 ≤ ((d₂ : ℝ) + (a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hD_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) a]) 2
        calc
          (D : ℝ) ^ 4 = (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by ring
          _ ≤ (d₂ : ℝ) ^ 2 * ((d₂ : ℝ) + (a : ℝ)) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h1 := abs_le.mp habs1
      have h2 := abs_le.mp habs2
      have hr_diff : (rmax : ℝ) - (rmin : ℝ) ≤ (m : ℝ) * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 + 1 := by
        rw [← hr₁, ← hr₂]; linarith
      have hrle : rmin ≤ rmax := Finset.min'_le Rimg rmax (Finset.max'_mem Rimg hRe)
      have hicc : ((Finset.Icc rmin rmax).card : ℝ) = (rmax : ℝ) - (rmin : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ rmax + 1 - rmin := by omega
        have hcast : ((rmax + 1 - rmin).toNat : ℝ) = ((rmax + 1 - rmin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; push_cast; ring
      have hc : (Rimg.card : ℝ) ≤ ((Finset.Icc rmin rmax).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card hsub
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hRe
      rw [hRe, Finset.card_empty, Nat.cast_zero]
      positivity
  have hpart : Da.card = ∑ r ∈ Rimg, (Da.filter (fun d => rStar m a d = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := rStar m a) (t := Rimg)]
    intro d hd; exact Finset.mem_image_of_mem (rStar m a) hd
  have hDar : (Da.card : ℝ) = ∑ r ∈ Rimg, ((Da.filter (fun d => rStar m a d = r)).card : ℝ) := by
    exact_mod_cast hpart
  rw [hDar]
  calc
    ∑ r ∈ Rimg, ((Da.filter (fun d => rStar m a d = r)).card : ℝ)
        ≤ ∑ _r ∈ Rimg, (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) :=
          Finset.sum_le_sum fun r _ => rStar_fiber_card_le r hm hD ha1 haD h4h h18
    _ = (Rimg.card : ℝ) * (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) * (Rimg.card : ℝ) := mul_comm _ _
    _ ≤ (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) * ((m : ℝ) * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 + 2) :=
          mul_le_mul_of_nonneg_left hRimg_card (by positivity)

lemma Fa_eq_Ra_sqrt {X a d : ℝ} (hX : 0 < X) (ha : 0 < a) (hd : 0 < d) :
    Fa X a d =
      2 * X ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4) * (Ra X a d) ^ ((3 : ℝ) / 4) *
        Real.sqrt (1 + a ^ 2 / (4 * d * (d + a))) := by
  have hda : 0 < d + a := by linarith
  have hFa_nn : 0 ≤ Fa X a d := by
    unfold Fa
    have h1 : d ^ 2 ≤ (d + a) ^ 2 := pow_le_pow_left₀ hd.le (by linarith) 2
    have h2 : X / (d + a) ^ 2 ≤ X / d ^ 2 := div_le_div_of_nonneg_left hX.le (by positivity) h1
    linarith
  have hRa_pos : 0 < Ra X a d := by unfold Ra; positivity
  have hrhs_nn : 0 ≤ 2 * X ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4) * (Ra X a d) ^ ((3 : ℝ) / 4) *
      Real.sqrt (1 + a ^ 2 / (4 * d * (d + a))) := by positivity
  -- Prove equality by squaring both nonnegative sides
  have hsq : (Fa X a d) ^ 2 =
      (2 * X ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4) * (Ra X a d) ^ ((3 : ℝ) / 4) *
        Real.sqrt (1 + a ^ 2 / (4 * d * (d + a)))) ^ 2 := by
    have hsqrt_sq : Real.sqrt (1 + a ^ 2 / (4 * d * (d + a))) ^ 2 =
        1 + a ^ 2 / (4 * d * (d + a)) := Real.sq_sqrt (by positivity)
    have hpow_simp : (2 * X ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4) * (Ra X a d) ^ ((3 : ℝ) / 4)) ^ 2 =
        4 * X ^ ((1 : ℝ) / 2) * a ^ (-(5 : ℝ) / 2) * (Ra X a d) ^ ((3 : ℝ) / 2) := by
      have hX2 : (X ^ ((1 : ℝ) / 4)) ^ 2 = X ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
      have ha2 : (a ^ (-(5 : ℝ) / 4)) ^ 2 = a ^ (-(5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
      have hR2 : ((Ra X a d) ^ ((3 : ℝ) / 4)) ^ 2 = (Ra X a d) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRa_pos.le]; norm_num
      calc
        (2 * X ^ ((1 : ℝ) / 4) * a ^ (-(5 : ℝ) / 4) * (Ra X a d) ^ ((3 : ℝ) / 4)) ^ 2
            = 4 * (X ^ ((1 : ℝ) / 4)) ^ 2 * (a ^ (-(5 : ℝ) / 4)) ^ 2 *
                ((Ra X a d) ^ ((3 : ℝ) / 4)) ^ 2 := by ring
        _ = 4 * X ^ ((1 : ℝ) / 2) * a ^ (-(5 : ℝ) / 2) * (Ra X a d) ^ ((3 : ℝ) / 2) := by
              rw [hX2, ha2, hR2]
    have hRa32 : (Ra X a d) ^ ((3 : ℝ) / 2) =
        X ^ ((3 : ℝ) / 2) * a ^ ((9 : ℝ) / 2) / (d ^ 3 * (d + a) ^ 3) := by
      unfold Ra
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hX.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le,
        ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le,
        ← Real.rpow_natCast (d + a) 2, ← Real.rpow_mul hda.le]
      norm_num
    have hcombine : 4 * X ^ ((1 : ℝ) / 2) * a ^ (-(5 : ℝ) / 2) * (Ra X a d) ^ ((3 : ℝ) / 2) =
        4 * X ^ 2 * a ^ 2 / (d ^ 3 * (d + a) ^ 3) := by
      rw [hRa32]
      have hXcomb : X ^ ((1 : ℝ) / 2) * X ^ ((3 : ℝ) / 2) = X ^ 2 := by
        rw [← Real.rpow_add hX]; norm_num
      have hacomb : a ^ (-(5 : ℝ) / 2) * a ^ ((9 : ℝ) / 2) = a ^ 2 := by
        rw [← Real.rpow_add ha]; norm_num
      calc
        4 * X ^ ((1 : ℝ) / 2) * a ^ (-(5 : ℝ) / 2) *
            (X ^ ((3 : ℝ) / 2) * a ^ ((9 : ℝ) / 2) / (d ^ 3 * (d + a) ^ 3))
            = 4 * (X ^ ((1 : ℝ) / 2) * X ^ ((3 : ℝ) / 2)) *
                (a ^ (-(5 : ℝ) / 2) * a ^ ((9 : ℝ) / 2)) / (d ^ 3 * (d + a) ^ 3) := by ring
        _ = 4 * X ^ 2 * a ^ 2 / (d ^ 3 * (d + a) ^ 3) := by rw [hXcomb, hacomb]
    rw [mul_pow, hpow_simp, hsqrt_sq, hcombine]
    unfold Fa
    field_simp [hd.ne', hda.ne']
    ring
  nlinarith

set_option maxHeartbeats 1600000 in
lemma Fa_approx_monomial {m h D A a d : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hA : 1 ≤ A) (ha1 : A ≤ a) (ha2 : a ≤ 2 * A)
    (h2AD : 2 * A ≤ D)
    (hh_le : (h : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5))
    (hhD2 : h < D ^ 2)
    (hRmin2 : 2 ≤ (m : ℝ) * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4))
    (hRmin6 : 6 * (h : ℝ) / (D : ℝ) ≤ (m : ℝ) * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4))
    (h4XA5 : 4 * (m : ℝ) * (A : ℝ) ^ 5 ≤ (m : ℝ) ^ ((1 : ℝ) / 5) * (D : ℝ) ^ 5)
    (hd : d ∈ Daset m h D a) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let r := (rStar m a d).toNat
    X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) ≤ (r : ℝ) ∧
    (r : ℝ) ≤ 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 ∧
    |(fStar m a d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)| ≤
      15 * H / (A : ℝ) ^ 2 := by
  intro X H r
  have hm_pos : 0 < X := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have : 1 ≤ a := hA.trans ha1
    positivity
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hdD := (Finset.mem_filter.mp hd).1
  have hdaD := (Finset.mem_filter.mp hd).2
  have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 1 ≤ d := hD.trans hdI.1
    positivity
  have hda_pos : (0 : ℝ) < (d : ℝ) + (a : ℝ) := by positivity
  have haD : a ≤ D := by omega
  set Rmin := X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4)
  have hRmin_pos : 0 < Rmin := by positivity
  have hRa_lo : 2 * Rmin ≤ Ra X (a : ℝ) (d : ℝ) := by
    unfold Ra
    have hnum : X * (A : ℝ) ^ 3 ≤ X * (a : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le (by exact_mod_cast ha1) 3) hm_pos.le
    have hden : (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 * (3 * (D : ℝ)) ^ 2 := by
      have h1 : (d : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hd_pos.le (by exact_mod_cast hdI.2) 2
      have h2 : ((d : ℝ) + (a : ℝ)) ^ 2 ≤ (3 * (D : ℝ)) ^ 2 := by
        have hda_le : (d : ℝ) + (a : ℝ) ≤ 3 * (D : ℝ) := by
          have : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hdI.2
          have : (a : ℝ) ≤ (D : ℝ) := by exact_mod_cast haD
          linarith
        exact pow_le_pow_left₀ hda_pos.le hda_le 2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hstep := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hrew : X * (A : ℝ) ^ 3 / ((2 * (D : ℝ)) ^ 2 * (3 * (D : ℝ)) ^ 2) = 2 * Rmin := by
      dsimp only [Rmin]; field_simp [hD_pos.ne']; ring
    linarith
  have hRa_hi : Ra X (a : ℝ) (d : ℝ) ≤ 8 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 := by
    unfold Ra
    have hnum : X * (a : ℝ) ^ 3 ≤ X * (2 * (A : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le (by exact_mod_cast ha2) 3) hm_pos.le
    have hden : (D : ℝ) ^ 4 ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := by
      have h1 : (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
        pow_le_pow_left₀ hD_pos.le (by exact_mod_cast hdI.1) 2
      have h2 : (D : ℝ) ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hD_pos.le (by
          have : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
          linarith) 2
      calc
        (D : ℝ) ^ 4 = (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by ring
        _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hstep := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hrew : X * (2 * (A : ℝ)) ^ 3 / (D : ℝ) ^ 4 = 8 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 := by ring
    linarith
  have habs_r := abs_rStar_sub_Ra hD hdI.1 haD hhD2 (Finset.mem_filter.mp hdD).2 (Finset.mem_filter.mp hdaD).2
  have hrZ_lo : Rmin ≤ (rStar m a d : ℝ) := by
    have := (abs_le.mp habs_r).1
    have h36 : 6 * (h : ℝ) / (D : ℝ) = 2 * (3 * (h : ℝ) / (D : ℝ)) := by ring
    linarith
  have hrZ_nn : 0 ≤ rStar m a d := by
    have : (0 : ℝ) ≤ (rStar m a d : ℝ) := by linarith
    exact_mod_cast this
  have hr_eq : (r : ℝ) = (rStar m a d : ℝ) := by
    dsimp only [r]
    exact_mod_cast Int.toNat_of_nonneg hrZ_nn
  have hr_lo : Rmin ≤ (r : ℝ) := by rw [hr_eq]; exact hrZ_lo
  have hr_hi : (r : ℝ) ≤ 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 := by
    rw [hr_eq]
    have h1 := (abs_le.mp habs_r).2
    have h2 : 3 * (h : ℝ) / (D : ℝ) ≤ X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 := by
      dsimp only [Rmin] at hRmin6
      have : 0 ≤ X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 := by positivity
      have h36 : 6 * (h : ℝ) / (D : ℝ) = 2 * (3 * (h : ℝ) / (D : ℝ)) := by ring
      have h72 : X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) = (X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4) / 72 := by ring
      linarith
    have h8 : 8 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 = 8 * (X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4) := by ring
    have h9 : 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 = 9 * (X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4) := by ring
    linarith
  -- Now bound the 3 error terms
  -- Error 1: |fStar - Fa| <= h / D^2 <= H / (2 * A^2)
  have herr1 : |(fStar m a d : ℝ) - Fa X (a : ℝ) (d : ℝ)| ≤ H / (2 * (A : ℝ) ^ 2) := by
    have hf := abs_fStar_sub_Fa hD hdI.1 hhD2 (Finset.mem_filter.mp hdD).2 (Finset.mem_filter.mp hdaD).2
    have h1 : (h : ℝ) / (D : ℝ) ^ 2 ≤ H / (D : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hh_le (by positivity)
    have h2 : H / (D : ℝ) ^ 2 ≤ H / (2 * (A : ℝ) ^ 2) := by
      refine div_le_div_of_nonneg_left hH_pos.le (by positivity) ?_
      have h2A : 2 * (A : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2AD
      nlinarith
    linarith
  -- Error 2: |Fa - 2*X^(1/4)*a^(-5/4)*Ra^(3/4)| <= H / (2 * A^2)
  have herr2 : |Fa X (a : ℝ) (d : ℝ) -
      2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4)| ≤
      H / (2 * (A : ℝ) ^ 2) := by
    set B := 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4)
    have hB_nn : 0 ≤ B := by dsimp only [B]; unfold Ra; positivity
    set t := (a : ℝ) ^ 2 / (4 * (d : ℝ) * ((d : ℝ) + (a : ℝ)))
    have ht_nn : 0 ≤ t := by positivity
    have hFa_id : Fa X (a : ℝ) (d : ℝ) = B * Real.sqrt (1 + t) := Fa_eq_Ra_sqrt hm_pos ha_pos hd_pos
    have h1_le_sqrt : 1 ≤ Real.sqrt (1 + t) := by
      have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + t)
      rwa [Real.sqrt_one] at this
    have hdiff_nn : 0 ≤ Fa X (a : ℝ) (d : ℝ) - B := by
      rw [hFa_id]; nlinarith
    have hdiff_le : Fa X (a : ℝ) (d : ℝ) - B ≤ B * (t / 2) := by
      rw [hFa_id]
      have hs := sqrt_one_add_le ht_nn
      nlinarith
    have hB_le : B ≤ 2 * X * (a : ℝ) / (D : ℝ) ^ 3 := by
      have hRa_le : Ra X (a : ℝ) (d : ℝ) ≤ X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 := by
        unfold Ra
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1 : (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le (by exact_mod_cast hdI.1) 2
        have h2 : (D : ℝ) ^ 2 ≤ ((d : ℝ) + (a : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hD_pos.le (by have : (D : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hdI.1); linarith) 2
        calc (D : ℝ) ^ 4 = (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by ring
          _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) + (a : ℝ)) ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrp : (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) ≤ (X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by unfold Ra; positivity) hRa_le (by norm_num)
      have hcalc : 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) *
          (X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4) ^ ((3 : ℝ) / 4) = 2 * X * (a : ℝ) / (D : ℝ) ^ 3 := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hm_pos.le (by positivity),
          ← Real.rpow_natCast (a : ℝ) 3, ← Real.rpow_mul ha_pos.le,
          ← Real.rpow_natCast (D : ℝ) 4, ← Real.rpow_mul hD_pos.le]
        try simp only [Nat.cast_ofNat]
        have hX1 : X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) = X := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have ha1' : (a : ℝ) ^ (-(5 : ℝ) / 4) * (a : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) = (a : ℝ) := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hD3 : (D : ℝ) ^ ((4 : ℝ) * ((3 : ℝ) / 4)) = (D : ℝ) ^ 3 := by norm_num
        rw [hD3]
        calc
          2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) *
              (X ^ ((3 : ℝ) / 4) * (a : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) / (D : ℝ) ^ 3)
              = 2 * (X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4)) *
                  ((a : ℝ) ^ (-(5 : ℝ) / 4) * (a : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4))) / (D : ℝ) ^ 3 := by ring
          _ = 2 * X * (a : ℝ) / (D : ℝ) ^ 3 := by rw [hX1, ha1']
      calc
        B ≤ 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) *
              (X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
        _ = 2 * X * (a : ℝ) / (D : ℝ) ^ 3 := hcalc
    have ht_le : t / 2 ≤ (a : ℝ) ^ 2 / (8 * (D : ℝ) ^ 2) := by
      dsimp only [t]
      rw [div_div]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hD_le_d : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdI.1
      have hD_le_da : (D : ℝ) ≤ (d : ℝ) + (a : ℝ) := by linarith
      nlinarith
    have hBt_le : B * (t / 2) ≤ 2 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 5 := by
      have h1 := mul_le_mul hB_le ht_le (by positivity) (by positivity)
      have ha3 : (a : ℝ) ^ 3 ≤ 8 * (A : ℝ) ^ 3 := by
        have : (a : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast ha2
        have hp := pow_le_pow_left₀ ha_pos.le this 3
        linarith [show (2 * (A : ℝ)) ^ 3 = 8 * (A : ℝ) ^ 3 by ring]
      have h2 : 2 * X * (a : ℝ) / (D : ℝ) ^ 3 * ((a : ℝ) ^ 2 / (8 * (D : ℝ) ^ 2)) =
          X * (a : ℝ) ^ 3 / (4 * (D : ℝ) ^ 5) := by
        field_simp [hD_pos.ne']; ring
      have h3 : X * (a : ℝ) ^ 3 / (4 * (D : ℝ) ^ 5) ≤ 2 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 5 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ X * (D : ℝ) ^ 5 := by positivity
        nlinarith
      linarith
    have h2XA : 2 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 5 ≤ H / (2 * (A : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [abs_of_nonneg hdiff_nn]
    linarith
  -- Error 3: 2 * X^(1/4) * a^(-5/4) * |Ra^(3/4) - r^(3/4)| <= 14 * H / A^2
  have herr3 : |2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) -
      2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)| ≤
      14 * H / (A : ℝ) ^ 2 := by
    have hfac : 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) -
        2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) =
        (2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
          ((Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) - (r : ℝ) ^ ((3 : ℝ) / 4)) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have hdiff_pow : |(Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) - (r : ℝ) ^ ((3 : ℝ) / 4)| ≤
        (3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4) * (3 * (h : ℝ) / (D : ℝ)) := by
      have hmvt_rpow : ∀ u v : ℝ, Rmin ≤ u → u ≤ v →
          |v ^ ((3 : ℝ) / 4) - u ^ ((3 : ℝ) / 4)| ≤
            (3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4) * (v - u) := by
        intro u v hu huv
        rcases eq_or_lt_of_le huv with rfl | hlt
        · simp
        · have hd' : ∀ t ∈ Set.Icc u v,
              HasDerivAt (fun s : ℝ => s ^ ((3 : ℝ) / 4)) ((3 / 4 : ℝ) * t ^ (-(1 : ℝ) / 4)) t := by
            intro t ht
            have ht_pos : 0 < t := lt_of_lt_of_le hRmin_pos (hu.trans ht.1)
            have := Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl ht_pos.ne')
            exact this.congr_deriv (by rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num])
          have hcont' : ContinuousOn (fun s : ℝ => s ^ ((3 : ℝ) / 4)) (Set.Icc u v) :=
            fun t ht => (hd' t ht).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont'
            (fun t ht => hd' t ⟨ht.1.le, ht.2.le⟩)
          have hvu : 0 < v - u := sub_pos.mpr hlt
          have heq : v ^ ((3 : ℝ) / 4) - u ^ ((3 : ℝ) / 4) =
              ((3 / 4 : ℝ) * c ^ (-(1 : ℝ) / 4)) * (v - u) := by
            rw [hslope, div_mul_cancel₀ _ hvu.ne']
          have hc_ge : Rmin ≤ c := hu.trans hc.1.le
          have hc_pos : 0 < c := lt_of_lt_of_le hRmin_pos hc_ge
          have hpow_le : c ^ (-(1 : ℝ) / 4) ≤ Rmin ^ (-(1 : ℝ) / 4) := by
            rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hc_pos.le,
              Real.rpow_neg hRmin_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hRmin_pos _)
              (Real.rpow_le_rpow hRmin_pos.le hc_ge (by norm_num))
          rw [heq, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hvu.le
      rcases le_total (r : ℝ) (Ra X (a : ℝ) (d : ℝ)) with hle | hle
      · have h1 := hmvt_rpow (r : ℝ) (Ra X (a : ℝ) (d : ℝ)) hr_lo hle
        have h2 : Ra X (a : ℝ) (d : ℝ) - (r : ℝ) ≤ 3 * (h : ℝ) / (D : ℝ) := by
          rw [hr_eq]; linarith [(abs_le.mp habs_r).1]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4))
        linarith
      · have h1 := hmvt_rpow (Ra X (a : ℝ) (d : ℝ)) (r : ℝ) (by linarith) hle
        rw [abs_sub_comm] at h1
        have h2 : (r : ℝ) - Ra X (a : ℝ) (d : ℝ) ≤ 3 * (h : ℝ) / (D : ℝ) := by
          rw [hr_eq]; linarith [(abs_le.mp habs_r).2]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4))
        linarith
    have h72 : (9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4) ≤ 7 := by
      have h4 : ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (7 : ℝ) ^ (4 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((72 : ℝ) ^ ((1 : ℝ) / 4)) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 72)]
        norm_num
      by_contra hlt
      push_neg at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : 4 ≠ 0)
      linarith
    have hRmin_pow : Rmin ^ (-(1 : ℝ) / 4) =
        (72 : ℝ) ^ ((1 : ℝ) / 4) * X ^ (-(1 : ℝ) / 4) * (A : ℝ) ^ (-(3 : ℝ) / 4) * (D : ℝ) := by
      dsimp only [Rmin]
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg hRmin_pos.le,
        Real.div_rpow (by positivity) (by positivity), inv_div,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hm_pos.le (by positivity),
        ← Real.rpow_natCast (D : ℝ) 4, ← Real.rpow_mul hD_pos.le,
        ← Real.rpow_natCast (A : ℝ) 3, ← Real.rpow_mul hA_pos.le]
      try simp only [Nat.cast_ofNat]
      rw [show (4 : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one,
        show (3 : ℝ) * ((1 : ℝ) / 4) = (3 : ℝ) / 4 by norm_num,
        Real.rpow_neg hm_pos.le, show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
        Real.rpow_neg hA_pos.le]
      field_simp [(Real.rpow_pos_of_pos hm_pos _).ne', (Real.rpow_pos_of_pos hA_pos _).ne']
    have ha_pow_le : (a : ℝ) ^ (-(5 : ℝ) / 4) ≤ (A : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg ha_pos.le,
        Real.rpow_neg hA_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
        (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast ha1) (by norm_num))
    have hstep1 : (2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) *
        |(Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) - (r : ℝ) ^ ((3 : ℝ) / 4)| ≤
        (2 * X ^ ((1 : ℝ) / 4) * (A : ℝ) ^ (-(5 : ℝ) / 4)) *
        ((3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4) * (3 * (h : ℝ) / (D : ℝ))) := by
      refine mul_le_mul ?_ hdiff_pow (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left ha_pow_le (by positivity)
    have hsimp : (2 * X ^ ((1 : ℝ) / 4) * (A : ℝ) ^ (-(5 : ℝ) / 4)) *
        ((3 / 4 : ℝ) * Rmin ^ (-(1 : ℝ) / 4) * (3 * (h : ℝ) / (D : ℝ))) =
        2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) / (A : ℝ) ^ 2 := by
      rw [hRmin_pow]
      have hXc : X ^ ((1 : ℝ) / 4) * X ^ (-(1 : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hAc : (A : ℝ) ^ (-(5 : ℝ) / 4) * (A : ℝ) ^ (-(3 : ℝ) / 4) = ((A : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_add hA_pos, show -(5 : ℝ) / 4 + -(3 : ℝ) / 4 = -(2 : ℝ) by norm_num,
          Real.rpow_neg hA_pos.le, Real.rpow_two]
      calc
        (2 * X ^ ((1 : ℝ) / 4) * (A : ℝ) ^ (-(5 : ℝ) / 4)) *
            ((3 / 4 : ℝ) * ((72 : ℝ) ^ ((1 : ℝ) / 4) * X ^ (-(1 : ℝ) / 4) *
              (A : ℝ) ^ (-(3 : ℝ) / 4) * (D : ℝ)) * (3 * (h : ℝ) / (D : ℝ)))
            = 2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) *
                (X ^ ((1 : ℝ) / 4) * X ^ (-(1 : ℝ) / 4)) *
                ((A : ℝ) ^ (-(5 : ℝ) / 4) * (A : ℝ) ^ (-(3 : ℝ) / 4)) *
                ((D : ℝ) * ((h : ℝ) / (D : ℝ))) := by ring
        _ = 2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) * 1 * ((A : ℝ) ^ 2)⁻¹ * (h : ℝ) := by
              rw [hXc, hAc, mul_div_cancel₀ _ hD_pos.ne']
        _ = 2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) / (A : ℝ) ^ 2 := by
              rw [mul_one, div_eq_mul_inv]; ring
    have hbound : 2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) / (A : ℝ) ^ 2 ≤
        14 * H / (A : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : 2 * ((9 / 4 : ℝ) * (72 : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) ≤ 14 * (h : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) h]
      linarith
    linarith
  refine ⟨hr_lo, hr_hi, ?_⟩
  have htri1 := abs_add_le
    ((fStar m a d : ℝ) - Fa X (a : ℝ) (d : ℝ))
    (Fa X (a : ℝ) (d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))
  have htri2 := abs_add_le
    (Fa X (a : ℝ) (d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4))
    (2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) -
      2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4))
  have heq1 : ((fStar m a d : ℝ) - Fa X (a : ℝ) (d : ℝ)) +
      (Fa X (a : ℝ) (d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) =
      (fStar m a d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) := by ring
  have heq2 : (Fa X (a : ℝ) (d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4)) +
      (2 * X ^ ((1 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) * (Ra X (a : ℝ) (d : ℝ)) ^ ((3 : ℝ) / 4) -
        2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4)) =
      Fa X (a : ℝ) (d : ℝ) - 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) := by ring
  rw [heq1] at htri1
  rw [heq2] at htri2
  have e1 : H / (2 * (A : ℝ) ^ 2) = (1 / 2) * (H / (A : ℝ) ^ 2) := by ring
  have e2 : 14 * H / (A : ℝ) ^ 2 = 14 * (H / (A : ℝ) ^ 2) := by ring
  have e3 : 15 * H / (A : ℝ) ^ 2 = 15 * (H / (A : ℝ) ^ 2) := by ring
  linarith

-- =====================================================================
-- PART 4: Dyadic A-block bound for sum_{a in [A, 2A]} |D_a|
-- =====================================================================

set_option maxHeartbeats 1600000 in
lemma dyadic_A_sum_bound {m h D A L : ℕ}
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hA : 1 ≤ A) (hL : 1 ≤ L) (hLA : L ≤ A)
    (h2AD : 2 * A ≤ D)
    (hh_le : (h : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5))
    (h4h : 4 * h ≤ D ^ 2) (h18 : 18 * h * D ^ 2 < m)
    (hinj : 1944 * (h : ℝ) < (A : ℝ) ^ 2)
    (hRmin2 : 2 ≤ (m : ℝ) * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4))
    (hRmin6 : 6 * (h : ℝ) / (D : ℝ) ≤ (m : ℝ) * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4))
    (h4XA5 : 4 * (m : ℝ) * (A : ℝ) ^ 5 ≤ (m : ℝ) ^ ((1 : ℝ) / 5) * (D : ℝ) ^ 5)
    (hδ4 : 60 * (m : ℝ) ^ ((1 : ℝ) / 5) / (A : ℝ) ^ 2 ≤ 1 / 2) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let Δ := (D : ℝ) / H
    let Ω := (A : ℝ) / Δ
    ∑ a ∈ Finset.Icc A (2 * A), ((Daset m h D a).card : ℝ) ≤
      H * (18 * Ω ^ 4 / (L : ℝ) +
        108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 +
        27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ +
        900 * Real.sqrt H * Ω ^ 3 / Δ +
        2565 * Ω ^ 3 * Real.sqrt (Δ / H)) := by
  classical
  intro X H Δ Ω
  have hm_pos : 0 < X := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hΔ_pos : 0 < Δ := div_pos hD_pos hH_pos
  have hΩ_pos : 0 < Ω := div_pos hA_pos hΔ_pos
  have hH5 : H ^ 5 = X := by
    dsimp only [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hA_eq : (A : ℝ) = Δ * Ω := by dsimp only [Ω]; field_simp [hΔ_pos.ne']
  have hhD2 : h < D ^ 2 := by have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD; omega
  set δ := 15 * H / (A : ℝ) ^ 2
  have hδ_pos : 0 < δ := by positivity
  set RmaxN := ⌊9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4⌋₊
  set Rset : Finset ℕ := (Finset.Icc 1 RmaxN).filter
    (fun r : ℕ => X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) ≤ (r : ℝ))
  let Sr : ℕ → Finset ℕ := fun r =>
    (Finset.Icc A (2 * A)).filter
      (fun a : ℕ => ∃ k : ℤ, |2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4) * (a : ℝ) ^ (-(5 : ℝ) / 4) - (k : ℝ)| ≤ δ)
  -- Inject (a, d) with a in Icc A (2A), d in Daset m h D a into Sigma r in Rset, Sr r
  set LHS := (Finset.Icc A (2 * A)).sigma (fun a => Daset m h D a)
  set RHS := Rset.sigma Sr
  have hcard_inj : LHS.card ≤ RHS.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨(rStar m p.1 p.2).toNat, p.1⟩) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      simp only [LHS, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨ha1, ha2⟩, hd⟩
      have happrox := Fa_approx_monomial hm hD hA ha1 ha2 h2AD hh_le hhD2 hRmin2 hRmin6 h4XA5 hd
      set r := (rStar m p.1 p.2).toNat
      have hr_ge1 : 1 ≤ r := by
        have : (2 : ℝ) ≤ (r : ℝ) := hRmin2.trans happrox.1
        have : 2 ≤ r := by exact_mod_cast this
        omega
      have hr_le : r ≤ RmaxN := Nat.le_floor happrox.2.1
      simp only [RHS, Finset.mem_sigma, Rset, Sr, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hr_ge1, hr_le⟩, happrox.1⟩, ⟨ha1, ha2⟩, fStar m p.1 p.2,
        by rw [abs_sub_comm]; exact happrox.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂
      simp only [LHS, Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      have ha_eq : p₁.1 = p₂.1 := congrArg (fun x : (r : ℕ) × ℕ => x.2) heq
      have hr_nat : (rStar m p₁.1 p₁.2).toNat = (rStar m p₂.1 p₂.2).toNat := congrArg Sigma.fst heq
      have h1 := Fa_approx_monomial hm hD hA hp₁.1.1 hp₁.1.2 h2AD hh_le hhD2 hRmin2 hRmin6 h4XA5 hp₁.2
      have h2 := Fa_approx_monomial hm hD hA hp₂.1.1 hp₂.1.2 h2AD hh_le hhD2 hRmin2 hRmin6 h4XA5 hp₂.2
      have hr1_nn : 0 ≤ rStar m p₁.1 p₁.2 := by
        by_contra hneg; push_neg at hneg
        have h0 : (rStar m p₁.1 p₁.2).toNat = 0 := Int.toNat_of_nonpos hneg.le
        have := h1.1
        rw [h0, Nat.cast_zero] at this
        linarith
      have hr2_nn : 0 ≤ rStar m p₂.1 p₂.2 := by
        by_contra hneg; push_neg at hneg
        have h0 : (rStar m p₂.1 p₂.2).toNat = 0 := Int.toNat_of_nonpos hneg.le
        have := h2.1
        rw [h0, Nat.cast_zero] at this
        linarith
      have hr_eq : rStar m p₁.1 p₁.2 = rStar m p₂.1 p₂.2 := by
        have h1z := Int.toNat_of_nonneg hr1_nn
        have h2z := Int.toNat_of_nonneg hr2_nn
        omega
      rcases p₁ with ⟨a₁, d₁⟩
      rcases p₂ with ⟨a₂, d₂⟩
      dsimp only at ha_eq hr_eq hp₁ hp₂
      subst ha_eq
      have hinj_a : 1944 * (h : ℝ) < (a₁ : ℝ) ^ 2 := by
        have : (A : ℝ) ^ 2 ≤ (a₁ : ℝ) ^ 2 := pow_le_pow_left₀ hA_pos.le (by exact_mod_cast hp₁.1.1) 2
        linarith
      have hd_eq : d₁ = d₂ := rStar_injOn hm hD (hA.trans hp₁.1.1) (by omega) h4h h18 hinj_a
        (Finset.mem_coe.mpr hp₁.2) (Finset.mem_coe.mpr hp₂.2) hr_eq
      subst hd_eq
      rfl
  have hsum_le : ∑ a ∈ Finset.Icc A (2 * A), ((Daset m h D a).card : ℝ) ≤
      ∑ r ∈ Rset, ((Sr r).card : ℝ) := by
    have h1 : ∑ a ∈ Finset.Icc A (2 * A), (Daset m h D a).card ≤ ∑ r ∈ Rset, (Sr r).card := by
      rw [← Finset.card_sigma, ← Finset.card_sigma]
      exact hcard_inj
    exact_mod_cast h1
  -- Numeric constants for F bounds
  have h72_34 : (1 / 13 : ℝ) ≤ 2 / (72 : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h4 : ((72 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (26 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 72)]
      norm_num
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ (by linarith : (26 : ℝ) < (72 : ℝ) ^ ((3 : ℝ) / 4)) (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have h9_34 : 2 * (9 : ℝ) ^ ((3 : ℝ) / 4) ≤ 11 := by
    have h4 : (2 * (9 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (11 : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((9 : ℝ) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
      norm_num
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : 4 ≠ 0)
    linarith
  -- Uniform bound on (Sr r).card for r in Rset
  have hSr_bound : ∀ r ∈ Rset, ((Sr r).card : ℝ) ≤
      2 * Δ * Ω / (L : ℝ) +
      12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
      3 * Real.sqrt Δ * Real.sqrt Ω +
      100 * Real.sqrt H +
      285 * Δ * Real.sqrt (Δ / H) := by
    intro r hr
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    have hr_lo : X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) ≤ (r : ℝ) := (Finset.mem_filter.mp hr).2
    have hr_hi : (r : ℝ) ≤ 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 :=
      (Nat.cast_le.mpr hrI.2).trans (Nat.floor_le (by positivity))
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 1 ≤ r := hrI.1
      positivity
    set C := 2 * X ^ ((1 : ℝ) / 4) * (r : ℝ) ^ ((3 : ℝ) / 4)
    have hC_pos : 0 < C := by positivity
    set F := C * (A : ℝ) ^ (-(5 : ℝ) / 4)
    have hF_pos : 0 < F := by positivity
    have hpb := power_neg54_frac_bound hC_pos hL hLA hδ_pos (by
      have e : 4 * δ = 60 * (m : ℝ) ^ ((1 : ℝ) / 5) / (A : ℝ) ^ 2 := by dsimp only [δ, H, X]; ring
      rw [e]; exact hδ4)
    have hF_lo : (1 / 13 : ℝ) * (H ^ 2 * Ω / Δ ^ 2) ≤ F := by
      have h1 : (X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4)) ^ ((3 : ℝ) / 4) ≤ (r : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) hr_lo (by norm_num)
      have hcalc : 2 * X ^ ((1 : ℝ) / 4) * (X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4)) ^ ((3 : ℝ) / 4) *
          (A : ℝ) ^ (-(5 : ℝ) / 4) = (2 / (72 : ℝ) ^ ((3 : ℝ) / 4)) * (X * (A : ℝ) / (D : ℝ) ^ 3) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hm_pos.le (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (A : ℝ) 3, ← Real.rpow_mul hA_pos.le,
          ← Real.rpow_natCast (D : ℝ) 4, ← Real.rpow_mul hD_pos.le]
        try simp only [Nat.cast_ofNat]
        have hXc : X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) = X := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have hAc : (A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) * (A : ℝ) ^ (-(5 : ℝ) / 4) = (A : ℝ) := by
          rw [← Real.rpow_add hA_pos]; norm_num
        have hD3 : (D : ℝ) ^ ((4 : ℝ) * ((3 : ℝ) / 4)) = (D : ℝ) ^ 3 := by norm_num
        rw [hD3]
        calc
          2 * X ^ ((1 : ℝ) / 4) *
              (X ^ ((3 : ℝ) / 4) * (A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) /
                ((72 : ℝ) ^ ((3 : ℝ) / 4) * (D : ℝ) ^ 3)) * (A : ℝ) ^ (-(5 : ℝ) / 4)
              = (2 / (72 : ℝ) ^ ((3 : ℝ) / 4)) *
                  ((X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4)) *
                    ((A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) * (A : ℝ) ^ (-(5 : ℝ) / 4)) / (D : ℝ) ^ 3) := by ring
          _ = (2 / (72 : ℝ) ^ ((3 : ℝ) / 4)) * (X * (A : ℝ) / (D : ℝ) ^ 3) := by rw [hXc, hAc]
      have hXAD : X * (A : ℝ) / (D : ℝ) ^ 3 = H ^ 2 * Ω / Δ ^ 2 := by
        rw [← hH5, hD_eq, hA_eq]; field_simp [hH_pos.ne', hΔ_pos.ne'] <;> ring
      have h2 : (2 / (72 : ℝ) ^ ((3 : ℝ) / 4)) * (H ^ 2 * Ω / Δ ^ 2) ≤ F := by
        dsimp only [F, C]
        rw [← hXAD, ← hcalc]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * X ^ ((1 : ℝ) / 4))
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h72_34 (by positivity : 0 ≤ H ^ 2 * Ω / Δ ^ 2)
      linarith
    have hF_hi : F ≤ 11 * (H ^ 2 * Ω / Δ ^ 2) := by
      have h1 : (r : ℝ) ^ ((3 : ℝ) / 4) ≤ (9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow hr_pos.le hr_hi (by norm_num)
      have hcalc : 2 * X ^ ((1 : ℝ) / 4) * (9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4) ^ ((3 : ℝ) / 4) *
          (A : ℝ) ^ (-(5 : ℝ) / 4) = (2 * (9 : ℝ) ^ ((3 : ℝ) / 4)) * (X * (A : ℝ) / (D : ℝ) ^ 3) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hm_pos.le,
          ← Real.rpow_natCast (A : ℝ) 3, ← Real.rpow_mul hA_pos.le,
          ← Real.rpow_natCast (D : ℝ) 4, ← Real.rpow_mul hD_pos.le]
        try simp only [Nat.cast_ofNat]
        have hXc : X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) = X := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have hAc : (A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) * (A : ℝ) ^ (-(5 : ℝ) / 4) = (A : ℝ) := by
          rw [← Real.rpow_add hA_pos]; norm_num
        have hD3 : (D : ℝ) ^ ((4 : ℝ) * ((3 : ℝ) / 4)) = (D : ℝ) ^ 3 := by norm_num
        rw [hD3]
        calc
          2 * X ^ ((1 : ℝ) / 4) *
              ((9 : ℝ) ^ ((3 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) * (A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) /
                (D : ℝ) ^ 3) * (A : ℝ) ^ (-(5 : ℝ) / 4)
              = (2 * (9 : ℝ) ^ ((3 : ℝ) / 4)) *
                  ((X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4)) *
                    ((A : ℝ) ^ ((3 : ℝ) * ((3 : ℝ) / 4)) * (A : ℝ) ^ (-(5 : ℝ) / 4)) / (D : ℝ) ^ 3) := by ring
          _ = (2 * (9 : ℝ) ^ ((3 : ℝ) / 4)) * (X * (A : ℝ) / (D : ℝ) ^ 3) := by rw [hXc, hAc]
      have hXAD : X * (A : ℝ) / (D : ℝ) ^ 3 = H ^ 2 * Ω / Δ ^ 2 := by
        rw [← hH5, hD_eq, hA_eq]; field_simp [hH_pos.ne', hΔ_pos.ne'] <;> ring
      have h2 : F ≤ (2 * (9 : ℝ) ^ ((3 : ℝ) / 4)) * (H ^ 2 * Ω / Δ ^ 2) := by
        dsimp only [F, C]
        rw [← hXAD, ← hcalc]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * X ^ ((1 : ℝ) / 4))
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h9_34 (by positivity : 0 ≤ H ^ 2 * Ω / Δ ^ 2)
      linarith
    have hrt := sqrt_add4_le (by positivity : 0 ≤ 12 * (L : ℝ) * F)
      (by positivity : 0 ≤ 8 * (A : ℝ))
      (by positivity : 0 ≤ 624 * δ * (A : ℝ) ^ 2)
      (by positivity : 0 ≤ 416 * δ * (A : ℝ) ^ 3 / F)
    have hs1 : Real.sqrt (12 * (L : ℝ) * F) ≤ 12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ := by
      have hle : 12 * (L : ℝ) * F ≤ (12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ) ^ 2 := by
        have hsq : (12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ) ^ 2 =
            144 * (L : ℝ) * (H ^ 2 * Ω / Δ ^ 2) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL_pos.le, Real.sq_sqrt hΩ_pos.le]
          ring
        rw [hsq]
        have h1 : 12 * (L : ℝ) * F ≤ 12 * (L : ℝ) * (11 * (H ^ 2 * Ω / Δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hF_hi (by positivity)
        have hnn : 0 ≤ (L : ℝ) * (H ^ 2 * Ω / Δ ^ 2) := by positivity
        linarith
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs2 : Real.sqrt (8 * (A : ℝ)) ≤ 3 * Real.sqrt Δ * Real.sqrt Ω := by
      have hle : 8 * (A : ℝ) ≤ (3 * Real.sqrt Δ * Real.sqrt Ω) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hΔ_pos.le, Real.sq_sqrt hΩ_pos.le, hA_eq]
        have : 0 ≤ Δ * Ω := by positivity
        linarith
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs3 : Real.sqrt (624 * δ * (A : ℝ) ^ 2) ≤ 100 * Real.sqrt H := by
      have hle : 624 * δ * (A : ℝ) ^ 2 ≤ (100 * Real.sqrt H) ^ 2 := by
        dsimp only [δ]
        rw [mul_pow, Real.sq_sqrt hH_pos.le]
        have hrew : 624 * (15 * H / (A : ℝ) ^ 2) * (A : ℝ) ^ 2 = 9360 * H := by
          field_simp [hA_pos.ne']; ring
        linarith
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    have hs4 : Real.sqrt (416 * δ * (A : ℝ) ^ 3 / F) ≤ 285 * Δ * Real.sqrt (Δ / H) := by
      have hle : 416 * δ * (A : ℝ) ^ 3 / F ≤ (285 * Δ * Real.sqrt (Δ / H)) ^ 2 := by
        have h1 : 416 * δ * (A : ℝ) ^ 3 / F ≤
            416 * δ * (A : ℝ) ^ 3 / ((1 / 13 : ℝ) * (H ^ 2 * Ω / Δ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hF_lo
        have hrew : 416 * δ * (A : ℝ) ^ 3 / ((1 / 13 : ℝ) * (H ^ 2 * Ω / Δ ^ 2)) =
            81120 * Δ ^ 3 / H := by
          dsimp only [δ]
          rw [hA_eq]
          field_simp [hH_pos.ne', hΔ_pos.ne', hΩ_pos.ne']
          ring
        have hsq : (285 * Δ * Real.sqrt (Δ / H)) ^ 2 = 81225 * Δ ^ 3 / H := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq]
        have hfin : 81120 * Δ ^ 3 / H ≤ 81225 * Δ ^ 3 / H :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hH_pos.le
        exact (h1.trans_eq hrew).trans hfin
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    have hrewA : 2 * (A : ℝ) / (L : ℝ) = 2 * Δ * Ω / (L : ℝ) := by rw [hA_eq]; ring
    have hSr_eq : ((Sr r).card : ℝ) =
        (((Finset.Icc A (2 * A)).filter
          (fun a : ℕ => ∃ k : ℤ, |C * (a : ℝ) ^ (-(5 : ℝ) / 4) - (k : ℝ)| ≤ δ)).card : ℝ) := rfl
    rw [hSr_eq]
    have hpb' : (((Finset.Icc A (2 * A)).filter
        (fun a : ℕ => ∃ k : ℤ, |C * (a : ℝ) ^ (-(5 : ℝ) / 4) - (k : ℝ)| ≤ δ)).card : ℝ) ≤
        2 * (A : ℝ) / (L : ℝ) +
        Real.sqrt (12 * (L : ℝ) * F + 8 * (A : ℝ) + 624 * δ * (A : ℝ) ^ 2 +
          416 * δ * (A : ℝ) ^ 3 / F) := hpb
    linarith only [hpb', hrt, hs1, hs2, hs3, hs4, hrewA]
  have hRset_card : (Rset.card : ℝ) ≤ 9 * H * Ω ^ 3 / Δ := by
    have h1 : Rset.card ≤ RmaxN := by
      have hsub : Rset.card ≤ (Finset.Icc 1 RmaxN).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hsub
      omega
    have h2 : (Rset.card : ℝ) ≤ 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 :=
      (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hrew : 9 * X * (A : ℝ) ^ 3 / (D : ℝ) ^ 4 = 9 * H * Ω ^ 3 / Δ := by
      rw [← hH5, hD_eq, hA_eq]; field_simp [hH_pos.ne', hΔ_pos.ne']
    linarith
  have hfinal_sum : ∑ r ∈ Rset, ((Sr r).card : ℝ) ≤
      (9 * H * Ω ^ 3 / Δ) *
        (2 * Δ * Ω / (L : ℝ) +
         12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
         3 * Real.sqrt Δ * Real.sqrt Ω +
         100 * Real.sqrt H +
         285 * Δ * Real.sqrt (Δ / H)) := by
    calc
      ∑ r ∈ Rset, ((Sr r).card : ℝ)
          ≤ ∑ _r ∈ Rset,
              (2 * Δ * Ω / (L : ℝ) +
               12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
               3 * Real.sqrt Δ * Real.sqrt Ω +
               100 * Real.sqrt H +
               285 * Δ * Real.sqrt (Δ / H)) := Finset.sum_le_sum hSr_bound
      _ = (Rset.card : ℝ) *
            (2 * Δ * Ω / (L : ℝ) +
             12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
             3 * Real.sqrt Δ * Real.sqrt Ω +
             100 * Real.sqrt H +
             285 * Δ * Real.sqrt (Δ / H)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * H * Ω ^ 3 / Δ) *
            (2 * Δ * Ω / (L : ℝ) +
             12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
             3 * Real.sqrt Δ * Real.sqrt Ω +
             100 * Real.sqrt H +
             285 * Δ * Real.sqrt (Δ / H)) :=
            mul_le_mul_of_nonneg_right hRset_card (by positivity)
  have hΩ72 : Ω ^ 3 * Real.sqrt Ω = Ω ^ ((7 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Ω 3, ← Real.rpow_add hΩ_pos]
    norm_num
  have hΔrt : Real.sqrt Δ / Δ = 1 / Real.sqrt Δ := by
    have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
    have hne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
    field_simp [hne, hΔ_pos.ne']
    linarith
  have hexpand : (9 * H * Ω ^ 3 / Δ) *
      (2 * Δ * Ω / (L : ℝ) +
       12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ +
       3 * Real.sqrt Δ * Real.sqrt Ω +
       100 * Real.sqrt H +
       285 * Δ * Real.sqrt (Δ / H)) =
      H * (18 * Ω ^ 4 / (L : ℝ) +
        108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 +
        27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ +
        900 * Real.sqrt H * Ω ^ 3 / Δ +
        2565 * Ω ^ 3 * Real.sqrt (Δ / H)) := by
    have h1 : (9 * H * Ω ^ 3 / Δ) * (2 * Δ * Ω / (L : ℝ)) = H * (18 * Ω ^ 4 / (L : ℝ)) := by
      field_simp [hΔ_pos.ne', hL_pos.ne']; ring
    have h2 : (9 * H * Ω ^ 3 / Δ) * (12 * H * Real.sqrt (L : ℝ) * Real.sqrt Ω / Δ) =
        H * (108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2) := by
      rw [← hΩ72]; field_simp [hΔ_pos.ne']; ring
    have h3 : (9 * H * Ω ^ 3 / Δ) * (3 * Real.sqrt Δ * Real.sqrt Ω) =
        H * (27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ) := by
      rw [← hΩ72]
      have hne : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
      have hsq : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ_pos.le
      field_simp [hne, hΔ_pos.ne']
      rw [Real.sq_sqrt hΔ_pos.le]
      ring
    have h4 : (9 * H * Ω ^ 3 / Δ) * (100 * Real.sqrt H) =
        H * (900 * Real.sqrt H * Ω ^ 3 / Δ) := by
      field_simp [hΔ_pos.ne']; ring
    have h5 : (9 * H * Ω ^ 3 / Δ) * (285 * Δ * Real.sqrt (Δ / H)) =
        H * (2565 * Ω ^ 3 * Real.sqrt (Δ / H)) := by
      field_simp [hΔ_pos.ne']; ring
    rw [mul_add, mul_add, mul_add, mul_add, h1, h2, h3, h4, h5]
    ring
  linarith

-- =====================================================================
-- PART 5: Modular dyadic D-block bound |Dset m h D| <= 20 * H / Llog^2
-- =====================================================================

structure GoodM (m : ℕ) : Prop where
  hm100 : 100 ≤ m
  hlog10000 : (10000 : ℝ) < Real.log (m : ℝ)
  hp1 : (1000 : ℝ) * (Real.log (m : ℝ)) ^ (10 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 200)
  hp2 : (100000 : ℝ) * (Real.log (m : ℝ)) ^ (30 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 200)
  hexp : 16 * (Real.log (m : ℝ)) ^ (4 : ℕ) < Real.exp (Real.log (m : ℝ) / 4)

lemma eventually_goodM : ∀ᶠ m : ℕ in atTop, GoodM m := by
  have hev_log : ∀ᶠ m : ℕ in atTop, (10000 : ℝ) < Real.log (m : ℝ) := eventually_log_gt 10000
  have hev_p1 : ∀ᶠ m : ℕ in atTop, (1000 : ℝ) * (Real.log (m : ℝ)) ^ (10 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 200) :=
    eventually_log_rpow_lt_rpow 1000 10 (by norm_num)
  have hev_p2 : ∀ᶠ m : ℕ in atTop, (100000 : ℝ) * (Real.log (m : ℝ)) ^ (30 : ℝ) < (m : ℝ) ^ ((3 : ℝ) / 200) :=
    eventually_log_rpow_lt_rpow 100000 30 (by norm_num)
  have hev_exp : ∀ᶠ m : ℕ in atTop, 16 * (Real.log (m : ℝ)) ^ (4 : ℕ) < Real.exp (Real.log (m : ℝ) / 4) := by
    have hlim : Tendsto (fun x : ℝ => x ^ (4 : ℝ) / Real.exp (x / 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ (4 : ℝ) / Real.exp y) atTop (𝓝 0) :=
        (isLittleO_rpow_exp_atTop (4 : ℝ)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => x / 4) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      have h3 : Tendsto (fun x : ℝ => (256 : ℝ) * ((x / 4) ^ (4 : ℝ) / Real.exp (x / 4))) atTop (𝓝 0) := by
        simpa using (h1.comp h2).const_mul (256 : ℝ)
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num; ring
    have hcomp := (hlim.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    filter_upwards [hcomp, eventually_log_gt 1] with m hm hlog1
    dsimp only [Function.comp_def] at hm
    have hexp_pos : 0 < Real.exp (Real.log (m : ℝ) / 4) := Real.exp_pos _
    rw [div_lt_iff₀ hexp_pos] at hm
    have hp : (Real.log (m : ℝ)) ^ (4 : ℕ) = (Real.log (m : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hp]; linarith
  filter_upwards [eventually_ge_atTop (100 : ℕ), hev_log, hev_p1, hev_p2, hev_exp] with
    m h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

lemma goodM_basic_D {m D : ℕ} (hg : GoodM m)
    (hD_lo : (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let h := ⌊H⌋₊
    let Llog := Real.log X
    let Δ := (D : ℝ) / H
    1 ≤ D ∧ 4 * h ≤ D ^ 2 ∧ 6 * h ≤ D ∧ 18 * h * D ^ 2 < m ∧
    (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ ∧
    Δ ≤ X ^ ((17 : ℝ) / 100) ∧
    X ^ ((1 : ℝ) / 10) ≤ Δ := by
  intro X H h Llog Δ
  have hm_pos : 0 < X := by
    have : 1 ≤ m := by have := hg.hm100; omega
    positivity
  have hm1 : (1 : ℝ) ≤ X := by
    have : 1 ≤ m := by have := hg.hm100; omega
    dsimp only [X]; exact_mod_cast this
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hLlog_gt : 10000 < Llog := hg.hlog10000
  have hLlog_pos : 0 < Llog := by linarith
  have hh_le_H : (h : ℝ) ≤ H := Nat.floor_le hH_pos.le
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL15_ge2 : (2 : ℝ) ≤ Llog ^ (15 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 15
    norm_num at this; linarith
  have hD_ge_X30 : X ^ ((3 : ℝ) / 10) ≤ (D : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos hm_pos ((3 : ℝ) / 10)]
  have hD1 : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) :=
      (Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 3 / 10)).trans hD_ge_X30
    exact_mod_cast h1
  have hL10_ge1 : (1 : ℝ) ≤ Llog ^ (10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hhp1 : (1000 : ℝ) * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200) := hg.hp1
  have h1000_lt : (1000 : ℝ) < X ^ ((1 : ℝ) / 200) := by linarith
  have h4h : 4 * h ≤ D ^ 2 := by
    have hD2_ge : X ^ ((3 : ℝ) / 5) ≤ (D : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hD_ge_X30 2
      rw [← Real.rpow_natCast (X ^ ((3 : ℝ) / 10)) 2, ← Real.rpow_mul hm_pos.le] at hsq
      norm_num at hsq; exact hsq
    have h4_le : (4 : ℝ) ≤ X ^ ((2 : ℝ) / 5) :=
      (by linarith : (4 : ℝ) ≤ X ^ ((1 : ℝ) / 200)).trans (hX_mono _ _ (by norm_num))
    have hmul : H * X ^ ((2 : ℝ) / 5) = X ^ ((3 : ℝ) / 5) := by
      dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
    have h1 : 4 * (h : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h1
  have h6h : 6 * h ≤ D := by
    have h6_le : (6 : ℝ) ≤ X ^ ((1 : ℝ) / 10) :=
      (by linarith : (6 : ℝ) ≤ X ^ ((1 : ℝ) / 200)).trans (hX_mono _ _ (by norm_num))
    have hmul : H * X ^ ((1 : ℝ) / 10) = X ^ ((3 : ℝ) / 10) := by
      dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
    have h1 : 6 * (h : ℝ) ≤ (D : ℝ) := by nlinarith
    exact_mod_cast h1
  have h18 : 18 * h * D ^ 2 < m := by
    have hD2_le : (D : ℝ) ^ 2 ≤ X ^ ((74 : ℝ) / 100) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_hi 2
      rw [← Real.rpow_natCast (X ^ ((37 : ℝ) / 100)) 2, ← Real.rpow_mul hm_pos.le] at hsq
      norm_num at hsq
      rw [show (74 : ℝ) / 100 = 37 / 50 by norm_num]
      exact hsq
    have h18_lt : (18 : ℝ) < X ^ ((6 : ℝ) / 100) :=
      lt_of_lt_of_le (by linarith : (18 : ℝ) < X ^ ((1 : ℝ) / 200)) (hX_mono _ _ (by norm_num))
    have hmul : X ^ ((6 : ℝ) / 100) * H * X ^ ((74 : ℝ) / 100) = X := by
      dsimp only [H]
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      norm_num
    have hprod : 18 * (h : ℝ) * (D : ℝ) ^ 2 ≤ 18 * H * X ^ ((74 : ℝ) / 100) := by
      have h18h : 18 * (h : ℝ) ≤ 18 * H := by linarith
      exact mul_le_mul h18h hD2_le (by positivity) (by positivity)
    have hstrict : 18 * H * X ^ ((74 : ℝ) / 100) < X := by
      have hp : 0 < H * X ^ ((74 : ℝ) / 100) := by positivity
      have := mul_lt_mul_of_pos_right h18_lt hp
      linarith
    have h1 : 18 * (h : ℝ) * (D : ℝ) ^ 2 < (m : ℝ) := lt_of_le_of_lt hprod hstrict
    exact_mod_cast h1
  have hΔ_lo : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ := by
    dsimp only [Δ]
    rw [le_div_iff₀ hH_pos]
    have hmul : Real.sqrt H * H = X ^ ((3 : ℝ) / 10) := by
      dsimp only [H]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
      norm_num
    calc
      (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) * H
          = (1 / 2 : ℝ) * (Real.sqrt H * H) * Llog ^ (15 : ℕ) := by ring
      _ = (1 / 2 : ℝ) * X ^ ((3 : ℝ) / 10) * Llog ^ (15 : ℕ) := by rw [hmul]
      _ ≤ (D : ℝ) := hD_lo
  have hΔ_hi : Δ ≤ X ^ ((17 : ℝ) / 100) := by
    dsimp only [Δ]
    rw [div_le_iff₀ hH_pos]
    have hmul : X ^ ((17 : ℝ) / 100) * H = X ^ ((37 : ℝ) / 100) := by
      dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
    linarith
  have hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ := by
    have hsqrtH : Real.sqrt H = X ^ ((1 : ℝ) / 10) := by
      dsimp only [H]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; norm_num
    rw [hsqrtH] at hΔ_lo
    nlinarith [Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 10)]
  exact ⟨hD1, h4h, h6h, h18, hΔ_lo, hΔ_hi, hΔ_ge_X10⟩

set_option maxHeartbeats 1600000 in
lemma small_gaps_sum_le {m D : ℕ} (hg : GoodM m)
    (hD_lo : (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let h := ⌊H⌋₊
    let Llog := Real.log X
    let U := Llog ^ 2
    let Δ := (D : ℝ) / H
    let A1 := ⌊Δ ^ ((3 : ℝ) / 2) / (Real.sqrt H * Real.sqrt U)⌋₊
    let A0 := ⌊Δ / U ^ ((3 : ℝ) / 4)⌋₊
    1 ≤ A1 ∧ A1 ≤ A0 ∧ (A1 : ℝ) ≤ H / U ∧
    ∑ a ∈ Finset.Icc (A1 + 1) A0, ((Daset m h D a).card : ℝ) ≤ 4 * H / U := by
  intro X H h Llog U Δ A1 A0
  obtain ⟨hD1, h4h, h6h, h18, hΔ_lo0, hΔ_hi0, hΔ_ge0⟩ := goodM_basic_D hg hD_lo hD_hi
  have hΔ_lo : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ := hΔ_lo0
  have hΔ_hi : Δ ≤ X ^ ((17 : ℝ) / 100) := hΔ_hi0
  have hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ := hΔ_ge0
  have hhp1 : (1000 : ℝ) * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200) := hg.hp1
  have hhp2 : (100000 : ℝ) * Llog ^ (30 : ℝ) < X ^ ((3 : ℝ) / 200) := hg.hp2
  have hm_pos : 0 < X := by have := hg.hm100; positivity
  have hm1_nat : 1 ≤ m := by have := hg.hm100; omega
  have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm1_nat
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hH5 : H ^ 5 = X := by
    dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hLlog_gt : 10000 < Llog := hg.hlog10000
  have hLlog_pos : 0 < Llog := by linarith
  have hU_pos : 0 < U := by positivity
  have hU_ge1 : (1 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hh_le_H : (h : ℝ) ≤ H := Nat.floor_le hH_pos.le
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL_mono : ∀ a b : ℝ, a ≤ b → Llog ^ a ≤ Llog ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Llog) hab
  have hsqrtU : Real.sqrt U = Llog := Real.sqrt_sq hLlog_pos.le
  have hU34 : U ^ ((3 : ℝ) / 4) = Llog ^ ((3 : ℝ) / 2) := by
    dsimp only [U]; rw [← Real.rpow_natCast Llog 2, ← Real.rpow_mul hLlog_pos.le]; norm_num
  have hsqrtH : Real.sqrt H = X ^ ((1 : ℝ) / 10) := by
    dsimp only [H]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; norm_num
  set A1_r := Δ ^ ((3 : ℝ) / 2) / (Real.sqrt H * Real.sqrt U)
  set A0_r := Δ / U ^ ((3 : ℝ) / 4)
  have hA1_r_ge : 7776 * U ≤ A1_r := by
    have hnum : X ^ ((3 : ℝ) / 20) ≤ Δ ^ ((3 : ℝ) / 2) := by
      have := Real.rpow_le_rpow (by positivity) hΔ_ge_X10 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul hm_pos.le] at this; norm_num at this; exact this
    have hstep1 : X ^ ((1 : ℝ) / 20) / Llog ≤ A1_r := by
      dsimp only [A1_r]; rw [hsqrtU, hsqrtH]
      have hrew : X ^ ((3 : ℝ) / 20) / (X ^ ((1 : ℝ) / 10) * Llog) = X ^ ((1 : ℝ) / 20) / Llog := by
        rw [div_eq_div_iff (by positivity) hLlog_pos.ne']
        have : X ^ ((1 : ℝ) / 20) * X ^ ((1 : ℝ) / 10) = X ^ ((3 : ℝ) / 20) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        nlinarith
      rw [← hrew]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hstep2 : 7776 * U ≤ X ^ ((1 : ℝ) / 20) / Llog := by
      rw [le_div_iff₀ hLlog_pos]
      have hL3 : Llog ^ (3 : ℝ) ≤ Llog ^ (30 : ℝ) := hL_mono _ _ (by norm_num)
      have hX20 : X ^ ((3 : ℝ) / 200) ≤ X ^ ((1 : ℝ) / 20) := hX_mono _ _ (by norm_num)
      have hrew : 7776 * U * Llog = 7776 * Llog ^ (3 : ℝ) := by
        dsimp only [U]; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc
        7776 * U * Llog = 7776 * Llog ^ (3 : ℝ) := hrew
        _ ≤ 7776 * Llog ^ (30 : ℝ) := mul_le_mul_of_nonneg_left hL3 (by norm_num)
        _ ≤ 100000 * Llog ^ (30 : ℝ) := by linarith [Real.rpow_nonneg hLlog_pos.le (30 : ℝ)]
        _ ≤ X ^ ((3 : ℝ) / 200) := hhp2.le
        _ ≤ X ^ ((1 : ℝ) / 20) := hX20
    exact hstep2.trans hstep1
  have hA1_ge_3888U : 3888 * U ≤ (A1 : ℝ) := by
    have h1 : A1_r - 1 < (A1 : ℝ) := Nat.sub_one_lt_floor A1_r
    have hU2 : 2 ≤ U := by dsimp only [U]; nlinarith
    linarith
  have hA1_pos : 1 ≤ A1 := by
    have : (1 : ℝ) ≤ (A1 : ℝ) := by linarith
    exact_mod_cast this
  have hA1_le_HU : (A1 : ℝ) ≤ H / U := by
    have hfl : (A1 : ℝ) ≤ A1_r := Nat.floor_le (by positivity)
    have hA1_hi : A1_r ≤ X ^ ((31 : ℝ) / 200) := by
      dsimp only [A1_r]; rw [hsqrtU, hsqrtH]
      have hnum : Δ ^ ((3 : ℝ) / 2) ≤ X ^ ((51 : ℝ) / 200) := by
        have := Real.rpow_le_rpow hΔ_pos.le hΔ_hi (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [← Real.rpow_mul hm_pos.le] at this; norm_num at this; exact this
      have hdiv : X ^ ((51 : ℝ) / 200) / (X ^ ((1 : ℝ) / 10) * Llog) ≤ X ^ ((31 : ℝ) / 200) := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : X ^ ((31 : ℝ) / 200) * X ^ ((1 : ℝ) / 10) = X ^ ((51 : ℝ) / 200) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have hL1 : (1 : ℝ) ≤ Llog := by linarith
        calc
          X ^ ((51 : ℝ) / 200) = X ^ ((31 : ℝ) / 200) * X ^ ((1 : ℝ) / 10) * 1 := by rw [hmul, mul_one]
          _ ≤ X ^ ((31 : ℝ) / 200) * X ^ ((1 : ℝ) / 10) * Llog :=
                mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = X ^ ((31 : ℝ) / 200) * (X ^ ((1 : ℝ) / 10) * Llog) := by ring
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hdiv
    have hHU : X ^ ((31 : ℝ) / 200) ≤ H / U := by
      rw [le_div_iff₀ hU_pos]
      have hU_lt : U < X ^ ((9 : ℝ) / 200) := by
        have h1 : U ≤ Llog ^ (10 : ℝ) := by
          dsimp only [U]
          have := hL_mono 2 10 (by norm_num)
          rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        have hX9 := hX_mono ((1 : ℝ) / 200) ((9 : ℝ) / 200) (by norm_num)
        linarith [hhp1, Real.rpow_nonneg hLlog_pos.le (10 : ℝ)]
      have hmul : X ^ ((31 : ℝ) / 200) * X ^ ((9 : ℝ) / 200) = H := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hU_lt.le (Real.rpow_nonneg hm_pos.le ((31 : ℝ) / 200))
      linarith only [h1, hmul]
    linarith
  have hA1_le_A0 : A1 ≤ A0 := by
    refine Nat.floor_mono ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), hsqrtU, hU34, hsqrtH]
    have hΔ12 : Δ ^ ((3 : ℝ) / 2) = Δ * Real.sqrt Δ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hΔ_pos.le (by norm_num)]; norm_num
    rw [hΔ12]
    have hΔrt : Real.sqrt Δ ≤ X ^ ((17 : ℝ) / 200) := by
      calc Real.sqrt Δ ≤ Real.sqrt (X ^ ((17 : ℝ) / 100)) := Real.sqrt_le_sqrt hΔ_hi
        _ = X ^ ((17 : ℝ) / 200) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; norm_num
    have hL12 : Llog ^ ((1 : ℝ) / 2) < X ^ ((3 : ℝ) / 200) := by
      have := hL_mono ((1 : ℝ) / 2) 30 (by norm_num)
      linarith [hhp2, Real.rpow_nonneg hLlog_pos.le (30 : ℝ)]
    have hpow_l : Llog ^ ((3 : ℝ) / 2) = Llog * Llog ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hLlog_pos.le (by norm_num)]; norm_num
    have hmul : X ^ ((17 : ℝ) / 200) * X ^ ((3 : ℝ) / 200) = X ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    rw [hpow_l]
    have hprod : Real.sqrt Δ * Llog ^ ((1 : ℝ) / 2) ≤ X ^ ((1 : ℝ) / 10) := by
      rw [← hmul]; exact mul_le_mul hΔrt hL12.le (by positivity) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hΔ_pos.le hLlog_pos.le)
    have hr1 : Δ * Llog * (Real.sqrt Δ * Llog ^ ((1 : ℝ) / 2)) =
        Δ * Real.sqrt Δ * (Llog * Llog ^ ((1 : ℝ) / 2)) := by ring
    have hr2 : Δ * Llog * X ^ ((1 : ℝ) / 10) = Δ * (X ^ ((1 : ℝ) / 10) * Llog) := by ring
    linarith only [h1, hr1, hr2]
  have hA0_le : (A0 : ℝ) ≤ Δ / U ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hA0_le_Δ : (A0 : ℝ) ≤ Δ :=
    hA0_le.trans (div_le_self hΔ_pos.le (Real.one_le_rpow hU_ge1 (by norm_num)))
  have hA0_le_D : A0 ≤ D := by
    have hH_ge1 : (1 : ℝ) ≤ H := Real.one_le_rpow hm1 (by norm_num)
    have h1 : (A0 : ℝ) ≤ (D : ℝ) := by
      have hstep := mul_le_mul hH_ge1 hA0_le_Δ (Nat.cast_nonneg A0) hH_pos.le
      rw [hD_eq]; linarith only [hstep]
    exact_mod_cast h1
  refine ⟨hA1_pos, hA1_le_A0, hA1_le_HU, ?_⟩
  have hsum1 : ∑ a ∈ Finset.Icc (A1 + 1) A0, ((Daset m h D a).card : ℝ) ≤
      ∑ a ∈ Finset.Icc (A1 + 1) A0,
        (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 +
         1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 + 2 +
         3888 * H * (1 / (a : ℝ) ^ 2)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have haI := Finset.mem_Icc.mp ha
    have ha1 : 1 ≤ a := by omega
    have haD : a ≤ D := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hra := Da_card_le_Ra (by have := hg.hm100; omega) hD1 ha1 haD h4h h6h h18
    have hexp_ra : (1944 * (h : ℝ) / (a : ℝ) ^ 2 + 1) * (X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 + 2) =
        X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 +
        1944 * X * (h : ℝ) * (a : ℝ) / (D : ℝ) ^ 4 + 2 +
        3888 * (h : ℝ) * (1 / (a : ℝ) ^ 2) := by
      field_simp [ha_pos.ne', hD_pos.ne']; ring
    have ha_le : (a : ℝ) ≤ (A0 : ℝ) := by exact_mod_cast haI.2
    have ht1 : X * (a : ℝ) ^ 3 / (D : ℝ) ^ 4 ≤ X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le ha_le 3) hm_pos.le) (by positivity)
    have ht2 : 1944 * X * (h : ℝ) * (a : ℝ) / (D : ℝ) ^ 4 ≤
        1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hha : (h : ℝ) * (a : ℝ) ≤ H * (A0 : ℝ) :=
        mul_le_mul hh_le_H ha_le ha_pos.le hH_pos.le
      have hmul := mul_le_mul_of_nonneg_left hha (by positivity : 0 ≤ 1944 * X)
      have hr1 : 1944 * X * (h : ℝ) * (a : ℝ) = 1944 * X * ((h : ℝ) * (a : ℝ)) := by ring
      have hr2 : 1944 * X * H * (A0 : ℝ) = 1944 * X * (H * (A0 : ℝ)) := by ring
      linarith only [hmul, hr1, hr2]
    have ht4 : 3888 * (h : ℝ) * (1 / (a : ℝ) ^ 2) ≤ 3888 * H * (1 / (a : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hh_le_H]) (by positivity)
    linarith only [hra, hexp_ra, ht1, ht2, ht4]
  have hcard_sm : ((Finset.Icc (A1 + 1) A0).card : ℝ) ≤ (A0 : ℝ) := by
    have : (Finset.Icc (A1 + 1) A0).card ≤ A0 := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hsum_split : ∑ a ∈ Finset.Icc (A1 + 1) A0,
      (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 +
       1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 + 2 +
       3888 * H * (1 / (a : ℝ) ^ 2)) =
      ((Finset.Icc (A1 + 1) A0).card : ℝ) *
        (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 + 1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 + 2) +
      3888 * H * ∑ a ∈ Finset.Icc (A1 + 1) A0, (1 : ℝ) / (a : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hp1_sm : (A0 : ℝ) * (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4) ≤ H / U := by
    have hA0_4 : (A0 : ℝ) ^ 4 ≤ Δ ^ 4 / U ^ 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg A0) hA0_le 4
      rw [div_pow, ← Real.rpow_natCast (U ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_mul hU_pos.le] at this
      norm_num at this; exact this
    have hrew : (A0 : ℝ) * (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4) = X / (D : ℝ) ^ 4 * (A0 : ℝ) ^ 4 := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hA0_4 (by positivity : 0 ≤ X / (D : ℝ) ^ 4)
    have hcalc : X / (D : ℝ) ^ 4 * (Δ ^ 4 / U ^ 3) = H / U ^ 3 := by
      rw [← hH5, hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hU_pos.ne']
    have hU3 : H / U ^ 3 ≤ H / U :=
      div_le_div_of_nonneg_left hH_pos.le hU_pos
        (by nlinarith only [hU_ge1, mul_nonneg (sub_nonneg.mpr hU_ge1) (sub_nonneg.mpr hU_ge1)])
    linarith only [hmul, hcalc, hU3]
  have hp2_sm : (A0 : ℝ) * (1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4) ≤ H / U := by
    have hA0_2 : (A0 : ℝ) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg A0) hA0_le_Δ 2
    have hrew : (A0 : ℝ) * (1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4) =
        1944 * X * H / (D : ℝ) ^ 4 * (A0 : ℝ) ^ 2 := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hA0_2 (by positivity : 0 ≤ 1944 * X * H / (D : ℝ) ^ 4)
    have hcalc : 1944 * X * H / (D : ℝ) ^ 4 * Δ ^ 2 = 1944 * H ^ 2 / Δ ^ 2 := by
      rw [← hH5, hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne']
    have hΔ2_ge : 1944 * H * U ≤ Δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hΔ_lo 2
      have hrew_sq : ((1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ)) ^ 2 =
          (1 / 4 : ℝ) * H * Llog ^ (30 : ℕ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hH_pos.le]; ring
      have hL30 : 7776 * U ≤ Llog ^ (30 : ℕ) := by
        dsimp only [U]
        have h1 : (7776 : ℝ) ≤ Llog ^ (28 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 28
          norm_num at this; linarith
        calc
          7776 * Llog ^ 2 ≤ Llog ^ (28 : ℕ) * Llog ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Llog ^ (30 : ℕ) := by ring
      have hstep := mul_le_mul_of_nonneg_left hL30 (by positivity : 0 ≤ (1 / 4 : ℝ) * H)
      linarith only [hsq, hrew_sq, hstep]
    have hdiv_le : 1944 * H ^ 2 / Δ ^ 2 ≤ H / U := by
      rw [div_le_div_iff₀ (by positivity) hU_pos]
      have hstep := mul_le_mul_of_nonneg_left hΔ2_ge hH_pos.le
      have hr : 1944 * H ^ 2 * U = H * (1944 * H * U) := by ring
      linarith only [hstep, hr]
    linarith only [hmul, hcalc, hdiv_le]
  have hp3_sm : (A0 : ℝ) * 2 ≤ H / U := by
    have h2ΔU : 2 * Δ * U ≤ H := by
      have hU_lt : 2 * U < X ^ ((3 : ℝ) / 100) := by
        have h1 : U ≤ Llog ^ (10 : ℝ) := by
          dsimp only [U]
          have := hL_mono 2 10 (by norm_num)
          rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        have hX3 := hX_mono ((1 : ℝ) / 200) ((3 : ℝ) / 100) (by norm_num)
        linarith [hhp1, Real.rpow_nonneg hLlog_pos.le (10 : ℝ)]
      have hmul : X ^ ((17 : ℝ) / 100) * X ^ ((3 : ℝ) / 100) = H := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
      have h1 := mul_le_mul hΔ_hi hU_lt.le (by positivity) (by positivity)
      have hr : Δ * (2 * U) = 2 * Δ * U := by ring
      linarith only [h1, hmul, hr]
    rw [le_div_iff₀ hU_pos]
    have h1 := mul_le_mul_of_nonneg_right hA0_le_Δ (by positivity : 0 ≤ 2 * U)
    have hr1 : (A0 : ℝ) * 2 * U = (A0 : ℝ) * (2 * U) := by ring
    have hr2 : Δ * (2 * U) = 2 * Δ * U := by ring
    linarith only [h1, h2ΔU, hr1, hr2]
  have hp4_sm : 3888 * H * ∑ a ∈ Finset.Icc (A1 + 1) A0, (1 : ℝ) / (a : ℝ) ^ 2 ≤ H / U := by
    have htel := sum_inv_sq_Icc_le (b := A0) hA1_pos
    have h1 : 3888 * H * ∑ a ∈ Finset.Icc (A1 + 1) A0, (1 : ℝ) / (a : ℝ) ^ 2 ≤
        3888 * H * (1 / (A1 : ℝ)) := mul_le_mul_of_nonneg_left htel (by positivity)
    have h2 : 3888 * H * (1 / (A1 : ℝ)) ≤ H / U := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hU_pos]
      have hmul := mul_le_mul_of_nonneg_left hA1_ge_3888U hH_pos.le
      have hr : 3888 * H * U = H * (3888 * U) := by ring
      linarith only [hmul, hr]
    linarith only [h1, h2]
  have hcard_mul := mul_le_mul_of_nonneg_right hcard_sm
    (by positivity : 0 ≤ X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 + 1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 + 2)
  have hdist_sm : (A0 : ℝ) * (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4 + 1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4 + 2) =
      (A0 : ℝ) * (X * (A0 : ℝ) ^ 3 / (D : ℝ) ^ 4) +
      (A0 : ℝ) * (1944 * X * H * (A0 : ℝ) / (D : ℝ) ^ 4) + (A0 : ℝ) * 2 := by ring
  have h4HU : 4 * H / U = 4 * (H / U) := by ring
  linarith only [hsum1, hsum_split, hcard_mul, hdist_sm, hp1_sm, hp2_sm, hp3_sm, hp4_sm, h4HU]

lemma five_terms_le_inv_Llog3 {X H Llog Δ Ω : ℝ} {L : ℕ}
    (hm_pos : 0 < X) (hm1 : 1 ≤ X)
    (hH_pos : 0 < H) (hH_eq : H = X ^ ((1 : ℝ) / 5))
    (hLlog_gt : 10000 < Llog)
    (hhp1 : 1000 * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200))
    (hhp2 : 100000 * Llog ^ (30 : ℝ) < X ^ ((3 : ℝ) / 200))
    (hΔ_lo : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ)
    (hΔ_hi : Δ ≤ X ^ ((17 : ℝ) / 100))
    (hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ)
    (hΩ_pos : 0 < Ω) (hΩ_hi : Ω ≤ Llog ^ 2)
    (hL_pos : 1 ≤ L) (hL_ge_half : Llog ^ (12 : ℕ) / 2 ≤ (L : ℝ)) (hL_le : (L : ℝ) ≤ Llog ^ (12 : ℕ)) :
    18 * Ω ^ 4 / (L : ℝ) +
      108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 +
      27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ +
      900 * Real.sqrt H * Ω ^ 3 / Δ +
      2565 * Ω ^ 3 * Real.sqrt (Δ / H) ≤ 1 / Llog ^ 3 := by
  have hLlog_pos : 0 < Llog := by linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL_mono : ∀ a b : ℝ, a ≤ b → Llog ^ a ≤ Llog ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Llog) hab
  have hΩ72_le : Ω ^ ((7 : ℝ) / 2) ≤ Llog ^ (7 : ℕ) := by
    have h1 := Real.rpow_le_rpow hΩ_pos.le hΩ_hi (by norm_num : (0 : ℝ) ≤ 7 / 2)
    have hU72 : (Llog ^ 2) ^ ((7 : ℝ) / 2) = Llog ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast Llog 2, ← Real.rpow_mul hLlog_pos.le,
        show ((2 : ℕ) : ℝ) * ((7 : ℝ) / 2) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have hΩ4_le : Ω ^ 4 ≤ Llog ^ (8 : ℕ) := by
    have h1 := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 4
    have hU4 : (Llog ^ 2) ^ 4 = Llog ^ (8 : ℕ) := by ring
    linarith
  have hΩ3_le : Ω ^ 3 ≤ Llog ^ (6 : ℕ) := by
    have h1 := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 3
    have hU3 : (Llog ^ 2) ^ 3 = Llog ^ (6 : ℕ) := by ring
    linarith
  have ht1 : 18 * Ω ^ 4 / (L : ℝ) ≤ 1 / (5 * Llog ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hΩ4_le (by positivity : 0 ≤ 90 * Llog ^ 3)
    have h2 : 90 * Llog ^ (11 : ℕ) ≤ Llog ^ (12 : ℕ) / 2 := by
      have : (180 : ℝ) ≤ Llog := by linarith
      calc
        90 * Llog ^ (11 : ℕ) = (180 / 2) * Llog ^ (11 : ℕ) := by ring
        _ ≤ (Llog / 2) * Llog ^ (11 : ℕ) := by nlinarith [pow_nonneg hLlog_pos.le 11]
        _ = Llog ^ (12 : ℕ) / 2 := by ring
    have hr1 : 18 * Ω ^ 4 * (5 * Llog ^ 3) = Ω ^ 4 * (90 * Llog ^ 3) := by ring
    have hr2 : Llog ^ (8 : ℕ) * (90 * Llog ^ 3) = 90 * Llog ^ (11 : ℕ) := by ring
    linarith only [h1, h2, hL_ge_half, hr1, hr2]
  have ht2 : 108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 ≤ 1 / (5 * Llog ^ 3) := by
    have hsqrtL : Real.sqrt (L : ℝ) ≤ Llog ^ (6 : ℕ) := by
      have h1 : (L : ℝ) ≤ (Llog ^ (6 : ℕ)) ^ 2 := by linarith [show (Llog ^ (6 : ℕ)) ^ 2 = Llog ^ (12 : ℕ) by ring]
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    have hΔ2 : (1 / 4 : ℝ) * H * Llog ^ (30 : ℕ) ≤ Δ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hΔ_lo 2
      have hrew : ((1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ)) ^ 2 =
          (1 / 4 : ℝ) * H * Llog ^ (30 : ℕ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hH_pos.le]; ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod := mul_le_mul hsqrtL hΩ72_le (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 540 * H * Llog ^ 3)
    have hL30 : 2160 * Llog ^ (16 : ℕ) ≤ Llog ^ (30 : ℕ) := by
      have h1 : (2160 : ℝ) ≤ Llog ^ (14 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 14
        norm_num at this; linarith
      calc
        2160 * Llog ^ (16 : ℕ) ≤ Llog ^ (14 : ℕ) * Llog ^ (16 : ℕ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Llog ^ (30 : ℕ) := by ring
    have hr1 : 540 * H * Llog ^ 3 * (Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2)) =
        108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) * (5 * Llog ^ 3) := by ring
    have hr2 : 540 * H * Llog ^ 3 * (Llog ^ (6 : ℕ) * Llog ^ (7 : ℕ)) =
        540 * H * Llog ^ (16 : ℕ) := by ring
    have hstep : 540 * H * Llog ^ (16 : ℕ) ≤ (1 / 4 : ℝ) * H * Llog ^ (30 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hL30 (by positivity : 0 ≤ (1 / 4 : ℝ) * H)
      linarith
    linarith only [hmul, hr1, hr2, hstep, hΔ2]
  have ht3 : 27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ ≤ 1 / (5 * Llog ^ 3) := by
    have hsqrtΔ : X ^ ((1 : ℝ) / 20) ≤ Real.sqrt Δ := by
      have := Real.sqrt_le_sqrt hΔ_ge_X10
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le] at this; norm_num at this; exact this
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hΔ_pos) (by positivity), one_mul]
    have h1 := mul_le_mul_of_nonneg_right hΩ72_le (by positivity : 0 ≤ 135 * Llog ^ 3)
    have hr1 : 27 * Ω ^ ((7 : ℝ) / 2) * (5 * Llog ^ 3) = Ω ^ ((7 : ℝ) / 2) * (135 * Llog ^ 3) := by ring
    have hr2 : Llog ^ (7 : ℕ) * (135 * Llog ^ 3) = 135 * Llog ^ (10 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hX' := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 20) (by norm_num)
    have hL10_nn : 0 ≤ Llog ^ (10 : ℝ) := Real.rpow_nonneg hLlog_pos.le _
    calc
      27 * Ω ^ ((7 : ℝ) / 2) * (5 * Llog ^ 3) = Ω ^ ((7 : ℝ) / 2) * (135 * Llog ^ 3) := hr1
      _ ≤ Llog ^ (7 : ℕ) * (135 * Llog ^ 3) := h1
      _ = 135 * Llog ^ (10 : ℝ) := hr2
      _ ≤ 1000 * Llog ^ (10 : ℝ) := by linarith only [hL10_nn]
      _ ≤ X ^ ((1 : ℝ) / 200) := hhp1.le
      _ ≤ X ^ ((1 : ℝ) / 20) := hX'
      _ ≤ Real.sqrt Δ := hsqrtΔ
  have ht4 : 900 * Real.sqrt H * Ω ^ 3 / Δ ≤ 1 / (5 * Llog ^ 3) := by
    rw [div_le_div_iff₀ hΔ_pos (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hΩ3_le (by positivity : 0 ≤ 4500 * Real.sqrt H * Llog ^ 3)
    have hr1 : 900 * Real.sqrt H * Ω ^ 3 * (5 * Llog ^ 3) = Ω ^ 3 * (4500 * Real.sqrt H * Llog ^ 3) := by ring
    have hr2 : Llog ^ (6 : ℕ) * (4500 * Real.sqrt H * Llog ^ 3) = 4500 * Real.sqrt H * Llog ^ (9 : ℕ) := by ring
    have hL15 : 9000 * Llog ^ (9 : ℕ) ≤ Llog ^ (15 : ℕ) := by
      have h1' : (9000 : ℝ) ≤ Llog ^ (6 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) (by linarith : (10 : ℝ) ≤ Llog) 6
        norm_num at this; linarith
      calc
        9000 * Llog ^ (9 : ℕ) ≤ Llog ^ (6 : ℕ) * Llog ^ (9 : ℕ) :=
          mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = Llog ^ (15 : ℕ) := by ring
    have hstep : 4500 * Real.sqrt H * Llog ^ (9 : ℕ) ≤ (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) := by
      have := mul_le_mul_of_nonneg_left hL15 (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.sqrt H)
      linarith
    linarith only [h1, hr1, hr2, hstep, hΔ_lo]
  have ht5 : 2565 * Ω ^ 3 * Real.sqrt (Δ / H) ≤ 1 / (5 * Llog ^ 3) := by
    have hΔH : Δ / H ≤ X ^ (-(3 : ℝ) / 100) := by
      rw [div_le_iff₀ hH_pos]
      have hmul : X ^ (-(3 : ℝ) / 100) * H = X ^ ((17 : ℝ) / 100) := by
        rw [hH_eq, ← Real.rpow_add hm_pos]; norm_num
      linarith
    have hrt : Real.sqrt (Δ / H) ≤ (X ^ ((3 : ℝ) / 200))⁻¹ := by
      have h1 := Real.sqrt_le_sqrt hΔH
      rw [Real.sqrt_eq_rpow (X ^ (-(3 : ℝ) / 100)), ← Real.rpow_mul hm_pos.le,
        show -(3 : ℝ) / 100 * ((1 : ℝ) / 2) = -((3 : ℝ) / 200) by norm_num,
        Real.rpow_neg hm_pos.le] at h1
      exact h1
    rw [le_div_iff₀ (by positivity)]
    have hprod := mul_le_mul hΩ3_le hrt (Real.sqrt_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 12825 * Llog ^ 3)
    have hr1 : 12825 * Llog ^ 3 * (Ω ^ 3 * Real.sqrt (Δ / H)) =
        2565 * Ω ^ 3 * Real.sqrt (Δ / H) * (5 * Llog ^ 3) := by ring
    have hr2 : 12825 * Llog ^ 3 * (Llog ^ (6 : ℕ) * (X ^ ((3 : ℝ) / 200))⁻¹) =
        12825 * Llog ^ (9 : ℕ) * (X ^ ((3 : ℝ) / 200))⁻¹ := by ring
    have h2 : 12825 * Llog ^ (9 : ℕ) * (X ^ ((3 : ℝ) / 200))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hm_pos _)]
      have hL9 : Llog ^ (9 : ℕ) ≤ Llog ^ (30 : ℝ) := by
        rw [← Real.rpow_natCast Llog 9]; exact hL_mono _ _ (by norm_num)
      have hL30_nn : 0 ≤ Llog ^ (30 : ℝ) := Real.rpow_nonneg hLlog_pos.le _
      linarith only [hL9, hhp2, hL30_nn]
    linarith only [hmul, hr1, hr2, h2]
  have hrew : 1 / (5 * Llog ^ 3) + 1 / (5 * Llog ^ 3) + 1 / (5 * Llog ^ 3) +
      1 / (5 * Llog ^ 3) + 1 / (5 * Llog ^ 3) = 1 / Llog ^ 3 := by
    field_simp [hLlog_pos.ne'] <;> ring
  linarith only [ht1, ht2, ht3, ht4, ht5, hrew]

lemma dyadic_A_block_le_H_div_Llog3 {m D A : ℕ} (hg : GoodM m)
    (hD_lo : (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100))
    (hA1 : 1 ≤ A)
    (hA_lo : ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) / (4 * ((Real.log (m : ℝ)) ^ 2) ^ ((3 : ℝ) / 4)) ≤ (A : ℝ))
    (hA_hi : (A : ℝ) ≤ ((D : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 5)) * (Real.log (m : ℝ)) ^ 2) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let h := ⌊H⌋₊
    let Llog := Real.log X
    ∑ a ∈ Finset.Icc A (2 * A), ((Daset m h D a).card : ℝ) ≤ H / Llog ^ 3 := by
  intro X H h Llog
  set U := Llog ^ 2
  set Δ := (D : ℝ) / H
  obtain ⟨hD1, h4h, h6h, h18, hΔ_lo0, hΔ_hi0, hΔ_ge0⟩ := goodM_basic_D hg hD_lo hD_hi
  have hΔ_lo : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ := hΔ_lo0
  have hΔ_hi : Δ ≤ X ^ ((17 : ℝ) / 100) := hΔ_hi0
  have hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ := hΔ_ge0
  have hhp1 : (1000 : ℝ) * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200) := hg.hp1
  have hhp2 : (100000 : ℝ) * Llog ^ (30 : ℝ) < X ^ ((3 : ℝ) / 200) := hg.hp2
  have hm_pos : 0 < X := by have := hg.hm100; positivity
  have hm1_nat : 1 ≤ m := by have := hg.hm100; omega
  have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm1_nat
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hH5 : H ^ 5 = X := by
    dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hLlog_gt : 10000 < Llog := hg.hlog10000
  have hLlog_pos : 0 < Llog := by linarith
  have hh_le_H : (h : ℝ) ≤ H := Nat.floor_le hH_pos.le
  have hU_pos : 0 < U := by positivity
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  set Ω := (A : ℝ) / Δ
  have hΩ_pos : 0 < Ω := div_pos hA_pos hΔ_pos
  have hA_eq : (A : ℝ) = Δ * Ω := by dsimp only [Ω]; field_simp [hΔ_pos.ne']
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL_mono : ∀ a b : ℝ, a ≤ b → Llog ^ a ≤ Llog ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Llog) hab
  have hU34 : U ^ ((3 : ℝ) / 4) = Llog ^ ((3 : ℝ) / 2) := by
    dsimp only [U]; rw [← Real.rpow_natCast Llog 2, ← Real.rpow_mul hLlog_pos.le]; norm_num
  have hΩ_lo : 1 / (4 * U ^ ((3 : ℝ) / 4)) ≤ Ω := by
    dsimp only [Ω, Δ, U] at hA_lo ⊢
    rw [div_le_div_iff₀ (by positivity) hΔ_pos]
    have := mul_le_mul_of_nonneg_right hA_lo (by positivity : 0 ≤ 4 * (Llog ^ 2) ^ ((3 : ℝ) / 4))
    have hl : (D : ℝ) / H / (4 * (Llog ^ 2) ^ ((3 : ℝ) / 4)) * (4 * (Llog ^ 2) ^ ((3 : ℝ) / 4)) =
        (D : ℝ) / H := by field_simp [(Real.rpow_pos_of_pos hU_pos _).ne']
    linarith
  have hΩ_hi : Ω ≤ U := by
    dsimp only [Ω, Δ, U] at hA_hi ⊢
    rw [div_le_iff₀ hΔ_pos, mul_comm]
    exact hA_hi
  set L := ⌊Llog ^ (12 : ℕ)⌋₊
  have hL_ge_half : Llog ^ (12 : ℕ) / 2 ≤ (L : ℝ) := by
    have h1 : Llog ^ (12 : ℕ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ Llog ^ (12 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 12
      norm_num at this; linarith
    linarith
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by
      have : (2 : ℝ) ≤ Llog ^ (12 : ℕ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 12
        norm_num at this; linarith
      linarith
    exact_mod_cast this
  have hL_le : (L : ℝ) ≤ Llog ^ (12 : ℕ) := Nat.floor_le (by positivity)
  have hLA : L ≤ A := by
    have hA_ge : X ^ ((1 : ℝ) / 10) / (4 * Llog ^ ((3 : ℝ) / 2)) ≤ (A : ℝ) := by
      rw [hA_eq, ← hU34]
      have h1 := mul_le_mul hΔ_ge_X10 hΩ_lo (by positivity) hΔ_pos.le
      have hr : X ^ ((1 : ℝ) / 10) * (1 / (4 * U ^ ((3 : ℝ) / 4))) =
          X ^ ((1 : ℝ) / 10) / (4 * U ^ ((3 : ℝ) / 4)) := by ring
      linarith
    have hL12 : 4 * Llog ^ (12 : ℕ) * Llog ^ ((3 : ℝ) / 2) < X ^ ((1 : ℝ) / 10) := by
      have h1 : Llog ^ (12 : ℕ) * Llog ^ ((3 : ℝ) / 2) ≤ Llog ^ (30 : ℝ) := by
        rw [← Real.rpow_natCast Llog 12, ← Real.rpow_add hLlog_pos]
        exact hL_mono _ _ (by norm_num)
      have hX' := hX_mono ((3 : ℝ) / 200) ((1 : ℝ) / 10) (by norm_num)
      have h4L : 4 * Llog ^ (12 : ℕ) * Llog ^ ((3 : ℝ) / 2) =
          4 * (Llog ^ (12 : ℕ) * Llog ^ ((3 : ℝ) / 2)) := by ring
      linarith [hhp2, Real.rpow_nonneg hLlog_pos.le (30 : ℝ)]
    have h1 : (L : ℝ) ≤ (A : ℝ) := by
      have hdiv : Llog ^ (12 : ℕ) ≤ X ^ ((1 : ℝ) / 10) / (4 * Llog ^ ((3 : ℝ) / 2)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast h1
  have h2AD : 2 * A ≤ D := by
    have h2U : 2 * U ≤ H := by
      have h1 : U ≤ Llog ^ (10 : ℝ) := by
        dsimp only [U]
        have := hL_mono 2 10 (by norm_num)
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have hX' : X ^ ((1 : ℝ) / 200) ≤ H := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 5) (by norm_num)
      linarith [hhp1, Real.rpow_nonneg hLlog_pos.le (10 : ℝ)]
    have h1 : 2 * (A : ℝ) ≤ (D : ℝ) := by
      have h2A : 2 * (A : ℝ) ≤ 2 * (Δ * U) := by
        have hA_hi' : (A : ℝ) ≤ Δ * U := hA_hi
        linarith only [hA_hi']
      have h2U' := mul_le_mul_of_nonneg_left h2U hΔ_pos.le
      have hr : Δ * (2 * U) = 2 * (Δ * U) := by ring
      linarith only [hD_eq, h2A, h2U', hr]
    exact_mod_cast h1
  have hA2_ge : 1944 * H < (A : ℝ) ^ 2 := by
    have hA_lo2 : (1 / 8 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) / Llog ^ ((3 : ℝ) / 2) ≤ (A : ℝ) := by
      rw [hA_eq, ← hU34]
      have h1 := mul_le_mul hΔ_lo hΩ_lo (by positivity) hΔ_pos.le
      have hr : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) * (1 / (4 * U ^ ((3 : ℝ) / 4))) =
          (1 / 8 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) / U ^ ((3 : ℝ) / 4) := by ring
      linarith only [h1, hr]
    have hsq := pow_le_pow_left₀ (by positivity) hA_lo2 2
    have hlhs : ((1 / 8 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) / Llog ^ ((3 : ℝ) / 2)) ^ 2 =
        (1 / 64 : ℝ) * H * Llog ^ (27 : ℕ) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hH_pos.le,
        ← Real.rpow_natCast (Llog ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hLlog_pos.le,
        show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hLlog_pos.ne'] <;> ring
    have hL27 : (64 * 1945 : ℝ) ≤ Llog ^ (27 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Llog) 27
      norm_num at this; linarith
    have hstep := mul_le_mul_of_nonneg_left hL27 (by positivity : 0 ≤ (1 / 64 : ℝ) * H)
    linarith only [hsq, hlhs, hstep, hH_pos]
  have hinj : 1944 * (h : ℝ) < (A : ℝ) ^ 2 := by linarith
  have hδ4 : 60 * H / (A : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hRmin2 : 2 ≤ X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) := by
    have hrew : X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) = H * Ω ^ 3 / (72 * Δ) := by
      rw [← hH5, hD_eq, hA_eq]; field_simp [hH_pos.ne', hΔ_pos.ne']
    rw [hrew]
    have hΩ3 : 1 / (64 * Llog ^ ((9 : ℝ) / 2)) ≤ Ω ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hΩ_lo 3
      rw [div_pow, one_pow, mul_pow, hU34,
        ← Real.rpow_natCast (Llog ^ ((3 : ℝ) / 2)) 3, ← Real.rpow_mul hLlog_pos.le] at h1
      norm_num at h1
      have hrew1 : 1 / (64 * Llog ^ ((9 : ℝ) / 2)) = (Llog ^ ((9 : ℝ) / 2))⁻¹ * (1 / 64) := by ring
      rw [hrew1]
      exact h1
    have hHΔ : X ^ ((3 : ℝ) / 100) ≤ H / Δ := by
      rw [le_div_iff₀ hΔ_pos]
      have hmul : X ^ ((3 : ℝ) / 100) * X ^ ((17 : ℝ) / 100) = H := by
        dsimp only [H]; rw [← Real.rpow_add hm_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hΔ_hi (Real.rpow_nonneg hm_pos.le ((3 : ℝ) / 100))
      linarith only [h1, hmul]
    have hcomb := div_le_div_of_nonneg_right (mul_le_mul hHΔ hΩ3 (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 72)
    have h1 : 9216 * Llog ^ ((9 : ℝ) / 2) < X ^ ((3 : ℝ) / 100) := by
      have hL9 := hL_mono ((9 : ℝ) / 2) 30 (by norm_num)
      have hX3 := hX_mono ((3 : ℝ) / 200) ((3 : ℝ) / 100) (by norm_num)
      linarith [hhp2, Real.rpow_nonneg hLlog_pos.le (30 : ℝ)]
    have h2 : 2 ≤ X ^ ((3 : ℝ) / 100) * (1 / (64 * Llog ^ ((9 : ℝ) / 2))) / 72 := by
      have hr : X ^ ((3 : ℝ) / 100) * (1 / (64 * Llog ^ ((9 : ℝ) / 2))) / 72 =
          X ^ ((3 : ℝ) / 100) / (4608 * Llog ^ ((9 : ℝ) / 2)) := by ring
      rw [hr, le_div_iff₀ (by positivity)]
      linarith only [h1]
    have hr2 : H / Δ * Ω ^ 3 / 72 = H * Ω ^ 3 / (72 * Δ) := by ring
    linarith only [hcomb, h2, hr2]
  have hRmin6 : 6 * (h : ℝ) / (D : ℝ) ≤ X * (A : ℝ) ^ 3 / (72 * (D : ℝ) ^ 4) := by
    have h1 : 6 * (h : ℝ) / (D : ℝ) ≤ 1 := by rw [div_le_one hD_pos]; exact_mod_cast h6h
    linarith only [h1, hRmin2]
  have h4XA5 : 4 * X * (A : ℝ) ^ 5 ≤ H * (D : ℝ) ^ 5 := by
    have h4Ω5 : 4 * Ω ^ 5 ≤ H := by
      have h1 := pow_le_pow_left₀ hΩ_pos.le hΩ_hi 5
      have hU5 : U ^ 5 = Llog ^ (10 : ℝ) := by
        dsimp only [U]; rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hX' : X ^ ((1 : ℝ) / 200) ≤ H := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 5) (by norm_num)
      have hL10_nn : 0 ≤ Llog ^ (10 : ℝ) := Real.rpow_nonneg hLlog_pos.le _
      calc 4 * Ω ^ 5 ≤ 4 * U ^ 5 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 4 * Llog ^ (10 : ℝ) := by rw [hU5]
        _ ≤ 1000 * Llog ^ (10 : ℝ) := by linarith only [hL10_nn]
        _ ≤ X ^ ((1 : ℝ) / 200) := hhp1.le
        _ ≤ H := hX'
    rw [← hH5, hD_eq, hA_eq]
    have hl : 4 * H ^ 5 * (Δ * Ω) ^ 5 = (4 * Ω ^ 5) * (H ^ 5 * Δ ^ 5) := by ring
    have hr : H * (H * Δ) ^ 5 = H * (H ^ 5 * Δ ^ 5) := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_right h4Ω5 (by positivity)
  have hsec4 := dyadic_A_sum_bound (by have := hg.hm100; omega) hD1 hA1 hL_pos hLA h2AD
    hh_le_H h4h h18 hinj hRmin2 hRmin6 h4XA5 hδ4
  have hsec4' : ∑ a ∈ Finset.Icc A (2 * A), ((Daset m h D a).card : ℝ) ≤
      H * (18 * Ω ^ 4 / (L : ℝ) +
        108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 +
        27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ +
        900 * Real.sqrt H * Ω ^ 3 / Δ +
        2565 * Ω ^ 3 * Real.sqrt (Δ / H)) := hsec4
  have hsum5 : 18 * Ω ^ 4 / (L : ℝ) +
      108 * H * Real.sqrt (L : ℝ) * Ω ^ ((7 : ℝ) / 2) / Δ ^ 2 +
      27 * Ω ^ ((7 : ℝ) / 2) / Real.sqrt Δ +
      900 * Real.sqrt H * Ω ^ 3 / Δ +
      2565 * Ω ^ 3 * Real.sqrt (Δ / H) ≤ 1 / Llog ^ 3 :=
    five_terms_le_inv_Llog3 hm_pos hm1 hH_pos rfl hLlog_gt hhp1 hhp2 hΔ_lo hΔ_hi hΔ_ge_X10
      hΩ_pos hΩ_hi hL_pos hL_ge_half hL_le
  have hmulH := mul_le_mul_of_nonneg_left hsum5 hH_pos.le
  have hHrew : H * (1 / Llog ^ 3) = H / Llog ^ 3 := by ring
  linarith only [hsec4', hmulH, hHrew]

lemma med_gaps_sum_le {m D : ℕ} (hg : GoodM m)
    (hD_lo : (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let h := ⌊H⌋₊
    let Llog := Real.log X
    let U := Llog ^ 2
    let Δ := (D : ℝ) / H
    let A0 := ⌊Δ / U ^ ((3 : ℝ) / 4)⌋₊
    let Amax := ⌊Δ * U⌋₊
    ∑ a ∈ Finset.Icc A0 Amax, ((Daset m h D a).card : ℝ) ≤ H / U := by
  intro X H h Llog U Δ A0 Amax
  obtain ⟨hD1, _, _, _, _, _, hΔ_ge0⟩ := goodM_basic_D hg hD_lo hD_hi
  have hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ := hΔ_ge0
  have hhp1 : (1000 : ℝ) * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200) := hg.hp1
  have hhexp : 16 * Llog ^ (4 : ℕ) < Real.exp (Llog / 4) := hg.hexp
  have hm_pos : 0 < X := by have := hg.hm100; positivity
  have hm1_nat : 1 ≤ m := by have := hg.hm100; omega
  have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm1_nat
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hLlog_gt : 10000 < Llog := hg.hlog10000
  have hLlog_pos : 0 < Llog := by linarith
  have hU_pos : 0 < U := by positivity
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL_mono : ∀ a b : ℝ, a ≤ b → Llog ^ a ≤ Llog ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Llog) hab
  have hU34 : U ^ ((3 : ℝ) / 4) = Llog ^ ((3 : ℝ) / 2) := by
    dsimp only [U]; rw [← Real.rpow_natCast Llog 2, ← Real.rpow_mul hLlog_pos.le]; norm_num
  set A0_r := Δ / U ^ ((3 : ℝ) / 4)
  have hA0_r_ge2 : 2 ≤ A0_r := by
    dsimp only [A0_r]; rw [hU34]
    have hL1 : 2 * Llog ^ ((3 : ℝ) / 2) < X ^ ((1 : ℝ) / 10) := by
      have h1 := hL_mono ((3 : ℝ) / 2) 10 (by norm_num)
      have h2 := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 10) (by norm_num)
      have h3 : 0 < Llog ^ (10 : ℝ) := Real.rpow_pos_of_pos hLlog_pos (10 : ℝ)
      linarith only [h1, h2, h3, hhp1]
    have : 2 ≤ X ^ ((1 : ℝ) / 10) / Llog ^ ((3 : ℝ) / 2) := (le_div_iff₀ (by positivity)).mpr hL1.le
    exact this.trans (div_le_div_of_nonneg_right hΔ_ge_X10 (by positivity))
  have hA0_ge_half : A0_r / 2 ≤ (A0 : ℝ) := by
    have h1 : A0_r - 1 < (A0 : ℝ) := Nat.sub_one_lt_floor A0_r
    linarith
  have hA0_pos : 1 ≤ A0 := by
    have : (1 : ℝ) ≤ (A0 : ℝ) := by linarith
    exact_mod_cast this
  have hAmax_le_D : Amax ≤ D := by
    have hU_le_H : U ≤ H := by
      have h1 : U ≤ Llog ^ (10 : ℝ) := by
        dsimp only [U]
        have := hL_mono 2 10 (by norm_num)
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have hX' : X ^ ((1 : ℝ) / 200) ≤ H := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 5) (by norm_num)
      linarith [hhp1, Real.rpow_nonneg hLlog_pos.le (10 : ℝ)]
    have h1 : (Amax : ℝ) ≤ (D : ℝ) := by
      have hfl : (Amax : ℝ) ≤ Δ * U := Nat.floor_le (by positivity)
      rw [hD_eq]; nlinarith
    exact_mod_cast h1
  set J := Nat.log 2 (2 * m) + 1
  set Jset : Finset ℕ := (Finset.range J).filter (fun j => A0 ≤ 2 * 2 ^ j ∧ 2 ^ j ≤ Amax)
  have hcover : Finset.Icc A0 Amax ⊆ Jset.biUnion (fun j => Finset.Icc (2 ^ j) (2 * 2 ^ j)) := by
    intro a ha
    have haI := Finset.mem_Icc.mp ha
    have ha_pos : 1 ≤ a := hA0_pos.trans haI.1
    set j := Nat.log 2 a
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
      · have hD_le_m : D ≤ m := by
          have h1' : (D : ℝ) ≤ (m : ℝ) :=
            hD_hi.trans ((hX_mono ((37 : ℝ) / 100) 1 (by norm_num)).trans (by rw [Real.rpow_one]))
          exact_mod_cast h1'
        have hlog_le : Nat.log 2 a ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (b := 2) (by omega)
        omega
      · have hlt : a < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega
      · exact (Nat.pow_log_le_self 2 (by omega : a ≠ 0)).trans haI.2
    · refine Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega : a ≠ 0), ?_⟩
      have hlt : a < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega
  have hsum_dyad : ∑ a ∈ Finset.Icc A0 Amax, ((Daset m h D a).card : ℝ) ≤
      ∑ j ∈ Jset, ∑ a ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), ((Daset m h D a).card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.cast_nonneg _)).trans
      (sum_biUnion_le_aux Jset (fun j => Finset.Icc (2 ^ j) (2 * 2 ^ j))
        (fun a => ((Daset m h D a).card : ℝ)) (fun _ => Nat.cast_nonneg _))
  have hJset_card : (Jset.card : ℝ) ≤ Llog := by
    by_cases hJe : Jset.Nonempty
    · set j1 := Jset.min' hJe
      set j2 := Jset.max' hJe
      have hj1 := (Finset.mem_filter.mp (Jset.min'_mem hJe)).2
      have hj2 := (Finset.mem_filter.mp (Jset.max'_mem hJe)).2
      have hjle : j1 ≤ j2 := Finset.min'_le Jset j2 (Jset.max'_mem hJe)
      have hcard_le : Jset.card ≤ j2 - j1 + 1 := by
        have hsub : Jset ⊆ Finset.Icc j1 j2 := fun j hj =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le Jset j hj, Finset.le_max' Jset j hj⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this; omega
      have h2diff : (2 : ℝ) ^ (j2 - j1) ≤ 4 * Llog ^ (4 : ℕ) := by
        have hpow_mul : (2 : ℝ) ^ (j2 - j1) * (2 : ℝ) ^ j1 = (2 : ℝ) ^ j2 := by
          rw [← pow_add, Nat.sub_add_cancel hjle]
        have hj2_le : (2 : ℝ) ^ j2 ≤ Δ * U := by
          have hnat : ((2 ^ j2 : ℕ) : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hj2.2
          simpa using hnat.trans (Nat.floor_le (by positivity))
        have hj1_ge : Δ / (4 * U ^ ((3 : ℝ) / 4)) ≤ (2 : ℝ) ^ j1 := by
          have hnat : (A0 : ℝ) ≤ 2 * (2 : ℝ) ^ j1 := by
            have : ((A0 : ℕ) : ℝ) ≤ ((2 * 2 ^ j1 : ℕ) : ℝ) := by exact_mod_cast hj1.1
            simpa using this
          dsimp only [A0_r] at hA0_ge_half
          have hdiv4 : Δ / (4 * U ^ ((3 : ℝ) / 4)) = Δ / U ^ ((3 : ℝ) / 4) / 4 := by ring
          linarith
        have hmul_le : (2 : ℝ) ^ (j2 - j1) * (Δ / (4 * U ^ ((3 : ℝ) / 4))) ≤ Δ * U := by
          have := mul_le_mul_of_nonneg_left hj1_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j2 - j1))
          linarith
        have hdiv_le : (2 : ℝ) ^ (j2 - j1) ≤ 4 * U * U ^ ((3 : ℝ) / 4) := by
          have h1' := mul_le_mul_of_nonneg_right hmul_le (by positivity : 0 ≤ 4 * U ^ ((3 : ℝ) / 4) / Δ)
          have hl : (2 : ℝ) ^ (j2 - j1) * (Δ / (4 * U ^ ((3 : ℝ) / 4))) * (4 * U ^ ((3 : ℝ) / 4) / Δ) =
              (2 : ℝ) ^ (j2 - j1) := by field_simp [hΔ_pos.ne', (Real.rpow_pos_of_pos hU_pos _).ne']
          have hr : Δ * U * (4 * U ^ ((3 : ℝ) / 4) / Δ) = 4 * U * U ^ ((3 : ℝ) / 4) := by
            field_simp [hΔ_pos.ne'] <;> ring
          linarith
        have hU74 : U * U ^ ((3 : ℝ) / 4) ≤ Llog ^ (4 : ℕ) := by
          rw [hU34]; dsimp only [U]
          have h1' := hL_mono ((3 : ℝ) / 2) 2 (by norm_num)
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1'
          nlinarith
        linarith
      have hlog_bd : ((j2 - j1 : ℕ) : ℝ) ≤ Llog / 2 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hL4_nn : 0 ≤ Llog ^ (4 : ℕ) := pow_nonneg hLlog_pos.le 4
        have h2_lt_exp : (2 : ℝ) ^ (j2 - j1) < Real.exp (Llog / 4) := by
          linarith only [h2diff, hhexp, hL4_nn]
        have hlog_lt := Real.log_lt_log (by positivity) h2_lt_exp
        rw [Real.log_pow, Real.log_exp] at hlog_lt
        have hmul : ((j2 - j1 : ℕ) : ℝ) * (1 / 2) ≤ ((j2 - j1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
        linarith
      have hc_r : (Jset.card : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hJe
      rw [hJe, Finset.card_empty, Nat.cast_zero]; exact hLlog_pos.le
  have hdyad_pt : ∀ j ∈ Jset,
      ∑ a ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), ((Daset m h D a).card : ℝ) ≤ H / Llog ^ 3 := by
    intro j hj
    have hjP := (Finset.mem_filter.mp hj).2
    have hA_lo' : Δ / (4 * U ^ ((3 : ℝ) / 4)) ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h1' : (A0 : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hjP.1
      dsimp only [A0_r] at hA0_ge_half
      have hdiv4 : Δ / (4 * U ^ ((3 : ℝ) / 4)) = Δ / U ^ ((3 : ℝ) / 4) / 4 := by ring
      linarith
    have hA_hi' : ((2 ^ j : ℕ) : ℝ) ≤ Δ * U := by
      have h1' : ((2 ^ j : ℕ) : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hjP.2
      exact h1'.trans (Nat.floor_le (by positivity))
    exact dyadic_A_block_le_H_div_Llog3 hg hD_lo hD_hi (Nat.one_le_pow j 2 (by norm_num)) hA_lo' hA_hi'
  have htot_dyad : ∑ j ∈ Jset, ∑ a ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), ((Daset m h D a).card : ℝ) ≤ H / U := by
    calc
      ∑ j ∈ Jset, ∑ a ∈ Finset.Icc (2 ^ j) (2 * 2 ^ j), ((Daset m h D a).card : ℝ)
          ≤ ∑ _j ∈ Jset, (H / Llog ^ 3) := Finset.sum_le_sum hdyad_pt
      _ = (Jset.card : ℝ) * (H / Llog ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Llog * (H / Llog ^ 3) := mul_le_mul_of_nonneg_right hJset_card (by positivity)
      _ = H / U := by dsimp only [U]; field_simp [hLlog_pos.ne']
  exact hsum_dyad.trans htot_dyad

lemma tiny_gaps_sum_le {m D : ℕ} (hg : GoodM m)
    (hD_lo : (1 / 2 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 10) * (Real.log (m : ℝ)) ^ (15 : ℕ) ≤ (D : ℝ))
    (hD_hi : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100)) :
    let X := (m : ℝ)
    let H := X ^ ((1 : ℝ) / 5)
    let h := ⌊H⌋₊
    let Llog := Real.log X
    let U := Llog ^ 2
    let Δ := (D : ℝ) / H
    let A1 := ⌊Δ ^ ((3 : ℝ) / 2) / (Real.sqrt H * Real.sqrt U)⌋₊
    ∑ a ∈ Finset.Icc 1 A1, ((Daset m h D a).card : ℝ) ≤ 13 * H / U := by
  intro X H h Llog U Δ A1
  obtain ⟨hD1, h4h, _, h18, _, _, hΔ_ge_X10⟩ := goodM_basic_D hg hD_lo hD_hi
  obtain ⟨hA1_pos, _, hA1_le_HU, _⟩ := small_gaps_sum_le hg hD_lo hD_hi
  have hm_pos : 0 < X := by have := hg.hm100; positivity
  have hm1_nat : 1 ≤ m := by have := hg.hm100; omega
  have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm1_nat
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hH5 : H ^ 5 = X := by
    dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hLlog_pos : 0 < Llog := by linarith [hg.hlog10000]
  have hU_pos : 0 < U := by positivity
  have hU_ge1 : (1 : ℝ) ≤ U := by dsimp only [U]; nlinarith [hg.hlog10000]
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hA1_HU' : (A1 : ℝ) ≤ H / U := hA1_le_HU
  have hA1_le_D : A1 ≤ D := by
    have hΔ_ge1 : (1 : ℝ) ≤ Δ :=
      (Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hΔ_ge_X10
    have h1 : (A1 : ℝ) ≤ (D : ℝ) := by
      have h2 : H / U ≤ H := div_le_self hH_pos.le hU_ge1
      rw [hD_eq]; nlinarith
    exact_mod_cast h1
  have h2 : ∑ a ∈ Finset.Icc 1 A1, ((Daset m h D a).card : ℝ) ≤
      ∑ _a ∈ Finset.Icc 1 A1, (12 * X * (A1 : ℝ) / (D : ℝ) ^ 3 + 1) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have haI := Finset.mem_Icc.mp ha
    have hfa := Da_card_le_Fa (by have := hg.hm100; omega) hD1 haI.1 (by omega) h4h h18
    have ha_le : (a : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast haI.2
    have hterm : 12 * X * (a : ℝ) / (D : ℝ) ^ 3 ≤ 12 * X * (A1 : ℝ) / (D : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (by positivity)) (by positivity)
    linarith
  rw [Finset.sum_const, Nat.card_Icc, show A1 + 1 - 1 = A1 by omega, nsmul_eq_mul] at h2
  set A1_r := Δ ^ ((3 : ℝ) / 2) / (Real.sqrt H * Real.sqrt U)
  have hA1_sq : (A1 : ℝ) ^ 2 ≤ Δ ^ 3 / (H * U) := by
    have hfl : (A1 : ℝ) ≤ A1_r := Nat.floor_le (by positivity)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg A1) hfl 2
    have hrhs : A1_r ^ 2 = Δ ^ 3 / (H * U) := by
      dsimp only [A1_r]
      rw [div_pow, mul_pow, Real.sq_sqrt hH_pos.le, Real.sq_sqrt hU_pos.le,
        ← Real.rpow_natCast (Δ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hΔ_pos.le]
      norm_num
    linarith
  have hterm1 : (A1 : ℝ) * (12 * X * (A1 : ℝ) / (D : ℝ) ^ 3) ≤ 12 * H / U := by
    have hrew : (A1 : ℝ) * (12 * X * (A1 : ℝ) / (D : ℝ) ^ 3) =
        12 * X / (D : ℝ) ^ 3 * (A1 : ℝ) ^ 2 := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hA1_sq (by positivity : 0 ≤ 12 * X / (D : ℝ) ^ 3)
    have hcalc : 12 * X / (D : ℝ) ^ 3 * (Δ ^ 3 / (H * U)) = 12 * H / U := by
      rw [← hH5, hD_eq]; field_simp [hH_pos.ne', hΔ_pos.ne', hU_pos.ne']
    linarith
  have hdist : (A1 : ℝ) * (12 * X * (A1 : ℝ) / (D : ℝ) ^ 3 + 1) =
      (A1 : ℝ) * (12 * X * (A1 : ℝ) / (D : ℝ) ^ 3) + (A1 : ℝ) := by ring
  have h12 : 12 * H / U = 12 * (H / U) := by ring
  have h13 : 13 * H / U = 13 * (H / U) := by ring
  linarith only [h2, hdist, hterm1, hA1_HU', h12, h13]

lemma dyadic_D_card_bound :
    ∀ᶠ m : ℕ in atTop,
      let X := (m : ℝ)
      let H := X ^ ((1 : ℝ) / 5)
      let h := ⌊H⌋₊
      let Llog := Real.log X
      ∀ D : ℕ,
        (1 / 2 : ℝ) * X ^ ((3 : ℝ) / 10) * Llog ^ (15 : ℕ) ≤ (D : ℝ) →
        (D : ℝ) ≤ X ^ ((37 : ℝ) / 100) →
        ((Dset m h D).card : ℝ) ≤ 20 * H / Llog ^ 2 := by
  filter_upwards [eventually_goodM] with m hg
  intro X H h Llog D hD_lo hD_hi
  set U := Llog ^ 2
  set Δ := (D : ℝ) / H
  obtain ⟨hD1, h4h, h6h, h18, hΔ_lo0, hΔ_hi0, hΔ_ge0⟩ := goodM_basic_D hg hD_lo hD_hi
  have hΔ_lo : (1 / 2 : ℝ) * Real.sqrt H * Llog ^ (15 : ℕ) ≤ Δ := hΔ_lo0
  have hΔ_hi : Δ ≤ X ^ ((17 : ℝ) / 100) := hΔ_hi0
  have hΔ_ge_X10 : X ^ ((1 : ℝ) / 10) ≤ Δ := hΔ_ge0
  have hhp1 : (1000 : ℝ) * Llog ^ (10 : ℝ) < X ^ ((1 : ℝ) / 200) := hg.hp1
  obtain ⟨hA1_pos, hA1_le_A0, hA1_le_HU, hsm_sum⟩ := small_gaps_sum_le hg hD_lo hD_hi
  have hm_pos : 0 < X := by have := hg.hm100; positivity
  have hm1_nat : 1 ≤ m := by have := hg.hm100; omega
  have hm1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm1_nat
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hm_pos _
  have hH5 : H ^ 5 = X := by
    dsimp only [H]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hLlog_gt : 10000 < Llog := hg.hlog10000
  have hLlog_pos : 0 < Llog := by linarith
  have hU_pos : 0 < U := by positivity
  have hU_ge1 : (1 : ℝ) ≤ U := by dsimp only [U]; nlinarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_ge_X10
  have hD_eq : (D : ℝ) = H * Δ := by dsimp only [Δ]; field_simp [hH_pos.ne']
  have hX_mono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le hm1 hab
  have hL_mono : ∀ a b : ℝ, a ≤ b → Llog ^ a ≤ Llog ^ b := fun a b hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Llog) hab
  have hU34 : U ^ ((3 : ℝ) / 4) = Llog ^ ((3 : ℝ) / 2) := by
    dsimp only [U]; rw [← Real.rpow_natCast Llog 2, ← Real.rpow_mul hLlog_pos.le]; norm_num
  set A1_r := Δ ^ ((3 : ℝ) / 2) / (Real.sqrt H * Real.sqrt U)
  set A0_r := Δ / U ^ ((3 : ℝ) / 4)
  set Amax_r := Δ * U
  set A1 := ⌊A1_r⌋₊
  set A0 := ⌊A0_r⌋₊
  set Amax := ⌊Amax_r⌋₊
  have h1_le_HU : (1 : ℝ) ≤ H / U := by
    rw [one_le_div hU_pos]
    have h1 : U ≤ Llog ^ (10 : ℝ) := by
      dsimp only [U]
      have := hL_mono 2 10 (by norm_num)
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hX' : X ^ ((1 : ℝ) / 200) ≤ H := hX_mono ((1 : ℝ) / 200) ((1 : ℝ) / 5) (by norm_num)
    linarith [hhp1, Real.rpow_nonneg hLlog_pos.le (10 : ℝ)]
  set 𝒟 := Dset m h D
  by_cases hN0 : 𝒟.card ≤ 1
  · have h1 : (𝒟.card : ℝ) ≤ 1 := by exact_mod_cast hN0
    have hU_eq : 20 * H / Llog ^ 2 = 20 * (H / U) := by dsimp only [U]; ring
    change (𝒟.card : ℝ) ≤ 20 * H / Llog ^ 2
    linarith only [h1, h1_le_HU, hU_eq]
  · push_neg at hN0
    set N := 𝒟.card
    let e : Fin N ↪o ℕ := 𝒟.orderEmbOfFin rfl
    let gap : Fin (N - 1) → ℕ := fun i => e ⟨i.1 + 1, by omega⟩ - e ⟨i.1, by omega⟩
    have hgap_pos : ∀ i : Fin (N - 1), 1 ≤ gap i := by
      intro i
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ := e.strictMono (by simp [Fin.lt_def])
      dsimp only [gap]; omega
    have hgap_mem : ∀ i : Fin (N - 1), e ⟨i.1, by omega⟩ ∈ Daset m h D (gap i) := by
      intro i
      refine Finset.mem_filter.mpr ⟨𝒟.orderEmbOfFin_mem rfl ⟨i.1, by omega⟩, ?_⟩
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ := e.strictMono (by simp [Fin.lt_def])
      have hadd : e ⟨i.1, by omega⟩ + gap i = e ⟨i.1 + 1, by omega⟩ := by dsimp only [gap]; omega
      rw [hadd]
      exact 𝒟.orderEmbOfFin_mem rfl ⟨i.1 + 1, by omega⟩
    set I_lg := Finset.univ.filter (fun i : Fin (N - 1) => Amax < gap i)
    set I_ti := Finset.univ.filter (fun i : Fin (N - 1) => gap i ≤ A1)
    set I_sm := Finset.univ.filter (fun i : Fin (N - 1) => A1 < gap i ∧ gap i < A0)
    set I_md := Finset.univ.filter (fun i : Fin (N - 1) => A0 ≤ gap i ∧ gap i ≤ Amax)
    have hpart_N : N - 1 ≤ I_lg.card + I_ti.card + I_sm.card + I_md.card := by
      have hsub : (Finset.univ : Finset (Fin (N - 1))) ⊆ ((I_lg ∪ I_ti) ∪ I_sm) ∪ I_md := by
        intro i _
        by_cases h1 : Amax < gap i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)))
        · by_cases h2 : gap i ≤ A1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)))
          · by_cases h3 : gap i < A0
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, h3⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, by omega⟩)
      have hc0 := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc0
      have hc1 := Finset.card_union_le ((I_lg ∪ I_ti) ∪ I_sm) I_md
      have hc2 := Finset.card_union_le (I_lg ∪ I_ti) I_sm
      have hc3 := Finset.card_union_le I_lg I_ti
      omega
    have hB1 : (I_lg.card : ℝ) ≤ H / U := by
      have hsum_gaps : ∑ i : Fin (N - 1), gap i = e ⟨N - 1, by omega⟩ - e ⟨0, by omega⟩ := by
        let g : ℕ → ℕ := fun j => if hj : j < N - 1 then e ⟨j + 1, by omega⟩ - e ⟨j, by omega⟩ else 0
        have htele : ∀ k : ℕ, (hk : k < N) →
            ∑ j ∈ Finset.range k, g j = e ⟨k, hk⟩ - e ⟨0, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [Finset.sum_range_succ, ih (by omega)]
            have hgk : g k = e ⟨k + 1, hk⟩ - e ⟨k, by omega⟩ := dif_pos (by omega)
            rw [hgk]
            have h0 : e ⟨0, by omega⟩ ≤ e ⟨k, by omega⟩ := e.monotone (by simp [Fin.le_def])
            have h1 : e ⟨k, by omega⟩ ≤ e ⟨k + 1, hk⟩ := e.monotone (by simp [Fin.le_def])
            omega
        have hfin : ∑ i : Fin (N - 1), gap i = ∑ j ∈ Finset.range (N - 1), g j := by
          rw [← Fin.sum_univ_eq_sum_range g]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [gap, g]
          rw [dif_pos i.2]
        rw [hfin]
        exact htele (N - 1) (by omega)
      have hsum_le_D : (∑ i ∈ I_lg, (gap i : ℝ)) ≤ (D : ℝ) := by
        have h1 : ∑ i ∈ I_lg, gap i ≤ ∑ i : Fin (N - 1), gap i :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have he0_mem : e ⟨0, by omega⟩ ∈ Dset m h D := 𝒟.orderEmbOfFin_mem rfl ⟨0, by omega⟩
        have heN_mem : e ⟨N - 1, by omega⟩ ∈ Dset m h D := 𝒟.orderEmbOfFin_mem rfl ⟨N - 1, by omega⟩
        unfold Dset at he0_mem heN_mem
        have he0 : D ≤ e ⟨0, by omega⟩ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he0_mem).1).1
        have heN : e ⟨N - 1, by omega⟩ ≤ 2 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp heN_mem).1).2
        have h2 : ∑ i ∈ I_lg, gap i ≤ D := by omega
        exact_mod_cast h2
      have hsum_ge : (I_lg.card : ℝ) * (Δ * U) ≤ ∑ i ∈ I_lg, (gap i : ℝ) := by
        have hpt : ∀ i ∈ I_lg, Δ * U ≤ (gap i : ℝ) := by
          intro i hi
          have hgt : Amax < gap i := (Finset.mem_filter.mp hi).2
          have hlt : Δ * U < ((Amax + 1 : ℕ) : ℝ) := by
            push_cast [Amax]; exact Nat.lt_floor_add_one (Δ * U)
          have hle : ((Amax + 1 : ℕ) : ℝ) ≤ (gap i : ℝ) := by exact_mod_cast hgt
          linarith
        calc
          (I_lg.card : ℝ) * (Δ * U) = ∑ _i ∈ I_lg, (Δ * U) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ I_lg, (gap i : ℝ) := Finset.sum_le_sum hpt
      rw [le_div_iff₀ hU_pos]
      have h3 : (I_lg.card : ℝ) * (Δ * U) ≤ H * Δ := by rw [← hD_eq]; linarith
      nlinarith
    have hinj_gaps : ∀ (J : Finset (Fin (N - 1))) (Sa : Finset ℕ),
        (∀ i ∈ J, gap i ∈ Sa) →
        (J.card : ℝ) ≤ ∑ a ∈ Sa, ((Daset m h D a).card : ℝ) := by
      intro J Sa hmem
      have hnat : J.card ≤ (Sa.sigma (fun a => Daset m h D a)).card := by
        refine Finset.card_le_card_of_injOn (fun i => ⟨gap i, e ⟨i.1, by omega⟩⟩) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe] at hi ⊢
          exact Finset.mem_sigma.mpr ⟨hmem i hi, hgap_mem i⟩
        · intro i₁ _ i₂ _ heq
          have hsnd : e ⟨i₁.1, by omega⟩ = e ⟨i₂.1, by omega⟩ :=
            congrArg (fun x : (a : ℕ) × ℕ => x.2) heq
          have hinj_e := e.injective hsnd
          ext
          exact congrArg (Fin.val (n := N)) hinj_e
      rw [Finset.card_sigma] at hnat
      exact_mod_cast hnat
    have hB2 : (I_ti.card : ℝ) ≤ 13 * H / U := by
      have h1 := hinj_gaps I_ti (Finset.Icc 1 A1) (fun i hi =>
        Finset.mem_Icc.mpr ⟨hgap_pos i, (Finset.mem_filter.mp hi).2⟩)
      have hti_sum : ∑ a ∈ Finset.Icc 1 A1, ((Daset m h D a).card : ℝ) ≤ 13 * H / U :=
        tiny_gaps_sum_le hg hD_lo hD_hi
      exact h1.trans hti_sum
    have hB3 : (I_sm.card : ℝ) ≤ 4 * H / U := by
      have h1 := hinj_gaps I_sm (Finset.Icc (A1 + 1) A0) (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsm_sum' : ∑ a ∈ Finset.Icc (A1 + 1) A0, ((Daset m h D a).card : ℝ) ≤ 4 * H / U := hsm_sum
      exact h1.trans hsm_sum'
    have hB4 : (I_md.card : ℝ) ≤ H / U := by
      have h1 := hinj_gaps I_md (Finset.Icc A0 Amax) (fun i hi => Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
      have hmd_sum : ∑ a ∈ Finset.Icc A0 Amax, ((Daset m h D a).card : ℝ) ≤ H / U :=
        med_gaps_sum_le hg hD_lo hD_hi
      exact h1.trans hmd_sum
    have hN_le : N ≤ 1 + I_lg.card + I_ti.card + I_sm.card + I_md.card := by omega
    have hN_r : (N : ℝ) ≤ 1 + (I_lg.card : ℝ) + (I_ti.card : ℝ) + (I_sm.card : ℝ) + (I_md.card : ℝ) := by
      exact_mod_cast hN_le
    have hU_eq : 20 * H / Llog ^ 2 = 20 * (H / U) := by dsimp only [U]; ring
    have h13 : 13 * H / U = 13 * (H / U) := by ring
    have h4 : 4 * H / U = 4 * (H / U) := by ring
    change (N : ℝ) ≤ 20 * H / Llog ^ 2
    linarith only [hN_r, h1_le_HU, hB1, hB2, hB3, hB4, hU_eq, h13, h4]

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4

open Filter Real Finset
open scoped Topology

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  unfold OMA.R_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1
  filter_upwards [OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4.dyadic_D_card_bound, OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4.eventually_goodM] with m hb hg
  intro D hlo hhi
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := hg.hm100; omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlo' := hlo
  have hhi' : (D : ℝ) ≤ (m : ℝ) ^ ((37 : ℝ) / 100) :=
    hhi.trans (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have hset : {d : ℕ | D ≤ d ∧ d ≤ 2 * D ∧ ∃ q : ℕ, m ≤ q * d ^ 2 ∧ q * d ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊} = ↑(OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4.Dset m ⌊(m : ℝ) ^ ((1 : ℝ) / 5)⌋₊ D) := by
    ext d; rw [Finset.mem_coe, OMA.P_mo_299508_R1_H2_R1_H2_R1_H2_R1_H4.mem_Dset_iff]; exact Iff.rfl
  rw [hset, Set.ncard_coe_finset]
  exact hb D hlo' hhi'
