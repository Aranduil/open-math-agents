import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1

-- Reduction ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R2
-- Credit: @zainhash

/-!
The Dirichlet inverse of ideal counting factors at the level of squarefree
prime-ideal subsets. Retain the signs for prime-norm factors and use weighted
absolute convergence for the factors of higher residue degree.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4f4fe7b08/proofs/ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H1.lean

open Finset NumberField
open scoped NumberField in
theorem erhPrimeNorm_convolution_inverse :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro K _ _ P N a f z
  let pr (S : Finset P) : Ideal (𝓞 K) := ∏ p ∈ S, p.1

  have norm_pr (S : Finset P) : Ideal.absNorm (pr S) = N S := by
    simp [pr, N, map_prod]

  have pr_ne_bot (S : Finset P) : pr S ≠ ⊥ := by
    intro h
    have h0 : (∏ p ∈ S, p.1) = 0 := h
    obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp h0
    exact p.2.2 hp

  have maximal (p : P) : p.1.IsMaximal :=
    Ideal.IsPrime.isMaximal_of_ne_bot p.2.1 p.2.2

  have pr_dvd_iff (S : Finset P) (I : Ideal (𝓞 K)) :
      pr S ∣ I ↔ ∀ p ∈ S, p.1 ∣ I := by
    constructor
    · intro h p hp
      exact (Finset.dvd_prod_of_mem (fun q : P => q.1) hp).trans h
    · intro h
      apply Finset.prod_dvd_of_coprime _ h
      intro p _ q _ hpq
      have := maximal p
      have := maximal q
      exact Ideal.isCoprime_of_isMaximal (fun e => hpq (Subtype.ext e))

  have norm_le_of_dvd (p : P) (I : Ideal (𝓞 K)) (n : ℕ) (hn : n ≠ 0)
      (hI : Ideal.absNorm I = n) (h : p.1 ∣ I) : Ideal.absNorm p.1 ≤ n := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    rw [← hI]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)

  have finP (n : ℕ) : {p : P | Ideal.absNorm p.1 ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage Subtype.val_injective.injOn

  let Q (n : ℕ) : Finset P := (finP n).toFinset

  have mem_Q (n : ℕ) (p : P) : p ∈ Q n ↔ Ideal.absNorm p.1 ≤ n := by
    simp [Q]

  let IdN (e : ℕ) : Finset (Ideal (𝓞 K)) :=
    (Ideal.finite_setOfPred_absNorm_eq e).toFinset

  have mem_IdN (e : ℕ) (I : Ideal (𝓞 K)) : I ∈ IdN e ↔ Ideal.absNorm I = e := by
    simp [IdN]

  have card_IdN (e : ℕ) :
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = e} = (IdN e).card := by
    dsimp only [IdN]
    rw [← Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_eq e),
      ← Nat.card_coe_set_eq]
    rfl

  have subset_Q (S : Finset P) (d n : ℕ) (hd : N S = d) (hd0 : d ≠ 0) (hdn : d ≤ n) :
      S ⊆ Q n := by
    intro p hp
    rw [mem_Q]
    have : Ideal.absNorm p.1 ∣ N S := Finset.dvd_prod_of_mem (fun q : P => Ideal.absNorm q.1) hp
    rw [hd] at this
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) this).trans hdn

  have a_eq (d n : ℕ) (hd0 : d ≠ 0) (hdn : d ≤ n) :
      (∑' S : (N) ⁻¹' {d}, (-1 : ℂ)^S.1.card) =
        ∑ S ∈ (Q n).powerset.filter (fun S => N S = d), (-1 : ℂ)^S.card := by
    classical
    have hs : (N) ⁻¹' {d} = ↑((Q n).powerset.filter (fun S => N S = d)) := by
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_filter, mem_powerset,
        Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨subset_Q S d n h hd0 hdn, h⟩, fun h => h.2⟩
    rw [hs, Finset.tsum_subtype' _ (fun S : Finset P => (-1 : ℂ)^S.card)]


  have filter_empty_iff (n : ℕ) (hn : n ≠ 0) (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = n) :
      (Q n).filter (fun p => p.1 ∣ I) = ∅ ↔ I = ⊤ := by
    classical
    constructor
    · intro h
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      have hI0 : I ≠ ⊥ := by
        intro e
        rw [e, Ideal.absNorm_bot] at hI
        exact hn hI.symm
      have hM0 : M ≠ ⊥ := fun e => hI0 (le_bot_iff.mp (e ▸ hIM))
      let p : P := ⟨M, hM.isPrime, hM0⟩
      have hdvd : p.1 ∣ I := Ideal.dvd_iff_le.mpr hIM
      have hp : p ∈ (Q n).filter (fun p => p.1 ∣ I) := by
        rw [mem_filter, mem_Q]
        exact ⟨norm_le_of_dvd p I n hn hI hdvd, hdvd⟩
      rw [h] at hp
      exact absurd hp (Finset.notMem_empty _)
    · intro h
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      rw [h] at hp
      exact p.2.1.ne_top (top_le_iff.mp (Ideal.le_of_dvd hp))

  have conv (n : ℕ) (hn : n ≠ 0) :
      ∑ x ∈ n.divisorsAntidiagonal,
        (∑ S ∈ (Q n).powerset.filter (fun S => N S = x.1), (-1 : ℂ)^S.card) *
          ((IdN x.2).card : ℂ) = if n = 1 then 1 else 0 := by
    classical
    calc _ = ∑ y ∈ (n.divisorsAntidiagonal).sigma (fun x =>
            ((Q n).powerset.filter (fun S => N S = x.1)) ×ˢ IdN x.2),
            (-1 : ℂ)^y.2.1.card := by
          rw [Finset.sum_sigma]
          apply sum_congr rfl
          intro x _
          rw [Finset.sum_product, Finset.sum_mul]
          apply sum_congr rfl
          intro S _
          simp [Finset.sum_const, mul_comm]
      _ = ∑ y ∈ (IdN n).sigma (fun I => ((Q n).filter (fun p => p.1 ∣ I)).powerset),
            (-1 : ℂ)^y.2.card := by
          apply Finset.sum_bij
            (fun y _ => (⟨pr y.2.1 * y.2.2, y.2.1⟩ : Σ _ : Ideal (𝓞 K), Finset P))
          · rintro ⟨x, S, J⟩ hy
            simp only [mem_sigma, mem_product, mem_filter, mem_powerset, Finset.subset_iff, Nat.mem_divisorsAntidiagonal,
              mem_IdN] at hy ⊢
            refine ⟨?_, fun p hp => ⟨hy.2.1.1 hp, ?_⟩⟩
            · rw [map_mul, norm_pr, hy.2.1.2, hy.2.2, hy.1.1]
            · exact (Finset.dvd_prod_of_mem (fun q : P => q.1) hp).trans (dvd_mul_right _ _)
          · rintro ⟨x, S, J⟩ hy ⟨x', S', J'⟩ hy' e
            simp only [mem_sigma, mem_product, mem_filter, mem_powerset, Finset.subset_iff, Nat.mem_divisorsAntidiagonal,
              mem_IdN] at hy hy'
            simp only [Sigma.mk.injEq, heq_eq_eq] at e
            obtain ⟨e1, rfl⟩ := e
            have hJ : J = J' := mul_left_cancel₀ (pr_ne_bot S) e1
            subst hJ
            have hx : x = x' := Prod.ext (hy.2.1.2.symm.trans hy'.2.1.2) (hy.2.2.symm.trans hy'.2.2)
            subst hx
            rfl
          · rintro ⟨I, S⟩ hy
            simp only [mem_sigma, mem_filter, mem_powerset, Finset.subset_iff, mem_IdN] at hy
            have hd : pr S ∣ I := (pr_dvd_iff S I).mpr (fun p hp => (hy.2 hp).2)
            obtain ⟨J, hJ⟩ := hd
            refine ⟨⟨(N S, Ideal.absNorm J), S, J⟩, ?_, ?_⟩
            · simp only [mem_sigma, mem_product, mem_filter, mem_powerset, Finset.subset_iff,
                Nat.mem_divisorsAntidiagonal, mem_IdN]
              refine ⟨⟨?_, hn⟩, ⟨fun p hp => (hy.2 hp).1, trivial⟩, trivial⟩
              rw [← norm_pr, ← map_mul, ← hJ, hy.1]
            · simp [hJ]
          · intro y _
            rfl
      _ = ∑ I ∈ IdN n, if I = ⊤ then (1 : ℂ) else 0 := by
          rw [Finset.sum_sigma]
          apply sum_congr rfl
          intro I hI
          rw [mem_IdN] at hI
          have h := Finset.sum_powerset_neg_one_pow_card (x := (Q n).filter (fun p => p.1 ∣ I))
          have hc : (∑ S ∈ ((Q n).filter (fun p => p.1 ∣ I)).powerset, (-1 : ℂ)^S.card) =
              ((∑ S ∈ ((Q n).filter (fun p => p.1 ∣ I)).powerset, (-1 : ℤ)^S.card : ℤ) : ℂ) := by
            push_cast; rfl
          rw [hc, h]
          have he := filter_empty_iff n hn I hI
          by_cases hT : I = ⊤
          · rw [if_pos (he.mpr hT), if_pos hT]; simp
          · rw [if_neg (fun h' => hT (he.mp h')), if_neg hT]; simp
      _ = if n = 1 then 1 else 0 := by
          rw [Finset.sum_ite_eq']
          simp only [mem_IdN, Ideal.absNorm_top]
          by_cases h : n = 1
          · simp [h]
          · simp [h, Ne.symm h]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ← conv n hn.ne']
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, hx0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := fun e => hx0 (by rw [← hx1, e, zero_mul])
  have h2 : x.2 ≠ 0 := fun e => hx0 (by rw [← hx1, e, mul_zero])
  have hle : x.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) ⟨x.2, hx1.symm⟩
  show (if x.1 = 0 then 0 else a x.1) *
    (if x.2 = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = x.2} : ℂ)) = _
  rw [if_neg h1, if_neg h2, card_IdN]
  congr 1
  exact a_eq x.1 n h1 hle

open Finset Filter Asymptotics NumberField
open scoped Classical NumberField Topology

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-- Signed squarefree subsets of the prime ideals of residue degree one. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
    let a (n : ℕ) : ℂ :=
      ∑' S : {S : Finset P // (∏ p ∈ S, Ideal.absNorm p.1) = n ∧
        ∀ p ∈ S, (Ideal.absNorm p.1).Prime}, (-1 : ℂ)^S.1.card
    ∀ r : ℝ, 1/2 < r → r < 1 →
      (fun m : ℕ => ∑ k ∈ Icc 1 m, a k) =O[atTop] fun m : ℕ => (m : ℝ)^r

/-- Higher residue degree prime ideals have a summable reciprocal norm weight. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
    ∀ r : ℝ, 1/2 < r → Summable fun p : P =>
      if (Ideal.absNorm p.1).Prime then 0 else (Ideal.absNorm p.1 : ℝ)^(-r)

lemma sum_conv (a b : ArithmeticFunction ℂ) (m : ℕ) :
    (∑ k ∈ Icc 1 m, (a * b) k) =
      ∑ d ∈ Icc 1 m, b d * ∑ e ∈ Icc 1 (m / d), a e := by
  simp only [ArithmeticFunction.mul_apply, mul_sum]
  rw [sum_sigma' (Icc 1 m) Nat.divisorsAntidiagonal (fun _ p => a p.1 * b p.2),
    sum_sigma' (Icc 1 m) (fun d => Icc 1 (m / d)) (fun d e => b d * a e)]
  apply sum_bij (fun x _ => (⟨x.2.2, x.2.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨k, e, d⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨hm, rfl, hn⟩ := hx
    have he : 0 < e := by
      by_contra! h
      have : e = 0 := by omega
      simp [this] at hn
    have hd : 0 < d := by
      by_contra! h
      have : d = 0 := by omega
      simp [this] at hn
    exact ⟨⟨hd, (Nat.le_mul_of_pos_left d he).trans hm.2⟩, he,
      (Nat.le_div_iff_mul_le hd).mpr hm.2⟩
  · rintro ⟨k, e, d⟩ hx ⟨k', e', d'⟩ hy h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [← hx.2.1, ← hy.2.1]
  · rintro ⟨d, e⟩ hy
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hy ⊢
    have hp : 0 < e * d := Nat.mul_pos hy.2.1 hy.1.1
    exact ⟨⟨e * d, e, d⟩, ⟨⟨hp, (Nat.le_div_iff_mul_le hy.1.1).mp hy.2.2⟩, rfl, hp.ne'⟩, rfl⟩
  · intro x _
    exact mul_comm _ _

lemma convolution_bound (a b : ArithmeticFunction ℂ) (r : ℝ) (hr : 0 ≤ r)
    (ha : (fun m : ℕ => ∑ k ∈ Icc 1 m, a k) =O[atTop] fun m : ℕ => (m : ℝ)^r)
    (hb : Summable fun d : ℕ => ‖b d‖ * (d : ℝ)^(-r)) :
    (fun m : ℕ => ∑ k ∈ Icc 1 m, (a * b) k) =O[atTop] fun m : ℕ => (m : ℝ)^r := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let D := max |C| (∑ j ∈ range N, ‖∑ k ∈ Icc 1 j, a k‖)
  have hD : 0 ≤ D := (abs_nonneg C).trans (le_max_left _ _)
  have hglobal (m : ℕ) : ‖∑ k ∈ Icc 1 m, a k‖ ≤ D * (m : ℝ)^r := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, norm_zero]
      exact mul_nonneg hD (Real.rpow_nonneg (by positivity) r)
    by_cases h : N ≤ m
    · calc
        _ ≤ C * ‖(m : ℝ)^r‖ := hN _ h
        _ ≤ D * (m : ℝ)^r := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self C).trans (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    · have hm' : m ∈ range N := mem_range.mpr (Nat.lt_of_not_ge h)
      have hone : 1 ≤ (m : ℝ)^r :=
        Real.one_le_rpow (by exact_mod_cast hm) hr
      calc
        _ ≤ ∑ j ∈ range N, ‖∑ k ∈ Icc 1 j, a k‖ :=
          single_le_sum (fun _ _ => norm_nonneg _) hm'
        _ ≤ D := le_max_right _ _
        _ ≤ D * (m : ℝ)^r := le_mul_of_one_le_right hD hone
  refine isBigO_iff.mpr ⟨D * ∑' d : ℕ, ‖b d‖ * (d : ℝ)^(-r), Eventually.of_forall fun m => ?_⟩
  rw [sum_conv, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ ∑ d ∈ Icc 1 m, ‖b d * ∑ k ∈ Icc 1 (m / d), a k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 m, (D * (m : ℝ)^r) * (‖b d‖ * (d : ℝ)^(-r)) := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      have hdiv : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d := by
        apply (le_div_iff₀ hd').mpr
        exact_mod_cast Nat.div_mul_le_self m d
      have hpow := Real.rpow_le_rpow (show (0 : ℝ) ≤ ((m/d : ℕ) : ℝ) by positivity) hdiv hr
      rw [Real.div_rpow (by positivity) hd'.le, div_eq_mul_inv, ← Real.rpow_neg hd'.le] at hpow
      rw [norm_mul]
      calc
        _ ≤ ‖b d‖ * (D * ((m / d : ℕ) : ℝ)^r) :=
          mul_le_mul_of_nonneg_left (hglobal _) (norm_nonneg _)
        _ ≤ ‖b d‖ * (D * ((m : ℝ)^r * (d : ℝ)^(-r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hD) (norm_nonneg _)
        _ = _ := by ring
    _ = (D * (m : ℝ)^r) * ∑ d ∈ Icc 1 m, ‖b d‖ * (d : ℝ)^(-r) := by rw [mul_sum]
    _ ≤ (D * (m : ℝ)^r) * ∑' d : ℕ, ‖b d‖ * (d : ℝ)^(-r) :=
      mul_le_mul_of_nonneg_left
        (hb.sum_le_tsum _ (fun _ _ => by positivity))
        (mul_nonneg hD (Real.rpow_nonneg (by positivity) _))
    _ = _ := by ring

section EulerFactors

variable {ι : Type}

lemma delta_convolution (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (u v : ℂ) :
    let D : ℕ → ℂ → ArithmeticFunction ℂ := fun k c =>
      ⟨fun n => if n = k ∧ n ≠ 0 then c else 0, by simp⟩
    D q u * D t v = D (q * t) (u * v) := by
  intro D
  ext n
  rw [ArithmeticFunction.mul_apply]
  change (∑ p ∈ n.divisorsAntidiagonal, (if p.1 = q ∧ p.1 ≠ 0 then u else 0) *
    (if p.2 = t ∧ p.2 ≠ 0 then v else 0)) = if n = q * t ∧ n ≠ 0 then u * v else 0
  by_cases hn : n = q * t
  · subst n
    rw [if_pos ⟨rfl, (Nat.mul_pos hq ht).ne'⟩, sum_eq_single (q, t)]
    · simp [hq.ne', ht.ne']
    · rintro ⟨i, j⟩ _ hij
      by_cases hi : i = q
      · have hj : j ≠ t := by rintro rfl; exact hij (Prod.ext hi rfl)
        simp [hj]
      · simp [hi]
    · intro h
      exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hq ht).ne'⟩)).elim
  · rw [if_neg (fun h => hn h.1)]
    apply sum_eq_zero
    rintro ⟨i, j⟩ hp
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases hi : i = q
    · have hj : j ≠ t := by rintro rfl; exact hn (by simpa [hi] using hprod.symm)
      simp [hj]
    · simp [hi]

lemma one_eq_delta :
    (1 : ArithmeticFunction ℂ) = ⟨fun n => if n = 1 ∧ n ≠ 0 then 1 else 0, by simp⟩ := by
  ext n
  rw [ArithmeticFunction.one_apply]
  change (if n = 1 then (1 : ℂ) else 0) = if n = 1 ∧ n ≠ 0 then 1 else 0
  by_cases hn : n = 1 <;> simp [hn]

lemma prod_deltas (q : ι → ℕ) (hq : ∀ p, 0 < q p) (S : Finset ι) :
    let D : ℕ → ℂ → ArithmeticFunction ℂ := fun k c =>
      ⟨fun n => if n = k ∧ n ≠ 0 then c else 0, by simp⟩
    (∏ p ∈ S, D (q p) (-1)) = D (∏ p ∈ S, q p) ((-1) ^ S.card) := by
  intro D
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero]
    exact one_eq_delta
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp, pow_succ', ih]
    exact delta_convolution _ _ (hq p) (Finset.prod_pos fun p _ => hq p) _ _

lemma coeff_euler_product (q : ι → ℕ) (hq : ∀ p, 0 < q p) (Q : Finset ι)
    {n : ℕ} (hn : n ≠ 0) :
    let D : ℕ → ℂ → ArithmeticFunction ℂ := fun k c =>
      ⟨fun n => if n = k ∧ n ≠ 0 then c else 0, by simp⟩
    (∏ p ∈ Q, (1 + D (q p) (-1))) n =
      ∑ S ∈ Q.powerset.filter (fun S => ∏ p ∈ S, q p = n), (-1 : ℂ)^S.card := by
  intro D
  rw [prod_one_add]
  simp_rw [show ∀ S : Finset ι, (∏ p ∈ S, D (q p) (-1)) =
    D (∏ p ∈ S, q p) ((-1) ^ S.card) from prod_deltas q hq]
  have sum_apply (s : Finset (Finset ι)) (f : Finset ι → ArithmeticFunction ℂ) :
      (∑ S ∈ s, f S) n = ∑ S ∈ s, f S n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => simp only [sum_insert hx, ArithmeticFunction.add_apply, ih]
  rw [sum_apply, sum_filter]
  apply sum_congr rfl
  intro S _
  change (if n = (∏ p ∈ S, q p) ∧ n ≠ 0 then (-1 : ℂ)^S.card else 0) = _
  by_cases h : n = ∏ p ∈ S, q p
  · rw [if_pos ⟨h, hn⟩, if_pos h.symm]
  · rw [if_neg (fun e => h e.1), if_neg (Ne.symm h)]

lemma tsum_coeff (q : ι → ℕ) (Q : Finset ι) {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ m) (hQ : ∀ p, p ∈ Q ↔ q p ≤ m) (v : ι → Prop) :
    (∑' S : {S : Finset ι // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p}, (-1 : ℂ)^S.1.card) =
      ∑ S ∈ (Q.filter v).powerset.filter (fun S => ∏ p ∈ S, q p = n), (-1 : ℂ)^S.card := by
  have hSets : {S : Finset ι | (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p} =
      ↑((Q.filter v).powerset.filter (fun S => ∏ p ∈ S, q p = n)) := by
    ext S
    simp only [Set.mem_ofPred_eq, coe_filter, mem_powerset, Finset.subset_iff, mem_filter]
    constructor
    · rintro ⟨hprod, hv⟩
      refine ⟨fun p hp => ⟨(hQ p).mpr ?_, hv p hp⟩, hprod⟩
      have hdiv := dvd_prod_of_mem q hp
      rw [hprod] at hdiv
      exact (Nat.le_of_dvd hn hdiv).trans hnm
    · exact fun ⟨hS, hprod⟩ => ⟨hprod, fun p hp => (hS hp).2⟩
  rw [show (∑' S : {S : Finset ι // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p},
      (-1 : ℂ)^S.1.card) =
      ∑' S : {S : Finset ι | (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p}, (-1 : ℂ)^S.1.card from rfl,
    hSets, Finset.tsum_subtype' _ (fun S : Finset ι => (-1 : ℂ)^S.card)]

lemma split_squarefree_coeff (q : ι → ℕ) (hq : ∀ p, 0 < q p)
    (hfinite : ∀ m, {p | q p ≤ m}.Finite) (v : ι → Prop) :
    let A : (ι → Prop) → ArithmeticFunction ℂ := fun w =>
      ⟨fun n => if n = 0 then 0 else
        ∑' S : {S : Finset ι // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, w p}, (-1 : ℂ)^S.1.card,
        by simp⟩
    A (fun _ => True) = A v * A (fun p => ¬ v p) := by
  intro A
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let Q := (hfinite n).toFinset
  have hQ (p : ι) : p ∈ Q ↔ q p ≤ n := (hfinite n).mem_toFinset
  let D : ℕ → ℂ → ArithmeticFunction ℂ := fun k c =>
    ⟨fun n => if n = k ∧ n ≠ 0 then c else 0, by simp⟩
  let E (p : ι) : ArithmeticFunction ℂ := 1 + D (q p) (-1)
  have agrees (w : ι → Prop) {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
      A w k = (∏ p ∈ Q.filter w, E p) k := by
    rw [coeff_euler_product q hq _ hk.ne']
    change (if k = 0 then 0 else _) = _
    exact (if_neg hk.ne').trans (tsum_coeff q Q hk hkn hQ w)
  rw [agrees _ hn le_rfl, filter_true, ← prod_filter_mul_prod_filter_not Q v E]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hp
  obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hi : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    simp [this] at hprod
    omega
  have hj : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this] at hprod
    omega
  rw [agrees v hi (Nat.le_of_dvd hn ⟨j, hprod.symm⟩),
    agrees (fun p => ¬ v p) hj (Nat.le_of_dvd hn ⟨i, by simpa [mul_comm] using hprod.symm⟩)]
  congr 1
  apply congrArg (fun T : Finset ι => (∏ p ∈ T, E p) j)
  ext p
  simp only [mem_filter]

lemma summable_squarefree_coeff (q : ι → ℕ) (v : ι → Prop) (r : ℝ)
    (hs : Summable fun p : ι => if v p then (q p : ℝ)^(-r) else 0) :
    Summable fun n : ℕ =>
      ‖if n = 0 then 0 else
        ∑' S : {S : Finset ι // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p}, (-1 : ℂ)^S.1.card‖ *
        (n : ℝ)^(-r) := by
  let G := {S : Finset ι // ∀ p ∈ S, v p}
  let N (S : G) : ℕ := ∏ p ∈ S.1, q p
  let w (p : ι) : ℝ := if v p then (q p : ℝ)^(-r) else 0
  have hw (p : ι) : 0 ≤ w p := by by_cases h : v p <;> simp [w, h, Real.rpow_nonneg]
  have hG : Summable fun S : G => (N S : ℝ)^(-r) := by
    apply ((summable_finsetProd_of_summable_nonneg hw hs).subtype
      (fun S => ∀ p ∈ S, v p)).congr
    intro S
    change (∏ p ∈ S.1, w p) = (N S : ℝ)^(-r)
    rw [show (N S : ℝ) = ∏ p ∈ S.1, (q p : ℝ) by simp [N],
      ← Real.finsetProd_rpow S.1 (fun p => (q p : ℝ)) (fun _ _ => Nat.cast_nonneg _) (-r)]
    apply prod_congr rfl
    exact fun p hp => if_pos (S.2 p hp)
  let E := Equiv.sigmaFiberEquiv N
  have hE : Summable fun y : Σ n : ℕ, {S : G // N S = n} => (N (E y) : ℝ)^(-r) :=
    E.summable_iff.mpr hG
  have hfib := (summable_sigma_of_nonneg
    (fun y : Σ n : ℕ, {S : G // N S = n} => Real.rpow_nonneg (by positivity) (-r))).mp hE
  refine hfib.2.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)) ?_
  intro n
  let B := {S : Finset ι // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, v p}
  let e : B ≃ {S : G // N S = n} :=
    { toFun := fun S => ⟨⟨S.1, S.2.2⟩, S.2.1⟩
      invFun := fun S => ⟨S.1.1, S.2, S.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  by_cases hn : n = 0
  · rw [if_pos hn, norm_zero, zero_mul]
    exact tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  rw [if_neg hn]
  let F (S : B) : ℂ := (-1 : ℂ)^S.1.card * Complex.ofReal ((n : ℝ)^(-r))
  have hnF (S : B) : ‖F S‖ = (N (E ⟨n, e S⟩) : ℝ)^(-r) := by
    have he : N (E ⟨n, e S⟩) = n := S.2.1
    rw [he, show ‖F S‖ = ‖((-1 : ℂ)^S.1.card) * Complex.ofReal ((n : ℝ)^(-r))‖ from rfl,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hsF : Summable fun S : B => ‖F S‖ :=
    (e.summable_iff.mpr (hfib.1 n)).congr fun S => (hnF S).symm
  calc
    _ = ‖∑' S, F S‖ := by
      rw [show (∑' S : B, F S) =
        (∑' S : B, (-1 : ℂ)^S.1.card) * Complex.ofReal ((n : ℝ)^(-r)) from tsum_mul_right,
        norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    _ ≤ ∑' S, ‖F S‖ := norm_tsum_le_tsum_norm hsF
    _ = _ := by
      simp_rw [hnF]
      exact e.tsum_eq (fun S => (N (E ⟨n, S⟩) : ℝ)^(-r))

end EulerFactors

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hlow hhigh K _ _ P N a f z b r hr hrl
  let q (p : P) := Ideal.absNorm p.1
  let v (p : P) := (q p).Prime
  let A : (P → Prop) → ArithmeticFunction ℂ := fun w =>
    ⟨fun n => if n = 0 then 0 else
      ∑' S : {S : Finset P // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, w p}, (-1 : ℂ)^S.1.card,
      by simp⟩
  have hq (p : P) : 0 < q p :=
    Nat.pos_of_ne_zero (fun h => p.2.2 (Ideal.absNorm_eq_zero_iff.mp h))
  have hfinite (m : ℕ) : {p : P | q p ≤ m}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le m).preimage Subtype.val_injective.injOn
  have hident : f = A (fun _ => True) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    change (if n = 0 then 0 else a n) = (if n = 0 then 0 else
      ∑' S : {S : Finset P // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, True},
        (-1 : ℂ)^S.1.card)
    rw [if_neg hn.ne', if_neg hn.ne']
    let e : (N ⁻¹' {n}) ≃ {S : Finset P // (∏ p ∈ S, q p) = n ∧ ∀ p ∈ S, True} :=
      { toFun := fun S => ⟨S.1, S.2, fun _ _ => trivial⟩
        invFun := fun S => ⟨S.1, S.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun S => (-1 : ℂ)^S.1.card)
  have hfact : f = A v * A (fun p => ¬ v p) :=
    hident.trans (split_squarefree_coeff q hq hfinite v)
  have ha : (fun m : ℕ => ∑ k ∈ Icc 1 m, A v k) =O[atTop] fun m : ℕ => (m : ℝ)^r := by
    have heq (m : ℕ) :
        (∑ k ∈ Icc 1 m, A v k) =
          ∑ k ∈ Icc 1 m, ∑' S : {S : Finset P // (∏ p ∈ S, q p) = k ∧ ∀ p ∈ S, v p},
            (-1 : ℂ)^S.1.card := by
      apply sum_congr rfl
      intro k hk
      exact if_neg (Nat.ne_of_gt (mem_Icc.mp hk).1)
    simpa only [heq] using hlow K r hr hrl
  have hb : Summable fun n : ℕ => ‖A (fun p => ¬ v p) n‖ * (n : ℝ)^(-r) := by
    apply summable_squarefree_coeff q (fun p => ¬ v p) r
    refine (hhigh K r hr).congr fun p => ?_
    by_cases hp : (Ideal.absNorm p.1).Prime
    · rw [if_pos hp, if_neg (show ¬ ¬ v p from not_not_intro hp)]
    · rw [if_neg hp, if_pos (show ¬ v p from hp)]
  let S (m : ℕ) := ∑ k ∈ Icc 1 m, f k
  have hr0 : 0 ≤ r := by linarith
  have hS : S =O[atTop] fun m : ℕ => (m : ℝ)^r := by
    simpa only [S, hfact] using convolution_bound (A v) (A (fun p => ¬ v p)) r hr0 ha hb
  have hShort : S =O[atTop] fun m : ℕ => ((m^2 : ℕ) : ℝ)^r := by
    apply hS.trans
    apply isBigO_of_le
    intro m
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply Real.rpow_le_rpow (by positivity) _ hr0
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  have hSquare : (fun m : ℕ => S (m^2)) =O[atTop] fun m : ℕ => ((m^2 : ℕ) : ℝ)^r :=
    hS.comp_tendsto (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hAgree (m : ℕ) : (∑ k ∈ Icc 1 (m^2), b m k) = S m :=
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.cutoff_sum f (b m) m (fun _ => rfl)
  have hCutoff (m : ℕ) :
      (∑ k ∈ Icc 1 (m^2), (b m * b m * z) k) = S m + S m - S (m^2) := by
    have h : S (m^2) = S m + S m - ∑ k ∈ Icc 1 (m^2), (b m * b m * z) k := by
      calc
        _ = ∑ k ∈ Icc 1 (m^2), (b m k + b m k - (b m * b m * z) k) := by
          apply sum_congr rfl
          intro k hk
          exact OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.hyp_square f z (b m)
            (erhPrimeNorm_convolution_inverse K) m (fun _ => rfl) k (mem_Icc.mp hk).2
        _ = _ := by rw [sum_sub_distrib, sum_add_distrib, hAgree]
    linear_combination h
  simpa only [hCutoff, Pi.add_apply, Pi.sub_apply] using (hShort.add hShort).sub hSquare

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R2
