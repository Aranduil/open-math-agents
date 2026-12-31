import OMAReductions.R_oeis_a377285_R1_H2_R1_H2_R1

namespace OMA.Proof_oeis_a377285_R1_H2_R1_H2_R1_H2

open Finset PowerSeries Filter OMA.S_oeis_a377285 OMA.R_oeis_a377285_R1
open scoped BigOperators PowerSeries.WithPiTopology

def E (j : ℕ) : ℤ :=
  let u := (24 * j + 1).sqrt
  if u ^ 2 = 24 * j + 1 then (if u % 12 = 1 ∨ u % 12 = 11 then (1 : ℤ) else -1) else 0

private def EqMod (N : ℕ) (f g : (ZMod 4)⟦X⟧) : Prop :=
  ∀ d ≤ N, coeff d f = coeff d g

private lemma eqMod_refl (N : ℕ) (f : (ZMod 4)⟦X⟧) : EqMod N f f := fun _ _ => rfl

private lemma eqMod_trans {N : ℕ} {f g h : (ZMod 4)⟦X⟧}
    (h1 : EqMod N f g) (h2 : EqMod N g h) : EqMod N f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

private lemma eqMod_mul {N : ℕ} {f₁ g₁ f₂ g₂ : (ZMod 4)⟦X⟧}
    (h1 : EqMod N f₁ g₁) (h2 : EqMod N f₂ g₂) : EqMod N (f₁ * f₂) (g₁ * g₂) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = d := by simpa using hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma eqMod_prod {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → (ZMod 4)⟦X⟧)
    (h : ∀ k ∈ s, EqMod N (f k) (g k)) : EqMod N (∏ k ∈ s, f k) (∏ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eqMod_refl N 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma four_eq_zero : (4 : (ZMod 4)⟦X⟧) = 0 := by
  ext n
  have h4 : (4 : ZMod 4) = 0 := by decide
  change coeff n ((C (4 : ZMod 4)) : (ZMod 4)⟦X⟧) = 0
  rw [h4, map_zero, map_zero]

private lemma prod_one_add_two_mul {ι : Type*} (s : Finset ι) (f : ι → (ZMod 4)⟦X⟧) :
    ∏ k ∈ s, (1 + 2 * f k) = 1 + 2 * ∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    calc (1 + 2 * f a) * (1 + 2 * ∑ k ∈ s, f k)
        = 1 + 2 * (f a + ∑ k ∈ s, f k) + 4 * (f a * ∑ k ∈ s, f k) := by ring
      _ = 1 + 2 * (f a + ∑ k ∈ s, f k) := by rw [four_eq_zero, zero_mul, add_zero]

private lemma coeff_prod_stable (c : ZMod 4) {F : (ZMod 4)⟦X⟧}
    (hF : HasProd (fun k : ℕ => (1 + C c * X ^ (k + 1) : (ZMod 4)⟦X⟧)) F)
    (N : ℕ) : EqMod N F (∏ k ∈ range N, (1 + C c * X ^ (k + 1))) := by
  intro d hd
  let partialP (m : ℕ) : (ZMod 4)⟦X⟧ := ∏ k ∈ range m, (1 + C c * X ^ (k + 1))
  have stable : ∀ m ≥ N, coeff d (partialP m) = coeff d (partialP N) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have step : partialP (m + 1) = partialP m + C c * (partialP m * X ^ (m + 1)) := by
        simp only [partialP, Finset.prod_range_succ]; ring
      rw [step, map_add, coeff_C_mul, coeff_mul_X_pow', if_neg (by omega), mul_zero, add_zero, ih]
  have limCoeff := (PowerSeries.WithPiTopology.continuous_coeff (R := ZMod 4) d).continuousAt.tendsto.comp
    hF.tendsto_prod_nat
  have ev : ∀ᶠ m : ℕ in atTop, coeff d (partialP m) = coeff d (partialP N) :=
    eventually_atTop.mpr ⟨N, stable⟩
  exact tendsto_nhds_unique limCoeff (tendsto_nhds_of_eventually_eq ev)

private lemma factor_eqMod (N k : ℕ) :
    EqMod N (1 + X ^ (k + 1))
      ((1 - X ^ (k + 1)) * (1 + 2 * ∑ m ∈ range N, (X : (ZMod 4)⟦X⟧) ^ ((k + 1) * (m + 1)))) := by
  let S : (ZMod 4)⟦X⟧ := ∑ m ∈ range N, X ^ ((k + 1) * (m + 1))
  have htel : (1 - X ^ (k + 1)) * S = X ^ (k + 1) - X ^ ((k + 1) * (N + 1)) := by
    have h1 : (1 - X ^ (k + 1)) * S =
        ∑ m ∈ range N, (X ^ ((k + 1) * (m + 1)) - X ^ ((k + 1) * (m + 2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_mul, one_mul, ← pow_add]
      congr 2; ring
    rw [h1]
    simpa [Nat.mul_one] using
      (Finset.sum_range_sub' (fun m => (X : (ZMod 4)⟦X⟧) ^ ((k + 1) * (m + 1))) N)
  have halg : (1 - X ^ (k + 1)) * (1 + 2 * S) =
      (1 + X ^ (k + 1)) - 2 * X ^ ((k + 1) * (N + 1)) := by
    calc (1 - X ^ (k + 1)) * (1 + 2 * S)
        = (1 - X ^ (k + 1)) + 2 * ((1 - X ^ (k + 1)) * S) := by ring
      _ = (1 - X ^ (k + 1)) + 2 * (X ^ (k + 1) - X ^ ((k + 1) * (N + 1))) := by rw [htel]
      _ = (1 + X ^ (k + 1)) - 2 * X ^ ((k + 1) * (N + 1)) := by ring
  intro d hd
  rw [halg, map_sub]
  have hbig : d < (k + 1) * (N + 1) := by nlinarith
  have hzero : coeff d ((2 : (ZMod 4)⟦X⟧) * X ^ ((k + 1) * (N + 1))) = 0 := by
    change coeff d (C (2 : ZMod 4) * X ^ ((k + 1) * (N + 1))) = 0
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hzero, sub_zero]

private lemma two_mul_card_divisors (d : ℕ) (hd : 1 ≤ d) :
    (2 : ZMod 4) * (d.divisors.card : ZMod 4) = if d.sqrt ^ 2 = d then 2 else 0 := by
  let s1 := d.divisors.filter fun a => a < d / a
  let s2 := d.divisors.filter fun a => d / a < a
  let s0 := d.divisors.filter fun a => a = d / a
  have hcard12 : s1.card = s2.card := by
    refine Finset.card_bij (fun a _ => d / a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨had, hlt⟩ := Finset.mem_filter.mp ha
      have hdvd := (Nat.mem_divisors.mp had).1
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩, ?_⟩
      rw [Nat.div_div_self hdvd (by omega)]
      exact hlt
    · intro a ha b hb hab
      have ha' := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
      have := congrArg (fun x => d / x) hab
      simpa [Nat.div_div_self ha' (by omega), Nat.div_div_self hb' (by omega)] using this
    · intro b hb
      obtain ⟨hbd, hlt⟩ := Finset.mem_filter.mp hb
      have hdvd := (Nat.mem_divisors.mp hbd).1
      refine ⟨d / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩, ?_⟩,
        Nat.div_div_self hdvd (by omega)⟩
      rw [Nat.div_div_self hdvd (by omega)]
      exact hlt
  have hpart : d.divisors.card = s1.card + s2.card + s0.card := by
    have h1 := (Finset.card_filter_add_card_filter_not (s := d.divisors) (p := fun a => a < d / a)).symm
    have h2 : (d.divisors.filter fun a => ¬a < d / a).card = s2.card + s0.card := by
      have hsplit := (Finset.card_filter_add_card_filter_not
        (s := d.divisors.filter fun a => ¬a < d / a) (p := fun a => d / a < a)).symm
      rw [hsplit]
      congr 1
      · congr 1; ext a; simp only [s2, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      · congr 1; ext a; simp only [s0, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
    change d.divisors.card = (d.divisors.filter fun a => a < d / a).card + s2.card + s0.card
    omega
  have h4 : (2 : ZMod 4) * ((2 * s1.card : ℕ) : ZMod 4) = 0 := by
    push_cast
    have : (2 : ZMod 4) * 2 = 0 := by decide
    calc (2 : ZMod 4) * (2 * (s1.card : ZMod 4))
        = (2 * 2) * (s1.card : ZMod 4) := by ring
      _ = 0 := by rw [this, zero_mul]
  have hs0 : ∀ a, a ∈ s0 ↔ a * a = d := by
    intro a
    simp only [s0, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨c, hc⟩, hne⟩, heq⟩
      have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hc; omega
      have : d / a = c := by rw [hc, Nat.mul_div_cancel_left c (by omega)]
      rw [this] at heq
      rw [← heq] at hc
      exact hc.symm
    · intro haa
      have ha0 : a ≠ 0 := by intro h0; subst h0; simp at haa; omega
      refine ⟨⟨⟨a, haa.symm⟩, by omega⟩, ?_⟩
      rw [← haa, Nat.mul_div_cancel_left a (by omega)]
  have hmul : (2 : ZMod 4) * (d.divisors.card : ZMod 4) = (2 : ZMod 4) * (s0.card : ZMod 4) := by
    rw [hpart, ← hcard12, show s1.card + s1.card = 2 * s1.card by omega, Nat.cast_add, mul_add, h4, zero_add]
  rw [hmul]
  split_ifs with hsq
  · have hsing : s0 = {d.sqrt} := by
      ext a
      rw [hs0, Finset.mem_singleton]
      constructor
      · intro haa
        have := congrArg Nat.sqrt haa
        simpa [Nat.sqrt_eq] using this
      · rintro rfl
        simpa [pow_two] using hsq
    rw [hsing, Finset.card_singleton, Nat.cast_one, mul_one]
  · have hemp : s0 = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false, hs0]
      intro haa
      have hsr : d.sqrt = a := by
        have := congrArg Nat.sqrt haa
        simpa [Nat.sqrt_eq] using this.symm
      rw [hsr, pow_two] at hsq
      exact hsq haa
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma coeff_double_sum (N d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    coeff d (∑ k ∈ range N, ∑ m ∈ range N, (X : (ZMod 4)⟦X⟧) ^ ((k + 1) * (m + 1))) =
      (d.divisors.card : ZMod 4) := by
  rw [map_sum]
  have inner (k : ℕ) :
      coeff d (∑ m ∈ range N, (X : (ZMod 4)⟦X⟧) ^ ((k + 1) * (m + 1))) =
        if k + 1 ∈ d.divisors then (1 : ZMod 4) else 0 := by
    rw [map_sum]
    simp only [coeff_X_pow]
    split_ifs with hdiv
    · obtain ⟨⟨c, hc⟩, hne⟩ := Nat.mem_divisors.mp hdiv
      have hc1 : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        subst this; simp at hc; omega
      have hcN : c ≤ N := by nlinarith
      rw [Finset.sum_eq_single (c - 1)]
      · rw [if_pos (by rw [Nat.sub_add_cancel hc1]; exact hc)]
      · intro m _ hm
        rw [if_neg]
        intro hmul
        have : m + 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by omega)
        omega
      · intro hnot
        exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg]
      intro hmul
      apply hdiv
      exact Nat.mem_divisors.mpr ⟨⟨m + 1, hmul⟩, by omega⟩
  simp_rw [inner]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun k _ => k + 1) ?_ ?_ ?_
  · intro k hk; exact (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ h; omega
  · intro a ha
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp ha).1) hdN
    exact ⟨a - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel ha1]⟩,
      Nat.sub_add_cancel ha1⟩

private lemma coeff_pentagonal_eq_E (j : ℕ) :
    coeff j (pentagonalSeries (ZMod 4)) = (E j : ZMod 4) := by
  by_cases hit : j ∈ Set.range pentagonal
  · obtain ⟨m, rfl⟩ := hit
    rw [coeff_pentagonalSeries_pentagonal]
    have hsq : (24 * pentagonal m + 1).sqrt ^ 2 = 24 * pentagonal m + 1 :=
      (square_test _).mpr ⟨m, rfl⟩
    have habs : (6 * m - 1).natAbs ^ 2 = 24 * pentagonal m + 1 := by
      have : ((6 * m - 1).natAbs : ℤ) ^ 2 = 24 * (pentagonal m : ℤ) + 1 := by
        rw [Int.natCast_natAbs, sq_abs, pentagonal_square]
      exact_mod_cast this
    have hu : (24 * pentagonal m + 1).sqrt = (6 * m - 1).natAbs := by
      rw [← habs, pow_two, Nat.sqrt_eq]
    unfold E
    rw [if_pos hsq]
    change ((Int.negOnePow m : ℤ) : ZMod 4) = _
    congr 1
    rcases Int.even_or_odd' m with ⟨t, rfl | rfl⟩
    · have hpow : Int.negOnePow (2 * t) = 1 := by
        rw [Int.negOnePow_def, zpow_mul]
        simp
      have hmod : (24 * pentagonal (2 * t) + 1).sqrt % 12 = 1 ∨
          (24 * pentagonal (2 * t) + 1).sqrt % 12 = 11 := by
        rw [hu]
        by_cases ht : 0 < t
        · right; omega
        · left; omega
      rw [hpow, if_pos hmod]; rfl
    · have hpow : Int.negOnePow (2 * t + 1) = -1 := by
        rw [Int.negOnePow_def, zpow_add, zpow_mul]
        simp
      have hmod : ¬((24 * pentagonal (2 * t + 1) + 1).sqrt % 12 = 1 ∨
          (24 * pentagonal (2 * t + 1) + 1).sqrt % 12 = 11) := by
        rw [hu]
        omega
      rw [hpow, if_neg hmod]; rfl
  · rw [coeff_pentagonalSeries_eq_zero _ hit]
    unfold E
    rw [if_neg (fun h => hit ((square_test j).mp h)), Int.cast_zero]

theorem solution_aux (N : ℕ) :
    ((q N : ℤ) : ZMod 4) = ((E N + 2 * ∑ h ∈ Icc 1 N.sqrt, E (N - h ^ 2) : ℤ) : ZMod 4) := by
  let Q : (ZMod 4)⟦X⟧ := mk fun j => (q j : ZMod 4)
  let P : (ZMod 4)⟦X⟧ := pentagonalSeries (ZMod 4)
  let T : (ZMod 4)⟦X⟧ := mk fun d => if d = 0 then 1 else if d.sqrt ^ 2 = d then 2 else 0
  let S (k : ℕ) : (ZMod 4)⟦X⟧ := ∑ m ∈ range N, X ^ ((k + 1) * (m + 1))
  have hQ : EqMod N Q (∏ k ∈ range N, (1 + X ^ (k + 1))) := by
    have hp := distinct_product (ZMod 4)
    have h1 : ∀ k : ℕ, (1 + C (1 : ZMod 4) * X ^ (k + 1) : (ZMod 4)⟦X⟧) = 1 + X ^ (k + 1) := by
      intro k; simp
    simpa only [h1] using coeff_prod_stable 1 (by simpa only [h1] using hp) N
  have hP : EqMod N P (∏ k ∈ range N, (1 - X ^ (k + 1))) := by
    have hp := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 4)
    have h1 : ∀ k : ℕ, (1 + C (-1 : ZMod 4) * X ^ (k + 1) : (ZMod 4)⟦X⟧) = 1 - X ^ (k + 1) := by
      intro k; simp [sub_eq_add_neg]
    simpa only [h1] using coeff_prod_stable (-1) (by simpa only [h1] using hp) N
  have hprod : EqMod N (∏ k ∈ range N, (1 + X ^ (k + 1)))
      ((∏ k ∈ range N, (1 - X ^ (k + 1))) * (∏ k ∈ range N, (1 + 2 * S k))) := by
    rw [← Finset.prod_mul_distrib]
    exact eqMod_prod (range N) _ _ fun k _ => factor_eqMod N k
  have hT : EqMod N (∏ k ∈ range N, (1 + 2 * S k)) T := by
    rw [prod_one_add_two_mul]
    intro d hd
    simp only [T, coeff_mk, map_add, coeff_one]
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : coeff 0 (∑ k ∈ range N, S k) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [coeff_X_pow, if_neg (by nlinarith)]
      change 1 + coeff 0 (C (2 : ZMod 4) * ∑ k ∈ range N, S k) = 1
      rw [coeff_C_mul, h0, mul_zero, add_zero]
    · rw [if_neg hd0, if_neg hd0, zero_add]
      change coeff d (C (2 : ZMod 4) * ∑ k ∈ range N, S k) = _
      rw [coeff_C_mul, coeff_double_sum N d (by omega) hd, two_mul_card_divisors d (by omega)]
  have hP' : EqMod N (∏ k ∈ range N, (1 - X ^ (k + 1))) P := fun d hd => (hP d hd).symm
  have hmain : EqMod N Q (P * T) :=
    eqMod_trans hQ (eqMod_trans hprod (eqMod_mul hP' hT))
  have hN := hmain N le_rfl
  have hQN : coeff N Q = ((q N : ℤ) : ZMod 4) := by simp [Q]
  rw [hQN] at hN
  rw [hN, mul_comm P T, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a T * coeff b P)]
  rw [Finset.sum_range_succ']
  have h0 : coeff 0 T * coeff (N - 0) P = (E N : ZMod 4) := by
    simp [P, T, coeff_pentagonal_eq_E]
  rw [h0, add_comm]
  push_cast
  congr 1
  rw [Finset.mul_sum]
  have hsum : ∑ k ∈ range N, coeff (k + 1) T * coeff (N - (k + 1)) P =
      ∑ d ∈ (Icc 1 N).filter (fun d => d.sqrt ^ 2 = d), (2 : ZMod 4) * (E (N - d) : ZMod 4) := by
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro d hd
      have hd' := Finset.mem_Icc.mp hd
      exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp only [P, T, coeff_mk, coeff_pentagonal_eq_E, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs <;> ring
  rw [hsum]
  refine Finset.sum_bij (fun d _ => d.sqrt) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hdI, hsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    refine Finset.mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt hdN⟩
    by_contra h0
    have : d.sqrt = 0 := by omega
    rw [this] at hsq; norm_num at hsq; omega
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    rw [← h1, ← h2, heq]
  · intro h hh
    obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp hh
    have hsqle : h ^ 2 ≤ N := by
      have := Nat.mul_le_mul hle hle
      have h2 := Nat.sqrt_le N
      nlinarith
    have hsq1 : 1 ≤ h ^ 2 := by nlinarith
    have hsqrt : (h ^ 2).sqrt = h := by rw [pow_two, Nat.sqrt_eq]
    refine ⟨h ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsq1, hsqle⟩, by rw [hsqrt]⟩, hsqrt⟩
  · intro d hd
    have hsq := (Finset.mem_filter.mp hd).2
    rw [hsq]

end OMA.Proof_oeis_a377285_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a377285_R1_H2_R1_H2_R1.H2 := by
  intro j
  have h := OMA.Proof_oeis_a377285_R1_H2_R1_H2_R1_H2.solution_aux j
  have hsub : (((OMA.S_oeis_a377285.q j : ℤ) -
      (OMA.Proof_oeis_a377285_R1_H2_R1_H2_R1_H2.E j +
        2 * ∑ h ∈ Finset.Icc 1 j.sqrt, OMA.Proof_oeis_a377285_R1_H2_R1_H2_R1_H2.E (j - h ^ 2)) : ℤ) : ZMod 4) = 0 := by
    rw [Int.cast_sub, h, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hsub
