import OMAStatements.S_mo_240253_c2

open scoped BigOperators
open OMA.S_mo_240253_c2

private theorem inverse_coeff (d : ℕ) (hd : 0 < d) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ d : PowerSeries ℚ)⁻¹) =
      if d ∣ n then 1 else 0 := by
  let f : PowerSeries ℚ := PowerSeries.mk fun k => if d ∣ k then 1 else 0
  have hf : (1 - PowerSeries.X ^ d) * f = 1 := by
    ext k
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    simp only [f, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h : d ≤ k
    · have he : d ∣ k - d ↔ d ∣ k := by
        constructor
        · intro hh
          have := Nat.dvd_add hh (dvd_refl d)
          rwa [Nat.sub_add_cancel h] at this
        · intro hh
          exact Nat.dvd_sub hh (dvd_refl d)
      simp [h, he, Nat.ne_of_gt (lt_of_lt_of_le hd h)]
    · have hk : k < d := Nat.lt_of_not_ge h
      by_cases h0 : k = 0
      · simp [h0, h, Nat.ne_of_gt hd]
      · have hn : ¬ d ∣ k := fun hh => (not_le_of_gt hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hh)
        simp [h, h0, hn]
  have he : (1 - PowerSeries.X ^ d : PowerSeries ℚ)⁻¹ = f := by
    have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ d : PowerSeries ℚ) ≠ 0 := by
      simp [Nat.ne_of_gt hd]
    calc
      _ = (1 - PowerSeries.X ^ d : PowerSeries ℚ)⁻¹ * ((1 - PowerSeries.X ^ d) * f) := by rw [hf, mul_one]
      _ = f := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hc, one_mul]
  simp [he, f]

private theorem product_dvd (T : Finset ℕ) (h : (T : Set ℕ).Pairwise Nat.Coprime)
    {n : ℕ} (hn : ∀ p ∈ T, p ∣ n) : (∏ p ∈ T, p) ∣ n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp]
    apply (Nat.coprime_prod_right_iff.mpr fun q hq =>
      h (Finset.mem_insert_self p T) (Finset.mem_insert_of_mem hq) (by aesop)).mul_dvd_of_dvd_of_dvd
    · exact hn p (Finset.mem_insert_self p T)
    · exact ih (h.mono fun q hq => Finset.mem_insert_of_mem hq)
        (fun q hq => hn q (Finset.mem_insert_of_mem hq))

private theorem ie (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    (PowerSeries.mk fun t : ℕ => if ∃ p ∈ S, p ∣ t then (1 : ℚ) else 0) =
      ∑ T ∈ S.powerset.erase ∅,
        ((-1 : ℚ) ^ (T.card + 1)) • (1 - PowerSeries.X ^ (∏ p ∈ T, p) : PowerSeries ℚ)⁻¹ := by
  classical
  ext n
  let w : ℕ → ℚ := fun p => if p ∣ n then 1 else 0
  have hw (T : Finset ℕ) (hT : T ⊆ S) :
      (if (∏ p ∈ T, p) ∣ n then (1 : ℚ) else 0) = ∏ p ∈ T, w p := by
    have hh : (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
      constructor
      · intro h p hp
        exact (Finset.dvd_prod_of_mem _ hp).trans h
      · exact product_dvd T (hcop.mono hT)
    by_cases h : ∀ p ∈ T, p ∣ n
    · rw [if_pos (hh.mpr h)]
      exact (Finset.prod_eq_one fun p hp => if_pos (h p hp)).symm
    · rw [if_neg (hh.not.mpr h)]
      push_neg at h
      obtain ⟨p, hp, hn⟩ := h
      exact (Finset.prod_eq_zero hp (if_neg hn)).symm
  have hprod : (∏ p ∈ S, (1 - w p)) =
      ∑ T ∈ S.powerset, (-1 : ℚ) ^ T.card * ∏ p ∈ T, w p := by
    rw [Finset.prod_sub]
    simp [mul_comm]
  have hhead : (if ∃ p ∈ S, p ∣ n then (1 : ℚ) else 0) =
      1 - ∏ p ∈ S, (1 - w p) := by
    split_ifs with h
    · obtain ⟨p, hp, hn⟩ := h
      rw [Finset.prod_eq_zero hp (by simp [w, hn]), sub_zero]
    · have he : ∀ p ∈ S, 1 - w p = 1 := by
        intro p hp
        simp [w, show ¬ p ∣ n from fun hn => h ⟨p, hp, hn⟩]
      rw [Finset.prod_eq_one he, sub_self]
  rw [PowerSeries.coeff_mk, hhead, hprod]
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset S)]
  have he (x : ℚ) : 1 - (x + 1) = -x := by ring
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, he]
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  rw [map_smul, inverse_coeff _ (Finset.prod_pos fun p hp => by have := hS p (hsub hp); omega),
    hw T hsub, pow_succ]
  simp

open Polynomial

private theorem crt (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    let N : ℕ := ∏ p ∈ S, p
    let q : ℚ[X] := ∏ p ∈ S, ∑ r ∈ Finset.Ico 1 p, X ^ (r * (N / p))
    (PowerSeries.mk fun t : ℕ => if ∃ p ∈ S, p ∣ t then (1 : ℚ) else 0) =
      (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ -
        ((q %ₘ (X ^ N - 1) : ℚ[X]) : PowerSeries ℚ) *
          (1 - PowerSeries.X ^ N : PowerSeries ℚ)⁻¹ := by
  classical
  intro N q
  have hN : 0 < N := Finset.prod_pos fun p hp => by have := hS p hp; omega
  let A := (p : S) → Fin p.val
  let E (a : A) := ∑ p : S, (a p).val * (N / p.val)
  let e (a : A) : Fin N := ⟨E a % N, Nat.mod_lt _ hN⟩
  have hd (p : S) : p.val ∣ N := Finset.dvd_prod_of_mem id p.property
  have hp (p : S) : 0 < p.val := by have := hS p p.property; omega
  have hdiv (p : S) : N / p.val = ∏ j ∈ S.erase p.val, j :=
    Nat.div_eq_of_eq_mul_right (hp p) (by simpa [mul_comm] using
      (Finset.prod_erase_mul S id p.property).symm)
  have hc (p : S) : Nat.Coprime p.val (N / p.val) := by
    rw [hdiv, Nat.coprime_prod_right_iff]
    exact fun j hj => hcop p.property (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hm (a : A) (p : S) :
      (e a).val ≡ (a p).val * (N / p.val) [MOD p.val] := by
    refine ((Nat.mod_modEq (E a) N).of_dvd (hd p)).trans ?_
    change (∑ j : S, (a j).val * (N / j.val)) ≡ _ [MOD p.val]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    have hsum : p.val ∣ ∑ j ∈ (Finset.univ : Finset S).erase p, (a j).val * (N / j.val) := by
      apply Finset.dvd_sum
      intro j hj
      apply dvd_mul_of_dvd_right
      rw [hdiv j]
      exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr
        ⟨fun h => Finset.ne_of_mem_erase hj (Subtype.ext h.symm), p.property⟩)
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hsum).add_right ((a p).val * (N / p.val))
  have hb : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).mpr
    refine ⟨?_, ?_⟩
    · intro a b hab
      funext p
      apply Fin.ext
      have hh := (hm a p).symm.trans (hab ▸ hm b p)
      have he := hh.cancel_right_of_coprime (hc p)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (a p).isLt, Nat.mod_eq_of_lt (b p).isLt] using he
    · simpa [A, Fintype.card_pi, N] using (Finset.prod_attach S id)
  let c (t : ℕ) : ℚ := if ∃ p ∈ S, p ∣ t then 0 else 1
  have hn (a : A) : (∀ p : S, 1 ≤ (a p).val) ↔ ¬ ∃ p ∈ S, p ∣ (e a).val := by
    have h (p : S) : p.val ∣ (e a).val ↔ (a p).val = 0 := by
      rw [← Nat.modEq_zero_iff_dvd]
      have hh : ((e a).val ≡ 0 [MOD p.val]) ↔ ((a p).val * (N / p.val) ≡ 0 [MOD p.val]) :=
        (hm a p).congr_left
      rw [hh, Nat.modEq_zero_iff_dvd, (hc p).dvd_mul_right,
        Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (a p).isLt]
    constructor
    · rintro ha ⟨p, hmem, hpd⟩
      exact (Nat.ne_of_gt (ha ⟨p, hmem⟩)) ((h ⟨p, hmem⟩).mp hpd)
    · intro ha p
      exact Nat.pos_of_ne_zero fun hz => ha ⟨p.val, p.property, (h p).mpr hz⟩
  let r : ℚ[X] := ∑ i : Fin N, C (c i.val) * X ^ i.val
  have hq : q = ∑ a : A, C (c (e a).val) * X ^ E a := by
    dsimp [q]
    rw [← Finset.prod_attach]
    change (∏ p : S, ∑ j ∈ Finset.Ico 1 p.val, X ^ (j * (N / p.val))) = _
    calc
      _ = ∏ p : S, ∑ j : Fin p.val, if 1 ≤ j.val then (X : ℚ[X]) ^ (j.val * (N / p.val)) else 0 := by
        apply Finset.prod_congr rfl
        intro p _
        have he : Finset.Ico 1 p.val = (Finset.range p.val).filter (1 ≤ ·) := by
          ext j
          simp [and_comm]
        rw [he, Finset.sum_filter, Finset.sum_fin_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.mem_range.mp hj]
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Fintype.prod_ite_zero, Finset.prod_pow_eq_pow_sum]
        by_cases ha : ∃ p ∈ S, p ∣ (e a).val
        · rw [if_neg ((hn a).not.mpr (not_not_intro ha))]
          simp [c, ha]
        · rw [if_pos ((hn a).mpr ha)]
          simp [c, ha, E]
  let D : ℚ[X] := X ^ N - 1
  have hr : q %ₘ D = r := by
    have hdvd : D ∣ q - r := by
      rw [hq, show r = ∑ a : A, C (c (e a).val) * X ^ (e a).val from
        (Fintype.sum_bijective e hb _ _ fun _ => rfl).symm, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro a _
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      have he : E a = (e a).val + N * (E a / N) := (Nat.mod_add_div _ _).symm
      nth_rw 1 [he]
      rw [pow_add, ← mul_sub_one]
      apply dvd_mul_of_dvd_right
      simpa [D, pow_mul] using sub_dvd_pow_sub_pow ((X : ℚ[X]) ^ N) 1 (E a / N)
    obtain ⟨v, hv⟩ := hdvd
    refine (Polynomial.div_modByMonic_unique v r (Polynomial.leadingCoeff_X_pow_sub_one hN) ⟨?_, ?_⟩).2
    · linear_combination -hv
    · have hdeg : D.degree = (N : WithBot ℕ) := by
        simpa only [D, map_one] using Polynomial.degree_X_pow_sub_C hN (1 : ℚ)
      rw [hdeg]
      exact Polynomial.degree_sum_fin_lt fun i : Fin N => c i.val
  have hcoeff (n : ℕ) :
      PowerSeries.coeff n ((r : PowerSeries ℚ) * (1 - PowerSeries.X ^ N)⁻¹) = c n := by
    let i : Fin N := ⟨n % N, Nat.mod_lt _ hN⟩
    have hi (j : Fin N) :
        (j.val ≤ n ∧ N ∣ n - j.val) ↔ j = i := by
      constructor
      · rintro ⟨hj, hdj⟩
        exact Fin.ext (by simpa [i, Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using
          (Nat.modEq_iff_dvd' hj).mpr hdj)
      · rintro rfl
        exact ⟨Nat.mod_le _ _, (Nat.modEq_iff_dvd' (Nat.mod_le n N)).mp (Nat.mod_modEq n N)⟩
    change PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom r * _) = _
    simp only [r, map_sum, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, Finset.sum_mul, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', inverse_coeff N hN]
    simp only [mul_ite, mul_one, mul_zero, ← ite_and, hi, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hm' (p : ℕ) (hp' : p ∈ S) : p ∣ i.val ↔ p ∣ n := by
      have hh := (Nat.mod_modEq n N).of_dvd (hd ⟨p, hp'⟩)
      exact Nat.modEq_zero_iff_dvd.symm.trans (hh.congr_left.trans Nat.modEq_zero_iff_dvd)
    unfold c
    congr 1
    exact propext (exists_congr fun p => and_congr_right (hm' p))
  rw [hr]
  ext n
  rw [map_sub, PowerSeries.coeff_mk, hcoeff]
  rw [← pow_one (PowerSeries.X : PowerSeries ℚ), inverse_coeff 1 (by decide)]
  simp only [one_dvd, if_true, c]
  split <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_240253_c2.main := by
  intro S hS hcop
  exact ⟨crt S hS hcop, ie S hS hcop⟩
