import OMAReductions.R_mo_474015_R1_H2_R1

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/474015
-- Exceptional-pair estimate for the reduction by @qtyan0721 (#407522).

open Real Filter

private lemma norm_bound {P H : ℕ} {u v : ℤ}
    (h : H^3 ≤ 2*P) (hu : |u| ≤ (H : ℤ)) (hv : |v| ≤ (H : ℤ)) :
    (u^3 - 2*v^3).natAbs ≤ 6 * P := by
  have hn : (H:ℤ)^3 ≤ 2*P := by exact_mod_cast h
  have he : |u^3 - 2*v^3| ≤ 6*(P:ℤ) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_pow, abs_pow, abs_of_pos (by decide : (0:ℤ)<2)]
    linarith [pow_le_pow_left₀ (abs_nonneg u) hu 3, pow_le_pow_left₀ (abs_nonneg v) hv 3]
  have hab := abs_le.mp he
  omega

/-- Above P, a nonzero norm of size at most 6P can serve only one prime. -/
private lemma count_box (P H : ℕ) (hp : 6 ≤ P) (h : H^3 ≤ 2*P)
    (S : Set ℕ) (w : ∀ p ∈ S, P < p ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3) :
    S.ncard ≤ (2*H+1)^2 := by
  classical
  have wit (p : ℕ) (hp' : p ∈ S) := (w p hp').2.2
  choose! a b ha hb hn hd using wit
  let T := Set.Icc (-(H:ℤ)) (H:ℤ)
  have sub (p : ℕ) (hps : p ∈ S) : (a p,b p) ∈ T ×ˢ T :=
    ⟨abs_le.mp (ha p hps),abs_le.mp (hb p hps)⟩
  have inj : Set.InjOn (fun p => (a p,b p)) S := by
    intro p hps q hqs he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    by_contra ne
    have hc := (Nat.coprime_primes (w p hps).2.1 (w q hqs).2.1).mpr ne
    have hq := hd q hqs
    rw [← e₁, ← e₂] at hq
    have div := hc.mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp (hd p hps)) (Int.natCast_dvd.mp hq)
    have le := (Nat.le_of_dvd (Int.natAbs_pos.mpr (hn p hps)) div).trans
      (norm_bound h (ha p hps) (hb p hps))
    have gt := Nat.mul_lt_mul_of_lt_of_lt (w p hps).1 (w q hqs).1
    nlinarith
  have bound := Set.ncard_le_ncard_of_injOn (fun p => (a p,b p)) sub inj
  have card : T.ncard = 2 * H + 1 := by
    unfold T
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  simpa [Set.ncard_prod, card, sq] using bound

theorem OMA.solution : OMA.R_mo_474015_R1_H2_R1.H1 := by
  have hs := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).bound
    (show (0:ℝ) < 1/12800 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs)
  refine ⟨max 6 N, ?_⟩
  intro P H hp hh
  have h1 : 1 < (P:ℝ) := by exact_mod_cast (show 1 < P by omega)
  have h0 : 0 < (P:ℝ) := by linarith
  let X := (P:ℝ) ^ (1/3:ℝ)
  have cube : X^3 = (P:ℝ) := by
    unfold X
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  have hx : 1 ≤ X := Real.one_le_rpow h1.le (by norm_num)
  have le : (H:ℝ) ≤ 2*X := by
    have h3 : (H:ℝ)^3 ≤ 2*P := by exact_mod_cast hh
    by_contra! u
    have gt := pow_lt_pow_left₀ u (by linarith) (by decide : (3:ℕ) ≠ 0)
    nlinarith
  have hl : Real.log P ≤ 1/12800 * X := by
    have e : ‖Real.log P‖ ≤ 1/12800 * ‖X‖ := hN P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos h1),
      abs_of_pos (show 0 < X by linarith)] at e
  refine le_trans (b := ((2 * (H:ℝ) + 1)^2) * Real.log P) ?_ ?_
  · refine mul_le_mul_of_nonneg_right ?_ (Real.log_pos h1).le
    norm_cast
    exact count_box P H (by omega) hh _ (fun p z => ⟨z.1,z.2.2⟩)
  · calc
      _ ≤ (5*X)^2 * (1/12800 * X) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          hl (Real.log_pos h1).le (sq_nonneg _)
      _ = (P:ℝ)/512 := by linear_combination cube / 512
