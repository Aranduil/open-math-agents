import OMAReductions.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/- P is the product of primes in [11,1200]. Only the checked divisibility
   properties below are needed. If q^2 divides N, removing gcd(N,P) will
   still leave a multiple of q. The exceptions all have a simple factor
   of z+1 which the multiplier d (either 1 or 3) cannot absorb. -/
private def P : ℕ := 1086424717992696948285033949759812830470328049100048083161088830910594359610231876757058158411913846730092906380013120048172791089095397987948649446127983284897468301456234517661675979232610597816958017523516756925381341635503169190208680851998193166931944198703468994778270820003409305919386326326859861179434077884218343368959648744795043375072071412889460944047121687078701693122655996745165312558438421109624901913739288411054656949854092241502866310932812829911218494548867877391318775646022897

private def singles : List ℕ := [2, 5, 7, 11, 89, 103, 127, 263, 331, 701, 1153]

private theorem singlesPrime : singles.all (fun r => decide r.Prime) = true := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem factors : ∀ i : Fin 1190,
    let q := i.val + 11
    Nat.Coprime q (Nat.factorial (if q ≤ 34 then 10 else 34)) →
      q ∣ P ∧ ¬ q ^ 2 ∣ P := by
  decide +kernel

private theorem squareTest : ∀ i : Fin 600,
    let z := i.val + 601
    let N := z ^ 2 + 1 - z
    Nat.Coprime (N / Nat.gcd N P) P ∨
      singles.any (fun r => decide (r ∣ z+1 ∧ ¬ r ^ 2 ∣ (z+1)*3)) = true := by
  decide +kernel

private theorem avoid {z d a b : ℕ} (hd : d = 1 ∨ d = 3)
    (he : (z+1)*d = a^2*b^3) (lo : 600 < z) (hi : z ≤ 1200) :
    let N := z ^ 2 + 1 - z
    Nat.Coprime (N / Nat.gcd N P) P := by
  have h := squareTest ⟨z - 601, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (show 601 ≤ z by omega)] at h
  refine h.resolve_right ?_
  intro bad
  obtain ⟨r, hr, test⟩ := List.any_eq_true.mp bad
  have hp := of_decide_eq_true (List.all_eq_true.mp singlesPrime r hr)
  obtain ⟨hdiv, hfail⟩ := of_decide_eq_true test
  have hprod : r ∣ a ^ 2 * b ^ 3 := he ▸ dvd_mul_of_dvd_left hdiv d
  have hsq : r ^ 2 ∣ (z+1)*d := by
    rw [he]
    rcases hp.dvd_mul.mp hprod with ha | hb
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow ha) 2) _
    · have hb2 := pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hb) 2
      exact dvd_mul_of_dvd_right (dvd_trans hb2 (pow_dvd_pow b (by decide : 2 ≤ 3))) _
  have hd3 : d ∣ 3 := by rcases hd with rfl | rfl <;> decide
  exact hfail (dvd_trans hsq (Nat.mul_dvd_mul_left _ hd3))

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z d a b M lo hi _ hd _ _ _ he hz _ s t ht hm _ _ large
  have md : M ≤ M * d ∧ M * d ≤ 3 * M := by
    rcases hd with rfl | rfl <;> omega
  let q := t.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : q ∣ t := Nat.minFac_dvd _
  have low : 11 ≤ q := by
    by_contra! h
    have up := Nat.pow_le_pow_left (show q ≤ 10 by omega) 5
    have down := Nat.pow_le_pow_left (show 601 ≤ z by omega) 2
    have := large q hp hq
    omega
  have dv : q ^ 2 ∣ M * d := by
    rw [hm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq 2) _) _
  have high : q ≤ 1200 := by
    have pos : 0 < M * d := by nlinarith
    have sm := Nat.le_of_dvd pos dv
    by_contra! h
    have bot := Nat.pow_le_pow_left (show 1201 ≤ q by omega) 2
    have top := Nat.pow_le_pow_left hi 2
    omega
  have result := factors ⟨q - 11, by omega⟩
  dsimp only at result
  rw [Nat.sub_add_cancel low] at result
  obtain ⟨hP, hn⟩ := result (hp.coprime_factorial_of_lt (by split <;> omega))
  have hc := avoid hd he lo hi
  dsimp only at hc
  rw [← hz, Nat.add_sub_cancel] at hc
  have cop := (Nat.Coprime.of_dvd_left hP hc.symm).pow_left 2
  have dg := Nat.gcd_dvd_left (M * d) P
  have key := cop.dvd_of_dvd_mul_right ((Nat.mul_div_cancel' dg).symm ▸ dv :
    q ^ 2 ∣ Nat.gcd (M * d) P * (M * d / Nat.gcd (M * d) P))
  exact (hn (dvd_trans key (Nat.gcd_dvd_right _ _))).elim
