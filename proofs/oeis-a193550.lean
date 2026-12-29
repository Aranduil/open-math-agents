import OMAStatements.S_oeis_a193550

-- Source: https://oeis.org/A193550
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/41768

namespace OMA.S_oeis_a193550

open PowerSeries BigOperators

/-! ### Part 1: Formal Inverses and Catalan Series in `ℤ[[X]]` and `ℚ[[X]]` -/

private lemma coeff_zero_invOne (f : PowerSeries ℚ) : coeff 0 (invOne f) = 1 := by
  simp [invOne, invOneCoeffs]

private lemma mul_invOne (f : PowerSeries ℚ) (hf0 : coeff 0 f = 1) :
    f * invOne f = 1 := by
  apply ext; intro n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b (invOne f))]
  cases n with
  | zero => simp [hf0, coeff_zero_invOne]
  | succ n =>
      rw [if_neg (by omega), Finset.sum_range_succ', Nat.sub_zero, hf0, one_mul]
      simp only [invOne, coeff_mk, invOneCoeffs]
      rw [Fin.sum_univ_eq_sum_range (fun k => coeff (k + 1) f * invOneCoeffs f (n - k))]
      simp only [Nat.succ_sub_succ]
      ring

private noncomputable def invOneInt (f : PowerSeries ℤ) := Ring.inverse f

private lemma mul_invOneInt (f : PowerSeries ℤ) (hf0 : coeff 0 f = 1) :
    f * invOneInt f = 1 := by
  apply Ring.mul_inverse_cancel
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, hf0]
  exact isUnit_one

private noncomputable def catSeries : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

private lemma catSeries_eq : catSeries = 1 + PowerSeries.X * catSeries ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa only [catSeries, map_add, map_one, map_mul, map_pow, map_X, add_comm, mul_comm] using h.symm

private lemma catSeries_sq_inv :
    (1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2 * catSeries ^ 2) * catSeries ^ 2 = 1 := by
  rw [map_ofNat]
  linear_combination (catSeries + PowerSeries.X * catSeries ^ 2 + 1) * catSeries_eq

/-- The square root of 1+4XH is 1+2XH C(-XH).
Only substitution at a series with vanishing constant term is used. -/
private lemma integralSquare (H : PowerSeries ℤ) :
    ∃ R : PowerSeries ℤ, R ^ 2 = 1 + PowerSeries.C 4 * PowerSeries.X * H ∧ coeff 0 R = 1 := by
  let u := PowerSeries.X * H
  have h : HasSubst (-u) := HasSubst.of_constantCoeff_zero' (by simp [u])
  let F : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom h
  have eq : F catSeries = 1 + -u * F catSeries ^ 2 := by
    have t := congrArg F catSeries_eq
    rwa [map_add,map_one,map_mul,map_pow,show F PowerSeries.X = -u from substAlgHom_X h] at t
  refine ⟨1 + 2 * u * F catSeries, ?_, ?_⟩
  · rw [map_ofNat, mul_assoc (4 : PowerSeries ℤ)]
    change _ = 1 + 4 * u
    linear_combination (4*u) * eq
  · simp [coeff_zero_eq_constantCoeff, u]

/-! ### Part 2: Bottom-Up `mod 4` Induction for `cfTail` -/

private lemma coeff_zero_cfTail (d k : ℕ) : coeff 0 (cfTail d k) = 1 := by
  cases d with
  | zero => simp [cfTail]
  | succ d =>
      simp only [cfTail]
      rw [coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul, map_mul,
          constantCoeff_X, mul_zero, zero_mul, sub_zero, one_mul,
          ← coeff_zero_eq_constantCoeff, coeff_zero_invOne]

private lemma coeff_cfTail_step {w : ℚ} {N₁ N₂ : PowerSeries ℚ} {m : ℕ}
    (hN_agree : ∀ r ≤ m, coeff r N₁ = coeff r N₂) :
    coeff (m + 1) ((1 - PowerSeries.C w * PowerSeries.X * N₁) *
        invOne (1 - PowerSeries.C w * PowerSeries.X * (1 + N₁))) =
      coeff (m + 1) ((1 - PowerSeries.C w * PowerSeries.X * N₂) *
        invOne (1 - PowerSeries.C w * PowerSeries.X * (1 + N₂))) := by
  let z := PowerSeries.C w * PowerSeries.X
  let D (N) := 1 - z * (1+N)
  let I (N) := invOne (D N)
  have inv (N) : D N * I N = 1 := mul_invOne _ (by simp [D,z,coeff_zero_eq_constantCoeff])
  have one (N) : (1-z*N)*I N = 1+z*I N := by
    have h := inv N
    dsimp only [D] at h
    linear_combination h
  have formula : (1-z*N₁)*I N₁ - (1-z*N₂)*I N₂ =
      z^2*(N₁-N₂)*I N₁*I N₂ := by
    rw [one,one]
    have h₁ := inv N₁
    have h₂ := inv N₂
    dsimp only [D] at h₁ h₂
    linear_combination z * I N₂ * h₁ - z * I N₁ * h₂
  have dv : PowerSeries.X ^ (m+1) ∣ N₁-N₂ :=
    X_pow_dvd_iff.mpr fun i hi => by rw [map_sub,hN_agree i (by omega),sub_self]
  obtain ⟨B,hB⟩ := dv
  rw [← sub_eq_zero, ← map_sub]
  refine (X_pow_dvd_iff (n := m+3)).mp ?_ (m+1) (by omega)
  rw [formula, hB]
  refine ⟨PowerSeries.C w ^ 2 * B * I N₁ * I N₂, ?_⟩
  unfold z
  ring

/-- Key congruence: `cfTail d₁ k` and `cfTail d₂ k` agree through degree `min d₁ d₂`! -/
private lemma cfTail_agree :
    ∀ (m d₁ d₂ k : ℕ), m ≤ d₁ → m ≤ d₂ →
      coeff m (cfTail d₁ k) = coeff m (cfTail d₂ k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d₁ d₂ k h1 h2
    cases m with
    | zero => rw [coeff_zero_cfTail, coeff_zero_cfTail]
    | succ m =>
        obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
        obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
        simp only [cfTail]
        set w : ℚ := ((2 * k + 1 : ℕ) : ℚ) ^ 2
        set N₁ := cfTail d₁' (k + 1)
        set N₂ := cfTail d₂' (k + 1)
        have hN_agree : ∀ r ≤ m, coeff r N₁ = coeff r N₂ := fun r hr =>
          ih r (by omega) d₁' d₂' (k + 1) (by omega) (by omega)
        exact coeff_cfTail_step hN_agree

/-- Integer version of the Catalan-seeded tail `A_k`, satisfying
`A_k = 1 + w_k * X * C^2 * (1 + 4 * X * H_k)` in `ℤ[[X]]` for ALL `d` and `k`! -/
private noncomputable def cfTailInt : ℕ → ℕ → PowerSeries ℤ
  | 0, k => 1 + PowerSeries.C (((2 * k + 1 : ℕ) : ℤ) ^ 2) * PowerSeries.X * catSeries ^ 2
  | d + 1, k =>
      let w : ℤ := ((2 * k + 1 : ℕ) : ℤ) ^ 2
      let next := cfTailInt d (k + 1)
      (1 - PowerSeries.C w * PowerSeries.X * next) *
        invOneInt (1 - PowerSeries.C w * PowerSeries.X * (1 + next))

private lemma cfTailInt_cat_form :
    ∀ (d k : ℕ), ∃ H : PowerSeries ℤ,
      cfTailInt d k = 1 + PowerSeries.C (((2 * k + 1 : ℕ) : ℤ) ^ 2) * PowerSeries.X *
        (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) := by
  intro d
  induction d with
  | zero =>
      intro k
      exact ⟨0, by simp [cfTailInt]⟩
  | succ d ih =>
      intro k
      obtain ⟨Hnext, hnext⟩ := ih (k + 1)
      set w : ℤ := ((2 * k + 1 : ℕ) : ℤ) ^ 2
      set w' : ℤ := ((2 * (k + 1) + 1 : ℕ) : ℤ) ^ 2
      have hw : w = 1 + 4 * ((k : ℤ) ^ 2 + k) := by simp only [w]; push_cast; ring
      have hw' : w' = 1 + 4 * (((k + 1 : ℕ) : ℤ) ^ 2 + (k + 1 : ℕ)) := by simp only [w']; push_cast; ring
      set t : ℤ := (k : ℤ) ^ 2 + k
      set t' : ℤ := ((k + 1 : ℕ) : ℤ) ^ 2 + (k + 1 : ℕ)
      set next := cfTailInt d (k + 1)
      set D : PowerSeries ℤ := 1 - PowerSeries.C w * PowerSeries.X * (1 + next)
      have hD0 : coeff 0 D = 1 := by
        simp [D, coeff_zero_eq_constantCoeff, constantCoeff_X]
      have hDinv : D * invOneInt D = 1 := mul_invOneInt D hD0
      -- Express `D * C^2 = 1 - 4 * X * G` for an explicit `G ∈ ℤ[[X]]`!
      set G : PowerSeries ℤ :=
        (PowerSeries.C (2 * t) +
          PowerSeries.C (t + t' + 4 * t * t') * PowerSeries.X * catSeries ^ 2 +
          PowerSeries.C (w * w') * PowerSeries.X ^ 2 * catSeries ^ 2 * Hnext) * catSeries ^ 2
      have hDC2 : D * catSeries ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X * G := by
        have hCinv := catSeries_sq_inv
        have h2 : PowerSeries.C (2 : ℤ) = 2 := by rw [map_ofNat]
        have h4 : PowerSeries.C (4 : ℤ) = 4 := by rw [map_ofNat]
        have hCw : PowerSeries.C w = 1 + 4 * PowerSeries.C t := by
          rw [hw, map_add, map_one, map_mul, map_ofNat]
        have hCw' : PowerSeries.C w' = 1 + 4 * PowerSeries.C t' := by
          rw [hw', map_add, map_one, map_mul, map_ofNat]
        have hC2t : PowerSeries.C (2 * t) = 2 * PowerSeries.C t := by rw [map_mul, map_ofNat]
        have hCtt' : PowerSeries.C (t + t' + 4 * t * t') =
            PowerSeries.C t + PowerSeries.C t' + 4 * PowerSeries.C t * PowerSeries.C t' := by
          rw [map_add, map_add, map_mul, map_mul, map_ofNat]
        have hCww' : PowerSeries.C (w * w') = PowerSeries.C w * PowerSeries.C w' := map_mul _ _ _
        simp only [D, G, hnext, h2, h4, hC2t, hCtt', hCww'] at hCinv ⊢
        rw [hCw, hCw']
        linear_combination hCinv
      have h14G0 : coeff 0 (1 - PowerSeries.C 4 * PowerSeries.X * G) = 1 := by
        simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
      have h14G_inv := mul_invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G) h14G0
      -- `invOneInt D = catSeries ^ 2 * invOneInt (1 - 4 * X * G)`!
      have hinvD_eq : invOneInt D = catSeries ^ 2 * invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G) := by
        calc invOneInt D
          _ = invOneInt D * ((D * catSeries ^ 2) * invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G)) := by
                rw [hDC2, h14G_inv, mul_one]
          _ = (D * invOneInt D) * (catSeries ^ 2 * invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G)) := by ring
          _ = catSeries ^ 2 * invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G) := by rw [hDinv, one_mul]
      -- And `invOneInt (1 - 4 * X * G) = 1 + 4 * X * (G * invOneInt (1 - 4 * X * G))`!
      set H : PowerSeries ℤ := G * invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G)
      have hinv14G : invOneInt (1 - PowerSeries.C 4 * PowerSeries.X * G) = 1 + PowerSeries.C 4 * PowerSeries.X * H := by
        simp only [H]
        linear_combination h14G_inv
      refine ⟨H, ?_⟩
      change (1 - PowerSeries.C w * PowerSeries.X * next) * invOneInt D =
        1 + PowerSeries.C w * PowerSeries.X * (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H))
      have hcf : (1 - PowerSeries.C w * PowerSeries.X * next) * invOneInt D =
          1 + PowerSeries.C w * PowerSeries.X * invOneInt D := by
        have hDdef : 1 - PowerSeries.C w * PowerSeries.X * next = D + PowerSeries.C w * PowerSeries.X := by
          simp only [D]; ring
        rw [hDdef, add_mul, hDinv]
      rw [hcf, hinvD_eq, hinv14G]

private lemma map_invOneInt (f : PowerSeries ℤ) (hf0 : coeff 0 f = 1) :
    (invOneInt f).map (Int.castRingHom ℚ) = invOne (f.map (Int.castRingHom ℚ)) := by
  have h1 : (f.map (Int.castRingHom ℚ)) * ((invOneInt f).map (Int.castRingHom ℚ)) = 1 := by
    rw [← map_mul, mul_invOneInt f hf0, map_one]
  have h2 : (f.map (Int.castRingHom ℚ)) * invOne (f.map (Int.castRingHom ℚ)) = 1 := by
    apply mul_invOne
    rw [coeff_map, hf0]; simp
  calc (invOneInt f).map (Int.castRingHom ℚ)
    _ = ((f.map (Int.castRingHom ℚ)) * invOne (f.map (Int.castRingHom ℚ))) *
          ((invOneInt f).map (Int.castRingHom ℚ)) := by rw [h2, one_mul]
    _ = invOne (f.map (Int.castRingHom ℚ)) *
          ((f.map (Int.castRingHom ℚ)) * ((invOneInt f).map (Int.castRingHom ℚ))) := by ring
    _ = invOne (f.map (Int.castRingHom ℚ)) := by rw [h1, mul_one]

/-- `(cfTailInt d k).map ℚ` agrees with `cfTail d k` through degree `d`! -/
private lemma cfTailInt_agree_cfTail :
    ∀ (m d k : ℕ), m ≤ d →
      ((coeff m (cfTailInt d k) : ℤ) : ℚ) = coeff m (cfTail d k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d k hmd
    cases m with
    | zero =>
        rw [coeff_zero_cfTail]
        obtain ⟨H, hH⟩ := cfTailInt_cat_form d k
        rw [hH]
        simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
    | succ m =>
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        have hmap : coeff (m + 1) ((cfTailInt (d' + 1) k).map (Int.castRingHom ℚ)) =
            ((coeff (m + 1) (cfTailInt (d' + 1) k) : ℤ) : ℚ) := by
          rw [coeff_map]; rfl
        rw [← hmap]
        set w : ℤ := ((2 * k + 1 : ℕ) : ℤ) ^ 2
        set wQ : ℚ := ((2 * k + 1 : ℕ) : ℚ) ^ 2
        have hwQ : ((w : ℤ) : ℚ) = wQ := by simp [w, wQ]
        set N₁ : PowerSeries ℚ := (cfTailInt d' (k + 1)).map (Int.castRingHom ℚ)
        set N₂ : PowerSeries ℚ := cfTail d' (k + 1)
        have hN_agree : ∀ r ≤ m, coeff r N₁ = coeff r N₂ := fun r hr => by
          rw [coeff_map]; exact ih r (by omega) d' (k + 1) (by omega)
        have hD0 : coeff 0 (1 - PowerSeries.C w * PowerSeries.X * (1 + cfTailInt d' (k + 1))) = 1 := by
          simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
        have hmap_step : (cfTailInt (d' + 1) k).map (Int.castRingHom ℚ) =
            (1 - PowerSeries.C wQ * PowerSeries.X * N₁) *
              invOne (1 - PowerSeries.C wQ * PowerSeries.X * (1 + N₁)) := by
          rw [cfTailInt, map_mul, map_invOneInt _ hD0]
          simp only [map_sub, map_add, map_mul, map_one, map_C, map_X,
            Int.coe_castRingHom, N₁, wQ, w]
          push_cast; rfl
        rw [hmap_step]
        simp only [cfTail]
        exact coeff_cfTail_step hN_agree

theorem main_proof :
    ∃ S : PowerSeries ℤ, coeff 0 S = 1 ∧
      PowerSeries.X * (S.map (Int.castRingHom ℚ)) ^ 2 = a193550 - 1 := by
  -- Define `B ∈ ℤ[[X]]` so that `X * B.map ℚ = a193550 - 1`!
  let B : PowerSeries ℤ := mk fun n => coeff (n + 1) (cfTailInt (n + 1) 0)
  have hB_agree : ∀ (d m : ℕ), m ≤ d →
      coeff m B = coeff (m + 1) (cfTailInt (d + 1) 0) := by
    intro d m hmd
    simp only [B, coeff_mk]
    have hq : ((coeff (m + 1) (cfTailInt (m + 1) 0) : ℤ) : ℚ) =
        ((coeff (m + 1) (cfTailInt (d + 1) 0) : ℤ) : ℚ) := by
      rw [cfTailInt_agree_cfTail (m + 1) (m + 1) 0 (le_refl _),
          cfTailInt_agree_cfTail (m + 1) (d + 1) 0 (by omega),
          cfTail_agree (m + 1) (m + 1) (d + 1) 0 (le_refl _) (by omega)]
    exact_mod_cast hq
  -- Show `B * (1 - 2 * X - X^2 * C^2) = 1 + 4 * X * H` for a global `H ∈ ℤ[[X]]`!
  let K : PowerSeries ℤ := 1 - PowerSeries.C 2 * PowerSeries.X - PowerSeries.X ^ 2 * catSeries ^ 2
  have hBK_mod4 : coeff 0 (B * K) = 1 ∧ ∀ m : ℕ, 4 ∣ coeff (m + 1) (B * K) := by
    have hBK_eq : ∀ d : ℕ, ∃ H : PowerSeries ℤ,
        ∀ r ≤ d, coeff r (B * K) = coeff r (1 + PowerSeries.C 4 * PowerSeries.X * H) := by
      intro d
      obtain ⟨H, hH⟩ := cfTailInt_cat_form (d + 1) 0
      simp only [mul_zero, zero_add, Nat.cast_one, one_pow, map_one, one_mul] at hH
      refine ⟨H, fun r hr => ?_⟩
      have hB_eq : ∀ a ≤ r, coeff a B =
          coeff a (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) := by
        intro a ha
        rw [hB_agree d a (by omega), hH, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
            coeff_succ_X_mul]
      rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a B * coeff b K)]
      have hsum : ∑ a ∈ Finset.range (r + 1), coeff a B * coeff (r - a) K =
          coeff r ((catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) * K) := by
        rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) *
                coeff b K)]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hB_eq a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
      rw [hsum]
      have hCK : (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) * K =
          1 + PowerSeries.C 4 * PowerSeries.X * H := by
        have := catSeries_sq_inv
        calc (catSeries ^ 2 * (1 + PowerSeries.C 4 * PowerSeries.X * H)) * K
          _ = (K * catSeries ^ 2) * (1 + PowerSeries.C 4 * PowerSeries.X * H) := by ring
          _ = 1 + PowerSeries.C 4 * PowerSeries.X * H := by rw [this, one_mul]
      rw [hCK]
    refine ⟨?_, ?_⟩
    · obtain ⟨H, hH⟩ := hBK_eq 0
      rw [hH 0 (le_refl 0)]
      simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
    · intro m
      obtain ⟨H, hH⟩ := hBK_eq (m + 1)
      rw [hH (m + 1) (le_refl _), map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
          mul_assoc, coeff_C_mul]
      exact dvd_mul_right 4 _
  let H : PowerSeries ℤ := mk fun m => coeff (m + 1) (B * K) / 4
  have hBK : B * K = 1 + PowerSeries.C 4 * PowerSeries.X * H := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [hBK_mod4.1]
        simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
    | succ m =>
        rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add, mul_assoc,
            coeff_C_mul, coeff_succ_X_mul, coeff_mk]
        exact (Int.mul_ediv_cancel' (hBK_mod4.2 m)).symm
  obtain ⟨R,hR,hR0⟩ := integralSquare H
  refine ⟨catSeries * R, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff] at hR0 ⊢
    rw [map_mul,hR0,mul_one,catSeries_eq]
    simp
  have hS2 : (catSeries * R) ^ 2 = B := by
    rw [mul_pow, hR, ← hBK, mul_left_comm, mul_comm (catSeries^2), catSeries_sq_inv, mul_one]
  rw [← map_pow, hS2]
  apply ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, map_sub, PowerSeries.coeff_one, if_pos rfl]
      simp [a193550, cfTail]
  | succ m =>
      rw [coeff_succ_X_mul, coeff_map, map_sub, PowerSeries.coeff_one,
          if_neg (by omega), sub_zero]
      simp only [B, a193550, coeff_mk, Int.coe_castRingHom]
      exact cfTailInt_agree_cfTail (m + 1) (m + 1) 0 (le_refl _)

end OMA.S_oeis_a193550

open OMA.S_oeis_a193550 in
theorem OMA.solution : type_of% @OMA.S_oeis_a193550.main := by
  obtain ⟨S,_,h⟩ := main_proof
  exact ⟨S,h⟩
