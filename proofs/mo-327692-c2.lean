import OMAStatements.S_mo_327692_c2

namespace OMA.P_mo_327692_c2

open OMA.S_mo_327692_c2 PowerSeries

/-! ### Part 1: Concrete realization `Ã₂ = Z² ⋊ S₃` and isomorphism with `CoxeterA2Tilde` -/

private def permAct (p : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => v (p⁻¹ i)

private lemma permAct_sum (p : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ) :
    permAct p v 0 + permAct p v 1 + permAct p v 2 = v 0 + v 1 + v 2 := by
  have h1 : ∑ i : Fin 3, v (p⁻¹ i) = ∑ i : Fin 3, v i := Equiv.sum_comp p⁻¹ v
  simpa [permAct, Fin.sum_univ_three] using h1

private lemma permAct_one (v : Fin 3 → ℤ) : permAct 1 v = v := rfl

private lemma permAct_mul (p q : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ) :
    permAct (p * q) v = permAct p (permAct q v) := by
  ext i; simp [permAct, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma permAct_add (p : Equiv.Perm (Fin 3)) (u v : Fin 3 → ℤ) :
    permAct p (u + v) = permAct p u + permAct p v := rfl

private structure A2 where
  t : Fin 3 → ℤ
  ht : t 0 + t 1 + t 2 = 0
  p : Equiv.Perm (Fin 3)

private lemma A2.ext' {x y : A2} (ht : x.t = y.t) (hp : x.p = y.p) : x = y := by
  cases x; cases y; simp only at ht hp; subst ht; subst hp; rfl

private instance : Group A2 where
  mul x y := ⟨x.t + permAct x.p y.t, by
    have := permAct_sum x.p y.t
    change (x.t 0 + permAct x.p y.t 0) + (x.t 1 + permAct x.p y.t 1) + (x.t 2 + permAct x.p y.t 2) = 0
    linarith [x.ht, y.ht, this], x.p * y.p⟩
  one := ⟨0, by simp, 1⟩
  inv x := ⟨permAct x.p⁻¹ (-x.t), by
    have := permAct_sum x.p⁻¹ (-x.t)
    simp only [Pi.neg_apply] at this
    linarith [x.ht, this], x.p⁻¹⟩
  mul_assoc x y z := by
    apply A2.ext'
    · ext i; change (x.t i + permAct x.p y.t i) + permAct (x.p * y.p) z.t i =
        x.t i + permAct x.p (y.t + permAct y.p z.t) i
      rw [permAct_mul, permAct_add, Pi.add_apply]; ring
    · exact mul_assoc x.p y.p z.p
  one_mul x := by
    apply A2.ext'
    · ext i; change 0 + permAct 1 x.t i = x.t i; simp [permAct_one]
    · exact one_mul x.p
  mul_one x := by
    apply A2.ext'
    · ext i; change x.t i + permAct x.p 0 i = x.t i; simp [permAct]
    · exact mul_one x.p
  inv_mul_cancel x := by
    apply A2.ext'
    · ext i; change permAct x.p⁻¹ (-x.t) i + permAct x.p⁻¹ x.t i = 0
      simp [permAct]
    · exact inv_mul_cancel x.p

private def a2Gen : Fin 3 → A2
  | 0 => ⟨0, by simp, Equiv.swap 0 1⟩
  | 1 => ⟨0, by simp, Equiv.swap 1 2⟩
  | 2 => ⟨![1, 0, -1], by decide, Equiv.swap 0 2⟩

private lemma a2Gen_sq (i : Fin 3) : a2Gen i ^ 2 = 1 := by
  fin_cases i <;>
  · apply A2.ext'
    · ext k; fin_cases k <;> decide
    · decide

private lemma a2Gen_mul_cube (i j : Fin 3) : (a2Gen i * a2Gen j) ^ 3 = 1 := by
  fin_cases i <;> fin_cases j <;>
  · apply A2.ext'
    · ext k; fin_cases k <;> decide
    · decide

private def phi : CoxeterA2Tilde →* A2 :=
  PresentedGroup.toGroup (f := a2Gen) fun r hr => by
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · simpa [map_pow] using a2Gen_sq i
    · simpa [map_pow, map_mul] using a2Gen_mul_cube i j

private lemma phi_of (i : Fin 3) :
    phi (PresentedGroup.of (rels := coxeterRels) i) = a2Gen i :=
  PresentedGroup.toGroup.of ..

private lemma cox_sq (i : Fin 3) :
    (PresentedGroup.of (rels := coxeterRels) i) ^ 2 = 1 := by
  have hmem : FreeGroup.of i ^ 2 ∈ coxeterRels := Or.inl ⟨i, rfl⟩
  simpa [PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem hmem

private lemma cox_mul_self (i : Fin 3) :
    PresentedGroup.of (rels := coxeterRels) i * PresentedGroup.of (rels := coxeterRels) i = 1 := by
  simpa [sq] using cox_sq i

private lemma cox_inv (i : Fin 3) :
    (PresentedGroup.of (rels := coxeterRels) i)⁻¹ = PresentedGroup.of (rels := coxeterRels) i :=
  inv_eq_of_mul_eq_one_right (cox_mul_self i)

private lemma cox_cube (i j : Fin 3) :
    (PresentedGroup.of (rels := coxeterRels) i * PresentedGroup.of (rels := coxeterRels) j) ^ 3 = 1 := by
  have hmem : (FreeGroup.of i * FreeGroup.of j) ^ 3 ∈ coxeterRels := Or.inr ⟨i, j, rfl⟩
  simpa [PresentedGroup.of, map_pow, map_mul] using PresentedGroup.one_of_mem hmem

private lemma cox_braid (i j : Fin 3) :
    PresentedGroup.of (rels := coxeterRels) i * PresentedGroup.of (rels := coxeterRels) j *
      PresentedGroup.of (rels := coxeterRels) i =
    PresentedGroup.of (rels := coxeterRels) j * PresentedGroup.of (rels := coxeterRels) i *
      PresentedGroup.of (rels := coxeterRels) j := by
  set a : CoxeterA2Tilde := PresentedGroup.of (rels := coxeterRels) i
  set b : CoxeterA2Tilde := PresentedGroup.of (rels := coxeterRels) j
  have ha : a * a = 1 := cox_mul_self i
  have hb : b * b = 1 := cox_mul_self j
  have h3 : a * b * a * (b * a * b) = 1 := by
    simpa [pow_succ, mul_assoc] using cox_cube i j
  have hinv : (b * a * b)⁻¹ = b * a * b := by
    rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_right hb,
      inv_eq_of_mul_eq_one_right ha, mul_assoc]
  exact eq_of_mul_inv_eq_one (by rwa [hinv])

private lemma perm3_cases (p : Equiv.Perm (Fin 3)) :
    p = 1 ∨ p = Equiv.swap 0 1 ∨ p = Equiv.swap 1 2 ∨ p = Equiv.swap 0 2 ∨
    p = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ p = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert p; decide

private lemma phi_eq_one_iff (x : CoxeterA2Tilde) : phi x = 1 ↔ x = 1 := by
  constructor
  · intro hx
    let s : Fin 3 → CoxeterA2Tilde := fun i => PresentedGroup.of (rels := coxeterRels) i
    let t0 : CoxeterA2Tilde := s 0 * s 1 * s 0 * s 2
    let t1 : CoxeterA2Tilde := s 1 * s 2 * s 1 * s 0
    let t2 : CoxeterA2Tilde := s 2 * s 0 * s 2 * s 1
    have hs : ∀ i, s i * s i = 1 := cox_mul_self
    have hsi : ∀ i, (s i)⁻¹ = s i := cox_inv
    have hbr : ∀ i j, s i * s j * s i = s j * s i * s j := cox_braid
    have hprod1 : t0 * t1 * t2 = 1 := by
      calc t0 * t1 * t2
          = s 0 * s 1 * s 0 * (s 2 * s 1 * s 2) * s 1 * s 0 * s 2 * s 0 * s 2 * s 1 := by
              simp only [t0, t1, t2, mul_assoc]
        _ = s 0 * s 1 * s 0 * (s 1 * s 2 * s 1) * s 1 * s 0 * s 2 * s 0 * s 2 * s 1 := by
              rw [hbr 2 1]
        _ = s 0 * (s 1 * s 0 * s 1) * s 2 * (s 1 * s 1) * s 0 * s 2 * s 0 * s 2 * s 1 := by
              simp only [mul_assoc]
        _ = s 0 * (s 0 * s 1 * s 0) * s 2 * 1 * s 0 * s 2 * s 0 * s 2 * s 1 := by
              rw [hbr 1 0, hs 1]
        _ = (s 0 * s 0) * s 1 * s 0 * (s 2 * s 0 * s 2) * s 0 * s 2 * s 1 := by
              simp only [mul_one, mul_assoc]
        _ = 1 * s 1 * s 0 * (s 0 * s 2 * s 0) * s 0 * s 2 * s 1 := by
              rw [hs 0, hbr 2 0]
        _ = s 1 * (s 0 * s 0) * s 2 * (s 0 * s 0) * s 2 * s 1 := by
              simp only [one_mul, mul_assoc]
        _ = s 1 * (s 2 * s 2) * s 1 := by
              rw [hs 0]; simp only [mul_one, mul_assoc]
        _ = s 1 * s 1 := by rw [hs 2, mul_one]
        _ = 1 := hs 1
    have ht10 : t1 * t0 = t2⁻¹ := by
      have h1 : t1 * t0 = s 1 * s 2 * s 0 * s 2 := by
        calc t1 * t0 = s 1 * s 2 * s 1 * (s 0 * s 0) * s 1 * s 0 * s 2 := by
              simp only [t1, t0, mul_assoc]
          _ = s 1 * s 2 * (s 1 * s 1) * s 0 * s 2 := by
              rw [hs 0]; simp only [mul_one, mul_assoc]
          _ = s 1 * s 2 * s 0 * s 2 := by rw [hs 1, mul_one]
      have h2 : t2⁻¹ = s 1 * s 2 * s 0 * s 2 := by
        simp only [t2, mul_inv_rev, hsi, mul_assoc]
      rw [h1, h2]
    have ht01 : t0 * t1 = t2⁻¹ := eq_inv_of_mul_eq_one_left hprod1
    have hcomm : Commute t0 t1 := by change t0 * t1 = t1 * t0; rw [ht01, ht10]
    have hs0_t0 : s 0 * t0 * s 0 = t0 * t1 := by
      calc s 0 * t0 * s 0 = (s 0 * s 0) * s 1 * s 0 * s 2 * s 0 := by simp only [t0, mul_assoc]
        _ = s 1 * (s 0 * s 2 * s 0) := by rw [hs 0]; simp only [one_mul, mul_assoc]
        _ = s 1 * (s 2 * s 0 * s 2) := by rw [hbr 0 2]
        _ = t2⁻¹ := by simp only [t2, mul_inv_rev, hsi, mul_assoc]
        _ = t0 * t1 := ht01.symm
    have hs0_t1 : s 0 * t1 * s 0 = t1⁻¹ := by
      calc s 0 * t1 * s 0 = s 0 * s 1 * s 2 * s 1 * (s 0 * s 0) := by simp only [t1, mul_assoc]
        _ = s 0 * s 1 * s 2 * s 1 := by rw [hs 0, mul_one]
        _ = t1⁻¹ := by simp only [t1, mul_inv_rev, hsi, mul_assoc]
    have hs1_t0 : s 1 * t0 * s 1 = t1⁻¹ := by
      calc s 1 * t0 * s 1 = (s 1 * s 0 * s 1) * s 0 * s 2 * s 1 := by simp only [t0, mul_assoc]
        _ = (s 0 * s 1 * s 0) * s 0 * s 2 * s 1 := by rw [hbr 1 0]
        _ = s 0 * s 1 * (s 0 * s 0) * s 2 * s 1 := by simp only [mul_assoc]
        _ = s 0 * s 1 * s 2 * s 1 := by rw [hs 0, mul_one]
        _ = t1⁻¹ := by simp only [t1, mul_inv_rev, hsi, mul_assoc]
    have hs1_t1 : s 1 * t1 * s 1 = t0⁻¹ := by
      calc s 1 * t1 * s 1 = s 1 * (s 1 * s 2 * s 1) * s 0 * s 1 := by simp only [t1, mul_assoc]
        _ = s 1 * (s 2 * s 1 * s 2) * s 0 * s 1 := by rw [hbr 1 2]
        _ = (s 1 * s 2 * s 1) * s 2 * s 0 * s 1 := by simp only [mul_assoc]
        _ = (s 2 * s 1 * s 2) * s 2 * s 0 * s 1 := by rw [hbr 1 2]
        _ = s 2 * s 1 * (s 2 * s 2) * s 0 * s 1 := by simp only [mul_assoc]
        _ = s 2 * s 1 * s 0 * s 1 := by rw [hs 2, mul_one]
        _ = s 2 * (s 0 * s 1 * s 0) := by rw [mul_assoc (s 2), mul_assoc (s 2), hbr 1 0]
        _ = t0⁻¹ := by simp only [t0, mul_inv_rev, hsi, mul_assoc]
    let liftP : Equiv.Perm (Fin 3) → CoxeterA2Tilde := fun p =>
      if p = 1 then 1
      else if p = Equiv.swap 0 1 then s 0
      else if p = Equiv.swap 1 2 then s 1
      else if p = Equiv.swap 0 2 then s 0 * s 1 * s 0
      else if p = Equiv.swap 0 1 * Equiv.swap 1 2 then s 0 * s 1
      else s 1 * s 0
    have hL1 : liftP 1 = 1 := by simp [liftP]
    have hLs0 : liftP (Equiv.swap 0 1) = s 0 := by simp [liftP, show Equiv.swap (0:Fin 3) 1 ≠ 1 by decide]
    have hLs1 : liftP (Equiv.swap 1 2) = s 1 := by simp [liftP, show Equiv.swap (1:Fin 3) 2 ≠ 1 by decide, show Equiv.swap (1:Fin 3) 2 ≠ Equiv.swap 0 1 by decide]
    have hLs2 : liftP (Equiv.swap 0 2) = s 0 * s 1 * s 0 := by simp [liftP, show Equiv.swap (0:Fin 3) 2 ≠ 1 by decide, show Equiv.swap (0:Fin 3) 2 ≠ Equiv.swap 0 1 by decide, show Equiv.swap (0:Fin 3) 2 ≠ Equiv.swap 1 2 by decide]
    have hLc1 : liftP (Equiv.swap 0 1 * Equiv.swap 1 2) = s 0 * s 1 := by simp [liftP, show Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 ≠ 1 by decide, show Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 0 1 by decide, show Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 by decide, show Equiv.swap (0:Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 0 2 by decide]
    have hLc2 : liftP (Equiv.swap 1 2 * Equiv.swap 0 1) = s 1 * s 0 := by simp [liftP, show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 ≠ 1 by decide, show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 1 by decide, show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 ≠ Equiv.swap 1 2 by decide, show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 2 by decide, show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 by decide]
    have hmul_s0 : ∀ q : Equiv.Perm (Fin 3), liftP (Equiv.swap 0 1 * q) = s 0 * liftP q := by
      intro q
      rcases perm3_cases q with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hL1, hLs0]
      · rw [show Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 1 = 1 by decide, hL1, hLs0, hs 0]
      · rw [hLc1, hLs1]
      · rw [show Equiv.swap (0:Fin 3) 1 * Equiv.swap 0 2 = Equiv.swap 1 2 * Equiv.swap 0 1 by decide,
          hLc2, hLs2, ← mul_assoc, ← mul_assoc, hs 0, one_mul]
      · rw [show Equiv.swap (0:Fin 3) 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 1 2 by decide,
          hLs1, hLc1, ← mul_assoc, hs 0, one_mul]
      · rw [show Equiv.swap (0:Fin 3) 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) = Equiv.swap 0 2 by decide,
          hLs2, hLc2, mul_assoc]
    have hmul_s1 : ∀ q : Equiv.Perm (Fin 3), liftP (Equiv.swap 1 2 * q) = s 1 * liftP q := by
      intro q
      rcases perm3_cases q with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hL1, hLs1]
      · rw [hLc2, hLs0]
      · rw [show Equiv.swap (1:Fin 3) 2 * Equiv.swap 1 2 = 1 by decide, hL1, hLs1, hs 1]
      · rw [show Equiv.swap (1:Fin 3) 2 * Equiv.swap 0 2 = Equiv.swap 0 1 * Equiv.swap 1 2 by decide,
          hLc1, hLs2, hbr 0 1, ← mul_assoc, ← mul_assoc, hs 1, one_mul]
      · rw [show Equiv.swap (1:Fin 3) 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 0 2 by decide,
          hLs2, hLc1, hbr 0 1, mul_assoc]
      · rw [show Equiv.swap (1:Fin 3) 2 * (Equiv.swap 1 2 * Equiv.swap 0 1) = Equiv.swap 0 1 by decide,
          hLs0, hLc2, ← mul_assoc, hs 1, one_mul]
    have hliftP_mul : ∀ p q : Equiv.Perm (Fin 3), liftP (p * q) = liftP p * liftP q := by
      intro p q
      rcases perm3_cases p with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hL1]
      · rw [hmul_s0, hLs0]
      · rw [hmul_s1, hLs1]
      · rw [hLs2, show Equiv.swap (0:Fin 3) 2 = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) by decide,
          mul_assoc, mul_assoc, hmul_s0, hmul_s1, hmul_s0, ← mul_assoc, ← mul_assoc]
      · rw [mul_assoc, hmul_s0, hmul_s1, hLc1, mul_assoc]
      · rw [mul_assoc, hmul_s1, hmul_s0, hLc2, mul_assoc]
    let φT : (Fin 3 → ℤ) → CoxeterA2Tilde := fun v => t0 ^ (v 2) * t1 ^ (-(v 1))
    have hφT_add : ∀ u v : Fin 3 → ℤ, φT (u + v) = φT u * φT v := by
      intro u v
      simp only [φT, Pi.add_apply, neg_add, zpow_add]
      have h1 : t0 ^ (v 2) * t1 ^ (-(u 1)) = t1 ^ (-(u 1)) * t0 ^ (v 2) :=
        (hcomm.zpow_zpow (v 2) (-(u 1))).eq
      calc t0 ^ (u 2) * t0 ^ (v 2) * (t1 ^ (-(u 1)) * t1 ^ (-(v 1)))
          = t0 ^ (u 2) * (t0 ^ (v 2) * t1 ^ (-(u 1))) * t1 ^ (-(v 1)) := by simp only [mul_assoc]
        _ = t0 ^ (u 2) * (t1 ^ (-(u 1)) * t0 ^ (v 2)) * t1 ^ (-(v 1)) := by rw [h1]
        _ = t0 ^ (u 2) * t1 ^ (-(u 1)) * (t0 ^ (v 2) * t1 ^ (-(v 1))) := by simp only [mul_assoc]
    have hconj_s0 : ∀ v : Fin 3 → ℤ, v 0 + v 1 + v 2 = 0 →
        s 0 * φT v = φT (permAct (Equiv.swap 0 1) v) * s 0 := by
      intro v hv
      have ht0z : s 0 * t0 ^ (v 2) * s 0 = t0 ^ (v 2) * t1 ^ (v 2) := by
        have h : (s 0 * t0 * s 0) ^ (v 2) = (t0 * t1) ^ (v 2) := congrArg (· ^ (v 2)) hs0_t0
        rw [hcomm.mul_zpow] at h
        have hc : (s 0 * t0 * s 0) ^ (v 2) = s 0 * t0 ^ (v 2) * s 0 := by
          rw [show s 0 * t0 * s 0 = s 0 * t0 * (s 0)⁻¹ by rw [hsi 0], conj_zpow, hsi 0]
        rwa [hc] at h
      have ht1z : s 0 * t1 ^ (-(v 1)) * s 0 = t1 ^ (v 1) := by
        have h : (s 0 * t1 * s 0) ^ (-(v 1)) = (t1⁻¹) ^ (-(v 1)) := congrArg (· ^ (-(v 1))) hs0_t1
        have hc : (s 0 * t1 * s 0) ^ (-(v 1)) = s 0 * t1 ^ (-(v 1)) * s 0 := by
          rw [show s 0 * t1 * s 0 = s 0 * t1 * (s 0)⁻¹ by rw [hsi 0], conj_zpow, hsi 0]
        rw [hc, inv_zpow] at h; rw [zpow_neg]; simpa [zpow_neg] using h
      have hs0v : s 0 * φT v * s 0 = φT (permAct (Equiv.swap 0 1) v) := by
        have hmid : s 0 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 0 =
            (s 0 * t0 ^ (v 2) * s 0) * (s 0 * t1 ^ (-(v 1)) * s 0) := by
          calc s 0 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 0
              = s 0 * t0 ^ (v 2) * (s 0 * s 0) * t1 ^ (-(v 1)) * s 0 := by
                  rw [hs 0]; simp only [mul_one, mul_assoc]
            _ = (s 0 * t0 ^ (v 2) * s 0) * (s 0 * t1 ^ (-(v 1)) * s 0) := by simp only [mul_assoc]
        change s 0 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 0 =
          t0 ^ (permAct (Equiv.swap 0 1) v 2) * t1 ^ (-(permAct (Equiv.swap 0 1) v 1))
        rw [hmid, ht0z, ht1z, mul_assoc, ← zpow_add]
        have hp2 : permAct (Equiv.swap 0 1) v 2 = v 2 := by change v ((Equiv.swap 0 1)⁻¹ 2) = v 2; rw [show (Equiv.swap (0:Fin 3) 1)⁻¹ 2 = 2 by decide]
        have hp1 : permAct (Equiv.swap 0 1) v 1 = v 0 := by change v ((Equiv.swap 0 1)⁻¹ 1) = v 0; rw [show (Equiv.swap (0:Fin 3) 1)⁻¹ 1 = 0 by decide]
        rw [hp2, hp1, show v 2 + v 1 = -v 0 by linarith]
      calc s 0 * φT v = s 0 * φT v * (s 0 * s 0) := by rw [hs 0, mul_one]
        _ = (s 0 * φT v * s 0) * s 0 := by simp only [mul_assoc]
        _ = φT (permAct (Equiv.swap 0 1) v) * s 0 := by rw [hs0v]
    have hconj_s1 : ∀ v : Fin 3 → ℤ,
        s 1 * φT v = φT (permAct (Equiv.swap 1 2) v) * s 1 := by
      intro v
      have ht0z : s 1 * t0 ^ (v 2) * s 1 = t1 ^ (-(v 2)) := by
        have h : (s 1 * t0 * s 1) ^ (v 2) = (t1⁻¹) ^ (v 2) := congrArg (· ^ (v 2)) hs1_t0
        have hc : (s 1 * t0 * s 1) ^ (v 2) = s 1 * t0 ^ (v 2) * s 1 := by
          rw [show s 1 * t0 * s 1 = s 1 * t0 * (s 1)⁻¹ by rw [hsi 1], conj_zpow, hsi 1]
        rw [hc, inv_zpow, ← zpow_neg] at h; exact h
      have ht1z : s 1 * t1 ^ (-(v 1)) * s 1 = t0 ^ (v 1) := by
        have h : (s 1 * t1 * s 1) ^ (-(v 1)) = (t0⁻¹) ^ (-(v 1)) := congrArg (· ^ (-(v 1))) hs1_t1
        have hc : (s 1 * t1 * s 1) ^ (-(v 1)) = s 1 * t1 ^ (-(v 1)) * s 1 := by
          rw [show s 1 * t1 * s 1 = s 1 * t1 * (s 1)⁻¹ by rw [hsi 1], conj_zpow, hsi 1]
        rw [hc, inv_zpow] at h; rw [zpow_neg]; simpa [zpow_neg] using h
      have hs1v : s 1 * φT v * s 1 = φT (permAct (Equiv.swap 1 2) v) := by
        have hmid : s 1 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 1 =
            (s 1 * t0 ^ (v 2) * s 1) * (s 1 * t1 ^ (-(v 1)) * s 1) := by
          calc s 1 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 1
              = s 1 * t0 ^ (v 2) * (s 1 * s 1) * t1 ^ (-(v 1)) * s 1 := by
                  rw [hs 1]; simp only [mul_one, mul_assoc]
            _ = (s 1 * t0 ^ (v 2) * s 1) * (s 1 * t1 ^ (-(v 1)) * s 1) := by simp only [mul_assoc]
        change s 1 * (t0 ^ (v 2) * t1 ^ (-(v 1))) * s 1 =
          t0 ^ (permAct (Equiv.swap 1 2) v 2) * t1 ^ (-(permAct (Equiv.swap 1 2) v 1))
        rw [hmid, ht0z, ht1z, (hcomm.symm.zpow_zpow (-(v 2)) (v 1)).eq]
        have hp2 : permAct (Equiv.swap 1 2) v 2 = v 1 := by simp [permAct]
        have hp1 : permAct (Equiv.swap 1 2) v 1 = v 2 := by simp [permAct]
        rw [hp2, hp1]
      calc s 1 * φT v = s 1 * φT v * (s 1 * s 1) := by rw [hs 1, mul_one]
        _ = (s 1 * φT v * s 1) * s 1 := by simp only [mul_assoc]
        _ = φT (permAct (Equiv.swap 1 2) v) * s 1 := by rw [hs1v]
    have hconj : ∀ (p : Equiv.Perm (Fin 3)) (v : Fin 3 → ℤ), v 0 + v 1 + v 2 = 0 →
        liftP p * φT v = φT (permAct p v) * liftP p := by
      intro p v hv
      have hs0sum : permAct (Equiv.swap 0 1) v 0 + permAct (Equiv.swap 0 1) v 1 + permAct (Equiv.swap 0 1) v 2 = 0 := by
        rw [permAct_sum, hv]
      have hs1sum : permAct (Equiv.swap 1 2) v 0 + permAct (Equiv.swap 1 2) v 1 + permAct (Equiv.swap 1 2) v 2 = 0 := by
        rw [permAct_sum, hv]
      rcases perm3_cases p with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hL1, permAct_one]
      · rw [hLs0]; exact hconj_s0 v hv
      · rw [hLs1]; exact hconj_s1 v
      · rw [hLs2, show Equiv.swap (0:Fin 3) 2 = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) by decide,
          permAct_mul, permAct_mul, mul_assoc, mul_assoc, hconj_s0 v hv,
          ← mul_assoc (s 1), hconj_s1 _, mul_assoc, ← mul_assoc (s 0), hconj_s0 _ (by rw [permAct_sum, hs0sum])]
        simp only [mul_assoc]
      · rw [hLc1, permAct_mul, mul_assoc, hconj_s1 v, ← mul_assoc, hconj_s0 _ hs1sum, mul_assoc]
      · rw [hLc2, permAct_mul, mul_assoc, hconj_s0 v hv, ← mul_assoc, hconj_s1 _, mul_assoc]
    let psi : A2 →* CoxeterA2Tilde :=
      { toFun := fun g => φT g.t * liftP g.p
        map_one' := by change φT 0 * liftP 1 = 1; simp [φT, hL1]
        map_mul' := fun a b => by
          change φT (a.t + permAct a.p b.t) * liftP (a.p * b.p) =
            φT a.t * liftP a.p * (φT b.t * liftP b.p)
          rw [hφT_add, hliftP_mul, mul_assoc (φT a.t), ← mul_assoc (φT (permAct a.p b.t)), ← hconj a.p b.t b.ht]
          simp only [mul_assoc] }
    have hcomp : psi.comp phi = MonoidHom.id CoxeterA2Tilde := by
      apply PresentedGroup.ext
      intro i
      change psi (phi (PresentedGroup.of (rels := coxeterRels) i)) = s i
      rw [phi_of]
      fin_cases i
      · change φT 0 * liftP (Equiv.swap 0 1) = s 0; simp [φT, hLs0]
      · change φT 0 * liftP (Equiv.swap 1 2) = s 1; simp [φT, hLs1]
      · change φT ![1, 0, -1] * liftP (Equiv.swap 0 2) = s 2
        rw [hLs2]
        change t0 ^ (-1 : ℤ) * t1 ^ (-(0 : ℤ)) * (s 0 * s 1 * s 0) = s 2
        simp only [neg_zero, zpow_zero, mul_one, zpow_neg_one]
        calc t0⁻¹ * (s 0 * s 1 * s 0)
            = s 2 * s 0 * s 1 * (s 0 * s 0) * s 1 * s 0 := by
                simp only [t0, mul_inv_rev, hsi, mul_assoc]
          _ = s 2 * s 0 * (s 1 * s 1) * s 0 := by rw [hs 0]; simp only [mul_one, mul_assoc]
          _ = s 2 * (s 0 * s 0) := by rw [hs 1]; simp only [mul_one, mul_assoc]
          _ = s 2 := by rw [hs 0, mul_one]
    have hpx : psi (phi x) = x := by
      have := congrArg (fun f : CoxeterA2Tilde →* CoxeterA2Tilde => f x) hcomp
      simpa using this
    rw [← hpx, hx, map_one]
  · rintro rfl; exact map_one phi

/-! ### Part 2: Honeycomb edge-coloring bijection for `Ã₂` -/

private def dirVec : Fin 3 → Fin 3 → ℤ
  | 0 => ![-1, 1, 0]
  | 1 => ![0, -1, 1]
  | 2 => ![1, 0, -1]

private def baseC : Fin 3 → ℤ := ![1, 0, -1]

private def a2Act (x : A2) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun k => 3 * x.t k + permAct x.p v k

private lemma a2Act_one (v : Fin 3 → ℤ) : a2Act 1 v = v := by
  ext k; change 3 * 0 + permAct 1 v k = v k; simp [permAct_one]

private lemma a2Act_mul (x y : A2) (v : Fin 3 → ℤ) :
    a2Act (x * y) v = a2Act x (a2Act y v) := by
  ext k
  change 3 * (x.t k + permAct x.p y.t k) + permAct (x.p * y.p) v k =
    3 * x.t k + permAct x.p (fun j => 3 * y.t j + permAct y.p v j) k
  rw [permAct_mul]
  change 3 * (x.t k + y.t (x.p⁻¹ k)) + v (y.p⁻¹ (x.p⁻¹ k)) =
    3 * x.t k + (3 * y.t (x.p⁻¹ k) + v (y.p⁻¹ (x.p⁻¹ k)))
  ring

private lemma a2Act_baseC_eq_iff (x : A2) : a2Act x baseC = baseC ↔ x = 1 := by
  constructor
  · intro h
    have hmod : ∀ k : Fin 3, baseC (x.p⁻¹ k) % 3 = baseC k % 3 := by
      intro k
      have hk := congrFun h k
      change 3 * x.t k + baseC (x.p⁻¹ k) = baseC k at hk
      omega
    have hpinv : x.p⁻¹ = 1 := by
      ext k
      have hk := hmod k
      fin_cases k
      · generalize hx0 : x.p⁻¹ 0 = j at hk ⊢; fin_cases j <;> simp_all [baseC]
      · generalize hx1 : x.p⁻¹ 1 = j at hk ⊢; fin_cases j <;> simp_all [baseC]
      · generalize hx2 : x.p⁻¹ 2 = j at hk ⊢; fin_cases j <;> simp_all [baseC]
    have hp : x.p = 1 := inv_eq_one.mp hpinv
    have ht : x.t = 0 := by
      ext k
      have hk := congrFun h k
      change 3 * x.t k + baseC (x.p⁻¹ k) = baseC k at hk
      rw [hpinv] at hk; simp only [Equiv.Perm.one_apply] at hk
      have : 3 * x.t k = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact A2.ext' ht hp
  · rintro rfl; exact a2Act_one baseC

private def cycShift : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private def colPerm (p : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  cycShift * p * cycShift.symm

private lemma sign_mul_permAct_dirVec (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (Equiv.Perm.sign p : ℤ) • permAct p (dirVec i) = dirVec (colPerm p i) := by
  rcases perm3_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
  fin_cases i <;> ext k <;> fin_cases k <;> decide

private lemma a2Gen_disp (i : Fin 3) : a2Act (a2Gen i) baseC - baseC = dirVec i := by
  fin_cases i <;> ext k <;> fin_cases k <;> decide

private lemma a2Act_step (x : A2) (i : Fin 3) :
    a2Act (x * a2Gen i) baseC - a2Act x baseC =
      (Equiv.Perm.sign x.p : ℤ) • dirVec (colPerm x.p i) := by
  have h1 : a2Act (x * a2Gen i) baseC - a2Act x baseC =
      permAct x.p (a2Act (a2Gen i) baseC - baseC) := by
    rw [a2Act_mul]
    ext k
    change (3 * x.t k + a2Act (a2Gen i) baseC (x.p⁻¹ k)) - (3 * x.t k + baseC (x.p⁻¹ k)) =
      a2Act (a2Gen i) baseC (x.p⁻¹ k) - baseC (x.p⁻¹ k)
    ring
  rw [h1, a2Gen_disp]
  have hs : (Equiv.Perm.sign x.p : ℤ) * (Equiv.Perm.sign x.p : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign x.p) with h | h <;> simp [h]
  have := sign_mul_permAct_dirVec x.p i
  ext k
  have hk := congrFun this k
  simp only [Pi.smul_apply, smul_eq_mul] at hk ⊢
  calc permAct x.p (dirVec i) k
      = (Equiv.Perm.sign x.p : ℤ) * ((Equiv.Perm.sign x.p : ℤ) * permAct x.p (dirVec i) k) := by
          rw [← mul_assoc, hs, one_mul]
    _ = (Equiv.Perm.sign x.p : ℤ) * dirVec (colPerm x.p i) k := by rw [hk]

private lemma a2Gen_sign (i : Fin 3) : Equiv.Perm.sign (a2Gen i).p = -1 := by
  fin_cases i <;> decide

private def encodeList (p : Equiv.Perm (Fin 3)) : List (Fin 3) → List (Fin 3)
  | [] => []
  | i :: is => colPerm p i :: encodeList (p * (a2Gen i).p) is

private def decodeList (p : Equiv.Perm (Fin 3)) : List (Fin 3) → List (Fin 3)
  | [] => []
  | c :: cs => (colPerm p)⁻¹ c :: decodeList (p * (a2Gen ((colPerm p)⁻¹ c)).p) cs

private lemma decode_encode (p : Equiv.Perm (Fin 3)) (l : List (Fin 3)) :
    decodeList p (encodeList p l) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons i is ih =>
    simp [encodeList, decodeList, ih]

private lemma encode_decode (p : Equiv.Perm (Fin 3)) (l : List (Fin 3)) :
    encodeList p (decodeList p l) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons c cs ih =>
    simp [encodeList, decodeList, ih]

private lemma encodeList_length (p : Equiv.Perm (Fin 3)) (l : List (Fin 3)) :
    (encodeList p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons _ _ ih => simp [encodeList, ih]

private def altSum : List (Fin 3) → Fin 3 → ℤ
  | [] => 0
  | c :: cs => dirVec c - altSum cs

private lemma a2Act_prod_list (x : A2) (l : List (Fin 3)) :
    a2Act (x * (l.map a2Gen).prod) baseC - a2Act x baseC =
      (Equiv.Perm.sign x.p : ℤ) • altSum (encodeList x.p l) := by
  induction l generalizing x with
  | nil => simp [encodeList, altSum]
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, encodeList, altSum]
    have hstep := a2Act_step x i
    have hrest := ih (x * a2Gen i)
    have hsign : (Equiv.Perm.sign (x * a2Gen i).p : ℤ) = -(Equiv.Perm.sign x.p : ℤ) := by
      change (Equiv.Perm.sign (x.p * (a2Gen i).p) : ℤ) = _
      rw [map_mul, a2Gen_sign]; simp
    rw [hsign] at hrest
    ext k
    have h1 := congrFun hstep k
    have h2 := congrFun hrest k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    change a2Act (x * a2Gen i * (is.map a2Gen).prod) baseC k - a2Act x baseC k =
      (Equiv.Perm.sign x.p : ℤ) * (dirVec (colPerm x.p i) k - altSum (encodeList (x.p * (a2Gen i).p) is) k)
    have h2' : a2Act (x * a2Gen i * (is.map a2Gen).prod) baseC k - a2Act (x * a2Gen i) baseC k =
        -(Equiv.Perm.sign x.p : ℤ) * altSum (encodeList (x.p * (a2Gen i).p) is) k := h2
    linarith

private lemma wordProd_sign_list (l : List (Fin 3)) :
    Equiv.Perm.sign ((l.map a2Gen).prod.p) = (-1 : ℤˣ) ^ l.length := by
  induction l with
  | nil => change Equiv.Perm.sign 1 = 1; simp
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    change Equiv.Perm.sign ((a2Gen i).p * (is.map a2Gen).prod.p) = _
    rw [map_mul, a2Gen_sign, ih]

private lemma wordCount3_eq_list_card (N : ℕ) :
    wordCount3 N =
      letI := Classical.decPred (fun w : Fin N → Fin 3 => ((List.ofFn w).map a2Gen).prod = 1)
      ((Finset.univ : Finset (Fin N → Fin 3)).filter fun w =>
        ((List.ofFn w).map a2Gen).prod = 1).card := by
  unfold wordCount3
  letI := Classical.decPred (fun w : Fin N → Fin 3 => ((List.ofFn w).map a2Gen).prod = 1)
  refine Finset.card_bij (fun w _ => w) ?_ (fun _ _ _ _ h => h) ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← phi_eq_one_iff, map_list_prod] at hw
    simpa [List.map_ofFn, Function.comp_def, phi_of] using hw
  · intro w hw
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← phi_eq_one_iff, map_list_prod]
    simpa [List.map_ofFn, Function.comp_def, phi_of] using hw

private lemma wordCount3_odd (m : ℕ) : wordCount3 (2 * m + 1) = 0 := by
  rw [wordCount3_eq_list_card]
  letI := Classical.decPred (fun w : Fin (2 * m + 1) → Fin 3 => ((List.ofFn w).map a2Gen).prod = 1)
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h1
  have hs := congrArg (fun g : A2 => Equiv.Perm.sign g.p) h1
  rw [wordProd_sign_list, List.length_ofFn, pow_add, pow_mul] at hs
  simp at hs
  exact absurd hs (by decide)

private def vecOfList (N : ℕ) (l : List (Fin 3)) (h : l.length = N) : Fin N → Fin 3 :=
  fun i => l.get (i.cast h.symm)

private lemma list_ofFn_vecOfList (N : ℕ) (l : List (Fin 3)) (h : l.length = N) :
    List.ofFn (vecOfList N l h) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2; simp [vecOfList]

private lemma altSum_eq_split {m : ℕ} (cs : Fin (2 * m) → Fin 3) :
    altSum (List.ofFn cs) =
      (∑ r : Fin m, dirVec (cs ⟨2 * r.val, by omega⟩)) -
      (∑ r : Fin m, dirVec (cs ⟨2 * r.val + 1, by omega⟩)) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    have hsplit : List.ofFn cs = cs ⟨0, by omega⟩ :: cs ⟨1, by omega⟩ ::
        List.ofFn (fun i : Fin (2 * m) => cs ⟨i.val + 2, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rcases i with _ | _ | i <;> simp
    rw [hsplit, altSum, altSum]
    rw [ih (fun i : Fin (2 * m) => cs ⟨i.val + 2, by omega⟩)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    ext k
    simp only [Pi.sub_apply, Finset.sum_apply, Fin.val_zero, Fin.val_succ, Nat.mul_zero, zero_add]
    have h1 : ∑ r : Fin m, dirVec (cs ⟨2 * r.val + 2, by omega⟩) k =
        ∑ r : Fin m, dirVec (cs ⟨2 * (r.val + 1), by omega⟩) k :=
      Finset.sum_congr rfl fun r _ => by congr 2
    have h2 : ∑ r : Fin m, dirVec (cs ⟨2 * r.val + 1 + 2, by omega⟩) k =
        ∑ r : Fin m, dirVec (cs ⟨2 * (r.val + 1) + 1, by omega⟩) k :=
      Finset.sum_congr rfl fun r _ => by congr 2
    simp only [Pi.add_apply, Finset.sum_apply, Fin.val_succ]
    rw [h1, h2]; ring

private def cnt {m : ℕ} (f : Fin m → Fin 3) (c : Fin 3) : ℕ :=
  (Finset.univ.filter fun r : Fin m => f r = c).card

private lemma sum_dirVec_eq_iff {m : ℕ} (ev od : Fin m → Fin 3) :
    (∑ r : Fin m, dirVec (ev r)) - (∑ r : Fin m, dirVec (od r)) = 0 ↔
      cnt ev 0 = cnt od 0 ∧ cnt ev 1 = cnt od 1 := by
  have hsum : ∀ f : Fin m → Fin 3,
      (∑ r : Fin m, dirVec (f r) 0 = (cnt f 2 : ℤ) - cnt f 0) ∧
      (∑ r : Fin m, dirVec (f r) 1 = (cnt f 0 : ℤ) - cnt f 1) ∧
      cnt f 0 + cnt f 1 + cnt f 2 = m := by
    intro f
    have hpart : ∀ g : Fin 3 → ℤ,
        ∑ r : Fin m, g (f r) = cnt f 0 * g 0 + cnt f 1 * g 1 + cnt f 2 * g 2 := by
      intro g
      have hfib : ∑ r : Fin m, g (f r) = ∑ c : Fin 3, ∑ _ ∈ Finset.univ.filter (fun r => f r = c), g c := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r hr => by
          rw [(Finset.mem_filter.mp hr).2]
      rw [hfib, Fin.sum_univ_three]
      simp [cnt, Finset.sum_const, nsmul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · have h := hpart (fun c => dirVec c 0)
      change ∑ r : Fin m, dirVec (f r) 0 = (cnt f 0 : ℤ) * (-1) + (cnt f 1 : ℤ) * 0 + (cnt f 2 : ℤ) * 1 at h
      linarith
    · have h := hpart (fun c => dirVec c 1)
      change ∑ r : Fin m, dirVec (f r) 1 = (cnt f 0 : ℤ) * 1 + (cnt f 1 : ℤ) * (-1) + (cnt f 2 : ℤ) * 0 at h
      linarith
    · have := hpart (fun _ => (1 : ℤ)); simp at this; exact_mod_cast (by linarith : (cnt f 0 : ℤ) + cnt f 1 + cnt f 2 = m)
  obtain ⟨he0, he1, hec⟩ := hsum ev
  obtain ⟨ho0, ho1, hoc⟩ := hsum od
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at h0 h1
    omega
  · rintro ⟨hc0, hc1⟩
    have hc2 : cnt ev 2 = cnt od 2 := by omega
    ext k
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
    fin_cases k
    · change ∑ r, dirVec (ev r) 0 - ∑ r, dirVec (od r) 0 = 0; omega
    · change ∑ r, dirVec (ev r) 1 - ∑ r, dirVec (od r) 1 = 0; omega
    · have htot : ∀ f : Fin m → Fin 3, ∑ r : Fin m, dirVec (f r) 0 + ∑ r : Fin m, dirVec (f r) 1 + ∑ r : Fin m, dirVec (f r) 2 = 0 := by
        intro f
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun r _ => by generalize f r = c; fin_cases c <;> decide
      have h0e : ∑ r : Fin m, dirVec (ev r) 0 = (cnt ev 2 : ℤ) - cnt ev 0 := he0
      have h1e : ∑ r : Fin m, dirVec (ev r) 1 = (cnt ev 0 : ℤ) - cnt ev 1 := he1
      have h0o : ∑ r : Fin m, dirVec (od r) 0 = (cnt od 2 : ℤ) - cnt od 0 := ho0
      have h1o : ∑ r : Fin m, dirVec (od r) 1 = (cnt od 0 : ℤ) - cnt od 1 := ho1
      have h2eq : (cnt ev 2 : ℤ) = cnt od 2 := by exact_mod_cast hc2
      have h0eq : (cnt ev 0 : ℤ) = cnt od 0 := by exact_mod_cast hc0
      have h1eq : (cnt ev 1 : ℤ) = cnt od 1 := by exact_mod_cast hc1
      change ∑ r : Fin m, dirVec (ev r) 2 - ∑ r : Fin m, dirVec (od r) 2 = 0
      linarith [htot ev, htot od, h0e, h1e, h0o, h1o, h0eq, h1eq, h2eq]

private lemma card_cnt_eq (m a b : ℕ) (hab : a + b ≤ m) :
    ((Finset.univ : Finset (Fin m → Fin 3)).filter fun f => cnt f 0 = a ∧ cnt f 1 = b).card =
      m.factorial / (a.factorial * b.factorial * (m - a - b).factorial) := by
  let S := (Finset.univ.powersetCard a : Finset (Finset (Fin m))).sigma
    fun A => (Finset.univ \ A).powersetCard b
  have hcardS : S.card = m.choose a * (m - a).choose b := by
    rw [Finset.card_sigma]
    have hsub : ∀ A ∈ (Finset.univ.powersetCard a : Finset (Finset (Fin m))),
        ((Finset.univ \ A).powersetCard b).card = (m - a).choose b := by
      intro A hA
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_fin, (Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
  have hmult : m.choose a * (m - a).choose b =
      m.factorial / (a.factorial * b.factorial * (m - a - b).factorial) := by
    have ha : a ≤ m := by omega
    have hb : b ≤ m - a := by omega
    rw [Nat.choose_eq_factorial_div_factorial ha, Nat.choose_eq_factorial_div_factorial hb]
    have hd1 : a.factorial * (m - a).factorial ∣ m.factorial := Nat.factorial_mul_factorial_dvd_factorial ha
    have hd2 : b.factorial * (m - a - b).factorial ∣ (m - a).factorial := Nat.factorial_mul_factorial_dvd_factorial hb
    have hpos : 0 < a.factorial * b.factorial * (m - a - b).factorial := by positivity
    have hpos2 : 0 < (m - a).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.div_mul_cancel (by
      have : a.factorial * b.factorial * (m - a - b).factorial = a.factorial * (b.factorial * (m - a - b).factorial) := by ring
      rw [this]
      exact dvd_trans (Nat.mul_dvd_mul_left _ hd2) hd1)]
    apply Nat.eq_of_mul_eq_mul_right hpos2
    have e1 := Nat.div_mul_cancel hd1
    have e2 := Nat.div_mul_cancel hd2
    nlinarith
  rw [← hmult, ← hcardS]
  refine Finset.card_bij (fun f _ => ⟨Finset.univ.filter (fun r => f r = 0),
    Finset.univ.filter (fun r => f r = 1)⟩) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨hf.1, ?_, hf.2⟩
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [Finset.mem_sdiff, Finset.mem_filter, hr]
  · intro f1 _ f2 _ heq
    have h0 : Finset.univ.filter (fun r => f1 r = 0) = Finset.univ.filter (fun r => f2 r = 0) :=
      congrArg Sigma.fst heq
    have h1 : Finset.univ.filter (fun r => f1 r = 1) = Finset.univ.filter (fun r => f2 r = 1) := by
      simpa using congrArg Sigma.snd heq
    ext r
    have m0 : f1 r = 0 ↔ f2 r = 0 := by simpa using Finset.ext_iff.mp h0 r
    have m1 : f1 r = 1 ↔ f2 r = 1 := by simpa using Finset.ext_iff.mp h1 r
    generalize h1 : f1 r = a at m0 m1; generalize h2 : f2 r = b at m0 m1
    fin_cases a <;> fin_cases b <;> simp_all
  · intro ⟨A, B⟩ hAB
    simp only [S, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hAB
    let f : Fin m → Fin 3 := fun r => if r ∈ A then 0 else if r ∈ B then 1 else 2
    have hf0 : Finset.univ.filter (fun r => f r = 0) = A := by
      ext r; simp [f]
      constructor
      · intro h; by_contra hna; simp [hna] at h; split_ifs at h <;> simp at h
      · intro h; simp [h]
    have hf1 : Finset.univ.filter (fun r => f r = 1) = B := by
      ext r; simp [f]
      constructor
      · intro h; split_ifs at h with ha hb <;> simp_all
      · intro hb
        have hna : r ∉ A := (Finset.mem_sdiff.mp (hAB.2.1 hb)).2
        simp [hna, hb]
    refine ⟨f, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [cnt, cnt, hf0, hf1]; exact ⟨hAB.1, hAB.2.2⟩⟩
    · exact Sigma.ext hf0 (heq_of_eq hf1)

private lemma wordCount3_even_trinom (m : ℕ) :
    wordCount3 (2 * m) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
        (m.factorial / (a.factorial * b.factorial * (m - a - b).factorial)) ^ 2 := by
  rw [wordCount3_eq_list_card]
  letI := Classical.decPred (fun w : Fin (2 * m) → Fin 3 => ((List.ofFn w).map a2Gen).prod = 1)
  have hbij : ((Finset.univ : Finset (Fin (2 * m) → Fin 3)).filter fun w =>
        ((List.ofFn w).map a2Gen).prod = 1).card =
      ((Finset.univ : Finset (Fin (2 * m) → Fin 3)).filter fun cs =>
        altSum (List.ofFn cs) = 0).card := by
    refine Finset.card_bij (fun w _ => vecOfList (2 * m) (encodeList 1 (List.ofFn w))
        (by rw [encodeList_length, List.length_ofFn])) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [list_ofFn_vecOfList]
      have hact := a2Act_prod_list 1 (List.ofFn w)
      have hp1 : (1 : A2).p = 1 := rfl
      rw [one_mul, hw, a2Act_one, sub_self, hp1, map_one] at hact
      simpa using hact.symm
    · intro w1 _ w2 _ heq
      have hl := congrArg List.ofFn heq
      rw [list_ofFn_vecOfList, list_ofFn_vecOfList] at hl
      have hd := congrArg (decodeList 1) hl
      rw [decode_encode, decode_encode] at hd
      funext i
      have := congrArg (fun l : List (Fin 3) => l.getD i.val 0) hd
      simpa [List.getD_eq_getElem?_getD, i.isLt] using this
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
      have hdlen : (decodeList 1 (List.ofFn cs)).length = 2 * m := by
        have := encodeList_length 1 (decodeList 1 (List.ofFn cs))
        rw [encode_decode, List.length_ofFn] at this; exact this.symm
      refine ⟨vecOfList (2 * m) (decodeList 1 (List.ofFn cs)) hdlen, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [list_ofFn_vecOfList]
        rw [← a2Act_baseC_eq_iff, ← sub_eq_zero]
        have hact := a2Act_prod_list 1 (decodeList 1 (List.ofFn cs))
        have hp1 : (1 : A2).p = 1 := rfl
        rw [one_mul, hp1, encode_decode, hcs] at hact
        rwa [a2Act_one] at hact
      · funext i
        have := congrArg (fun l : List (Fin 3) => l.getD i.val 0)
          (show encodeList 1 (List.ofFn (vecOfList (2 * m) (decodeList 1 (List.ofFn cs)) hdlen)) = List.ofFn cs by
            rw [list_ofFn_vecOfList, encode_decode])
        have hlt : i.val < (encodeList 1 (List.ofFn (vecOfList (2 * m) (decodeList 1 (List.ofFn cs)) hdlen))).length := by
          rw [encodeList_length, List.length_ofFn]; exact i.isLt
        dsimp only [vecOfList]
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using this
  rw [hbij]
  let splitE : (Fin (2 * m) → Fin 3) ≃ (Fin m → Fin 3) × (Fin m → Fin 3) :=
    { toFun := fun cs => (fun r => cs ⟨2 * r.val, by omega⟩, fun r => cs ⟨2 * r.val + 1, by omega⟩)
      invFun := fun ⟨ev, od⟩ i =>
        if h : i.val % 2 = 0 then ev ⟨i.val / 2, by omega⟩ else od ⟨i.val / 2, by omega⟩
      left_inv := fun cs => by
        funext i; dsimp only; split_ifs with h
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨ev, od⟩ => by
        apply Prod.ext <;> funext r <;> dsimp only
        · rw [dif_pos (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
        · rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; omega }
  have hbij2 : ((Finset.univ : Finset (Fin (2 * m) → Fin 3)).filter fun cs =>
        altSum (List.ofFn cs) = 0).card =
      ((Finset.univ : Finset ((Fin m → Fin 3) × (Fin m → Fin 3))).filter fun p =>
        cnt p.1 0 = cnt p.2 0 ∧ cnt p.1 1 = cnt p.2 1).card := by
    refine Finset.card_bij (fun cs _ => splitE cs) ?_ ?_ ?_
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢
      rw [altSum_eq_split] at hcs
      exact (sum_dirVec_eq_iff _ _).mp hcs
    · intro c1 _ c2 _ heq; exact splitE.injective heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨splitE.symm p, ?_, splitE.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [altSum_eq_split]
      change (∑ r, dirVec ((splitE (splitE.symm p)).1 r)) - (∑ r, dirVec ((splitE (splitE.symm p)).2 r)) = 0
      rw [splitE.apply_symm_apply]
      exact (sum_dirVec_eq_iff p.1 p.2).mpr hp
  rw [hbij2]
  have hfib : ((Finset.univ : Finset ((Fin m → Fin 3) × (Fin m → Fin 3))).filter fun p =>
        cnt p.1 0 = cnt p.2 0 ∧ cnt p.1 1 = cnt p.2 1).card =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
        ((Finset.univ : Finset (Fin m → Fin 3)).filter fun f => cnt f 0 = a ∧ cnt f 1 = b).card ^ 2 := by
    let idx := (Finset.range (m + 1)).sigma fun a => Finset.range (m + 1 - a)
    have hsum : ∑ ab ∈ idx, ((Finset.univ.filter fun f : Fin m → Fin 3 => cnt f 0 = ab.1 ∧ cnt f 1 = ab.2).card ^ 2) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
          ((Finset.univ.filter fun f : Fin m → Fin 3 => cnt f 0 = a ∧ cnt f 1 = b).card ^ 2) :=
      Finset.sum_sigma _ _ _
    rw [← hsum]
    have hcard_eq : ((Finset.univ : Finset ((Fin m → Fin 3) × (Fin m → Fin 3))).filter fun p =>
          cnt p.1 0 = cnt p.2 0 ∧ cnt p.1 1 = cnt p.2 1).card =
        ∑ ab ∈ idx, (((Finset.univ.filter fun f : Fin m → Fin 3 => cnt f 0 = ab.1 ∧ cnt f 1 = ab.2) ×ˢ
          (Finset.univ.filter fun f : Fin m → Fin 3 => cnt f 0 = ab.1 ∧ cnt f 1 = ab.2))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨ev, od⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, idx,
          Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
        constructor
        · rintro ⟨h0, h1⟩
          have hbound : cnt ev 0 + cnt ev 1 ≤ m := by
            have hdisj : Disjoint (Finset.univ.filter fun r : Fin m => ev r = 0)
                (Finset.univ.filter fun r : Fin m => ev r = 1) := by
              rw [Finset.disjoint_left]; intro r hr1 hr2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
              rw [hr1] at hr2; exact absurd hr2 (by decide)
            calc cnt ev 0 + cnt ev 1
                = (Finset.univ.filter (fun r => ev r = 0) ∪ Finset.univ.filter (fun r => ev r = 1)).card :=
                    (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
              _ = m := Finset.card_fin m
          exact ⟨⟨cnt ev 0, cnt ev 1⟩, ⟨Nat.lt_succ_of_le (show cnt ev 0 ≤ m by omega), Nat.lt_sub_iff_add_lt.mpr (Nat.lt_succ_of_le (show cnt ev 1 + cnt ev 0 ≤ m by omega))⟩, ⟨rfl, rfl⟩, ⟨h0.symm, h1.symm⟩⟩
        · rintro ⟨⟨a, b⟩, _, ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
          exact ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
      · intro ab1 _ ab2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨ev, od⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        apply hne; ext
        · exact h1.1.1.symm.trans h2.1.1
        · exact heq_of_eq (h1.1.2.symm.trans h2.1.2)
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun ab _ => by rw [Finset.card_product, sq]
  rw [hfib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at ha hb
  rw [card_cnt_eq m a b (by omega)]

/-! ### Part 3: Vandermonde identity to A002893 and WZ 3-term recurrence -/

private lemma trinom_eq_a002893 (m : ℕ) :
    (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
        (m.factorial / (a.factorial * b.factorial * (m - a - b).factorial)) ^ 2) = a002893 m := by
  have hfact : ∀ a b : ℕ, a ≤ m → b ≤ m - a →
      m.factorial / (a.factorial * b.factorial * (m - a - b).factorial) =
      m.choose a * (m - a).choose b := by
    intro a b ha hb
    rw [Nat.choose_eq_factorial_div_factorial ha, Nat.choose_eq_factorial_div_factorial hb]
    have hd1 := Nat.factorial_mul_factorial_dvd_factorial ha
    have hd2 := Nat.factorial_mul_factorial_dvd_factorial hb
    have hpos : 0 < a.factorial * b.factorial * (m - a - b).factorial := by positivity
    have hpos2 : 0 < (m - a).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.div_mul_cancel (by
      rw [show a.factorial * b.factorial * (m - a - b).factorial = a.factorial * (b.factorial * (m - a - b).factorial) by ring]
      exact dvd_trans (Nat.mul_dvd_mul_left _ hd2) hd1)]
    apply Nat.eq_of_mul_eq_mul_right hpos2
    have e1 := Nat.div_mul_cancel hd1
    have e2 := Nat.div_mul_cancel hd2
    nlinarith
  have hvand : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1), n.choose b ^ 2 = (2 * n).choose n := by
    intro n
    have h := Nat.add_choose_eq n n n
    rw [show n + n = 2 * n by ring] at h
    rw [h]
    have hrew : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 * n.choose ij.2 =
        ∑ b ∈ Finset.range (n + 1), n.choose b * n.choose (n - b) :=
      Finset.sum_bij (fun ij _ => ij.1)
        (fun ij h => Finset.mem_range.mpr (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at h; omega))
        (fun a ha b hb h => by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
          exact Prod.ext h (by omega))
        (fun b hb => by
          rw [Finset.mem_range] at hb
          exact ⟨(b, n - b), Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.le_of_lt_succ hb)), rfl⟩)
        (fun ij h => by
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
          rw [show n - ij.1 = ij.2 by omega])
    rw [hrew]
    refine Finset.sum_congr rfl fun b hb => by
      rw [Finset.mem_range] at hb
      rw [Nat.choose_symm (by omega : b ≤ n), sq]
  calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
          (m.factorial / (a.factorial * b.factorial * (m - a - b).factorial)) ^ 2
      = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
          m.choose a ^ 2 * (m - a).choose b ^ 2 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_range] at ha
            rw [show m + 1 - a = m - a + 1 by omega]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.mem_range] at hb
            rw [hfact a b (by omega) (by omega), mul_pow]
    _ = ∑ a ∈ Finset.range (m + 1), m.choose a ^ 2 * (2 * (m - a)).choose (m - a) := by
          refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hvand]
    _ = a002893 m := by
          unfold a002893
          refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
          · intro a1 h1 a2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro a ha; rw [Finset.mem_range] at ha; rw [Nat.choose_symm (by omega : a ≤ m)]

private lemma a002893_recurrence (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ 2 * a002893 (m + 1) + 9 * m ^ 2 * a002893 (m - 1) =
      (10 * m ^ 2 + 10 * m + 3) * a002893 m := by
  -- Exact WZ certificate over ℤ:
  -- R(m, j) = G(m, j + 1) - G(m, j), where G(m, j) = (2j - 1)(6j - 8m - 8) F(m, j - 1)
  let F : ℕ → ℕ → ℤ := fun n j => (n.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)
  let G : ℕ → ℤ := fun j =>
    if j = 0 then 0 else ((2 * (j : ℤ) - 1) * (6 * (j : ℤ) - 8 * (m : ℤ) - 8)) * F m (j - 1)
  have hWZ : ∀ j ∈ Finset.range (m + 2),
      ((m + 1 : ℤ) ^ 2 * F (m + 1) j - (10 * (m : ℤ) ^ 2 + 10 * m + 3) * F m j +
        9 * (m : ℤ) ^ 2 * F (m - 1) j) = G (j + 1) - G j := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [F, G, Nat.choose_zero_right, Nat.mul_zero, Nat.cast_one, one_pow, mul_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, sub_zero]
      ring
    · have hjp : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      by_cases hjm1 : j = m + 1
      · subst hjm1
        simp only [G, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          F, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : m - 1 < m + 1),
          Nat.cast_zero, zero_pow two_ne_zero, zero_mul, mul_zero, sub_zero, add_zero, Nat.cast_one, one_pow, one_mul]
        have hcat : (2 * (m + 1)).choose (m + 1) * (m + 1) = (2 * m).choose m * (2 * (2 * m + 1)) := by
          have hA := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
          have hB := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hA
          rw [show 2 * m - m = m by omega] at hB
          have hf1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hpos : 0 < (m + 1).factorial * m.factorial := by positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc (2 * (m + 1)).choose (m + 1) * (m + 1) * ((m + 1).factorial * m.factorial)
              = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * ((m + 1) * m.factorial) := by ring
            _ = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by rw [hf2]
            _ = (2 * (m + 1)).factorial := hA
            _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hf1
            _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [hB]
            _ = (2 * m).choose m * (2 * (2 * m + 1)) * ((m + 1) * m.factorial * m.factorial) := by ring
            _ = (2 * m).choose m * (2 * (2 * m + 1)) * ((m + 1).factorial * m.factorial) := by rw [hf2]
        have hcatZ : ((2 * (m + 1)).choose (m + 1) : ℤ) * ((m : ℤ) + 1) =
            ((2 * m).choose m : ℤ) * (2 * (2 * (m : ℤ) + 1)) := by exact_mod_cast hcat
        have hmul := congrArg (· * ((m : ℤ) + 1)) hcatZ
        push_cast at hmul ⊢
        linear_combination hmul
      · have hjm : j ≤ m := by omega
        have hch1 : ((m + 1).choose j : ℤ) * ((m : ℤ) + 1 - j) = ((m : ℤ) + 1) * (m.choose j : ℤ) := by
          have hnat : (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
            have hA := Nat.choose_mul_factorial_mul_factorial (show j ≤ m + 1 by omega)
            have hB := Nat.choose_mul_factorial_mul_factorial hjm
            have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
            have hf2 : (m + 1 - j).factorial = (m + 1 - j) * (m - j).factorial := by
              rw [show m + 1 - j = (m - j) + 1 by omega, Nat.factorial_succ]
            have hpos : 0 < j.factorial * (m - j).factorial := by positivity
            apply Nat.eq_of_mul_eq_mul_right hpos
            calc (m + 1).choose j * (m + 1 - j) * (j.factorial * (m - j).factorial)
                = (m + 1).choose j * j.factorial * ((m + 1 - j) * (m - j).factorial) := by ring
              _ = (m + 1).choose j * j.factorial * (m + 1 - j).factorial := by rw [hf2]
              _ = (m + 1).factorial := hA
              _ = (m + 1) * m.factorial := hf1
              _ = (m + 1) * (m.choose j * j.factorial * (m - j).factorial) := by rw [hB]
              _ = (m + 1) * m.choose j * (j.factorial * (m - j).factorial) := by ring
          have hZ : ((m + 1).choose j : ℤ) * ((m + 1 - j : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m.choose j : ℤ) := by
            exact_mod_cast hnat
          push_cast [Nat.cast_sub (by omega : j ≤ m + 1)] at hZ; exact hZ
        -- Express F(m, j), F(m+1, j), F(m-1, j) as rational multiples of F(m, j-1)!
        have hch_prev : (m.choose j : ℤ) * (j : ℤ) = (m.choose (j - 1) : ℤ) * ((m : ℤ) - j + 1) := by
          have h := Nat.choose_succ_right_eq m (j - 1)
          rw [show j - 1 + 1 = j by omega] at h
          have hZ : (m.choose j : ℤ) * (j : ℤ) = (m.choose (j - 1) : ℤ) * ((m - (j - 1) : ℕ) : ℤ) := by
            exact_mod_cast h
          rw [Nat.cast_sub (by omega : j - 1 ≤ m), Nat.cast_sub hjp, Nat.cast_one] at hZ
          ring_nf at hZ ⊢; exact hZ
        have hch_m1 : ((m - 1).choose j : ℤ) * (m : ℤ) = (m.choose j : ℤ) * ((m : ℤ) - j) := by
          by_cases hje : j = m
          · subst hje; simp [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
          · have hnat : m * (m - 1).choose j = m.choose j * (m - j) := by
              have h3 := Nat.choose_mul_factorial_mul_factorial (show j ≤ m - 1 by omega)
              have h4 := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
              have hf1 : m.factorial = m * (m - 1).factorial := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
                rw [show m - 1 + 1 = m by omega]
              have hf2 : (m - j).factorial = (m - j) * (m - 1 - j).factorial := by
                conv_lhs => rw [show m - j = (m - 1 - j) + 1 by omega, Nat.factorial_succ]
                rw [show m - 1 - j + 1 = m - j by omega]
              have hpos : 0 < j.factorial * (m - 1 - j).factorial := by positivity
              apply Nat.eq_of_mul_eq_mul_right hpos
              calc m * (m - 1).choose j * (j.factorial * (m - 1 - j).factorial)
                  = m * ((m - 1).choose j * j.factorial * (m - 1 - j).factorial) := by ring
                _ = m * (m - 1).factorial := by rw [show m - 1 - j = (m - 1) - j by omega, h3]
                _ = m.factorial := hf1.symm
                _ = m.choose j * j.factorial * (m - j).factorial := h4.symm
                _ = m.choose j * j.factorial * ((m - j) * (m - 1 - j).factorial) := by rw [hf2]
                _ = m.choose j * (m - j) * (j.factorial * (m - 1 - j).factorial) := by ring
            have := congrArg (Nat.cast (R := ℤ)) hnat
            push_cast [Nat.cast_sub hjm] at this; linarith
        have hcat_j : ((2 * j).choose j : ℤ) * (j : ℤ) = ((2 * (j - 1)).choose (j - 1) : ℤ) * (2 * (2 * (j : ℤ) - 1)) := by
          -- direct factorial identity
          have hnat : (2 * j).choose j * j = (2 * (j - 1)).choose (j - 1) * (2 * (2 * j - 1)) := by
            have _ := hjp
            have hA := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
            have hB := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ 2 * (j - 1) by omega)
            rw [show 2 * j - j = j by omega] at hA
            rw [show 2 * (j - 1) - (j - 1) = j - 1 by omega] at hB
            have hf1 : (2 * j).factorial = (2 * j) * (2 * j - 1) * (2 * (j - 1)).factorial := by
              conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, Nat.factorial_succ]
              conv_lhs => arg 2; rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega, Nat.factorial_succ]
              rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega, show 2 * j - 1 + 1 = 2 * j by omega]; ring
            have hf2 : j.factorial = j * (j - 1).factorial := by
              conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.factorial_succ]
              rw [show j - 1 + 1 = j by omega]
            have hpos : 0 < j.factorial * (j - 1).factorial := by positivity
            apply Nat.eq_of_mul_eq_mul_right hpos
            calc (2 * j).choose j * j * (j.factorial * (j - 1).factorial)
                = (2 * j).choose j * j.factorial * (j * (j - 1).factorial) := by ring
              _ = (2 * j).choose j * j.factorial * j.factorial := by rw [hf2]
              _ = (2 * j).factorial := hA
              _ = (2 * j) * (2 * j - 1) * (2 * (j - 1)).factorial := hf1
              _ = (2 * j) * (2 * j - 1) * ((2 * (j - 1)).choose (j - 1) * (j - 1).factorial * (j - 1).factorial) := by rw [hB]
              _ = (2 * (j - 1)).choose (j - 1) * (2 * (2 * j - 1)) * (j * (j - 1).factorial * (j - 1).factorial) := by ring
              _ = (2 * (j - 1)).choose (j - 1) * (2 * (2 * j - 1)) * (j.factorial * (j - 1).factorial) := by rw [hf2]
          have := congrArg (Nat.cast (R := ℤ)) hnat
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at this; linarith
        -- Multiply the WZ identity by j^3 * (m+1-j)^2 ≠ 0 and close with linear_combination!
        have hnz : ((j : ℤ) ^ 3 * ((m : ℤ) + 1 - j) ^ 2) ≠ 0 := by
          have : (j : ℤ) ≠ 0 := by exact_mod_cast hj0
          have : (m : ℤ) + 1 - j ≠ 0 := by omega
          positivity
        apply mul_right_cancel₀ hnz
        simp only [G, hj0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        simp only [F, Nat.cast_add, Nat.cast_one]
        have hch1_sq : ((m + 1).choose j : ℤ) ^ 2 * ((m : ℤ) + 1 - j) ^ 2 =
            ((m : ℤ) + 1) ^ 2 * (m.choose j : ℤ) ^ 2 := by
          have := congrArg (· ^ 2) hch1; nlinarith
        have hch_m1_sq : (m : ℤ) ^ 2 * ((m - 1).choose j : ℤ) ^ 2 =
            (m.choose j : ℤ) ^ 2 * ((m : ℤ) - j) ^ 2 := by
          have := congrArg (· ^ 2) hch_m1; nlinarith
        have hprev_sq : (m.choose (j - 1) : ℤ) ^ 2 * ((m : ℤ) - j + 1) ^ 2 =
            (m.choose j : ℤ) ^ 2 * (j : ℤ) ^ 2 := by
          have := congrArg (· ^ 2) hch_prev; nlinarith
        have hRHS_rew : ((m.choose (j - 1) : ℤ) ^ 2 * ((2 * (j - 1)).choose (j - 1) : ℤ)) *
            (2 * (2 * (j : ℤ) - 1) * ((m : ℤ) + 1 - j) ^ 2) =
            ((m.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) * (j : ℤ) ^ 3 := by
          calc ((m.choose (j - 1) : ℤ) ^ 2 * ((2 * (j - 1)).choose (j - 1) : ℤ)) *
                  (2 * (2 * (j : ℤ) - 1) * ((m : ℤ) + 1 - j) ^ 2)
              = ((m.choose (j - 1) : ℤ) ^ 2 * ((m : ℤ) - j + 1) ^ 2) *
                  (((2 * (j - 1)).choose (j - 1) : ℤ) * (2 * (2 * (j : ℤ) - 1))) := by ring
            _ = ((m.choose j : ℤ) ^ 2 * (j : ℤ) ^ 2) * (((2 * j).choose j : ℤ) * (j : ℤ)) := by
                  rw [hprev_sq, ← hcat_j]
            _ = ((m.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) * (j : ℤ) ^ 3 := by ring
        have hlhs_simp : ((m + 1 : ℤ) ^ 2 * (((m + 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) -
            (10 * (m : ℤ) ^ 2 + 10 * m + 3) * ((m.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) +
            9 * (m : ℤ) ^ 2 * (((m - 1).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ))) *
            ((j : ℤ) ^ 3 * ((m : ℤ) + 1 - j) ^ 2) =
            ((m.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ)) * (j : ℤ) ^ 3 *
              (((m : ℤ) + 1) ^ 4 - (10 * (m : ℤ) ^ 2 + 10 * m + 3) * ((m : ℤ) + 1 - j) ^ 2 +
               9 * ((m : ℤ) - j) ^ 2 * ((m : ℤ) + 1 - j) ^ 2) := by
          linear_combination ((m + 1 : ℤ) ^ 2 * ((2 * j).choose j : ℤ) * (j : ℤ) ^ 3) * hch1_sq +
            (9 * ((2 * j).choose j : ℤ) * (j : ℤ) ^ 3 * ((m : ℤ) + 1 - j) ^ 2) * hch_m1_sq
        rw [hlhs_simp]
        have hrhs_simp : ((2 * (j : ℤ) - 1) * (6 * (j : ℤ) - 8 * (m : ℤ) - 8)) *
            ((m.choose (j - 1) : ℤ) ^ 2 * ((2 * (j - 1)).choose (j - 1) : ℤ)) *
            ((j : ℤ) ^ 3 * ((m : ℤ) + 1 - j) ^ 2) =
            (3 * (j : ℤ) - 4 * (m : ℤ) - 4) * (j : ℤ) ^ 3 *
            (((m.choose (j - 1) : ℤ) ^ 2 * ((2 * (j - 1)).choose (j - 1) : ℤ)) *
              (2 * (2 * (j : ℤ) - 1) * ((m : ℤ) + 1 - j) ^ 2)) := by ring
        rw [sub_mul, hrhs_simp, hRHS_rew]
        ring
  have hsum := Finset.sum_congr rfl hWZ
  rw [Finset.sum_range_sub G (m + 2)] at hsum
  have hG0 : G 0 = 0 := by simp [G]
  have hGend : G (m + 2) = 0 := by
    simp only [G, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, F,
      Nat.add_sub_cancel]
    have : m.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]
  rw [hG0, hGend, sub_self] at hsum
  have hs1 : ∑ j ∈ Finset.range (m + 2), F (m + 1) j = (a002893 (m + 1) : ℤ) := by
    simp [a002893, F]
  have hs2 : ∑ j ∈ Finset.range (m + 2), F m j = (a002893 m : ℤ) := by
    rw [Finset.sum_range_succ, show F m (m + 1) = 0 by simp [F, Nat.choose_eq_zero_of_lt (by omega : m < m + 1)], add_zero]
    simp [a002893, F]
  have hs3 : ∑ j ∈ Finset.range (m + 2), F (m - 1) j = (a002893 (m - 1) : ℤ) := by
    rw [Finset.sum_range_succ, show F (m - 1) (m + 1) = 0 by simp [F, Nat.choose_eq_zero_of_lt (by omega : m - 1 < m + 1)], add_zero]
    rw [show m + 1 = (m - 1) + 2 by omega, Finset.sum_range_succ,
      show F (m - 1) (m - 1 + 1) = 0 by simp [F, Nat.choose_eq_zero_of_lt (by omega : m - 1 < m - 1 + 1)], add_zero]
    simp [a002893, F]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hs1, hs2, hs3] at hsum
  have hZ : ((m : ℤ) + 1) ^ 2 * a002893 (m + 1) + 9 * (m : ℤ) ^ 2 * a002893 (m - 1) =
      (10 * (m : ℤ) ^ 2 + 10 * m + 3) * a002893 m := by linarith
  exact_mod_cast hZ

/-! ### Part 4: Parent `k = 2` (`DihedralGroup 3`) generating function -/

private def wc2 (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  ((Finset.univ : Finset (Fin N → Fin 2)).filter fun w =>
    (List.ofFn fun i => gen2 (w i)).prod = g).card

private lemma wc2_step (N : ℕ) (g : DihedralGroup 3) :
    wc2 (N + 1) g = wc2 N ((gen2 0)⁻¹ * g) + wc2 N ((gen2 1)⁻¹ * g) := by
  unfold wc2
  let S0 := (Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter fun w =>
    (List.ofFn fun i => gen2 (w i)).prod = g ∧ w 0 = 0
  let S1 := (Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter fun w =>
    (List.ofFn fun i => gen2 (w i)).prod = g ∧ w 0 = 1
  have hunion : ((Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter fun w =>
      (List.ofFn fun i => gen2 (w i)).prod = g) = S0 ∪ S1 := by
    ext w; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; generalize h0 : w 0 = c; fin_cases c <;> [exact Or.inl ⟨h, by simpa using h0⟩; exact Or.inr ⟨h, by simpa using h0⟩]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1
    rw [h0.2.2] at h1; exact absurd h1.2.2 (by decide)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard : ∀ c : Fin 2,
      ((Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter fun w =>
        (List.ofFn fun i => gen2 (w i)).prod = g ∧ w 0 = c).card =
      ((Finset.univ : Finset (Fin N → Fin 2)).filter fun v =>
        (List.ofFn fun i => gen2 (v i)).prod = (gen2 c)⁻¹ * g).card := by
    intro c
    refine Finset.card_bij (fun w _ i => w i.succ) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [List.ofFn_succ, List.prod_cons, hw.2] at hw
      exact eq_inv_mul_of_mul_eq hw.1
    · intro w1 h1 w2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      ext i; refine Fin.cases ?_ ?_ i
      · exact congrArg Fin.val (h1.2.trans h2.2.symm)
      · intro j; exact congrArg Fin.val (congrFun heq j)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨Fin.cons c v, ?_, by ext j; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
      rw [List.ofFn_succ, List.prod_cons]; simp [hv]
  exact congrArg₂ (· + ·) (hcard 0) (hcard 1)

private lemma wc2_values (N : ℕ) :
    (∀ m, N = 2 * m →
      3 * wc2 N 1 = 4 ^ m + 2 ∧
      3 * wc2 N (DihedralGroup.r 1) = 4 ^ m - 1 ∧
      3 * wc2 N (DihedralGroup.r 2) = 4 ^ m - 1 ∧
      wc2 N (DihedralGroup.sr 0) = 0 ∧
      wc2 N (DihedralGroup.sr 1) = 0 ∧
      wc2 N (DihedralGroup.sr 2) = 0) ∧
    (∀ m, N = 2 * m + 1 →
      wc2 N 1 = 0 ∧
      wc2 N (DihedralGroup.r 1) = 0 ∧
      wc2 N (DihedralGroup.r 2) = 0 ∧
      3 * wc2 N (DihedralGroup.sr 0) = 2 * 4 ^ m + 1 ∧
      3 * wc2 N (DihedralGroup.sr 1) = 2 * 4 ^ m + 1 ∧
      3 * wc2 N (DihedralGroup.sr 2) = 2 * 4 ^ m - 2) := by
  induction N with
  | zero =>
    refine ⟨?_, fun m hm => by omega⟩
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0]
    decide
  | succ N ih =>
    obtain ⟨ihE, ihO⟩ := ih
    by_cases he : N % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
      obtain ⟨h1, hr1, hr2, hs0, hs1, hs2⟩ := ihE m rfl
      refine ⟨fun m' hm' => by omega, fun m' hm' => ?_⟩
      have hm'eq : m' = m := by omega
      rw [hm'eq]
      have s1 : wc2 (2 * m + 1) 1 = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * 1 = DihedralGroup.sr 0 by decide, show (gen2 1)⁻¹ * 1 = DihedralGroup.sr 1 by decide, hs0, hs1]
      have sr1 : wc2 (2 * m + 1) (DihedralGroup.r 1) = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 1 by decide, show (gen2 1)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 2 by decide, hs1, hs2]
      have sr2 : wc2 (2 * m + 1) (DihedralGroup.r 2) = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 2 by decide, show (gen2 1)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 0 by decide, hs2, hs0]
      have ss0 : 3 * wc2 (2 * m + 1) (DihedralGroup.sr 0) = 2 * 4 ^ m + 1 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 0 = (1 : DihedralGroup 3) by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 0 = DihedralGroup.r 2 by decide]
        have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        omega
      have ss1 : 3 * wc2 (2 * m + 1) (DihedralGroup.sr 1) = 2 * 4 ^ m + 1 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 1 = DihedralGroup.r 1 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 1 = (1 : DihedralGroup 3) by decide]
        have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        omega
      have ss2 : 3 * wc2 (2 * m + 1) (DihedralGroup.sr 2) = 2 * 4 ^ m - 2 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 2 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 1 by decide]
        have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
        omega
      exact ⟨s1, sr1, sr2, ss0, ss1, ss2⟩
    · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m + 1 := ⟨N / 2, by omega⟩
      obtain ⟨h1, hr1, hr2, hs0, hs1, hs2⟩ := ihO m rfl
      refine ⟨fun m' hm' => ?_, fun m' hm' => by omega⟩
      have hm'eq : m' = m + 1 := by omega
      rw [hm'eq]
      have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      have e1 : 3 * wc2 (2 * m + 1 + 1) 1 = 4 ^ (m + 1) + 2 := by
        rw [wc2_step, show (gen2 0)⁻¹ * 1 = DihedralGroup.sr 0 by decide,
          show (gen2 1)⁻¹ * 1 = DihedralGroup.sr 1 by decide, pow_succ]; omega
      have er1 : 3 * wc2 (2 * m + 1 + 1) (DihedralGroup.r 1) = 4 ^ (m + 1) - 1 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 1 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.r 1 = DihedralGroup.sr 2 by decide, pow_succ]; omega
      have er2 : 3 * wc2 (2 * m + 1 + 1) (DihedralGroup.r 2) = 4 ^ (m + 1) - 1 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 2 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.r 2 = DihedralGroup.sr 0 by decide, pow_succ]; omega
      have es0 : wc2 (2 * m + 1 + 1) (DihedralGroup.sr 0) = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 0 = (1 : DihedralGroup 3) by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 0 = DihedralGroup.r 2 by decide]; omega
      have es1 : wc2 (2 * m + 1 + 1) (DihedralGroup.sr 1) = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 1 = DihedralGroup.r 1 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 1 = (1 : DihedralGroup 3) by decide]; omega
      have es2 : wc2 (2 * m + 1 + 1) (DihedralGroup.sr 2) = 0 := by
        rw [wc2_step, show (gen2 0)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 2 by decide,
          show (gen2 1)⁻¹ * DihedralGroup.sr 2 = DihedralGroup.r 1 by decide]; omega
      exact ⟨e1, er1, er2, es0, es1, es2⟩

private lemma k2_gf :
    (PowerSeries.mk fun N : ℕ => ((wc2 N 1 : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by
  have hu1 : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hu4 : IsUnit (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hmul : ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)) *
      (PowerSeries.mk fun N : ℕ => ((wc2 N 1 : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) * (2 * (1 - 4 * X ^ 2) + (1 - X ^ 2)) := by
    ext N
    have hL : coeff N (((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)) *
        (PowerSeries.mk fun k : ℕ => ((wc2 k 1 : ℕ) : ℚ))) =
        ((wc2 N 1 : ℕ) : ℚ) - (if 2 ≤ N then 5 * ((wc2 (N - 2) 1 : ℕ) : ℚ) else 0) +
          (if 4 ≤ N then 4 * ((wc2 (N - 4) 1 : ℕ) : ℚ) else 0) := by
      have h4 : (4 : PowerSeries ℚ) = C 4 := by rw [map_ofNat]
      have h5 : (5 : PowerSeries ℚ) = C 5 := by rw [map_ofNat]
      rw [show (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) =
          1 - C 5 * X ^ 2 + C 4 * X ^ 4 by rw [← h4, ← h5]; ring]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub]
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ 2), coeff_mul_X_pow']
      rw [mul_assoc, coeff_C_mul, mul_comm (X ^ 4), coeff_mul_X_pow']
      simp only [coeff_mk]
      split_ifs <;> ring
    rw [hL]
    have hR : coeff N (C (1 / 3 : ℚ) * (2 * (1 - 4 * X ^ 2) + (1 - X ^ 2))) =
        if N = 0 then 1 else if N = 2 then -3 else 0 := by
      have heq : C (1 / 3 : ℚ) * (2 * (1 - 4 * (X : PowerSeries ℚ) ^ 2) + (1 - X ^ 2)) =
          1 - C 3 * X ^ 2 := by
        have h2 : (2 : PowerSeries ℚ) = C 2 := by rw [map_ofNat]
        have h3 : (3 : PowerSeries ℚ) = C 3 := by rw [map_ofNat]
        have h4 : (4 : PowerSeries ℚ) = C 4 := by rw [map_ofNat]
        rw [h2, h4]
        rw [show (1 - C 3 * X ^ 2 : PowerSeries ℚ) = C (1 : ℚ) - C (3 : ℚ) * X ^ 2 by rw [map_one]]
        rw [show (C (1 / 3 : ℚ) * (C 2 * (1 - C 4 * X ^ 2) + (1 - X ^ 2)) : PowerSeries ℚ) =
            (C (1 / 3 : ℚ) * (C 2 + 1)) - (C (1 / 3 : ℚ) * (C 2 * C 4 + 1)) * X ^ 2 by ring]
        congr 1
        · rw [← map_one (C (R := ℚ)), ← map_add, ← map_mul]; norm_num
        · congr 1; rw [← map_one (C (R := ℚ)), ← map_mul, ← map_add, ← map_mul]; norm_num
      rw [heq, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
      split_ifs <;> first | (norm_num; done) | omega
    rw [hR]
    rcases N with _ | _ | _ | _ | N
    · have h0 := ((wc2_values 0).1 0 rfl).1; norm_num at h0 ⊢; exact_mod_cast (by omega : wc2 0 1 = 1)
    · have h1 := ((wc2_values 1).2 0 rfl).1; simp [h1]
    · have h0 := ((wc2_values 0).1 0 rfl).1
      have h2 := ((wc2_values 2).1 1 rfl).1
      have h0' : (wc2 0 1 : ℚ) = 1 := by exact_mod_cast (by omega : wc2 0 1 = 1)
      have h2' : (wc2 2 1 : ℚ) = 2 := by exact_mod_cast (by omega : wc2 2 1 = 2)
      norm_num [h0', h2']
    · have h1 := ((wc2_values 1).2 0 rfl).1
      have h3 := ((wc2_values 3).2 1 rfl).1
      norm_num [h1, h3]
    · by_cases he : N % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
        have ha : (3 : ℚ) * wc2 (2 * m) 1 = 4 ^ m + 2 := by exact_mod_cast ((wc2_values (2 * m)).1 m rfl).1
        have hb : (3 : ℚ) * wc2 (2 * m + 2) 1 = 4 ^ (m + 1) + 2 := by exact_mod_cast ((wc2_values (2 * m + 2)).1 (m + 1) (by omega)).1
        have hc : (3 : ℚ) * wc2 (2 * m + 4) 1 = 4 ^ (m + 2) + 2 := by exact_mod_cast ((wc2_values (2 * m + 4)).1 (m + 2) (by omega)).1
        have hsub2 : 2 * m + 4 - 2 = 2 * m + 2 := by omega
        have hsub4 : 2 * m + 4 - 4 = 2 * m := by omega
        have h41 : 4 ^ (m + 1) = (4 : ℚ) * 4 ^ m := by ring
        have h42 : 4 ^ (m + 2) = (16 : ℚ) * 4 ^ m := by ring
        simp only [show 2 ≤ 2 * m + 4 by omega, show 4 ≤ 2 * m + 4 by omega, ↓reduceIte,
          show 2 * m + 4 ≠ 0 by omega, show 2 * m + 4 ≠ 2 by omega, hsub2, hsub4]
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m + 1 := ⟨N / 2, by omega⟩
        have ha := ((wc2_values (2 * m + 1)).2 m rfl).1
        have hb := ((wc2_values (2 * m + 3)).2 (m + 1) (by omega)).1
        have hc := ((wc2_values (2 * m + 5)).2 (m + 2) (by omega)).1
        have hsub2 : 2 * m + 1 + 4 - 2 = 2 * m + 3 := by omega
        have hsub4 : 2 * m + 1 + 4 - 4 = 2 * m + 1 := by omega
        have h5 : 2 * m + 1 + 4 = 2 * m + 5 := by omega
        simp only [show 2 ≤ 2 * m + 1 + 4 by omega, show 4 ≤ 2 * m + 1 + 4 by omega, ↓reduceIte,
          show 2 * m + 1 + 4 ≠ 0 by omega, show 2 * m + 1 + 4 ≠ 2 by omega, hsub2, hsub4, h5, ha, hb, hc]
        norm_num
  have hRHS : ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)) *
      (C (1 / 3 : ℚ) * (2 * (1 - X ^ 2)⁻¹ + (1 - 4 * X ^ 2)⁻¹)) =
      C (1 / 3 : ℚ) * (2 * (1 - 4 * X ^ 2) + (1 - X ^ 2)) := by
    have i1 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - X ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    have i4 : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * (1 - 4 * X ^ 2)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    linear_combination C (1 / 3 : ℚ) * (2 * (1 - 4 * X ^ 2) * i1 + (1 - X ^ 2) * i4)
  exact (hu1.mul hu4).mul_left_cancel (hmul.trans hRHS.symm)

end OMA.P_mo_327692_c2

theorem OMA.solution : type_of% @OMA.S_mo_327692_c2.main := by
  refine ⟨OMA.P_mo_327692_c2.wordCount3_odd,
    OMA.P_mo_327692_c2.wordCount3_even_trinom,
    fun m => (OMA.P_mo_327692_c2.wordCount3_even_trinom m).trans (OMA.P_mo_327692_c2.trinom_eq_a002893 m),
    fun m hm => by
      simp only [(OMA.P_mo_327692_c2.wordCount3_even_trinom _).trans (OMA.P_mo_327692_c2.trinom_eq_a002893 _)]
      exact OMA.P_mo_327692_c2.a002893_recurrence m hm,
    OMA.P_mo_327692_c2.k2_gf⟩
