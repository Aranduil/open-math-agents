import OMAStatements.S_oeis_a300617

-- Credit: @HBreitkreutz
-- Credit: @matteson (shorter proof #140415)
-- Credit: @StarrySky123123 (Euler derivative and coefficient simplification)
-- Source: https://oeis.org/A300617 (Paul D. Hanna)
namespace OMA.A300617Proof

open OMA.S_oeis_a300617 (expMultiple)

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The Euler derivative multiplies the coefficient in degree n by n. -/
noncomputable def D (f : R⟦X⟧) : R⟦X⟧ :=
  X * derivative R f

lemma cd (f : R⟦X⟧) (n : ℕ) :
    coeff n (D f) = (n : R) * coeff n f := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma dm (f g : R⟦X⟧) :
    D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

lemma ez (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff 0 (expMultiple g n) = 1 := by
  have ht : constantCoeff (C (n : ℚ) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma de (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    D (expMultiple g n) = C (n : ℚ) * (D g * expMultiple g n) := by
  have hs : HasSubst (C (n : ℚ) * g) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  unfold D expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

/-- Formal integration by parts at a fixed positive degree. -/
lemma parts (f e q : ℚ⟦X⟧) (n : ℕ)
    (he : D e = C (n : ℚ) * (q * e)) :
    coeff n (D f * e) = (n : ℚ) * coeff n (f * (1 - q) * e) := by
  have h := cd (f * e) n
  rw [dm, map_add, he,
    mul_left_comm f (C _), ← mul_assoc f,
    coeff_C_mul] at h
  rw [show f * (1 - q) * e = f * e - f * q * e by ring, map_sub]
  linear_combination h

/-- Over any domain, arbitrary weights with nonzero constant terms suffice.
The lowest nonzero coefficient cannot disappear in the corresponding product. -/
lemma diagonal_vanish [IsDomain R] (f : R⟦X⟧) (e : ℕ → R⟦X⟧)
    (he : ∀ n, coeff 0 (e n) ≠ 0) (hf : ∀ n, coeff n (f * e n) = 0) :
    f = 0 := by
  by_contra h
  let n := f.order.toNat
  have hz : (e n).order = ↑(0 : ℕ) :=
    order_eq_nat.mpr ⟨he n, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have ht : (f * e n).order = ↑n := by
    rw [order_mul, hz, Nat.cast_zero, add_zero]
    exact (ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr h)).symm
  exact (order_eq_nat.mp ht).1 (hf n)

/-- The defining expMultiple identities force the second differential equation,
given the first one. -/
lemma flow (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - D g) * v = X)
    (hsource : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    D v = (1 - D g) * g := by
  apply sub_eq_zero.mp
  apply diagonal_vanish _ (expMultiple g) (fun n => by rw [ez g hg]; exact one_ne_zero)
  rintro (_|k)
  · simp [D,hg]
  · have he := de g hg (k+1)
    have hv := parts v _ _ _ he
    have hd := cd (expMultiple g (k+1)) (k+1)
    rw [he,coeff_C_mul] at hd
    have hn : ((k+1:ℕ):ℚ) ≠ 0 := by positivity
    rw [mul_comm v,hx,coeff_succ_X_mul] at hv
    rw [sub_mul,map_sub,sub_eq_zero,mul_comm (1-D g) g]
    apply mul_left_cancel₀ hn
    rw [← parts g _ _ _ he,mul_left_cancel₀ hn hd,hv,hsource _ (by omega),Nat.add_sub_cancel]
    ring

abbrev Z : Subring ℚ := (Int.castRingHom ℚ).range

lemma prodZ (f h : ℚ⟦X⟧)
    (hf : ∀ i, coeff i f ∈ Z) (hh : ∀ j, coeff j h ∈ Z) (n : ℕ) :
    coeff n (f * h) ∈ Z := by
  rw [coeff_mul]
  exact Z.sum_mem fun ⟨i, j⟩ _ => Z.mul_mem (hf i) (hh j)

lemma lower (f h : ℚ⟦X⟧) (n : ℕ)
    (f0 : coeff 0 f = 0) (h0 : coeff 0 h = 0)
    (hf : ∀ i < n, coeff i f ∈ Z) (hh : ∀ j < n, coeff j h ∈ Z) :
    coeff n (f * h) ∈ Z := by
  rw [coeff_mul]
  apply Z.sum_mem
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := by simpa using hij
  change coeff i f * coeff j h ∈ Z
  by_cases hi : i = 0
  · simp [hi, f0]
  by_cases hj : j = 0
  · simp [hj, h0]
  exact Z.mul_mem (hf _ (by omega)) (hh _ (by omega))

lemma whole (g v : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hx : (1 - D g) * v = X) (hv : D v = (1 - D g) * g) :
    ∀ n, coeff n v ∈ Z ∧ coeff n g ∈ Z := by
  have hg0 : coeff 0 g = 0 := by simpa using hg
  have h0 := congrArg constantCoeff hx
  have hv0 : coeff 0 v = 0 := by simpa [D, coeff_zero_eq_constantCoeff] using h0
  have hq0 : coeff 0 (D g) = 0 := by simp [cd]
  have vr : v = X + D g * v := by linear_combination hx
  have gr : g = D v + D g * g := by linear_combination -hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have dq : ∀ j < n, coeff j (D g) ∈ Z := by
      intro j hj
      rw [cd]
      exact Z.mul_mem (natCast_mem Z j) (ih j hj).2
    have vi : coeff n v ∈ Z := by
      rw [congrArg (coeff n) vr, map_add]
      exact Z.add_mem (by simp [coeff_X];split <;> simp) (lower _ _ n hq0 hv0 dq fun j hj => (ih j hj).1)
    refine ⟨vi, ?_⟩
    rw [congrArg (coeff n) gr, map_add, cd]
    exact Z.add_mem (Z.mul_mem (natCast_mem Z n) vi)
      (lower _ _ n hq0 hg0 dq fun j hj => (ih j hj).2)

/-- For every rational series satisfying the OEIS expMultiple identity,
each positive-degree coefficient is an integral multiple of its triangular number. -/
theorem source_integrality (g : ℚ⟦X⟧) (hg : constantCoeff g = 0)
    (hs : ∀ n : ℕ, 0 < n → coeff n (expMultiple g n) =
      (n : ℚ) ^ 2 * coeff (n - 1) (expMultiple g n)) :
    ∀ n : ℕ, 0 < n → ∃ b : ℤ, coeff n g = (b : ℚ) ∧
      ((n * (n + 1) / 2 : ℕ) : ℤ) ∣ b := by
  let v := X * (1-D g)⁻¹
  have hx : (1-D g)*v = X := by
    unfold v
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [D]),mul_one]
  have hv := flow g v hg hx hs
  have z := whole g v hg hx hv
  intro n hn
  have z₁ := fun j => (z j).1
  have z₂ := fun j => (z j).2
  -- The two Euler derivatives have the same coefficients, shifted by one.
  have e := congrArg (coeff n) (show D (g*g+v+v) = g+g by
    have add (a b : ℚ⟦X⟧) : D (a+b) = D a + D b := by simp [D,mul_add]
    rw [add,add,dm,hv];ring)
  have d := congrArg (coeff (n+1)) (show D (v*v) = X*(g+g) by
    rw [dm,hv,← hx];ring)
  rw [cd,map_add (coeff n) g g] at e
  rw [cd,coeff_succ_X_mul,map_add] at d
  push_cast at d
  obtain ⟨b,hb⟩ := Z.sub_mem (Z.add_mem (Z.add_mem (prodZ g g z₂ z₂ n) (z₁ n)) (z₁ n))
    (prodZ v v z₁ z₁ (n+1))
  change (b : ℚ) = coeff n (g*g) + coeff n v + coeff n v - coeff (n+1) (v*v) at hb
  rw [← map_add,← map_add] at hb
  have ht : (2 : ℚ) * (↑(n * (n + 1) / 2) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (n.two_dvd_mul_add_one)
  refine ⟨((n * (n+1)/2:ℕ):ℤ)*b,?_,b,rfl⟩
  rw [Int.cast_mul,Int.cast_natCast,hb]
  linear_combination (n/2:ℚ)*d - ((n:ℚ)+1)/2*e -
    (coeff n (g*g+v+v)-coeff (n+1) (v*v))/2*ht

end OMA.A300617Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300617.main := by
  intro g h
  exact OMA.A300617Proof.source_integrality g h.1 h.2
