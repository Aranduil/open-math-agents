import OMAReductions.R_mo_442186_c2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_442186_c2
open OMA.R_mo_442186_c2_R1
open scoped Quaternion TensorProduct NumberField Matrix

/-!
Two-step sub-reduction of `mo-442186-c2.R1.H2` via the Atkin-Lehner involution `w_2 = [j]`
and combinatorial classification of 1-face orientable polygonal presentations.

* `H1` (proved in `mo-442186-c2.R1.H2.R1.H1`): Purely combinatorial classification of
  1-face orientable polygonal presentations together with the antipodal even-genus parity
  theorem (`f_E + f_V = 1 → Even g`).
* `H2` (the single open step): Strictly easier than `mo-442186-c2.R1.H2` — completely removes
  `surfaceGroup g`, `Even g`, `2 ≤ g`, Eichler's volume formula, strong approximation, and
  hyperbolic Gauss-Bonnet. It asks only to realize `projectiveNormOne ℚ e O` as an antipodally
  symmetric orientable side-pairing presentation with `f_E + f_V = 1` (the `w_2`-symmetric
  Dirichlet polygon centered at `z_0 = i / √2`). Verified numerically for `p = 13`
  (`E = 6, V = 3, f_E = 0, f_V = 1, g = 2`) and `r(w_2) = 2` for `p = 13, 37, 61`.
* `main` (proved here): Combines `H1`, `H2`, `Subsingleton (surfaceGroup 0)`, and the negative
  Pell unit `r^2 - p * s^2 = -1` (nontrivial norm-1 unit in `O`) to deduce `2 ≤ g ∧ Even g`
  and `⊤ ≃* surfaceGroup g`.
-/

namespace OMA.R_mo_442186_c2_R1_H2_R1

private lemma isSquare_of_coprime_mul_eq_sq {u v m : ℕ}
    (hcop : Nat.Coprime u v) (h : u * v = m ^ 2) : IsSquare u := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, rfl⟩
  set g := Nat.gcd u m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hu)
  obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u m
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right u m
  have hcop_um : Nat.Coprime u' m' := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg_pos
    have hu_div : u / g = u' := by rw [hu', Nat.mul_div_cancel_left _ hg_pos]
    have hm_div : m / g = m' := by rw [hm', Nat.mul_div_cancel_left _ hg_pos]
    rwa [hu_div, hm_div] at h1
  have hmul : u' * v = g * (m' * m') := by
    have h1 : g * (u' * v) = g * (g * (m' * m')) := by
      calc g * (u' * v) = (g * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = m ^ 2 := h
        _ = (g * m') * (g * m') := by rw [sq, hm']
        _ = g * (g * (m' * m')) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hdvd1 : u' ∣ g := (hcop_um.mul_right hcop_um).dvd_of_dvd_mul_right ⟨v, hmul.symm⟩
  have hcop_gv : Nat.Coprime g v := (Nat.coprime_mul_iff_left.mp (hu' ▸ hcop)).1
  have hdvd2 : g ∣ u' := hcop_gv.dvd_of_dvd_mul_right ⟨m' * m', hmul⟩
  have heq : u' = g := Nat.dvd_antisymm hdvd1 hdvd2
  exact ⟨g, by rw [hu', heq]⟩

private lemma neg_pell_prime_one_mod_four {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ r ^ 2 - (p : ℤ) * s ^ 2 = -1 := by
  have hp_pos : 0 < p := hp.pos
  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hp_nsqZ : ¬ IsSquare (p : ℤ) := by
    rintro ⟨k, hk⟩
    have hk' : p = k.natAbs * k.natAbs := by
      have h1 : (p : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [← sq, Int.natAbs_sq, sq]; exact hk
      exact_mod_cast h1
    have hdvd : p ∣ k.natAbs * k.natAbs := ⟨1, by omega⟩
    have hpk : p ∣ k.natAbs := hp.dvd_mul.mp hdvd |>.elim id id
    obtain ⟨m, hm⟩ := hpk
    rw [hm] at hk'
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hk'; omega
    have h1 : p * (p * m * m) = p * 1 := by linarith
    have h2 : p * m * m = 1 := Nat.eq_of_mul_eq_mul_left hp_pos h1
    have h3 : 2 ≤ p := hp.two_le
    have h4 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hpm : 2 ≤ p * m := by nlinarith
    nlinarith
  obtain ⟨sol, _, hy0⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hp_posZ hp_nsqZ
  have hex : ∃ y : ℕ, 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := by
    refine ⟨sol.y.natAbs, Int.natAbs_pos.mpr (by omega), sol.x.natAbs, ?_⟩
    rw [Int.natAbs_sq sol.x, Int.natAbs_sq sol.y]
    exact sol.prop
  classical
  let y := Nat.find hex
  have hy_spec : 0 < y ∧ ∃ x : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = 1 := Nat.find_spec hex
  obtain ⟨hy_pos, x, hxy⟩ := hy_spec
  have hy_min : ∀ y' : ℕ, y' < y → ¬ (0 < y' ∧ ∃ x' : ℕ, (x' : ℤ) ^ 2 - (p : ℤ) * (y' : ℤ) ^ 2 = 1) :=
    fun y' hlt => Nat.find_min hex hlt
  have hx_ge1 : 1 ≤ x := by nlinarith
  have hx_nat : x ^ 2 = p * y ^ 2 + 1 := by zify; linarith
  have hx_odd : x % 2 = 1 := by
    by_contra hev
    have hx2 : x % 2 = 0 := by omega
    have h1 : (x ^ 2) % 4 = 0 := by
      have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2) % 4 = 0 ∨ (p * y ^ 2) % 4 = 1 := by
      have hy_mod : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hy_mod with hy0' | hy1'
      · left
        have : y = 2 * (y / 2) := by omega
        rw [this]; ring_nf; omega
      · right
        have hsq : y ^ 2 % 4 = 1 := by
          have : y = 2 * (y / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        rw [Nat.mul_mod, hmod, hsq]
    omega
  have hy_even : y % 2 = 0 := by
    by_contra hodd
    have hy1 : y % 2 = 1 := by omega
    have h1 : x ^ 2 % 2 = 1 := by
      have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    have h2 : (p * y ^ 2 + 1) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod]
      have hp2 : p % 2 = 1 := by omega
      have hy2 : y ^ 2 % 2 = 1 := by
        have : y = 2 * (y / 2) + 1 := by omega
        rw [this]; ring_nf; omega
      rw [hp2, hy2]
    omega
  set k := (x - 1) / 2
  set m := y / 2
  have hk_eq : x = 2 * k + 1 := by omega
  have hm_eq : y = 2 * m := by omega
  have hm_pos : 0 < m := by omega
  have hk_pos : 0 < k := by nlinarith
  have hkm : k * (k + 1) = p * m ^ 2 := by
    rw [hk_eq, hm_eq] at hx_nat
    have h4 : 4 * (k * (k + 1)) + 1 = 4 * (p * m ^ 2) + 1 := by
      have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      have h2 : p * (2 * m) ^ 2 + 1 = 4 * (p * m ^ 2) + 1 := by ring
      linarith
    omega
  have hcop : Nat.Coprime k (k + 1) := by simp
  have hp_dvd : p ∣ k ∨ p ∣ (k + 1) := hp.dvd_mul.mp ⟨m ^ 2, hkm⟩
  rcases hp_dvd with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hprod : a * (k + 1) = m ^ 2 := by
      have : p * (a * (k + 1)) = p * m ^ 2 := by rw [← hkm, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have hcop_a : Nat.Coprime a (k + 1) := by
      have : Nat.Coprime (p * a) (k + 1) := ha ▸ hcop
      exact (Nat.coprime_mul_iff_left.mp this).2
    have hsq_a : IsSquare a := isSquare_of_coprime_mul_eq_sq hcop_a hprod
    have hsq_k1 : IsSquare (k + 1) := isSquare_of_coprime_mul_eq_sq hcop_a.symm (by rw [mul_comm, hprod])
    obtain ⟨s, hs⟩ := hsq_a
    obtain ⟨r, hr⟩ := hsq_k1
    exfalso
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | h; · simp at ha; omega
      exact h
    have hs_pos : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; omega)
    have hs_le_m : s ≤ m := by
      have h1 : s * s ≤ m * m := by
        have hk1 : 1 ≤ k + 1 := by omega
        calc s * s = a := hs.symm
          _ ≤ a * (k + 1) := Nat.le_mul_of_pos_right a hk1
          _ = m ^ 2 := hprod
          _ = m * m := sq m
      by_contra hgt
      have hms : m + 1 ≤ s := by omega
      have h2 : (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul hms hms
      have h3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    have hs_lt : s < y := by omega
    refine hy_min s hs_lt ⟨hs_pos, r, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) + 1 := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k + 1)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith
  · have hprod : k * a = m ^ 2 := by
      have : p * (k * a) = p * m ^ 2 := by rw [← hkm, ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have hcop_a : Nat.Coprime k a := by
      have : Nat.Coprime k (p * a) := ha ▸ hcop
      exact (Nat.coprime_mul_iff_right.mp this).2
    have hsq_k : IsSquare k := isSquare_of_coprime_mul_eq_sq hcop_a hprod
    have hsq_a : IsSquare a := isSquare_of_coprime_mul_eq_sq hcop_a.symm (by rw [mul_comm, hprod])
    obtain ⟨r, hr⟩ := hsq_k
    obtain ⟨s, hs⟩ := hsq_a
    have hr_pos : 0 < (r : ℤ) := by
      have : 0 < r := Nat.pos_of_ne_zero (by intro h; subst h; simp at hr; omega)
      exact_mod_cast this
    have hs_pos : 0 < (s : ℤ) := by
      have : 0 < s := Nat.pos_of_ne_zero (by intro h; subst h; simp at hs; rw [hs] at ha; omega)
      exact_mod_cast this
    refine ⟨(r : ℤ), (s : ℤ), hr_pos, hs_pos, ?_⟩
    have hr2 : (r : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast (by rw [sq, ← hr] : r ^ 2 = k)
    have hs2 : (s : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast (by rw [sq, ← hs] : s ^ 2 = a)
    have hka : (k : ℤ) + 1 = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
    rw [hr2, hs2]; linarith

private lemma nontrivial_projectiveNormOne {p : ℕ} (hp : p.Prime) (hmod : p % 24 = 13)
    (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
    (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2)))
    (he : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      e ((1 : ℝ) ⊗ₜ[ℚ] q) =
        !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
           -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p])
    (hO : ∀ q : QuaternionAt ℚ ((p : ℚ), -2),
      q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
        q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) :
    ∃ x : projectiveNormOne ℚ e O, x ≠ 1 := by
  obtain ⟨r, s, hr_pos, hs_pos, hrs⟩ := neg_pell_prime_one_mod_four hp (by omega)
  set a : ℤ := r ^ 2 + (p : ℤ) * s ^ 2
  set b : ℤ := 2 * r * s
  have hab : a ^ 2 - (p : ℤ) * b ^ 2 = 1 := by
    have h1 : a ^ 2 - (p : ℤ) * b ^ 2 = (r ^ 2 - (p : ℤ) * s ^ 2) ^ 2 := by ring
    rw [h1, hrs]; ring
  have hb_pos : 0 < b := by positivity
  let q : QuaternionAt ℚ ((p : ℚ), -2) := ⟨(a : ℚ), (b : ℚ), 0, 0⟩
  let qinv : QuaternionAt ℚ ((p : ℚ), -2) := ⟨(a : ℚ), -(b : ℚ), 0, 0⟩
  have hqO : q ∈ O := (hO q).mpr ⟨a - b, 2 * b, 0, 0, by ext <;> simp [q] <;> ring⟩
  have hqinvO : qinv ∈ O := (hO qinv).mpr ⟨a + b, -(2 * b), 0, 0, by ext <;> simp [qinv] <;> ring⟩
  have habQ : (a : ℚ) ^ 2 - (p : ℚ) * (b : ℚ) ^ 2 = 1 := by exact_mod_cast hab
  have hq_mul : q * qinv = 1 := by
    ext <;> simp [q, qinv] <;> linarith
  have hqinv_mul : qinv * q = 1 := by
    ext <;> simp [q, qinv] <;> linarith
  let uO : Oˣ := ⟨⟨q, hqO⟩, ⟨qinv, hqinvO⟩, Subtype.ext hq_mul, Subtype.ext hqinv_mul⟩
  let intoMatrices : O →+* RealMatrix :=
    e.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.includeRight :
        QuaternionAt ℚ ((p : ℚ), -2) →ₐ[ℚ] ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)).toRingHom.comp
        O.val.toRingHom)
  let U : RealMatrixˣ := Units.map intoMatrices.toMonoidHom uO
  have hU_val : (U : RealMatrix) =
      !![(a : ℝ) + (b : ℝ) * Real.sqrt p, 0; 0, (a : ℝ) - (b : ℝ) * Real.sqrt p] := by
    change e ((1 : ℝ) ⊗ₜ[ℚ] q) = _
    rw [he q]
    simp [q]
  have hU_det : U ∈ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (U : RealMatrix).det = 1
    rw [hU_val, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mul_zero, sub_zero]
    have hsq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
    have habR : (a : ℝ) ^ 2 - (p : ℝ) * (b : ℝ) ^ 2 = 1 := by exact_mod_cast hab
    nlinarith
  have hU_mem : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U ∈ projectiveNormOne ℚ e O := by
    refine ⟨U, ⟨⟨uO, rfl⟩, hU_det⟩, rfl⟩
  refine ⟨⟨QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U, hU_mem⟩, ?_⟩
  intro h1
  have hq1 : QuotientGroup.mk' (Subgroup.center RealMatrixˣ) U = 1 := congrArg Subtype.val h1
  have hU_cent : U ∈ Subgroup.center RealMatrixˣ := (QuotientGroup.eq_one_iff U).mp hq1
  let Smat : RealMatrix := !![0, 1; 1, 0]
  have hSsq : Smat * Smat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Smat, Matrix.mul_apply, Fin.sum_univ_two]
  let S : RealMatrixˣ := ⟨Smat, Smat, hSsq, hSsq⟩
  have hcomm : (S * U : RealMatrixˣ) = U * S := Subgroup.mem_center_iff.mp hU_cent S
  have h01 : ((S * U : RealMatrixˣ) : RealMatrix) 0 1 = ((U * S : RealMatrixˣ) : RealMatrix) 0 1 := by
    rw [hcomm]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hU_val] at h01
  simp only [S, Smat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hsp : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  nlinarith

private lemma surfaceGroup_zero_subsingleton : Subsingleton (surfaceGroup 0) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  have hx : x = 1 := by
    induction x using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  have hy : y = 1 := by
    induction y using FreeGroup.induction_on with
    | C1 => rfl
    | of a => exact Fin.elim0 a.1
    | inv_of a => exact Fin.elim0 a.1
    | mul _ _ h1 h2 => simp [h1, h2]
  rw [hx, hy]

/-- Combinatorial surface classification and antipodal even-genus parity. -/
def H1 : Prop :=
  ∀ (E : ℕ) (hE : 1 ≤ E) (p : Equiv.Perm (Fin (2 * E))),
    let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
    let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
    let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (p k)
    let rels : Set (FreeGroup (Fin (2 * E))) :=
      { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (p k)) ∨
            (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
              FreeGroup.of (σ^[i.1] k)).prod) }
    (∀ k, p (p k) = k) →
    (∀ k, p k ≠ k) →
    (∀ k, p (anti k) = anti (p k)) →
    (((∃! e : Fin E, p ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
        (∀ k : Fin (2 * E), ∀ n : ℕ, σ^[n] k ≠ anti k)) ∨
      ((∀ k : Fin (2 * E), p k ≠ anti k) ∧
        (∃ k₀ : Fin (2 * E),
          (∃ n : ℕ, σ^[n] k₀ = anti k₀) ∧
          ∀ k : Fin (2 * E), (∃ n : ℕ, σ^[n] k = anti k) → ∃ m : ℕ, σ^[m] k₀ = k))) →
    ∃ g : ℕ, Even g ∧ Nonempty (PresentedGroup rels ≃* surfaceGroup g)

/-- Geometric/arithmetic step: `w_2`-symmetric Dirichlet polygon presentation of `O^1 / {±1}`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 24 = 13 →
    ∀ (e : (ℝ ⊗[ℚ] QuaternionAt ℚ ((p : ℚ), -2)) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 ℚ) (QuaternionAt ℚ ((p : ℚ), -2))),
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        e ((1 : ℝ) ⊗ₜ[ℚ] q) =
          !![(q.re : ℝ) + (q.imI : ℝ) * Real.sqrt p, (q.imJ : ℝ) + (q.imK : ℝ) * Real.sqrt p;
             -2 * (q.imJ : ℝ) + 2 * (q.imK : ℝ) * Real.sqrt p, (q.re : ℝ) - (q.imI : ℝ) * Real.sqrt p]) →
      (∀ q : QuaternionAt ℚ ((p : ℚ), -2),
        q ∈ O ↔ ∃ c0 c1 c2 c3 : ℤ,
          q = ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2, (c2 : ℚ) + (c3 : ℚ) / 2, (c3 : ℚ) / 2⟩) →
      IsOrder ℚ ((p : ℚ), -2) O →
      (∀ x : projectiveNormOne ℚ e O, x ≠ 1 → ¬ IsOfFinOrder x) →
      ∃ (E : ℕ) (hE : 1 ≤ E) (sp : Equiv.Perm (Fin (2 * E))),
        let nxt : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + 1) % (2 * E), Nat.mod_lt _ (by omega)⟩
        let anti : Fin (2 * E) → Fin (2 * E) := fun k => ⟨(k.1 + E) % (2 * E), Nat.mod_lt _ (by omega)⟩
        let σ : Fin (2 * E) → Fin (2 * E) := fun k => nxt (sp k)
        let rels : Set (FreeGroup (Fin (2 * E))) :=
          { w | (∃ k : Fin (2 * E), w = FreeGroup.of k * FreeGroup.of (sp k)) ∨
                (∃ k : Fin (2 * E), w = (List.ofFn fun i : Fin (Function.minimalPeriod σ k) =>
                  FreeGroup.of (σ^[i.1] k)).prod) }
        (∀ k, sp (sp k) = k) ∧ (∀ k, sp k ≠ k) ∧ (∀ k, sp (anti k) = anti (sp k)) ∧
        (((∃! e : Fin E, sp ⟨e.1, by omega⟩ = anti ⟨e.1, by omega⟩) ∧
            ∀ k n, σ^[n] k ≠ anti k) ∨
          ((∀ k, sp k ≠ anti k) ∧ ∃ k₀, (∃ n, σ^[n] k₀ = anti k₀) ∧
            ∀ k, (∃ n, σ^[n] k = anti k) → ∃ m, σ^[m] k₀ = k)) ∧
        Nonempty (projectiveNormOne ℚ e O ≃* PresentedGroup rels)

theorem main : H1 → H2 → OMA.R_mo_442186_c2_R1.H2 := by
  intro h1 h2 p hp hmod e O he hO hord htf
  obtain ⟨E, hE, sp, hsp_inv, hsp_fix, hsp_anti, hone, ⟨e1⟩⟩ :=
    h2 p hp hmod e O he hO hord htf
  obtain ⟨g, hgeven, ⟨e2⟩⟩ := h1 E hE sp hsp_inv hsp_fix hsp_anti hone
  have hg2 : 2 ≤ g := by
    rcases hgeven with ⟨k, rfl⟩
    cases k with
    | zero =>
      exfalso
      haveI : Subsingleton (surfaceGroup 0) := surfaceGroup_zero_subsingleton
      obtain ⟨x₀, hx₀⟩ := nontrivial_projectiveNormOne hp hmod e O he hO
      exact hx₀ ((e1.trans e2).injective (Subsingleton.elim _ _))
    | succ m => omega
  refine ⟨g, ⊤, hg2, hgeven, inferInstance,
    ⟨(Subgroup.topEquiv.trans e1).trans e2⟩⟩

end OMA.R_mo_442186_c2_R1_H2_R1
