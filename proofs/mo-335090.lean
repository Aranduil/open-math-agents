import OMAStatements.S_mo_335090
import Mathlib

/-!
# Disproof of MathOverflow 335090

No unitary CFT-type vertex operator algebra `V` (in particular, no simple, unitary, rational,
CFT-type VOA) has a conspiratorial OPE component: whenever `f : Vᵣ ⊗ Vₛ → Vₜ` given by
`u ⊗ v ↦ u₍ₘ₎ v` (`r + s - m - 1 = t`) is nonzero, `Vᵣ` and `Vₛ` are simple `𝔤 = V₁`-modules,
`Vₜ = ⨁ᵢ Mᵢ` is multiplicity-free over `𝔤`, and `dim Hom_𝔤(Vᵣ ⊗ Vₛ, Mᵢ₀) = 1`, the `Mᵢ₀`-component
of `f` is necessarily nonzero.
-/

namespace MO335090Proof

open OMA.S_mo_335090
open scoped BigOperators ComplexConjugate

/-! ### Generalized binomial coefficients and Borcherds specializations -/

lemma cBinom_zero_right (m : ℤ) : cBinom m 0 = 1 := by
  simp [cBinom]

lemma cBinom_one_right (m : ℤ) : cBinom m 1 = (m : ℂ) := by
  simp [cBinom]

lemma cBinom_zero_left (j : ℕ) : cBinom 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [cBinom]
  | succ k =>
    simp only [cBinom, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    rw [Finset.prod_eq_zero h0 (by simp), zero_div]

lemma cBinom_neg_one_left (j : ℕ) : cBinom (-1) j = (-1 : ℂ) ^ j := by
  unfold cBinom
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    ring

section VOA

variable {V : Type} [AddCommGroup V] [Module ℂ V] (A : VertexOperatorAlgebra V)

lemma mode_comm (u v w : V) (p r : ℤ) :
    A.mode u p (A.mode v r w) - A.mode v r (A.mode u p w) =
      ∑ᶠ j : ℕ, cBinom p j • A.mode (A.mode u (j : ℤ) v) (p + r - (j : ℤ)) w := by
  have hb := A.borcherds u v w p 0 r
  have hlhs : (∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * cBinom 0 j) •
      (A.mode u (p + 0 - (j : ℤ)) (A.mode v (r + (j : ℤ)) w) -
        (-1 : ℂ) ^ (0 : ℤ) • A.mode v (0 + r - (j : ℤ)) (A.mode u (p + (j : ℤ)) w))) =
      A.mode u p (A.mode v r w) - A.mode v r (A.mode u p w) := by
    rw [finsum_eq_single _ 0]
    · simp [cBinom_zero_right]
    · intro j hj
      simp [cBinom_zero_left, hj]
  rw [hlhs] at hb
  simpa using hb

lemma mode_neg_one_one (u v w : V) :
    A.mode (A.mode u (-1) v) 1 w =
      ∑ᶠ j : ℕ, (A.mode u (-1 - (j : ℤ)) (A.mode v (1 + (j : ℤ)) w) +
        A.mode v (-(j : ℤ)) (A.mode u (j : ℤ) w)) := by
  have hb := A.borcherds u v w 0 (-1) 1
  have hrhs : (∑ᶠ j : ℕ, cBinom 0 j •
      A.mode (A.mode u (-1 + (j : ℤ)) v) (0 + 1 - (j : ℤ)) w) =
      A.mode (A.mode u (-1) v) 1 w := by
    rw [finsum_eq_single _ 0]
    · simp [cBinom_zero_right]
    · intro j hj; simp [cBinom_zero_left, hj]
  rw [hrhs] at hb
  rw [← hb]
  refine finsum_congr fun j => ?_
  have h1 : (-1 : ℂ) ^ j * cBinom (-1) j = 1 := by
    rw [cBinom_neg_one_left, ← mul_pow]; norm_num
  have h2 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
  rw [h1, one_smul, h2, neg_one_smul, sub_neg_eq_add]
  simp [sub_eq_add_neg, add_comm]

lemma cft_neg_zero (hcft : IsCFTType A) {n : ℤ} (hn : n < 0) {v : V} (hv : v ∈ A.wtSpace n) :
    v = 0 := by
  rw [hcft.1 n hn] at hv; exact hv

lemma cft_zero_span (hcft : IsCFTType A) {v : V} (hv : v ∈ A.wtSpace 0) :
    ∃ c : ℂ, v = c • A.vac := by
  rw [hcft.2, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩; exact ⟨c, rfl⟩

lemma vir_mem {s : ℤ} (k : ℤ) {v : V} (hv : v ∈ A.wtSpace s) :
    A.vir k v ∈ A.wtSpace (s - k) := by
  have h := A.mode_mem 2 s (k + 1) A.omega A.omega_mem v hv
  have heq : (2 : ℤ) + s - (k + 1) - 1 = s - k := by omega
  rw [heq] at h; exact h

lemma vir_neg_one_apply (u : V) : A.vir (-1) u = A.mode u (-2) A.vac := by
  have h := LinearMap.congr_fun (A.translation u (-1)) A.vac
  simp only [A.creation_neg_one, LinearMap.smul_apply] at h
  simpa [VertexOperatorAlgebra.vir] using h

lemma vir_ge_neg_one_vac {k : ℤ} (hk : -1 ≤ k) : A.vir k A.vac = 0 :=
  A.creation_nonneg A.omega (k + 1) (by omega)

lemma vir_neg_two_vac : A.vir (-2) A.vac = A.omega := by
  simpa [VertexOperatorAlgebra.vir] using A.creation_neg_one A.omega

lemma vir_zero (n : ℤ) {v : V} (hv : v ∈ A.wtSpace n) : A.vir 0 v = (n : ℂ) • v := by
  simpa [VertexOperatorAlgebra.vir] using A.grading n v hv

lemma vir_comm (m n : ℤ) (v : V) :
    A.vir m (A.vir n v) - A.vir n (A.vir m v) =
      ((m : ℂ) - (n : ℂ)) • A.vir (m + n) v +
        if m + n = 0 then (A.centralCharge * ((m : ℂ) ^ 3 - (m : ℂ)) / 12) • v else 0 := by
  have h := LinearMap.congr_fun (A.virasoro m n) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply] at h
  simp only [VertexOperatorAlgebra.vir]
  rw [h]; split_ifs <;> simp

lemma mem_wtSpace_of_vir_zero {n : ℤ} {v : V} (hv : A.vir 0 v = (n : ℂ) • v) :
    v ∈ A.wtSpace n := by
  classical
  rcases A.wtSpace_internal.2 v with ⟨d, rfl⟩
  have hcoe : ∀ x : DirectSum ℤ (fun i => A.wtSpace i),
      DirectSum.coeAddMonoidHom A.wtSpace x = ∑ i ∈ x.support, (x i : V) := by
    intro x
    change DFinsupp.sumAddHom (fun i => (A.wtSpace i).subtype.toAddMonoidHom) x = _
    rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]; rfl
  have hL : A.vir 0 (DirectSum.coeAddMonoidHom A.wtSpace d) =
      ∑ i ∈ d.support, (i : ℂ) • (d i : V) := by
    rw [hcoe d, map_sum]
    exact Finset.sum_congr rfl fun i _ => vir_zero A i (d i).2
  have hdiff : ∑ i ∈ d.support, ((i : ℂ) - (n : ℂ)) • (d i : V) = 0 := by
    have : (∑ i ∈ d.support, (i : ℂ) • (d i : V)) -
        (n : ℂ) • (∑ i ∈ d.support, (d i : V)) = 0 := by
      rw [← hL, ← hcoe d, hv, sub_self]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at this
    simpa [sub_smul] using this
  let d' : DirectSum ℤ (fun i => A.wtSpace i) :=
    ∑ i ∈ d.support, DirectSum.of (fun k => A.wtSpace k) i
      ⟨((i : ℂ) - (n : ℂ)) • (d i : V), Submodule.smul_mem _ _ (d i).2⟩
  have hd'0 : DirectSum.coeAddMonoidHom A.wtSpace d' = 0 := by
    simp only [d', map_sum, DirectSum.coeAddMonoidHom_of, hdiff]
  have hd'_eq : d' = 0 := A.wtSpace_internal.1 (by rw [hd'0, map_zero])
  have hcomp : ∀ i ∈ d.support, i ≠ n → (d i : V) = 0 := by
    intro i hi hin
    have hci : (d' i : V) = ((i : ℂ) - (n : ℂ)) • (d i : V) := by
      have happ : d' i = ∑ j ∈ d.support,
          (DirectSum.of (fun k => A.wtSpace k) j
            ⟨((j : ℂ) - (n : ℂ)) • (d j : V), Submodule.smul_mem _ _ (d j).2⟩) i :=
        DFinsupp.finsetSum_apply d.support _ i
      rw [happ, Finset.sum_eq_single i]
      · rw [DirectSum.of_eq_same]
      · intro j _ hji; rw [DirectSum.of_eq_of_ne j i _ (Ne.symm hji)]
      · intro h; exact absurd hi h
    rw [hd'_eq] at hci; simp only [DFinsupp.zero_apply, Submodule.coe_zero] at hci
    exact (smul_eq_zero.mp hci.symm).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hin))
  rw [hcoe d]
  refine Submodule.sum_mem _ fun i hi => ?_
  by_cases hin : i = n
  · subst hin; exact (d i).2
  · rw [hcomp i hi hin]; exact Submodule.zero_mem _

lemma mode_neg_one_sub_vac (u : V) :
    ∀ k : ℕ, A.mode u (-1 - (k : ℤ)) A.vac = ((k.factorial : ℂ)⁻¹) • ((A.vir (-1) ^ k) u)
  | 0 => by simp [A.creation_neg_one]
  | k + 1 => by
    have htr := LinearMap.congr_fun (A.translation u (-1 - (k : ℤ))) A.vac
    have heq : (-1 - (k : ℤ)) - 1 = -1 - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, LinearMap.smul_apply] at htr
    have ih2 := mode_neg_one_sub_vac (A.vir (-1) u) k
    change A.mode (A.mode A.omega 0 u) (-1 - (k : ℤ)) A.vac = _ at ih2
    rw [htr] at ih2
    have hmul : -(((-1 - (k : ℤ)) : ℤ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
    rw [hmul] at ih2
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hpow : (A.vir (-1) ^ (k + 1)) u = (A.vir (-1) ^ k) (A.vir (-1) u) := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hpow, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hres := congr_arg (((k : ℂ) + 1)⁻¹ • ·) ih2
    rw [smul_smul, inv_mul_cancel₀ hk1, one_smul, smul_smul] at hres
    rw [hres]; congr 1; push_cast; ring

lemma wt1_comm_vir (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (ha1 : A.vir 1 a = 0)
    (k : ℤ) (w : V) : A.vir k (A.mode a 0 w) = A.mode a 0 (A.vir k w) := by
  rw [← sub_eq_zero]
  have hc := mode_comm A A.omega a w (k + 1) 0
  change A.vir k (A.mode a 0 w) - A.mode a 0 (A.vir k w) = _ at hc
  rw [hc]
  have hsupp : ∀ j : ℕ, 2 ≤ j →
      cBinom (k + 1) j • A.mode (A.mode A.omega (j : ℤ) a) (k + 1 + 0 - (j : ℤ)) w = 0 := by
    intro j hj
    by_cases hj2 : j = 2
    · subst hj2; change cBinom (k + 1) 2 • A.mode (A.vir 1 a) _ w = 0; simp [ha1]
    · have hj3 : 3 ≤ j := by omega
      have hzero : A.mode A.omega (j : ℤ) a = 0 :=
        cft_neg_zero A hcft (n := 2 + 1 - (j : ℤ) - 1) (by omega)
          (A.mode_mem 2 1 (j : ℤ) A.omega A.omega_mem a ha)
      simp [hzero]
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1})]
  · rw [Finset.sum_pair zero_ne_one]
    simp only [cBinom_zero_right, cBinom_one_right, Nat.cast_zero, Nat.cast_one, one_smul,
      A.translation a (k + 1), A.grading 1 a ha, Int.cast_one, add_zero, sub_zero,
      LinearMap.smul_apply, Int.cast_add]
    have heq : k + 1 - 1 = k := by omega
    rw [heq]; module
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    by_contra hnot
    have h0 : j ≠ 0 := fun h => hnot (by simp [h])
    have h1 : j ≠ 1 := fun h => hnot (by simp [h])
    exact hj (hsupp j (by omega))

lemma wt1_mode_zero_comm_mode {a u w : V} (m : ℤ) :
    A.mode a 0 (A.mode u m w) - A.mode u m (A.mode a 0 w) = A.mode (A.mode a 0 u) m w := by
  rw [mode_comm, finsum_eq_single _ 0]
  · simp [cBinom_zero_right]
  · intro j hj; rw [cBinom_zero_left, if_neg hj, zero_smul]

/-! ### Unitary VOA structure bundle and consequences -/

structure UnitaryData where
  phi : V →ₛₗ[starRingEnd ℂ] V
  inner : V → V → ℂ
  phi_inv : ∀ v, phi (phi v) = v
  phi_vac : phi A.vac = A.vac
  phi_omega : phi A.omega = A.omega
  phi_mode : ∀ u n v, phi (A.mode u n v) = A.mode (phi u) n (phi v)
  add_right : ∀ u v₁ v₂, inner u (v₁ + v₂) = inner u v₁ + inner u v₂
  smul_right : ∀ u (c : ℂ) v, inner u (c • v) = c * inner u v
  conj_symm : ∀ u v, inner u v = conj (inner v u)
  self_nonneg : ∀ v, 0 ≤ (inner v v).re
  self_eq_zero : ∀ v, inner v v = 0 → v = 0
  invariance : ∀ (r : ℕ), ∀ u ∈ A.wtSpace (r : ℤ), ∀ (v w : V) (n : ℤ),
    inner v (A.mode u n w) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ r / (j.factorial : ℂ)) *
          inner (A.mode ((A.vir 1 ^ j) (phi u)) (2 * (r : ℤ) - n - (j : ℤ) - 2) v) w

noncomputable def UnitaryData.ofIsUnitary (hu : IsUnitary A) : UnitaryData A :=
  ⟨hu.choose, hu.choose_spec.choose,
    hu.choose_spec.choose_spec.1,
    hu.choose_spec.choose_spec.2.1,
    hu.choose_spec.choose_spec.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1,
    hu.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2⟩

section Unitary

variable {A} (U : UnitaryData A)
include U

lemma U_zero_right (u : V) : U.inner u 0 = 0 := by
  simpa using U.smul_right u 0 0

lemma U_zero_left (v : V) : U.inner 0 v = 0 := by
  rw [U.conj_symm, U_zero_right, map_zero]

lemma U_add_left (u₁ u₂ v : V) : U.inner (u₁ + u₂) v = U.inner u₁ v + U.inner u₂ v := by
  rw [U.conj_symm, U.add_right, map_add, ← U.conj_symm, ← U.conj_symm]

lemma U_smul_left (c : ℂ) (u v : V) : U.inner (c • u) v = conj c * U.inner u v := by
  rw [U.conj_symm, U.smul_right, map_mul, ← U.conj_symm]

lemma U_neg_right (u v : V) : U.inner u (-v) = -U.inner u v := by
  simpa using U.smul_right u (-1) v

lemma U_neg_left (u v : V) : U.inner (-u) v = -U.inner u v := by
  simpa using U_smul_left U (-1) u v

lemma U_sub_right (u v₁ v₂ : V) : U.inner u (v₁ - v₂) = U.inner u v₁ - U.inner u v₂ := by
  rw [sub_eq_add_neg, U.add_right, U_neg_right, sub_eq_add_neg]

lemma U_sub_left (u₁ u₂ v : V) : U.inner (u₁ - u₂) v = U.inner u₁ v - U.inner u₂ v := by
  rw [sub_eq_add_neg, U_add_left, U_neg_left, sub_eq_add_neg]

lemma U_sum_right {α : Type*} (s : Finset α) (u : V) (f : α → V) :
    U.inner u (∑ i ∈ s, f i) = ∑ i ∈ s, U.inner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, U.add_right, ih, Finset.sum_insert ha]

lemma U_sum_left {α : Type*} (s : Finset α) (f : α → V) (v : V) :
    U.inner (∑ i ∈ s, f i) v = ∑ i ∈ s, U.inner (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, U_add_left, ih, Finset.sum_insert ha]

lemma U_self_im (v : V) : (U.inner v v).im = 0 := by
  have h := congr_arg Complex.im (U.conj_symm v v)
  simp only [Complex.conj_im] at h; linarith

lemma U_self_eq_re (v : V) : U.inner v v = ((U.inner v v).re : ℂ) := by
  apply Complex.ext <;> simp [U_self_im]

lemma U_self_re_pos {v : V} (hv : v ≠ 0) : 0 < (U.inner v v).re := by
  rcases lt_or_eq_of_le (U.self_nonneg v) with h | h
  · exact h
  · exfalso; apply hv; apply U.self_eq_zero
    rw [U_self_eq_re, ← h, Complex.ofReal_zero]

lemma U_phi_wtSpace {n : ℤ} {v : V} (hv : v ∈ A.wtSpace n) : U.phi v ∈ A.wtSpace n := by
  apply mem_wtSpace_of_vir_zero A
  have h : U.phi (A.vir 0 v) = A.vir 0 (U.phi v) := by
    simp [VertexOperatorAlgebra.vir, U.phi_mode, U.phi_omega]
  rw [← h, vir_zero A n hv, map_smulₛₗ]; simp

lemma vir_one_omega_zero (hcft : IsCFTType A) : A.vir 1 A.omega = 0 := by
  have inv_vir : ∀ (k : ℤ) (v w : V), U.inner v (A.vir k w) =
      U.inner (A.vir (-k) v) w +
      U.inner (A.mode (A.vir 1 A.omega) (-k) v) w +
      (2 : ℂ)⁻¹ * U.inner (A.mode (A.vir 1 (A.vir 1 A.omega)) (-k - 1) v) w := by
    intro k v w
    have h := U.invariance 2 A.omega A.omega_mem v w (k + 1)
    rw [U.phi_omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, pow_zero, pow_one, sq, Module.End.one_apply, Module.End.mul_apply,
      VertexOperatorAlgebra.vir] at h
    have e0 : (2 : ℤ) * 2 - (k + 1) - 0 - 2 = -k + 1 := by ring
    have e1 : (2 : ℤ) * 2 - (k + 1) - 1 - 2 = -k := by ring
    have e2 : (2 : ℤ) * 2 - (k + 1) - 2 - 2 = -k - 1 := by ring
    rw [e0, e1, e2] at h
    rw [VertexOperatorAlgebra.vir, h]
    simp only [VertexOperatorAlgebra.vir]; ring
  have hL12 : A.vir 1 (A.vir 1 A.omega) = 0 := by
    have hmem : A.vir 1 (A.vir 1 A.omega) ∈ A.wtSpace 0 := by
      simpa using vir_mem A 1 (vir_mem A 1 A.omega_mem)
    rcases cft_zero_span A hcft hmem with ⟨c, hc⟩
    have h := inv_vir 0 A.vac A.vac
    rw [neg_zero, zero_sub, vir_ge_neg_one_vac A (k := 0) (by omega),
      A.creation_nonneg _ 0 le_rfl, A.creation_neg_one,
      U_zero_right U, U_zero_left U, zero_add, zero_add, hc, U_smul_left U] at h
    have hvac : U.inner A.vac A.vac ≠ 0 := fun h0 => A.vac_ne_zero (U.self_eq_zero _ h0)
    have hcc : (starRingEnd ℂ) c = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))).resolve_right hvac
    have hc0 : c = 0 := by simpa using congr_arg (starRingEnd ℂ) hcc
    rw [hc, hc0, zero_smul]
  have h := inv_vir 1 A.vac (A.vir 1 A.omega)
  rw [hL12, U_zero_right U, vir_ge_neg_one_vac A (k := -1) (by omega), U_zero_left U,
    zero_add, A.creation_neg_one, map_zero, Pi.zero_apply, LinearMap.zero_apply,
    U_zero_left U, mul_zero, add_zero] at h
  exact U.self_eq_zero _ h.symm

lemma vir_adj (hcft : IsCFTType A) (k : ℤ) (v w : V) :
    U.inner v (A.vir k w) = U.inner (A.vir (-k) v) w := by
  have h := U.invariance 2 A.omega A.omega_mem v w (k + 1)
  rw [U.phi_omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have h1o : A.vir 1 A.omega = 0 := vir_one_omega_zero U hcft
  simp only [pow_zero, pow_one, sq, Module.End.one_apply, Module.End.mul_apply,
    h1o, map_zero, Pi.zero_apply, LinearMap.zero_apply, U_zero_left U, mul_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_zero] at h
  have h0 : 2 * ((2 : ℕ) : ℤ) - (k + 1) - 0 - 2 = -k + 1 := by omega
  rw [h0] at h
  rw [VertexOperatorAlgebra.vir, h, VertexOperatorAlgebra.vir]; ring

lemma wtSpace_orthog (hcft : IsCFTType A) {m n : ℤ} (hmn : m ≠ n)
    {u v : V} (hu : u ∈ A.wtSpace m) (hv : v ∈ A.wtSpace n) : U.inner u v = 0 := by
  have h := vir_adj U hcft 0 u v
  rw [vir_zero A n hv, U.smul_right, neg_zero, vir_zero A m hu, U_smul_left] at h
  simp only [map_intCast] at h
  have hsub : ((n : ℂ) - (m : ℂ)) * U.inner u v = 0 := by linear_combination h
  have hne : (n : ℂ) - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
  exact (mul_eq_zero.mp hsub).resolve_left hne

lemma vir_one_wt1 (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) : A.vir 1 a = 0 := by
  have hmem : A.vir 1 a ∈ A.wtSpace 0 := by simpa using vir_mem A 1 ha
  rcases cft_zero_span A hcft hmem with ⟨c, hc⟩
  have h : U.inner A.vac (A.vir 1 a) = 0 := by
    rw [vir_adj U hcft, vir_ge_neg_one_vac A (by omega), U_zero_left]
  rw [hc, U.smul_right] at h
  have hvac : U.inner A.vac A.vac ≠ 0 := fun h0 => A.vac_ne_zero (U.self_eq_zero _ h0)
  rw [hc, (mul_eq_zero.mp h).resolve_right hvac, zero_smul]

lemma wt1_adj (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (n : ℤ) (v w : V) :
    U.inner v (A.mode a n w) = -U.inner (A.mode (U.phi a) (-n) v) w := by
  have h := U.invariance 1 a ha v w n
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have hpa : A.vir 1 (U.phi a) = 0 := vir_one_wt1 U hcft (U_phi_wtSpace U ha)
  simp only [pow_zero, pow_one, Module.End.one_apply, hpa, map_zero, Pi.zero_apply,
    LinearMap.zero_apply, U_zero_left U, mul_zero, add_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_zero] at h
  have heq : (2 : ℤ) * 1 - n - 0 - 2 = -n := by omega
  rw [heq] at h
  rw [h]; ring

lemma wt1_vir_comm (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (k : ℤ) (w : V) :
    A.vir k (A.mode a 0 w) = A.mode a 0 (A.vir k w) :=
  wt1_comm_vir A hcft ha (vir_one_wt1 U hcft ha) k w

lemma wt1_vir_pow_comm (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (k : ℤ)
    (d : ℕ) (w : V) : (A.vir k ^ d) (A.mode a 0 w) = A.mode a 0 ((A.vir k ^ d) w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [pow_succ', Module.End.mul_apply]; rw [ih, wt1_vir_comm U hcft ha k]

lemma vir_neg_one_inj (hcft : IsCFTType A) {n : ℤ} (hn : 1 ≤ n) {u : V}
    (hu : u ∈ A.wtSpace n) (h0 : A.vir (-1) u = 0) : u = 0 := by
  by_contra hne
  have h1 : U.inner (A.vir (-1) u) (A.vir (-1) u) = 0 := by rw [h0, U_zero_right]
  rw [vir_adj U hcft (-1), neg_neg] at h1
  have hvc := vir_comm A 1 (-1) u
  simp only [add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg, one_pow, sub_self,
    mul_zero, zero_div, zero_smul, add_zero, vir_zero A n hu, smul_smul] at hvc
  have hl : A.vir 1 (A.vir (-1) u) = A.vir (-1) (A.vir 1 u) + (2 * (n : ℂ)) • u := by
    rw [sub_eq_iff_eq_add.mp hvc, add_comm]; congr 2; ring
  rw [hl, U_add_left U, ← vir_adj U hcft 1, U_smul_left U] at h1
  simp only [map_mul, map_ofNat, map_intCast] at h1
  have hre := congr_arg Complex.re h1
  have h2 : ((2 * (n : ℂ)) * U.inner u u).re = (2 * (n : ℝ)) * (U.inner u u).re := by
    rw [U_self_eq_re]; norm_cast
  simp only [Complex.add_re, Complex.zero_re, h2] at hre
  have hnn := U.self_nonneg (A.vir 1 u)
  have hpos : 0 < (2 * (n : ℝ)) * (U.inner u u).re :=
    mul_pos (by exact_mod_cast (by omega : 0 < 2 * n)) (U_self_re_pos U hne)
  linarith

lemma vir_neg_one_pow_inj (hcft : IsCFTType A) {n : ℤ} (hn : 1 ≤ n) (d : ℕ) {u : V}
    (hu : u ∈ A.wtSpace n) (h : (A.vir (-1) ^ d) u = 0) : u = 0 := by
  induction d generalizing n u with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ, Module.End.mul_apply] at h
    have hu' : A.vir (-1) u ∈ A.wtSpace (n + 1) := by
      simpa [sub_neg_eq_add] using vir_mem A (-1) hu
    exact vir_neg_one_inj U hcft hn hu (ih (by omega) hu' h)

omit U in
lemma vir_neg_one_pow_mem (d : ℕ) {n : ℤ} {u : V} (hu : u ∈ A.wtSpace n) :
    (A.vir (-1) ^ d) u ∈ A.wtSpace (n + (d : ℤ)) := by
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := vir_mem A (-1) ih
    convert h using 2; omega

lemma vir_neg_r_vac_ne_zero (hcft : IsCFTType A) (hwt1 : A.wtSpace 1 ≠ ⊥)
    {r : ℕ} (hr : 2 ≤ r) : A.vir (-(r : ℤ)) A.vac ≠ 0 := by
  have hc2 : U.inner A.omega A.omega = (A.centralCharge / 2) * U.inner A.vac A.vac := by
    rw [show U.inner A.omega A.omega = U.inner (A.vir (-2) A.vac) (A.vir (-2) A.vac) by
      rw [vir_neg_two_vac A], ← vir_adj U hcft 2]
    have hvc := vir_comm A 2 (-2) A.vac
    rw [vir_ge_neg_one_vac A (k := 2) (by omega), map_zero, sub_zero,
      add_neg_cancel, if_pos rfl, vir_ge_neg_one_vac A (k := 0) (by omega),
      smul_zero, zero_add] at hvc
    rw [hvc, U.smul_right]; congr 1; push_cast; ring
  have homega_ne : A.omega ≠ 0 := by
    intro ho
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hwt1 with ⟨a, ha, hane⟩
    have hgr := A.grading 1 a ha
    rw [ho, map_zero, Pi.zero_apply, LinearMap.zero_apply, Int.cast_one, one_smul] at hgr
    exact hane hgr.symm
  have hvac_pos : 0 < (U.inner A.vac A.vac).re := U_self_re_pos U A.vac_ne_zero
  have hc_eq : A.centralCharge =
      ((2 * (U.inner A.omega A.omega).re / (U.inner A.vac A.vac).re : ℝ) : ℂ) := by
    rw [U_self_eq_re U A.omega, U_self_eq_re U A.vac] at hc2
    have hvne : ((U.inner A.vac A.vac).re : ℂ) ≠ 0 := by exact_mod_cast hvac_pos.ne'
    push_cast
    field_simp [hvne] at hc2 ⊢
    linear_combination -hc2
  have hc_pos : 0 < A.centralCharge.re := by
    rw [hc_eq, Complex.ofReal_re]
    exact div_pos (mul_pos two_pos (U_self_re_pos U homega_ne)) hvac_pos
  intro h0
  have hn : U.inner (A.vir (-(r : ℤ)) A.vac) (A.vir (-(r : ℤ)) A.vac) = 0 := by
    rw [h0, U_zero_right]
  rw [← vir_adj U hcft (r : ℤ)] at hn
  have hvc := vir_comm A (r : ℤ) (-(r : ℤ)) A.vac
  rw [vir_ge_neg_one_vac A (k := (r : ℤ)) (by omega), map_zero, sub_zero,
    add_neg_cancel, if_pos rfl, vir_ge_neg_one_vac A (k := 0) (by omega),
    smul_zero, zero_add] at hvc
  rw [hvc, U.smul_right, U_self_eq_re U A.vac, hc_eq] at hn
  have hre := congr_arg Complex.re hn
  have hrc : (0 : ℝ) < ((r : ℝ) ^ 3 - (r : ℝ)) / 12 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1 : (r : ℝ) ^ 3 - (r : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) + 1) := by ring
    have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    rw [h1]; positivity
  have hcc : A.centralCharge = (A.centralCharge.re : ℂ) := by rw [hc_eq, Complex.ofReal_re]
  rw [← hc_eq, hcc, Int.cast_natCast] at hre
  have hcast : ((A.centralCharge.re : ℂ) * ((r : ℂ) ^ 3 - (r : ℂ)) / 12 *
      ((U.inner A.vac A.vac).re : ℂ)).re =
      A.centralCharge.re * (((r : ℝ) ^ 3 - (r : ℝ)) / 12) * (U.inner A.vac A.vac).re := by
    have : (A.centralCharge.re : ℂ) * ((r : ℂ) ^ 3 - (r : ℂ)) / 12 *
        ((U.inner A.vac A.vac).re : ℂ) =
        ((A.centralCharge.re * (((r : ℝ) ^ 3 - (r : ℝ)) / 12) *
          (U.inner A.vac A.vac).re : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hcast, Complex.zero_re] at hre
  nlinarith [mul_pos (mul_pos hc_pos hrc) hvac_pos]

/-! ### Invariant bilinear form on `V₁` and affine Kac–Moody relations -/

noncomputable def normVac : ℝ := (U.inner A.vac A.vac).re

lemma normVac_pos : 0 < normVac U := U_self_re_pos U A.vac_ne_zero

noncomputable def bilin (a b : V) : ℂ :=
  U.inner A.vac (A.mode a 1 b) / (normVac U : ℂ)

lemma mode_one_wt1 (hcft : IsCFTType A) {a b : V} (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1) :
    A.mode a 1 b = bilin U a b • A.vac := by
  have hmem : A.mode a 1 b ∈ A.wtSpace 0 := by simpa using A.mode_mem 1 1 1 a ha b hb
  rcases cft_zero_span A hcft hmem with ⟨c, hc⟩
  have hnv : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
  suffices bilin U a b = c by rw [this, hc]
  unfold bilin
  rw [hc, U.smul_right, U_self_eq_re U A.vac]
  change c * (normVac U : ℂ) / (normVac U : ℂ) = c
  exact mul_div_cancel_right₀ c hnv

lemma bilin_eq_inner (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (b : V) :
    bilin U a b = -U.inner (U.phi a) b / (normVac U : ℂ) := by
  unfold bilin
  rw [wt1_adj U hcft ha 1 A.vac b, A.creation_neg_one]

lemma inner_eq_bilin (hcft : IsCFTType A) {a : V} (ha : a ∈ A.wtSpace 1) (b : V) :
    U.inner a b = -bilin U (U.phi a) b * (normVac U : ℂ) := by
  have hnv : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
  rw [bilin_eq_inner U hcft (U_phi_wtSpace U ha) b, U.phi_inv]
  field_simp [hnv]

lemma bilin_zero_left (b : V) : bilin U 0 b = 0 := by
  simp [bilin, U_zero_right U]

lemma bilin_zero_right (a : V) : bilin U a 0 = 0 := by
  simp [bilin, U_zero_right U]

lemma bilin_neg_left (a b : V) : bilin U (-a) b = -bilin U a b := by
  simp [bilin, U_neg_right U, neg_div]

lemma bilin_neg_right (a b : V) : bilin U a (-b) = -bilin U a b := by
  simp [bilin, U_neg_right U, neg_div]

lemma bilin_add_left (a₁ a₂ b : V) : bilin U (a₁ + a₂) b = bilin U a₁ b + bilin U a₂ b := by
  simp [bilin, U.add_right, add_div]

lemma bilin_add_right (a b₁ b₂ : V) : bilin U a (b₁ + b₂) = bilin U a b₁ + bilin U a b₂ := by
  simp [bilin, U.add_right, add_div]

lemma bilin_smul_left (c : ℂ) (a b : V) : bilin U (c • a) b = c * bilin U a b := by
  simp [bilin, U.smul_right, mul_div_assoc]

lemma bilin_smul_right (c : ℂ) (a b : V) : bilin U a (c • b) = c * bilin U a b := by
  simp [bilin, U.smul_right, mul_div_assoc]

lemma bilin_phi (hcft : IsCFTType A) {a b : V} (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1) :
    bilin U (U.phi a) (U.phi b) = conj (bilin U a b) := by
  have h := congr_arg U.phi (mode_one_wt1 U hcft ha hb)
  rw [U.phi_mode, map_smulₛₗ, U.phi_vac,
    mode_one_wt1 U hcft (U_phi_wtSpace U ha) (U_phi_wtSpace U hb)] at h
  have := sub_eq_zero.mpr h
  rw [← sub_smul] at this
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right A.vac_ne_zero)

lemma bilin_symm (hcft : IsCFTType A) {a b : V} (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1) :
    bilin U a b = bilin U b a := by
  have hba := bilin_eq_inner U hcft hb a
  have hpa := bilin_phi U hcft ha hb
  rw [bilin_eq_inner U hcft (U_phi_wtSpace U ha), U.phi_inv] at hpa
  have hconj : conj (bilin U b a) = -U.inner a (U.phi b) / (normVac U : ℂ) := by
    rw [hba, map_div₀, map_neg, Complex.conj_ofReal, ← U.conj_symm]
  exact star_injective (hpa.symm.trans hconj.symm)

lemma wt1_comm (hcft : IsCFTType A) {a b : V} (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1)
    (p r : ℤ) (w : V) :
    A.mode a p (A.mode b r w) - A.mode b r (A.mode a p w) =
      A.mode (A.mode a 0 b) (p + r) w +
        if p + r = 0 then ((p : ℂ) * bilin U a b) • w else 0 := by
  rw [mode_comm A a b w p r, finsum_eq_sum_of_support_subset _ (s := {0, 1})]
  · rw [Finset.sum_pair zero_ne_one]
    simp only [cBinom_zero_right, cBinom_one_right, Nat.cast_zero, Nat.cast_one, one_smul,
      sub_zero, mode_one_wt1 U hcft ha hb, map_smul, Pi.smul_apply,
      LinearMap.smul_apply, A.vacuum_mode]
    have hcond : (p + r - 1 = -1) ↔ (p + r = 0) := by omega
    by_cases hpr : p + r = 0
    · have hpr1 : p + r - 1 = -1 := hcond.mpr hpr
      rw [if_pos hpr1, if_pos hpr]; simp [smul_smul]
    · have hpr' : p + r - 1 ≠ -1 := mt hcond.mp hpr
      rw [if_neg hpr', if_neg hpr]; simp
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    by_contra hnot
    have h0 : j ≠ 0 := fun h => hnot (by simp [h])
    have h1 : j ≠ 1 := fun h => hnot (by simp [h])
    have hj2 : 2 ≤ j := by omega
    have h0 : A.mode a (j : ℤ) b = 0 :=
      cft_neg_zero A hcft (n := 1 + 1 - (j : ℤ) - 1) (by omega) (A.mode_mem 1 1 (j : ℤ) a ha b hb)
    exact hj (by simp [h0])

lemma bilin_ad_inv (hcft : IsCFTType A) {z a b : V}
    (hz : z ∈ A.wtSpace 1) (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1) :
    bilin U (A.mode z 0 a) b = -bilin U a (A.mode z 0 b) := by
  have hza : A.mode z 0 a ∈ A.wtSpace 1 := by simpa using A.mode_mem 1 1 0 z hz a ha
  have hzb : A.mode z 0 b ∈ A.wtSpace 1 := by simpa using A.mode_mem 1 1 0 z hz b hb
  have h1 : A.mode z 0 (A.mode a 1 b) = 0 := by
    rw [mode_one_wt1 U hcft ha hb, map_smul, A.creation_nonneg z 0 le_rfl, smul_zero]
  have h2 := wt1_comm U hcft hz ha 0 1 b
  simp only [zero_add, Int.cast_zero, zero_mul, zero_smul, ite_self, add_zero, h1, zero_sub] at h2
  rw [mode_one_wt1 U hcft hza hb, mode_one_wt1 U hcft ha hzb, ← neg_smul] at h2
  exact (smul_left_injective ℂ A.vac_ne_zero) h2.symm

lemma wt1_skew (hcft : IsCFTType A) {a b : V} (ha : a ∈ A.wtSpace 1) (hb : b ∈ A.wtSpace 1) :
    A.mode a (-1) b - A.mode b (-1) a = A.vir (-1) (A.mode a 0 b) := by
  have h := wt1_comm U hcft ha hb (-1) (-1) A.vac
  rw [A.creation_neg_one b, A.creation_neg_one a] at h
  rw [h]
  have hne : (-1 : ℤ) + -1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, add_zero, vir_neg_one_apply]
  congr 1

/-! ### Multiplicity-free `𝔤`-module lemmas and Schur's lemma -/

omit U in
lemma gLinear_ker_isG {W₁ W₂ : Submodule ℂ V} (hW₁ : IsGSubmodule A W₁)
    {φ : W₁ →ₗ[ℂ] W₂} (hφ : IsGLinear A φ) :
    IsGSubmodule A (Submodule.map W₁.subtype (LinearMap.ker φ)) := by
  rintro a ha _ ⟨u, hu, rfl⟩
  refine ⟨⟨A.mode a 0 u.1, hW₁ a ha u.1 u.2⟩, ?_, rfl⟩
  change φ _ = 0; apply Subtype.ext
  rw [hφ a ha u (hW₁ a ha u.1 u.2), LinearMap.mem_ker.mp hu]
  simp

omit U in
lemma gLinear_range_isG {W₁ W₂ : Submodule ℂ V} (hW₁ : IsGSubmodule A W₁)
    {φ : W₁ →ₗ[ℂ] W₂} (hφ : IsGLinear A φ) :
    IsGSubmodule A (Submodule.map W₂.subtype (LinearMap.range φ)) := by
  rintro a ha _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨φ ⟨A.mode a 0 u.1, hW₁ a ha u.1 u.2⟩, ⟨_, rfl⟩, ?_⟩
  exact hφ a ha u (hW₁ a ha u.1 u.2)

omit U in
lemma areGIso_of_nonzero_hom {W₁ W₂ : Submodule ℂ V}
    (h1 : IsSimpleGSubmodule A W₁) (h2 : IsSimpleGSubmodule A W₂)
    {φ : W₁ →ₗ[ℂ] W₂} (hφ : IsGLinear A φ) (hne : φ ≠ 0) : AreGIso A W₁ W₂ := by
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    set K := Submodule.map W₁.subtype (LinearMap.ker φ)
    have hKle : K ≤ W₁ := fun _ ⟨u, _, hu⟩ => hu ▸ u.2
    rcases h1.2.2 K hKle (gLinear_ker_isG h1.2.1 hφ) with h0 | htop
    · rw [Submodule.eq_bot_iff] at h0 ⊢
      intro u hu; apply Subtype.ext
      exact h0 u.1 ⟨u, hu, rfl⟩
    · exfalso; apply hne; ext u
      have huK : u.1 ∈ K := by rw [htop]; exact u.2
      rcases huK with ⟨u', hu', heq⟩
      have : u = u' := Subtype.ext heq.symm
      rw [this, LinearMap.mem_ker.mp hu']; rfl
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    set R := Submodule.map W₂.subtype (LinearMap.range φ)
    have hRle : R ≤ W₂ := fun _ ⟨w, _, hw⟩ => hw ▸ w.2
    rcases h2.2.2 R hRle (gLinear_range_isG h1.2.1 hφ) with h0 | htop
    · exfalso; apply hne; ext u
      exact (Submodule.eq_bot_iff _).mp h0 (φ u).1 ⟨φ u, ⟨u, rfl⟩, rfl⟩
    · rw [Submodule.eq_top_iff']
      intro w
      have hwR : w.1 ∈ R := by rw [htop]; exact w.2
      rcases hwR with ⟨w', hw', heq⟩
      have : w = w' := Subtype.ext heq.symm
      exact this ▸ hw'
  exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

omit U in
lemma areGIso_symm {W₁ W₂ : Submodule ℂ V} (h1 : IsGSubmodule A W₁) (_h2 : IsGSubmodule A W₂)
    (h : AreGIso A W₁ W₂) : AreGIso A W₂ W₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun a ha w hw => ?_⟩
  set u := e.symm w
  have hu : A.mode a 0 u.1 ∈ W₁ := h1 a ha u.1 u.2
  have h' : e ⟨A.mode a 0 u.1, hu⟩ = ⟨A.mode a 0 w.1, hw⟩ := by
    apply Subtype.ext; simpa [u] using he a ha u hu
  change (e.symm _).1 = (A.mode a 0 (e.symm w).1); rw [← h', e.symm_apply_apply]

omit U in
lemma areGIso_trans {W₁ W₂ W₃ : Submodule ℂ V} (h2 : IsGSubmodule A W₂)
    (h12 : AreGIso A W₁ W₂) (h23 : AreGIso A W₂ W₃) : AreGIso A W₁ W₃ := by
  rcases h12 with ⟨e₁, he₁⟩; rcases h23 with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, fun a ha u hu => ?_⟩
  have hmid : A.mode a 0 (e₁ u).1 ∈ W₂ := h2 a ha (e₁ u).1 (e₁ u).2
  have h1 : e₁ ⟨A.mode a 0 u.1, hu⟩ = ⟨A.mode a 0 (e₁ u).1, hmid⟩ := Subtype.ext (he₁ a ha u hu)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, h1]
  exact he₂ a ha (e₁ u) hmid

lemma orthog_gSubmodules (hcft : IsCFTType A) {W₁ W₂ : Submodule ℂ V}
    [Module.Finite ℂ W₂] (h1 : IsSimpleGSubmodule A W₁) (h2 : IsSimpleGSubmodule A W₂)
    (hniso : ¬ AreGIso A W₁ W₂) : ∀ x ∈ W₁, ∀ y ∈ W₂, U.inner x y = 0 := by
  -- Gram-Schmidt / finite-dim Riesz representation on W₂
  have hriesz : ∀ x : V, ∃ z : W₂, ∀ y : W₂, U.inner y.1 z.1 = U.inner y.1 x := by
    intro x
    set P : Submodule ℂ V := {
      carrier := {w ∈ W₂ | ∀ y : W₂, U.inner y.1 w = 0}
      add_mem' := fun {a b} ha hb => ⟨W₂.add_mem ha.1 hb.1, fun y => by simp [U.add_right, ha.2, hb.2]⟩
      zero_mem' := ⟨W₂.zero_mem, fun y => U_zero_right U y.1⟩
      smul_mem' := fun c {a} ha => ⟨W₂.smul_mem c ha.1, fun y => by simp [U.smul_right, ha.2]⟩ }
    -- Prove by induction on finrank ℂ W₂ via orthonormal basis
    clear P
    have : ∀ (S : Submodule ℂ V), Module.Finite ℂ S →
        ∃ z : S, ∀ y : S, U.inner y.1 z.1 = U.inner y.1 x := by
      intro S hS
      generalize hd : Module.finrank ℂ S = d
      induction d generalizing S x with
      | zero =>
        have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hd
        refine ⟨0, fun y => ?_⟩
        have hy : y.1 = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact y.2
        simp [hy, U_zero_left]
      | succ d ih =>
        have hne : S ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hd; exact Nat.succ_ne_zero d hd.symm
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨e, he, he0⟩
        have hee : U.inner e e ≠ 0 := fun h0 => he0 (U.self_eq_zero e h0)
        let S' : Submodule ℂ V := {
          carrier := {w ∈ S | U.inner e w = 0}
          add_mem' := fun {_ _} ha hb => ⟨S.add_mem ha.1 hb.1, by simp [U.add_right, ha.2, hb.2]⟩
          zero_mem' := ⟨S.zero_mem, U_zero_right U e⟩
          smul_mem' := fun c {_} ha => ⟨S.smul_mem c ha.1, by simp [U.smul_right, ha.2]⟩ }
        have hSle : S' ≤ S := fun _ hw => hw.1
        have hS'fin : Module.Finite ℂ S' := by
          let inc : S' →ₗ[ℂ] S := Submodule.inclusion hSle
          exact Module.Finite.of_injective inc (Submodule.inclusion_injective hSle)
        have hdisj : Disjoint (Submodule.span ℂ {e}) S' := by
          rw [Submodule.disjoint_def]
          intro w hw1 hw2
          rw [Submodule.mem_span_singleton] at hw1
          rcases hw1 with ⟨c, rfl⟩
          have := hw2.2; rw [U.smul_right] at this
          rw [(mul_eq_zero.mp this).resolve_right hee, zero_smul]
        have hsup : Submodule.span ℂ {e} ⊔ S' = S := by
          apply le_antisymm
          · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he) hSle
          · intro w hw
            set c := U.inner e w / U.inner e e
            have hmem : w - c • e ∈ S' := by
              refine ⟨S.sub_mem hw (S.smul_mem c he), ?_⟩
              simp only [U_sub_right, U.smul_right, c, div_mul_cancel₀ _ hee, sub_self]
            have : w = c • e + (w - c • e) := by abel
            rw [this]
            exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hmem
        have hd' : Module.finrank ℂ S' = d := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {e}) S'
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he0, hd] at h1
          omega
        set c₀ := U.inner e x / U.inner e e
        obtain ⟨z', hz'⟩ := ih (x - c₀ • e) S' hS'fin hd'
        refine ⟨⟨c₀ • e + z'.1, S.add_mem (S.smul_mem c₀ he) z'.2.1⟩, fun y => ?_⟩
        set cy := U.inner e y.1 / U.inner e e
        have hy' : y.1 - cy • e ∈ S' :=
          ⟨S.sub_mem y.2 (S.smul_mem cy he),
            by simp [U_sub_right, U.smul_right, cy, div_mul_cancel₀ _ hee]⟩
        have hye : y.1 = cy • e + (y.1 - cy • e) := by abel
        have hz'e : U.inner (y.1 - cy • e) e = 0 := by
          rw [U.conj_symm, hy'.2, map_zero]
        have hez' : U.inner e z'.1 = 0 := z'.2.2
        have hsub := hz' ⟨y.1 - cy • e, hy'⟩
        rw [U_sub_right, U.smul_right, hz'e, mul_zero, sub_zero] at hsub
        conv_lhs => rw [hye, U_add_left, U.add_right, U.add_right, U_smul_left, U.smul_right,
          U_smul_left, hez', mul_zero, add_zero, U.smul_right, hz'e, mul_zero, zero_add, hsub]
        conv_rhs => rw [hye, U_add_left, U_smul_left]
        simp only [c₀, div_mul_cancel₀ _ hee]
    exact this W₂ inferInstance
  have huniq : ∀ z₁ z₂ : W₂, (∀ y : W₂, U.inner y.1 z₁.1 = U.inner y.1 z₂.1) → z₁ = z₂ := by
    intro z₁ z₂ h; apply Subtype.ext
    have h1 := sub_eq_zero.mpr (h (z₁ - z₂))
    rw [← U_sub_right] at h1
    exact sub_eq_zero.mp (U.self_eq_zero _ h1)
  let projFun : W₁ → W₂ := fun x => (hriesz x.1).choose
  have hproj : ∀ (x : W₁) (y : W₂), U.inner y.1 (projFun x).1 = U.inner y.1 x.1 :=
    fun x y => (hriesz x.1).choose_spec y
  let φ : W₁ →ₗ[ℂ] W₂ := {
    toFun := projFun
    map_add' := fun x₁ x₂ => huniq _ _ fun y => by
      simp [hproj, U.add_right]
    map_smul' := fun c x => huniq _ _ fun y => by
      simp [hproj, U.smul_right] }
  have hφ : IsGLinear A φ := by
    intro a ha x hx
    have hpa : U.phi a ∈ A.wtSpace 1 := U_phi_wtSpace U ha
    have hmem : A.mode a 0 (φ x).1 ∈ W₂ := h2.2.1 a ha (φ x).1 (φ x).2
    suffices φ ⟨A.mode a 0 x.1, hx⟩ = ⟨A.mode a 0 (φ x).1, hmem⟩ from congr_arg Subtype.val this
    apply huniq; intro y
    have hy' : A.mode (U.phi a) 0 y.1 ∈ W₂ := h2.2.1 _ hpa y.1 y.2
    change U.inner y.1 (projFun ⟨A.mode a 0 x.1, hx⟩).1 = U.inner y.1 (A.mode a 0 (projFun x).1)
    rw [hproj, wt1_adj U hcft ha 0, wt1_adj U hcft ha 0, neg_zero]
    exact congr_arg Neg.neg (hproj x ⟨A.mode (U.phi a) 0 y.1, hy'⟩).symm
  have hφ0 : φ = 0 := by
    by_contra hne; exact hniso (areGIso_of_nonzero_hom h1 h2 hφ hne)
  intro x hx y hy
  have := hproj ⟨x, hx⟩ ⟨y, hy⟩
  have h0 : (projFun ⟨x, hx⟩).1 = 0 := by
    change (φ ⟨x, hx⟩).1 = 0; simp [hφ0]
  rw [h0, U_zero_right] at this
  rw [U.conj_symm, ← this, map_zero]

lemma mf_simple_eq_unique (hcft : IsCFTType A) {W : Submodule ℂ V} [Module.Finite ℂ W]
    {ι : Type} {M : ι → Submodule ℂ V} (hmf : IsMultiplicityFreeDecomp A W M)
    {S : Submodule ℂ V} (hSle : S ≤ W) (hS : IsSimpleGSubmodule A S) :
    ∃ i : ι, S = M i := by
  have hfin : ∀ i, Module.Finite ℂ (M i) := fun i =>
    Module.Finite.of_injective (Submodule.inclusion (hmf.1 i).1)
      (Submodule.inclusion_injective (hmf.1 i).1)
  have hSfin : Module.Finite ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion hSle) (Submodule.inclusion_injective hSle)
  have hex : ∃ i : ι, AreGIso A S (M i) := by
    by_contra hall; push Not at hall
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hS.1 with ⟨x, hx, hx0⟩
    have horth : ∀ y ∈ ⨆ i, M i, U.inner x y = 0 := by
      intro y hy
      refine Submodule.iSup_induction M (motive := fun y => U.inner x y = 0) hy ?_ ?_ ?_
      · intro i y hy
        have := hfin i
        exact orthog_gSubmodules U hcft hS (hmf.1 i).2 (hall i) x hx y hy
      · exact U_zero_right U x
      · intro y₁ y₂ h1 h2; rw [U.add_right, h1, h2, add_zero]
    exact hx0 (U.self_eq_zero x (horth x (hmf.2.1.symm ▸ hSle hx)))
  rcases hex with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have horth_other : ∀ j, j ≠ i → ∀ x ∈ S, ∀ y ∈ M j, U.inner x y = 0 := by
    intro j hji
    have := hfin j
    refine orthog_gSubmodules U hcft hS (hmf.1 j).2 fun hSj => hmf.2.2.2 i j hji.symm ?_
    exact areGIso_trans hS.2.1 (areGIso_symm hS.2.1 (hmf.1 i).2.2.1 hi) hSj
  have hSleMi : S ≤ M i := by
    intro x hx
    have hxW : x ∈ ⨆ k, M k := hmf.2.1.symm ▸ hSle hx
    have hsplit : (⨆ k, M k) = M i ⊔ (⨆ j ∈ ({i}ᶜ : Set ι), M j) := by
      apply le_antisymm
      · refine iSup_le fun k => ?_
        by_cases hki : k = i
        · subst hki; exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂_of_le k hki le_rfl)
      · exact sup_le (le_iSup M i) (iSup₂_le fun j _ => le_iSup M j)
    rw [hsplit, Submodule.mem_sup] at hxW
    rcases hxW with ⟨y, hy, z, hz, hyz⟩
    have hz0 : z = 0 := by
      have horth_z : ∀ w ∈ S ⊔ M i, U.inner w z = 0 := by
        intro w hw
        rw [Submodule.mem_sup] at hw
        rcases hw with ⟨s, hs, m, hm, rfl⟩
        rw [U_add_left]
        have hs0 : U.inner s z = 0 := by
          refine Submodule.iSup_induction (fun j => ⨆ (_ : j ∈ ({i}ᶜ : Set ι)), M j)
            (motive := fun t => U.inner s t = 0) hz ?_ (U_zero_right U s)
            (fun _ _ h1 h2 => by simp [U.add_right, h1, h2])
          intro j t ht
          by_cases hji : j = i
          · simp [hji] at ht; simp [ht, U_zero_right]
          · have hji' : j ∈ ({i}ᶜ : Set ι) := hji
            simp only [ciSup_pos hji'] at ht
            exact horth_other j hji s hs t ht
        have hm0 : U.inner m z = 0 := by
          refine Submodule.iSup_induction (fun j => ⨆ (_ : j ∈ ({i}ᶜ : Set ι)), M j)
            (motive := fun t => U.inner m t = 0) hz ?_ (U_zero_right U m)
            (fun _ _ h1 h2 => by simp [U.add_right, h1, h2])
          intro j t ht
          by_cases hji : j = i
          · simp [hji] at ht; simp [ht, U_zero_right]
          · have hji' : j ∈ ({i}ᶜ : Set ι) := hji
            simp only [ciSup_pos hji'] at ht
            have := hfin j
            exact orthog_gSubmodules U hcft (hmf.1 i).2 (hmf.1 j).2
              (hmf.2.2.2 i j (Ne.symm hji)) m hm t ht
        rw [hs0, hm0, add_zero]
      have hzm : z ∈ S ⊔ M i := by
        have : z = x - y := by rw [← hyz]; abel
        rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
      exact U.self_eq_zero z (horth_z z hzm)
    rw [hz0, add_zero] at hyz; exact hyz ▸ hy
  exact ((hmf.1 i).2.2.2 S hSleMi hS.2.1).resolve_left hS.1

lemma mf_no_two (hcft : IsCFTType A) {W : Submodule ℂ V} [Module.Finite ℂ W]
    {ι : Type} {M : ι → Submodule ℂ V} (hmf : IsMultiplicityFreeDecomp A W M)
    {S₁ S₂ : Submodule ℂ V} (h1le : S₁ ≤ W) (h2le : S₂ ≤ W)
    (h1 : IsSimpleGSubmodule A S₁) (h2 : IsSimpleGSubmodule A S₂)
    (hne : S₁ ≠ S₂) (hiso : AreGIso A S₁ S₂) : False := by
  obtain ⟨i₁, rfl⟩ := mf_simple_eq_unique U hcft hmf h1le h1
  obtain ⟨i₂, rfl⟩ := mf_simple_eq_unique U hcft hmf h2le h2
  exact hmf.2.2.2 i₁ i₂ (fun h => hne (h ▸ rfl)) hiso

omit U in
lemma span_singleton_simple {v : V} (hv : v ≠ 0) (hfix : ∀ a ∈ A.wtSpace 1, A.mode a 0 v = 0) :
    IsSimpleGSubmodule A (Submodule.span ℂ {v}) := by
  refine ⟨(fun hb => hv ((Submodule.eq_bot_iff _).mp hb v (Submodule.mem_span_singleton_self v))), ?_, ?_⟩
  · intro a ha w hw
    rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
    rw [map_smul, hfix a ha, smul_zero]; exact Submodule.zero_mem _
  · intro S hSle _
    by_cases h0 : S = ⊥
    · exact Or.inl h0
    · right; apply le_antisymm hSle
      rcases Submodule.exists_mem_ne_zero_of_ne_bot h0 with ⟨w, hw, hw0⟩
      rcases Submodule.mem_span_singleton.mp (hSle hw) with ⟨c, rfl⟩
      have hc : c ≠ 0 := fun hc => hw0 (by simp [hc])
      rw [Submodule.span_singleton_le_iff_mem]
      simpa [hc] using S.smul_mem c⁻¹ hw

lemma mf_fixed_collinear (hcft : IsCFTType A) {W : Submodule ℂ V} [Module.Finite ℂ W]
    {ι : Type} {M : ι → Submodule ℂ V} (hmf : IsMultiplicityFreeDecomp A W M)
    {u v : V} (huW : u ∈ W) (hvW : v ∈ W) (hu0 : u ≠ 0)
    (huf : ∀ a ∈ A.wtSpace 1, A.mode a 0 u = 0)
    (hvf : ∀ a ∈ A.wtSpace 1, A.mode a 0 v = 0) : ∃ c : ℂ, v = c • u := by
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hv0]⟩
  by_contra hnot
  have hne : Submodule.span ℂ {u} ≠ Submodule.span ℂ {v} := by
    intro heq
    have : v ∈ Submodule.span ℂ {u} := heq ▸ Submodule.mem_span_singleton_self v
    rcases Submodule.mem_span_singleton.mp this with ⟨c, hc⟩
    exact hnot ⟨c, hc.symm⟩
  have hiso : AreGIso A (Submodule.span ℂ {u}) (Submodule.span ℂ {v}) := by
    have e1 := LinearEquiv.toSpanNonzeroSingleton ℂ V u hu0
    have e2 := LinearEquiv.toSpanNonzeroSingleton ℂ V v hv0
    refine ⟨e1.symm.trans e2, fun a ha x hx => ?_⟩
    rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hcx⟩
    have h0 : A.mode a 0 x.1 = 0 := by rw [← hcx, map_smul, huf a ha, smul_zero]
    have h0' : A.mode a 0 ((e1.symm.trans e2) x).1 = 0 := by
      rcases Submodule.mem_span_singleton.mp ((e1.symm.trans e2) x).2 with ⟨d, hdx⟩
      rw [← hdx, map_smul, hvf a ha, smul_zero]
    have hxz : (⟨A.mode a 0 x.1, hx⟩ : Submodule.span ℂ {u}) = 0 := Subtype.ext h0
    change ((e1.symm.trans e2) _).1 = A.mode a 0 ((e1.symm.trans e2) x).1
    rw [hxz, map_zero, Submodule.coe_zero, h0']
  exact mf_no_two U hcft hmf ((Submodule.span_singleton_le_iff_mem _ _).mpr huW)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hvW)
    (span_singleton_simple hu0 huf) (span_singleton_simple hv0 hvf) hne hiso

omit U in
lemma mem_rest_disjoint {ι : Type} {M : ι → Submodule ℂ V} (hind : iSupIndep M) (i₀ : ι)
    {x : V} (hx1 : x ∈ M i₀) (hx2 : x ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j) : x = 0 := by
  have hd : Disjoint (M i₀) (⨆ j ∈ ({i₀}ᶜ : Set ι), M j) := hind i₀
  exact Submodule.disjoint_def.mp hd x hx1 hx2

lemma mf_orthog_rest (hcft : IsCFTType A) {W : Submodule ℂ V} [Module.Finite ℂ W]
    {ι : Type} {M : ι → Submodule ℂ V} (hmf : IsMultiplicityFreeDecomp A W M) (i₀ : ι)
    {x y : V} (hx : x ∈ M i₀) (hy : y ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j) :
    U.inner x y = 0 := by
  refine Submodule.iSup_induction (fun j => ⨆ (_ : j ∈ ({i₀}ᶜ : Set ι)), M j)
    (motive := fun t => U.inner x t = 0) hy ?_ (U_zero_right U x)
    (fun _ _ h1 h2 => by simp [U.add_right, h1, h2])
  intro j t ht
  by_cases hj : j = i₀
  · simp [hj] at ht; simp [ht, U_zero_right]
  · have hj' : j ∈ ({i₀}ᶜ : Set ι) := hj
    simp only [ciSup_pos hj'] at ht
    have : Module.Finite ℂ (M j) :=
      Module.Finite.of_injective (Submodule.inclusion (hmf.1 j).1)
        (Submodule.inclusion_injective (hmf.1 j).1)
    exact orthog_gSubmodules U hcft (hmf.1 i₀).2 (hmf.1 j).2
      (hmf.2.2.2 i₀ j (Ne.symm hj)) x hx t ht

lemma map_vir_pow_simple (hcft : IsCFTType A) {n : ℤ} (hn : 1 ≤ n)
    (hS : IsSimpleGSubmodule A (A.wtSpace n)) (d : ℕ) :
    IsSimpleGSubmodule A (Submodule.map (A.vir (-1) ^ d) (A.wtSpace n)) ∧
      AreGIso A (A.wtSpace n) (Submodule.map (A.vir (-1) ^ d) (A.wtSpace n)) := by
  set T := A.vir (-1) ^ d
  set W := Submodule.map T (A.wtSpace n)
  let f : A.wtSpace n →ₗ[ℂ] W := {
    toFun := fun u => ⟨T u.1, ⟨u.1, u.2, rfl⟩⟩
    map_add' := fun u₁ u₂ => Subtype.ext (map_add T u₁.1 u₂.1)
    map_smul' := fun c u => Subtype.ext (map_smul T c u.1) }
  have hbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ h => Subtype.ext ?_, fun w => ?_⟩
    · have : T (u₁.1 - u₂.1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val h
      exact sub_eq_zero.mp (vir_neg_one_pow_inj U hcft hn d (Submodule.sub_mem _ u₁.2 u₂.2) this)
    · rcases w.2 with ⟨u, hu, hTu⟩
      exact ⟨⟨u, hu⟩, Subtype.ext hTu⟩
  have hW_g : IsGSubmodule A W := by
    rintro a ha _ ⟨u, hu, rfl⟩
    refine ⟨A.mode a 0 u, hS.2.1 a ha u hu, wt1_vir_pow_comm U hcft ha (-1) d u⟩
  have hf_g : IsGLinear A f := fun a ha u _ => wt1_vir_pow_comm U hcft ha (-1) d u.1
  have hW_ne : W ≠ ⊥ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hS.1 with ⟨u, hu, hu0⟩
    intro hb
    have hTu : T u = 0 := (Submodule.eq_bot_iff _).mp hb (T u) ⟨u, hu, rfl⟩
    exact hu0 (vir_neg_one_pow_inj U hcft hn d hu hTu)
  refine ⟨⟨hW_ne, hW_g, fun K hKle hKg => ?_⟩, ⟨LinearEquiv.ofBijective f hbij, hf_g⟩⟩
  set K₀ : Submodule ℂ V := (A.wtSpace n) ⊓ Submodule.comap T K
  have hK₀_g : IsGSubmodule A K₀ := fun a ha u hu =>
    ⟨hS.2.1 a ha u hu.1, by
      show T (A.mode a 0 u) ∈ K
      rw [wt1_vir_pow_comm U hcft ha (-1) d u]; exact hKg a ha (T u) hu.2⟩
  rcases hS.2.2 K₀ inf_le_left hK₀_g with h0 | htop
  · left; rw [Submodule.eq_bot_iff]
    intro w hw
    rcases hKle hw with ⟨u, hu, rfl⟩
    have hmem : u ∈ K₀ := ⟨hu, hw⟩
    rw [h0, Submodule.mem_bot] at hmem; rw [hmem, map_zero]
  · right; apply le_antisymm hKle
    rintro _ ⟨u, hu, rfl⟩
    have hmem : u ∈ K₀ := htop.symm ▸ hu
    exact hmem.2

/-! ### Case `t ≥ 3` for `(r, s) = (1, 1)`: two orthogonal copies of `V₁` in `Vₜ` -/

omit U in
lemma vir_one_pow_vir_neg_one_pow_kill (d : ℕ) {n : ℤ} {w : V}
    (hwn : w ∈ A.wtSpace n) (hw1 : A.vir 1 w = 0) :
    (A.vir 1 ^ (d + 1)) ((A.vir (-1) ^ d) w) = 0 := by
  have hstep : ∀ (k : ℕ), A.vir 1 ((A.vir (-1) ^ (k + 1)) w) =
      (((k : ℂ) + 1) * (2 * (n : ℂ) + (k : ℂ))) • ((A.vir (-1) ^ k) w) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one, pow_zero, Module.End.one_apply]
      have hvc := vir_comm A 1 (-1) w
      simp only [hw1, map_zero, sub_zero, add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg,
        one_pow, sub_self, mul_zero, zero_div, zero_smul, add_zero, vir_zero A n hwn,
        smul_smul] at hvc
      rw [hvc]; congr 1; push_cast; ring
    | succ k ih =>
      rw [show (A.vir (-1) ^ (k + 1 + 1)) w = A.vir (-1) ((A.vir (-1) ^ (k + 1)) w) by
        rw [pow_succ', Module.End.mul_apply]]
      have hvc := vir_comm A 1 (-1) ((A.vir (-1) ^ (k + 1)) w)
      have hmem := vir_neg_one_pow_mem (k + 1) hwn
      simp only [add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg, one_pow, sub_self,
        mul_zero, zero_div, zero_smul, add_zero, vir_zero A _ hmem, smul_smul] at hvc
      rw [sub_eq_iff_eq_add.mp hvc, ih, map_smul,
        show A.vir (-1) ((A.vir (-1) ^ k) w) = (A.vir (-1) ^ (k + 1)) w by
          rw [← Module.End.mul_apply, ← pow_succ'], ← add_smul]
      congr 1; push_cast; ring
  induction d with
  | zero => simpa using hw1
  | succ d ih =>
    rw [show A.vir 1 ^ (d + 1 + 1) = (A.vir 1 ^ (d + 1)) * A.vir 1 by rw [pow_succ],
      Module.End.mul_apply, hstep d, map_smul, ih, smul_zero]

lemma not_mf_wt_ge_three (hcft : IsCFTType A) (h1 : IsSimpleGSubmodule A (A.wtSpace 1))
    {t : ℕ} (ht : 3 ≤ t) {ι : Type} {M : ι → Submodule ℂ V}
    (hmf : IsMultiplicityFreeDecomp A (A.wtSpace (t : ℤ)) M) : False := by
  have : Module.Finite ℂ (A.wtSpace (t : ℤ)) := A.wtSpace_finite (t : ℤ)
  let Q : Module.End ℂ V := A.vir (-2) - (2⁻¹ : ℂ) • (A.vir (-1) ^ 2)
  have hQ_mem : ∀ a ∈ A.wtSpace 1, Q a ∈ A.wtSpace 3 := by
    intro a ha
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · simpa using vir_mem A (-2) ha
    · simpa using vir_neg_one_pow_mem 2 ha
  have hQ_l1 : ∀ a ∈ A.wtSpace 1, A.vir 1 (Q a) = 0 := by
    intro a ha
    have ha1 : A.vir 1 a = 0 := vir_one_wt1 U hcft ha
    have h12 : A.vir 1 (A.vir (-2) a) = (3 : ℂ) • A.vir (-1) a := by
      have hvc := vir_comm A 1 (-2) a
      have hne : (1 : ℤ) + -2 ≠ 0 := by omega
      simp only [ha1, map_zero, sub_zero, hne, ↓reduceIte, add_zero] at hvc
      rw [hvc, show (1 : ℤ) + -2 = -1 by omega]; congr 1; norm_num
    have h11 : A.vir 1 ((A.vir (-1) ^ 2) a) = (6 : ℂ) • A.vir (-1) a := by
      rw [sq, Module.End.mul_apply]
      have hvc1 := vir_comm A 1 (-1) a
      simp only [ha1, map_zero, sub_zero, add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg,
        one_pow, sub_self, mul_zero, zero_div, zero_smul, add_zero, vir_zero A 1 ha,
        smul_smul] at hvc1
      have hvc2 := vir_comm A 1 (-1) (A.vir (-1) a)
      have hmem1 : A.vir (-1) a ∈ A.wtSpace 2 := by simpa using vir_mem A (-1) ha
      simp only [add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg, one_pow, sub_self,
        mul_zero, zero_div, zero_smul, add_zero, vir_zero A 2 hmem1, smul_smul] at hvc2
      rw [sub_eq_iff_eq_add.mp hvc2, hvc1, map_smul, ← add_smul]
      congr 1; norm_num
    simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h12, h11]
    module
  have hQ_inj : ∀ a ∈ A.wtSpace 1, a ≠ 0 → Q a ≠ 0 := by
    intro a ha ha0 hQa
    have ha1 : A.vir 1 a = 0 := vir_one_wt1 U hcft ha
    have ha2 : A.vir 2 a = 0 :=
      cft_neg_zero A hcft (n := 1 - 2) (by omega) (vir_mem A 2 ha)
    have h0 : U.inner (A.vir (-2) a) (Q a) = 0 := by rw [hQa, U_zero_right]
    simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, U_sub_right, U.smul_right] at h0
    have h22 : U.inner (A.vir (-2) a) (A.vir (-2) a) =
        (4 + A.centralCharge / 2) * U.inner a a := by
      rw [← vir_adj U hcft 2]
      have hvc := vir_comm A 2 (-2) a
      rw [ha2, map_zero, sub_zero, add_neg_cancel, if_pos rfl, vir_zero A 1 ha, smul_smul] at hvc
      rw [hvc, U.add_right, U.smul_right, U.smul_right]; push_cast; ring
    have h12 : U.inner ((A.vir (-1) ^ 2) a) (A.vir (-2) a) = (6 : ℂ) * U.inner a a := by
      rw [sq, Module.End.mul_apply, ← vir_adj U hcft 1, ← vir_adj U hcft 1]
      have hvc1 := vir_comm A 1 (-2) a
      have hne : (1 : ℤ) + -2 ≠ 0 := by omega
      simp only [ha1, map_zero, sub_zero, hne, ↓reduceIte, add_zero] at hvc1
      have hvc2 := vir_comm A 1 (-1) a
      simp only [ha1, map_zero, sub_zero, add_neg_cancel, ↓reduceIte, Int.cast_one, Int.cast_neg,
        one_pow, sub_self, mul_zero, zero_div, zero_smul, add_zero, vir_zero A 1 ha,
        smul_smul] at hvc2
      rw [hvc1, show (1 : ℤ) + -2 = -1 by omega, map_smul, hvc2, smul_smul, U.smul_right]
      congr 1; norm_num
    have h21 : U.inner (A.vir (-2) a) ((A.vir (-1) ^ 2) a) = (6 : ℂ) * U.inner a a := by
      rw [U.conj_symm, h12, map_mul, ← U.conj_symm, map_ofNat]
    have hc_re : 0 ≤ A.centralCharge.re ∧ A.centralCharge.im = 0 := by
      have hc2 : U.inner A.omega A.omega = (A.centralCharge / 2) * U.inner A.vac A.vac := by
        rw [show U.inner A.omega A.omega = U.inner (A.vir (-2) A.vac) (A.vir (-2) A.vac) by
          rw [vir_neg_two_vac A], ← vir_adj U hcft 2]
        have hvc := vir_comm A 2 (-2) A.vac
        rw [vir_ge_neg_one_vac A (k := 2) (by omega), map_zero, sub_zero,
          add_neg_cancel, if_pos rfl, vir_ge_neg_one_vac A (k := 0) (by omega),
          smul_zero, zero_add] at hvc
        rw [hvc, U.smul_right]; congr 1; push_cast; ring
      rw [U_self_eq_re U A.omega, U_self_eq_re U A.vac] at hc2
      have hvpos := U_self_re_pos U A.vac_ne_zero
      have hvne : ((U.inner A.vac A.vac).re : ℂ) ≠ 0 := by exact_mod_cast hvpos.ne'
      have hceq : A.centralCharge =
          ((2 * (U.inner A.omega A.omega).re / (U.inner A.vac A.vac).re : ℝ) : ℂ) := by
        push_cast; field_simp [hvne] at hc2 ⊢; linear_combination -hc2
      rw [hceq]; exact ⟨div_nonneg (mul_nonneg zero_le_two (U.self_nonneg _)) hvpos.le, by simp⟩
    rw [h22, h21] at h0
    have heq : (1 + A.centralCharge / 2) * U.inner a a = 0 := by linear_combination h0
    have hc_eq : A.centralCharge = (A.centralCharge.re : ℂ) :=
      Complex.ext rfl (by simp [hc_re.2])
    rcases mul_eq_zero.mp heq with h10 | haa
    · have hre := congr_arg Complex.re h10
      rw [hc_eq] at hre
      have : ((1 : ℂ) + (A.centralCharge.re : ℂ) / 2).re = 1 + A.centralCharge.re / 2 := by
        have : (1 : ℂ) + (A.centralCharge.re : ℂ) / 2 =
            ((1 + A.centralCharge.re / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [this, Complex.zero_re] at hre; linarith [hc_re.1]
    · exact ha0 (U.self_eq_zero a haa)
  set d : ℕ := t - 3
  let T₁ : Module.End ℂ V := A.vir (-1) ^ (t - 1)
  let T₂ : Module.End ℂ V := (A.vir (-1) ^ d) ∘ₗ Q
  set S₁ := Submodule.map T₁ (A.wtSpace 1)
  set S₂ := Submodule.map T₂ (A.wtSpace 1)
  have hS₁_le : S₁ ≤ A.wtSpace (t : ℤ) := by
    rintro _ ⟨a, ha, rfl⟩
    have h := vir_neg_one_pow_mem (t - 1) ha
    convert h using 2; omega
  have hS₂_le : S₂ ≤ A.wtSpace (t : ℤ) := by
    rintro _ ⟨a, ha, rfl⟩
    change (A.vir (-1) ^ d) (Q a) ∈ A.wtSpace (t : ℤ)
    have h := vir_neg_one_pow_mem d (hQ_mem a ha)
    convert h using 2; omega
  have ⟨hS₁_sim, hS₁_iso⟩ := map_vir_pow_simple U hcft (n := 1) (by omega) h1 (t - 1)
  have hT₂_comm : ∀ a ∈ A.wtSpace 1, ∀ w, T₂ (A.mode a 0 w) = A.mode a 0 (T₂ w) := by
    intro a ha w
    simp only [T₂, Q, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      wt1_vir_comm U hcft ha (-2), wt1_vir_pow_comm U hcft ha (-1) 2, map_sub, map_smul,
      wt1_vir_pow_comm U hcft ha (-1) d]
  have hT₂_inj : ∀ a ∈ A.wtSpace 1, T₂ a = 0 → a = 0 := by
    intro a ha h0
    by_contra hne
    exact hQ_inj a ha hne (vir_neg_one_pow_inj U hcft (by omega) d (hQ_mem a ha) h0)
  have hS₂_sim : IsSimpleGSubmodule A S₂ ∧ AreGIso A (A.wtSpace 1) S₂ := by
    let f : A.wtSpace 1 →ₗ[ℂ] S₂ := {
      toFun := fun u => ⟨T₂ u.1, ⟨u.1, u.2, rfl⟩⟩
      map_add' := fun u₁ u₂ => Subtype.ext (map_add T₂ u₁.1 u₂.1)
      map_smul' := fun c u => Subtype.ext (map_smul T₂ c u.1) }
    have hbij : Function.Bijective f := by
      refine ⟨fun u₁ u₂ h => Subtype.ext ?_, fun w => ?_⟩
      · have : T₂ (u₁.1 - u₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val h
        exact sub_eq_zero.mp (hT₂_inj _ (Submodule.sub_mem _ u₁.2 u₂.2) this)
      · rcases w.2 with ⟨u, hu, hTu⟩; exact ⟨⟨u, hu⟩, Subtype.ext hTu⟩
    have hS₂_g : IsGSubmodule A S₂ := by
      rintro a ha _ ⟨u, hu, rfl⟩
      exact ⟨A.mode a 0 u, h1.2.1 a ha u hu, hT₂_comm a ha u⟩
    have hS₂_ne : S₂ ≠ ⊥ := by
      rcases Submodule.exists_mem_ne_zero_of_ne_bot h1.1 with ⟨a, ha, ha0⟩
      intro hb
      exact ha0 (hT₂_inj a ha ((Submodule.eq_bot_iff _).mp hb (T₂ a) ⟨a, ha, rfl⟩))
    refine ⟨⟨hS₂_ne, hS₂_g, fun K hKle hKg => ?_⟩,
      ⟨LinearEquiv.ofBijective f hbij, fun a ha u _ => hT₂_comm a ha u.1⟩⟩
    set K₀ : Submodule ℂ V := A.wtSpace 1 ⊓ Submodule.comap T₂ K
    have hK₀_g : IsGSubmodule A K₀ := fun a ha u hu =>
      ⟨h1.2.1 a ha u hu.1, by show T₂ (A.mode a 0 u) ∈ K; rw [hT₂_comm a ha u]; exact hKg a ha _ hu.2⟩
    rcases h1.2.2 K₀ inf_le_left hK₀_g with h0 | htop
    · left; rw [Submodule.eq_bot_iff]; intro w hw
      rcases hKle hw with ⟨u, hu, rfl⟩
      have hmem : u ∈ K₀ := ⟨hu, hw⟩
      rw [h0, Submodule.mem_bot] at hmem; rw [hmem, map_zero]
    · right; apply le_antisymm hKle; rintro _ ⟨u, hu, rfl⟩
      have hmem : u ∈ K₀ := htop.symm ▸ hu; exact hmem.2
  have horth : ∀ x ∈ S₁, ∀ y ∈ S₂, U.inner x y = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hpow_adj : ∀ (k : ℕ) (u v : V),
        U.inner ((A.vir (-1) ^ k) u) v = U.inner u ((A.vir 1 ^ k) v) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro u v
        rw [pow_succ', Module.End.mul_apply, ← vir_adj U hcft 1, ih,
          ← Module.End.mul_apply, ← pow_succ]
    change U.inner ((A.vir (-1) ^ (t - 1)) a) ((A.vir (-1) ^ d) (Q b)) = 0
    rw [hpow_adj (t - 1), show t - 1 = 1 + (d + 1) by omega, pow_add, Module.End.mul_apply,
      vir_one_pow_vir_neg_one_pow_kill d (hQ_mem b hb) (hQ_l1 b hb), map_zero, U_zero_right]
  have hne : S₁ ≠ S₂ := by
    intro heq
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hS₁_sim.1 with ⟨x, hx, hx0⟩
    exact hx0 (U.self_eq_zero x (horth x hx x (heq ▸ hx)))
  exact mf_no_two U hcft hmf hS₁_le hS₂_le hS₁_sim hS₂_sim.1 hne
    (areGIso_trans h1.2.1 (areGIso_symm h1.2.1 hS₁_sim.2.1 hS₁_iso) hS₂_sim.2)

/-! ### Core case `(r, s, t) = (1, 1, 2)` with simple non-abelian `𝔤 = V₁` -/

omit U in
lemma real_orthonormal_basis (S : Submodule ℝ V) [Module.Finite ℝ S]
    (ip : V → V → ℝ)
    (hadd : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂)
    (hsmul : ∀ u (c : ℝ) v, ip u (c • v) = c * ip u v)
    (hsym : ∀ u v, ip u v = ip v u)
    (hpos : ∀ v ∈ S, v ≠ 0 → 0 < ip v v) :
    ∃ (d : ℕ) (b : Fin d → V),
      (∀ i, b i ∈ S) ∧
      (∀ i j, ip (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ v ∈ S, v = ∑ i : Fin d, ip (b i) v • b i := by
  have hzero_r : ∀ u, ip u 0 = 0 := fun u => by simpa using hsmul u 0 0
  have hsub_r : ∀ u v₁ v₂, ip u (v₁ - v₂) = ip u v₁ - ip u v₂ := fun u v₁ v₂ => by
    rw [sub_eq_add_neg, hadd, show -v₂ = (-1 : ℝ) • v₂ by simp, hsmul]; ring
  generalize hd : Module.finrank ℝ S = d
  induction d generalizing S with
  | zero =>
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun v hv => ?_⟩
    rw [hbot] at hv; simpa using hv
  | succ d ih =>
    have hne : S ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; exact Nat.succ_ne_zero d hd.symm
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨w, hw, hw0⟩
    have hww : 0 < ip w w := hpos w hw hw0
    set e := (Real.sqrt (ip w w))⁻¹ • w
    have heS : e ∈ S := S.smul_mem _ hw
    have hee : ip e e = 1 := by
      dsimp only [e]
      rw [hsmul, hsym e w, hsmul]
      have hsq : Real.sqrt (ip w w) * Real.sqrt (ip w w) = ip w w := Real.mul_self_sqrt hww.le
      have hsne : Real.sqrt (ip w w) ≠ 0 := (Real.sqrt_pos.mpr hww).ne'
      field_simp [hsne]; linarith
    have he0 : e ≠ 0 := fun h0 => by rw [h0, hzero_r] at hee; norm_num at hee
    let S' : Submodule ℝ V := {
      carrier := {v ∈ S | ip e v = 0}
      add_mem' := fun {_ _} ha hb => ⟨S.add_mem ha.1 hb.1, by simp [hadd, ha.2, hb.2]⟩
      zero_mem' := ⟨S.zero_mem, hzero_r e⟩
      smul_mem' := fun c {_} ha => ⟨S.smul_mem c ha.1, by simp [hsmul, ha.2]⟩ }
    have hSle : S' ≤ S := fun _ hv => hv.1
    have : Module.Finite ℝ S' :=
      Module.Finite.of_injective (Submodule.inclusion hSle) (Submodule.inclusion_injective hSle)
    have hdisj : Disjoint (Submodule.span ℝ {e}) S' := by
      rw [Submodule.disjoint_def]; intro v hv1 hv2
      rcases Submodule.mem_span_singleton.mp hv1 with ⟨c, rfl⟩
      have := hv2.2; rw [hsmul, hee, mul_one] at this; simp [this]
    have hsup : Submodule.span ℝ {e} ⊔ S' = S := by
      apply le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr heS) hSle)
      intro v hv
      have hm : v - ip e v • e ∈ S' :=
        ⟨S.sub_mem hv (S.smul_mem _ heS), by rw [hsub_r, hsmul, hee, mul_one, sub_self]⟩
      rw [show v = ip e v • e + (v - ip e v • e) by abel]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) hm
    have hd' : Module.finrank ℝ S' = d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {e}) S'
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he0, hd] at h1
      omega
    obtain ⟨d', b', hb'S, hb'o, hb'exp⟩ := ih S' (fun v hv => hpos v hv.1) hd'
    let b : Fin (d' + 1) → V := Fin.cons e b'
    refine ⟨d' + 1, b, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases heS (fun j => (hb'S j).1) i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · exact hee
        · exact (hb'S j').2
      · refine Fin.cases (by simp [b, hsym (b' i') e, (hb'S i').2]) (fun j' => ?_) j
        simp [b, hb'o i' j']
    · intro v hv
      have hm : v - ip e v • e ∈ S' :=
        ⟨S.sub_mem hv (S.smul_mem _ heS), by rw [hsub_r, hsmul, hee, mul_one, sub_self]⟩
      have hex := hb'exp _ hm
      rw [Fin.sum_univ_succ]
      simp only [b, Fin.cons_zero, Fin.cons_succ]
      have hcoef : ∀ j, ip (b' j) (v - ip e v • e) = ip (b' j) v := fun j => by
        rw [hsub_r, hsmul, hsym (b' j) e, (hb'S j).2, mul_zero, sub_zero]
      simp only [hcoef] at hex
      rw [← hex]; abel

lemma complex_unit_onb (S : Submodule ℂ V) [Module.Finite ℂ S] :
    ∃ (d : ℕ) (b : Fin d → V),
      (∀ i, b i ∈ S) ∧
      (∀ i j, U.inner (b i) (b j) = if i = j then (normVac U : ℂ) else 0) ∧
      ∀ v ∈ S, v = ∑ i : Fin d, (U.inner (b i) v / (normVac U : ℂ)) • b i := by
  have hnv : 0 < normVac U := normVac_pos U
  have hnvC : (normVac U : ℂ) ≠ 0 := by exact_mod_cast hnv.ne'
  generalize hd : Module.finrank ℂ S = d
  induction d generalizing S with
  | zero =>
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hd
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun v hv => ?_⟩
    rw [hbot] at hv; simpa using hv
  | succ d ih =>
    have hne : S ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; exact Nat.succ_ne_zero d hd.symm
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨w, hw, hw0⟩
    have hww : 0 < (U.inner w w).re := U_self_re_pos U hw0
    set s : ℝ := Real.sqrt (normVac U / (U.inner w w).re)
    set e : V := (s : ℂ) • w
    have heS : e ∈ S := S.smul_mem _ hw
    have hee : U.inner e e = (normVac U : ℂ) := by
      rw [U.smul_right, U_smul_left U, Complex.conj_ofReal, U_self_eq_re U w]
      have hs2 : s * s = normVac U / (U.inner w w).re :=
        Real.mul_self_sqrt (div_nonneg hnv.le hww.le)
      have hmul : (s : ℂ) * ((s : ℂ) * ((U.inner w w).re : ℂ)) =
          ((s * s * (U.inner w w).re : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, hs2, div_mul_cancel₀ _ hww.ne']
    have he0 : e ≠ 0 := fun h0 => by rw [h0, U_zero_right] at hee; exact hnvC hee.symm
    let S' : Submodule ℂ V := {
      carrier := {v ∈ S | U.inner e v = 0}
      add_mem' := fun {_ _} ha hb => ⟨S.add_mem ha.1 hb.1, by simp [U.add_right, ha.2, hb.2]⟩
      zero_mem' := ⟨S.zero_mem, U_zero_right U e⟩
      smul_mem' := fun c {_} ha => ⟨S.smul_mem c ha.1, by simp [U.smul_right, ha.2]⟩ }
    have hSle : S' ≤ S := fun _ hv => hv.1
    have : Module.Finite ℂ S' :=
      Module.Finite.of_injective (Submodule.inclusion hSle) (Submodule.inclusion_injective hSle)
    have hdisj : Disjoint (Submodule.span ℂ {e}) S' := by
      rw [Submodule.disjoint_def]; intro v hv1 hv2
      rcases Submodule.mem_span_singleton.mp hv1 with ⟨c, rfl⟩
      have := hv2.2; rw [U.smul_right, hee] at this
      rw [(mul_eq_zero.mp this).resolve_right hnvC, zero_smul]
    have hsup : Submodule.span ℂ {e} ⊔ S' = S := by
      apply le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr heS) hSle)
      intro v hv
      set c := U.inner e v / (normVac U : ℂ)
      have hm : v - c • e ∈ S' :=
        ⟨S.sub_mem hv (S.smul_mem _ heS), by
          simp [U_sub_right, U.smul_right, hee, c, div_mul_cancel₀ _ hnvC]⟩
      rw [show v = c • e + (v - c • e) by abel]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) hm
    have hd' : Module.finrank ℂ S' = d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {e}) S'
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he0, hd] at h1
      omega
    obtain ⟨d', b', hb'S, hb'o, hb'exp⟩ := ih S' hd'
    let b : Fin (d' + 1) → V := Fin.cons e b'
    refine ⟨d' + 1, b, ?_, ?_, ?_⟩
    · intro i; exact Fin.cases heS (fun j => (hb'S j).1) i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · exact hee
        · exact (hb'S j').2
      · refine Fin.cases ?_ (fun j' => by simp [b, hb'o i' j']) j
        simp [b, U.conj_symm (b' i') e, (hb'S i').2]
    · intro v hv
      set c := U.inner e v / (normVac U : ℂ)
      have hm : v - c • e ∈ S' :=
        ⟨S.sub_mem hv (S.smul_mem _ heS), by
          simp [U_sub_right, U.smul_right, hee, c, div_mul_cancel₀ _ hnvC]⟩
      have hex := hb'exp _ hm
      rw [Fin.sum_univ_succ]; simp only [b, Fin.cons_zero, Fin.cons_succ]
      have hcoef : ∀ j, U.inner (b' j) (v - c • e) = U.inner (b' j) v := fun j => by
        rw [U_sub_right, U.smul_right, U.conj_symm (b' j) e, (hb'S j).2, map_zero, mul_zero,
          sub_zero]
      simp only [hcoef] at hex
      rw [← hex]; simp [c]

lemma affine_sl2_level_int (hcft : IsCFTType A) {E F H : V} {k : ℝ}
    (hE : E ∈ A.wtSpace 1) (hF : F ∈ A.wtSpace 1) (hH : H ∈ A.wtSpace 1)
    (hpos : 0 < k) (hphi : U.phi E = -F)
    (hHE : A.mode H 0 E = (2 : ℂ) • E)
    (hFE : A.mode F 0 E = -H)
    (hBF : bilin U F E = (k : ℂ)) :
    ∃ m : ℕ, 1 ≤ m ∧ k = (m : ℝ) := by
  have hH_pow : ∀ n : ℕ, A.mode H 0 ((A.mode E (-1) ^ n) A.vac) =
      (2 * (n : ℂ)) • ((A.mode E (-1) ^ n) A.vac) := by
    intro n; induction n with
    | zero => simp [A.creation_nonneg H 0 le_rfl]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      have hc := wt1_comm U hcft hH hE 0 (-1) ((A.mode E (-1) ^ n) A.vac)
      have hne : (0 : ℤ) + -1 ≠ 0 := by omega
      rw [if_neg hne, add_zero, zero_add, hHE, map_smul, Pi.smul_apply, LinearMap.smul_apply] at hc
      rw [sub_eq_iff_eq_add.mp hc, ih, map_smul, ← add_smul]; congr 1; push_cast; ring
  have hF_pow : ∀ n : ℕ, A.mode F 1 ((A.mode E (-1) ^ (n + 1)) A.vac) =
      (((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) • ((A.mode E (-1) ^ n) A.vac) := by
    intro n; induction n with
    | zero =>
      simp only [pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, zero_add, sub_zero, one_mul]
      have hc := wt1_comm U hcft hF hE 1 (-1) A.vac
      rw [add_neg_cancel, if_pos rfl, A.creation_nonneg F 1 (by omega), map_zero, sub_zero,
        hFE, map_neg, Pi.neg_apply, LinearMap.neg_apply, A.creation_nonneg H 0 le_rfl,
        neg_zero, zero_add, hBF, Int.cast_one, one_mul] at hc
      exact hc
    | succ n ih =>
      rw [show (A.mode E (-1) ^ (n + 2)) A.vac = A.mode E (-1) ((A.mode E (-1) ^ (n + 1)) A.vac) by
        rw [pow_succ', Module.End.mul_apply]]
      have hc := wt1_comm U hcft hF hE 1 (-1) ((A.mode E (-1) ^ (n + 1)) A.vac)
      rw [add_neg_cancel, if_pos rfl, hFE, map_neg, Pi.neg_apply, LinearMap.neg_apply, hBF,
        Int.cast_one, one_mul] at hc
      rw [sub_eq_iff_eq_add.mp hc, hH_pow (n + 1), ih, map_smul,
        show A.mode E (-1) ((A.mode E (-1) ^ n) A.vac) = (A.mode E (-1) ^ (n + 1)) A.vac by
          rw [← Module.End.mul_apply, ← pow_succ']]
      push_cast; module
  have hnorm : ∀ n : ℕ, (U.inner ((A.mode E (-1) ^ n) A.vac) ((A.mode E (-1) ^ n) A.vac)).re =
      (n.factorial : ℝ) * (∏ j ∈ Finset.range n, (k - (j : ℝ))) * normVac U := by
    intro n; induction n with
    | zero => simp [normVac]
    | succ n ih =>
      set v := (A.mode E (-1) ^ n) A.vac
      have h1 : U.inner (A.mode E (-1) v) (A.mode E (-1) v) =
          (((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) * U.inner v v := by
        have hFv : A.mode F 1 (A.mode E (-1) v) =
            (((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) • v := by
          simpa only [v, pow_succ', Module.End.mul_apply] using hF_pow n
        rw [wt1_adj U hcft hE (-1), hphi, neg_neg, map_neg, Pi.neg_apply,
          LinearMap.neg_apply, U_neg_left U, neg_neg, hFv, U_smul_left U]
        simp only [map_mul, map_add, map_sub, map_natCast, map_one, Complex.conj_ofReal]
      have h2 := congr_arg Complex.re h1
      rw [U_self_eq_re U v] at h2
      have hcast : ((((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) * ((U.inner v v).re : ℂ)).re =
          ((n : ℝ) + 1) * (k - (n : ℝ)) * (U.inner v v).re := by
        have : (((n : ℂ) + 1) * ((k : ℂ) - (n : ℂ))) * ((U.inner v v).re : ℂ) =
            ((((n : ℝ) + 1) * (k - (n : ℝ)) * (U.inner v v).re : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      have h2' : (U.inner (A.mode E (-1) v) (A.mode E (-1) v)).re =
          ((n : ℝ) + 1) * (k - (n : ℝ)) * (U.inner v v).re := h2.trans hcast
      rw [pow_succ', Module.End.mul_apply]; change (U.inner (A.mode E (-1) v) (A.mode E (-1) v)).re = _
      rw [h2', ih, Nat.factorial_succ, Finset.prod_range_succ]; push_cast; ring
  set m := Nat.floor k
  by_cases hkm : k = (m : ℝ)
  · refine ⟨m, ?_, hkm⟩
    by_contra hm0
    have : m = 0 := by omega
    rw [this, Nat.cast_zero] at hkm; linarith
  · exfalso
    have hlt : (m : ℝ) < k := lt_of_le_of_ne (Nat.floor_le hpos.le) (Ne.symm hkm)
    have hgt : k < (m : ℝ) + 1 := Nat.lt_floor_add_one k
    have hnn := U.self_nonneg ((A.mode E (-1) ^ (m + 2)) A.vac)
    rw [hnorm (m + 2), Finset.prod_range_succ, Finset.prod_range_succ] at hnn
    have hp1 : 0 < ∏ j ∈ Finset.range m, (k - (j : ℝ)) :=
      Finset.prod_pos fun j hj => by
        have : (j : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        linarith
    have hp2 : 0 < k - (m : ℝ) := by linarith
    have hn3 : k - ((m + 1 : ℕ) : ℝ) < 0 := by push_cast; linarith
    have hfac : (0 : ℝ) < ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 2)
    have hneg : ((m + 2).factorial : ℝ) *
        (((∏ j ∈ Finset.range m, (k - (j : ℝ))) * (k - (m : ℝ))) *
          (k - ((m + 1 : ℕ) : ℝ))) * normVac U < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hfac (mul_neg_of_pos_of_neg (mul_pos hp1 hp2) hn3))
        (normVac_pos U)
    linarith

lemma highest_root_weight_contra [DecidableEq V]
    (h1 : IsSimpleGSubmodule A (A.wtSpace 1))
    {I : Submodule ℂ V} (hIsim : IsSimpleGSubmodule A I) [Module.Finite ℂ I]
    (hhom : HasOneDimGInvMaps A (A.wtSpace 1) (A.wtSpace 1) I)
    (bR : V → V → ℝ)
    (hbR_add : ∀ x y₁ y₂, bR x (y₁ + y₂) = bR x y₁ + bR x y₂)
    (_hbR_smul : ∀ x (c : ℝ) y, bR x (c • y) = c * bR x y)
    (hbR_add_l : ∀ x₁ x₂ y, bR (x₁ + x₂) y = bR x₁ y + bR x₂ y)
    (hbR_neg_l : ∀ x y, bR (-x) y = -bR x y)
    (hbR_neg_r : ∀ x y, bR x (-y) = -bR x y)
    (hbR_zero_l : ∀ y, bR 0 y = 0)
    (gHerm hR : Submodule ℝ V) (hhR_le : hR ≤ gHerm)
    (hbR_sym_g : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bR x y = bR y x)
    (hbR_pos : ∀ x ∈ gHerm, x ≠ 0 → 0 < bR x x)
    {rk : ℕ} (eh : Fin rk → V) (heh_mem : ∀ i, eh i ∈ hR)
    (wtSp : Submodule ℂ V → V → Submodule ℂ V)
    (hwtSp_le : ∀ (W : Submodule ℂ V) (α : V), wtSp W α ≤ W)
    (hwtSp_eq : ∀ (W : Submodule ℂ V) (α : V), ∀ w ∈ wtSp W α, ∀ h ∈ hR,
      A.mode h 0 w = (bR α h : ℂ) • w)
    (hwtSp_orth : ∀ (W : Submodule ℂ V) {α β : V}, α ∈ hR → β ∈ hR → α ≠ β →
      ∀ u ∈ wtSp W α, ∀ v ∈ wtSp W β, U.inner u v = 0)
    (hwt_decomp : ∀ (W : Submodule ℂ V), Module.Finite ℂ W →
      (∀ h ∈ hR, ∀ w ∈ W, A.mode h 0 w ∈ W) →
      ∃ S : Finset V, (∀ α ∈ S, α ∈ hR ∧ wtSp W α ≠ ⊥) ∧
        ∀ w ∈ W, ∃ f : V → V, (∀ α ∈ S, f α ∈ wtSp W α) ∧ w = ∑ α ∈ S, f α)
    (wtsG Φp : Finset V)
    (hwtsG : ∀ α ∈ wtsG, α ∈ hR ∧ wtSp (A.wtSpace 1) α ≠ ⊥)
    (hexpG : ∀ w ∈ A.wtSpace 1, ∃ f : V → V,
      (∀ α ∈ wtsG, f α ∈ wtSp (A.wtSpace 1) α) ∧ w = ∑ α ∈ wtsG, f α)
    (hhR_wt1 : ∀ h ∈ hR, h ∈ A.wtSpace 1)
    (hwtSp_mk : ∀ (W : Submodule ℂ V) (α w : V), w ∈ W →
      (∀ h ∈ hR, A.mode h 0 w = (bR α h : ℂ) • w) → w ∈ wtSp W α)
    (hmem_wtsG : ∀ α ∈ hR, wtSp (A.wtSpace 1) α ≠ ⊥ → α ∈ wtsG)
    (hwt0_span : ∀ x ∈ wtSp (A.wtSpace 1) 0, x = ∑ i : Fin rk, bilin U (eh i) x • eh i)
    (hΦ_mem : ∀ α ∈ wtsG.erase 0, α ∈ hR ∧ α ≠ 0 ∧ wtSp (A.wtSpace 1) α ≠ ⊥)
    (hΦ_nonempty : (wtsG.erase 0).Nonempty)
    (hΦp_sub : ∀ α ∈ Φp, α ∈ wtsG.erase 0)
    (hΦ_tri : ∀ α ∈ wtsG.erase 0, α ∈ Φp ∨ -α ∈ Φp)
    (hwt_bracket : ∀ {α β x y : V}, x ∈ wtSp (A.wtSpace 1) α →
      y ∈ wtSp (A.wtSpace 1) β → A.mode x 0 y ∈ wtSp (A.wtSpace 1) (α + β))
    (hwt_act : ∀ {W : Submodule ℂ V}, IsGSubmodule A W → ∀ {α μ x w : V},
      x ∈ wtSp (A.wtSpace 1) α → w ∈ wtSp W μ → A.mode x 0 w ∈ wtSp W (μ + α))
    (h₀ twoRho : V) (_htwoRho_mem : twoRho ∈ hR)
    (hreg : ∀ α ∈ insert (0 : V) wtsG, ∀ β ∈ insert (0 : V) wtsG, α ≠ β → bR α h₀ ≠ bR β h₀)
    (hΦp_pos : ∀ α ∈ Φp, 0 < bR α h₀)
    (κ : ℝ) (hκ_pos : 0 < κ)
    (hcas_I_hw : ∀ {μ v : V}, μ ∈ hR → v ∈ wtSp I μ → v ≠ 0 →
      (∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α, A.mode e 0 v = 0) →
      2 * κ + 4 = bR μ μ + bR μ twoRho)
    (hroot_norm_le : ∀ α ∈ wtsG.erase 0, bR α α ≤ 2)
    (hI_level_bound : ∀ α ∈ wtsG.erase 0, ∀ {μ v : V}, μ ∈ hR → v ∈ wtSp I μ → v ≠ 0 → bR μ α ≤ 1)
    (hroot_cas : ∀ β ∈ wtsG.erase 0, bR β β + bR β twoRho ≤ κ ∧
      (bR β β + bR β twoRho = κ → ∀ x ∈ wtSp (A.wtSpace 1) β, x ≠ 0 →
        ∃ x₀ ∈ wtSp (A.wtSpace 1) β, x₀ ≠ 0 ∧
          ∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α, A.mode e 0 x₀ = 0)) : False := by
  let Φ := wtsG.erase 0
  -- Unique highest root `θ ∈ Φ` maximizing `bR α h₀`
  obtain ⟨θ, hθΦ, hθ_max⟩ := Φ.exists_max_image (fun α => bR α h₀) hΦ_nonempty
  have hhighest_unique : ∀ β ∈ Φ, bR β β + bR β twoRho = κ → β = θ := by
    intro β hβ hceq
    rcases Submodule.exists_mem_ne_zero_of_ne_bot (hΦ_mem β hβ).2.2 with ⟨x₁, hx₁, hx₁0⟩
    obtain ⟨x₀, hx₀, hx₀0, hkill⟩ := (hroot_cas β hβ).2 hceq x₁ hx₁ hx₁0
    -- Build PBW chain generated by `x₀` under `g_{-α}` (`α ∈ Φ⁺`)
    let word : List V → Prop := fun L => ∀ f ∈ L, ∃ α ∈ Φp, f ∈ wtSp (A.wtSpace 1) (-α)
    let applyWord : List V → V := fun L => L.foldr (fun f y => A.mode f 0 y) x₀
    have hword_wt : ∀ L, word L → ∃ μ ∈ hR, bR μ h₀ ≤ bR β h₀ ∧
        applyWord L ∈ wtSp (A.wtSpace 1) μ := by
      intro L hL; induction L with
      | nil => exact ⟨β, (hΦ_mem β hβ).1, le_rfl, hx₀⟩
      | cons f L ih =>
        obtain ⟨α, hαp, hf⟩ := hL f List.mem_cons_self
        obtain ⟨μ, hμR, hμle, hy⟩ := ih (fun g hg => hL g (List.mem_cons_of_mem f hg))
        have hαR := (hΦ_mem α (hΦp_sub α hαp)).1
        have hαpos := hΦp_pos α hαp
        refine ⟨μ + -α, hR.add_mem hμR (hR.neg_mem hαR), ?_, hwt_bracket hf hy |> fun h => by
          simpa [applyWord, add_comm] using h⟩
        have : bR (μ + -α) h₀ = bR μ h₀ - bR α h₀ := by
          simp only [hbR_add_l, hbR_neg_l]; ring
        linarith
    set K := Submodule.span ℂ {z | ∃ L, word L ∧ z = applyWord L}
    have hKle : K ≤ A.wtSpace 1 := Submodule.span_le.mpr fun _ ⟨L, hL, hz⟩ => by
      obtain ⟨_, _, _, hw⟩ := hword_wt L hL; exact hz ▸ (hwtSp_le _ _ hw)
    have hK_h : ∀ h ∈ hR, ∀ z ∈ K, A.mode h 0 z ∈ K := by
      intro h hh z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact K.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact K.smul_mem c h1) hz
      rintro _ ⟨L, hL, rfl⟩
      obtain ⟨μ, _, _, hw⟩ := hword_wt L hL
      rw [(hwtSp_eq _ _ _ hw h hh)]; exact K.smul_mem _ (Submodule.subset_span ⟨L, hL, rfl⟩)
    have hK_neg : ∀ α ∈ Φp, ∀ f ∈ wtSp (A.wtSpace 1) (-α), ∀ z ∈ K, A.mode f 0 z ∈ K := by
      intro α hα f hf z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact K.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact K.smul_mem c h1) hz
      rintro _ ⟨L, hL, rfl⟩
      refine Submodule.subset_span ⟨f :: L, ?_, rfl⟩
      intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨α, hα, hf⟩
      · exact hL g hg'
    have hK_pos_word : ∀ L, word L → ∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α,
        A.mode e 0 (applyWord L) ∈ K := by
      intro L; induction L with
      | nil => intro _ α hα e he; simp [applyWord, hkill α hα e he]
      | cons f L ih =>
        intro hL α hα e he
        obtain ⟨γ, hγ, hf⟩ := hL f List.mem_cons_self
        have hL' : word L := fun g hg => hL g (List.mem_cons_of_mem f hg)
        change A.mode e 0 (A.mode f 0 (applyWord L)) ∈ K
        have hc := wt1_mode_zero_comm_mode A (a := e) (u := f) (w := applyWord L) 0
        rw [sub_eq_iff_eq_add.mp hc]
        rw [add_comm]
        refine K.add_mem (hK_neg γ hγ f hf _ (ih hL' α hα e he)) ?_
        have hef : A.mode e 0 f ∈ wtSp (A.wtSpace 1) (α + -γ) := hwt_bracket he hf
        by_cases hefz : A.mode e 0 f = 0
        · rw [hefz, map_zero, Pi.zero_apply, LinearMap.zero_apply]; exact K.zero_mem
        have hαR := (hΦ_mem α (hΦp_sub α hα)).1
        have hγR := (hΦ_mem γ (hΦp_sub γ hγ)).1
        have hδR : α + -γ ∈ hR := hR.add_mem hαR (hR.neg_mem hγR)
        by_cases hδ0 : α + -γ = 0
        · rw [hδ0] at hef
          rw [hwt0_span _ hef]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
          exact Submodule.sum_mem _ fun i _ =>
            K.smul_mem _ (hK_h _ (heh_mem i) _ (Submodule.subset_span ⟨L, hL', rfl⟩))
        · have hδΦ : α + -γ ∈ Φ := Finset.mem_erase.mpr ⟨hδ0,
            hmem_wtsG _ hδR fun hb => hefz ((Submodule.eq_bot_iff _).mp hb _ hef)⟩
          rcases hΦ_tri _ hδΦ with hp | hn
          · exact ih hL' _ hp _ hef
          · refine hK_neg _ hn _ (by simpa using hef) _ (Submodule.subset_span ⟨L, hL', rfl⟩)
    have hKg : IsGSubmodule A K := by
      intro a ha z hz
      obtain ⟨f, hf, rfl⟩ := hexpG a ha
      simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun γ hγ => ?_
      by_cases hγ0 : γ = 0
      · subst hγ0; rw [hwt0_span _ (hf 0 hγ)]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
        exact Submodule.sum_mem _ fun i _ => K.smul_mem _ (hK_h _ (heh_mem i) z hz)
      · rcases hΦ_tri γ (Finset.mem_erase.mpr ⟨hγ0, hγ⟩) with hp | hn
        · refine Submodule.span_induction (fun _ ⟨L, hL, hw⟩ => hw ▸ hK_pos_word L hL γ hp _ (hf γ hγ))
            (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact K.add_mem h1 h2)
            (fun c _ _ h1 => by rw [map_smul]; exact K.smul_mem c h1) hz
        · exact hK_neg (-γ) hn (f γ) (by simpa using hf γ hγ) z hz
    have hKne : K ≠ ⊥ := fun hb =>
      hx₀0 ((Submodule.eq_bot_iff _).mp hb x₀ (Submodule.subset_span ⟨[], by simp [word], rfl⟩))
    have hKtop := (h1.2.2 K hKle hKg).resolve_left hKne
    by_contra hβθ
    have hlt : bR β h₀ < bR θ h₀ := lt_of_le_of_ne (hθ_max β hβ)
      (hreg β (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hβ))
        θ (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hθΦ)) hβθ)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot (hΦ_mem θ hθΦ).2.2 with ⟨yθ, hyθ, hyθ0⟩
    have horthK : ∀ z ∈ K, U.inner yθ z = 0 := fun z hz =>
      Submodule.span_induction (fun _ ⟨L, hL, hw⟩ => by
        subst hw; obtain ⟨μ, hμR, hμle, hLw⟩ := hword_wt L hL
        exact hwtSp_orth (A.wtSpace 1) (hΦ_mem θ hθΦ).1 hμR
          (fun h => by subst h; linarith) yθ hyθ _ hLw)
        (U_zero_right U yθ) (fun _ _ _ _ h1 h2 => by simp [U.add_right, h1, h2])
        (fun c _ _ h1 => by simp [U.smul_right, h1]) hz
    exact hyθ0 (U.self_eq_zero yθ (horthK yθ (hKtop.symm ▸ (hwtSp_le _ _ hyθ))))
  -- Final step: highest weight `lam` of `I`
  obtain ⟨wtsI, hwtsI, hexpI⟩ := hwt_decomp I inferInstance
    (fun h hh w hw => hIsim.2.1 h (hhR_wt1 h hh) w hw)
  have hwtsI_ne : wtsI.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hIsim.1 with ⟨v, hv, hv0⟩
    obtain ⟨f, _, hvf⟩ := hexpI v hv; rw [hemp, Finset.sum_empty] at hvf; exact hv0 hvf
  obtain ⟨lam, hlamI, hlam_max⟩ := wtsI.exists_max_image (fun μ => bR μ h₀) hwtsI_ne
  obtain ⟨hlamR, hlam_ne⟩ := hwtsI lam hlamI
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hlam_ne with ⟨v₀, hv₀, hv₀0⟩
  have hv₀_hw : ∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α, A.mode e 0 v₀ = 0 := by
    intro α hα e he
    have hmem : A.mode e 0 v₀ ∈ wtSp I (lam + α) := hwt_act hIsim.2.1 he hv₀
    have hαR := (hΦ_mem α (hΦp_sub α hα)).1
    have hαpos := hΦp_pos α hα
    by_contra hne
    have hgt : bR lam h₀ < bR (lam + α) h₀ := by
      have : bR (lam + α) h₀ = bR lam h₀ + bR α h₀ := by simp only [hbR_add_l]
      linarith
    obtain ⟨f, hf, hfsum⟩ := hexpI _ (hwtSp_le _ _ hmem)
    have : U.inner (A.mode e 0 v₀) (A.mode e 0 v₀) = 0 := by
      rw [congr_arg (U.inner (A.mode e 0 v₀)) hfsum, U_sum_right U]
      refine Finset.sum_eq_zero fun μ hμ =>
        hwtSp_orth I (hR.add_mem hlamR hαR) (hwtsI μ hμ).1
          (fun h => by have := hlam_max μ hμ; rw [← h] at this; linarith) _ hmem (f μ) (hf μ hμ)
    exact hne (U.self_eq_zero _ this)
  -- `2 * κ + 4 = bR lam lam + bR lam twoRho`
  have hlam_cas : 2 * κ + 4 = bR lam lam + bR lam twoRho := hcas_I_hw hlamR hv₀ hv₀0 hv₀_hw
  -- `lam = β + γ` for some `β, γ ∈ wtsG` via the nonzero `𝔤`-invariant map `β₀ : V₁ × V₁ → I`
  obtain ⟨β₀, hβ₀_ne, hβ₀_g, _⟩ := hhom
  have hex_pair : ∃ β ∈ wtsG, ∃ γ ∈ wtsG, lam = β + γ := by
    by_contra hno; push Not at hno
    let J := Submodule.span ℂ {w | ∃ (u v : A.wtSpace 1), w = (β₀ u v).1}
    have hJle : J ≤ I := Submodule.span_le.mpr fun _ ⟨u, v, hw⟩ => hw ▸ (β₀ u v).2
    have hJg : IsGSubmodule A J := fun a ha w hw =>
      Submodule.span_induction (fun _ ⟨u, v, hx⟩ => by
        subst hx
        rw [← hβ₀_g a ha u (h1.2.1 a ha u.1 u.2) v (h1.2.1 a ha v.1 v.2)]
        exact J.add_mem (Submodule.subset_span ⟨_, _, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩))
        (by simp) (fun _ _ _ _ h1' h2' => by rw [map_add]; exact J.add_mem h1' h2')
        (fun c _ _ h1' => by rw [map_smul]; exact J.smul_mem c h1') hw
    have hJne : J ≠ ⊥ := by
      intro hb; apply hβ₀_ne; ext u v
      exact (Submodule.eq_bot_iff _).mp hb _ (Submodule.subset_span ⟨u, v, rfl⟩)
    have hJtop := (hIsim.2.2 J hJle hJg).resolve_left hJne
    have hβ_wt : ∀ {β γ x y : V} (hx : x ∈ wtSp (A.wtSpace 1) β)
        (hy : y ∈ wtSp (A.wtSpace 1) γ),
        (β₀ ⟨x, hwtSp_le _ _ hx⟩ ⟨y, hwtSp_le _ _ hy⟩).1 ∈ wtSp I (β + γ) := by
      intro β γ x y hx hy
      have hx1 := hwtSp_le _ _ hx
      have hy1 := hwtSp_le _ _ hy
      refine hwtSp_mk _ _ _ (β₀ _ _).2 fun h hh => ?_
      have hh1 := hhR_wt1 h hh
      rw [← hβ₀_g h hh1 ⟨x, hx1⟩ (h1.2.1 h hh1 x hx1) ⟨y, hy1⟩ (h1.2.1 h hh1 y hy1)]
      have h1x : (⟨A.mode h 0 x, h1.2.1 h hh1 x hx1⟩ : A.wtSpace 1) =
          (bR β h : ℂ) • ⟨x, hx1⟩ := Subtype.ext (hwtSp_eq _ _ _ hx h hh)
      have h1y : (⟨A.mode h 0 y, h1.2.1 h hh1 y hy1⟩ : A.wtSpace 1) =
          (bR γ h : ℂ) • ⟨y, hy1⟩ := Subtype.ext (hwtSp_eq _ _ _ hy h hh)
      rw [h1x, h1y, map_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul,
        Submodule.coe_smul, ← add_smul, hbR_add_l]; push_cast; rfl
    have horthJ : ∀ w ∈ J, U.inner v₀ w = 0 := fun w hw =>
      Submodule.span_induction (fun _ ⟨u, v, hx⟩ => by
        subst hx
        obtain ⟨fu, hfu, hfus⟩ := hexpG u.1 u.2
        obtain ⟨fv, hfv, hfvs⟩ := hexpG v.1 v.2
        have hu' : u = ∑ β ∈ wtsG.attach, (⟨fu β.1, hwtSp_le _ _ (hfu β.1 β.2)⟩ : A.wtSpace 1) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach]; exact hfus)
        have hv' : v = ∑ γ ∈ wtsG.attach, (⟨fv γ.1, hwtSp_le _ _ (hfv γ.1 γ.2)⟩ : A.wtSpace 1) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach]; exact hfvs)
        rw [hu', map_sum, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, U_sum_right U]
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [hv', map_sum, AddSubmonoidClass.coe_finsetSum, U_sum_right U]
        refine Finset.sum_eq_zero fun γ _ => ?_
        exact hwtSp_orth I hlamR (hR.add_mem (hwtsG β.1 β.2).1 (hwtsG γ.1 γ.2).1)
          (hno β.1 β.2 γ.1 γ.2) v₀ hv₀ _ (hβ_wt (hfu β.1 β.2) (hfv γ.1 γ.2)))
        (U_zero_right U v₀) (fun _ _ _ _ h1' h2' => by simp [U.add_right, h1', h2'])
        (fun c _ _ h1' => by simp [U.smul_right, h1']) hw
    exact hv₀0 (U.self_eq_zero v₀ (horthJ v₀ (hJtop.symm ▸ (hwtSp_le _ _ hv₀))))
  rcases hex_pair with ⟨β, hβG, γ, hγG, rfl⟩
  have hβR := (hwtsG β hβG).1
  have hγR := (hwtsG γ hγG).1
  by_cases hβ0 : β = 0
  · subst hβ0; simp only [zero_add] at hlam_cas
    by_cases hγ0 : γ = 0
    · subst hγ0; simp only [hbR_zero_l] at hlam_cas; linarith
    · linarith [(hroot_cas γ (Finset.mem_erase.mpr ⟨hγ0, hγG⟩)).1]
  · by_cases hγ0 : γ = 0
    · subst hγ0; simp only [add_zero] at hlam_cas
      linarith [(hroot_cas β (Finset.mem_erase.mpr ⟨hβ0, hβG⟩)).1]
    · have hβΦ : β ∈ Φ := Finset.mem_erase.mpr ⟨hβ0, hβG⟩
      have hγΦ : γ ∈ Φ := Finset.mem_erase.mpr ⟨hγ0, hγG⟩
      have hexpand : bR (β + γ) (β + γ) + bR (β + γ) twoRho =
          (bR β β + bR β twoRho) + (bR γ γ + bR γ twoRho) + 2 * bR β γ := by
        have hsym : bR γ β = bR β γ := hbR_sym_g γ (hhR_le hγR) β (hhR_le hβR)
        simp only [hbR_add_l, hbR_add] at hsym ⊢
        linarith
      have hcs : 2 * bR β γ ≤ bR β β + bR γ γ := by
        have hnn : 0 ≤ bR (β - γ) (β - γ) := by
          by_cases h : β - γ = 0
          · rw [h, hbR_zero_l]
          · exact (hbR_pos _ (hhR_le (hR.sub_mem hβR hγR)) h).le
        have hsym : bR γ β = bR β γ := hbR_sym_g γ (hhR_le hγR) β (hhR_le hβR)
        simp only [sub_eq_add_neg, hbR_add_l, hbR_add, hbR_neg_l, hbR_neg_r] at hnn
        linarith
      have hcβ := (hroot_cas β hβΦ).1
      have hcγ := (hroot_cas γ hγΦ).1
      have hnβ := hroot_norm_le β hβΦ
      have hnγ := hroot_norm_le γ hγΦ
      rw [hexpand] at hlam_cas
      have hβ_eq : β = θ := hhighest_unique β hβΦ (by linarith)
      have hγ_eq : γ = θ := hhighest_unique γ hγΦ (by linarith)
      have hθ_norm : bR θ θ = 2 := by rw [hβ_eq] at hcβ hnβ hlam_cas; rw [hγ_eq] at hcγ hnγ hlam_cas; linarith
      have hv₀_2θ : v₀ ∈ wtSp I (θ + θ) := by rwa [hβ_eq, hγ_eq] at hv₀
      have hθR : θ ∈ hR := (hΦ_mem θ hθΦ).1
      have hlb := hI_level_bound θ hθΦ (hR.add_mem hθR hθR) hv₀_2θ hv₀0
      have h2θ : bR (θ + θ) θ = 2 * bR θ θ := by rw [hbR_add_l]; ring
      linarith


lemma sugawara_casimir_112 (hcft : IsCFTType A)
    (h1 : IsSimpleGSubmodule A (A.wtSpace 1))
    (hnonab : ∃ a ∈ A.wtSpace 1, ∃ b ∈ A.wtSpace 1, A.mode a 0 b ≠ 0)
    {ι : Type} {M : ι → Submodule ℂ V}
    (hmf : IsMultiplicityFreeDecomp A (A.wtSpace 2) M)
    {I : Submodule ℂ V} (hIle : I ≤ A.wtSpace 2)
    (hI_prim1 : ∀ a ∈ A.wtSpace 1, ∀ v ∈ I, A.mode a 1 v = 0)
    (hI_prim2 : ∀ a ∈ A.wtSpace 1, ∀ v ∈ I, A.mode a 2 v = 0)
    (gHerm : Submodule ℝ V) [Module.Finite ℝ gHerm]
    (hgHerm_le : ∀ x ∈ gHerm, x ∈ A.wtSpace 1 ∧ U.phi x = -x)
    (bR : V → V → ℝ)
    (hbR_eq : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bilin U x y = (bR x y : ℂ))
    (_hbR_sym_g : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bR x y = bR y x)
    (hbR_pos : ∀ x ∈ gHerm, x ≠ 0 → 0 < bR x x)
    (hdecomp_g : ∀ a ∈ A.wtSpace 1,
      (2⁻¹ : ℂ) • (a - U.phi a) ∈ gHerm ∧
      (-(2⁻¹ : ℂ) * Complex.I) • (a + U.phi a) ∈ gHerm ∧
      a = (2⁻¹ : ℂ) • (a - U.phi a) + Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (a + U.phi a)))
    (bR_sym : V → V → ℝ)
    (hbRs_eq : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bR_sym x y = bR x y)
    (hbRs_add : ∀ u v₁ v₂, bR_sym u (v₁ + v₂) = bR_sym u v₁ + bR_sym u v₂)
    (hbRs_smul : ∀ u (c : ℝ) v, bR_sym u (c • v) = c * bR_sym u v)
    (hbRs_sym : ∀ u v, bR_sym u v = bR_sym v u) :
    ∃ (dg : ℕ) (eg : Fin dg → V) (κ : ℝ),
      (∀ i, eg i ∈ gHerm) ∧
      (∀ a ∈ A.wtSpace 1, a = ∑ i : Fin dg, bilin U (eg i) a • eg i) ∧
      0 < κ ∧
      (∀ a ∈ A.wtSpace 1, (∑ i : Fin dg, A.mode (eg i) 0 (A.mode (eg i) 0 a)) = (κ : ℂ) • a) ∧
      (∀ v ∈ I, (∑ i : Fin dg, A.mode (eg i) 0 (A.mode (eg i) 0 v)) =
        ((2 * κ + 4 : ℝ) : ℂ) • v) := by
  have : Module.Finite ℂ (A.wtSpace 1) := A.wtSpace_finite 1
  have : Module.Finite ℂ (A.wtSpace 2) := A.wtSpace_finite 2
  -- `bilin`-ONB of `V₁` and Casimir operator
  obtain ⟨dg, eg, heg_mem, heg_onb, heg_exp⟩ := real_orthonormal_basis gHerm bR_sym
    hbRs_add hbRs_smul hbRs_sym
    (fun v hv hv0 => by rw [hbRs_eq v hv v hv]; exact hbR_pos v hv hv0)
  have heg_bilin : ∀ i j, bilin U (eg i) (eg j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbR_eq _ (heg_mem i) _ (heg_mem j), ← hbRs_eq _ (heg_mem i) _ (heg_mem j), heg_onb]
    split_ifs <;> simp
  have heg_expC : ∀ a ∈ A.wtSpace 1, a = ∑ i : Fin dg, bilin U (eg i) a • eg i := by
    intro a ha
    have hreal : ∀ x ∈ gHerm, x = ∑ i : Fin dg, bilin U (eg i) x • eg i := by
      intro x hx
      conv_lhs => rw [heg_exp x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbRs_eq _ (heg_mem i) x hx, hbR_eq _ (heg_mem i) x hx]; rfl
    obtain ⟨hx1, hx2, hax⟩ := hdecomp_g a ha
    conv_lhs => rw [hax, hreal _ hx1, hreal _ hx2]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hax]
    rw [bilin_add_right, bilin_smul_right, add_smul, smul_smul]
    congr 2; rw [smul_smul, bilin_smul_right, bilin_smul_right]; ring
  -- Casimir operator `Ω = ∑ i, (eg i)_0^2` (basis-independent for any dual pair)
  let casimir : Module.End ℂ V := ∑ i : Fin dg, A.mode (eg i) 0 ∘ₗ A.mode (eg i) 0
  have hcas_comm : ∀ a ∈ A.wtSpace 1, ∀ w : V,
      casimir (A.mode a 0 w) = A.mode a 0 (casimir w) := by
    intro a ha w
    simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    have hstep : ∀ i, A.mode (eg i) 0 (A.mode (eg i) 0 (A.mode a 0 w)) -
        A.mode a 0 (A.mode (eg i) 0 (A.mode (eg i) 0 w)) =
        -A.mode (A.mode a 0 (eg i)) 0 (A.mode (eg i) 0 w) -
        A.mode (eg i) 0 (A.mode (A.mode a 0 (eg i)) 0 w) := by
      intro i
      have h1 := wt1_mode_zero_comm_mode A (a := a) (u := eg i) (w := A.mode (eg i) 0 w) 0
      have h2 := wt1_mode_zero_comm_mode A (a := a) (u := eg i) (w := w) 0
      have h2' := congr_arg (A.mode (eg i) 0) h2
      rw [map_sub] at h2'
      rw [sub_eq_iff_eq_add.mp h1, sub_eq_iff_eq_add.mp h2']; abel
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [hstep]
    have hexp : ∀ i, A.mode a 0 (eg i) =
        ∑ j : Fin dg, bilin U (eg j) (A.mode a 0 (eg i)) • eg j :=
      fun i => heg_expC _ (h1.2.1 a ha _ (hgHerm_le _ (heg_mem i)).1)
    have hskew : ∀ i j, bilin U (eg j) (A.mode a 0 (eg i)) =
        -bilin U (eg i) (A.mode a 0 (eg j)) := fun i j => by
      rw [bilin_symm U hcft (hgHerm_le _ (heg_mem j)).1 (h1.2.1 a ha _ (hgHerm_le _ (heg_mem i)).1),
        bilin_ad_inv U hcft ha (hgHerm_le _ (heg_mem i)).1 (hgHerm_le _ (heg_mem j)).1]
    have hsum1 : (∑ i : Fin dg, A.mode (A.mode a 0 (eg i)) 0 (A.mode (eg i) 0 w)) +
        (∑ i : Fin dg, A.mode (eg i) 0 (A.mode (A.mode a 0 (eg i)) 0 w)) = 0 := by
      have hs1 : (∑ i : Fin dg, A.mode (A.mode a 0 (eg i)) 0 (A.mode (eg i) 0 w)) =
          ∑ i : Fin dg, ∑ j : Fin dg,
            bilin U (eg j) (A.mode a 0 (eg i)) • A.mode (eg j) 0 (A.mode (eg i) 0 w) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [hexp i]
        simp [map_sum, Finset.sum_apply, LinearMap.sum_apply]
      have hs2 : (∑ i : Fin dg, A.mode (eg i) 0 (A.mode (A.mode a 0 (eg i)) 0 w)) =
          ∑ i : Fin dg, ∑ j : Fin dg,
            bilin U (eg i) (A.mode a 0 (eg j)) • A.mode (eg j) 0 (A.mode (eg i) 0 w) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [hexp j]
        simp [map_sum, Finset.sum_apply, LinearMap.sum_apply]
      rw [hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hskew i j, neg_smul, neg_add_cancel]
    have : (∑ x : Fin dg, (-A.mode (A.mode a 0 (eg x)) 0 (A.mode (eg x) 0 w) -
        A.mode (eg x) 0 (A.mode (A.mode a 0 (eg x)) 0 w))) =
        -((∑ i, A.mode (A.mode a 0 (eg i)) 0 (A.mode (eg i) 0 w)) +
          (∑ i, A.mode (eg i) 0 (A.mode (A.mode a 0 (eg i)) 0 w))) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add_rev]
      exact add_comm _ _
    rw [this, hsum1, neg_zero]
  -- Schur eigenvalue `κ > 0` of `casimir` on `V₁`
  have hcas_wt1 : ∃ κ : ℝ, 0 < κ ∧ ∀ a ∈ A.wtSpace 1, casimir a = (κ : ℂ) • a := by
    let casG : Module.End ℂ (A.wtSpace 1) := {
      toFun := fun u => ⟨casimir u.1, by
        simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply]
        exact Submodule.sum_mem _ fun i _ =>
          h1.2.1 _ (hgHerm_le _ (heg_mem i)).1 _ (h1.2.1 _ (hgHerm_le _ (heg_mem i)).1 u.1 u.2)⟩
      map_add' := fun u₁ u₂ => Subtype.ext (map_add casimir u₁.1 u₂.1)
      map_smul' := fun c u => Subtype.ext (map_smul casimir c u.1) }
    have : Nontrivial (A.wtSpace 1) := Submodule.nontrivial_iff_ne_bot.mpr h1.1
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue casG
    rcases hμ.exists_hasEigenvector with ⟨u₀, hu₀_ev⟩
    have hu₀_mem := hu₀_ev.1
    have hu₀_ne := hu₀_ev.2
    rw [Module.End.mem_eigenspace_iff] at hu₀_mem
    set Eμ := Submodule.map (A.wtSpace 1).subtype (LinearMap.ker (casG - μ • LinearMap.id))
    have hEg : IsGSubmodule A Eμ := by
      rintro a ha _ ⟨u, hu, rfl⟩
      refine ⟨⟨A.mode a 0 u.1, h1.2.1 a ha u.1 u.2⟩, ?_, rfl⟩
      have hu' : casG u - μ • u = 0 := LinearMap.mem_ker.mp hu
      refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
      have hcu : casimir u.1 = μ • u.1 := sub_eq_zero.mp (congr_arg Subtype.val hu')
      change casimir (A.mode a 0 u.1) - μ • A.mode a 0 u.1 = 0
      rw [hcas_comm a ha u.1, hcu, map_smul, sub_self]
    have hEne : Eμ ≠ ⊥ := fun hb => hu₀_ne <| Subtype.ext <|
      (Submodule.eq_bot_iff _).mp hb u₀.1 ⟨u₀, by show casG u₀ - μ • u₀ = 0; rw [hu₀_mem, sub_self], rfl⟩
    have hEtop := (h1.2.2 Eμ (fun _ ⟨u, _, h⟩ => h ▸ u.2) hEg).resolve_left hEne
    have hall : ∀ a ∈ A.wtSpace 1, casimir a = μ • a := by
      intro a ha
      rcases (hEtop ▸ ha : a ∈ Eμ) with ⟨u, hu, rfl⟩
      exact sub_eq_zero.mp (congr_arg Subtype.val (LinearMap.mem_ker.mp hu))
    -- Pick `a, b ∈ V₁` with `[a, b] ≠ 0`, so some `[eg i, b] ≠ 0`
    rcases hnonab with ⟨a, ha, b, hb, hab⟩
    have hb0 : b ≠ 0 := fun h => hab (by simp [h])
    have hex_i : ∃ i, A.mode (eg i) 0 b ≠ 0 := by
      by_contra hno; push Not at hno
      apply hab; rw [heg_expC a ha]
      simp [map_sum, Finset.sum_apply, LinearMap.sum_apply, hno]
    have hinner : U.inner b (casimir b) =
        ∑ i : Fin dg, U.inner (A.mode (eg i) 0 b) (A.mode (eg i) 0 b) := by
      simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply, U_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wt1_adj U hcft (hgHerm_le _ (heg_mem i)).1 0, (hgHerm_le _ (heg_mem i)).2, neg_zero,
        LinearMap.map_neg A.mode, Pi.neg_apply, LinearMap.neg_apply, U_neg_left U, neg_neg]
    rw [hall b hb, U.smul_right, U_self_eq_re U b] at hinner
    have hrhs : ∑ i : Fin dg, U.inner (A.mode (eg i) 0 b) (A.mode (eg i) 0 b) =
        ((∑ i : Fin dg, (U.inner (A.mode (eg i) 0 b) (A.mode (eg i) 0 b)).re : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun i _ => U_self_eq_re U _
    rw [hrhs] at hinner
    have hbpos := U_self_re_pos U hb0
    have hbne : ((U.inner b b).re : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    set S_re := ∑ i : Fin dg, (U.inner (A.mode (eg i) 0 b) (A.mode (eg i) 0 b)).re
    have hSpos : 0 < S_re := by
      rcases hex_i with ⟨i₀', hi₀'⟩
      exact Finset.sum_pos' (fun i _ => U.self_nonneg _)
        ⟨i₀', Finset.mem_univ _, U_self_re_pos U hi₀'⟩
    have hμeq : μ = ((S_re / (U.inner b b).re : ℝ) : ℂ) := by
      push_cast; rw [eq_div_iff hbne]; exact hinner
    exact ⟨S_re / (U.inner b b).re, div_pos hSpos hbpos, fun x hx => hμeq ▸ hall x hx⟩
  rcases hcas_wt1 with ⟨κ, hκ_pos, hκ_wt1⟩
  -- Sugawara vector `S = ∑ i, (eg i)_{(-1)} (eg i) ∈ V₂^𝔤`
  set S : V := ∑ i : Fin dg, A.mode (eg i) (-1) (eg i)
  have hS_mem : S ∈ A.wtSpace 2 := Submodule.sum_mem _ fun i _ => by
    simpa using A.mode_mem 1 1 (-1) _ (hgHerm_le _ (heg_mem i)).1 _ (hgHerm_le _ (heg_mem i)).1
  have hS_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 S = 0 := by
    intro a ha
    simp only [S, map_sum]
    have hstep : ∀ i, A.mode a 0 (A.mode (eg i) (-1) (eg i)) =
        A.mode (A.mode a 0 (eg i)) (-1) (eg i) + A.mode (eg i) (-1) (A.mode a 0 (eg i)) := by
      intro i
      have h := wt1_mode_zero_comm_mode A (a := a) (u := eg i) (w := eg i) (-1)
      rw [sub_eq_iff_eq_add.mp h, add_comm]
    simp only [hstep]
    have hexp : ∀ i, A.mode a 0 (eg i) =
        ∑ j : Fin dg, bilin U (eg j) (A.mode a 0 (eg i)) • eg j :=
      fun i => heg_expC _ (h1.2.1 a ha _ (hgHerm_le _ (heg_mem i)).1)
    have hskew : ∀ i j, bilin U (eg j) (A.mode a 0 (eg i)) =
        -bilin U (eg i) (A.mode a 0 (eg j)) := fun i j => by
      rw [bilin_symm U hcft (hgHerm_le _ (heg_mem j)).1 (h1.2.1 a ha _ (hgHerm_le _ (heg_mem i)).1),
        bilin_ad_inv U hcft ha (hgHerm_le _ (heg_mem i)).1 (hgHerm_le _ (heg_mem j)).1]
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin dg, A.mode (A.mode a 0 (eg i)) (-1) (eg i)) =
        ∑ i : Fin dg, ∑ j : Fin dg,
          bilin U (eg j) (A.mode a 0 (eg i)) • A.mode (eg j) (-1) (eg i) :=
      Finset.sum_congr rfl fun i _ => by conv_lhs => rw [hexp i]; simp [map_sum, Finset.sum_apply, LinearMap.sum_apply]
    have hs2 : (∑ i : Fin dg, A.mode (eg i) (-1) (A.mode a 0 (eg i))) =
        ∑ i : Fin dg, ∑ j : Fin dg,
          bilin U (eg i) (A.mode a 0 (eg j)) • A.mode (eg j) (-1) (eg i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by conv_lhs => rw [hexp j]; simp [map_sum]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [hskew i j, neg_smul, neg_add_cancel]
  have hS_wt1 : ∀ a ∈ A.wtSpace 1, A.mode S 1 a = ((κ : ℂ) + 2) • a := by
    intro a ha
    simp only [S, map_sum, Finset.sum_apply, LinearMap.sum_apply]
    have hterm : ∀ i, A.mode (A.mode (eg i) (-1) (eg i)) 1 a =
        A.mode (eg i) 0 (A.mode (eg i) 0 a) + (2 : ℂ) • (bilin U (eg i) a • eg i) := by
      intro i
      rw [mode_neg_one_one, finsum_eq_sum_of_support_subset _ (s := {0, 1})]
      · rw [Finset.sum_pair zero_ne_one]
        have h2a : A.mode (eg i) 2 a = 0 :=
          cft_neg_zero A hcft (n := 1 + 1 - 2 - 1) (by omega)
            (A.mode_mem 1 1 2 _ (hgHerm_le _ (heg_mem i)).1 a ha)
        simp only [Nat.cast_zero, Nat.cast_one, sub_zero, add_zero, neg_zero,
          show (1 : ℤ) + 1 = 2 by omega, h2a, map_zero,
          mode_one_wt1 U hcft (hgHerm_le _ (heg_mem i)).1 ha, map_smul, A.creation_neg_one]
        module
      · intro j hj
        simp only [Function.mem_support, ne_eq] at hj
        by_contra hnot
        have h0 : j ≠ 0 := fun h => hnot (by simp [h])
        have h1 : j ≠ 1 := fun h => hnot (by simp [h])
        have hj2 : 2 ≤ j := by omega
        have h1' : A.mode (eg i) (1 + (j : ℤ)) a = 0 :=
          cft_neg_zero A hcft (n := 1 + 1 - (1 + (j : ℤ)) - 1) (by omega)
            (A.mode_mem 1 1 _ _ (hgHerm_le _ (heg_mem i)).1 a ha)
        have h2' : A.mode (eg i) (j : ℤ) a = 0 :=
          cft_neg_zero A hcft (n := 1 + 1 - (j : ℤ) - 1) (by omega)
            (A.mode_mem 1 1 _ _ (hgHerm_le _ (heg_mem i)).1 a ha)
        exact hj (by simp [h1', h2'])
    rw [show (∑ i : Fin dg, A.mode (A.mode (eg i) (-1) (eg i)) 1 a) =
      ∑ i : Fin dg, (A.mode (eg i) 0 (A.mode (eg i) 0 a) + (2 : ℂ) • (bilin U (eg i) a • eg i)) from
        Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← heg_expC a ha]
    have hca : (∑ i : Fin dg, A.mode (eg i) 0 (A.mode (eg i) 0 a)) = casimir a := by
      simp [casimir]
    rw [hca]
    rw [hκ_wt1 a ha, add_smul]
  have hκ2_ne : (κ : ℂ) + 2 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hS_ne : S ≠ 0 := by
    intro h0
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h1.1 with ⟨a, ha, ha0⟩
    have hs := hS_wt1 a ha
    rw [h0, map_zero, Pi.zero_apply, LinearMap.zero_apply] at hs
    exact ha0 ((smul_eq_zero.mp hs.symm).resolve_left hκ2_ne)
  have homega_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 A.omega = 0 := by
    intro a ha
    rw [← vir_neg_two_vac A, ← wt1_vir_comm U hcft ha (-2), A.creation_nonneg a 0 le_rfl, map_zero]
  obtain ⟨μS, hμS⟩ := mf_fixed_collinear U hcft hmf hS_mem A.omega_mem hS_ne hS_fix homega_fix
  have hμS_eq : μS = ((κ : ℂ) + 2)⁻¹ := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h1.1 with ⟨a, ha, ha0⟩
    have h := A.grading 1 a ha
    rw [Int.cast_one] at h
    rw [hμS, map_smul, Pi.smul_apply, LinearMap.smul_apply, hS_wt1 a ha, smul_smul] at h
    have : μS * ((κ : ℂ) + 2) = 1 := (smul_left_injective ℂ ha0) h
    exact eq_inv_of_mul_eq_one_left this
  have hcas_I : ∀ v ∈ I, casimir v = ((2 * κ + 4 : ℝ) : ℂ) • v := by
    intro v hv
    have hSv : A.mode S 1 v = casimir v := by
      simp only [S, casimir, map_sum, Finset.sum_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mode_neg_one_one, finsum_eq_single _ 0]
      · simp [hI_prim1 _ (hgHerm_le _ (heg_mem i)).1 v hv]
      · intro j hj
        have hja : A.mode (eg i) (1 + (j : ℤ)) v = 0 := by
          by_cases hj1 : j = 1
          · subst hj1; exact hI_prim2 _ (hgHerm_le _ (heg_mem i)).1 v hv
          · exact cft_neg_zero A hcft (n := 1 + 2 - (1 + (j : ℤ)) - 1) (by omega)
              (A.mode_mem 1 2 _ _ (hgHerm_le _ (heg_mem i)).1 v (hIle hv))
        have hjb : A.mode (eg i) (j : ℤ) v = 0 := by
          by_cases hj1 : j = 1
          · subst hj1; exact hI_prim1 _ (hgHerm_le _ (heg_mem i)).1 v hv
          · by_cases hj2 : j = 2
            · subst hj2; exact hI_prim2 _ (hgHerm_le _ (heg_mem i)).1 v hv
            · exact cft_neg_zero A hcft (n := 1 + 2 - (j : ℤ) - 1) (by omega)
                (A.mode_mem 1 2 _ _ (hgHerm_le _ (heg_mem i)).1 v (hIle hv))
        simp [hja, hjb]
    have hg := A.grading 2 v (hIle hv)
    rw [hμS, hμS_eq, map_smul, Pi.smul_apply, LinearMap.smul_apply, hSv] at hg
    have hmul := congr_arg (((κ : ℂ) + 2) • ·) hg
    rw [smul_smul, mul_inv_cancel₀ hκ2_ne, one_smul, smul_smul] at hmul
    rw [hmul]; congr 1; push_cast; ring
  refine ⟨dg, eg, κ, heg_mem, heg_expC, hκ_pos, fun a ha => ?_, fun v hv => ?_⟩
  · simpa only [casimir, LinearMap.sum_apply, LinearMap.comp_apply] using hκ_wt1 a ha
  · simpa only [casimir, LinearMap.sum_apply, LinearMap.comp_apply] using hcas_I v hv

lemma no_conspiracy_112 (hcft : IsCFTType A)
    (h1 : IsSimpleGSubmodule A (A.wtSpace 1))
    (hdim2 : 2 ≤ Module.finrank ℂ (A.wtSpace 1))
    {ι : Type} {M : ι → Submodule ℂ V} (i₀ : ι)
    (hmf : IsMultiplicityFreeDecomp A (A.wtSpace 2) M)
    (hhom : HasOneDimGInvMaps A (A.wtSpace 1) (A.wtSpace 1) (M i₀))
    (hvan : ∀ u ∈ A.wtSpace 1, ∀ v ∈ A.wtSpace 1,
      A.mode u (-1) v ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j) : False := by
  have : Module.Finite ℂ (A.wtSpace 1) := A.wtSpace_finite 1
  have : Module.Finite ℂ (A.wtSpace 2) := A.wtSpace_finite 2
  set I := M i₀
  have hIle : I ≤ A.wtSpace 2 := (hmf.1 i₀).1
  have hIsim : IsSimpleGSubmodule A I := (hmf.1 i₀).2
  have : Module.Finite ℂ I :=
    Module.Finite.of_injective (Submodule.inclusion hIle) (Submodule.inclusion_injective hIle)
  -- Non-abelianness and perfectness `[V₁, V₁] = V₁`
  have hnonab : ∃ a ∈ A.wtSpace 1, ∃ b ∈ A.wtSpace 1, A.mode a 0 b ≠ 0 := by
    by_contra hab; push Not at hab
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h1.1 with ⟨a, ha, ha0⟩
    have hsp := span_singleton_simple ha0 fun x hx => hab x hx a ha
    have heq := (h1.2.2 _ ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) hsp.2.1).resolve_left hsp.1
    have : Module.finrank ℂ (A.wtSpace 1) = 1 := by
      rw [← heq, finrank_span_singleton ha0]
    omega
  have hperf : Submodule.span ℂ {w | ∃ a ∈ A.wtSpace 1, ∃ b ∈ A.wtSpace 1, w = A.mode a 0 b} =
      A.wtSpace 1 := by
    set D := Submodule.span ℂ {w | ∃ a ∈ A.wtSpace 1, ∃ b ∈ A.wtSpace 1, w = A.mode a 0 b}
    have hDle : D ≤ A.wtSpace 1 := Submodule.span_le.mpr fun _ ⟨a, ha, b, hb, hw⟩ =>
      hw ▸ h1.2.1 a ha b hb
    have hDg : IsGSubmodule A D := fun z hz w hw =>
      Submodule.span_induction (fun x ⟨a, ha, b, hb, hx⟩ =>
        Submodule.subset_span ⟨z, hz, x, hDle (Submodule.subset_span ⟨a, ha, b, hb, hx⟩), rfl⟩)
        (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact D.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact D.smul_mem c h1) hw
    have hDne : D ≠ ⊥ := by
      rcases hnonab with ⟨a, ha, b, hb, hab⟩
      intro h0; exact hab ((Submodule.eq_bot_iff _).mp h0 _ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩))
    exact (h1.2.2 D hDle hDg).resolve_left hDne
  -- Affine primary property of `I`
  have hI_orth_f : ∀ a ∈ A.wtSpace 1, ∀ b ∈ A.wtSpace 1, ∀ v ∈ I,
      U.inner v (A.mode a (-1) b) = 0 :=
    fun a ha b hb v hv => mf_orthog_rest U hcft hmf i₀ hv (hvan a ha b hb)
  have hI_prim1 : ∀ a ∈ A.wtSpace 1, ∀ v ∈ I, A.mode a 1 v = 0 := by
    intro a ha v hv
    apply U.self_eq_zero
    have hmem : A.mode a 1 v ∈ A.wtSpace 1 := by simpa using A.mode_mem 1 2 1 a ha v (hIle hv)
    rw [wt1_adj U hcft ha 1, U.conj_symm, hI_orth_f _ (U_phi_wtSpace U ha) _ hmem v hv,
      map_zero, neg_zero]
  have hI_prim2 : ∀ a ∈ A.wtSpace 1, ∀ v ∈ I, A.mode a 2 v = 0 := by
    intro a ha v hv
    have hmem : A.mode a 2 v ∈ A.wtSpace 0 := by simpa using A.mode_mem 1 2 2 a ha v (hIle hv)
    rcases cft_zero_span A hcft hmem with ⟨c, hc⟩
    have h0 : U.inner A.vac (A.mode a 2 v) = 0 := by
      rw [wt1_adj U hcft ha 2, ← vir_neg_one_apply]
      suffices ∀ x ∈ A.wtSpace 1, U.inner (A.vir (-1) x) v = 0 by
        rw [this _ (U_phi_wtSpace U ha), neg_zero]
      intro x hx; rw [← hperf] at hx
      refine Submodule.span_induction ?_ (by simp [U_zero_left])
        (fun _ _ _ _ h1 h2 => by simp [map_add, U_add_left, h1, h2])
        (fun c _ _ h1 => by simp [map_smul, U_smul_left, h1]) hx
      rintro _ ⟨p, hp, q, hq, rfl⟩
      rw [← wt1_skew U hcft hp hq, U_sub_left, U.conj_symm _ v, hI_orth_f p hp q hq v hv,
        U.conj_symm _ v, hI_orth_f q hq p hp v hv, map_zero, sub_self]
    rw [hc, U.smul_right] at h0
    have hvne : U.inner A.vac A.vac ≠ 0 := fun h => A.vac_ne_zero (U.self_eq_zero _ h)
    rw [hc, (mul_eq_zero.mp h0).resolve_right hvne, zero_smul]
  -- Compact Hermitian real form `hR_full = {x ∈ V₁ | phi x = -x}` (so `(mode x 0)† = mode x 0`, `bilin` pos-def real)
  let gHerm : Submodule ℝ V := {
    carrier := {x ∈ A.wtSpace 1 | U.phi x = -x}
    add_mem' := fun {_ _} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, neg_add]⟩
    zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
    smul_mem' := fun c {_} ha => ⟨Submodule.smul_mem _ (c : ℂ) ha.1, by
      change U.phi ((c : ℂ) • _) = -((c : ℂ) • _)
      rw [map_smulₛₗ, Complex.conj_ofReal, ha.2, smul_neg]⟩ }
  have : Module.Finite ℝ (A.wtSpace 1) := Module.Finite.trans ℂ (A.wtSpace 1)
  have : Module.Finite ℝ gHerm := by
    let inc : gHerm →ₗ[ℝ] A.wtSpace 1 := {
      toFun := fun x => ⟨x.1, x.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective inc fun u₁ u₂ h => Subtype.ext (congr_arg (fun z : A.wtSpace 1 => z.1) h)
  have hgHerm_bilin : ∀ x ∈ gHerm, ∀ y ∈ gHerm,
      bilin U x y = (((U.inner x y).re / normVac U : ℝ) : ℂ) := by
    intro x hx y hy
    have h1 : bilin U x y = U.inner x y / (normVac U : ℂ) := by
      rw [bilin_eq_inner U hcft hx.1 y, hx.2, U_neg_left, neg_neg]
    have h2 : bilin U x y = conj (bilin U x y) := by
      have hp := bilin_phi U hcft hx.1 hy.1
      rw [hx.2, hy.2, show -x = (-1 : ℂ) • x by simp, show -y = (-1 : ℂ) • y by simp,
        bilin_smul_left, bilin_smul_right] at hp
      linear_combination hp
    have him : (U.inner x y).im = 0 := by
      have hc : U.inner x y = conj (U.inner x y) := by
        have hnv : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
        rw [h1, map_div₀, Complex.conj_ofReal] at h2
        exact (div_left_inj' hnv).mp h2
      have := congr_arg Complex.im hc; simp at this; linarith
    rw [h1, show U.inner x y = ((U.inner x y).re : ℂ) from Complex.ext rfl (by simp [him])]
    push_cast; rfl
  let bR : V → V → ℝ := fun x y => (bilin U x y).re
  have hbR_eq : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bilin U x y = (bR x y : ℂ) := fun x hx y hy => by
    simp only [bR, hgHerm_bilin x hx y hy, Complex.ofReal_re]
  have hbR_add : ∀ x y₁ y₂, bR x (y₁ + y₂) = bR x y₁ + bR x y₂ := fun x y₁ y₂ => by
    simp [bR, bilin_add_right]
  have hbR_smul : ∀ x (c : ℝ) y, bR x (c • y) = c * bR x y := fun x c y => by
    have hcy : c • y = (c : ℂ) • y := rfl
    simp only [bR, hcy, bilin_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hbR_sym_g : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bR x y = bR y x := fun x hx y hy => by
    simp [bR, bilin_symm U hcft hx.1 hy.1]
  have hbR_pos : ∀ x ∈ gHerm, x ≠ 0 → 0 < bR x x := fun x hx hx0 => by
    have := congr_arg Complex.re (hgHerm_bilin x hx x hx)
    simp only [Complex.ofReal_re] at this
    change 0 < (bilin U x x).re; rw [this]
    exact div_pos (U_self_re_pos U hx0) (normVac_pos U)
  have hdecomp_g : ∀ a ∈ A.wtSpace 1,
      (2⁻¹ : ℂ) • (a - U.phi a) ∈ gHerm ∧
      (-(2⁻¹ : ℂ) * Complex.I) • (a + U.phi a) ∈ gHerm ∧
      a = (2⁻¹ : ℂ) • (a - U.phi a) + Complex.I • ((-(2⁻¹ : ℂ) * Complex.I) • (a + U.phi a)) := by
    intro a ha
    have hpa := U_phi_wtSpace U ha
    refine ⟨⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ ha hpa), ?_⟩,
      ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ ha hpa), ?_⟩, ?_⟩
    · rw [map_smulₛₗ, map_sub, U.phi_inv]
      have hc : (starRingEnd ℂ) (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by rw [map_inv₀, map_ofNat]
      rw [hc]; module
    · rw [map_smulₛₗ, map_add, U.phi_inv]
      have hc : (starRingEnd ℂ) (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
        rw [map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_I]; ring
      rw [hc]; module
    · rw [smul_smul]
      have : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
        rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
      rw [this]; module
  let bR_sym : V → V → ℝ := fun x y => (bR x y + bR y x) / 2
  have hbRs_eq : ∀ x ∈ gHerm, ∀ y ∈ gHerm, bR_sym x y = bR x y := fun x hx y hy => by
    simp [bR_sym, hbR_sym_g x hx y hy]
  have hbRs_add : ∀ u v₁ v₂, bR_sym u (v₁ + v₂) = bR_sym u v₁ + bR_sym u v₂ := fun u v₁ v₂ => by
    simp [bR_sym, bR, bilin_add_left, bilin_add_right]; ring
  have hbRs_smul : ∀ u (c : ℝ) v, bR_sym u (c • v) = c * bR_sym u v := fun u c v => by
    have hcv : c • v = (c : ℂ) • v := rfl
    simp only [bR_sym, bR, hcv, bilin_smul_left, bilin_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hbRs_sym : ∀ u v, bR_sym u v = bR_sym v u := fun u v => by simp [bR_sym, add_comm]
  obtain ⟨dg, eg, κ, heg_mem, heg_expC, hκ_pos, hκ_wt1, hcas_I⟩ :=
    sugawara_casimir_112 U hcft h1 hnonab hmf hIle hI_prim1 hI_prim2 gHerm (fun _ h => h)
      bR hbR_eq hbR_sym_g hbR_pos hdecomp_g bR_sym hbRs_eq hbRs_add hbRs_smul hbRs_sym
  let casimir : Module.End ℂ V := ∑ i : Fin dg, A.mode (eg i) 0 ∘ₗ A.mode (eg i) 0
  -- Maximal abelian subalgebra `hR ≤ gHerm`
  let IsAb : Submodule ℝ V → Prop := fun T => T ≤ gHerm ∧ ∀ x ∈ T, ∀ y ∈ T, A.mode x 0 y = 0
  have hex_max : ∃ hR : Submodule ℝ V, IsAb hR ∧
      ∀ T : Submodule ℝ V, IsAb T → hR ≤ T → hR = T := by
    let Sset : Set ℕ := {k | ∃ T : Submodule ℝ V, IsAb T ∧
      k = Module.finrank ℝ (Submodule.comap gHerm.subtype T)}
    have hbdd : BddAbove Sset := ⟨Module.finrank ℝ gHerm, by
      rintro k ⟨T, _, rfl⟩; exact Submodule.finrank_le _⟩
    have hneS : Sset.Nonempty := ⟨0, ⊥, ⟨bot_le, by simp⟩, by
      have : Submodule.comap gHerm.subtype ⊥ = ⊥ := by ext x; simp
      rw [this, finrank_bot]⟩
    obtain ⟨hR, hhR_ab, hhR_rk⟩ := Nat.sSup_mem hneS hbdd
    refine ⟨hR, hhR_ab, fun T hT hle => ?_⟩
    have hle' : Submodule.comap gHerm.subtype hR ≤ Submodule.comap gHerm.subtype T :=
      Submodule.comap_mono hle
    have hrk_le : Module.finrank ℝ (Submodule.comap gHerm.subtype T) ≤
        Module.finrank ℝ (Submodule.comap gHerm.subtype hR) := by
      rw [← hhR_rk]; exact le_csSup hbdd ⟨T, hT, rfl⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle' (le_antisymm (Submodule.finrank_mono hle') hrk_le)
    apply le_antisymm hle; intro x hx
    have : (⟨x, hT.1 hx⟩ : gHerm) ∈ Submodule.comap gHerm.subtype hR := heq ▸ hx
    exact this
  obtain ⟨hR, ⟨hhR_le, hhR_ab⟩, hhR_max⟩ := hex_max
  have : Module.Finite ℝ hR :=
    Module.Finite.of_injective (Submodule.inclusion hhR_le) (Submodule.inclusion_injective hhR_le)
  obtain ⟨rk, eh, heh_mem, heh_onb, heh_exp⟩ := real_orthonormal_basis hR bR_sym
    hbRs_add hbRs_smul hbRs_sym
    (fun v hv hv0 => by rw [hbRs_eq v (hhR_le hv) v (hhR_le hv)]; exact hbR_pos v (hhR_le hv) hv0)
  have heh_bR : ∀ i j, bR (eh i) (eh j) = if i = j then 1 else 0 := fun i j => by
    rw [← hbRs_eq _ (hhR_le (heh_mem i)) _ (hhR_le (heh_mem j)), heh_onb]
  have heh_exp' : ∀ h ∈ hR, h = ∑ i : Fin rk, bR (eh i) h • eh i := fun h hh => by
    conv_lhs => rw [heh_exp h hh]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hbRs_eq _ (hhR_le (heh_mem i)) h (hhR_le hh)]
  have hh_adj : ∀ h ∈ hR, ∀ u v : V, U.inner u (A.mode h 0 v) = U.inner (A.mode h 0 u) v := by
    intro h hh u v
    rw [wt1_adj U hcft (hhR_le hh).1 0, (hhR_le hh).2, neg_zero, map_neg, Pi.neg_apply, LinearMap.neg_apply,
      U_neg_left, neg_neg]
  -- Weight spaces of any `hR`-invariant submodule `W ≤ V`
  let wtSp : Submodule ℂ V → V → Submodule ℂ V := fun W α => {
    carrier := {w ∈ W | ∀ h ∈ hR, A.mode h 0 w = (bR α h : ℂ) • w}
    add_mem' := fun {_ _} ha hb => ⟨W.add_mem ha.1 hb.1, fun h hh => by
      rw [map_add, ha.2 h hh, hb.2 h hh, smul_add]⟩
    zero_mem' := ⟨W.zero_mem, fun _ _ => by simp⟩
    smul_mem' := fun c {_} ha => ⟨W.smul_mem c ha.1, fun h hh => by
      rw [map_smul, ha.2 h hh, smul_comm]⟩ }
  have hwtSp_orth : ∀ (W : Submodule ℂ V) {α β : V}, α ∈ hR → β ∈ hR → α ≠ β →
      ∀ u ∈ wtSp W α, ∀ v ∈ wtSp W β, U.inner u v = 0 := by
    intro W α β hα hβ hne u hu v hv
    have hex : ∃ h ∈ hR, bR α h ≠ bR β h := by
      by_contra hall; push Not at hall
      have h0 : bR (α - β) (α - β) = 0 := by
        have hsub := hR.sub_mem hα hβ
        have heq := hall (α - β) hsub
        simp only [bR, sub_eq_add_neg, bilin_add_left, bilin_neg_left,
          Complex.add_re, Complex.neg_re] at heq ⊢
        linarith
      exact hne (sub_eq_zero.mp (by
        by_contra h1; linarith [hbR_pos _ (hhR_le (hR.sub_mem hα hβ)) h1]))
    rcases hex with ⟨h, hh, hdif⟩
    have heq := hh_adj h hh u v
    rw [hv.2 h hh, U.smul_right, hu.2 h hh, U_smul_left, Complex.conj_ofReal] at heq
    have hmul : ((bR β h : ℂ) - (bR α h : ℂ)) * U.inner u v = 0 := by linear_combination heq
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hdif.symm))
  -- Joint orthogonal weight decomposition of any finite-dimensional `hR`-invariant `W ≤ V`
  have hwt_decomp : ∀ (W : Submodule ℂ V), Module.Finite ℂ W →
      (∀ h ∈ hR, ∀ w ∈ W, A.mode h 0 w ∈ W) →
      ∃ S : Finset V, (∀ α ∈ S, α ∈ hR ∧ wtSp W α ≠ ⊥) ∧
        ∀ w ∈ W, ∃ f : V → V, (∀ α ∈ S, f α ∈ wtSp W α) ∧ w = ∑ α ∈ S, f α := by
    classical
    intro W hWfin hWinv
    generalize hd : Module.finrank ℂ W = d
    induction d using Nat.strong_induction_on generalizing W with
    | h d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd
        exact ⟨∅, by simp, fun w hw => ⟨fun _ => 0, by simp, by rw [hbot] at hw; simpa using hw⟩⟩
      have hWne : W ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; omega
      by_cases hscalar : ∀ h ∈ hR, ∃ c : ℂ, ∀ w ∈ W, A.mode h 0 w = c • w
      · rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨w₀, hw₀, hw₀0⟩
        have hreal : ∀ h ∈ hR, ∃ r : ℝ, ∀ w ∈ W, A.mode h 0 w = (r : ℂ) • w := by
          intro h hh
          rcases hscalar h hh with ⟨c, hc⟩
          have heq := hh_adj h hh w₀ w₀
          rw [hc w₀ hw₀, U.smul_right, U_smul_left] at heq
          have hne : U.inner w₀ w₀ ≠ 0 := fun h0 => hw₀0 (U.self_eq_zero _ h0)
          have hcc : c = conj c := mul_right_cancel₀ hne heq
          have him : c.im = 0 := by have := congr_arg Complex.im hcc; simp at this; linarith
          have hcre : c = (c.re : ℂ) := Complex.ext rfl (by simp [him])
          exact ⟨c.re, fun w hw => by rw [← hcre]; exact hc w hw⟩
        choose rf hrf using fun i : Fin rk => hreal (eh i) (heh_mem i)
        set α : V := ∑ i : Fin rk, rf i • eh i
        have hα : α ∈ hR := Submodule.sum_mem _ fun i _ => hR.smul_mem _ (heh_mem i)
        have hα_bR : ∀ i : Fin rk, bR α (eh i) = rf i := fun i => by
          rw [hbR_sym_g α (hhR_le hα) _ (hhR_le (heh_mem i))]
          simp only [α]
          have : ∀ s : Finset (Fin rk), bR (eh i) (∑ j ∈ s, rf j • eh j) =
              ∑ j ∈ s, rf j * bR (eh i) (eh j) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [bR, bilin_zero_right U]
            | insert j s hj ihs =>
              rw [Finset.sum_insert hj, hbR_add, hbR_smul, ihs, Finset.sum_insert hj]
          rw [this, Finset.sum_eq_single i]
          · simp [heh_bR]
          · intro j _ hji; simp [heh_bR, Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hW_wt : ∀ w ∈ W, w ∈ wtSp W α := by
          intro w hw; refine ⟨hw, fun h hh => ?_⟩
          conv_lhs => rw [heh_exp' h hh]
          have hlin1 : ∀ s : Finset (Fin rk),
              A.mode (∑ i ∈ s, bR (eh i) h • eh i) 0 w =
                ∑ i ∈ s, (bR (eh i) h : ℂ) • A.mode (eh i) 0 w := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ihs =>
              rw [Finset.sum_insert hi, map_add, Pi.add_apply, LinearMap.add_apply,
                show bR (eh i) h • eh i = (bR (eh i) h : ℂ) • eh i from (algebraMap_smul ℂ _ _).symm,
                map_smul, Pi.smul_apply, LinearMap.smul_apply, ihs, Finset.sum_insert hi]
          have hlin2 : ∀ s : Finset (Fin rk),
              bR α (∑ i ∈ s, bR (eh i) h • eh i) = ∑ i ∈ s, bR (eh i) h * bR α (eh i) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [bR, bilin_zero_right U]
            | insert i s hi ihs =>
              rw [Finset.sum_insert hi, hbR_add, hbR_smul, ihs, Finset.sum_insert hi]
          rw [hlin1]
          conv_rhs => rw [heh_exp' h hh, hlin2]
          push_cast; rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrf i w hw, hα_bR i, smul_smul]
        refine ⟨{α}, by simp only [Finset.mem_singleton, forall_eq]; exact ⟨hα, fun hb =>
          hw₀0 ((Submodule.eq_bot_iff _).mp hb w₀ (hW_wt w₀ hw₀))⟩,
          fun w hw => ⟨fun _ => w, by simp [hW_wt w hw], by simp⟩⟩
      · push Not at hscalar
        rcases hscalar with ⟨h₀', hh₀', hnotsc⟩
        let op : Module.End ℂ W := {
          toFun := fun w => ⟨A.mode h₀' 0 w.1, hWinv h₀' hh₀' w.1 w.2⟩
          map_add' := fun w₁ w₂ => Subtype.ext (map_add _ w₁.1 w₂.1)
          map_smul' := fun c w => Subtype.ext (map_smul _ c w.1) }
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue op
        let W₁ : Submodule ℂ V := {
          carrier := {w ∈ W | A.mode h₀' 0 w = μ • w}
          add_mem' := fun {_ _} ha hb => ⟨W.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, smul_add]⟩
          zero_mem' := ⟨W.zero_mem, by simp⟩
          smul_mem' := fun c {_} ha => ⟨W.smul_mem c ha.1, by rw [map_smul, ha.2, smul_comm]⟩ }
        let W₂ : Submodule ℂ V := {
          carrier := {w ∈ W | ∀ u ∈ W₁, U.inner u w = 0}
          add_mem' := fun {_ _} ha hb => ⟨W.add_mem ha.1 hb.1, fun u hu => by simp [U.add_right, ha.2 u hu, hb.2 u hu]⟩
          zero_mem' := ⟨W.zero_mem, fun u _ => U_zero_right U u⟩
          smul_mem' := fun c {_} ha => ⟨W.smul_mem c ha.1, fun u hu => by simp [U.smul_right, ha.2 u hu]⟩ }
        have hW₁le : W₁ ≤ W := fun _ hw => hw.1
        have hW₂le : W₂ ≤ W := fun _ hw => hw.1
        have hW₁f : Module.Finite ℂ W₁ :=
          Module.Finite.of_injective (Submodule.inclusion hW₁le) (Submodule.inclusion_injective hW₁le)
        have hW₂f : Module.Finite ℂ W₂ :=
          Module.Finite.of_injective (Submodule.inclusion hW₂le) (Submodule.inclusion_injective hW₂le)
        have hW₁ne : W₁ ≠ ⊥ := by
          rcases hμ.exists_hasEigenvector with ⟨v, hvev⟩
          have hv1 := hvev.1
          have hv2 := hvev.2
          rw [Module.End.mem_eigenspace_iff] at hv1
          intro hb; apply hv2; apply Subtype.ext
          exact (Submodule.eq_bot_iff _).mp hb v.1 ⟨v.2, congr_arg Subtype.val hv1⟩
        have hW₁lt : W₁ < W := lt_of_le_of_ne hW₁le fun heq => by
          rcases hnotsc μ with ⟨w, hw, hne⟩
          exact hne (heq ▸ hw : w ∈ W₁).2
        have hW₁inv : ∀ h ∈ hR, ∀ w ∈ W₁, A.mode h 0 w ∈ W₁ := by
          intro h hh w hw; refine ⟨hWinv h hh w hw.1, ?_⟩
          have hc := wt1_mode_zero_comm_mode A (a := h₀') (u := h) (w := w) 0
          rw [hhR_ab h₀' hh₀' h hh, map_zero, Pi.zero_apply, LinearMap.zero_apply, sub_eq_zero] at hc
          rw [hc, hw.2, map_smul]
        have hW₂inv : ∀ h ∈ hR, ∀ w ∈ W₂, A.mode h 0 w ∈ W₂ := fun h hh w hw =>
          ⟨hWinv h hh w hw.1, fun u hu => by
            rw [hh_adj h hh u w]; exact hw.2 _ (hW₁inv h hh u hu)⟩
        have hdisj : Disjoint W₁ W₂ := Submodule.disjoint_def.mpr fun w hw1 hw2 =>
          U.self_eq_zero w (hw2.2 w hw1)
        have hsup : W₁ ⊔ W₂ = W := by
          apply le_antisymm (sup_le hW₁le hW₂le)
          obtain ⟨d1, b1, hb1_mem, hb1_onb, hb1_exp⟩ := complex_unit_onb U W₁
          have hnvC : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
          intro w hw
          set p := ∑ i : Fin d1, (U.inner (b1 i) w / (normVac U : ℂ)) • b1 i
          have hp : p ∈ W₁ := Submodule.sum_mem _ fun i _ => W₁.smul_mem _ (hb1_mem i)
          have hq : w - p ∈ W₂ := by
            refine ⟨W.sub_mem hw (hW₁le hp), fun u hu => ?_⟩
            have hbi : ∀ i : Fin d1, U.inner (b1 i) (w - p) = 0 := fun i => by
              simp only [p, U_sub_right, U_sum_right, U.smul_right, hb1_onb i]
              rw [Finset.sum_eq_single i]
              · simp [div_mul_cancel₀ _ hnvC]
              · intro j _ hji; simp [Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hb1_exp u hu, U_sum_left]
            exact Finset.sum_eq_zero fun i _ => by rw [U_smul_left, hbi i, mul_zero]
          rw [show w = p + (w - p) by abel]; exact Submodule.add_mem_sup hp hq
        have hd_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = d := by
          have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hd] at this; exact this.symm
        have : Nontrivial W₁ := Submodule.nontrivial_iff_ne_bot.mpr hW₁ne
        have hd1_pos : 0 < Module.finrank ℂ W₁ := Module.finrank_pos
        have hd1_lt : Module.finrank ℂ W₁ < d := by rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt hW₁lt
        obtain ⟨S₁, hS₁, hexp₁⟩ := ih _ hd1_lt W₁ hW₁f hW₁inv rfl
        obtain ⟨S₂, hS₂, hexp₂⟩ := ih _ (by omega) W₂ hW₂f hW₂inv rfl
        refine ⟨S₁ ∪ S₂, fun α hα => ?_, fun w hw => ?_⟩
        · rcases Finset.mem_union.mp hα with h | h
          · exact ⟨(hS₁ α h).1, fun hb => (hS₁ α h).2 <| (Submodule.eq_bot_iff _).mpr fun x hx =>
              (Submodule.eq_bot_iff _).mp hb x ⟨hW₁le hx.1, hx.2⟩⟩
          · exact ⟨(hS₂ α h).1, fun hb => (hS₂ α h).2 <| (Submodule.eq_bot_iff _).mpr fun x hx =>
              (Submodule.eq_bot_iff _).mp hb x ⟨hW₂le hx.1, hx.2⟩⟩
        · rcases Submodule.mem_sup.mp (hsup.symm ▸ hw) with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          obtain ⟨f₁, hf₁, rfl⟩ := hexp₁ w₁ hw₁
          obtain ⟨f₂, hf₂, rfl⟩ := hexp₂ w₂ hw₂
          refine ⟨fun α => (if α ∈ S₁ then f₁ α else 0) + (if α ∈ S₂ then f₂ α else 0),
            fun α _ => Submodule.add_mem _
              (by split_ifs with h1' <;> [exact ⟨hW₁le (hf₁ α h1').1, (hf₁ α h1').2⟩; exact Submodule.zero_mem _])
              (by split_ifs with h2' <;> [exact ⟨hW₂le (hf₂ α h2').1, (hf₂ α h2').2⟩; exact Submodule.zero_mem _]),
            ?_⟩
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.union_inter_cancel_left]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.union_inter_cancel_right]
  -- Apply weight decomposition to `V₁`
  classical
  obtain ⟨wtsG, hwtsG, hexpG⟩ := hwt_decomp (A.wtSpace 1) inferInstance
    (fun h hh w hw => h1.2.1 h (hhR_le hh).1 w hw)
  have hmem_wtsG : ∀ α ∈ hR, wtSp (A.wtSpace 1) α ≠ ⊥ → α ∈ wtsG := by
    intro α hα hne; by_contra hnot
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨x, hx, hx0⟩
    obtain ⟨f, hf, hxf⟩ := hexpG x hx.1
    have : U.inner x x = 0 := by
      have h1' : U.inner x x = U.inner x (∑ β ∈ wtsG, f β) := congr_arg (U.inner x) hxf
      rw [h1', U_sum_right]
      exact Finset.sum_eq_zero fun β hβ =>
        hwtSp_orth (A.wtSpace 1) hα (hwtsG β hβ).1 (fun h => hnot (h ▸ hβ)) x hx (f β) (hf β hβ)
    exact hx0 (U.self_eq_zero x this)
  -- Zero weight space: every `(-phi)`-fixed element of `wtSp V₁ 0` lies in `hR`
  have hwt0_hR : ∀ x ∈ wtSp (A.wtSpace 1) 0, U.phi x = -x → x ∈ hR := by
    intro x hx hpx
    have hxg : x ∈ gHerm := ⟨hx.1, hpx⟩
    set T := hR ⊔ Submodule.span ℝ {x}
    have hTab : IsAb T := by
      refine ⟨sup_le hhR_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hxg), fun u hu v hv => ?_⟩
      rcases Submodule.mem_sup.mp hu with ⟨h₁, hh₁, s₁, hs₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨h₂, hh₂, s₂, hs₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₁ with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs₂ with ⟨c₂, rfl⟩
      have hxx : A.mode x 0 x = 0 := by
        have h := wt1_skew U hcft hx.1 hx.1
        rw [sub_self] at h
        exact vir_neg_one_inj U hcft (by omega) (h1.2.1 x hx.1 x hx.1) h.symm
      have hhx : ∀ h ∈ hR, A.mode h 0 x = 0 := fun h hh => by
        have hz := hx.2 h hh; simp [bR, bilin_zero_left U] at hz; exact hz
      have hxh : ∀ h ∈ hR, A.mode x 0 h = 0 := fun h hh => by
        have hs1 := wt1_skew U hcft hx.1 (hhR_le hh).1
        have hs2 := wt1_skew U hcft (hhR_le hh).1 hx.1
        rw [hhx h hh, map_zero] at hs2
        have hz : A.vir (-1) (A.mode x 0 h) = 0 := by
          have hmode_eq : A.mode x (-1) h = A.mode h (-1) x := (sub_eq_zero.mp hs2).symm
          rw [← hs1, hmode_eq, sub_self]
        exact vir_neg_one_inj U hcft (by omega) (h1.2.1 x hx.1 h (hhR_le hh).1) hz
      change A.mode (h₁ + (c₁ : ℂ) • x) 0 (h₂ + (c₂ : ℂ) • x) = 0
      simp [map_add, hhR_ab h₁ hh₁ h₂ hh₂, hhx h₁ hh₁, hxh h₂ hh₂, hxx]
    have heq := hhR_max T hTab le_sup_left
    exact heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hwt0_span : ∀ x ∈ wtSp (A.wtSpace 1) 0,
      x = ∑ i : Fin rk, bilin U (eh i) x • eh i := by
    intro x hx
    have hpx : U.phi x ∈ wtSp (A.wtSpace 1) 0 := by
      refine ⟨U_phi_wtSpace U hx.1, fun h hh => ?_⟩
      have := congr_arg U.phi (hx.2 h hh)
      rw [U.phi_mode, (hhR_le hh).2, LinearMap.map_neg A.mode, Pi.neg_apply, LinearMap.neg_apply] at this
      have h0 : bR 0 h = 0 := by simp [bR, bilin_zero_left U]
      rw [h0, Complex.ofReal_zero, zero_smul] at this ⊢
      rw [map_zero] at this
      exact neg_eq_zero.mp this
    obtain ⟨h1', h2', hxx⟩ := hdecomp_g x hx.1
    have hr1 : (2⁻¹ : ℂ) • (x - U.phi x) ∈ hR :=
      hwt0_hR _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hpx)) h1'.2
    have hr2 : (-(2⁻¹ : ℂ) * Complex.I) • (x + U.phi x) ∈ hR :=
      hwt0_hR _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hx hpx)) h2'.2
    have hexr : ∀ y ∈ hR, y = ∑ i : Fin rk, bilin U (eh i) y • eh i := fun y hy => by
      conv_lhs => rw [heh_exp' y hy]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hbR_eq _ (hhR_le (heh_mem i)) y (hhR_le hy)]; rfl
    conv_lhs => rw [hxx, hexr _ hr1, hexr _ hr2]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hxx]
    rw [bilin_add_right, bilin_smul_right, add_smul, smul_smul]
    congr 2; rw [smul_smul, bilin_smul_right, bilin_smul_right]; ring
  -- Root system `Φ = wtsG.erase 0`
  set Φ : Finset V := wtsG.erase 0
  have hΦ_mem : ∀ α ∈ Φ, α ∈ hR ∧ α ≠ 0 ∧ wtSp (A.wtSpace 1) α ≠ ⊥ := fun α hα => by
    rcases Finset.mem_erase.mp hα with ⟨hne, hw⟩
    exact ⟨(hwtsG α hw).1, hne, (hwtsG α hw).2⟩
  have hwt_bracket : ∀ {α β : V} {x y : V},
      x ∈ wtSp (A.wtSpace 1) α → y ∈ wtSp (A.wtSpace 1) β →
      A.mode x 0 y ∈ wtSp (A.wtSpace 1) (α + β) := by
    intro α β x y hx hy
    refine ⟨h1.2.1 x hx.1 y hy.1, fun h hh => ?_⟩
    have hc := wt1_mode_zero_comm_mode A (a := h) (u := x) (w := y) 0
    rw [sub_eq_iff_eq_add.mp hc, hx.2 h hh, hy.2 h hh, map_smul, Pi.smul_apply,
      LinearMap.smul_apply, map_smul, ← add_smul]
    congr 1; simp [bR, bilin_add_left]
  have hwt_act : ∀ {W : Submodule ℂ V} (hWg : IsGSubmodule A W) {α μ : V} {x w : V},
      x ∈ wtSp (A.wtSpace 1) α → w ∈ wtSp W μ →
      A.mode x 0 w ∈ wtSp W (μ + α) := by
    intro W hWg α μ x w hx hw
    refine ⟨hWg x hx.1 w hw.1, fun h hh => ?_⟩
    have hc := wt1_mode_zero_comm_mode A (a := h) (u := x) (w := w) 0
    rw [sub_eq_iff_eq_add.mp hc, hx.2 h hh, hw.2 h hh, map_smul, Pi.smul_apply,
      LinearMap.smul_apply, map_smul, ← add_smul]
    congr 1; simp [bR, bilin_add_left, add_comm]
  have hwt_phi : ∀ {α : V}, α ∈ hR → ∀ {x : V}, x ∈ wtSp (A.wtSpace 1) α →
      -U.phi x ∈ wtSp (A.wtSpace 1) (-α) := by
    intro α hα x hx
    refine ⟨Submodule.neg_mem _ (U_phi_wtSpace U hx.1), fun h hh => ?_⟩
    have := congr_arg U.phi (hx.2 h hh)
    rw [U.phi_mode, (hhR_le hh).2, LinearMap.map_neg A.mode, Pi.neg_apply, LinearMap.neg_apply,
      map_smulₛₗ] at this
    have hc : (starRingEnd ℂ) (bR α h : ℂ) = (bR α h : ℂ) := Complex.conj_ofReal _
    rw [hc] at this
    rw [map_neg, this]
    simp only [bR, bilin_neg_left U, Complex.neg_re, Complex.ofReal_neg, smul_neg, neg_smul, neg_neg]
  have hΦ_neg : ∀ α ∈ Φ, -α ∈ Φ := by
    intro α hα
    obtain ⟨hαR, hα0, hαne⟩ := hΦ_mem α hα
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hαne with ⟨x, hx, hx0⟩
    have hnx : -U.phi x ≠ 0 := by
      intro h0; apply hx0; rw [← U.phi_inv x, neg_eq_zero.mp h0, map_zero]
    refine Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hα0, hmem_wtsG (-α) (hR.neg_mem hαR) ?_⟩
    intro hb; exact hnx ((Submodule.eq_bot_iff _).mp hb _ (hwt_phi hαR hx))
  have hΦ_nonempty : Φ.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rcases hnonab with ⟨a, ha, b, hb, hab⟩
    have h0all : ∀ z ∈ A.wtSpace 1, z ∈ wtSp (A.wtSpace 1) 0 := by
      intro z hz; obtain ⟨f, hf, rfl⟩ := hexpG z hz
      refine Submodule.sum_mem _ fun α hα => ?_
      by_cases hα0 : α = 0
      · subst hα0; exact hf 0 hα
      · have hmem : α ∈ Φ := Finset.mem_erase.mpr ⟨hα0, hα⟩
        rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty α)
    apply hab
    rw [hwt0_span a (h0all a ha), hwt0_span b (h0all b hb)]
    simp [map_sum, Finset.sum_apply, LinearMap.sum_apply, hhR_ab _ (heh_mem _) _ (heh_mem _)]
  -- Bracket `[e, -phi e] = (bilin e (-phi e)) • α` and level bound `bR α α ≤ 2`
  have hroot_ef : ∀ {α : V} (hα : α ∈ Φ) {e : V} (he : e ∈ wtSp (A.wtSpace 1) α),
      A.mode e 0 (-U.phi e) = (U.inner e e / (normVac U : ℂ)) • α := by
    intro α hα e he
    obtain ⟨hαR, _, _⟩ := hΦ_mem α hα
    set f := -U.phi e
    have hf : f ∈ wtSp (A.wtSpace 1) (-α) := hwt_phi hαR he
    have hef0 : A.mode e 0 f ∈ wtSp (A.wtSpace 1) 0 := by
      simpa using hwt_bracket he hf
    have hpef : U.phi (A.mode e 0 f) = -A.mode e 0 f := by
      simp only [f, U.phi_mode, map_neg, U.phi_inv]
      have h := wt1_skew U hcft (U_phi_wtSpace U he.1) he.1
      have h' := wt1_skew U hcft he.1 (U_phi_wtSpace U he.1)
      have : A.vir (-1) (A.mode (U.phi e) 0 e + A.mode e 0 (U.phi e)) = 0 := by
        rw [map_add, ← h, ← h']; abel
      have hsum := vir_neg_one_inj U hcft (by omega)
        (Submodule.add_mem _ (h1.2.1 _ (U_phi_wtSpace U he.1) _ he.1)
          (h1.2.1 _ he.1 _ (U_phi_wtSpace U he.1))) this
      rw [neg_neg, eq_neg_of_add_eq_zero_left hsum, neg_neg]
    have hef_hR : A.mode e 0 f ∈ hR := hwt0_hR _ hef0 hpef
    have hbef : bilin U e f = U.inner e e / (normVac U : ℂ) := by
      rw [bilin_symm U hcft he.1 hf.1, bilin_eq_inner U hcft hf.1 e]
      simp only [f, map_neg, U.phi_inv, U_neg_left U, neg_neg]
    conv_lhs => rw [hwt0_span _ hef0]
    conv_rhs => rw [heh_exp' α hαR]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : bilin U (eh i) (A.mode e 0 f) = (bR α (eh i) : ℂ) * bilin U e f := by
      rw [bilin_symm U hcft (hhR_le (heh_mem i)).1 hef0.1,
        bilin_ad_inv U hcft he.1 hf.1 (hhR_le (heh_mem i)).1]
      have hskew_eh : A.mode e 0 (eh i) = -A.mode (eh i) 0 e := by
        have h1' := wt1_skew U hcft he.1 (hhR_le (heh_mem i)).1
        have h2' := wt1_skew U hcft (hhR_le (heh_mem i)).1 he.1
        have : A.vir (-1) (A.mode e 0 (eh i) + A.mode (eh i) 0 e) = 0 := by
          rw [map_add, ← h1', ← h2']; abel
        exact eq_neg_of_add_eq_zero_left (vir_neg_one_inj U hcft (by omega)
          (Submodule.add_mem _ (h1.2.1 _ he.1 _ (hhR_le (heh_mem i)).1)
            (h1.2.1 _ (hhR_le (heh_mem i)).1 _ he.1)) this)
      rw [hskew_eh, he.2 (eh i) (heh_mem i), bilin_neg_right U, neg_neg,
        bilin_smul_right, bilin_symm U hcft hf.1 he.1]
    rw [hbi, hbef, hbR_sym_g _ (hhR_le (heh_mem i)) α (hhR_le hαR), mul_comm, ← smul_smul]; rfl
  have hroot_level : ∀ α ∈ Φ, ∃ m : ℕ, 1 ≤ m ∧ 2 / bR α α = (m : ℝ) := by
    intro α hα
    obtain ⟨hαR, hα0, hαne⟩ := hΦ_mem α hα
    have hαpos : 0 < bR α α := hbR_pos α (hhR_le hαR) hα0
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hαne with ⟨e₀, he₀, he₀0⟩
    have hee_pos := U_self_re_pos U he₀0
    have hnv_pos := normVac_pos U
    set s : ℝ := Real.sqrt (2 * normVac U / (bR α α * (U.inner e₀ e₀).re))
    set E : V := (s : ℂ) • e₀
    set F : V := -U.phi E
    set H : V := ((2 / bR α α : ℝ) : ℂ) • α
    have hE_wt : E ∈ wtSp (A.wtSpace 1) α := Submodule.smul_mem _ _ he₀
    have hF_wt : F ∈ wtSp (A.wtSpace 1) (-α) := hwt_phi hαR hE_wt
    have hH_mem : H ∈ A.wtSpace 1 := Submodule.smul_mem _ _ (hhR_le hαR).1
    have hEE : U.inner E E / (normVac U : ℂ) = ((2 / bR α α : ℝ) : ℂ) := by
      rw [U.smul_right, U_smul_left U, Complex.conj_ofReal, U_self_eq_re U e₀]
      have hs2 : s * s = 2 * normVac U / (bR α α * (U.inner e₀ e₀).re) :=
        Real.mul_self_sqrt (div_nonneg (mul_nonneg zero_le_two hnv_pos.le)
          (mul_nonneg hαpos.le hee_pos.le))
      have : (s : ℂ) * ((s : ℂ) * ((U.inner e₀ e₀).re : ℂ)) / (normVac U : ℂ) =
          ((s * s * (U.inner e₀ e₀).re / normVac U : ℝ) : ℂ) := by push_cast; ring
      rw [this, hs2]; congr 1; field_simp [hαpos.ne', hee_pos.ne', hnv_pos.ne']
    have hEF : A.mode E 0 F = H := by rw [hroot_ef hα hE_wt, hEE]
    have hFE : A.mode F 0 E = -H := by
      have h1' := wt1_skew U hcft hF_wt.1 hE_wt.1
      have h2' := wt1_skew U hcft hE_wt.1 hF_wt.1
      have : A.vir (-1) (A.mode F 0 E + A.mode E 0 F) = 0 := by
        rw [map_add, ← h1', ← h2']; abel
      rw [eq_neg_of_add_eq_zero_left (vir_neg_one_inj U hcft (by omega)
        (Submodule.add_mem _ (h1.2.1 _ hF_wt.1 _ hE_wt.1) (h1.2.1 _ hE_wt.1 _ hF_wt.1)) this), hEF]
    have hHE : A.mode H 0 E = (2 : ℂ) • E := by
      simp only [H, map_smul, Pi.smul_apply, LinearMap.smul_apply, hE_wt.2 α hαR, smul_smul]
      congr 1; push_cast; field_simp [hαpos.ne']
    have hBFE : bilin U F E = ((2 / bR α α : ℝ) : ℂ) := by
      rw [bilin_eq_inner U hcft hF_wt.1 E]
      simp only [F, map_neg, U.phi_inv, U_neg_left U, neg_neg, hEE]
    exact affine_sl2_level_int U hcft hE_wt.1 hF_wt.1 hH_mem (div_pos two_pos hαpos)
      (by simp [F]) hHE hFE hBFE
  have hroot_norm_le : ∀ α ∈ Φ, bR α α ≤ 2 := by
    intro α hα
    obtain ⟨m, hm1, hmeq⟩ := hroot_level α hα
    have hαpos := hbR_pos α (hhR_le (hΦ_mem α hα).1) (hΦ_mem α hα).2.1
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [← hmeq, le_div_iff₀ hαpos, one_mul] at hm_r; exact hm_r
  have hI_level_bound : ∀ α ∈ Φ, ∀ {μ : V}, μ ∈ hR → ∀ {v : V}, v ∈ wtSp I μ → v ≠ 0 →
      2 * bR μ α ≤ 2 := by
    intro α hα μ hμ v hv hv0
    obtain ⟨hαR, hα0, hαne⟩ := hΦ_mem α hα
    have hαpos : 0 < bR α α := hbR_pos α (hhR_le hαR) hα0
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hαne with ⟨e₀, he₀, he₀0⟩
    have hee_pos := U_self_re_pos U he₀0
    have hnv_pos := normVac_pos U
    set s : ℝ := Real.sqrt (2 * normVac U / (bR α α * (U.inner e₀ e₀).re))
    set E : V := (s : ℂ) • e₀
    set F : V := -U.phi E
    have hE_wt : E ∈ wtSp (A.wtSpace 1) α := Submodule.smul_mem _ _ he₀
    have hF_wt : F ∈ wtSp (A.wtSpace 1) (-α) := hwt_phi hαR hE_wt
    have hEE : U.inner E E / (normVac U : ℂ) = ((2 / bR α α : ℝ) : ℂ) := by
      rw [U.smul_right, U_smul_left U, Complex.conj_ofReal, U_self_eq_re U e₀]
      have hs2 : s * s = 2 * normVac U / (bR α α * (U.inner e₀ e₀).re) :=
        Real.mul_self_sqrt (div_nonneg (mul_nonneg zero_le_two hnv_pos.le)
          (mul_nonneg hαpos.le hee_pos.le))
      have : (s : ℂ) * ((s : ℂ) * ((U.inner e₀ e₀).re : ℂ)) / (normVac U : ℂ) =
          ((s * s * (U.inner e₀ e₀).re / normVac U : ℝ) : ℂ) := by push_cast; ring
      rw [this, hs2]; congr 1; field_simp [hαpos.ne', hee_pos.ne', hnv_pos.ne']
    have hFE : A.mode F 0 E = -(((2 / bR α α : ℝ) : ℂ) • α) := by
      have hEF : A.mode E 0 F = ((2 / bR α α : ℝ) : ℂ) • α := by rw [hroot_ef hα hE_wt, hEE]
      have h1' := wt1_skew U hcft hF_wt.1 hE_wt.1
      have h2' := wt1_skew U hcft hE_wt.1 hF_wt.1
      have : A.vir (-1) (A.mode F 0 E + A.mode E 0 F) = 0 := by
        rw [map_add, ← h1', ← h2']; abel
      rw [eq_neg_of_add_eq_zero_left (vir_neg_one_inj U hcft (by omega)
        (Submodule.add_mem _ (h1.2.1 _ hF_wt.1 _ hE_wt.1) (h1.2.1 _ hE_wt.1 _ hF_wt.1)) this), hEF]
    have hBFE : bilin U F E = ((2 / bR α α : ℝ) : ℂ) := by
      rw [bilin_eq_inner U hcft hF_wt.1 E]
      simp only [F, map_neg, U.phi_inv, U_neg_left U, neg_neg, hEE]
    have hnn := U.self_nonneg (A.mode E (-1) v)
    have heq : U.inner (A.mode E (-1) v) (A.mode E (-1) v) =
        (((2 / bR α α - 2 / bR α α * bR μ α : ℝ) : ℂ)) * U.inner v v := by
      have hmode_pE : A.mode (U.phi E) 1 = -A.mode F 1 := by
        have hpE : U.phi E = -F := by simp [F]
        rw [hpE, map_neg, Pi.neg_apply]
      rw [wt1_adj U hcft hE_wt.1 (-1), show -(-1 : ℤ) = 1 by omega, hmode_pE,
        LinearMap.neg_apply, U_neg_left U, neg_neg]
      have hc := wt1_comm U hcft hF_wt.1 hE_wt.1 1 (-1) v
      simp only [add_neg_cancel, ↓reduceIte, hI_prim1 F hF_wt.1 v hv.1, map_zero, sub_zero,
        hFE, map_neg, map_smul, Pi.neg_apply, Pi.smul_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, hv.2 α hαR,
        hBFE, Int.cast_one, one_mul, smul_smul] at hc
      rw [hc, U_add_left U, U_neg_left U, U_smul_left U, U_smul_left U]
      simp only [map_mul, Complex.conj_ofReal]
      push_cast; ring
    rw [heq, U_self_eq_re U v] at hnn
    have hcast : (((2 / bR α α - 2 / bR α α * bR μ α : ℝ) : ℂ) * ((U.inner v v).re : ℂ)).re =
        (2 / bR α α) * (1 - bR μ α) * (U.inner v v).re := by
      have : ((2 / bR α α - 2 / bR α α * bR μ α : ℝ) : ℂ) * ((U.inner v v).re : ℂ) =
          (((2 / bR α α) * (1 - bR μ α) * (U.inner v v).re : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hcast] at hnn
    have h1m : 0 ≤ 1 - bR μ α := nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left hnn (U_self_re_pos U hv0)) (div_pos two_pos hαpos)
    linarith
  -- Choose regular `h₀ ∈ hR` separating all distinct elements of `wtsG ∪ {0}`
  obtain ⟨h₀, hh₀, hreg⟩ : ∃ h₀ ∈ hR, ∀ α ∈ insert (0 : V) wtsG, ∀ β ∈ insert (0 : V) wtsG,
      α ≠ β → bR α h₀ ≠ bR β h₀ := by
    let S0 := insert (0 : V) wtsG
    have hS0_hR : ∀ α ∈ S0, α ∈ hR := fun α hα => by
      rcases Finset.mem_insert.mp hα with rfl | h
      · exact hR.zero_mem
      · exact (hwtsG α h).1
    let curve : ℝ → V := fun t => ∑ i : Fin rk, (t ^ (i : ℕ)) • eh i
    have hcurve_mem : ∀ t, curve t ∈ hR := fun t =>
      Submodule.sum_mem _ fun i _ => hR.smul_mem _ (heh_mem i)
    let diffs : Finset V := ((S0 ×ˢ S0).image fun p => p.1 - p.2).erase 0
    have hpoly_ne : ∀ δ ∈ diffs, (∑ i : Fin rk, Polynomial.C (bR δ (eh i)) *
        Polynomial.X ^ (i : ℕ) : Polynomial ℝ) ≠ 0 := by
      intro δ hδ h0
      rcases Finset.mem_erase.mp hδ with ⟨hδ0, hδim⟩
      rcases Finset.mem_image.mp hδim with ⟨⟨α, β⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hα, hβ⟩
      have hδR : α - β ∈ hR := hR.sub_mem (hS0_hR α hα) (hS0_hR β hβ)
      apply hδ0; rw [heh_exp' (α - β) hδR]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hc := congr_arg (fun p => Polynomial.coeff p (i : ℕ)) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simp only [↓reduceIte, mul_one] at hc
        rw [hbR_sym_g _ (hhR_le (heh_mem i)) _ (hhR_le hδR), hc, zero_smul]
      · intro j _ hji; simp [Fin.val_ne_of_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let bad : Finset ℝ := diffs.biUnion fun δ =>
      if h : δ ∈ diffs then
        ((∑ i : Fin rk, Polynomial.C (bR δ (eh i)) * Polynomial.X ^ (i : ℕ)).roots).toFinset
      else ∅
    obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset bad
    refine ⟨curve t₀, hcurve_mem t₀, fun α hα β hβ hne heq => ht₀ ?_⟩
    have hδ : α - β ∈ diffs := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
      Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨α - β, hδ, ?_⟩
    rw [dif_pos hδ, Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne _ hδ),
      Polynomial.IsRoot, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hlin : ∀ (γ : V) (s : Finset (Fin rk)),
        bR γ (∑ i ∈ s, (t₀ ^ (i : ℕ)) • eh i) = ∑ i ∈ s, bR γ (eh i) * t₀ ^ (i : ℕ) := by
      intro γ s; induction s using Finset.induction_on with
      | empty => simp [bR, bilin_zero_right U]
      | insert i s hi ihs =>
        rw [Finset.sum_insert hi, hbR_add, hbR_smul, ihs, Finset.sum_insert hi]; ring
    have hsub : bR (α - β) (curve t₀) = bR α (curve t₀) - bR β (curve t₀) := by
      simp [bR, sub_eq_add_neg, bilin_add_left, bilin_neg_left U]
    rw [← hlin (α - β), hsub, heq, sub_self]
  -- Positive roots `Φ⁺` and root-adapted Casimir formula
  set Φp : Finset V := Φ.filter fun α => 0 < bR α h₀
  have hΦ_tri : ∀ α ∈ Φ, α ∈ Φp ∨ -α ∈ Φp := by
    intro α hα
    have hne : bR α h₀ ≠ 0 := by
      have := hreg α (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hα)) 0
        (Finset.mem_insert_self _ _) (hΦ_mem α hα).2.1
      simpa [bR, bilin_zero_left U] using this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right; refine Finset.mem_filter.mpr ⟨hΦ_neg α hα, ?_⟩
      have : bR (-α) h₀ = -bR α h₀ := by
        simp [bR, bilin_neg_left U]
      linarith
    · left; exact Finset.mem_filter.mpr ⟨hα, hgt⟩
  -- Orthonormal basis of each `wtSp V₁ α` for `α ∈ Φ⁺`, giving a new `bilin`-ONB of `V₁`
  have hwtSp_fin : ∀ α : V, Module.Finite ℂ (wtSp (A.wtSpace 1) α) := fun α =>
    Module.Finite.of_injective (Submodule.inclusion (fun _ h => h.1))
      (Submodule.inclusion_injective _)
  choose dα bα hbα_mem hbα_onb hbα_exp using fun α : V =>
    @complex_unit_onb _ _ _ _ U (wtSp (A.wtSpace 1) α) (hwtSp_fin α)
  set twoRho : V := ∑ α ∈ Φp, (dα α : ℝ) • α
  have htwoRho_mem : twoRho ∈ hR :=
    Submodule.sum_mem _ fun α hα => hR.smul_mem _ (hΦ_mem α (Finset.mem_of_mem_filter α hα)).1
  -- Express `casimir` in the Cartan-Weyl basis!
  have hcas_cw : ∀ w : V, casimir w =
      (∑ i : Fin rk, A.mode (eh i) 0 (A.mode (eh i) 0 w)) +
      ∑ α ∈ Φp, ((dα α : ℂ) • A.mode α 0 w +
        (2 : ℂ) • ∑ s : Fin (dα α), A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 w)) := by
    -- Expand every `a ∈ V₁` in `{eh i} ∪ {bα α s, -phi (bα α s)}`
    have hbilin_bα : ∀ α ∈ Φp, ∀ (s : Fin (dα α)) (a : V), a ∈ A.wtSpace 1 →
        bilin U (-U.phi (bα α s)) a = U.inner (bα α s) a / (normVac U : ℂ) ∧
        bilin U (bα α s) a = U.inner (-U.phi (bα α s)) a / (normVac U : ℂ) := by
      intro α hα s a ha
      have hαR := (hΦ_mem α (Finset.mem_of_mem_filter α hα)).1
      have hbs := (hbα_mem α s).1
      have hf := (hwt_phi hαR (hbα_mem α s)).1
      refine ⟨?_, ?_⟩
      · rw [bilin_eq_inner U hcft hf a, map_neg, U.phi_inv, U_neg_left U, neg_neg]
      · rw [bilin_eq_inner U hcft hbs a, U_neg_left U]
    have hexp_cw : ∀ a ∈ A.wtSpace 1, a =
        (∑ i : Fin rk, bilin U (eh i) a • eh i) +
        ∑ α ∈ Φp, ∑ s : Fin (dα α),
          (bilin U (-U.phi (bα α s)) a • bα α s + bilin U (bα α s) a • (-U.phi (bα α s))) := by
      intro a ha
      have hnvC : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
      have hpart : ∀ β ∈ wtsG, ∀ z ∈ wtSp (A.wtSpace 1) β, z =
          (if β = 0 then ∑ i : Fin rk, bilin U (eh i) z • eh i else 0) +
          ∑ α ∈ Φp, (if β = α then ∑ s : Fin (dα α), bilin U (-U.phi (bα α s)) z • bα α s
            else if β = -α then ∑ s : Fin (dα α), bilin U (bα α s) z • (-U.phi (bα α s))
            else 0) := by
        intro β hβ z hz
        by_cases hβ0 : β = 0
        · subst hβ0
          have hnot : ∀ α ∈ Φp, (0 : V) ≠ α ∧ (0 : V) ≠ -α := fun α hα => by
            have h0 := (hΦ_mem α (Finset.mem_of_mem_filter α hα)).2.1
            exact ⟨h0.symm, fun h => h0 (neg_eq_zero.mp h.symm)⟩
          simp only [↓reduceIte]
          have hz0 : ∀ α ∈ Φp,
              (if (0 : V) = α then ∑ s : Fin (dα α), bilin U (-U.phi (bα α s)) z • bα α s
               else if (0 : V) = -α then ∑ s : Fin (dα α), bilin U (bα α s) z • (-U.phi (bα α s))
               else 0) = 0 := fun α hα => by rw [if_neg (hnot α hα).1, if_neg (hnot α hα).2]
          rw [Finset.sum_eq_zero hz0, add_zero]
          exact hwt0_span z hz
        · have hβΦ : β ∈ Φ := Finset.mem_erase.mpr ⟨hβ0, hβ⟩
          simp only [hβ0, ↓reduceIte, zero_add]
          rcases hΦ_tri β hβΦ with hbp | hbn
          · rw [Finset.sum_eq_single β]
            · simp only [↓reduceIte]
              conv_lhs => rw [hbα_exp β z hz]
              exact Finset.sum_congr rfl fun s _ => by
                rw [(hbilin_bα β hbp s z hz.1).1]
            · intro α hα hαβ
              have hne2 : β ≠ -α := fun h => by
                subst h
                have h1p := (Finset.mem_filter.mp hbp).2
                have h2p := (Finset.mem_filter.mp hα).2
                have : bR (-α) h₀ = -bR α h₀ := by
                  simp [bR, bilin_neg_left U]
                linarith
              simp [hαβ.symm, hne2]
            · intro h; exact absurd hbp h
          · rw [Finset.sum_eq_single (-β)]
            · have hne1 : β ≠ -β := fun h => by
                have h2p := (Finset.mem_filter.mp hbn).2
                have : bR (-β) h₀ = -bR β h₀ := by
                  simp [bR, bilin_neg_left U]
                rw [← h] at this h2p; linarith
              simp only [hne1, neg_neg, ↓reduceIte]
              have hβR := (hΦ_mem β hβΦ).1
              have hzp : -U.phi z ∈ wtSp (A.wtSpace 1) (-β) := hwt_phi hβR hz
              have hex := congr_arg (fun t => -U.phi t) (hbα_exp (-β) (-U.phi z) hzp)
              simp only [map_neg, U.phi_inv, neg_neg, map_sum, map_smulₛₗ, map_div₀,
                Complex.conj_ofReal] at hex
              have hinv : ∀ s, conj (U.inner (bα (-β) s) (-U.phi z)) =
                  U.inner (-U.phi (bα (-β) s)) z := fun s => by
                have hi := bilin_phi U hcft (hbα_mem (-β) s).1 hz.1
                rw [bilin_eq_inner U hcft (U_phi_wtSpace U (hbα_mem (-β) s).1), U.phi_inv,
                  bilin_eq_inner U hcft (hbα_mem (-β) s).1 z, map_div₀, Complex.conj_ofReal] at hi
                have h1' := (div_left_inj' hnvC).mp hi
                simp only [U_neg_right U, U_neg_left U, map_neg] at h1' ⊢
                have h2' := congr_arg (starRingEnd ℂ) h1'
                simpa using h2'
              conv_lhs => rw [hex]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [hinv s, ← (hbilin_bα (-β) hbn s z hz.1).2, smul_neg]
            · intro α hα hαn
              have hne2 : β ≠ -α := fun h => hαn (by rw [h, neg_neg])
              have hne1 : β ≠ α := fun h => by
                subst h
                have h1p := (Finset.mem_filter.mp hα).2
                have h2p := (Finset.mem_filter.mp hbn).2
                have : bR (-β) h₀ = -bR β h₀ := by
                  simp [bR, bilin_neg_left U]
                linarith
              simp [hne1, hne2]
            · intro h; exact absurd hbn h

      have horth_bilin : ∀ {β γ : V}, β ∈ hR → γ ∈ hR → β + γ ≠ 0 →
          ∀ x ∈ wtSp (A.wtSpace 1) β, ∀ y ∈ wtSp (A.wtSpace 1) γ, bilin U x y = 0 := by
        intro β γ hβ hγ hne x hx y hy
        rw [bilin_eq_inner U hcft hx.1 y]
        have hpx : -U.phi x ∈ wtSp (A.wtSpace 1) (-β) := hwt_phi hβ hx
        have hne' : -β ≠ γ := fun h => hne (by rw [← h, add_neg_cancel])
        have h0 := hwtSp_orth (A.wtSpace 1) (hR.neg_mem hβ) hγ hne' (-U.phi x) hpx y hy
        rw [U_neg_left, neg_eq_zero] at h0
        simp [h0]
      obtain ⟨f, hf, rfl⟩ := hexpG a ha
      have hsum_eq : ∑ β ∈ wtsG, f β =
          (∑ i : Fin rk, bilin U (eh i) (∑ β ∈ wtsG, f β) • eh i) +
          ∑ α ∈ Φp, ∑ s : Fin (dα α),
            (bilin U (-U.phi (bα α s)) (∑ β ∈ wtsG, f β) • bα α s +
              bilin U (bα α s) (∑ β ∈ wtsG, f β) • (-U.phi (bα α s))) := by
        have hlinB : ∀ (x : V), bilin U x (∑ β ∈ wtsG, f β) = ∑ β ∈ wtsG, bilin U x (f β) := by
          intro x
          have hgen : ∀ s : Finset V, bilin U x (∑ β ∈ s, f β) = ∑ β ∈ s, bilin U x (f β) := by
            intro s; induction s using Finset.induction_on with
            | empty => exact bilin_zero_right U x
            | insert b s hb ihs => rw [Finset.sum_insert hb, bilin_add_right, ihs, Finset.sum_insert hb]
          exact hgen wtsG
        conv_lhs => rw [Finset.sum_congr rfl fun β hβ => hpart β hβ (f β) (hf β hβ)]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [hlinB, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β hβ => ?_
          by_cases hβ0 : β = 0
          · simp [hβ0]
          · simp only [hβ0, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun i _ => ?_
            have heh0 : eh i ∈ wtSp (A.wtSpace 1) 0 :=
              ⟨(hhR_le (heh_mem i)).1, fun h hh => by simp [hhR_ab h hh _ (heh_mem i), bR, bilin_zero_left U]⟩
            rw [horth_bilin hR.zero_mem (hwtsG β hβ).1 (by simpa using hβ0) _ heh0 _ (hf β hβ),
              zero_smul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hαΦ := Finset.mem_of_mem_filter α hα
          have hαR := (hΦ_mem α hαΦ).1
          simp_rw [hlinB, Finset.sum_smul, ← Finset.sum_add_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hβR := (hwtsG β hβ).1
          by_cases hβα : β = α
          · subst β; simp only [↓reduceIte]
            symm; refine Finset.sum_congr rfl fun s _ => ?_
            have h2ne : α + α ≠ 0 := fun h => by
              have hp := (Finset.mem_filter.mp hα).2
              have : bR (α + α) h₀ = 2 * bR α h₀ := by simp [bR, bilin_add_left]; ring
              rw [h] at this; simp [bR, bilin_zero_left U] at this; linarith
            rw [horth_bilin hαR hαR h2ne _ (hbα_mem α s) _ (hf α hβ), zero_smul, add_zero]
          · by_cases hβn : β = -α
            · subst hβn; simp only [hβα, ↓reduceIte]
              symm; refine Finset.sum_congr rfl fun s _ => ?_
              have h2ne : -α + -α ≠ 0 := fun h => by
                have hp := (Finset.mem_filter.mp hα).2
                have : bR (-α + -α) h₀ = -2 * bR α h₀ := by
                  simp [bR, bilin_add_left, bilin_neg_left U]; ring
                rw [h] at this; simp [bR, bilin_zero_left U] at this; linarith
              rw [horth_bilin (hR.neg_mem hαR) (hR.neg_mem hαR) h2ne _
                (hwt_phi hαR (hbα_mem α s)) _ (hf (-α) hβ), zero_smul, zero_add]
            · simp only [hβα, hβn, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun s _ => ?_
              have h1ne : -α + β ≠ 0 := fun h => hβα (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h))
              have h2ne : α + β ≠ 0 := fun h => hβn (eq_neg_of_add_eq_zero_right h)
              rw [horth_bilin (hR.neg_mem hαR) hβR h1ne _ (hwt_phi hαR (hbα_mem α s)) _ (hf β hβ),
                horth_bilin hαR hβR h2ne _ (hbα_mem α s) _ (hf β hβ), zero_smul, zero_smul, add_zero]
      exact hsum_eq
    -- Substitute `heg_expC` into `casimir` using `bilin_symm` and `hexp_cw`!
    intro w
    have hdual : ∀ x y : V, x ∈ A.wtSpace 1 → y ∈ A.wtSpace 1 →
        ∑ k : Fin dg, bilin U x (eg k) * bilin U y (eg k) = bilin U x y := by
      intro x y hx hy
      have : ∑ k : Fin dg, bilin U x (eg k) * bilin U y (eg k) =
          bilin U x (∑ k : Fin dg, bilin U (eg k) y • eg k) := by
        have hlin : ∀ s : Finset (Fin dg), bilin U x (∑ k ∈ s, bilin U (eg k) y • eg k) =
            ∑ k ∈ s, bilin U (eg k) y * bilin U x (eg k) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [bilin, U_zero_right]
          | insert k s hk ihs =>
            rw [Finset.sum_insert hk, bilin_add_right, bilin_smul_right, ihs, Finset.sum_insert hk]
        rw [hlin]
        exact Finset.sum_congr rfl fun k _ => by
          rw [bilin_symm U hcft (heg_mem k).1 hy, mul_comm]
      rw [this, ← heg_expC y hy]
    have hparseval : ∀ k : Fin dg, A.mode (eg k) 0 (A.mode (eg k) 0 w) =
        A.mode ((∑ i : Fin rk, bilin U (eh i) (eg k) • eh i) +
          ∑ α ∈ Φp, ∑ s : Fin (dα α),
            (bilin U (-U.phi (bα α s)) (eg k) • bα α s +
              bilin U (bα α s) (eg k) • (-U.phi (bα α s)))) 0 (A.mode (eg k) 0 w) :=
      fun k => by rw [← hexp_cw (eg k) (heg_mem k).1]
    have hpair : ∀ x ∈ A.wtSpace 1,
        ∑ k : Fin dg, bilin U x (eg k) • A.mode (eg k) 0 w = A.mode x 0 w := by
      intro x hx
      have : ∑ k : Fin dg, bilin U x (eg k) • A.mode (eg k) 0 w =
          A.mode (∑ k : Fin dg, bilin U (eg k) x • eg k) 0 w := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [bilin_symm U hcft hx (heg_mem k).1]
      rw [this, ← heg_expC x hx]
    have hpair2 : ∀ x ∈ A.wtSpace 1, ∀ y ∈ A.wtSpace 1,
        ∑ k : Fin dg, bilin U x (eg k) • A.mode y 0 (A.mode (eg k) 0 w) =
          A.mode y 0 (A.mode x 0 w) := by
      intro x hx y _
      rw [← hpair x hx, map_sum]
      exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm
    have hcw0 : casimir w = ∑ k : Fin dg, A.mode (eg k) 0 (A.mode (eg k) 0 w) := by
      simp only [casimir, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hcw0]
    simp_rw [hparseval]
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hpair2 (eh i) (hhR_le (heh_mem i)).1 (eh i) (hhR_le (heh_mem i)).1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαΦ := Finset.mem_of_mem_filter α hα
      have hαR := (hΦ_mem α hαΦ).1
      rw [Finset.sum_comm]
      have hinner_sum : ∀ s : Fin (dα α),
          ∑ k : Fin dg, (bilin U (-U.phi (bα α s)) (eg k) • A.mode (bα α s) 0 (A.mode (eg k) 0 w) +
            bilin U (bα α s) (eg k) • A.mode (-U.phi (bα α s)) 0 (A.mode (eg k) 0 w)) =
          A.mode α 0 w + (2 : ℂ) • A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 w) := by
        intro s
        have he := (hbα_mem α s).1
        have hf := (hwt_phi hαR (hbα_mem α s)).1
        rw [Finset.sum_add_distrib, hpair2 _ hf _ he, hpair2 _ he _ hf]
        have hc := wt1_mode_zero_comm_mode A (a := bα α s) (u := -U.phi (bα α s)) (w := w) 0
        have hef : A.mode (bα α s) 0 (-U.phi (bα α s)) = α := by
          rw [hroot_ef hαΦ (hbα_mem α s), hbα_onb α s s, if_pos rfl,
            div_self (by exact_mod_cast (normVac_pos U).ne'), one_smul]
        rw [hef] at hc
        rw [sub_eq_iff_eq_add.mp hc]; module
      simp_rw [hinner_sum]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        Finset.smul_sum]
  have hκ_cas : ∀ a ∈ A.wtSpace 1, casimir a = (κ : ℂ) • a := fun a ha => by
    simpa only [casimir, LinearMap.sum_apply, LinearMap.comp_apply] using hκ_wt1 a ha
  have hcas_I' : ∀ v ∈ I, casimir v = ((2 * κ + 4 : ℝ) : ℂ) • v := fun v hv => by
    simpa only [casimir, LinearMap.sum_apply, LinearMap.comp_apply] using hcas_I v hv
  clear_value casimir
  clear heg_mem heg_expC
  -- Evaluate `casimir` on any vector `w ∈ wtSp W μ`!
  have hcas_cartan : ∀ {W : Submodule ℂ V} {μ : V}, μ ∈ hR → ∀ {w : V}, w ∈ wtSp W μ →
      (∑ i : Fin rk, A.mode (eh i) 0 (A.mode (eh i) 0 w)) +
        (∑ α ∈ Φp, (dα α : ℂ) • A.mode α 0 w) =
      ((bR μ μ + bR μ twoRho : ℝ) : ℂ) • w := by
    intro W μ hμ w hw
    have h1s : (∑ i : Fin rk, A.mode (eh i) 0 (A.mode (eh i) 0 w)) = (bR μ μ : ℂ) • w := by
      have : ∀ i, A.mode (eh i) 0 (A.mode (eh i) 0 w) = ((bR μ (eh i) ^ 2 : ℝ) : ℂ) • w := fun i => by
        rw [hw.2 _ (heh_mem i), map_smul, hw.2 _ (heh_mem i), smul_smul]; push_cast; ring_nf
      simp_rw [this, ← Finset.sum_smul]
      congr 1
      have hnorm : bR μ μ = ∑ i : Fin rk, bR μ (eh i) ^ 2 := by
        have hlin : ∀ s : Finset (Fin rk), bR μ (∑ i ∈ s, bR (eh i) μ • eh i) =
            ∑ i ∈ s, bR (eh i) μ * bR μ (eh i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [bR, bilin_zero_right U]
          | insert i s hi ihs => rw [Finset.sum_insert hi, hbR_add, hbR_smul, ihs, Finset.sum_insert hi]
        have hmu2 : bR μ μ = bR μ (∑ i : Fin rk, bR (eh i) μ • eh i) :=
          congr_arg (bR μ) (heh_exp' μ hμ)
        rw [hmu2, hlin]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hbR_sym_g _ (hhR_le (heh_mem i)) μ (hhR_le hμ), sq]
      rw [hnorm]; push_cast; rfl
    have h2s : (∑ α ∈ Φp, (dα α : ℂ) • A.mode α 0 w) = (bR μ twoRho : ℂ) • w := by
      have : ∀ α ∈ Φp, (dα α : ℂ) • A.mode α 0 w = (((dα α : ℝ) * bR μ α : ℝ) : ℂ) • w :=
        fun α hα => by
          rw [hw.2 α (hΦ_mem α (Finset.mem_of_mem_filter α hα)).1, smul_smul]; push_cast; rfl
      rw [Finset.sum_congr rfl this, ← Finset.sum_smul]
      congr 1
      have hlin : ∀ s : Finset V, bR μ (∑ α ∈ s, (dα α : ℝ) • α) =
          ∑ α ∈ s, (dα α : ℝ) * bR μ α := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [bR, bilin_zero_right U]
        | insert a s ha ihs => rw [Finset.sum_insert ha, hbR_add, hbR_smul, ihs, Finset.sum_insert ha]
      simp only [twoRho, hlin]; push_cast; rfl
    rw [h1s, h2s, ← add_smul]; push_cast; rfl
  -- Root Casimir inequality: for every `β ∈ Φ`, `bR β β + bR β twoRho ≤ κ`, and `=` implies `[g_α, g_β] = 0` for all `α ∈ Φ⁺`!
  have hroot_cas : ∀ β ∈ Φ, bR β β + bR β twoRho ≤ κ ∧
      (bR β β + bR β twoRho = κ → ∀ x ∈ wtSp (A.wtSpace 1) β, x ≠ 0 →
        ∃ x₀ ∈ wtSp (A.wtSpace 1) β, x₀ ≠ 0 ∧
          ∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α, A.mode e 0 x₀ = 0) := by
    intro β hβ
    obtain ⟨hβR, _, hβne⟩ := hΦ_mem β hβ
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hβne with ⟨x, hx, hx0⟩
    have hxx_pos := U_self_re_pos U hx0
    have heq := congr_arg (fun t => (U.inner x t).re) (hcas_cw x)
    have hlhs : (U.inner x (casimir x)).re = κ * (U.inner x x).re := by
      rw [hκ_cas x hx.1, U.smul_right, U_self_eq_re U x]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsplit : (∑ i : Fin rk, A.mode (eh i) 0 (A.mode (eh i) 0 x)) +
        (∑ α ∈ Φp, ((dα α : ℂ) • A.mode α 0 x +
          (2 : ℂ) • ∑ s : Fin (dα α), A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 x))) =
        ((bR β β + bR β twoRho : ℝ) : ℂ) • x +
        (2 : ℂ) • ∑ α ∈ Φp, ∑ s : Fin (dα α),
          A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 x) := by
      rw [Finset.sum_add_distrib, ← add_assoc, hcas_cartan hβR hx, Finset.smul_sum]
    change (U.inner x (casimir x)).re = _ at heq
    rw [hlhs, hsplit, U.add_right, U.smul_right, U.smul_right] at heq
    have hpos_term : ∀ α ∈ Φp, ∀ s : Fin (dα α),
        U.inner x (A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 x)) =
          U.inner (A.mode (bα α s) 0 x) (A.mode (bα α s) 0 x) := by
      intro α hα s
      have hαR := (hΦ_mem α (Finset.mem_of_mem_filter α hα)).1
      have hf := (hwt_phi hαR (hbα_mem α s)).1
      rw [wt1_adj U hcft hf 0, map_neg, U.phi_inv, neg_zero, LinearMap.map_neg A.mode,
        Pi.neg_apply, LinearMap.neg_apply, U_neg_left U, neg_neg]
    set rem : ℝ := ∑ α ∈ Φp, ∑ s : Fin (dα α),
      (U.inner (A.mode (bα α s) 0 x) (A.mode (bα α s) 0 x)).re
    have hrem_eq : U.inner x (∑ α ∈ Φp, ∑ s : Fin (dα α),
        A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 x)) = (rem : ℂ) := by
      rw [U_sum_right U, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [U_sum_right U, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hpos_term α hα s, ← U_self_eq_re U]
    rw [hrem_eq, U_self_eq_re U x] at heq
    have hre_eq : κ * (U.inner x x).re = (bR β β + bR β twoRho) * (U.inner x x).re + 2 * rem := by
      have : (((bR β β + bR β twoRho : ℝ) : ℂ) * ((U.inner x x).re : ℂ) +
          (2 : ℂ) * (rem : ℂ)).re =
          (bR β β + bR β twoRho) * (U.inner x x).re + 2 * rem := by
        have h' : ((bR β β + bR β twoRho : ℝ) : ℂ) * ((U.inner x x).re : ℂ) + (2 : ℂ) * (rem : ℂ) =
            (((bR β β + bR β twoRho) * (U.inner x x).re + 2 * rem : ℝ) : ℂ) := by push_cast; ring
        rw [h', Complex.ofReal_re]
      rw [← this, ← Complex.add_re]; exact heq
    have hrem_nn : 0 ≤ rem := Finset.sum_nonneg fun α _ =>
      Finset.sum_nonneg fun s _ => U.self_nonneg _
    have hle_cas : bR β β + bR β twoRho ≤ κ := by
      have : (bR β β + bR β twoRho) * (U.inner x x).re ≤ κ * (U.inner x x).re := by
        clear_value rem; linarith
      exact le_of_mul_le_mul_right this hxx_pos
    refine ⟨hle_cas, fun hceq _ _ _ => ?_⟩
    have hrem0 : rem = 0 := by rw [hceq] at hre_eq; clear_value rem; linarith
    have hall0 : ∀ α ∈ Φp, ∀ s : Fin (dα α), A.mode (bα α s) 0 x = 0 := by
      intro α hα s
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun t _ => U.self_nonneg (A.mode (bα a t) 0 x)).mp hrem0 α hα
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        U.self_nonneg (A.mode (bα α t) 0 x)).mp hs0 s (Finset.mem_univ s)
      exact U.self_eq_zero _ (by rw [U_self_eq_re, ht0, Complex.ofReal_zero])
    refine ⟨x, hx, hx0, fun α hα e he => ?_⟩
    rw [hbα_exp α e he]
    simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, hall0 α hα]
  have hcas_I_hw : ∀ {μ v : V}, μ ∈ hR → v ∈ wtSp I μ → v ≠ 0 →
      (∀ α ∈ Φp, ∀ e ∈ wtSp (A.wtSpace 1) α, A.mode e 0 v = 0) →
      2 * κ + 4 = bR μ μ + bR μ twoRho := by
    intro μ v hμ hv hv0 hkill
    have hc := hcas_cw v
    rw [hcas_I' v hv.1] at hc
    have hkill_sum : ∀ α ∈ Φp,
        (2 : ℂ) • ∑ s : Fin (dα α), A.mode (-U.phi (bα α s)) 0 (A.mode (bα α s) 0 v) = 0 :=
      fun α hα => by
        rw [Finset.sum_eq_zero fun s _ => by rw [hkill α hα _ (hbα_mem α s), map_zero], smul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_eq_zero hkill_sum, add_zero, hcas_cartan hμ hv] at hc
    exact_mod_cast (smul_left_injective ℂ hv0) hc
  classical
  exact highest_root_weight_contra U h1 hIsim hhom bR hbR_add hbR_smul
    (fun x₁ x₂ y => by simp [bR, bilin_add_left])
    (fun x y => by simp [bR, bilin_neg_left U])
    (fun x y => by simp [bR, bilin_neg_right U])
    (fun y => by simp [bR, bilin_zero_left U])
    gHerm hR hhR_le hbR_sym_g hbR_pos eh heh_mem wtSp
    (fun _ _ _ h => h.1) (fun _ _ _ hw h hh => hw.2 h hh)
    hwtSp_orth hwt_decomp wtsG Φp hwtsG hexpG (fun _ h => (hhR_le h).1) (fun _ _ _ hw heq => ⟨hw, heq⟩) hmem_wtsG hwt0_span
    hΦ_mem hΦ_nonempty (fun α hα => Finset.mem_of_mem_filter α hα) hΦ_tri
    hwt_bracket hwt_act h₀ twoRho htwoRho_mem hreg
    (fun α hα => (Finset.mem_filter.mp hα).2)
    κ hκ_pos hcas_I_hw hroot_norm_le (fun α hα {_ _} hμ hv hv0 => by linarith [hI_level_bound α hα hμ hv hv0]) hroot_cas

/-! ### Master contradiction assembling all `(r, s, t)` and `dim V₁` cases -/

theorem not_conspiratorial (hcft : IsCFTType A)
    {r s t : ℕ} {m : ℤ} (hm : (r : ℤ) + (s : ℤ) - m - 1 = (t : ℤ))
    (hf_ne : ∃ u ∈ A.wtSpace (r : ℤ), ∃ v ∈ A.wtSpace (s : ℤ), A.mode u m v ≠ 0)
    (hr_sim : IsSimpleGSubmodule A (A.wtSpace (r : ℤ)))
    (hs_sim : IsSimpleGSubmodule A (A.wtSpace (s : ℤ)))
    {ι : Type} {M : ι → Submodule ℂ V} (i₀ : ι)
    (hmf : IsMultiplicityFreeDecomp A (A.wtSpace (t : ℤ)) M)
    (hhom : HasOneDimGInvMaps A (A.wtSpace (r : ℤ)) (A.wtSpace (s : ℤ)) (M i₀))
    (hvan : ∀ u ∈ A.wtSpace (r : ℤ), ∀ v ∈ A.wtSpace (s : ℤ),
      A.mode u m v ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j) : False := by
  have : Module.Finite ℂ (A.wtSpace 1) := A.wtSpace_finite 1
  have : Module.Finite ℂ (A.wtSpace (t : ℤ)) := A.wtSpace_finite (t : ℤ)
  rcases hf_ne with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  have huv_mem : A.mode u₀ m v₀ ∈ A.wtSpace (t : ℤ) := by
    have h := A.mode_mem (r : ℤ) (s : ℤ) m u₀ hu₀ v₀ hv₀; rwa [hm] at h
  -- Helper: when `Vₜ` itself is simple, `M i₀ = Vₜ` and `f ≠ 0` contradicts `hvan`
  have hkill_simple_vt : IsSimpleGSubmodule A (A.wtSpace (t : ℤ)) → False := by
    intro hts
    have hMi := ((hts.2.2 (M i₀) (hmf.1 i₀).1 (hmf.1 i₀).2.2.1).resolve_left (hmf.1 i₀).2.1)
    exact huv₀ (mem_rest_disjoint hmf.2.2.1 i₀ (hMi.symm ▸ huv_mem) (hvan u₀ hu₀ v₀ hv₀))
  -- Helper: when `Vᵣ` and `Vₛ` are fixed by `𝔤`, `im f` and `M i₀` contain nonzero `𝔤`-fixed vectors
  have hkill_trivial_rs :
      (∀ a ∈ A.wtSpace 1, ∀ u ∈ A.wtSpace (r : ℤ), A.mode a 0 u = 0) →
      (∀ a ∈ A.wtSpace 1, ∀ v ∈ A.wtSpace (s : ℤ), A.mode a 0 v = 0) → False := by
    intro hrf hsf
    obtain ⟨β₀, hβ₀_ne, hβ₀_g, _⟩ := hhom
    have hex : ∃ (x : A.wtSpace (r : ℤ)) (y : A.wtSpace (s : ℤ)), (β₀ x y).1 ≠ 0 := by
      by_contra hall; push Not at hall; apply hβ₀_ne; ext x y; exact hall x y
    rcases hex with ⟨x, y, hxy0⟩
    have hxy_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 (β₀ x y).1 = 0 := by
      intro a ha
      have h1' := hrf a ha x.1 x.2
      have h2' := hsf a ha y.1 y.2
      rw [← hβ₀_g a ha x (by simp [h1']) y (by simp [h2'])]
      have hx0 : (⟨A.mode a 0 x.1, by simp [h1']⟩ : A.wtSpace (r : ℤ)) = 0 := Subtype.ext h1'
      have hy0 : (⟨A.mode a 0 y.1, by simp [h2']⟩ : A.wtSpace (s : ℤ)) = 0 := Subtype.ext h2'
      simp [hx0, hy0]
    have huv_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 (A.mode u₀ m v₀) = 0 := by
      intro a ha
      have hc := wt1_mode_zero_comm_mode A (a := a) (u := u₀) (w := v₀) m
      rw [sub_eq_iff_eq_add.mp hc, hrf a ha u₀ hu₀, hsf a ha v₀ hv₀]; simp
    obtain ⟨c, hc⟩ := mf_fixed_collinear U hcft hmf ((hmf.1 i₀).1 (β₀ x y).2) huv_mem
      hxy0 hxy_fix huv_fix
    have hin : A.mode u₀ m v₀ ∈ M i₀ := hc ▸ (M i₀).smul_mem c (β₀ x y).2
    exact huv₀ (mem_rest_disjoint hmf.2.2.1 i₀ hin (hvan u₀ hu₀ v₀ hv₀))
  have hvac_fix : ∀ a ∈ A.wtSpace 1, ∀ w ∈ A.wtSpace 0, A.mode a 0 w = 0 := by
    intro a _ w hw; rcases cft_zero_span A hcft hw with ⟨c, rfl⟩
    rw [map_smul, A.creation_nonneg a 0 le_rfl, smul_zero]
  -- Split on `finrank ℂ (V₁)` being `0`, `1`, or `≥ 2`
  rcases Nat.lt_trichotomy (Module.finrank ℂ (A.wtSpace 1)) 1 with hd0 | hd1 | hd2
  · -- `V₁ = ⊥`
    have hbot : A.wtSpace 1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact hkill_trivial_rs
      (fun a ha u _ => by rw [hbot, Submodule.mem_bot] at ha; simp [ha])
      (fun a ha v _ => by rw [hbot, Submodule.mem_bot] at ha; simp [ha])
  · -- `finrank V₁ = 1`: `V₁` is 1-dim abelian
    have hne1 : A.wtSpace 1 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd1; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne1 with ⟨a₀, ha₀, ha₀0⟩
    have hspan1 : A.wtSpace 1 = Submodule.span ℂ {a₀} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr ha₀)
        (by rw [finrank_span_singleton ha₀0, hd1])).symm
    have haa : A.mode a₀ 0 a₀ = 0 := by
      have := wt1_skew U hcft ha₀ ha₀; rw [sub_self] at this
      have hmem : A.mode a₀ 0 a₀ ∈ A.wtSpace 1 := by simpa using A.mode_mem 1 1 0 a₀ ha₀ a₀ ha₀
      exact vir_neg_one_inj U hcft (by omega) hmem this.symm
    have hwt1_fix : ∀ a ∈ A.wtSpace 1, ∀ b ∈ A.wtSpace 1, A.mode a 0 b = 0 := by
      intro a ha b hb
      rw [hspan1, Submodule.mem_span_singleton] at ha hb
      rcases ha with ⟨ca, rfl⟩; rcases hb with ⟨cb, rfl⟩
      simp [map_smul, haa]
    -- Show `k < 2` for any `k` with `V_k` simple
    have hk_lt2 : ∀ k : ℕ, IsSimpleGSubmodule A (A.wtSpace (k : ℤ)) → k < 2 := by
      intro k hk; by_contra hge; have hk2 : 2 ≤ k := by omega
      -- Pick a `(-phi)`-fixed nonzero element `h ∈ V₁`
      have hex_h : ∃ h ∈ A.wtSpace 1, h ≠ 0 ∧ U.phi h = -h := by
        by_cases h1' : a₀ - U.phi a₀ ≠ 0
        · refine ⟨a₀ - U.phi a₀, Submodule.sub_mem _ ha₀ (U_phi_wtSpace U ha₀), h1', ?_⟩
          rw [map_sub, U.phi_inv]; abel
        · push Not at h1'
          have heq : U.phi a₀ = a₀ := (sub_eq_zero.mp h1').symm
          refine ⟨Complex.I • a₀, Submodule.smul_mem _ _ ha₀,
            smul_ne_zero Complex.I_ne_zero ha₀0, ?_⟩
          rw [map_smulₛₗ, heq]; simp
      rcases hex_h with ⟨h, hh, hh0, hph⟩
      set x₁ := A.mode h (-1) h
      set x₂ := A.vir (-1) h
      have hx₁_mem : x₁ ∈ A.wtSpace 2 := by simpa using A.mode_mem 1 1 (-1) h hh h hh
      have hx₂_mem : x₂ ∈ A.wtSpace 2 := by simpa using vir_mem A (-1) hh
      have hx₂_ne : x₂ ≠ 0 := fun h0 => hh0 (vir_neg_one_inj U hcft (by omega) hh h0)
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0
        have hn : U.inner x₁ x₁ = 0 := by rw [h0, U_zero_right]
        rw [wt1_adj U hcft hh (-1), hph, neg_neg, map_neg, Pi.neg_apply, LinearMap.neg_apply, U_neg_left,
          neg_neg] at hn
        have hc := wt1_comm U hcft hh hh 1 (-1) h
        have h1h : A.mode h 1 h = bilin U h h • A.vac := mode_one_wt1 U hcft hh hh
        simp only [add_neg_cancel, ↓reduceIte, hwt1_fix h hh h hh, map_zero, Pi.zero_apply, LinearMap.zero_apply,
          zero_add, Int.cast_one, one_mul, h1h, map_smul, A.creation_neg_one] at hc
        have hres : A.mode h 1 (A.mode h (-1) h) = ((2 : ℂ) * bilin U h h) • h := by
          rw [sub_eq_iff_eq_add.mp hc, ← add_smul]; congr 1; ring
        rw [hres, U_smul_left U, bilin_eq_inner U hcft hh h, hph, U_neg_left U, neg_neg,
          U_self_eq_re U h] at hn
        simp only [map_mul, map_ofNat, map_div₀, Complex.conj_ofReal] at hn
        have hhh : U.inner h h ≠ 0 := fun hz => hh0 (U.self_eq_zero h hz)
        have hnv : (normVac U : ℂ) ≠ 0 := by exact_mod_cast (normVac_pos U).ne'
        rw [← U_self_eq_re U h] at hn
        have : (2 : ℂ) * (U.inner h h / (normVac U : ℂ)) * U.inner h h ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hhh hnv)) hhh
        exact this hn
      have horth12 : U.inner x₂ x₁ = 0 := by
        change U.inner (A.vir (-1) h) (A.mode h (-1) h) = 0
        rw [vir_neg_one_apply, U.conj_symm, wt1_adj U hcft hh (-2), hph, neg_neg,
          LinearMap.map_neg A.mode, Pi.neg_apply, LinearMap.neg_apply, U_neg_left U, neg_neg]
        have hc := wt1_comm U hcft hh hh 2 (-1) h
        have h2h : A.mode h 2 h = 0 :=
          cft_neg_zero A hcft (n := 1 + 1 - 2 - 1) (by omega) (A.mode_mem 1 1 2 h hh h hh)
        have hne : (2 : ℤ) + -1 ≠ 0 := by omega
        simp only [h2h, map_zero, sub_zero, hne, ↓reduceIte, add_zero,
          hwt1_fix h hh h hh, Pi.zero_apply, LinearMap.zero_apply] at hc
        rw [hc, U_zero_left U, map_zero]
      set d := k - 2
      set y₁ := (A.vir (-1) ^ d) x₁
      set y₂ := (A.vir (-1) ^ d) x₂
      have hy₁_mem : y₁ ∈ A.wtSpace (k : ℤ) := by
        have := vir_neg_one_pow_mem d hx₁_mem; convert this using 2; omega
      have hy₂_mem : y₂ ∈ A.wtSpace (k : ℤ) := by
        have := vir_neg_one_pow_mem d hx₂_mem; convert this using 2; omega
      have hy₁_ne : y₁ ≠ 0 := fun h0 => hx₁_ne (vir_neg_one_pow_inj U hcft (by omega) d hx₁_mem h0)
      have hy₁_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 y₁ = 0 := by
        intro a ha
        rw [← wt1_vir_pow_comm U hcft ha (-1) d x₁]
        have hc := wt1_mode_zero_comm_mode A (a := a) (u := h) (w := h) (-1)
        have h0 : A.mode a 0 x₁ = 0 := by
          rw [sub_eq_iff_eq_add.mp hc, hwt1_fix a ha h hh]; simp
        rw [h0, map_zero]
      have hsp := span_singleton_simple hy₁_ne hy₁_fix
      have heq := (hk.2.2 _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₁_mem) hsp.2.1).resolve_left hsp.1
      rcases Submodule.mem_span_singleton.mp (heq.symm ▸ hy₂_mem) with ⟨c, hc⟩
      have hlin : (A.vir (-1) ^ d) (x₂ - c • x₁) = 0 := by
        rw [map_sub, map_smul]; change y₂ - c • y₁ = 0; rw [hc, sub_self]
      have hsub := sub_eq_zero.mp (vir_neg_one_pow_inj U hcft (by omega) d
        (Submodule.sub_mem _ hx₂_mem (Submodule.smul_mem _ _ hx₁_mem)) hlin)
      have := horth12; rw [hsub, U_smul_left] at this
      have hc0 : c = 0 := by
        have := (mul_eq_zero.mp this).resolve_right fun hz => hx₁_ne (U.self_eq_zero _ hz)
        simpa using congr_arg conj this
      rw [hc0, zero_smul] at hsub; exact hx₂_ne hsub
    have hr1 : r = 0 ∨ r = 1 := by have := hk_lt2 r hr_sim; omega
    have hs1 : s = 0 ∨ s = 1 := by have := hk_lt2 s hs_sim; omega
    exact hkill_trivial_rs (by rcases hr1 with rfl | rfl <;> [exact hvac_fix; exact hwt1_fix])
      (by rcases hs1 with rfl | rfl <;> [exact hvac_fix; exact hwt1_fix])
  · -- `2 ≤ finrank V₁`
    have hdim2 : 2 ≤ Module.finrank ℂ (A.wtSpace 1) := hd2
    have hne1 : A.wtSpace 1 ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim2; omega
    have hk_lt2 : ∀ k : ℕ, IsSimpleGSubmodule A (A.wtSpace (k : ℤ)) → k < 2 := by
      intro k hk; by_contra hge; have hk2 : 2 ≤ k := by omega
      have : Module.Finite ℂ (A.wtSpace (k : ℤ)) := A.wtSpace_finite (k : ℤ)
      set w := A.vir (-(k : ℤ)) A.vac
      have hw_mem : w ∈ A.wtSpace (k : ℤ) := by simpa using vir_mem A (-(k : ℤ)) A.vac_mem
      have hw_ne : w ≠ 0 := vir_neg_r_vac_ne_zero U hcft hne1 hk2
      have hw_fix : ∀ a ∈ A.wtSpace 1, A.mode a 0 w = 0 := fun a ha => by
        rw [← wt1_vir_comm U hcft ha (-(k : ℤ)), A.creation_nonneg a 0 le_rfl, map_zero]
      have hsp := span_singleton_simple hw_ne hw_fix
      have heq := (hk.2.2 _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem) hsp.2.1).resolve_left hsp.1
      have hrk1 : Module.finrank ℂ (A.wtSpace (k : ℤ)) = 1 := by
        rw [← heq, finrank_span_singleton hw_ne]
      let emb : A.wtSpace 1 →ₗ[ℂ] A.wtSpace (k : ℤ) := {
        toFun := fun a => ⟨(A.vir (-1) ^ (k - 1)) a.1, by
          have := vir_neg_one_pow_mem (k - 1) a.2; convert this using 2; omega⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.1) }
      have hinj : Function.Injective emb := fun a b h => Subtype.ext <| sub_eq_zero.mp <|
        vir_neg_one_pow_inj U hcft (by omega) (k - 1) (Submodule.sub_mem _ a.2 b.2)
          (by rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val h)
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    have hr01 : r = 0 ∨ r = 1 := by have := hk_lt2 r hr_sim; omega
    have hs01 : s = 0 ∨ s = 1 := by have := hk_lt2 s hs_sim; omega
    rcases hr01 with rfl | rfl
    · rcases hs01 with rfl | rfl
      · exact hkill_trivial_rs hvac_fix hvac_fix
      · -- `r = 0, s = 1`: `u₀ ∈ V₀ = ℂ·vac`, `mode u₀ m v₀ ≠ 0` forces `m = -1`, `t = 1`
        rcases cft_zero_span A hcft hu₀ with ⟨c, rfl⟩
        have hm1 : m = -1 := by
          by_contra hne
          apply huv₀; simp [map_smul, A.vacuum_mode, hne]
        have ht1 : t = 1 := by omega
        subst ht1; exact hkill_simple_vt hs_sim
    · rcases hs01 with rfl | rfl
      · -- `r = 1, s = 0`: `v₀ ∈ V₀ = ℂ·vac`, `mode u₀ m vac ≠ 0` forces `m ≤ -1`, `t ≥ 1`
        rcases cft_zero_span A hcft hv₀ with ⟨c, rfl⟩
        have hm_neg : m ≤ -1 := by
          by_contra hgt
          apply huv₀; rw [map_smul, A.creation_nonneg u₀ m (by omega), smul_zero]
        have ht1 : 1 ≤ t := by omega
        have hm_eq : m = -1 - ((t - 1 : ℕ) : ℤ) := by omega
        obtain ⟨hS_sim, hS_iso⟩ := map_vir_pow_simple U hcft (by omega) hr_sim (t - 1)
        have hS_le : Submodule.map (A.vir (-1) ^ (t - 1)) (A.wtSpace 1) ≤ A.wtSpace (t : ℤ) := by
          rintro _ ⟨a, ha, rfl⟩
          have := vir_neg_one_pow_mem (t - 1) ha; convert this using 2; omega
        -- `M i₀ ≃_𝔤 V₁` via `a ↦ β₀ a vac`
        obtain ⟨β₀, hβ₀_ne, hβ₀_g, _⟩ := hhom
        let φ : A.wtSpace 1 →ₗ[ℂ] M i₀ :=
          β₀.flip ⟨A.vac, A.vac_mem⟩
        have hφ_ne : φ ≠ 0 := by
          intro h0; apply hβ₀_ne; ext a w
          rcases cft_zero_span A hcft w.2 with ⟨d, hd⟩
          have hw : w = d • ⟨A.vac, A.vac_mem⟩ := Subtype.ext hd
          rw [hw, map_smul]; change (d • φ a).1 = 0; simp [h0]
        have hφ_g : IsGLinear A φ := by
          intro a ha u hu
          have hv0 : A.mode a 0 A.vac = 0 := A.creation_nonneg a 0 le_rfl
          have := hβ₀_g a ha u hu ⟨A.vac, A.vac_mem⟩ (by simp [hv0])
          have hz : (⟨A.mode a 0 A.vac, by simp [hv0]⟩ : A.wtSpace 0) = 0 := Subtype.ext hv0
          rw [hz, map_zero, Submodule.coe_zero, add_zero] at this
          exact this
        have hiso_i0 : AreGIso A (A.wtSpace 1) (M i₀) :=
          areGIso_of_nonzero_hom hr_sim (hmf.1 i₀).2 hφ_g hφ_ne
        have hiso_S : AreGIso A (Submodule.map (A.vir (-1) ^ (t - 1)) (A.wtSpace 1)) (M i₀) :=
          areGIso_trans hr_sim.2.1 (areGIso_symm hr_sim.2.1 hS_sim.2.1 hS_iso) hiso_i0
        obtain ⟨j, hj⟩ := mf_simple_eq_unique U hcft hmf hS_le hS_sim
        have hji0 : j = i₀ := by
          by_contra hne; exact hmf.2.2.2 j i₀ hne (hj ▸ hiso_S)
        rw [hji0] at hj
        have hu₀_ne : u₀ ≠ 0 := fun h0 => huv₀ (by simp [h0])
        have hw_ne : (A.vir (-1) ^ (t - 1)) u₀ ≠ 0 :=
          fun h0 => hu₀_ne (vir_neg_one_pow_inj U hcft (by omega) (t - 1) hu₀ h0)
        have hw_rest : (A.vir (-1) ^ (t - 1)) u₀ ∈ ⨆ j ∈ ({i₀}ᶜ : Set ι), M j := by
          have hv := hvan u₀ hu₀ A.vac A.vac_mem
          rw [hm_eq, mode_neg_one_sub_vac] at hv
          have hfac : ((t - 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          simpa [smul_smul, hfac] using Submodule.smul_mem _ ((t - 1).factorial : ℂ) hv
        exact hw_ne (mem_rest_disjoint hmf.2.2.1 i₀ (hj ▸ ⟨u₀, hu₀, rfl⟩) hw_rest)
      · -- `r = 1, s = 1`!
        match t with
        | 0 =>
          have h0_sim : IsSimpleGSubmodule A (A.wtSpace 0) := by
            rw [hcft.2]
            exact span_singleton_simple A.vac_ne_zero fun a _ => A.creation_nonneg a 0 le_rfl
          exact hkill_simple_vt h0_sim
        | 1 => exact hkill_simple_vt hr_sim
        | 2 =>
          have hm1 : m = -1 := by omega
          subst hm1
          exact no_conspiracy_112 U hcft hr_sim hdim2 i₀ hmf hhom hvan
        | t' + 3 =>
          exact not_mf_wt_ge_three U hcft hr_sim (by omega) hmf

end Unitary
end VOA
end MO335090Proof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335090.main) := by
  rintro ⟨V, hadd, hmod, A, hcft, _, hunit, _, r, s, t, m, hm, hf, hr, hs, ι, M, i₀, hmf, hhom,
    _, hvan⟩
  exact @MO335090Proof.not_conspiratorial V hadd hmod A
    (MO335090Proof.UnitaryData.ofIsUnitary A hunit) hcft r s t m hm hf hr hs ι M i₀ hmf hhom hvan
