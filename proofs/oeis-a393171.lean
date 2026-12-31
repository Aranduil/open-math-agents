import OMAStatements.S_oeis_a393171
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A393171 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/29654 (@MBMMurad)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a393171.lean
-- Source: https://github.com/dvgyl/oeis-proofs/tree/55ad2bd4804b6bcefeeb6c21eb06eac8b09c45d8
-- Changes by @StarrySky123123: use Frobenius expansion in the full
-- series ring, then read both neighboring residues with a single
-- two-input lemma. The original notice follows.
/-
SPDX-License-Identifier: Apache-2.0

The parity lemmas are adapted from dvgyl/oeis-proofs, revision
55ad2bd4804b6bcefeeb6c21eb06eac8b09c45d8, licensed under Apache 2.0.
Original formalization: OpenAI ChatGPT for Dev D. Goyal.
Modified here to use an arbitrary quadratic series and the pinned Mathlib.
The fixed-point uniqueness and direct mod-eight verification are new code.
See the accompanying Apache-2.0-LICENSE.txt.
-/

namespace A393171Proof

open PowerSeries OMA.S_oeis_a393171

lemma fixed_unique {R : Type*} [CommRing R]
    (C H F G : PowerSeries R)
    (hC : constantCoeff C = 0)
    (hF0 : constantCoeff F = 0) (hG0 : constantCoeff G = 0)
    (hF : F = H + (F.subst C) ^ 2)
    (hG : G = H + (G.subst C) ^ 2) : F = G := by
  have hc : HasSubst C := HasSubst.of_constantCoeff_zero hC
  have hx : (X : PowerSeries R) ∣ C := X_dvd_iff.mpr hC
  have hf : constantCoeff (F.subst C) = 0 :=
    constantCoeff_subst_eq_zero hC F hF0
  have hg : constantCoeff (G.subst C) = 0 :=
    constantCoeff_subst_eq_zero hC G hG0
  have hd : F - G = (F.subst C - G.subst C) * (F.subst C + G.subst C) := by grind
  have hn : ∀ n : ℕ, (X : PowerSeries R) ^ n ∣ F - G := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : (X : PowerSeries R) ^ n ∣ F.subst C - G.subst C := by
        obtain ⟨Q, hQ⟩ := ih
        rw [← subst_sub hc, hQ, subst_mul hc, subst_pow hc, subst_X hc]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx n) _
      have hsum : (X : PowerSeries R) ∣ F.subst C + G.subst C := by
        apply X_dvd_iff.mpr
        grind
      rw [hd, pow_succ]
      exact mul_dvd_mul hsub hsum
  ext n
  have hzero := X_pow_dvd_iff.mp (hn (n + 1)) n (Nat.lt_succ_self n)
  simpa only [map_sub, sub_eq_zero] using hzero

theorem candidate_constant (P : PowerSeries (ZMod 8))
    (hP0 : constantCoeff P = 0) :
    constantCoeff (X + X ^ 2 + 4 * (P - X - X * P)) = 0 := by
  simp [hP0]

theorem candidate_fixed (P : PowerSeries (ZMod 8))
    (hP0 : constantCoeff P = 0) (hP : P = X + P ^ 2) :
    X + X ^ 2 + 4 * (P - X - X * P) =
      X + ((X + X ^ 2 + 4 * (P - X - X * P)).subst P) ^ 2 := by
  have hs : HasSubst P := HasSubst.of_constantCoeff_zero' hP0
  have h8 : (8 : PowerSeries (ZMod 8)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (PowerSeries.C (R := ZMod 8)) (by decide : (8 : ZMod 8) = 0)
  rw [← coe_substAlgHom hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, substAlgHom_X]
  let Q := (substAlgHom hs) P - P - P * (substAlgHom hs) P
  change X + X ^ 2 + 4 * (P - X - X * P) = X + (P + P ^ 2 + 4 * Q) ^ 2
  have he : (P + P ^ 2 + 4 * Q) ^ 2 = (P + P ^ 2) ^ 2 := by grind
  rw [he]
  linear_combination (P ^ 2 + 3 * P + 4 - X) * hP

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : PowerSeries (ZMod 2)} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

theorem no_adjacent_powers (n : ℕ) (hn : 2<n) :
    ¬((∃ k : ℕ, n=2^k) ∧ (∃ k : ℕ, n-1=2^k)) := by
  rintro ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  cases k with
  | zero => simp only [pow_zero] at hk; omega
  | succ k =>
    cases l with
    | zero => simp only [pow_zero] at hl; omega
    | succ l =>
      rw [pow_succ] at hk hl
      omega

theorem power_or_next (n : ℕ) (hn : 2<n) :
    ((∃ k : ℕ, n=2^k) ∨ (∃ k : ℕ, n-1=2^k)) ↔
      ∃ k : ℕ, 1≤k ∧ (n=2^k ∨ n=2^k+1) := by
  constructor
  · grind
  · grind

lemma catalan_zero : constantCoeff catalanGF = 0 := by
  simp [catalanGF]

lemma catalan_equation : catalanGF = X + catalanGF ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h
  dsimp only [catalanGF]
  grind

lemma mapped_equation (A : PowerSeries ℤ)
    (he : A = X + (A.subst catalanGF)^2) :
    PowerSeries.map (Int.castRingHom (ZMod 8)) A = X +
      ((PowerSeries.map (Int.castRingHom (ZMod 8)) A).subst
      (PowerSeries.map (Int.castRingHom (ZMod 8)) catalanGF))^2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8))) he
  have hs : PowerSeries.map (Int.castRingHom (ZMod 8)) (A.subst catalanGF) =
      (PowerSeries.map (Int.castRingHom (ZMod 8)) A).subst
        (PowerSeries.map (Int.castRingHom (ZMod 8)) catalanGF) :=
    PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' catalan_zero) A
  simpa only [map_add, map_pow, PowerSeries.map_X, hs] using h

lemma candidate_coeff (P : PowerSeries (ZMod 8)) (n : ℕ) (hn : 2 < n) :
    coeff n (X + X ^ 2 + 4 * (P - X - X * P)) =
      4 * (coeff n P - coeff (n - 1) P) := by
  have hfour (U : PowerSeries (ZMod 8)) : coeff n (4 * U) = 4 * coeff n U := by
    have he : (4 : PowerSeries (ZMod 8)) * U = U + U + U + U := by ring
    rw [he]
    simp only [map_add]
    ring
  have hx : coeff n (X * P) = coeff (n - 1) P := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using coeff_succ_X_mul (n - 1) P
  simp only [map_add, map_sub, hfour, coeff_X, coeff_X_pow,
    if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2), zero_add, sub_zero, hx]

private abbrev R := ZMod 8

private def π : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) _

-- The fourfold multiple remembers exactly one bit.
private theorem bit (x y : R) :
    let M := (π x = 1 ∨ π y = 1) ∧ ¬ (π x = 1 ∧ π y = 1)
    (4*(x-y)=4 ↔ M) ∧ (¬ M → 4*(x-y)=0) := by
  revert x y
  decide +kernel

theorem residue (A : PowerSeries ℤ) (h0 : constantCoeff A = 0)
    (he : A = X + (A.subst catalanGF)^2) (n : ℕ) (hn : 2 < n) :
    (((coeff n A : ℤ) : R) = 4 ↔ specialIndex n) ∧
    (¬ specialIndex n → ((coeff n A : ℤ) : R) = 0) := by
  let P := PowerSeries.map (Int.castRingHom R) catalanGF
  have z : constantCoeff P = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [P,catalanGF]
  have hp : P = X + P^2 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) catalan_equation
    simpa only [map_add,map_pow,PowerSeries.map_X] using h
  have eq := fixed_unique P X _ _ z (by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [coeff_map,coeff_zero_eq_constantCoeff,h0,map_zero])
    (candidate_constant P z) (mapped_equation A he) (candidate_fixed P z hp)
  have hc := congrArg (coeff n) eq
  rw [coeff_map,candidate_coeff _ _ hn] at hc
  let Q := PowerSeries.map π P
  have sq : Q^2=Q-X := by
    have w := congrArg (PowerSeries.map π) hp
    rw [map_add,PowerSeries.map_X,map_pow] at w
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans w.symm)
  have b := bit (coeff n P) (coeff (n-1) P)
  dsimp only at b
  have q (m : ℕ) : π (coeff m P) = coeff m Q := (coeff_map π m P).symm
  rw [q n,q (n-1),support sq n (by omega),support sq (n-1) (by omega),
    and_iff_left (no_adjacent_powers n hn),power_or_next n hn] at b
  change ((coeff n A : ℤ) : R) = 4 * (coeff n P - coeff (n-1) P) at hc
  rw [hc]
  exact b

end A393171Proof

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a393171.main := by
  intro A h0 he n hn
  obtain ⟨h,d⟩ := A393171Proof.residue A h0 he n hn
  exact ⟨(ZMod.intCast_eq_intCast_iff (coeff n A) 4 8).symm.trans (by simpa using h),
    fun s => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (d s)⟩
