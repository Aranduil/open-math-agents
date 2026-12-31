import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1

open Finset Matrix symmDiff

variable {n : ℕ}

private abbrev signVec (x : Fin n → Bool) (i : Fin n) : ℤ :=
  if x i then -1 else 1

private lemma signVec_neg (x : Fin n → Bool) : signVec (x ∆ ⊤) = -signVec x := by
  ext j
  cases h : x j <;> simp [signVec, h]

private lemma signVec_flip (x : Fin n → Bool) (j k : Fin n) :
    signVec (x ∆ (· == j)) k = (if k = j then -1 else 1) * signVec x k := by
  unfold signVec
  rw [Pi.symmDiff_apply, Bool.symmDiff_eq_xor]
  cases x k <;> by_cases h : k = j <;> simp [h]

private lemma prod_signVec_flip (x : Fin n → Bool) (j : Fin n) :
    ∏ k, signVec (x ∆ (· == j)) k = -∏ k, signVec x k := by
  simp only [signVec_flip, prod_mul_distrib]
  simp

private lemma prod_signVec_sq (x : Fin n → Bool) : (∏ j, signVec x j) * ∏ j, signVec x j = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => by unfold signVec; split <;> rfl

private lemma sum_halve (m : Fin n → Bool) (p : (Fin n → Bool) → Prop) [DecidablePred p]
    (h : ∀ x, p (x ∆ m) ↔ ¬p x) (F : (Fin n → Bool) → ℤ) :
    ∑ x, F x = ∑ x ∈ univ.filter p, (F x + F (x ∆ m)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ p]
  congr 1
  exact (sum_equiv ((symmDiff_left_involutive m).toPerm _) (by simp [h]) fun _ _ => rfl).symm

private lemma sum_signVec (f : Fin n → Fin n) :
    ∑ x, (∏ j, signVec x j) * ∏ i, signVec x (f i) =
      if Function.Bijective f then (2 : ℤ) ^ n else 0 := by
  split_ifs with hf
  · have h (x : Fin n → Bool) : (∏ j, signVec x j) * ∏ i, signVec x (f i) = 1 := by
      rw [hf.prod_comp (signVec x), prod_signVec_sq]
    simp [h]
  · obtain ⟨j, hj⟩ : ∃ j, ∀ i, f i ≠ j := by
      by_contra! h
      exact hf (Finite.surjective_iff_bijective.mp h)
    rw [sum_halve (· == j) (fun x => x j) (by simp [Bool.symmDiff_eq_xor])]
    exact sum_eq_zero fun x _ => by
      rw [prod_signVec_flip]
      simp [signVec_flip, hj]

private lemma glynn_full (B : Matrix (Fin n) (Fin n) ℤ) :
    ∑ x, (∏ j, signVec x j) * ∏ i, (B *ᵥ signVec x) i = (2 : ℤ) ^ n * B.permanent := by
  simp_rw [mulVec, dotProduct, Fintype.prod_sum, mul_sum, prod_mul_distrib,
    mul_left_comm (∏ j, signVec _ j)]
  rw [sum_comm, ← permanent_transpose, permanent]
  simp_rw [← mul_sum, sum_signVec]
  rw [mul_sum]
  symm
  exact Fintype.sum_of_injective _ Equiv.coe_fn_injective _ _
    (fun f hf => by rw [if_neg fun h => hf ⟨Equiv.ofBijective f h, rfl⟩, mul_zero])
    (fun σ => by simp [mul_comm])

private lemma sum_split (hn : Even n) (z : Fin n) (F : (Fin n → Bool) → ℤ)
    (hF : ∀ x, F (x ∆ ⊤) = F x) :
    ∑ x, F x = 2 * ∑ x ∈ univ.filter (fun x => signVec x z = 1 ∧ ∏ j, signVec x j = 1),
      (F x + F (x ∆ (· == z))) := by
  rw [sum_halve (· == z) (fun x => ∏ j, signVec x j = 1) (fun x => ?_), sum_filter,
    sum_halve ⊤ (fun x => signVec x z = 1) (fun x => ?_), ← filter_filter,
    sum_filter (fun x => ∏ j, signVec x j = 1), mul_sum]
  · refine sum_congr rfl fun x _ => ?_
    simp only [signVec_neg, Pi.neg_apply, prod_neg, card_univ, Fintype.card_fin, hn.neg_one_pow,
      one_mul, symmDiff_right_comm _ ⊤, hF]
    split <;> ring
  · cases h : x z <;> simp [h]
  · rw [prod_signVec_flip]
    rcases mul_self_eq_one_iff.mp (prod_signVec_sq x) with h | h <;> simp [h]

private lemma pair_sum (hn : Even n) (B : Matrix (Fin n) (Fin n) ℤ)
    (z : Fin n) (hcol : ∀ i, B i z = 1) :
    ∑ x, (∏ j, signVec x j) * ∏ i, (B *ᵥ signVec x) i =
      2 * ∑ x ∈ univ.filter (fun x => signVec x z = 1 ∧ ∏ j, signVec x j = 1),
        ((∏ i, (B *ᵥ signVec x) i) - ∏ i, ((B *ᵥ signVec x) i - 2)) := by
  rw [sum_split hn z _ fun x => ?_]
  · refine congrArg _ (sum_congr rfl fun x hx => ?_)
    obtain ⟨-, h, hp⟩ := mem_filter.mp hx
    have key : signVec (x ∆ (· == z)) = signVec x - Pi.single z 2 := by
      ext j
      by_cases hj : j = z <;> simp [signVec_flip, hj, h]
    rw [prod_signVec_flip, key, hp, mulVec_sub, mulVec_single]
    simp [hcol]
    rfl
  · rw [signVec_neg, mulVec_neg]
    simp [prod_neg, hn.neg_one_pow]

end OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1

theorem OMA.solution : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1.H1 := by
  intro n hn B z hcol
  refine ⟨?_, ?_⟩
  · have :=
      OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.sum_split hn z 1 fun _ => rfl
    simp [OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.signVec] at this ⊢
    omega
  · rw [← OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.glynn_full B]
    exact OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.pair_sum hn B z hcol
