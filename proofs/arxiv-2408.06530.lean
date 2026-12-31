import OMAStatements.S_arxiv_2408_06530
import Mathlib

open Pointwise

lemma oma_monomial {R : Type} [CommRing R] {h : ℕ} (g : Fin h → R) :
    ∀ (n : ℕ) (x : R), x ∈ (Set.range g) ^ n →
      ∃ a : Fin h → ℕ, ∑ k, a k = n ∧ x = ∏ k, g k ^ a k := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨fun _ => 0, by simp, by simp [hx]⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨y, hy, z, ⟨j, rfl⟩, rfl⟩ := hx
    obtain ⟨a, ha, rfl⟩ := ih y hy
    refine ⟨fun k => a k + (if k = j then 1 else 0), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ha]
      simp
    · have h1 : ∏ k, g k ^ (if k = j then 1 else 0) = g j := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      simp only [pow_add, Finset.prod_mul_distrib, h1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ I q
  have hq : 0 < q := pow_pos hp.pos e
  constructor
  · have hI : I ^ (ℓ * q + h * (q - 1) + 1)
        = Ideal.span ((Set.range g) ^ (ℓ * q + h * (q - 1) + 1)) := by
      exact Submodule.span_pow _ _
    rw [hI, Ideal.span_le]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := oma_monomial g _ x hx
    have hsplit : ∑ k, a k = q * (∑ k, a k / q) + ∑ k, a k % q := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => (Nat.div_add_mod (a k) q).symm)
    have hr : ∑ k, a k % q ≤ h * (q - 1) := by
      have h2 : ∑ k, a k % q ≤ ∑ _k : Fin h, (q - 1) := by
        apply Finset.sum_le_sum
        intro k _
        have := Nat.mod_lt (a k) hq
        omega
      simpa using h2
    have hb : ℓ + 1 ≤ ∑ k, a k / q := by
      by_contra hc
      have h3 : ∑ k, a k / q ≤ ℓ := by omega
      have h4 : q * (∑ k, a k / q) ≤ q * ℓ := Nat.mul_le_mul_left q h3
      have h5 : q * ℓ = ℓ * q := Nat.mul_comm _ _
      omega
    have hx' : ∏ k, g k ^ a k
        = (∏ k, g k ^ (a k / q)) ^ q * ∏ k, g k ^ (a k % q) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [← pow_mul, ← pow_add, Nat.mul_comm (a k / q) q, Nat.div_add_mod]
    have hmem : ∏ k, g k ^ (a k / q) ∈ I ^ (ℓ + 1) := by
      apply Ideal.pow_le_pow_right hb
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod (fun k _ =>
        Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self k)) _)
    rw [SetLike.mem_coe, hx']
    apply Ideal.mul_mem_right
    exact Ideal.subset_span ⟨_, hmem, rfl⟩
  · unfold OMA.S_arxiv_2408_06530.frobeniusPower
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, pow_mul]
    exact Ideal.pow_mem_pow hx q
