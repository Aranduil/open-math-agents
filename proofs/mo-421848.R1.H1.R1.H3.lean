import OMAReductions.R_mo_421848_R1_H1_R1
import Mathlib

/-!
# Higher residue degrees

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
An ideal of nonprime norm at most X lies over a rational prime no
larger than sqrt X. Count the latter fibers with the ramified bound too.
-/
open IsDedekindDomain NumberField Finset Real
open OMA.R_mo_421848_R1 (bounded_lifts)
open scoped Classical

theorem OMA.solution : OMA.R_mo_421848_R1_H1_R1.H3 := by
  intro K _ _ X
  let A := fun p : ℕ => {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal = p}
  let V := fun p : ℕ => {w : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ w.asIdeal}
  let S := (Nat.sqrt X).primesLE
  have hv (p) (h : p ∈ S) : (V p).Finite ∧ (V p).ncard ≤ Module.finrank ℚ K :=
    bounded_lifts K p (Nat.prime_of_mem_primesLE h)
  have ua : (⋃ p ∈ X.primesLE, A p).Finite :=
    X.primesLE.finite_toSet.biUnion (fun p hp =>
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le
        (R := 𝓞 K) X).subset fun w h => by
          change Ideal.absNorm w.asIdeal = p at h
          exact h.le.trans (Nat.le_of_mem_primesLE hp))
  have uv : (⋃ p ∈ S, V p).Finite := S.finite_toSet.biUnion fun p hp => (hv p hp).1
  have cover : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ X} ⊆
      (⋃ p ∈ X.primesLE, A p) ∪ (⋃ p ∈ S, V p) := by
    intro v h
    change Ideal.absNorm v.asIdeal ≤ X at h
    obtain ⟨p,n,hn,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    by_cases c : n = 1
    · rw [c,pow_one] at he
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, Nat.mem_primesLE.mpr ⟨he ▸ h,hp⟩,he⟩)
    · have t : p^2 ≤ X := (Nat.pow_le_pow_right hp.pos
        (show 2 ≤ n by omega)).trans (he ▸ h)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,Nat.mem_primesLE.mpr
        ⟨Nat.le_sqrt.mpr (by simpa [sq] using t),hp⟩,hm⟩)
  have bd := (Set.ncard_le_ncard cover (ua.union uv)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (X.primesLE.set_ncard_biUnion_le A)
      ((S.set_ncard_biUnion_le V).trans (sum_le_sum fun p hp => (hv p hp).2))))
  rw [sum_const,smul_eq_mul] at bd
  have size : S.card ≤ Nat.sqrt X := by
    have sub : S ⊆ Ioc 0 (Nat.sqrt X) := fun _ h =>
      mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos,Nat.le_of_mem_primesLE h⟩
    simpa using card_le_card sub
  have edge : (S.card : ℝ) ≤ √(X+1) := by
    apply Real.le_sqrt_of_sq_le
    have sm : S.card ^ 2 ≤ X := by
      simpa [sq] using Nat.le_sqrt.mp size
    exact (show (S.card : ℝ)^2 ≤ (X : ℝ) by exact_mod_cast sm).trans
      (le_add_of_nonneg_right zero_le_one)
  refine (Nat.cast_le.mpr bd).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right edge (Nat.cast_nonneg _))
