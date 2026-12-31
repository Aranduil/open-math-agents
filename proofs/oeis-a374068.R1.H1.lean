import OMAReductions.R_oeis_a374068_R1
import Mathlib

namespace PrimeToeplitz
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev D (β : Type*) := ↥(derangements β)
noncomputable local instance : Fintype (D α) := Fintype.ofFinite _

private abbrev fiber (i j : α) := {p : D α // p.val i = j}

private noncomputable def fiberEquiv (i j k : α) (hj : j ≠ i) (hk : k ≠ i) :
    fiber i j ≃ fiber i k := by
  classical
  let s := Equiv.swap j k
  have hfix : s i = i := Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm
  have hfix' : s.symm i = i := by simpa [s] using hfix
  refine (s.derangementsCongr.subtypeEquiv ?_)
  intro p
  change p.val i = j ↔ s (p.val (s.symm i)) = k
  rw [hfix', ← show s j = k from Equiv.swap_apply_left _ _]
  exact s.injective.eq_iff.symm

private theorem count_edges (i j : α) (hj : j ≠ i) :
    Fintype.card (fiber i j) * (univ.erase i).card = Fintype.card (D α) := by
  classical
  let f : D α → α := fun p => p.val i
  have hm (p : D α) (_ : p ∈ (univ : Finset (D α))) : f p ∈ univ.erase i :=
    mem_erase.mpr ⟨p.property i, mem_univ _⟩
  have card_eq (k : α) (hk : k ∈ univ.erase i) :
      (univ.filter (fun p : D α => f p = k)).card = Fintype.card (fiber i j) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (fiberEquiv i k j (mem_erase.mp hk).1 hj)
  have h := Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.erase i) hm (fun _ => 1 : D α → ℕ)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h
  rw [sum_congr rfl card_eq, sum_const, smul_eq_mul, mul_comm] at h
  exact h

theorem product_identity (A : Matrix α α ℕ) (n : ℕ) (hn : Fintype.card α = n+1) :
    (∏ p : D α, ∏ i, A (p.val i) i) ^ n =
      (∏ i, ∏ j ∈ univ.erase i, A j i) ^ Fintype.card (D α) := by
  classical
  rw [Finset.prod_comm, ← Finset.prod_pow, ← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  let f : D α → α := fun p => p.val i
  have hm (p : D α) (_ : p ∈ (univ : Finset (D α))) : f p ∈ univ.erase i :=
    mem_erase.mpr ⟨p.property i, mem_univ _⟩
  have h := Finset.prod_fiberwise_of_maps_to' (s := univ) (t := univ.erase i) hm (fun j => A j i)
  change (∏ p : D α, A (f p) i) ^ n = _
  rw [← h, ← Finset.prod_pow, ← Finset.prod_pow]
  refine prod_congr rfl fun j hj => ?_
  simp only [prod_const, ← pow_mul]
  congr 1
  have c := count_edges i j (mem_erase.mp hj).1
  simpa [fiber, f, Fintype.card_subtype, Finset.card_erase_of_mem, hn] using c

theorem integer_amgm {β : Type*} [Fintype β] (f : β → ℕ) (hK : 0 < Fintype.card β) :
    Fintype.card β ^ Fintype.card β * (∏ i, f i) ≤ (∑ i, f i) ^ Fintype.card β := by
  let K := Fintype.card β
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have h := Real.geom_mean_le_arith_mean (univ : Finset β) (fun _ => (1:ℝ))
    (fun i => (f i : ℝ)) (by simp) (by simpa [K] using hk) (fun _ _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  change (∏ i, (f i : ℝ)) ^ ((K:ℝ)⁻¹) ≤ (∑ i, (f i : ℝ)) / K at h
  have hprod : 0 ≤ ∏ i, (f i : ℝ) := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) h K
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod, inv_mul_cancel₀ hk.ne', Real.rpow_one,
    div_pow, le_div_iff₀ (pow_pos hk _), mul_comm] at hpow
  exact_mod_cast hpow

private theorem derangement_sum_le (A : Matrix α α ℕ) :
    (∑ p : D α, ∏ i, A (p.val i) i) ≤ A.permanent := by
  classical
  let e : D α ↪ Equiv.Perm α := Function.Embedding.subtype _
  calc
    _ = ∑ p ∈ (univ : Finset (D α)).map e, ∏ i, A (p i) i := by simp [e]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem certificate (A : Matrix α α ℕ) (n : ℕ)
    (hn : Fintype.card α = n+1) (hnpos : 0 < n) :
    Nat.card (derangements α) ^ n * (∏ i, ∏ j ∈ univ.erase i, A j i) ≤ A.permanent ^ n := by
  classical
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (D α) ^ n * _ ≤ _
  by_cases hK : Fintype.card (D α) = 0
  · simp [hK, zero_pow hnpos.ne']
  have h := integer_amgm (fun p : D α => ∏ i, A (p.val i) i) (Nat.pos_of_ne_zero hK)
  have h' := (Nat.pow_le_pow_left h n).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (derangement_sum_le A) _) n)
  rw [mul_pow, product_identity A n hn] at h'
  apply (Nat.pow_le_pow_iff_left hK).mp
  rw [mul_pow]
  simpa only [← pow_mul, Nat.mul_comm n (Fintype.card (D α))] using h'

end PrimeToeplitz

theorem OMA.solution : OMA.R_oeis_a374068_R1.H1 := by
  intro n σ hn
  exact PrimeToeplitz.certificate (OMA.S_oeis_a374068.toeplitz n σ) n (by simp) hn
