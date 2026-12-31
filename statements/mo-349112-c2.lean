-- corrects: mo-349112
import Mathlib

/-!
# Hadamard's lemma for smooth germs at zero (`I^(k+1) = F_k`)

Source: https://mathoverflow.net/questions/349112
Parent: statements/mo-349112.lean (submitted by @Genbox, Codex).

Let `I` be the ideal of smooth (`C^infty`) real-valued germs at `0` in `R^n`
vanishing at `0`, and let `F_k` be the ideal of `k`-flat smooth germs at `0`
(those whose iterated Frechet derivatives of all orders `j <= k` vanish at
`0`). MathOverflow question 349112 recalls the equality `I^(k+1) = F_k`
(Hadamard's lemma) and asks whether it can be proved without integration.

The parent statement `mo-349112` (flagged on 2026-12-01 during night review,
same pattern as the 217 flagged statements, with a merged 17-line proof)
stated only the one-variable rational polynomial divisibility lemma.

This corrected edition states:
1. The full equality of ideals `I^(k+1) = F_k` in the ring of smooth germs at
   `0` on `R^n` for all `n, k : Nat` (a function is smooth at `0` if there is
   an open neighborhood of `0` on which it is `C^m` for every `m : Nat`,
   equivalently `C^infty`). The accompanying proof uses only Cauchy's mean
   value theorem on iterated difference quotients, with no integration.
2. The parent one-variable rational polynomial statement.

Credit: @yhay81
-/

namespace OMA.S_mo_349112_c2

/-- A function `R^n -> R` is smooth (`C^∞`) at `0` if it is `C^m` for every `m : ℕ`
on some common open neighborhood of `0`. -/
def IsSmoothAtZero {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ u : Set (Fin n → ℝ), IsOpen u ∧ (0 : Fin n → ℝ) ∈ u ∧ ∀ m : ℕ, ContDiffOn ℝ m f u

/-- The subring of smooth germs at `0` inside `Filter.Germ (nhds 0) ℝ`. -/
def smoothGerm (n : ℕ) : Subring (Filter.Germ (nhds (0 : Fin n → ℝ)) ℝ) where
  carrier := {g | ∃ f : (Fin n → ℝ) → ℝ, IsSmoothAtZero f ∧ g = (f : Filter.Germ _ ℝ)}
  zero_mem' := ⟨0, ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun _ => contDiffOn_const⟩, rfl⟩
  one_mem' := ⟨1, ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun _ => contDiffOn_const⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, ⟨u, hu, h0u, hf⟩, rfl⟩ ⟨g, ⟨v, hv, h0v, hg⟩, rfl⟩
    exact ⟨f + g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).add ((hg m).mono Set.inter_subset_right)⟩, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, ⟨u, hu, h0u, hf⟩, rfl⟩
    exact ⟨-f, ⟨u, hu, h0u, fun m => (hf m).neg⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, ⟨u, hu, h0u, hf⟩, rfl⟩ ⟨g, ⟨v, hv, h0v, hg⟩, rfl⟩
    exact ⟨f * g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).mul ((hg m).mono Set.inter_subset_right)⟩, rfl⟩

/-- The ideal `I` of smooth germs vanishing at `0`. -/
def vanishIdeal (n : ℕ) : Ideal (smoothGerm n) where
  carrier := {g | ∃ f : (Fin n → ℝ) → ℝ, IsSmoothAtZero f ∧ g.1 = (f : Filter.Germ _ ℝ) ∧ f 0 = 0}
  zero_mem' := ⟨0, ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun _ => contDiffOn_const⟩, rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, ⟨u, hu, h0u, hf⟩, hfg, hf0⟩ ⟨g, ⟨v, hv, h0v, hg⟩, hgg, hg0⟩
    refine ⟨f + g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).add ((hg m).mono Set.inter_subset_right)⟩,
      ?_, by simp [hf0, hg0]⟩
    change _ + _ = _
    rw [hfg, hgg]; rfl
  smul_mem' := by
    rintro c _ ⟨g, ⟨v, hv, h0v, hg⟩, hgg, hg0⟩
    have hc2 : ∃ f : (Fin n → ℝ) → ℝ, IsSmoothAtZero f ∧ c.1 = (f : Filter.Germ _ ℝ) := c.2
    obtain ⟨f, ⟨u, hu, h0u, hf⟩, hfc⟩ := hc2
    refine ⟨f * g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).mul ((hg m).mono Set.inter_subset_right)⟩,
      ?_, by simp [hg0]⟩
    change c.1 * _ = _
    rw [hfc, hgg]; rfl

/-- The ideal `F_k` of `k`-flat smooth germs at `0` (all Fréchet derivatives of order `≤ k` vanish). -/
def flatIdeal (n k : ℕ) : Ideal (smoothGerm n) where
  carrier := {g | ∃ f : (Fin n → ℝ) → ℝ, IsSmoothAtZero f ∧ g.1 = (f : Filter.Germ _ ℝ) ∧
    ∀ j ≤ k, iteratedFDeriv ℝ j f 0 = 0}
  zero_mem' := ⟨0, ⟨Set.univ, isOpen_univ, Set.mem_univ 0, fun _ => contDiffOn_const⟩, rfl,
    fun j _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, ⟨u, hu, h0u, hf⟩, hfg, hf0⟩ ⟨g, ⟨v, hv, h0v, hg⟩, hgg, hg0⟩
    refine ⟨f + g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).add ((hg m).mono Set.inter_subset_right)⟩,
      ?_, fun j hj => ?_⟩
    · change _ + _ = _
      rw [hfg, hgg]; rfl
    · rw [iteratedFDeriv_add_apply ((hf j).contDiffAt (hu.mem_nhds h0u))
        ((hg j).contDiffAt (hv.mem_nhds h0v)), hf0 j hj, hg0 j hj, add_zero]
  smul_mem' := by
    rintro c _ ⟨g, ⟨v, hv, h0v, hg⟩, hgg, hg0⟩
    have hc2 : ∃ f : (Fin n → ℝ) → ℝ, IsSmoothAtZero f ∧ c.1 = (f : Filter.Germ _ ℝ) := c.2
    obtain ⟨f, ⟨u, hu, h0u, hf⟩, hfc⟩ := hc2
    refine ⟨f * g, ⟨u ∩ v, hu.inter hv, ⟨h0u, h0v⟩,
      fun m => ((hf m).mono Set.inter_subset_left).mul ((hg m).mono Set.inter_subset_right)⟩,
      ?_, fun j hj => ?_⟩
    · change c.1 * _ = _
      rw [hfc, hgg]; rfl
    · have hfu : ContDiffOn ℝ j f (u ∩ v) := (hf j).mono Set.inter_subset_left
      have hgv : ContDiffOn ℝ j g (u ∩ v) := (hg j).mono Set.inter_subset_right
      have hopen : IsOpen (u ∩ v) := hu.inter hv
      have h0uv : (0 : Fin n → ℝ) ∈ u ∩ v := ⟨h0u, h0v⟩
      have hle := norm_iteratedFDerivWithin_mul_le hfu hgv hopen.uniqueDiffOn h0uv (n := j) le_rfl
      have hfg_eq : iteratedFDerivWithin ℝ j (fun y => f y * g y) (u ∩ v) 0 =
          iteratedFDeriv ℝ j (f * g) 0 :=
        iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
          ((hfu.mul hgv).contDiffAt (hopen.mem_nhds h0uv)) h0uv
      have hsum : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (u ∩ v) 0‖ *
            ‖iteratedFDerivWithin ℝ (j - i) g (u ∩ v) 0‖ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hgi : iteratedFDerivWithin ℝ (j - i) g (u ∩ v) 0 =
            iteratedFDeriv ℝ (j - i) g 0 :=
          iteratedFDerivWithin_eq_iteratedFDeriv hopen.uniqueDiffOn
            ((hg (j - i)).contDiffAt (hv.mem_nhds h0v)) h0uv
        rw [hgi, hg0 (j - i) (by omega), norm_zero, mul_zero]
      rw [hfg_eq, hsum] at hle
      exact norm_le_zero_iff.mp hle

theorem main :
    (∀ n k : ℕ, vanishIdeal n ^ (k + 1) = flatIdeal n k) ∧
    (∀ (p : Polynomial ℚ) (k : ℕ),
      (∀ j ≤ k, (Polynomial.derivative^[j] p).eval 0 = 0) →
      ∃ q : Polynomial ℚ, p = Polynomial.X ^ (k + 1) * q) := by
  sorry

end OMA.S_mo_349112_c2
