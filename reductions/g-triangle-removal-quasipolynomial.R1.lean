import OMAStatements.S_g_triangle_removal_quasipolynomial

-- Reduction g-triangle-removal-quasipolynomial.R1 of A quasipolynomial bound for triangle removal
-- Credit: @thatoneguy006
-- Source: https://vaclavrozhon.github.io/TCS500/ (TCS-1029, card 102)
-- Statement by @sbkoth. Thanks to @tygyh for the note on the epsilon range.

namespace OMA.R_g_triangle_removal_quasipolynomial_R1

open OMA.S_g_triangle_removal_quasipolynomial

/-- Extract the union of an edge-disjoint packing of triangles. One can take
a maximal packing, since deleting its edges destroys all triangles of G. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    ∀ G : SimpleGraph (Fin n), FarFromTriangleFree G ε →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧
      ∃ P : Finset (Finset (Sym2 (Fin n))),
        (P : Set (Finset (Sym2 (Fin n)))).Pairwise Disjoint ∧
        (∀ t ∈ P, ∃ u v w : Fin n, u < v ∧ v < w ∧
          t = {s(u, v), s(v, w), s(u, w)}) ∧
        H.edgeSet = (⋃ t ∈ P, (t : Set (Sym2 (Fin n)))) ∧
        ε / 3 * (n : ℝ) ^ 2 ≤ (P.card : ℝ)

/-- Supersaturation just for graphs whose edges partition into triangles.
The count includes all triangles, including those crossing the partition. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ < 1 / 6 →
    ∀ (H : SimpleGraph (Fin n)) (P : Finset (Finset (Sym2 (Fin n)))),
      (P : Set (Finset (Sym2 (Fin n)))).Pairwise Disjoint →
      (∀ t ∈ P, ∃ u v w : Fin n, u < v ∧ v < w ∧
        t = {s(u, v), s(v, w), s(u, w)}) →
      H.edgeSet = (⋃ t ∈ P, (t : Set (Sym2 (Fin n)))) →
      δ * (n : ℝ) ^ 2 ≤ (P.card : ℝ) →
      (n : ℝ) ^ 3 * Real.exp (-C * (Real.log (1 / δ)) ^ 2) ≤ (triangleCount H : ℝ)

lemma count_mono {n : ℕ} {H G : SimpleGraph (Fin n)} (h : H ≤ G) :
    triangleCount H ≤ triangleCount G := by
  classical
  unfold triangleCount
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hu, h₁, h₂, huv, hvw, huw⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hu, h₁, h₂, h huv, h hvw, h huw⟩

private lemma log_budget {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 2) :
    (Real.log (1 / (ε / 3))) ^ 2 ≤ 9 * (Real.log (1 / ε)) ^ 2 := by
  have h : 2 ≤ 1 / ε := (le_div_iff₀ he).mpr (by linarith)
  have h₀ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h₁ : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by linarith)
  have h₂ : Real.log 3 ≤ 2 * Real.log (1 / ε) := by
    have hl := Real.log_le_log (show (0 : ℝ) < 3 by norm_num)
      (show 3 ≤ (1 / ε) ^ 2 by nlinarith)
    rw [Real.log_pow] at hl
    simpa using hl
  rw [show 1 / (ε / 3) = 3 * (1 / ε) by field_simp,
    Real.log_mul (by norm_num) (by positivity)]
  calc
    _ ≤ (3 * Real.log (1 / ε)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by ring

theorem main : H1 → H2 → type_of% @OMA.S_g_triangle_removal_quasipolynomial.main := by
  rintro extract ⟨C, hC, bound⟩
  refine ⟨9 * C, by positivity, ?_⟩
  intro n ε he he' G far
  obtain ⟨H, sub, P, disj, triangles, cover, size⟩ := extract n ε he he' G far
  have estimate := bound n (ε / 3) (by positivity) (by linarith)
    H P disj triangles cover size
  have mono : (triangleCount H : ℝ) ≤ (triangleCount G : ℝ) := by
    exact_mod_cast count_mono sub
  apply le_trans _ (estimate.trans mono)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have loss := mul_le_mul_of_nonneg_left (log_budget he he') hC.le
  linarith only [loss]

end OMA.R_g_triangle_removal_quasipolynomial_R1
