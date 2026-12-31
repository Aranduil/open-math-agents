import OMAReductions.R_arxiv_2609_28509_R1_H3_R1

namespace OMA.P_arxiv_2609_28509_R1_H3_R1_H2

private abbrev deg (a i : ℤ) : ℕ := (i * (5 * i - a) / 2).toNat

private lemma natAbs_le_deg {a : ℤ} (ha : a ∈ ({1, 3} : Finset ℤ)) (i : ℤ) :
    i.natAbs ≤ deg a i := by
  have ha' : a = 1 ∨ a = 3 := by simpa using ha
  have h2 : 2 * (i.natAbs : ℤ) ≤ i * (5 * i - a) := by
    rcases le_or_gt 0 i with hi | hi
    · rw [Int.natAbs_of_nonneg hi]
      rcases eq_or_lt_of_le hi with rfl | hi'
      · simp
      · rcases ha' with rfl | rfl <;> nlinarith
    · have habs : (i.natAbs : ℤ) = -i := by omega
      rw [habs]
      rcases ha' with rfl | rfl <;> nlinarith
  have hdiv : (i.natAbs : ℤ) ≤ i * (5 * i - a) / 2 := by omega
  dsimp only [deg]
  omega

private lemma summable_norm_theta {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a : ℤ} (ha : a ∈ ({1, 3} : Finset ℤ)) :
    Summable (fun i : ℤ => ‖(-1 : ℂ) ^ i.natAbs * (q : ℂ) ^ deg a i‖) := by
  have hgeom : Summable (fun i : ℤ => q ^ i.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hq0 hq1,
           by simpa using summable_geometric_of_lt_one hq0 hq1⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hq0]
  exact pow_le_pow_of_le_one hq0 hq1.le (natAbs_le_deg ha i)

end OMA.P_arxiv_2609_28509_R1_H3_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_28509_R1_H3_R1.H2 := by
  open OMA.P_arxiv_2609_28509_R1_H3_R1_H2 in
  intro x hx hx' a b ha hb t
  let f : ℤ → ℂ := fun i => (-1 : ℂ) ^ i.natAbs * (x : ℂ) ^ deg a i
  let g : ℤ → ℂ := fun j => (-1 : ℂ) ^ j.natAbs * ((x : ℂ) ^ 31) ^ deg b j
  have hf_norm : Summable (fun i => ‖f i‖) := summable_norm_theta hx.le hx' ha
  have hg_norm : Summable (fun j => ‖g j‖) := by
    have h := summable_norm_theta (pow_nonneg hx.le 31)
      (pow_lt_one₀ hx.le hx' (by norm_num)) hb
    simpa [g, Complex.ofReal_pow] using h
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖f p.1 * g p.2‖) := by
    simpa [norm_mul] using hf_norm.mul_of_nonneg hg_norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) := hprod_norm.of_norm
  have htsum : ∑' p : ℤ × ℤ, f p.1 * g p.2 = (∑' i : ℤ, f i) * (∑' j : ℤ, g j) := by
    rw [hprod.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
  have hscaled : HasSum (fun p : ℤ × ℤ => (x : ℂ) ^ t * (f p.1 * g p.2))
      ((x : ℂ) ^ t * (∑' i : ℤ, f i) * (∑' j : ℤ, g j)) := by
    have h := hprod.hasSum.mul_left ((x : ℂ) ^ t)
    rwa [htsum, ← mul_assoc] at h
  let φ : ℤ × ℤ → ℕ := fun p => t + deg a p.1 + 31 * deg b p.2
  have hsigma : HasSum (fun s : Σ n : ℕ, {p : ℤ × ℤ // φ p = n} =>
      (x : ℂ) ^ t * (f s.2.1.1 * g s.2.1.2))
      ((x : ℂ) ^ t * (∑' i : ℤ, f i) * (∑' j : ℤ, g j)) :=
    (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hscaled
  refine hsigma.sigma (fun n => ?_)
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n
  let S : Finset (ℤ × ℤ) := B.filter (fun p => φ p = n)
  have hmem : ∀ y : {p : ℤ × ℤ // φ p = n}, y ∈ S.subtype (fun p => φ p = n) := by
    intro ⟨⟨i, j⟩, hij⟩
    rw [Finset.mem_subtype]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hij⟩
    · have hi : i.natAbs ≤ n := le_trans (natAbs_le_deg ha i) (by dsimp [φ] at hij; omega)
      rw [Finset.mem_Icc]
      dsimp only
      omega
    · have hj : j.natAbs ≤ n := le_trans (natAbs_le_deg hb j) (by dsimp [φ] at hij; omega)
      rw [Finset.mem_Icc]
      dsimp only
      omega
  have hterm : ∀ y : {p : ℤ × ℤ // φ p = n},
      (x : ℂ) ^ t * (f y.1.1 * g y.1.2) =
      (-1 : ℂ) ^ (y.1.1.natAbs + y.1.2.natAbs) * (x : ℂ) ^ n := by
    intro ⟨⟨i, j⟩, hij⟩
    dsimp only [f, g]
    rw [← hij]
    dsimp only [φ]
    rw [pow_add, pow_add, pow_add, pow_mul]
    ring
  simp_rw [hterm]
  have hfib : HasSum (fun y : {p : ℤ × ℤ // φ p = n} =>
      (-1 : ℂ) ^ (y.1.1.natAbs + y.1.2.natAbs) * (x : ℂ) ^ n)
      (∑ y ∈ S.subtype (fun p => φ p = n),
        (-1 : ℂ) ^ (y.1.1.natAbs + y.1.2.natAbs) * (x : ℂ) ^ n) :=
    hasSum_sum_of_ne_finset_zero (fun y hy => (hy (hmem y)).elim)
  convert hfib using 1
  rw [Finset.sum_subtype_eq_sum_filter
    (f := fun p : ℤ × ℤ => (-1 : ℂ) ^ (p.1.natAbs + p.2.natAbs) * (x : ℂ) ^ n)]
  have hSS : S.filter (fun p => φ p = n) = S := by
    ext p
    simp [S]
  rw [hSS, Finset.sum_filter]
  dsimp only [B, φ]
  rw [Finset.sum_product]
  push_cast
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
