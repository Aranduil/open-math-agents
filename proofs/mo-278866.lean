import OMAStatements.S_mo_278866

/-
For the analytic estimates below, selected proofs have been combined, shortened
and adapted to Lean 4.33.1, with synchronous proof bodies to bound memory use.
Source https://github.com/teorth/heegner-stark/tree/e140477cee7a84c2ae8400e4e46b985a8edc2ec9
The estimates follow Blomer, Green, Pascadi, Pratt, Silberman and Tao.
Lattice material copyright (c) 2025. All rights reserved.
Mertens material copyright (c) 2026 Terence Tao. All rights reserved.
Authors include Alastair Irving, Pietro Monticone, Robby Sneiderman,
Guiseppe Sorge, Terence Tao, Yan Yablonovskiy and Yi Yuan.
Source https://github.com/TauCetiProject/TauCeti/tree/0be4294580a29a23dc04f8d6dc5c80ba83a11ea5
Gram determinant material copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/
-- Module TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
section
open Module Submodule
open scoped InnerProductSpace ComplexOrder

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace OrthonormalBasis

def norm_det_eq (b c : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := id <| by
  rw [b.toBasis.det.eq_smul_basis_det c.toBasis, AlternatingMap.smul_apply, smul_eq_mul,
    norm_mul, c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]

private def norm_det_le_prod_norm_fin {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (v : Fin n → E) : ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := id <| by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have h : finrank 𝕜 E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  rw [b.norm_det_eq e, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  simpa [e.norm_eq_one i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (v i)

def norm_det_le_prod_norm (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := id <| by
  set σ := Fintype.equivFin ι
  have := norm_det_le_prod_norm_fin (b.reindex σ) (v ∘ σ.symm)
  rw [reindex_toBasis, Module.Basis.det_reindex] at this
  simpa [Function.comp_assoc, Equiv.prod_comp σ.symm fun i ↦ ‖v i‖] using this

def det_gram_eq_norm_det_sq (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    (Matrix.gram 𝕜 v).det = (‖b.toBasis.det v‖ : 𝕜) ^ 2 := by
  rw [Matrix.gram_eq_conjTranspose_mul b, Matrix.det_mul, Matrix.det_conjTranspose,
    RCLike.star_def, RCLike.conj_mul, Module.Basis.det_apply]
  have hM : b.toBasis.toMatrix v = Matrix.of fun i j ↦ b.repr (v j) i := id <| by
    ext; simp [Module.Basis.toMatrix_apply]
  rw [hM]
end OrthonormalBasis

namespace Matrix

def re_det_gram_nonneg (v : ι → E) : 0 ≤ RCLike.re (gram 𝕜 v).det :=
  RCLike.nonneg_iff.mp (posSemidef_gram 𝕜 v).det_nonneg |>.1

def det_gram_le_prod_norm_sq (v : ι → E) :
    (gram 𝕜 v).det ≤ ∏ i, (‖v i‖ : 𝕜) ^ 2 := by
  have hprod : ∏ i, (‖v i‖ : 𝕜) ^ 2 = ((∏ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by simp
  rw [hprod]
  by_cases hv : LinearIndependent 𝕜 v
  ·
    set W := span 𝕜 (Set.range v)
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    let w : ι → W := fun i ↦ ⟨v i, subset_span (Set.mem_range_self i)⟩
    have hgram : gram 𝕜 w = gram 𝕜 v := id <| by
      ext i j
      simp [w]
    let b : OrthonormalBasis ι 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex
      ((finCongr (finrank_span_eq_card hv)).trans (Fintype.equivFin ι).symm)
    rw [← hgram, b.det_gram_eq_norm_det_sq w, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal,
      Finset.prod_pow]
    gcongr
    simpa [w] using b.norm_det_le_prod_norm w
  · rw [← det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜), not_not] at hv
    rw [hv, RCLike.ofReal_nonneg]
    positivity

def re_det_gram_le_prod_norm_sq (v : ι → E) :
    RCLike.re (gram 𝕜 v).det ≤ ∏ i, ‖v i‖ ^ 2 := id <| by
  have h := RCLike.re_le_re (det_gram_le_prod_norm_sq (𝕜 := 𝕜) v)
  simpa only [← RCLike.ofReal_pow, ← RCLike.ofReal_prod, RCLike.ofReal_re] using h

end Matrix
end
-- Module LandauSiegel.Wronk
section
open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

def derivative_X_sub_C_pow (z : k) (m : ℕ) :
    Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ m) =
      Polynomial.C (m : k) * (Polynomial.X - Polynomial.C z) ^ (m - 1) := id <| by
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]

def pow_sub_dvd_iterate_derivative (z : k) :
    ∀ (l m : ℕ), l ≤ m → ∀ f : Polynomial k,
      (Polynomial.X - Polynomial.C z) ^ m ∣ f →
      (Polynomial.X - Polynomial.C z) ^ (m - l) ∣ (Polynomial.derivative^[l]) f := by
  intro l
  induction l with
  | zero =>
    intro m _ f hf
    simpa using hf
  | succ l ih =>
    intro m hm f hf
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) =
        (Polynomial.X - Polynomial.C z) ^ m' *
          (Polynomial.C ((m' + 1 : ℕ) : k) * g +
            (Polynomial.X - Polynomial.C z) * Polynomial.derivative g) := by
      rw [Polynomial.derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
      ring
    have hd : (Polynomial.X - Polynomial.C z) ^ m' ∣
        Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g) := id <| by
      rw [hder]
      exact dvd_mul_right _ _
    have key := ih m' (by omega)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (m' + 1) * g)) hd
    have hsub : m' + 1 - (l + 1) = m' - l := by omega
    rw [hsub, Function.iterate_succ_apply]
    exact key

noncomputable def wron {L : ℕ} (g : Fin L → Polynomial k) : Polynomial k :=
  (Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j)).det

def pow_sub_dvd_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k} {e : ℕ}
    (h : (Polynomial.X - Polynomial.C z) ^ e ∣ g J) :
    (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣ wron g := by
  classical
  rw [wron, Matrix.det_apply']
  simp only [Matrix.of_apply]
  refine Finset.dvd_sum (fun σ _ => ?_)
  set l0 := σ.symm J with hl0
  have hσ : σ l0 = J := by simp [hl0]
  by_cases hcase : l0.val ≤ e
  · have hfac : (Polynomial.X - Polynomial.C z) ^ (e - l0.val) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      pow_sub_dvd_iterate_derivative z l0.val e hcase (g J) h
    have hstep : e - (L - 1) ≤ e - l0.val :=
      Nat.sub_le_sub_left (by have := l0.isLt; omega) e
    have hφ : (Polynomial.X - Polynomial.C z) ^ (e - (L - 1)) ∣
        (Polynomial.derivative^[l0.val]) (g J) :=
      (pow_dvd_pow _ hstep).trans hfac
    have hsplit : ∏ i : Fin L, (Polynomial.derivative^[i.val]) (g (σ i))
        = (Polynomial.derivative^[l0.val]) (g J) *
          ∏ i ∈ Finset.univ.erase l0, (Polynomial.derivative^[i.val]) (g (σ i)) := id <| by
      rw [← Finset.prod_erase_mul Finset.univ
        (fun i => (Polynomial.derivative^[i.val]) (g (σ i))) (Finset.mem_univ l0)]
      simp only [hσ]
      ring
    rw [hsplit]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hφ _) _
  · simp only [not_le] at hcase
    have h0 : e - (L - 1) = 0 := by have := l0.isLt; omega
    simp [h0]

def le_rootMultiplicity_wron {L : ℕ} (g : Fin L → Polynomial k) (J : Fin L) {z : k}
    (hw : wron g ≠ 0) :
    Polynomial.rootMultiplicity z (g J) - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := id <| by
  refine (Polynomial.le_rootMultiplicity_iff hw).mpr ?_
  exact pow_sub_dvd_wron g J (Polynomial.pow_rootMultiplicity_dvd (g J) z)

def rootMultiplicity_C_mul (z : k) {a : k} (ha : a ≠ 0) (p : Polynomial k) :
    Polynomial.rootMultiplicity z (Polynomial.C a * p) = Polynomial.rootMultiplicity z p := id <| by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) hp),
      Polynomial.rootMultiplicity_C, zero_add]

def wron_update_smul {L : ℕ} (g : Fin L → Polynomial k) (j0 : Fin L) (c : Fin L → k)
    (f : Polynomial k) (hf : ∑ l, c l • g l = f) :
    wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g := by
  classical
  set M : Matrix (Fin L) (Fin L) (Polynomial k) :=
    Matrix.of fun (j l : Fin L) => (Polynomial.derivative^[l.val]) (g j) with hM
  have hrowf : (fun l : Fin L => (Polynomial.derivative^[l.val]) f)
      = ∑ l, Polynomial.C (c l) •
          (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)) := by
    funext k
    rw [Finset.sum_apply, ← hf, Polynomial.iterate_derivative_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul, Pi.smul_apply,
      smul_eq_mul]
  have hmat : wron (Function.update g j0 f)
      = (M.updateRow j0 (fun l : Fin L => (Polynomial.derivative^[l.val]) f)).det := by
    rw [wron]
    congr 1
    ext j l
    simp only [Matrix.of_apply, Matrix.updateRow_apply, hM]
    by_cases hj : j = j0
    · subst hj; simp
    · simp [Function.update, hj]
  have key : ∀ s : Finset (Fin L),
      (M.updateRow j0 (∑ l ∈ s, Polynomial.C (c l) •
        (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l)))).det
      = ∑ l ∈ s, Polynomial.C (c l) *
        (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))).det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,
        show (0 : Fin L → Polynomial k) = (0 : Polynomial k) • (fun _ => (1 : Polynomial k)) by
          simp,
        Matrix.det_updateRow_smul]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
        Finset.sum_insert ha, ih]
  have hself : M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g j0)) = M := by
    ext j l
    rw [Matrix.updateRow_apply]
    by_cases hj : j = j0
    · subst hj; simp [hM]
    · simp [hj, hM]
  rw [hmat, hrowf, key Finset.univ, Finset.sum_eq_single j0]
  · rw [hself]
    simp only [wron, hM]
  · intro l _ hl
    have h1 : (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) j0
        = (M.updateRow j0 (fun k : Fin L => (Polynomial.derivative^[k.val]) (g l))) l := id <| by
      rw [Matrix.updateRow_self, Matrix.updateRow_ne hl]
      rfl
    have h0 := Matrix.det_zero_of_row_eq (i := j0) (j := l) hl.symm h1
    rw [h0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j0) h

def le_rootMultiplicity_wron_of_mem {L : ℕ} (g : Fin L → Polynomial k) {z : k}
    (hg : wron g ≠ 0) {f : Polynomial k}
    (hfm : f ∈ Submodule.span k (Set.range g)) (hf0 : f ≠ 0) :
    Polynomial.rootMultiplicity z f - (L - 1) ≤ Polynomial.rootMultiplicity z (wron g) := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := k) (M := Polynomial k)
    (v := g)).mp hfm
  have hex : ∃ j0, c j0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hf0 (by rw [← hc]; simp [h])
  obtain ⟨j0, hj0⟩ := hex
  have hupd : wron (Function.update g j0 f) = Polynomial.C (c j0) * wron g :=
    wron_update_smul g j0 c f hc
  have hne : wron (Function.update g j0 f) ≠ 0 := id <| by
    rw [hupd]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hj0) hg
  have h1 : Polynomial.rootMultiplicity z (Function.update g j0 f j0) - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) :=
    le_rootMultiplicity_wron _ j0 hne
  rw [Function.update_self] at h1
  calc Polynomial.rootMultiplicity z f - (L - 1)
      ≤ Polynomial.rootMultiplicity z (wron (Function.update g j0 f)) := h1
    _ = Polynomial.rootMultiplicity z (Polynomial.C (c j0) * wron g) := by rw [hupd]
    _ = Polynomial.rootMultiplicity z (wron g) := rootMultiplicity_C_mul z hj0 _

def pos_part_sum_le {m r N d : ℕ} (hr : 1 ≤ r) (e μ : Fin m → ℕ)
    (hsum : (∑ i, μ i) ≤ N) (hpoint : ∀ i, e i - (r - 1) ≤ μ i)
    (hN : N + r * (r - 1) ≤ r * d) :
    (∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    omega
  have h1 : ∀ i : Fin m, max ((e i : ℤ) - (r : ℤ) + 1) 0 = ((e i - (r - 1) : ℕ) : ℤ) := by
    intro i
    by_cases h : r - 1 ≤ e i
    · have hx : ((e i - (r - 1) : ℕ) : ℤ) = (e i : ℤ) - (r : ℤ) + 1 := by
        rw [Nat.cast_sub h, hr1]; ring
      rw [hx, max_eq_left]
      have h2 : ((r - 1 : ℕ) : ℤ) ≤ (e i : ℤ) := by exact_mod_cast h
      omega
    · have hlt : e i < r - 1 := Nat.lt_of_not_le h
      have hc : e i - (r - 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
      rw [hc, Nat.cast_zero, max_eq_right]
      have h2 : (e i : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast hlt
      omega
  calc ∑ i, max ((e i : ℤ) - (r : ℤ) + 1) 0
      = ∑ i, ((e i - (r - 1) : ℕ) : ℤ) := by simp only [h1]
    _ ≤ ∑ i, ((μ i : ℕ) : ℤ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact_mod_cast hpoint i
    _ = ((∑ i, μ i : ℕ) : ℤ) := by push_cast; ring
    _ ≤ (N : ℤ) := by exact_mod_cast hsum
    _ ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
        have h2 : (N : ℤ) + ((r * (r - 1) : ℕ) : ℤ) ≤ ((r * d : ℕ) : ℤ) := by
          exact_mod_cast hN
        have h3 : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := id <| by
          push_cast [hr1]; ring
        rw [h3] at h2
        push_cast at h2 ⊢
        linarith

noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

def finite_polySpan {k : Type*} [Field k] {m : ℕ} (f : Fin m → Polynomial k) :
    Module.Finite k ↥(polySpan f) := by
  classical
  have h : (Submodule.span k (↑(Finset.univ.image f) : Set (Polynomial k))) = polySpan f := id <| by
    rw [polySpan]
    congr 1
    ext x
    simp
  exact h ▸ inferInstance

def sum_rootMultiplicity_le_natDegree {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (p : Polynomial k) {z : ι → k} (hz : Function.Injective z) :
    ∑ i, Polynomial.rootMultiplicity (z i) p ≤ p.natDegree := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Polynomial.rootMultiplicity_zero]
  have hcop : ∀ i j : ι, i ≠ j →
      IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
        ((Polynomial.X - Polynomial.C (z j)) ^ Polynomial.rootMultiplicity (z j) p) := by
    intro i j hij
    have hsub : z i - z j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hz h))
    have hunit : IsUnit (z i - z j) := by simpa [isUnit_iff_ne_zero] using hsub
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow_left.pow_right
  have key : ∀ s : Finset ι,
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) ∣ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hc : IsCoprime ((Polynomial.X - Polynomial.C (z a)) ^ Polynomial.rootMultiplicity (z a) p)
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p) :=
        IsCoprime.prod_right (fun i hi => hcop a i (fun h => ha (h ▸ hi)))
      exact hc.mul_dvd (Polynomial.pow_rootMultiplicity_dvd p (z a)) ih
  have hdeg : (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
        Polynomial.rootMultiplicity (z i) p).natDegree
      = ∑ i, Polynomial.rootMultiplicity (z i) p := id <| by
    rw [Polynomial.natDegree_prod (s := Finset.univ)
      (f := fun i => (Polynomial.X - Polynomial.C (z i)) ^ Polynomial.rootMultiplicity (z i) p)
      (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (z i)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C (z i)),
      Polynomial.natDegree_X_sub_C, mul_one]
  calc ∑ i, Polynomial.rootMultiplicity (z i) p
      = (∏ i, (Polynomial.X - Polynomial.C (z i)) ^
          Polynomial.rootMultiplicity (z i) p).natDegree := hdeg.symm
    _ ≤ p.natDegree := Polynomial.natDegree_le_of_dvd (key Finset.univ) hp

def lemma_5_4_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := by
  rcases Nat.eq_zero_or_pos (Module.finrank k (polySpan f)) with hr0 | hr
  · have hm0 : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        haveI := finite_polySpan f
        have hpos : 0 < Module.finrank k ↥(polySpan f) := id <| by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          exact ⟨⟨f ⟨0, h⟩, Submodule.subset_span ⟨⟨0, h⟩, rfl⟩⟩,
            fun hc => hf ⟨0, h⟩ (congrArg Subtype.val hc)⟩
        omega
    subst hm0
    simp [hr0]
  · exact pos_part_sum_le hr (fun i => Polynomial.rootMultiplicity (z i) (f i))
      (fun i => Polynomial.rootMultiplicity (z i) (wron g))
      (sum_rootMultiplicity_le_natDegree (wron g) hz) hpoint hdegW

def strong_arith {m d : ℕ} (r : ℤ) (e : Fin m → ℤ)
    (h : (∑ i, max (e i - r + 1) 0) ≤ r * ((d : ℤ) - r + 1)) :
    (∑ i, e i) ≤ r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by
  have h1 : ∀ i : Fin m, e i ≤ max (e i - r + 1) 0 + (r - 1) := by
    intro i
    have := le_max_left (e i - r + 1) 0
    linarith
  calc ∑ i, e i ≤ ∑ i, (max (e i - r + 1) 0 + (r - 1)) := Finset.sum_le_sum (fun i _ => h1 i)
    _ = (∑ i, max (e i - r + 1) 0) + (m : ℤ) * (r - 1) := id <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ r * ((d : ℤ) - r + 1) + (m : ℤ) * (r - 1) := by linarith
    _ = r * (d : ℤ) + (r - 1) * ((m : ℤ) - r) := by ring

def lemma_5_4_strong_of_wron {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hdegW : (wron g).natDegree +
        Module.finrank k (polySpan f) * (Module.finrank k (polySpan f) - 1) ≤
      Module.finrank k (polySpan f) * d)
    (hpoint : ∀ i : Fin m, Polynomial.rootMultiplicity (z i) (f i) -
        (Module.finrank k (polySpan f) - 1) ≤ Polynomial.rootMultiplicity (z i) (wron g)) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  strong_arith _ _ (lemma_5_4_of_wron f z hf hz g hdegW hpoint)

def lemma_5_4_of_spanning {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hg : wron g ≠ 0)
    (hdegW : (wron g).natDegree + Module.finrank k (polySpan f) *
      (Module.finrank k (polySpan f) - 1) ≤ Module.finrank k (polySpan f) * d) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_wron f z hf hz g hdegW
    (fun i => le_rootMultiplicity_wron_of_mem g hg (hspan i) (hf i))

def lemma_5_4_strong_of_spanning {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hg : wron g ≠ 0)
    (hdegW : (wron g).natDegree + Module.finrank k (polySpan f) *
      (Module.finrank k (polySpan f) - 1) ≤ Module.finrank k (polySpan f) * d) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_wron f z hf hz g hdegW
    (fun i => le_rootMultiplicity_wron_of_mem g hg (hspan i) (hf i))

end LS

open scoped BigOperators
open Finset

namespace Wronk

variable {k : Type*} [Field k]

noncomputable def wmat {r : ℕ} (g : Fin r → Polynomial k) :
    Matrix (Fin r) (Fin r) (Polynomial k) :=
  fun l j => (Polynomial.derivative^[l.val]) (g j)

noncomputable def wron {r : ℕ} (g : Fin r → Polynomial k) : Polynomial k :=
  (wmat g).det

@[simp] theorem wmat_apply {r : ℕ} (g : Fin r → Polynomial k) (l j : Fin r) :
    wmat g l j = (Polynomial.derivative^[l.val]) (g j) := rfl

def wron_eq_sum {r : ℕ} (g : Fin r → Polynomial k) :
    wron g = ∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤˣ) • ∏ i, (Polynomial.derivative^[(σ i).val]) (g i) := id <| by
  rw [wron, Matrix.det_apply]
  rfl

def derivative_X_sub_C_pow (z : k) (n : ℕ) :
    Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ n) =
      Polynomial.C (n : k) * (Polynomial.X - Polynomial.C z) ^ (n - 1) := id <| by
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]

def pow_sub_dvd_iterate_derivative (z : k) :
    ∀ (l n : ℕ), l ≤ n → ∀ f : Polynomial k,
      (Polynomial.X - Polynomial.C z) ^ n ∣ f →
      (Polynomial.X - Polynomial.C z) ^ (n - l) ∣ (Polynomial.derivative^[l]) f := by
  intro l
  induction l with
  | zero =>
    intro n _ f hf
    simpa using hf
  | succ l ih =>
    intro n hn f hf
    obtain ⟨q, rfl⟩ := hf
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hd : (Polynomial.X - Polynomial.C z) ^ n' ∣
        Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q) := by
      have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q) =
          (Polynomial.X - Polynomial.C z) ^ n' *
            (Polynomial.C ((n' + 1 : ℕ) : k) * q +
              (Polynomial.X - Polynomial.C z) * Polynomial.derivative q) := id <| by
        rw [Polynomial.derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ]
        ring
      rw [hder]
      exact dvd_mul_right _ _
    have key := ih n' (by omega)
      (Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ (n' + 1) * q)) hd
    have hsub : n' + 1 - (l + 1) = n' - l := by omega
    rw [hsub, Function.iterate_succ_apply]
    exact key

def prod_dvd_prod_pow {ι : Type*} (s : Finset ι) (τ : Polynomial k)
    (a : ι → ℕ) (p : ι → Polynomial k) (h : ∀ i ∈ s, τ ^ (a i) ∣ p i) :
    τ ^ (∑ i ∈ s, a i) ∣ ∏ i ∈ s, p i := id <| by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

def units_smul_dvd {u : ℤˣ} {a b : Polynomial k} (h : a ∣ b) : a ∣ u • b := id <| by
  rw [Units.smul_def]
  simp only [zsmul_eq_mul]
  exact h.mul_left _

def det_dvd_of_entry {r : ℕ} (τ : Polynomial k) (K : ℕ)
    (M : Matrix (Fin r) (Fin r) (Polynomial k)) (a : Fin r → Fin r → ℕ)
    (h : ∀ l j, τ ^ (a l j) ∣ M l j)
    (hK : ∀ σ : Equiv.Perm (Fin r), K ≤ ∑ i, a (σ i) i) :
    τ ^ K ∣ M.det := id <| by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have h1 : τ ^ (∑ i, a (σ i) i) ∣ ∏ i, M (σ i) i :=
    prod_dvd_prod_pow Finset.univ τ (fun i => a (σ i) i) (fun i => M (σ i) i)
      (fun i _ => h (σ i) i)
  exact units_smul_dvd ((pow_dvd_pow τ (hK σ)).trans h1)

def sum_sub_le_sum_sub {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    (∑ i ∈ s, a i) - (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i - b i) := by
  have h : ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i + ∑ i ∈ s, (a i - b i) := id <| by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  omega

def pow_dvd_wron {r : ℕ} (z : k) (N : Fin r → ℕ) (g : Fin r → Polynomial k)
    (h : ∀ j, (Polynomial.X - Polynomial.C z) ^ (N j) ∣ g j) :
    (Polynomial.X - Polynomial.C z) ^ ((∑ j, N j) - ∑ l : Fin r, l.val) ∣ wron g := by
  set τ := Polynomial.X - Polynomial.C z with hτ
  have hentry : ∀ (l j : Fin r), τ ^ (N j - l.val) ∣ (Polynomial.derivative^[l.val]) (g j) := by
    intro l j
    by_cases hl : l.val ≤ N j
    · exact pow_sub_dvd_iterate_derivative z l.val (N j) hl (g j) (h j)
    · have h0 : N j - l.val = 0 := by omega
      simp [h0]
  have hK : ∀ σ : Equiv.Perm (Fin r),
      (∑ j, N j) - ∑ l : Fin r, l.val ≤ ∑ i, (N i - (σ i).val) := id <| by
    intro σ
    have h2 : ∑ i : Fin r, (σ i).val = ∑ l : Fin r, l.val :=
      Equiv.sum_comp σ (fun j : Fin r => j.val)
    calc (∑ j, N j) - ∑ l : Fin r, l.val
        = (∑ i : Fin r, N i) - (∑ i : Fin r, (σ i).val) := by rw [h2]
      _ ≤ ∑ i : Fin r, (N i - (σ i).val) :=
          sum_sub_le_sum_sub Finset.univ (fun i => N i) (fun i => (σ i).val)
  exact det_dvd_of_entry τ _ (wmat g) (fun l j => N j - l.val) hentry hK

def iterate_derivative_sum {r : ℕ} (A : Matrix (Fin r) (Fin r) k)
    (g : Fin r → Polynomial k) (l : ℕ) (i : Fin r) :
    (Polynomial.derivative^[l]) (∑ j, A i j • g j) =
      ∑ j, A i j • (Polynomial.derivative^[l]) (g j) := id <| by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_smul,
      Function.iterate_succ_apply']

def natDegree_iterate_derivative_le (l : ℕ) (p : Polynomial k) :
    ((Polynomial.derivative^[l]) p).natDegree ≤ p.natDegree - l := id <| by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine (Polynomial.natDegree_derivative_le _).trans ?_
    omega

def sum_tsub_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, (a i - b i) = (∑ i ∈ s, a i) - ∑ i ∈ s, b i := id <| by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
      ih (fun i hi => h i (by simp [hi]))]
    have hxle : b x ≤ a x := h x (by simp)
    have hsum_le : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i :=
      Finset.sum_le_sum fun i hi => h i (by simp [hi])
    omega

def natDegree_wron_le {r : ℕ} (g : Fin r → Polynomial k) :
    (wron g).natDegree ≤ (∑ j, (g j).natDegree) - ∑ l : Fin r, l.val := id <| by
  rw [wron, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  by_cases hcase : ∃ i, (g i).natDegree < (σ i).val
  · obtain ⟨i, hi⟩ := hcase
    have hzero : (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Polynomial.iterate_derivative_eq_zero hi
    have h0 : ∏ i, (Polynomial.derivative^[(σ i).val]) (g i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [h0]
  · push_neg at hcase
    have hbound : (∏ i, (Polynomial.derivative^[(σ i).val]) (g i)).natDegree
        ≤ ∑ i, ((g i).natDegree - (σ i).val) :=
      (Polynomial.natDegree_prod_le Finset.univ _).trans
        (Finset.sum_le_sum fun i _ => natDegree_iterate_derivative_le _ _)
    have hsum : ∑ i : Fin r, ((g i).natDegree - (σ i).val)
        = (∑ i : Fin r, (g i).natDegree) - ∑ i : Fin r, (σ i).val :=
      sum_tsub_eq Finset.univ _ _ (fun i _ => hcase i)
    have hperm : ∑ i : Fin r, (σ i).val = ∑ l : Fin r, l.val :=
      Equiv.sum_comp σ (fun j : Fin r => j.val)
    rw [hsum, hperm] at hbound
    exact hbound

def wmat_comp {r : ℕ} (A : Matrix (Fin r) (Fin r) k) (g : Fin r → Polynomial k) :
    wmat (fun i => ∑ j, A i j • g j) = wmat g * (A.map Polynomial.C).transpose := id <| by
  refine Matrix.ext fun l i => ?_
  rw [wmat_apply, iterate_derivative_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.transpose_apply, Matrix.map_apply, Polynomial.smul_eq_C_mul, mul_comm]
    rfl

def wron_comp {r : ℕ} (A : Matrix (Fin r) (Fin r) k) (g : Fin r → Polynomial k) :
    wron (fun i => ∑ j, A i j • g j) = Polynomial.C A.det * wron g := by
  have h : wron (fun i => ∑ j, A i j • g j) = (wmat g).det * (A.map Polynomial.C).transpose.det := id <| by
    rw [wron, wmat_comp, Matrix.det_mul]
  have hmap : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det (Polynomial.C : k →+* Polynomial k) A).symm
  rw [h, Matrix.det_transpose, hmap, wron, mul_comm]

def sum_le_natDegree_of_dvd {n : ℕ} (z : Fin n → k) (hz : Function.Injective z)
    (m : Fin n → ℕ) (W : Polynomial k) (hW : W ≠ 0)
    (h : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i) ∣ W) :
    ∑ i, m i ≤ W.natDegree := id <| by
  classical
  have hfac : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i) ≠ 0 := fun i =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

  have hcop : ∀ i j : Fin n, i ≠ j → IsCoprime ((Polynomial.X - Polynomial.C (z i)) ^ (m i))
      ((Polynomial.X - Polynomial.C (z j)) ^ (m j)) := by
    intro i j hij
    refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_).pow
    exact (sub_ne_zero_of_ne (fun hh => hij (hz hh))).isUnit
  have hdvd : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ (m i)) ∣ W := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      refine IsCoprime.mul_dvd ?_ (h x) ih
      refine IsCoprime.prod_right fun i hi => hcop x i (fun hh => hx (hh ▸ hi))
  have hprod := hdvd Finset.univ
  have hdeg : (∏ i, (Polynomial.X - Polynomial.C (z i)) ^ (m i)).natDegree = ∑ i, m i := by
    rw [Polynomial.natDegree_prod (s := Finset.univ)
      (f := fun i => (Polynomial.X - Polynomial.C (z i)) ^ (m i)) (fun i _ => hfac i)]
    simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  rw [← hdeg]
  exact Polynomial.natDegree_le_of_dvd hprod hW

def strong_of_pos {m d r : ℕ} (mm : Fin m → ℕ)
    (hA : (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤
      (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)) :
    (∑ i, (mm i : ℤ)) ≤ (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
  have key : ∀ x : ℤ, x = min x ((r : ℤ) - 1) + max (x - ((r : ℤ) - 1)) 0 := by
    intro x
    omega
  have hsplit : (∑ i, (mm i : ℤ))
      = (∑ i, min (mm i : ℤ) ((r : ℤ) - 1)) + ∑ i, max ((mm i : ℤ) - ((r : ℤ) - 1)) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => key _
  have hmin : (∑ i, min (mm i : ℤ) ((r : ℤ) - 1)) ≤ (m : ℤ) * ((r : ℤ) - 1) := by
    have : (∑ _i : Fin m, ((r : ℤ) - 1)) = (m : ℤ) * ((r : ℤ) - 1) := by
      simp [Finset.sum_const]
      ring
    rw [← this]
    exact Finset.sum_le_sum fun i _ => min_le_right _ _
  have hshift : (∑ i, max ((mm i : ℤ) - ((r : ℤ) - 1)) 0) = (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  have heq : (m : ℤ) * ((r : ℤ) - 1) + (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)
      = (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := id <| by
    ring
  rw [hsplit, hshift]
  linarith [hmin, hA, heq]

def pos_bound_of_wron {m d r : ℕ} (mm : Fin m → ℕ) (z : Fin m → k)
    (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k) (hW : W ≠ 0)
    (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (mm i - (r - 1)) ∣ W) :
    (∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
  have hsum : ∑ i, (mm i - (r - 1)) ≤ W.natDegree :=
    sum_le_natDegree_of_dvd z hz (fun i => mm i - (r - 1)) W hW hdiv
  have hle : ((∑ i, (mm i - (r - 1)) : ℕ) : ℤ) ≤ (W.natDegree : ℤ) := by exact_mod_cast hsum
  have hdeg' : (W.natDegree : ℤ) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
    have : ((r * (d + 1 - r) : ℕ) : ℤ) = (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) := by
      have h1 : ((d + 1 - r : ℕ) : ℤ) = (d : ℤ) + 1 - (r : ℤ) := by
        push_cast [hrd]
        omega
      push_cast
      rw [h1]
      ring
    exact le_trans (by exact_mod_cast hdeg) this.le
  have hcast : ((∑ i, (mm i - (r - 1)) : ℕ) : ℤ)
      = ∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr1' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      push_cast [hr1]; ring
    by_cases h : r - 1 ≤ mm i
    · have hcast1 : ((mm i - (r - 1) : ℕ) : ℤ) = (mm i : ℤ) - ((r - 1 : ℕ) : ℤ) :=
        Nat.cast_sub h
      rw [hcast1, hr1']
      have hge : (0 : ℤ) ≤ (mm i : ℤ) - (r : ℤ) + 1 := by
        have h2 : ((r - 1 : ℕ) : ℤ) ≤ (mm i : ℤ) := by exact_mod_cast h
        rw [hr1'] at h2
        linarith
      rw [max_eq_left hge]
      ring
    · have h0 : mm i - (r - 1) = 0 := by omega
      rw [h0]
      have hlt : (mm i : ℤ) < ((r : ℤ) - 1) := id <| by
        have h' : mm i < r - 1 := by omega
        have h2 : (mm i : ℤ) < ((r - 1 : ℕ) : ℤ) := by exact_mod_cast h'
        rw [hr1'] at h2
        linarith
      rw [max_eq_right (by linarith : (mm i : ℤ) - (r : ℤ) + 1 ≤ 0)]
      simp
  rw [← hcast]
  exact le_trans hle hdeg'

def both_bounds_of_wron {m d r : ℕ} (mm : Fin m → ℕ) (z : Fin m → k)
    (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k) (hW : W ≠ 0)
    (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^ (mm i - (r - 1)) ∣ W) :
    ((∑ i, max ((mm i : ℤ) - (r : ℤ) + 1) 0) ≤ (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1)) ∧
      ((∑ i, (mm i : ℤ)) ≤ (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ))) := id <| by
  refine ⟨pos_bound_of_wron mm z hz hr1 hrd W hW hdeg hdiv, ?_⟩
  exact strong_of_pos mm (pos_bound_of_wron mm z hz hr1 hrd W hW hdeg hdiv)

def pos_bound_of_wron_rootMultiplicity {m d r : ℕ} (f : Fin m → Polynomial k)
    (z : Fin m → k) (hz : Function.Injective z) (hr1 : 1 ≤ r) (hrd : r ≤ d + 1) (W : Polynomial k)
    (hW : W ≠ 0) (hdeg : W.natDegree ≤ r * (d + 1 - r))
    (hdiv : ∀ i, (Polynomial.X - Polynomial.C (z i)) ^
      (Polynomial.rootMultiplicity (z i) (f i) - (r - 1)) ∣ W) :
    (∑ i, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) - (r : ℤ) + 1) 0) ≤
        (r : ℤ) * ((d : ℤ) - (r : ℤ) + 1) ∧
      (∑ i, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
        (r : ℤ) * (d : ℤ) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) :=
  both_bounds_of_wron (fun i => Polynomial.rootMultiplicity (z i) (f i)) z hz hr1 hrd W hW hdeg hdiv

end Wronk

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

def coeff_mul_of_natDegree_le {p q : Polynomial k} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := id <| by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨x1, x2⟩ hx hne
    have hx' : x1 + x2 = a + b := by simpa using hx
    rcases lt_trichotomy x1 a with h | h | h
    · have hz : q.coeff x2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, mul_zero]
    · exact absurd (by simp [h, show x2 = b by omega]) hne
    · have hz : p.coeff x1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, zero_mul]
  · intro h
    exact absurd (by simp) h

def coeff_prod_eq {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (a : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ a i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, a i) = ∏ i ∈ s, (f i).coeff (a i) := id <| by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx' : (f x).natDegree ≤ a x := h x (Finset.mem_insert_self x s)
    have hs' : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, a i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx,
      coeff_mul_of_natDegree_le hx' hs', ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

def coeff_det_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) (Polynomial k)) (n : Fin r → ℕ)
    (hn : ∀ j, j.val ≤ n j) (h0 : ∀ l j, n j < l.val → A l j = 0)
    (h : ∀ l j, (A l j).natDegree ≤ n j - l.val) :
    (A.det).coeff ((∑ j, n j) - (∑ l : Fin r, (l.val : ℕ))) =
      (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det := by
  classical
  set N : ℕ := (∑ j, n j) - (∑ l : Fin r, (l.val : ℕ)) with hN
  have hL : (A.det).coeff N
      = ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • (∏ i, A i (σ i)).coeff N := by
    rw [← Matrix.det_transpose, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => Polynomial.coeff_smul _ _ _
  have hR : (Matrix.of fun l j => (A l j).coeff (n j - l.val)).det
      = ∑ σ : Equiv.Perm (Fin r),
          Equiv.Perm.sign σ • ∏ i, (A i (σ i)).coeff (n (σ i) - i.val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ => by simp [Matrix.transpose_apply]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hcase : ∀ l : Fin r, l.val ≤ n (σ l)
  · have hsum : (∑ l : Fin r, (n (σ l) - l.val)) = N := id <| by
      rw [hN, Finset.sum_tsub_distrib (s := Finset.univ) (f := fun l : Fin r => n (σ l))
        (g := fun l : Fin r => l.val) (fun l _ => hcase l), Equiv.sum_comp]
    rw [← hsum,
      coeff_prod_eq Finset.univ (fun i => A i (σ i)) (fun i => n (σ i) - i.val)
        (fun i _ => h i (σ i))]
  · simp only [not_forall, not_le] at hcase
    obtain ⟨l, hl⟩ := hcase
    have hz1 : (∏ i, A i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (h0 l (σ l) hl)
    have hz2 : (∏ i, (A i (σ i)).coeff (n (σ i) - i.val)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by
        rw [h0 l (σ l) hl, Polynomial.coeff_zero])
    simp [hz1, hz2]

def coeff_sum_univ {ι : Type*} [Fintype ι] (f : ι → Polynomial k) (n : ℕ) :
    (∑ i, f i).coeff n = ∑ i, (f i).coeff n := id <| by
  have h := map_sum (Polynomial.lcoeff k n) f Finset.univ
  simpa [Polynomial.lcoeff_apply] using h

noncomputable def fallPoly (l : ℕ) : Polynomial k :=
  ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C ((i : ℕ) : k))

def fallPoly_monic (l : ℕ) : (fallPoly (k := k) l).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _

def fallPoly_natDegree (l : ℕ) : (fallPoly (k := k) l).natDegree = l := by
  induction l with
  | zero => simp [fallPoly]
  | succ m ih =>
    have h : fallPoly (k := k) (m + 1)
        = fallPoly (k := k) m * (Polynomial.X - Polynomial.C ((m : ℕ) : k)) := id <| by
      simp [fallPoly, Finset.prod_range_succ]
    rw [h, Polynomial.natDegree_mul (fallPoly_monic m).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
      ih, Polynomial.natDegree_X_sub_C]

def eval_fallPoly (N l : ℕ) :
    (fallPoly (k := k) l).eval ((N : ℕ) : k) = (((N.descFactorial l : ℕ)) : k) := by
  by_cases h : l ≤ N
  · rw [fallPoly, Polynomial.eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i < l := Finset.mem_range.mp hi
    have hle : i ≤ N := by omega
    have hstep : (Polynomial.eval ((N : ℕ) : k)
        (Polynomial.X - Polynomial.C ((i : ℕ) : k))) = ((N : k) - ((i : k))) := id <| by
      simp
    rw [hstep, Nat.cast_sub hle]
  · have hN : N < l := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hN, Nat.cast_zero, fallPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr hN) (by simp)

def det_descFactorial_ne_zero [CharZero k] {r : ℕ} {n : Fin r → ℕ}
    (hn : Function.Injective n) :
    (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  intro hdet
  have hdetT : (Matrix.of fun (j l : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)).det = 0 := by
    rw [← Matrix.det_transpose]
    exact hdet
  obtain ⟨v, hvne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  set Q : Polynomial k := ∑ l : Fin r, v l • fallPoly (k := k) l.val with hQ
  have hQeval : ∀ j : Fin r, Q.eval (((n j : ℕ)) : k) = 0 := by
    intro j
    have hj := congrFun hv j
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hj
    rw [hQ, Polynomial.eval_finsetSum]
    have h2 : (∑ l : Fin r, v l * ((((n j).descFactorial l.val : ℕ)) : k)) = 0 := by
      rw [← hj]
      exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    refine Eq.trans (Finset.sum_congr rfl (fun l _ => ?_)) h2
    rw [Polynomial.eval_smul, eval_fallPoly, smul_eq_mul]
  have hQdeg : Q.natDegree < r := by
    rw [hQ]
    refine lt_of_le_of_lt
      (Polynomial.natDegree_sum_le_of_forall_le (n := r - 1) _ _ ?_) (by omega)
    intro l _
    refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
    rw [fallPoly_natDegree]
    exact Nat.le_pred_of_lt l.isLt
  have hQzero : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q ?_ hQeval ?_
    · intro a b hab
      have hcast : ((n a : ℕ) : k) = ((n b : ℕ) : k) := hab
      exact hn (Nat.cast_injective hcast)
    · simpa using hQdeg
  have hvzero : v = 0 := by
    by_contra hne
    obtain ⟨l₀, hl₀mem, hl₀max⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun l : Fin r => v l ≠ 0)) (fun l : Fin r => l.val) (by
        obtain ⟨l, hl⟩ : ∃ l : Fin r, v l ≠ 0 := Function.ne_iff.mp hne
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩)
    have hv₀ : v l₀ ≠ 0 := (Finset.mem_filter.mp hl₀mem).2
    have hcoeff : Q.coeff l₀.val = v l₀ := by
      rw [hQ, coeff_sum_univ]
      rw [Finset.sum_eq_single l₀]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
        have h1 : (fallPoly (k := k) l₀.val).coeff l₀.val = 1 := id <| by
          have hd : (fallPoly (k := k) l₀.val).natDegree = l₀.val := fallPoly_natDegree _
          nth_rewrite 2 [← hd]
          rw [Polynomial.coeff_natDegree, (fallPoly_monic l₀.val).leadingCoeff]
        rw [h1, mul_one]
      · intro l _ hl
        by_cases hvl : v l = 0
        · rw [hvl, zero_smul, Polynomial.coeff_zero]
        · have hle : l.val ≤ l₀.val :=
            hl₀max l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hvl⟩)
          have hlt : l.val < l₀.val := lt_of_le_of_ne hle (fun h => hl (Fin.ext h))
          have h0 : (fallPoly (k := k) l.val).coeff l₀.val = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallPoly_natDegree]; exact hlt)
          rw [Polynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l₀) h
    rw [hQzero] at hcoeff
    simp only [Polynomial.coeff_zero] at hcoeff
    exact hv₀ hcoeff.symm
  exact hvne hvzero

def coeff_iterate_derivative_natDegree (p : Polynomial k) :
    ∀ l : ℕ, l ≤ p.natDegree →
      (Polynomial.derivative^[l] p).coeff (p.natDegree - l)
        = p.leadingCoeff * (((p.natDegree.descFactorial l : ℕ)) : k)
  | 0, _ => by
      rw [Function.iterate_zero, id]
      simp [Polynomial.coeff_natDegree]
  | (l + 1), hl => by
      have hl' : l ≤ p.natDegree := by omega
      have hrec := coeff_iterate_derivative_natDegree p l hl'
      have hstep : (Polynomial.derivative^[l + 1]) p
          = Polynomial.derivative ((Polynomial.derivative^[l]) p) := id <| by
        rw [Function.iterate_succ_apply']
      have h2 : p.natDegree - (l + 1) = p.natDegree - l - 1 := by omega
      have h3 : p.natDegree - l - 1 + 1 = p.natDegree - l := by omega
      rw [hstep, h2, Polynomial.coeff_derivative, h3, hrec, Nat.descFactorial_succ]
      rw [← h3]
      push_cast
      ring

def wron_ne_zero_of_staircase [CharZero k] {r : ℕ} (g : Fin r → Polynomial k)
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin r => (g j).natDegree)
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    wron g ≠ 0 := by
  classical
  have hbridge : wron g = (Matrix.of fun (l j : Fin r) =>
      (Polynomial.derivative^[l.val]) (g j)).det := by
    unfold wron
    rw [← Matrix.det_transpose]
    congr 1
  rw [hbridge]
  set n : Fin r → ℕ := fun j => (g j).natDegree with hn
  have h0 : ∀ l j : Fin r, n j < l.val → (Polynomial.derivative^[l.val]) (g j) = 0 := by
    intro l j hl
    exact Polynomial.iterate_derivative_eq_zero hl
  have hdeg : ∀ l j : Fin r,
      ((Matrix.of fun (l j : Fin r) => (Polynomial.derivative^[l.val]) (g j)) l j).natDegree
        ≤ n j - l.val := by
    intro l j
    exact Wronk.natDegree_iterate_derivative_le l.val (g j)
  have hcoeff := coeff_det_eq (Matrix.of fun (l j : Fin r) =>
    (Polynomial.derivative^[l.val]) (g j)) n hmono h0 hdeg
  have hdet_ne : (Matrix.of fun (l j : Fin r) =>
      ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)).det ≠ 0 := by
    have hmat : (Matrix.of fun (l j : Fin r) =>
          ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val))
        = (Matrix.of fun (l j : Fin r) => ((((n j).descFactorial l.val : ℕ)) : k)) *
          Matrix.diagonal (fun j : Fin r => (g j).leadingCoeff) := by
      ext l j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply]
      by_cases hl : l.val ≤ n j
      · have h1 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val)
            = (g j).leadingCoeff * ((((n j).descFactorial l.val : ℕ)) : k) :=
          coeff_iterate_derivative_natDegree (g j) l.val hl
        rw [h1]
        ring
      · have hlt : n j < l.val := by omega
        have h2 : ((Polynomial.derivative^[l.val]) (g j)).coeff (n j - l.val) = 0 := id <| by
          rw [h0 l j hlt]
          exact Polynomial.coeff_zero _
        rw [h2, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (det_descFactorial_ne_zero hinj)
      (Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hne j)))
  intro hz
  rw [hz, Polynomial.coeff_zero] at hcoeff
  simp only [Matrix.of_apply] at hcoeff
  exact hdet_ne hcoeff.symm

end LS

open scoped BigOperators

namespace LS

def wron_eq_wronk {k : Type*} [Field k] {r : ℕ} (g : Fin r → Polynomial k) :
    wron g = Wronk.wron g := id <| by
  unfold wron Wronk.wron Wronk.wmat
  rw [← Matrix.det_transpose]
  congr 1

def natDegree_wron_add_le_of_staircase {k : Type*} [Field k] {r d : ℕ}
    (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d := by
  classical
  have hrd : r ≤ d + 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · omega
    · obtain ⟨k, hk⟩ : ∃ k : Fin r, (k : ℕ) = r - 1 := ⟨⟨r - 1, by omega⟩, rfl⟩
      have h1 := hdeg k
      have h2 := hmono k
      rw [hk] at h1 h2
      simp only [Nat.sub_self, Nat.sub_zero] at h1
      omega
  have hS_le : (∑ j : Fin r, (j : ℕ)) ≤ ∑ j : Fin r, (g j).natDegree :=
    Finset.sum_le_sum (fun j _ => hmono j)
  have hrev : (∑ j : Fin r, (r - 1 - (j : ℕ))) = ∑ j : Fin r, (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => r - 1 - i) r,
      Fin.sum_univ_eq_sum_range (fun i => i) r]
    exact Finset.sum_range_reflect (fun i => i) r
  have hsum_le : (∑ j : Fin r, (g j).natDegree) ≤ r * d - ∑ j : Fin r, (j : ℕ) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => hdeg j)) ?_
    rw [Finset.sum_tsub_distrib (s := Finset.univ) (f := fun _ : Fin r => d)
      (g := fun j : Fin r => (r - 1 - (j : ℕ))) (fun j _ => by omega), hrev,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htwo : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ) = r * (r - 1) := by
    have hsplit : (∑ j : Fin r, (j : ℕ)) + ∑ j : Fin r, (j : ℕ)
        = ∑ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) := by
      rw [Finset.sum_add_distrib, hrev]
    rw [hsplit]
    have hconst : ∀ j : Fin r, ((j : ℕ) + (r - 1 - (j : ℕ))) = (r - 1) := id <| by
      intro j; have := j.isLt; omega
    rw [Finset.sum_congr rfl (fun j _ => hconst j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hbridge := wron_eq_wronk (k := k) g
  rw [hbridge]
  have h1 := Wronk.natDegree_wron_le g
  omega

def hdegW_of_staircase {k : Type*} [Field k] {r d : ℕ} (g : Fin r → Polynomial k)
    (hdeg : ∀ j, (g j).natDegree ≤ d - (r - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin r, (j : ℕ) ≤ (g j).natDegree) :
    (wron g).natDegree + r * (r - 1) ≤ r * d :=
  natDegree_wron_add_le_of_staircase g hdeg hmono

def lemma_5_4_of_staircase {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree)
    (hWne : wron g ≠ 0) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_spanning f z hf hdeg hz g hspan hWne
    (hdegW_of_staircase g hstair hmono)

def lemma_5_4_strong_of_staircase {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree)
    (hWne : wron g ≠ 0) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_spanning f z hf hdeg hz g hspan hWne
    (hdegW_of_staircase g hstair hmono)

end LS

open scoped BigOperators

namespace LS

def lemma_5_4_of_staircase' {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin (Module.finrank k (polySpan f)) => (g j).natDegree)
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) :=
  lemma_5_4_of_staircase f z hf hdeg hz g hspan hstair hmono
    (wron_ne_zero_of_staircase g hne hinj hmono)

def lemma_5_4_strong_of_staircase' {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d) (hz : Function.Injective z)
    (g : Fin (Module.finrank k (polySpan f)) → Polynomial k)
    (hspan : ∀ i : Fin m, f i ∈ Submodule.span k (Set.range g))
    (hne : ∀ j, g j ≠ 0)
    (hinj : Function.Injective fun j : Fin (Module.finrank k (polySpan f)) => (g j).natDegree)
    (hstair : ∀ j : Fin (Module.finrank k (polySpan f)),
      (g j).natDegree ≤ d - (Module.finrank k (polySpan f) - 1 - (j : ℕ)))
    (hmono : ∀ j : Fin (Module.finrank k (polySpan f)), (j : ℕ) ≤ (g j).natDegree) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) :=
  lemma_5_4_strong_of_staircase f z hf hdeg hz g hspan hstair hmono
    (wron_ne_zero_of_staircase g hne hinj hmono)

end LS

open scoped BigOperators

namespace LS

variable {k : Type*} [Field k]

def coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := id <| by
  have h := map_sum (Polynomial.lcoeff k n) f s
  simpa [Polynomial.lcoeff_apply] using h

def exists_staggered (V : Submodule k (Polynomial k)) [FiniteDimensional k V] (d : ℕ)
    (hdeg : ∀ p ∈ V, p.natDegree ≤ d) :
    ∃ g : Fin (Module.finrank k V) → Polynomial k,
      Submodule.span k (Set.range g) = V ∧
      (∀ j, g j ≠ 0) ∧
      Function.Injective (fun j : Fin (Module.finrank k V) => (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V), (j : ℕ) ≤ (g j).natDegree) ∧
      (∀ j : Fin (Module.finrank k V),
        (g j).natDegree ≤ d - (Module.finrank k V - 1 - (j : ℕ))) := by
  classical
  set T : Finset ℕ := (Finset.range (d + 1)).filter (fun n => ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n)
    with hT
  set P : ℕ → Polynomial k := fun n =>
    if h : ∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n then Classical.choose h else 0 with hP
  have hPspec : ∀ n, (∃ p ∈ V, p ≠ 0 ∧ p.natDegree = n) →
      P n ∈ V ∧ P n ≠ 0 ∧ (P n).natDegree = n := by
    intro n h
    have h1 : P n = Classical.choose h := by simp only [hP]; rw [dif_pos h]
    rw [h1]
    exact Classical.choose_spec h
  have hmemT : ∀ p ∈ V, p ≠ 0 → p.natDegree ∈ T := by
    intro p hp hp0
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hdeg p hp; omega), p, hp, hp0, rfl⟩
  set e := T.orderEmbOfFin (rfl : T.card = T.card) with he
  have hemem : ∀ j : Fin T.card, (e j : ℕ) ∈ T := fun j => Finset.orderEmbOfFin_mem T rfl j
  set G : Fin T.card → Polynomial k := fun j => P (e j) with hG
  have hGspec : ∀ j : Fin T.card, G j ∈ V ∧ G j ≠ 0 ∧ (G j).natDegree = (e j : ℕ) := fun j =>
    hPspec (e j) (Finset.mem_filter.mp (hemem j)).2
  have hrange : ∀ n ∈ T, ∃ j : Fin T.card, (e j : ℕ) = n := by
    intro n hn
    have h2 : n ∈ Set.range e := id <| by
      rw [Finset.range_orderEmbOfFin]
      exact hn
    obtain ⟨j, hj⟩ := h2
    exact ⟨j, hj⟩

  set φ : ℕ → ℕ := fun m => if h : m < T.card then (e ⟨m, h⟩ : ℕ) else 0 with hφ
  have hφj : ∀ m (hm : m < T.card), φ m = (e ⟨m, hm⟩ : ℕ) := by
    intro m hm
    rw [hφ]
    simp only [dif_pos hm]
  have hmono_e : ∀ j : Fin T.card, (j : ℕ) ≤ (e j : ℕ) := by
    intro j
    have himg : ((Finset.range ((j : ℕ) + 1))).image φ ⊆ Finset.range ((e j : ℕ) + 1) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hm ⊢
      rw [hφj m (by omega)]
      have hm' : m ≤ (j : ℕ) := by omega
      have hle : ((⟨m, by omega⟩ : Fin T.card)) ≤ j := by
        simp only [Fin.le_def]
        exact hm'
      have h1 := e.monotone hle
      omega
    have hc : (((Finset.range ((j : ℕ) + 1))).image φ).card = (j : ℕ) + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Finset.card_range] at h2
    omega
  have hdeg_le : ∀ j : Fin T.card, (e j : ℕ) ≤ d - (T.card - 1 - (j : ℕ)) := by
    intro j
    have hjT : (e j : ℕ) ∈ T := hemem j
    have hjd : (e j : ℕ) ≤ d := by
      have h3 := Finset.mem_range.mp (Finset.mem_filter.mp hjT).1
      omega
    have himg : (((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ) ⊆
        Finset.Icc ((e j : ℕ) + 1) d := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      have hmlt : m < T.card := Finset.mem_range.mp hm1
      rw [hφj m hmlt]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hm' : (j : ℕ) < m := hm2
        have hlt : j < (⟨m, by omega⟩ : Fin T.card) := by
          simp only [Fin.lt_def]
          exact hm'
        have h1 := e.strictMono hlt
        omega
      · have h3 := Finset.mem_range.mp (Finset.mem_filter.mp (hemem ⟨m, hmlt⟩)).1
        omega
    have hc : ((((Finset.range T.card).filter (fun m => (j : ℕ) < m)).image φ)).card
        = T.card - 1 - (j : ℕ) := by
      have hA : ((Finset.range T.card).filter (fun m => (j : ℕ) < m))
          = Finset.Ico ((j : ℕ) + 1) T.card := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [Finset.card_image_of_injOn, hA, Nat.card_Ico]
      · omega
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
        simp only [hφj a (by omega), hφj b (by omega)] at hab
        have h2 : (⟨a, by omega⟩ : Fin T.card) = ⟨b, by omega⟩ := e.injective hab
        simpa using congrArg Fin.val h2
    have h2 := Finset.card_le_card himg
    rw [hc, Nat.card_Icc] at h2
    omega

  have hLI : LinearIndependent k G := by
    refine linearIndependent_iff'.mpr ?_
    intro s a ha i0 hi0s
    by_contra hi0a
    have hne : ({i ∈ s | a i ≠ 0} : Finset (Fin T.card)).Nonempty :=
      ⟨i0, Finset.mem_filter.mpr ⟨hi0s, hi0a⟩⟩
    obtain ⟨i1, hi1mem, hi1max⟩ :=
      Finset.exists_max_image {i ∈ s | a i ≠ 0} (fun i : Fin T.card => (e i : ℕ)) hne
    have hi1s : i1 ∈ s := (Finset.mem_filter.mp hi1mem).1
    have hi1a : a i1 ≠ 0 := (Finset.mem_filter.mp hi1mem).2
    have hcoeff : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = a i1 * (G i1).coeff (e i1 : ℕ) := by
      rw [coeff_sum_finset, Finset.sum_eq_single i1]
      · rw [Polynomial.coeff_smul, smul_eq_mul]
      · intro i his hne'
        rw [Polynomial.coeff_smul, smul_eq_mul]
        by_cases hai : a i = 0
        · rw [hai, zero_mul]
        · have hmem : i ∈ {j ∈ s | a j ≠ 0} := Finset.mem_filter.mpr ⟨his, hai⟩
          have hle := hi1max i hmem
          have hlt : (e i : ℕ) < (e i1 : ℕ) := lt_of_le_of_ne hle (fun h => hne' (e.injective h))
          have h0 : (G i).coeff (e i1 : ℕ) = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [(hGspec i).2.2]
            exact hlt
          rw [h0, mul_zero]
      · intro h
        exact absurd hi1s h
    have hlc : (G i1).coeff (e i1 : ℕ) ≠ 0 := by
      have hd : (G i1).natDegree = (e i1 : ℕ) := (hGspec i1).2.2
      rw [← hd, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec i1).2.1
    have h5 : (∑ i ∈ s, a i • G i).coeff (e i1 : ℕ) = 0 := by rw [ha, Polynomial.coeff_zero]
    rw [hcoeff] at h5
    exact mul_ne_zero hi1a hlc h5

  have hspan_eq : Submodule.span k (Set.range G) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro p ⟨j, rfl⟩
      exact (hGspec j).1
    · intro q hq
      have hmain : ∀ n : ℕ, ∀ p ∈ V, p.natDegree ≤ n → p ∈ Submodule.span k (Set.range G) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro p hp hpn
          rcases eq_or_ne p 0 with rfl | hp0
          · exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := hrange p.natDegree (hmemT p hp hp0)
            have hgjdeg : (G j).natDegree = p.natDegree := by rw [(hGspec j).2.2, hj]
            have hcoeffj : (G j).coeff p.natDegree ≠ 0 := by
              rw [← hgjdeg, Polynomial.coeff_natDegree]
              exact Polynomial.leadingCoeff_ne_zero.mpr (hGspec j).2.1
            set c : k := p.coeff p.natDegree / (G j).coeff p.natDegree with hc
            have hcoeff0 : (p - c • G j).coeff p.natDegree = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, hc,
                div_mul_cancel₀ _ hcoeffj, sub_self]
            have hp'V : p - c • G j ∈ V :=
              Submodule.sub_mem V hp (Submodule.smul_mem V c (hGspec j).1)
            rcases eq_or_ne (p - c • G j) 0 with hzero | hne'
            · have hpc : p = c • G j := by
                rw [← sub_eq_zero]
                exact hzero
              rw [hpc]
              exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
            · have hle : (p - c • G j).natDegree ≤ p.natDegree := by
                refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
                refine max_le le_rfl ?_
                rw [Polynomial.smul_eq_C_mul]
                by_cases hc0 : c = 0
                · simp [hc0]
                · rw [Polynomial.natDegree_C_mul hc0, hgjdeg]
              have hne2 : (p - c • G j).natDegree ≠ p.natDegree := by
                intro h3
                have h4 : (p - c • G j).coeff (p - c • G j).natDegree ≠ 0 := by
                  rw [Polynomial.coeff_natDegree]
                  exact Polynomial.leadingCoeff_ne_zero.mpr hne'
                rw [h3, hcoeff0] at h4
                exact h4 rfl
              have hlt : (p - c • G j).natDegree < n := by omega
              have hih := ih (p - c • G j).natDegree hlt (p - c • G j) hp'V le_rfl
              have heq : p = (p - c • G j) + c • G j := by abel
              rw [heq]
              exact Submodule.add_mem _ hih (Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩))
      exact hmain q.natDegree q hq le_rfl

  have hcard : T.card = Module.finrank k V := by
    have h1 : Module.finrank k (Submodule.span k (Set.range G)) = T.card := by
      simpa using finrank_span_eq_card hLI
    rw [hspan_eq] at h1
    exact h1.symm
  refine ⟨fun j => G (Fin.cast hcard.symm j), ?_, ?_, ?_, ?_, ?_⟩
  · have hrange' : Set.range (fun j : Fin (Module.finrank k V) => G (Fin.cast hcard.symm j))
        = Set.range G := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Fin.cast hcard j, by simp⟩
    rw [hrange']
    exact hspan_eq
  · intro j
    exact (hGspec _).2.1
  · intro i j hij
    have h3 : (e (Fin.cast hcard.symm i) : ℕ) = (e (Fin.cast hcard.symm j) : ℕ) := by
      rw [← (hGspec (Fin.cast hcard.symm i)).2.2, ← (hGspec (Fin.cast hcard.symm j)).2.2]
      exact hij
    have h4 : Fin.cast hcard.symm i = Fin.cast hcard.symm j := e.injective h3
    exact Fin.cast_injective hcard.symm h4
  · intro j
    have h1 := hmono_e (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    simp only [Fin.val_cast] at h1
    rw [h2]
    exact h1
  · intro j
    have h1 := hdeg_le (Fin.cast hcard.symm j)
    have h2 := (hGspec (Fin.cast hcard.symm j)).2.2
    rw [h2]
    simpa [hcard, Fin.val_cast] using h1

end LS

open scoped BigOperators

namespace LS

def natDegree_le_of_mem_polySpan {k : Type*} [Field k] {m d : ℕ} {f : Fin m → Polynomial k}
    (hdeg : ∀ i, (f i).natDegree ≤ d) {g : Polynomial k} (hg : g ∈ polySpan f) :
    g.natDegree ≤ d := id <| by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hdeg i
  | zero => simp
  | add x y _ _ hx hy => exact le_trans (Polynomial.natDegree_add_le x y) (max_le hx hy)
  | smul a x _ hx => exact le_trans (Polynomial.natDegree_smul_le a x) hx

def lemma_5_4 {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := id <| by
  haveI : FiniteDimensional k ↥(polySpan f) := finite_polySpan f
  obtain ⟨g, hspan, hne, hinj, hmono, hstair⟩ :=
    exists_staggered (polySpan f) d (fun p hp => natDegree_le_of_mem_polySpan hdeg hp)
  exact lemma_5_4_of_staircase' f z hf hdeg hz g
    (fun i => by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hne hinj hstair hmono

def lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := id <| by
  haveI : FiniteDimensional k ↥(polySpan f) := finite_polySpan f
  obtain ⟨g, hspan, hne, hinj, hmono, hstair⟩ :=
    exists_staggered (polySpan f) d (fun p hp => natDegree_le_of_mem_polySpan hdeg hp)
  exact lemma_5_4_strong_of_staircase' f z hf hdeg hz g
    (fun i => by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hne hinj hstair hmono

end LS
end

-- Module LandauSiegel.Mertens
section
open scoped BigOperators

namespace Mertens

open Nat hiding log log_pos
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

variable (N : ℕ)

noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n

noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0

private def sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := id <| by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]

def sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := id <| by
  simp_rw [← log_apply, ← vonMangoldt_mul_zeta, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]

def le_mul_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n := calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    simp [mul_sum, vonMangoldtFun]
    ring_nf
  _ ≥ _ := id <| by
    grw [sum_log_eq_sum_mangoldt, floor_le]
    apply div_nonneg <;> linarith

private def mul_sum_prime_le (x : ℝ) :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by
    rw [sum_prime_eq', mul_sum]
    ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by
    gcongr
    exact lt_floor_add_one _ |>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := id <| by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity

private def sum_log_le' {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
  have h0 : 0 ≤ x := by linarith
  calc
    _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, log x := id <| by
      apply sum_le_sum
      intro n hn
      obtain ⟨ha, hb⟩ := mem_Ioc.mp hn
      exact Real.log_le_log (by positivity) ((Nat.le_floor_iff h0).mp hb)
    _ = (⌊x⌋₊ : ℝ) * log x := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le h0) (Real.log_nonneg hx)

private def sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := id <| by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  grw [mul_sum_prime_le, theta_le_log4_mul_x (by linarith), sum_log_le' hx]
  simp [field]

def sum_log_prime_div_sub_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ primesLE ⌊x⌋₊, log p / p - log x ≤ log 4 := id <| by
  have h := sum_prime_le hx
  rw [sum_prime_eq'] at h
  linarith

end Mertens
end

-- Module LandauSiegel.Lattice
section
namespace LandauSiegel.Lattice

open Finset

noncomputable def Omega (N : ℕ) (p0 : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ)

@[simp] lemma mem_Omega_iff {N : ℕ} {p0 : ℝ} {p : ℕ × ℕ} :
    p ∈ Omega N p0 ↔ p.1 < N ∧ p.2 < N ∧ (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ) := id <| by
  simp only [Omega, mem_filter, mem_product, mem_range, and_assoc]

def mem_Omega {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) (p : ℕ × ℕ) :
    p ∈ Omega N p0 ↔ (p.1 : ℝ) + p0 * (p.2 : ℝ) < (N : ℝ) := id <| by
  rw [mem_Omega_iff]
  constructor
  · intro h; exact h.2.2
  · intro h
    have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have h1 : (p.2 : ℝ) ≤ p0 * (p.2 : ℝ) := by nlinarith
    have hr : (p.1 : ℝ) < (N : ℝ) := by linarith
    have hs : (p.2 : ℝ) < (N : ℝ) := by linarith
    exact ⟨by exact_mod_cast hr, by exact_mod_cast hs, h⟩

def Omega_downward {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p q : ℕ × ℕ}
    (hp : p ∈ Omega N p0) (h1 : q.1 ≤ p.1) (h2 : q.2 ≤ p.2) : q ∈ Omega N p0 := by
  rw [mem_Omega hp0] at hp ⊢
  have : (q.1 : ℝ) + p0 * (q.2 : ℝ) ≤ (p.1 : ℝ) + p0 * (p.2 : ℝ) := id <| by
    have : (q.1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h1
    have : (q.2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
    nlinarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2]
  linarith

noncomputable def colCard (N : ℕ) (p0 : ℝ) (s : ℕ) : ℕ := ⌈(N : ℝ) - p0 * (s : ℝ)⌉₊

def colCard_eq_zero {N s : ℕ} {p0 : ℝ} (h : (N : ℝ) ≤ p0 * (s : ℝ)) :
    colCard N p0 s = 0 := id <| by
  rw [colCard, Nat.ceil_eq_zero]; linarith

def filter_col_eq_colCard {N s : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) (_hs : s < N) :
    (Finset.filter (fun r : ℕ => (r : ℝ) + p0 * (s : ℝ) < (N : ℝ)) (range N))
      = range (colCard N p0 s) := by
  ext r
  rw [mem_filter, mem_range, mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact Nat.lt_ceil.mpr (by linarith)
  · intro h
    have h1 : (r : ℝ) < (N : ℝ) - p0 * (s : ℝ) := Nat.lt_ceil.mp h
    have hc : colCard N p0 s ≤ N := id <| by
      rw [colCard, Nat.ceil_le]
      nlinarith [Nat.cast_nonneg (α := ℝ) s, hp0]
    refine ⟨lt_of_lt_of_le ?_ hc, by linarith⟩
    exact_mod_cast h

noncomputable def J (N : ℕ) (p0 : ℝ) : ℕ := (Omega N p0).card

noncomputable def rSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.1 : ℝ) + 1 / 2)

noncomputable def sSum (N : ℕ) (p0 : ℝ) : ℝ :=
  ∑ p ∈ Omega N p0, ((p.2 : ℝ) - 1 / 2)

def J_eq_sum_colCard {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    J N p0 = ∑ s ∈ range N, colCard N p0 s := id <| by
  rw [J, Omega, card_eq_sum_ones, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← card_filter, filter_col_eq_colCard hp0 (mem_range.mp hs)]
  simp

def sum_col_r (c : ℕ) :
    ∑ r ∈ range c, ((r : ℝ) + 1 / 2) = (c : ℝ) ^ 2 / 2 := id <| by
  induction c with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

def sum_col_s (c s : ℕ) :
    ∑ _r ∈ range c, ((s : ℝ) - 1 / 2) = (c : ℝ) * ((s : ℝ) - 1 / 2) := id <| by
  simp [sum_const, nsmul_eq_mul, mul_sub]

def rSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    rSum N p0 = ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2 := id <| by
  rw [rSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_r]

def sSum_eq {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) :
    sSum N p0 = ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := id <| by
  rw [sSum, Omega, sum_filter, sum_product, Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [← sum_filter, filter_col_eq_colCard hp0 (mem_range.mp hs), sum_col_s, mul_comm]

def fst_add_snd_lt {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p : ℕ × ℕ}
    (hp : p ∈ Omega N p0) : (p.1 : ℝ) + (p.2 : ℝ) < (N : ℝ) := by
  have h := (mem_Omega hp0 p).mp hp
  have h2 : (p.2 : ℝ) ≤ p0 * (p.2 : ℝ) := id <| by
    nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
  linarith

def p0_mul_snd_lt {N : ℕ} {p0 : ℝ} (hp0 : 1 ≤ p0) {p : ℕ × ℕ}
    (hp : p ∈ Omega N p0) : p0 * (p.2 : ℝ) < (N : ℝ) := id <| by
  have h := (mem_Omega hp0 p).mp hp
  have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  linarith

section ScalarCore

variable {N : ℕ} {p0 : ℝ}

def sum_range_id_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := id <| by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

def sum_range_sq_real (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := id <| by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

noncomputable def M (N : ℕ) (p0 : ℝ) : ℕ := ⌈(N : ℝ) / p0⌉₊

def le_p0_mul_M (hp0 : 0 < p0) : (N : ℝ) ≤ p0 * (M N p0 : ℝ) := id <| by
  have h : (N : ℝ) / p0 ≤ (M N p0 : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hp0] at h
  linarith

def p0_mul_M_lt (hp0 : 0 < p0) : p0 * (M N p0 : ℝ) < (N : ℝ) + p0 := by
  have h : (M N p0 : ℝ) < (N : ℝ) / p0 + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) / p0 by positivity)
    simpa [M] using this
  have h' := mul_lt_mul_of_pos_left h hp0
  have h2 : p0 * ((N : ℝ) / p0 + 1) = (N : ℝ) + p0 := id <| by
    field_simp
  linarith

def M_le_N (hp0 : 1 ≤ p0) : M N p0 ≤ N := id <| by
  rw [M, Nat.ceil_le]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

def colCard_eq_zero_of_M_le (hp0 : 1 ≤ p0) {s : ℕ} (hs : M N p0 ≤ s) :
    colCard N p0 s = 0 := id <| by
  apply colCard_eq_zero
  have h1 := le_p0_mul_M (N := N) (p0 := p0) (by linarith : (0:ℝ) < p0)
  have hc : (M N p0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h2 : p0 * (M N p0 : ℝ) ≤ p0 * (s : ℝ) := by nlinarith
  linarith

def p0_mul_lt_of_lt_M (hp0 : 0 < p0) {s : ℕ} (hs : s < M N p0) :
    p0 * (s : ℝ) < (N : ℝ) := by
  have h := p0_mul_M_lt (N := N) (p0 := p0) hp0
  have : (s : ℝ) ≤ (M N p0 : ℝ) - 1 := id <| by
    have : s + 1 ≤ M N p0 := hs
    have : (s : ℝ) + 1 ≤ (M N p0 : ℝ) := by exact_mod_cast this
    linarith
  nlinarith

def j_lower_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤
      (M N p0 : ℝ) * (N : ℝ) - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := id <| by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2, mul_nonneg (mul_nonneg (le_of_lt (show (0:ℝ) < p0 by linarith)) (le_refl (0:ℝ))) le_rfl]

def j_upper_core (hp0 : 1 ≤ p0) (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ))
    (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (M N p0 : ℝ) * ((N : ℝ) + 1) -
        p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) ≤
      ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := id <| by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * p0)]
  nlinarith [h1, h2]

def rSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤
      ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2 / 2 := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hsq : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ)) ^ 2
      = (M N p0 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2)
        + p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) * (2 * (M N p0 : ℝ) - 1) / 6) := by
    have : ∀ s : ℕ, ((N : ℝ) - p0 * (s : ℝ)) ^ 2
        = (N : ℝ) ^ 2 - 2 * (N : ℝ) * p0 * (s : ℝ) + p0 ^ 2 * (s : ℝ) ^ 2 := fun s => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, sum_range_id_real, sum_range_sq_real]
  rw [← Finset.sum_div, hsq, div_le_iff₀ (by positivity : (0:ℝ) < 6 * p0)]
  let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
  have hA0 : 0 ≤ A := by dsimp [A]; linarith
  have hAp : A < p0 := by dsimp [A]; linarith
  by_cases hpn : p0 ≤ (N : ℝ)
  · have hs : p0 ^ 2 ≤ (N : ℝ) ^ 2 :=
      (sq_le_sq₀ hp.le (hp.le.trans hpn)).2 hpn
    have hpcube : p0 ^ 3 ≤ (N : ℝ) ^ 2 * p0 := calc
      p0 ^ 3 = p0 * p0 ^ 2 := by ring
      _ ≤ p0 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs hp.le
      _ = (N : ℝ) ^ 2 * p0 := by ring
    have hAA : |A| ≤ p0 := by rw [abs_of_nonneg hA0]; linarith
    have hA2 : |2 * A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hAm : |A - p0| ≤ p0 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |A * (2 * A - p0) * (A - p0)| ≤ p0 ^ 3 := by
      rw [abs_mul, abs_mul]
      calc
        |A| * |2 * A - p0| * |A - p0| ≤ p0 * p0 * p0 := by
          exact mul_le_mul
            (mul_le_mul hAA hA2 (abs_nonneg _) (by positivity))
            hAm (abs_nonneg _) (by positivity)
        _ = p0 ^ 3 := by ring
    have hB := (abs_le.mp habs).1
    have hcert :
        3 * p0 * ((M N p0 : ℝ) * (N : ℝ) ^ 2 -
          2 * (N : ℝ) * p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) +
          p0 ^ 2 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
            (2 * (M N p0 : ℝ) - 1) / 6)) - (N : ℝ) ^ 3 =
          (2 * A ^ 3 - 3 * A ^ 2 * p0 + A * p0 ^ 2 +
            3 * (N : ℝ) ^ 2 * p0 + (N : ℝ) * p0 ^ 2) / 2 := by
      dsimp [A]
      ring
    nlinarith [sq_nonneg ((N : ℝ) * p0)]
  · have hnp : (N : ℝ) < p0 := lt_of_not_ge hpn
    have hMpos : 0 < M N p0 := id <| by
      by_contra h
      have hzero : M N p0 = 0 := by omega
      rw [hzero] at h1
      norm_num at h1
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
    have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
    have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
    have hM1 : M N p0 = 1 := by omega
    rw [hM1]
    norm_num
    have hsquare : 0 ≤ (N : ℝ) ^ 2 * (p0 - (N : ℝ)) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hnp.le)
    nlinarith [mul_nonneg (sq_nonneg ((N : ℝ))) hp.le]

def sSum_core (hp0 : 1 ≤ p0) (_hN : 1 ≤ N)
    (h1 : (N : ℝ) ≤ p0 * (M N p0 : ℝ)) (h2 : p0 * (M N p0 : ℝ) < (N : ℝ) + p0) :
    ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ))
      ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    linarith
  by_cases hM1 : M N p0 = 1
  · rw [hM1]
    simp only [Finset.Ico_self, Finset.sum_empty]
    positivity
  · have hM2 : 2 ≤ M N p0 := by omega
    have hMnat : 1 ≤ M N p0 := by omega
    have hpn : p0 ≤ (N : ℝ) := by
      by_contra h
      have hnp : (N : ℝ) < p0 := lt_of_not_ge h
      have hlt : p0 * (M N p0 : ℝ) < p0 * 2 := by nlinarith
      have hMltR : (M N p0 : ℝ) < 2 := lt_of_mul_lt_mul_left hlt hp.le
      have hMlt : M N p0 < 2 := by exact_mod_cast hMltR
      omega
    have hsum (c : ℝ) :
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          ((M N p0 : ℝ) - 1) ^ 2 / 2 * c -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) := by
      have hterm : ∀ s : ℕ, ((s : ℝ) - 1 / 2) * (c - p0 * (s : ℝ)) =
          (c + p0 / 2) * (s : ℝ) - p0 * (s : ℝ) ^ 2 - c / 2 := fun s => by ring
      simp only [sum_Ico_eq_sub _ hMnat, hterm, sum_sub_distrib, ← mul_sum,
        sum_const, card_range, nsmul_eq_mul, sum_range_id_real, sum_range_sq_real]
      push_cast
      ring
    have hE0 := hsum (N : ℝ)
    have hE := hsum ((N : ℝ) + 1)
    let A : ℝ := p0 * (M N p0 : ℝ) - (N : ℝ)
    have hA0 : 0 ≤ A := by dsimp [A]; linarith
    have hfac : 0 ≤ 6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2 := by
      nlinarith [sq_nonneg (2 * A - p0), mul_nonneg hn.le hp.le, sq_nonneg p0]
    have hpos1 : 0 ≤ A * (2 * A - p0) ^ 2 := mul_nonneg hA0 (sq_nonneg _)
    have hpos2 : 0 ≤ p0 * (p0 - A) ^ 2 := mul_nonneg hp.le (sq_nonneg _)
    have hpos3 : 0 ≤ ((N : ℝ) - p0) *
        (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hpn) hfac
    have hcert :
        (N : ℝ) ^ 3 - 6 * p0 ^ 2 *
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) =
          (p0 ^ 3 + A * (2 * A - p0) ^ 2 + p0 * (p0 - A) ^ 2 +
            ((N : ℝ) - p0) *
              (6 * A ^ 2 - 6 * A * p0 + 3 * (N : ℝ) * p0 + 2 * p0 ^ 2)) / 2 := by
      dsimp [A]
      ring
    have hmain :
        ((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12) ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * p0 ^ 2)]
      nlinarith [pow_pos hp 3]
    have hMUpper : p0 * ((M N p0 : ℝ) - 1) < (N : ℝ) := by nlinarith
    have hmnonneg : 0 ≤ (M N p0 : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (M N p0 : ℝ) := by exact_mod_cast hMnat
      linarith
    have hsquare : (p0 * ((M N p0 : ℝ) - 1)) * (p0 * ((M N p0 : ℝ) - 1)) ≤
        (N : ℝ) * (N : ℝ) :=
      mul_self_le_mul_self (mul_nonneg hp.le hmnonneg) hMUpper.le
    have hcor : ((M N p0 : ℝ) - 1) ^ 2 / 2 ≤ (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * p0 ^ 2)]
      nlinarith
    calc
      ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) =
          (((M N p0 : ℝ) - 1) ^ 2 / 2 * (N : ℝ) -
            p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) *
              (4 * (M N p0 : ℝ) - 5) / 12)) + ((M N p0 : ℝ) - 1) ^ 2 / 2 := id <| by
        rw [hE]
        ring
      _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
        add_le_add hmain hcor

end ScalarCore

def j_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) := id <| by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp

  have hsplit : J N p0 = ∑ s ∈ range (M N p0), colCard N p0 s := by
    rw [J_eq_sum_colCard hp0]
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      exact colCard_eq_zero_of_M_le hp0 (by omega)
  have hclosed : ∀ c : ℝ,
      ∑ s ∈ range (M N p0), (c - p0 * (s : ℝ))
        = (M N p0 : ℝ) * c - p0 * ((M N p0 : ℝ) * ((M N p0 : ℝ) - 1) / 2) := by
    intro c
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_id_real]
  constructor
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), ((N : ℝ) - p0 * (s : ℝ))
        ≤ ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) :=
      sum_le_sum fun s _ => Nat.le_ceil _
    rw [hclosed] at hle
    push_cast
    linarith [j_lower_core (N := N) (p0 := p0) hp0 h1 h2]
  · rw [hsplit]
    have hle : ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ)
        ≤ ∑ s ∈ range (M N p0), (((N : ℝ) + 1) - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hsM : s < M N p0 := mem_range.mp hs
      have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have : (colCard N p0 s : ℝ) < (N : ℝ) - p0 * (s : ℝ) + 1 := hlt
      linarith
    rw [hclosed] at hle
    push_cast
    linarith [j_upper_core (N := N) (p0 := p0) hp0 h1 h2]

def rSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 := id <| by
  have hp : (0 : ℝ) < p0 := by linarith
  rw [rSum_eq hp0]

  have hsplit : ∑ s ∈ range N, (colCard N p0 s : ℝ) ^ 2 / 2
      = ∑ s ∈ range (M N p0), (colCard N p0 s : ℝ) ^ 2 / 2 := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      norm_num
  rw [hsplit]
  refine le_trans (rSum_core (N := N) (p0 := p0) hp0 hN
    (le_p0_mul_M (N := N) (p0 := p0) hp) (p0_mul_M_lt (N := N) (p0 := p0) hp)) ?_
  refine sum_le_sum fun s hs => ?_
  have hsM : s < M N p0 := mem_range.mp hs
  have hge : (0 : ℝ) ≤ (N : ℝ) - p0 * (s : ℝ) := by
    linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
  have hc : (N : ℝ) - p0 * (s : ℝ) ≤ (colCard N p0 s : ℝ) := Nat.le_ceil _
  have : ((N : ℝ) - p0 * (s : ℝ)) ^ 2 ≤ (colCard N p0 s : ℝ) ^ 2 := by nlinarith
  linarith

def sSum_bound {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) := by
  have hp : (0 : ℝ) < p0 := by linarith
  have h1 := le_p0_mul_M (N := N) (p0 := p0) hp
  have h2 := p0_mul_M_lt (N := N) (p0 := p0) hp
  have hMpos : 0 < M N p0 := by
    by_contra h
    have hzero : M N p0 = 0 := by omega
    rw [hzero] at h1
    norm_num at h1
    have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    linarith
  rw [sSum_eq hp0]
  have hsplit : ∑ s ∈ range N, ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) =
      ∑ s ∈ range (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
    refine (sum_subset ?_ ?_).symm
    · exact range_subset_range.mpr (M_le_N hp0)
    · intro x hx hxn
      rw [mem_range] at hx hxn
      rw [colCard_eq_zero_of_M_le hp0 (by omega)]
      simp
  rw [hsplit]
  have hrange : range (M N p0) = insert 0 (Finset.Ico 1 (M N p0)) := by
    ext s
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange, sum_insert (by simp)]
  calc
    (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) +
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) ≤
        ∑ s ∈ Finset.Ico 1 (M N p0), ((s : ℝ) - 1 / 2) * (colCard N p0 s : ℝ) := by
      have hz : (((0 : ℕ) : ℝ) - 1 / 2) * (colCard N p0 0 : ℝ) ≤ 0 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (colCard N p0 0)]
      linarith
    _ ≤ ∑ s ∈ Finset.Ico 1 (M N p0),
          ((s : ℝ) - 1 / 2) * ((N : ℝ) + 1 - p0 * (s : ℝ)) := by
      refine sum_le_sum fun s hs => ?_
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsM : s < M N p0 := (mem_Ico.mp hs).2
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hfactor : 0 ≤ (s : ℝ) - 1 / 2 := by linarith
      have hge : 0 ≤ (N : ℝ) - p0 * (s : ℝ) := by
        linarith [p0_mul_lt_of_lt_M (N := N) (p0 := p0) hp hsM]
      have hlt := Nat.ceil_lt_add_one hge
      have hc : (colCard N p0 s : ℝ) ≤ (N : ℝ) + 1 - p0 * (s : ℝ) := id <| by
        dsimp only [colCard]
        linarith
      exact mul_le_mul_of_nonneg_left hc hfactor
    _ ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
      sSum_core hp0 hN h1 h2

def lemma_lattice {N : ℕ} {p0 : ℝ} (hN : 1 ≤ N) (hp0 : 1 ≤ p0) :
    (N : ℝ) ^ 2 / (2 * p0) ≤ (J N p0 : ℝ) ∧
      (J N p0 : ℝ) ≤ ((N : ℝ) + p0 + 1) ^ 2 / (2 * p0) ∧
      (N : ℝ) ^ 3 / (6 * p0) ≤ rSum N p0 ∧
      sSum N p0 ≤ (N : ℝ) ^ 3 / (6 * p0 ^ 2) + (N : ℝ) ^ 2 / (2 * p0 ^ 2) :=
  ⟨(j_bound hN hp0).1, (j_bound hN hp0).2, rSum_bound hN hp0, sSum_bound hN hp0⟩

end LandauSiegel.Lattice
end

-- Module LandauSiegel.Theorem5_2
section
open scoped BigOperators
open Finset

namespace LandauSiegel

set_option maxHeartbeats 2000000 in
def absD (D : ℤ) : ℝ := |(D : ℝ)|

set_option maxHeartbeats 2000000 in
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  D ≠ 0 ∧ D ≠ 1 ∧
    ((D % 4 = 1 ∧ Squarefree D) ∨
      ∃ m : ℤ, D = 4 * m ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ Squarefree m)

set_option maxHeartbeats 2000000 in
def three_le_absD {D : ℤ} (hD : IsFundamentalDiscriminant D) : 3 ≤ absD D := by
  obtain ⟨h0, h1, hcase⟩ := hD
  have h3 : (3 : ℤ) ≤ |D| := by
    by_contra hcon
    have h2 : |D| ≤ 2 := by omega
    have hmem : D = -2 ∨ D = -1 ∨ D = 0 ∨ D = 1 ∨ D = 2 := id <| by
      have h' := abs_le.mp h2
      omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
    · exact h0 rfl
    · exact h1 rfl
    · rcases hcase with ⟨h, -⟩ | ⟨m, hm, -, -⟩
      · norm_num at h
      · omega
  calc (3 : ℝ) ≤ ((|D| : ℤ) : ℝ) := by exact_mod_cast h3
    _ = absD D := by simp [absD]

set_option maxHeartbeats 2000000 in
def kroneckerPrime (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then
    (if Even D then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1)
  else jacobiSym D p

set_option maxHeartbeats 2000000 in
noncomputable def primeSum (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (range (N + 1)).filter Nat.Prime, f p

set_option maxHeartbeats 2000000 in
noncomputable def inertSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p ↦ if kroneckerPrime D p = -1 then Real.log p / p else 0) N

set_option maxHeartbeats 2000000 in
noncomputable def inertSumGe (D : ℤ) (p₀ : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ ((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ ↦ p₀ ≤ (p : ℝ)),
    if kroneckerPrime D p = -1 then Real.log p / p else 0

set_option maxHeartbeats 2000000 in
noncomputable def mfun (x : ℝ) : ℝ :=
  primeSum (fun p ↦ Real.log p / p) ⌊x⌋₊ - Real.log x

set_option maxHeartbeats 2000000 in
def chebyshev_theta (N : ℕ) :
    primeSum (fun p ↦ Real.log p) N ≤ (N : ℝ) * Real.log 4 := by
  have h : primeSum (fun p => Real.log p) N = Chebyshev.theta (N : ℝ) := id <| by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, primeSum]
  rw [h]
  calc Chebyshev.theta (N : ℝ) ≤ Real.log 4 * (N : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
    _ = (N : ℝ) * Real.log 4 := by ring

set_option maxHeartbeats 2000000 in
def mertens_upper {N : ℕ} (hN : 1 ≤ N) :
    primeSum (fun p ↦ Real.log p / p) N ≤ Real.log (4 * (N : ℝ)) := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := Mertens.sum_log_prime_div_sub_le hNR
  simp only [Nat.floor_natCast] at h
  calc
    primeSum (fun p ↦ Real.log p / p) N
        = ∑ p ∈ Nat.primesLE N, Real.log p / p := by
          rw [primeSum, ← Nat.primesLE_eq_filter_range]
    _ ≤ Real.log (N : ℝ) + Real.log 4 := by linarith
    _ = Real.log (4 * (N : ℝ)) := id <| by
      rw [Real.log_mul (by norm_num) hNpos.ne']
      ring

set_option maxHeartbeats 2000000 in
def mfun_add_log_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.log x + mfun x := by
  have h : 0 ≤ primeSum (fun p => Real.log p / p) ⌊x⌋₊ := by
    refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have h2 : (2 : ℕ) ≤ p := hp.2.two_le
    have h1 : (1 : ℝ) ≤ (p : ℝ) := id <| by
      have : (1 : ℕ) ≤ p := le_trans (by norm_num) h2
      exact_mod_cast this
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  simp only [mfun]
  linarith

set_option maxHeartbeats 2000000 in
def mfun_le_log4 {x : ℝ} (hx : 1 ≤ x) : mfun x ≤ Real.log 4 := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hm := mertens_upper (N := ⌊x⌋₊) hfloor
  have hfl : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
  have hstep : primeSum (fun p => Real.log p / p) ⌊x⌋₊ ≤ Real.log (4 * x) := by
    refine le_trans hm (Real.log_le_log (by positivity) ?_)
    nlinarith
  have hlog : Real.log (4 * x) - Real.log x = Real.log 4 := id <| by
    rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
    ring
  simp only [mfun]
  linarith

set_option maxHeartbeats 2000000 in
def inertSum_le_inertSumGe_add {D : ℤ} {N : ℕ} {p₀ : ℝ} :
    inertSum D N ≤ inertSumGe D p₀ N + (mfun p₀ + Real.log p₀) := by
  classical
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hi : inertSum D N = ∑ p ∈ s, (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSum, primeSum, hs]
  have hge : inertSumGe D p₀ N
      = ∑ p ∈ s.filter (fun p : ℕ => p₀ ≤ (p : ℝ)),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0) := by
    simp only [inertSumGe, hs]
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun p : ℕ => p₀ ≤ (p : ℝ))
    (f := fun p => if kroneckerPrime D p = -1 then Real.log p / p else 0)
  have hB : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
        (if kroneckerPrime D p = -1 then Real.log p / p else 0)
      ≤ primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ := by
    have h1 : ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))),
          (if kroneckerPrime D p = -1 then Real.log p / p else 0)
        ≤ ∑ p ∈ s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ))), Real.log p / p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : p.Prime := by
        rw [Finset.mem_filter, hs, Finset.mem_filter] at hp
        exact hp.1.2
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (by positivity)
    refine le_trans h1 ?_
    have hsub : s.filter (fun p : ℕ => ¬ (p₀ ≤ (p : ℝ)))
        ⊆ (range (⌊p₀⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hps, hlt⟩ := hp
      rw [Finset.mem_filter] at hps
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hps.2⟩
      have hple : (p : ℝ) ≤ p₀ := by
        have : (p : ℝ) < p₀ := not_le.mp hlt
        linarith
      have := Nat.le_floor hple
      omega
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    rw [Finset.mem_filter] at hp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_le)) (by positivity)
  have hB2 : primeSum (fun p => Real.log p / p) ⌊p₀⌋₊ = mfun p₀ + Real.log p₀ := id <| by
    simp only [mfun, primeSum]
    ring
  rw [hi, hge]
  linarith [hsplit, hB, hB2]

set_option maxHeartbeats 2000000 in
def log_product_prime_sum_le {M : ℤ} (hM : M ≠ 0) (N : ℕ) :
    (∑ p ∈ (range (N + 1)).filter Nat.Prime,
      (padicValNat p M.natAbs : ℝ) * Real.log p) ≤ Real.log |(M : ℝ)| := by
  set s := (range (N + 1)).filter Nat.Prime with hs
  have hcast : ((M.natAbs : ℕ) : ℝ) = |(M : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hfac : ∀ p ∈ s, (padicValNat p M.natAbs : ℝ) = (M.natAbs.factorization p : ℝ) := by
    intro p hp
    rw [Nat.factorization_def _ (Finset.mem_filter.mp hp).2]
  have hstep0 : ∑ p ∈ s, (padicValNat p M.natAbs : ℝ) * Real.log p
      = ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p :=
    Finset.sum_congr rfl fun p hp => by rw [hfac p hp]
  have hstep1 : ∑ p ∈ s, (M.natAbs.factorization p : ℝ) * Real.log p
      = ∑ p ∈ s ∩ M.natAbs.factorization.support,
          (M.natAbs.factorization p : ℝ) * Real.log p := by
    refine (Finset.sum_subset (Finset.inter_subset_left) ?_).symm
    intro x hx hxnot
    have hx0 : M.natAbs.factorization x = 0 := by
      by_contra h
      exact hxnot (Finset.mem_inter.mpr ⟨hx, Finsupp.mem_support_iff.mpr h⟩)
    rw [hx0]
    simp
  rw [hstep0, hstep1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right) ?_) ?_
  · intro p hp hpnot
    have hpp : p.Prime := id <| by
      rw [Nat.support_factorization] at hp
      exact Nat.prime_of_mem_primeFactors hp
    have h1 : (0 : ℝ) ≤ (M.natAbs.factorization p : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    positivity
  · rw [← hcast, Real.log_nat_eq_sum_factorization, Finsupp.sum]

set_option maxHeartbeats 2000000 in
noncomputable def Omega (N : ℕ) (p₀ : ℝ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter
    (fun q : ℕ × ℕ ↦ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ))

set_option maxHeartbeats 2000000 in
noncomputable def J (N : ℕ) (p₀ : ℝ) : ℕ := (Omega N p₀).card

set_option maxHeartbeats 2000000 in
noncomputable def rBareSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, (q.1 : ℝ)

set_option maxHeartbeats 2000000 in
noncomputable def rSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.1 : ℝ) + 1 / 2)

set_option maxHeartbeats 2000000 in
noncomputable def sSum (N : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ q ∈ Omega N p₀, ((q.2 : ℝ) - 1 / 2)

set_option maxHeartbeats 2000000 in
def mem_Omega_iff {N : ℕ} {p₀ : ℝ} {q : ℕ × ℕ} :
    q ∈ Omega N p₀ ↔
      q.1 < N ∧ q.2 < N ∧ (q.1 : ℝ) + p₀ * (q.2 : ℝ) < (N : ℝ) := id <| by
  simp [Omega, and_assoc]

set_option maxHeartbeats 2000000 in
def Omega_mem_totalDegree {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : q.1 + q.2 < N := by
  rw [mem_Omega_iff] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hq2 : (q.2 : ℝ) ≤ p₀ * (q.2 : ℝ) := id <| by
    have h0 : (0 : ℝ) ≤ (q.2 : ℝ) := by positivity
    nlinarith
  have : ((q.1 + q.2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
  exact_mod_cast this

set_option maxHeartbeats 2000000 in
def Omega_mem_wDegree {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    {q : ℕ × ℕ} (hq : q ∈ Omega N p₀) : p₀ * (q.2 : ℝ) < N := id <| by
  rw [mem_Omega_iff] at hq
  have h1 : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
  linarith [hq.2.2]

set_option maxHeartbeats 2000000 in
def lemma_5_3 {N : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 1 ≤ p₀) :
    (N : ℝ) ^ 2 / (2 * p₀) ≤ (J N p₀ : ℝ) ∧
      (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) ∧
      (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀ ∧
      sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2) := id <| by
  exact Lattice.lemma_lattice hN hp₀

set_option maxHeartbeats 2000000 in
noncomputable def polySpan {k : Type*} [Field k] {m : ℕ}
    (f : Fin m → Polynomial k) : Submodule k (Polynomial k) :=
  Submodule.span k (Set.range f)

set_option maxHeartbeats 2000000 in
def lemma_5_4 {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, max ((Polynomial.rootMultiplicity (z i) (f i) : ℤ) -
        (Module.finrank k (polySpan f) : ℤ) + 1) 0) ≤
      (Module.finrank k (polySpan f) : ℤ) *
        ((d : ℤ) - (Module.finrank k (polySpan f) : ℤ) + 1) := id <| by
  exact LS.lemma_5_4 f z hf hdeg hz

set_option maxHeartbeats 2000000 in
def lemma_5_4_strong {k : Type*} [Field k] [CharZero k] {m d : ℕ}
    (f : Fin m → Polynomial k) (z : Fin m → k)
    (hf : ∀ i, f i ≠ 0) (hdeg : ∀ i, (f i).natDegree ≤ d)
    (hz : Function.Injective z) :
    (∑ i : Fin m, (Polynomial.rootMultiplicity (z i) (f i) : ℤ)) ≤
      (Module.finrank k (polySpan f) : ℤ) * (d : ℤ) +
        ((Module.finrank k (polySpan f) : ℤ) - 1) *
          ((m : ℤ) - (Module.finrank k (polySpan f) : ℤ)) := id <| by
  exact LS.lemma_5_4_strong f z hf hdeg hz

set_option maxHeartbeats 2000000 in
noncomputable def sizeO (D : ℤ) (A : ℤ√D) : ℝ :=
  |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D)

set_option maxHeartbeats 2000000 in
def absDInt (D : ℤ) : ℤ := (D.natAbs : ℤ)

set_option maxHeartbeats 2000000 in
noncomputable def coeffO (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  ((r.descFactorial ℓ : ℕ) : ℤ√D) * A ^ (r - ℓ) * (star A) ^ s

set_option maxHeartbeats 2000000 in
def tracePair (D : ℤ) (A B : ℤ√D) : ℤ :=
  2 * (A.re * B.re + absDInt D * A.im * B.im)

set_option maxHeartbeats 2000000 in
noncomputable def gramMatrix (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' ↦ ∑ k : Fin L × Fin N,
    tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
      (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2))

set_option maxHeartbeats 2000000 in
noncomputable def bigM (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : ℤ :=
  (gramMatrix D N L Ω Z).det

set_option maxHeartbeats 2000000 in
noncomputable def embC (D : ℤ) (A : ℤ√D) : ℂ :=
  if 0 ≤ D then
    (((A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D) : ℝ) : ℂ)
  else
    (A.re : ℂ) + (A.im : ℂ) * ((Real.sqrt (absD D) : ℝ) * Complex.I)

set_option maxHeartbeats 2000000 in
noncomputable def vVecC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N × Fin 2) : ℂ :=
  if k.2.2 = 0 then
    embC D (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1))
  else
    embC D (star (coeffO D j.1.1 j.1.2 k.1 (Z k.2.1)))

set_option maxHeartbeats 2000000 in
noncomputable def gramC (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ))
    (Z : Fin N → ℤ√D) : Matrix ↥Ω ↥Ω ℂ :=
  Matrix.of fun j j' ↦ ∑ k,
    vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k)

set_option maxHeartbeats 2000000 in
def bigM_eq_det_gramC {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (N L : ℕ) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D) :
    (bigM D N L Ω Z : ℂ) = (gramC D N L Ω Z).det := id <| by

  obtain ⟨-, -⟩ := hD
  have hs : Real.sqrt (absD D) * Real.sqrt (absD D) = absD D :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hcast : ((absDInt D : ℤ) : ℝ) = absD D := by
    simp [absDInt, absD, Nat.cast_natAbs]

  have hmul : ∀ A B : ℤ√D,
      ((tracePair D A B : ℤ) : ℂ) =
        embC D A * starRingEnd ℂ (embC D B) +
          embC D (star A) * starRingEnd ℂ (embC D (star B)) := by
    intro A B
    by_cases h : 0 ≤ D
    · apply Complex.ext
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_pos h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
    · apply Complex.ext
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        linear_combination (-(2 * (A.im : ℝ) * (B.im : ℝ))) * hs
      · simp [embC, if_neg h, Zsqrtd.re_star, Zsqrtd.im_star, tracePair, hcast]
        ring

  have hstep : ∀ (j j' : ↥Ω),
      (∑ k : Fin L × Fin N, ((tracePair D (coeffO D j.1.1 j.1.2 k.1 (Z k.2))
        (coeffO D j'.1.1 j'.1.2 k.1 (Z k.2)) : ℤ) : ℂ))
      = ∑ k : Fin L × Fin N × Fin 2,
          vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := by
    intro j j'
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : vVecC D N L Ω Z j (a, b, 0) =
        embC D (coeffO D j.1.1 j.1.2 a (Z b)) := by simp [vVecC]
    have h0' : vVecC D N L Ω Z j' (a, b, 0) =
        embC D (coeffO D j'.1.1 j'.1.2 a (Z b)) := by simp [vVecC]
    have h1 : vVecC D N L Ω Z j (a, b, 1) =
        embC D (star (coeffO D j.1.1 j.1.2 a (Z b))) := by simp [vVecC]
    have h1' : vVecC D N L Ω Z j' (a, b, 1) =
        embC D (star (coeffO D j'.1.1 j'.1.2 a (Z b))) := by simp [vVecC]
    rw [h0, h0', h1, h1']
    exact hmul _ _
  have hmat : (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) = gramC D N L Ω Z := by
    ext j j'
    simp only [Matrix.map_apply, gramMatrix, gramC, Matrix.of_apply, Int.coe_castRingHom]
    push_cast
    exact hstep j j'
  show ((gramMatrix D N L Ω Z).det : ℂ) = (gramC D N L Ω Z).det
  rw [show ((gramMatrix D N L Ω Z).det : ℂ)
      = (Int.castRingHom ℂ) (gramMatrix D N L Ω Z).det from rfl]
  rw [RingHom.map_det]
  rw [show (Int.castRingHom ℂ).mapMatrix (gramMatrix D N L Ω Z)
      = (gramMatrix D N L Ω Z).map (Int.castRingHom ℂ) from rfl, hmat]

namespace Theorem5_2

set_option maxHeartbeats 2000000 in
noncomputable def evalBound (D : ℤ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4)

set_option maxHeartbeats 2000000 in
def SmallEvaluations (D : ℤ) {N : ℕ} (Z : Fin N → ℤ√D) : Prop :=
  ∀ i, ‖embC D (Z i)‖ ≤ evalBound D N ∧
    ‖embC D (star (Z i))‖ ≤ evalBound D N

section Parameters

variable (D : ℤ) (N L : ℕ) (p₀ : ℝ)
variable (Ω : Finset (ℕ × ℕ))
variable (Z : Fin N → ℤ√D)

set_option maxHeartbeats 2000000 in
def two_le_N (hD : IsFundamentalDiscriminant D)
    (hND : Real.sqrt (absD D) ≤ (N : ℝ)) : 2 ≤ N := by
  have h3 : 3 ≤ absD D := three_le_absD hD
  have hs : Real.sqrt 3 ≤ (N : ℝ) := le_trans (Real.sqrt_le_sqrt h3) hND
  have h1 : (1 : ℝ) < (N : ℝ) := by
    have h13 : (1 : ℝ) < Real.sqrt 3 := id <| by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h1' : 1 < N := by exact_mod_cast h1
  omega

set_option maxHeartbeats 2000000 in
def exists_small_set (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) :
    ∃ S : Finset (ℤ√D), S.card = N ∧
      ∀ A ∈ S, sizeO D A ≤ evalBound D N := id <| by



  have hDpos : 0 < absD D := by
    have h3 := three_le_absD hD
    linarith
  set r : ℝ := (absD D) ^ ((1 : ℝ) / 4) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hDpos _
  have hrr : r * r = Real.sqrt (absD D) := by
    have key : absD D ^ ((1 : ℝ) / 4) * absD D ^ ((1 : ℝ) / 4) = absD D ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hDpos]
      norm_num
    rw [hr, key, ← Real.sqrt_eq_rpow]
  set M : ℕ := ⌊Real.sqrt (N : ℝ) * r⌋₊ with hM
  set K : ℕ := ⌊Real.sqrt (N : ℝ) / r⌋₊ with hK
  set f : ℕ × ℕ → ℤ√D := fun p => (⟨((p.1 : ℤ)), ((p.2 : ℤ))⟩ : ℤ√D) with hf
  have hfinj : Function.Injective f := by
    intro p q hpq
    have h1 : ((p.1 : ℤ)) = ((q.1 : ℤ)) := by
      have := congrArg Zsqrtd.re hpq
      simpa [hf] using this
    have h2 : ((p.2 : ℤ)) = ((q.2 : ℤ)) := by
      have := congrArg Zsqrtd.im hpq
      simpa [hf] using this
    have h1' : p.1 = q.1 := by exact_mod_cast h1
    have h2' : p.2 = q.2 := by exact_mod_cast h2
    exact Prod.ext h1' h2'
  set T : Finset (ℤ√D) := ((Finset.range (M + 1)) ×ˢ (Finset.range (K + 1))).image f with hT
  have hTcard : T.card = (M + 1) * (K + 1) := by
    rw [hT, Finset.card_image_of_injective _ hfinj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have hMle : Real.sqrt (N : ℝ) * r ≤ (M : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) * r)
    have h2 : Real.sqrt (N : ℝ) * r < (M : ℝ) + 1 := by rw [hM]; exact h
    linarith
  have hKle : Real.sqrt (N : ℝ) / r ≤ (K : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (N : ℝ) / r)
    have h2 : Real.sqrt (N : ℝ) / r < (K : ℝ) + 1 := by rw [hK]; exact h
    linarith
  have hNle : N ≤ (M + 1) * (K + 1) := by
    have hprod : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) := by
      have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hsplit : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
          = (Real.sqrt (N : ℝ) * r) * (Real.sqrt (N : ℝ) / r) := by
        field_simp
      rw [hsq, hsplit]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]; exact hMle
      · rw [show ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 by push_cast; ring]; exact hKle
    exact_mod_cast hprod
  obtain ⟨S, hST, hScard⟩ :=
    Finset.exists_subset_card_eq (s := T) (n := N) (by rw [hTcard]; exact hNle)
  refine ⟨S, hScard, ?_⟩
  intro A hA
  have hAT : A ∈ T := hST hA
  rw [hT, Finset.mem_image] at hAT
  obtain ⟨p, hp, rfl⟩ := hAT
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have hp1 : p.1 ≤ M := Nat.lt_succ_iff.mp hp.1
  have hp2 : p.2 ≤ K := Nat.lt_succ_iff.mp hp.2
  have hsize : sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := by
    have hre : (f p).re = (p.1 : ℤ) := rfl
    have him : (f p).im = (p.2 : ℤ) := rfl
    rw [sizeO, hre, him]
    have h1 : |((((p.1 : ℤ)) : ℝ))| = (p.1 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : |((((p.2 : ℤ)) : ℝ))| = (p.2 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [h1, h2]
    have hp1' : (p.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp1
    have hp2' : (p.2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp2
    have hs : (0 : ℝ) ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hp2' hs]
  have hMcast : ((M : ℝ)) = ((⌊Real.sqrt (N : ℝ) * r⌋₊ : ℕ) : ℝ) := by rw [hM]
  have hKcast : ((K : ℝ)) = ((⌊Real.sqrt (N : ℝ) / r⌋₊ : ℕ) : ℝ) := by rw [hK]
  have hMle' : (M : ℝ) ≤ Real.sqrt (N : ℝ) * r := by
    rw [hMcast]
    exact Nat.floor_le (by positivity)
  have hKle' : (K : ℝ) ≤ Real.sqrt (N : ℝ) / r := by
    rw [hKcast]
    exact Nat.floor_le (by positivity)
  have hfinal : (Real.sqrt (N : ℝ) * r) + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D)
      = 2 * Real.sqrt (N : ℝ) * r := by
    rw [← hrr]
    field_simp
    ring
  calc sizeO D (f p) ≤ (M : ℝ) + (K : ℝ) * Real.sqrt (absD D) := hsize
    _ ≤ Real.sqrt (N : ℝ) * r + (Real.sqrt (N : ℝ) / r) * Real.sqrt (absD D) := by
        linarith [mul_le_mul_of_nonneg_right hKle' (Real.sqrt_nonneg (absD D))]
    _ = 2 * Real.sqrt (N : ℝ) * r := hfinal
    _ = evalBound D N := by simp [evalBound, hr]

set_option maxHeartbeats 2000000 in
def zbound_size (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hZ : Function.Injective Z)
    (hmin : ∀ (i : Fin N) (A : ℤ√D), (∀ i', A ≠ Z i') → sizeO D (Z i) ≤ sizeO D A) :
    ∀ i, sizeO D (Z i) ≤ evalBound D N := id <| by




  obtain ⟨S, hScard, hSsize⟩ := exists_small_set D N hD hN
  set U : Finset (ℤ√D) := Finset.univ.image Z with hU
  have hUcard : U.card = N := by
    rw [hU, Finset.card_image_of_injective _ hZ, Finset.card_univ, Fintype.card_fin]
  have hmemU : ∀ i : Fin N, Z i ∈ U := fun i => by
    rw [hU]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  by_cases hSsub : S ⊆ U
  · have hSU : S = U := Finset.eq_of_subset_of_card_le hSsub (by rw [hUcard, hScard])
    intro i
    exact hSsize (Z i) (by rw [hSU]; exact hmemU i)
  · obtain ⟨A, hAS, hAU⟩ := Finset.not_subset.mp hSsub
    intro i
    have hAi : ∀ i' : Fin N, A ≠ Z i' := by
      intro i' hEq
      exact hAU (hEq ▸ hmemU i')
    exact le_trans (hmin i A hAi) (hSsize A hAS)

set_option maxHeartbeats 2000000 in
def zbound (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hZ : Function.Injective Z)
    (hmin : ∀ (i : Fin N) (A : ℤ√D), (∀ i', A ≠ Z i') → sizeO D (Z i) ≤ sizeO D A) :
    SmallEvaluations D Z := id <| by


  have hnorm : ∀ A : ℤ√D, ‖embC D A‖ ≤ sizeO D A := by
    intro A
    rw [embC]
    split_ifs with hD0
    · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, sizeO]
      calc |(A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D)|
          ≤ |(A.re : ℝ)| + |(A.im : ℝ) * Real.sqrt (absD D)| := abs_add_le _ _
        _ = |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D) := by
            rw [abs_mul, abs_of_nonneg hs]
    · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
      rw [sizeO]
      refine le_trans (norm_add_le _ _) ?_
      simp [Complex.norm_intCast, abs_of_nonneg hs]
  have hstar : ∀ A : ℤ√D, sizeO D (star A) = sizeO D A := fun A => by
    simp [sizeO, Zsqrtd.re_star, Zsqrtd.im_star]
  intro i
  have hmem : sizeO D (Z i) ≤ evalBound D N := zbound_size D N Z hD hN hZ hmin i
  refine ⟨le_trans (hnorm _) hmem, le_trans (hnorm _) ?_⟩
  rw [hstar]
  exact hmem

section ArchimedeanInfrastructure

set_option maxHeartbeats 2000000 in
noncomputable def vLp (j : ↥Ω) : EuclideanSpace ℂ (Fin L × Fin N × Fin 2) :=
  WithLp.toLp 2 (vVecC D N L Ω Z j)

set_option maxHeartbeats 2000000 in
def ofLp_vLp (j : ↥Ω) : (vLp D N L Ω Z j).ofLp = vVecC D N L Ω Z j := rfl

set_option maxHeartbeats 2000000 in
def inner_vLp (j j' : ↥Ω) :
    inner ℂ (vLp D N L Ω Z j') (vLp D N L Ω Z j)
      = ∑ k, vVecC D N L Ω Z j k * starRingEnd ℂ (vVecC D N L Ω Z j' k) := id <| by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, ofLp_vLp]

set_option maxHeartbeats 2000000 in
def gramC_eq_transpose_gram :
    gramC D N L Ω Z = (Matrix.gram ℂ (vLp D N L Ω Z)).transpose := id <| by
  ext j j'
  simp [gramC, Matrix.gram_apply, inner_vLp]

set_option maxHeartbeats 2000000 in
def re_det_gramC_nonneg : 0 ≤ (gramC D N L Ω Z).det.re := id <| by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_nonneg (𝕜 := ℂ) (vLp D N L Ω Z)

set_option maxHeartbeats 2000000 in
def re_det_gramC_le_prod :
    (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 := id <| by
  rw [gramC_eq_transpose_gram, Matrix.det_transpose]
  exact Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℂ) (vLp D N L Ω Z)

set_option maxHeartbeats 2000000 in
def norm_sq_vLp (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 = ∑ k, ‖vVecC D N L Ω Z j k‖ ^ 2 := id <| by
  rw [vLp, PiLp.norm_sq_eq_of_L2]

set_option maxHeartbeats 2000000 in
def bigM_re_eq (hD : IsFundamentalDiscriminant D) :
    (bigM D N L Ω Z : ℝ) = (gramC D N L Ω Z).det.re := id <| by
  have h := congrArg Complex.re (bigM_eq_det_gramC hD N L Ω Z)
  simpa using h

set_option maxHeartbeats 2000000 in
def abs_bigM_eq_det_re (hD : IsFundamentalDiscriminant D) :
    |(bigM D N L Ω Z : ℝ)| = (gramC D N L Ω Z).det.re := id <| by
  rw [bigM_re_eq D N L Ω Z hD, abs_of_nonneg (re_det_gramC_nonneg D N L Ω Z)]

namespace RowBound

set_option maxHeartbeats 2000000 in
noncomputable def embCHom (D : ℤ) : ℤ√D →+* ℂ :=
  if hD : 0 ≤ D then
    Zsqrtd.lift ⟨(((Real.sqrt (absD D) : ℝ)) : ℂ), by
      have h0 : 0 ≤ absD D := abs_nonneg _
      have h : Real.sqrt (absD D) * Real.sqrt (absD D) = (D : ℝ) := by
        rw [Real.mul_self_sqrt h0, absD, abs_of_nonneg]
        exact_mod_cast hD
      have h' := congrArg ((↑) : ℝ → ℂ) h
      simpa using h'⟩
  else
    Zsqrtd.lift ⟨(Real.sqrt (absD D) : ℂ) * Complex.I, by
      have hlt : (D : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hD
      have habs : ((D : ℝ)) = -(absD D) := by
        rw [absD, abs_of_neg hlt]; ring
      have h0 : 0 ≤ absD D := abs_nonneg _
      have hsq : (Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ) = ((absD D : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      have hI : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      calc (Real.sqrt (absD D) : ℂ) * Complex.I * ((Real.sqrt (absD D) : ℂ) * Complex.I)
          = ((Real.sqrt (absD D) : ℂ) * (Real.sqrt (absD D) : ℂ)) * (Complex.I * Complex.I) := id <| by
            ring
        _ = -(((absD D : ℝ)) : ℂ) := by rw [hsq, hI]; ring
        _ = (((D : ℝ)) : ℂ) := by rw [habs]; push_cast; ring
        _ = ((D : ℤ) : ℂ) := by push_cast; ring⟩

set_option maxHeartbeats 2000000 in
def embCHom_apply (D : ℤ) (A : ℤ√D) :
    embCHom D A = (A.re : ℂ) + (A.im : ℂ) *
      (if 0 ≤ D then ((Real.sqrt (absD D) : ℝ) : ℂ)
       else (Real.sqrt (absD D) : ℂ) * Complex.I) := id <| by
  by_cases h : 0 ≤ D
  · simp only [embCHom, dif_pos h, if_pos h, Zsqrtd.lift_apply_apply]
    try push_cast
    try ring
  · simp only [embCHom, dif_neg h, if_neg h, Zsqrtd.lift_apply_apply]
    try ring

set_option maxHeartbeats 2000000 in
def embC_eq (D : ℤ) (A : ℤ√D) : embC D A = embCHom D A := id <| by
  rw [embCHom_apply]
  by_cases h : 0 ≤ D
  · rw [embC, if_pos h, if_pos h]; try push_cast; try ring
  · rw [embC, if_neg h, if_neg h]; try ring

set_option maxHeartbeats 2000000 in
def embC_mul (D : ℤ) (A B : ℤ√D) :
    embC D (A * B) = embC D A * embC D B := id <| by
  rw [embC_eq, embC_eq, embC_eq, map_mul]

set_option maxHeartbeats 2000000 in
def embC_pow (D : ℤ) (A : ℤ√D) (n : ℕ) : embC D (A ^ n) = embC D A ^ n := id <| by
  rw [embC_eq, embC_eq, map_pow]

set_option maxHeartbeats 2000000 in
def embC_natCast (D : ℤ) (n : ℕ) : embC D (n : ℤ√D) = (n : ℂ) := id <| by
  rw [embC_eq, map_natCast]

set_option maxHeartbeats 2000000 in
def norm_embC_coeffO_le {D : ℤ} {x : ℝ} (hx : 1 ≤ x) {A B : ℤ√D}
    (hA : ‖embC D A‖ ≤ x) (hB : ‖embC D B‖ ≤ x) (c u v : ℕ) :
    ‖embC D ((c : ℤ√D) * A ^ u * B ^ v)‖ ≤ (c : ℝ) * x ^ (u + v) := id <| by
  rw [embC_mul, embC_mul, embC_pow, embC_pow, embC_natCast]
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have h1 : ‖embC D A‖ ^ u ≤ x ^ u := pow_le_pow_left₀ (norm_nonneg _) hA u
  have h2 : ‖embC D B‖ ^ v ≤ x ^ v := pow_le_pow_left₀ (norm_nonneg _) hB v
  have hc : (0:ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  calc (c : ℝ) * ‖embC D A‖ ^ u * ‖embC D B‖ ^ v
      ≤ (c : ℝ) * x ^ u * x ^ v := by gcongr
    _ = (c : ℝ) * x ^ (u + v) := by rw [pow_add]; ring

set_option maxHeartbeats 2000000 in
def star_coeffO {D : ℤ} (r s ℓ : ℕ) (A : ℤ√D) :
    star (coeffO D r s ℓ A) =
      ((r.descFactorial ℓ : ℕ) : ℤ√D) * (star A) ^ (r - ℓ) * A ^ s := id <| by
  simp only [coeffO, star_mul, star_pow, star_natCast, star_star]
  ring

set_option maxHeartbeats 2000000 in
def one_le_evalBound {D : ℤ} {N : ℕ} (hD : D ≠ 0) (hN : 1 ≤ N) :
    1 ≤ Theorem5_2.evalBound D N := by
  have hN' : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.2 h1
  have hD1 : (1:ℝ) ≤ absD D := by
    rw [absD, ← Int.cast_abs]
    have h : (1:ℤ) ≤ |D| := Int.one_le_abs hD
    exact_mod_cast h
  have hr : (1:ℝ) ≤ (absD D) ^ ((1:ℝ)/4) := Real.one_le_rpow hD1 (by norm_num)
  have hp : 1 ≤ Real.sqrt (N:ℝ) * (absD D) ^ ((1:ℝ)/4) := id <| by
    have h0 : (0:ℝ) ≤ 1 := by norm_num
    simpa using mul_le_mul hs hr h0 (le_trans h0 hs)
  unfold Theorem5_2.evalBound
  nlinarith

set_option maxHeartbeats 2000000 in
def norm_vVecC_le {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)} {Z : Fin N → ℤ√D}
    (hD : D ≠ 0) (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hZb : Theorem5_2.SmallEvaluations D Z)
    (hdeg : ∀ q ∈ Ω, q.1 + q.2 < N) (j : ↥Ω) (k : Fin L × Fin N × Fin 2) :
    ‖vVecC D N L Ω Z j k‖
      ≤ (N:ℝ) ^ (L - 1) * (Theorem5_2.evalBound D N) ^ (j.1.1 + j.1.2) := by
  set x := Theorem5_2.evalBound D N with hx
  have hx1 : 1 ≤ x := one_le_evalBound hD hN
  have hA : ‖embC D (Z k.2.1)‖ ≤ x := (hZb k.2.1).1
  have hB : ‖embC D (star (Z k.2.1))‖ ≤ x := (hZb k.2.1).2
  have hrN : j.1.1 < N := by
    have := hdeg j.1 j.2; omega
  have hdesc : ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) ≤ (N:ℝ) ^ (L - 1) := by
    have h1 : (j.1.1.descFactorial k.1.val : ℝ) ≤ (j.1.1 : ℝ) ^ (k.1.val : ℕ) := by
      exact_mod_cast Nat.descFactorial_le_pow j.1.1 k.1.val
    have h2 : (j.1.1 : ℝ) ^ (k.1.val : ℕ) ≤ (N:ℝ) ^ (k.1.val : ℕ) := by
      have : (j.1.1 : ℝ) ≤ (N:ℝ) := by exact_mod_cast le_of_lt hrN
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this _
    have h3 : (N:ℝ) ^ (k.1.val : ℕ) ≤ (N:ℝ) ^ (L - 1) := by
      have hkN : (k.1.val : ℕ) ≤ L - 1 := by
        have := k.1.2; omega
      exact pow_le_pow_right₀ (by exact_mod_cast hN) hkN
    linarith
  have hpow : x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) ≤ x ^ (j.1.1 + j.1.2) := by
    by_cases h : (k.1.val : ℕ) ≤ j.1.1
    · exact pow_le_pow_right₀ hx1 (by omega)
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.not_le.1 h)), Nat.zero_add]
      exact pow_le_pow_right₀ hx1 (by omega)
  have hmain : ‖vVecC D N L Ω Z j k‖
      ≤ ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) * x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := by
    unfold vVecC
    split_ifs with hk
    · exact norm_embC_coeffO_le hx1 hA hB _ _ _
    · rw [star_coeffO]
      exact norm_embC_coeffO_le hx1 hB hA _ _ _
  calc ‖vVecC D N L Ω Z j k‖
      ≤ ((j.1.1.descFactorial k.1.val : ℕ) : ℝ) * x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := hmain
    _ ≤ (N:ℝ) ^ (L - 1) * x ^ (j.1.1 + j.1.2) := id <| by
        have h0 : (0:ℝ) ≤ x ^ (j.1.1 - (k.1.val : ℕ) + j.1.2) := pow_nonneg (le_trans zero_le_one hx1) _
        nlinarith [hdesc, hpow, pow_nonneg (le_trans zero_le_one hx1) (j.1.1 + j.1.2)]

end RowBound

set_option maxHeartbeats 2000000 in
def one_le_evalBound {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ evalBound D N := by
  have hs : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hN
  have hd : 1 ≤ (absD D) ^ ((1 : ℝ) / 4) := by
    apply Real.one_le_rpow
    · linarith [three_le_absD hD]
    · norm_num
  have hp : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hprod : 1 ≤ Real.sqrt (N : ℝ) * (absD D) ^ ((1 : ℝ) / 4) := id <| by
    have h := mul_le_mul hs hd (by positivity) hp
    simpa using h
  rw [evalBound]
  nlinarith

set_option maxHeartbeats 2000000 in
def norm_vVecC_le {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) (k : Fin L × Fin N × Fin 2) :
    ‖vVecC D N L Ω Z j k‖ ≤
      (N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB : (1 : ℝ) ≤ evalBound D N := one_le_evalBound hD hN
  have hr : j.1.1 < N := by
    have h := hΩ j.1 j.2
    omega
  have hdescNat : j.1.1.descFactorial k.1.val ≤ N ^ k.1.val := by
    calc j.1.1.descFactorial k.1.val ≤ j.1.1 ^ k.1.val := Nat.descFactorial_le_pow _ _
      _ ≤ N ^ k.1.val := Nat.pow_le_pow_left (Nat.le_of_lt hr) _
  have hdesc : (j.1.1.descFactorial k.1.val : ℝ) ≤ (N : ℝ) ^ k.1.val := by
    exact_mod_cast hdescNat
  have hNL : (N : ℝ) ^ k.1.val ≤ (N : ℝ) ^ L := by
    exact pow_le_pow_right₀ hN1 (Nat.le_of_lt k.1.isLt)
  have hexp : j.1.1 - k.1.val + j.1.2 ≤ j.1.1 + j.1.2 := by omega
  have hpow : (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2) ≤
      (evalBound D N) ^ (j.1.1 + j.1.2) := id <| by
    exact pow_le_pow_right₀ hB hexp
  rw [vVecC]
  split_ifs with hε
  · apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · exact RowBound.norm_embC_coeffO_le hB (hZb k.2.1).1 (hZb k.2.1).2
        (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))
  · simp only [coeffO, star_mul, star_pow, star_natCast, star_star]
    apply le_trans (b := (j.1.1.descFactorial k.1.val : ℝ) *
        (evalBound D N) ^ (j.1.1 - k.1.val + j.1.2)) ?_ ?_
    · simpa only [RowBound.embC_mul, RowBound.embC_pow, RowBound.embC_natCast,
        norm_mul, norm_pow, Complex.norm_natCast, mul_comm, mul_left_comm, mul_assoc] using
        (RowBound.norm_embC_coeffO_le hB (hZb k.2.1).2 (hZb k.2.1).1
          (j.1.1.descFactorial k.1.val) (j.1.1 - k.1.val) j.1.2)
    · exact (mul_le_mul hdesc hpow (by positivity) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hNL (by positivity))

set_option maxHeartbeats 2000000 in
def norm_sq_vLp_le {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (j : ↥Ω) :
    ‖vLp D N L Ω Z j‖ ^ 2 ≤
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
  rw [norm_sq_vLp]
  calc ∑ k : Fin L × Fin N × Fin 2, ‖vVecC D N L Ω Z j k‖ ^ 2
      ≤ ∑ _k : Fin L × Fin N × Fin 2,
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_vVecC_le hD hN Ω Z hZb hΩ j k) 2
    _ = (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := id <| by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
        ring

end ArchimedeanInfrastructure

set_option maxHeartbeats 2000000 in
def archimedean {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D)
    (hZb : SmallEvaluations D Z) (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) :
    Real.log |(bigM D N L Ω Z : ℝ)| ≤
      (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hDpos : (0 : ℝ) < absD D := lt_of_lt_of_le (by norm_num) (three_le_absD hD)
  have hBpos : (0 : ℝ) < evalBound D N := lt_of_lt_of_le zero_lt_one (one_le_evalBound hD hN)
  have hprod : |(bigM D N L Ω Z : ℝ)| ≤ ∏ j : ↥Ω,
      (2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
    rw [abs_bigM_eq_det_re D N L Ω Z hD]
    calc (gramC D N L Ω Z).det.re ≤ ∏ j, ‖vLp D N L Ω Z j‖ ^ 2 :=
        re_det_gramC_le_prod D N L Ω Z
      _ ≤ ∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
        refine Finset.prod_le_prod (fun j hj => pow_nonneg (norm_nonneg _) 2) ?_
        intro j hj
        exact norm_sq_vLp_le hD hN Ω Z hZb hΩ j
  have hlogB : 2 * Real.log (evalBound D N) =
      Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h, Real.log_pow]; norm_num
    rw [evalBound, Real.log_mul (mul_ne_zero (by norm_num) hsNpos.ne')
      (ne_of_gt (Real.rpow_pos_of_pos hDpos _)),
      Real.log_mul (by norm_num) hsNpos.ne', Real.log_sqrt hNpos.le,
      Real.log_rpow hDpos, Real.log_mul (by norm_num) hNpos.ne', hlog4]
    ring
  have hlogc (j : ↥Ω) : Real.log ((2 * (N : ℝ) * (L : ℝ)) *
        ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) =
      Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * Real.log (N : ℝ) +
        (((j.1.1 + j.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
    have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
      positivity
    rw [Real.log_mul hfirst.ne' hsecond.ne', Real.log_pow]
    have hin : Real.log ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) =
        (L : ℝ) * Real.log (N : ℝ) + (j.1.1 + j.1.2 : ℕ) * Real.log (evalBound D N) := by
      rw [Real.log_mul (pow_ne_zero _ hNpos.ne') (pow_ne_zero _ hBpos.ne'),
        Real.log_pow, Real.log_pow]
    rw [hin]
    push_cast
    rw [← hlogB]
    ring
  have hlogtwo : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := by
    have hNL : (1 : ℝ) ≤ (N : ℝ) * (L : ℝ) := by
      have h := mul_le_mul hN1 hL1 (by norm_num : (0 : ℝ) ≤ 1) hNpos.le
      simpa using h
    have htwo : (1 : ℝ) ≤ 2 * ((N : ℝ) * (L : ℝ)) := by nlinarith
    simpa [mul_assoc] using (Real.log_nonneg htwo)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogD : 0 ≤ Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D) := by
    have h4N : 0 ≤ Real.log (4 * (N : ℝ)) := by
      apply Real.log_nonneg
      nlinarith
    have habs : 0 ≤ Real.log (absD D) := by
      apply Real.log_nonneg
      linarith [three_le_absD hD]
    nlinarith
  have hRHS : 0 ≤ (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
          (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := by
    apply add_nonneg
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogtwo) (by positivity)
    · exact Finset.sum_nonneg fun q hq => by positivity
  by_cases hM : bigM D N L Ω Z = 0
  · rw [hM]
    simpa using hRHS
  · have hMpos : 0 < |(bigM D N L Ω Z : ℝ)| := abs_pos.mpr (by exact_mod_cast hM)
    calc Real.log |(bigM D N L Ω Z : ℝ)|
        ≤ Real.log (∏ j : ↥Ω, (2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) :=
          Real.log_le_log hMpos hprod
      _ = ∑ j : ↥Ω, Real.log ((2 * (N : ℝ) * (L : ℝ)) *
          ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2) := by
        apply Real.log_prod
        intro j hj
        have hfirst : 0 < 2 * (N : ℝ) * (L : ℝ) := by positivity
        have hsecond : 0 < ((N : ℝ) ^ L * (evalBound D N) ^ (j.1.1 + j.1.2)) ^ 2 := by
          positivity
        exact (mul_pos hfirst hsecond).ne'
      _ = ∑ q : ↥Ω, (Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * Real.log (N : ℝ) +
          (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))) := by
        exact Finset.sum_congr rfl fun q hq => hlogc q
      _ = (Ω.card : ℝ) * Real.log (2 * (N : ℝ) * (L : ℝ)) +
          2 * (L : ℝ) * (Ω.card : ℝ) * Real.log (N : ℝ) +
          ∑ q : ↥Ω, (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := id <| by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.univ_eq_attach, Finset.card_attach]
        ring

open Polynomial

namespace Frob

variable {D : ℤ} {p : ℕ}

set_option maxHeartbeats 2000000 in
def kroneckerPrime_eq_legendreSym (hp : p.Prime) (hp2 : p ≠ 2) :
    kroneckerPrime D p = @legendreSym p ⟨hp⟩ D := id <| by
  rw [kroneckerPrime, if_neg hp2]
  exact (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ D).symm

set_option maxHeartbeats 2000000 in
def dvd_pow_div_two_add_one (hp : p.Prime) (hp2 : p ≠ 2)
    (hDp : kroneckerPrime D p = -1) : (p : ℤ) ∣ D ^ (p / 2) + 1 := by
  have hleg : @legendreSym p ⟨hp⟩ D = -1 := by
    rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
  have hE : (D : ZMod p) ^ (p / 2) = -1 := by
    rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]; norm_num
  have h0 : ((D ^ (p / 2) + 1 : ℤ) : ZMod p) = 0 := id <| by
    push_cast
    rw [hE]; ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

set_option maxHeartbeats 2000000 in
abbrev QuadAlg (p : ℕ) (D : ℤ) : Type :=
  (ZMod p)[X] ⧸ Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X]))

set_option maxHeartbeats 2000000 in
noncomputable def QuadAlg.sqrt (p : ℕ) (D : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (X : (ZMod p)[X])

set_option maxHeartbeats 2000000 in
noncomputable def QuadAlg.mk (p : ℕ) (D : ℤ) (x y : ℤ) : QuadAlg p D :=
  Ideal.Quotient.mk _ (C (x : ZMod p) + C (y : ZMod p) * X)

set_option maxHeartbeats 2000000 in
def intCast_eq_mk_C (p : ℕ) (D : ℤ) (x : ℤ) :
    ((x : ℤ) : QuadAlg p D) =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        (C (x : ZMod p)) := id <| by
  simpa only [← Polynomial.C_eq_intCast] using
    (map_intCast (Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))) x).symm

set_option maxHeartbeats 2000000 in
def sq_sqrt (p : ℕ) (D : ℤ) :
    QuadAlg.sqrt p D * QuadAlg.sqrt p D = ((D : ℤ) : QuadAlg p D) := by
  have hX : QuadAlg.sqrt p D * QuadAlg.sqrt p D =
      Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2) := id <| by
    rw [QuadAlg.sqrt, ← map_mul, ← pow_two]
  rw [hX]
  have hcast := intCast_eq_mk_C p D D
  refine (show Ideal.Quotient.mk _ ((X : (ZMod p)[X]) ^ 2)
      = Ideal.Quotient.mk _ (C (D : ZMod p)) from ?_).trans hcast
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

set_option maxHeartbeats 2000000 in
def pow_odd_add_self {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    a ^ (2 * k + 1) + a = a * ((a ^ 2) ^ k + 1) := id <| by
  rw [pow_succ', pow_mul]
  ring

set_option maxHeartbeats 2000000 in
def dvd_X_pow_add_X (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) :
    (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  have hXp : (X : (ZMod p)[X]) ^ p = X ^ (2 * k + 1) := by rw [hk]
  have hk1 : k = (p - 1) / 2 := by omega
  have hCk : C ((D : ZMod p) ^ k) = (-1 : (ZMod p)[X]) := by
    rw [hk1]
    have hpk : p / 2 = (p - 1) / 2 := by omega
    rw [← hpk, hD]
    simp
  have hsub' : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - (C (D : ZMod p)) ^ k :=
    sub_dvd_pow_sub_pow (X ^ 2) (C (D : ZMod p)) k
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - C ((D : ZMod p) ^ k) := by
    simpa only [map_pow] using hsub'
  have h1 : (X : (ZMod p)[X]) ^ p + X = X ^ (2 * k + 1) + X := by rw [hXp]
  have h2 : (X : (ZMod p)[X]) ^ (2 * k + 1) + X = X * ((X ^ 2) ^ k + 1) :=
    pow_odd_add_self _ k
  have h3 : X * ((X ^ 2) ^ k + 1) = X * ((X ^ 2) ^ k - C ((D : ZMod p) ^ k)) := id <| by
    rw [hCk]; ring
  rw [h1.trans (h2.trans h3)]
  exact dvd_mul_of_dvd_right hsub X

set_option maxHeartbeats 2000000 in
def quad_frobenius (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = -1) (x y : ℤ) :
    (QuadAlg.mk p D x y) ^ p = QuadAlg.mk p D x (-y) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p + X : (ZMod p)[X]) :=
    dvd_X_pow_add_X hp hp2 hD
  have hFD : (C (x : ZMod p) + C (y : ZMod p) * X : (ZMod p)[X]) ^ p =
      C (x : ZMod p) + C (y : ZMod p) * X ^ p := by
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p -
        (C (x : ZMod p) - C (y : ZMod p) * X)) := by
    rw [hFD]
    have : (C (x : ZMod p) + C (y : ZMod p) * X ^ p) -
        (C (x : ZMod p) - C (y : ZMod p) * X) = C (y : ZMod p) * (X ^ p + X) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hdiv _
  have hmk : (QuadAlg.mk p D x y) ^ p = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p) := by
    rw [QuadAlg.mk, ← map_pow]
  have hR : QuadAlg.mk p D x (-y) = Ideal.Quotient.mk
      (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
      (C (x : ZMod p) - C (y : ZMod p) * X) := id <| by
    rw [QuadAlg.mk, Int.cast_neg, map_neg, neg_mul]
    congr 1
  rw [hmk, hR]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hsub)

set_option maxHeartbeats 2000000 in
def eq_zero_of_dvd_of_natDegree_le_one (hp : p.Prime) {f : (ZMod p)[X]}
    (hdiv : (X ^ 2 - C (D : ZMod p)) ∣ f) (hdeg : f.natDegree ≤ 1) : f = 0 := id <| by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have h2 : (X ^ 2 - C (D : ZMod p)).natDegree ≤ f.natDegree :=
    Polynomial.natDegree_le_of_dvd hdiv hne
  rw [Polynomial.natDegree_X_pow_sub_C] at h2
  omega

set_option maxHeartbeats 2000000 in
def mk_eq_zero_iff (hp : p.Prime) {a b : ℤ} :
    QuadAlg.mk p D a b = (0 : QuadAlg p D) ↔
      ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hmem : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) ∈
        Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact h
    rw [Ideal.mem_span_singleton] at hmem
    have hdeg : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]).natDegree ≤ 1 := id <| by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · calc (C (b : ZMod p) * X : (ZMod p)[X]).natDegree
            ≤ (C (b : ZMod p)).natDegree + (X : (ZMod p)[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
    have hf : (C (a : ZMod p) + C (b : ZMod p) * X : (ZMod p)[X]) = 0 :=
      eq_zero_of_dvd_of_natDegree_le_one hp hmem hdeg
    constructor
    · have h0 := congrArg (fun f : (ZMod p)[X] => f.coeff 0) hf
      simpa using h0
    · have h1 := congrArg (fun f : (ZMod p)[X] => f.coeff 1) hf
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, if_pos rfl, mul_one,
        Polynomial.coeff_C, if_neg (by norm_num : (1 : ℕ) ≠ 0), zero_add] at h1
      simpa using h1
  · rintro ⟨ha, hb⟩
    rw [QuadAlg.mk, ha, hb]
    simp

set_option maxHeartbeats 2000000 in
noncomputable def redHom (p : ℕ) (D : ℤ) : ℤ√D →+* QuadAlg p D :=
  Zsqrtd.lift ⟨QuadAlg.sqrt p D, sq_sqrt p D⟩

set_option maxHeartbeats 2000000 in
def redHom_apply (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = (x : QuadAlg p D) + (y : QuadAlg p D) * QuadAlg.sqrt p D := rfl

set_option maxHeartbeats 2000000 in
def redHom_mk (p : ℕ) (D : ℤ) (x y : ℤ) :
    redHom p D ⟨x, y⟩ = QuadAlg.mk p D x y := id <| by
  rw [redHom_apply, QuadAlg.mk, map_add, map_mul, QuadAlg.sqrt,
    ← intCast_eq_mk_C p D x, ← intCast_eq_mk_C p D y]

set_option maxHeartbeats 2000000 in
def zmod_pow_div_two_eq_neg_one (hp : p.Prime) (hp2 : p ≠ 2)
    (hDp : kroneckerPrime D p = -1) : (D : ZMod p) ^ (p / 2) = -1 := by
  have hleg : @legendreSym p ⟨hp⟩ D = -1 := id <| by
    rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
  rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]
  norm_num

set_option maxHeartbeats 2000000 in
def dvd_coords_of_redHom_eq_zero (hp : p.Prime) {z : ℤ√D}
    (hz : redHom p D z = 0) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := id <| by
  obtain ⟨x, y⟩ := z
  rw [redHom_mk] at hz
  obtain ⟨hx, hy⟩ := (mk_eq_zero_iff hp).mp hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

set_option maxHeartbeats 2000000 in
def frobenius_inert_proof (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1) (A : ℤ√D) :
    (p : ℤ√D) ∣ A ^ p - star A := by
  have hE := zmod_pow_div_two_eq_neg_one (D := D) hp hp2 hDp
  obtain ⟨a, b⟩ := A
  have hquad : QuadAlg.mk p D a b ^ p = QuadAlg.mk p D a (-b) := quad_frobenius hp hp2 hE a b
  have hred : redHom p D ((⟨a, b⟩ : ℤ√D) ^ p - star ⟨a, b⟩) = 0 := id <| by
    rw [map_sub, map_pow, redHom_mk, hquad, Zsqrtd.star_mk, redHom_mk, sub_self]
  have hcoords := dvd_coords_of_redHom_eq_zero (D := D) hp hred
  rw [show ((p : ℤ√D)) = ((p : ℤ) : ℤ√D) from by push_cast; rfl, Zsqrtd.intCast_dvd]
  exact hcoords

set_option maxHeartbeats 2000000 in
def dvd_descFactorial_self {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    p ∣ p.descFactorial ℓ := id <| by
  rw [Nat.descFactorial_eq_prod_range]
  have h := Finset.dvd_prod_of_mem (fun i => p - i) (Finset.mem_range.mpr hℓ)
  simpa using h

set_option maxHeartbeats 2000000 in
def dvd_coeffO_sub (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (ℓ : ℕ) (A : ℤ√D) :
    (p : ℤ√D) ∣ coeffO D p 0 ℓ A - coeffO D 0 1 ℓ A := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    have h1 : coeffO D p 0 0 A = A ^ p := by simp [coeffO]
    have h2 : coeffO D 0 1 0 A = star A := by simp [coeffO]
    rw [h1, h2]
    exact frobenius_inert_proof hD hp hp2 hDp A
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    have h2 : coeffO D 0 1 (k + 1) A = 0 := by
      simp [coeffO]
    obtain ⟨m, hm⟩ := dvd_descFactorial_self hp (Nat.succ_pos k)
    have h1 : (p : ℤ√D) ∣ coeffO D p 0 (k + 1) A := by
      refine ⟨(m : ℤ√D) * A ^ (p - (k + 1)), ?_⟩
      have hcast : ((p.descFactorial (k + 1) : ℕ) : ℤ√D) =
          (p : ℤ√D) * (m : ℤ√D) := id <| by
        rw [hm]; push_cast; ring
      rw [coeffO, hcast, pow_zero, mul_one]
      ring
    rw [h2, sub_zero]
    exact h1

set_option maxHeartbeats 2000000 in
def pow_dvd_coeffO_sub_pow (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (ℓ n : ℕ) (A : ℤ√D) :
    (p : ℤ√D) ^ n ∣ (coeffO D p 0 ℓ A - coeffO D 0 1 ℓ A) ^ n :=
  pow_dvd_pow_of_dvd (dvd_coeffO_sub hD hp hp2 hDp ℓ A) n

set_option maxHeartbeats 2000000 in
def coeffO_eq_eval (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) :
    coeffO D r s ℓ A =
      (Polynomial.derivative^[ℓ] ((X : (ℤ√D)[X]) ^ r * C ((star A) ^ s))).eval A := id <| by
  rw [mul_comm, Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_smul,
    Polynomial.smul_eq_C_mul, coeffO]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

set_option maxHeartbeats 2000000 in
def coeffO_add (D : ℤ) (r r' s s' ℓ : ℕ) (A : ℤ√D) :
    coeffO D (r + r') (s + s') ℓ A =
      ∑ k ∈ Finset.range (ℓ + 1),
        ((ℓ.choose k : ℕ) : ℤ√D) * coeffO D r s (ℓ - k) A * coeffO D r' s' k A := by
  have hfac : ((X : (ℤ√D)[X]) ^ (r + r') * C ((star A) ^ (s + s')))
      = ((X : (ℤ√D)[X]) ^ r * C ((star A) ^ s)) *
        (X ^ r' * C ((star A) ^ s')) := id <| by
    rw [pow_add, pow_add, map_mul]; ring
  rw [coeffO_eq_eval, hfac, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_mul,
    ← coeffO_eq_eval, ← coeffO_eq_eval]
  ring

set_option maxHeartbeats 2000000 in
def dvd_X_pow_sub_X (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = 1) :
    (X ^ 2 - C (D : ZMod p)) ∣ (X ^ p - X : (ZMod p)[X]) := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega⟩
  have hk' : k = p / 2 := by omega
  have hsub' : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - (C (D : ZMod p)) ^ k :=
    sub_dvd_pow_sub_pow (X ^ 2) (C (D : ZMod p)) k
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣ (X ^ 2) ^ k - 1 := by
    have hCk : C ((D : ZMod p) ^ k) = (1 : (ZMod p)[X]) := by
      rw [hk', hD]; simp
    rw [← hCk]
    simpa only [map_pow] using hsub'
  have hXp : ((X : (ZMod p)[X]) ^ p - X) = X * ((X ^ 2) ^ k - 1) := id <| by
    have h1 : (X : (ZMod p)[X]) ^ p = X ^ (2 * k + 1) := by rw [hk]
    rw [h1, pow_succ', pow_mul]; ring
  rw [hXp]
  exact dvd_mul_of_dvd_right hsub X

set_option maxHeartbeats 2000000 in
def quad_frobenius_split (hp : p.Prime) (hp2 : p ≠ 2)
    (hD : (D : ZMod p) ^ (p / 2) = 1) (x y : ℤ) :
    (QuadAlg.mk p D x y) ^ p = QuadAlg.mk p D x y := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdiv := dvd_X_pow_sub_X hp hp2 hD
  have hFD : (C (x : ZMod p) + C (y : ZMod p) * X : (ZMod p)[X]) ^ p =
      C (x : ZMod p) + C (y : ZMod p) * X ^ p := by
    rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  have hsub : (X ^ 2 - C (D : ZMod p)) ∣
      ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p -
        (C (x : ZMod p) + C (y : ZMod p) * X)) := id <| by
    rw [hFD]
    have : (C (x : ZMod p) + C (y : ZMod p) * X ^ p) -
        (C (x : ZMod p) + C (y : ZMod p) * X) = C (y : ZMod p) * (X ^ p - X) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hdiv _
  rw [show (QuadAlg.mk p D x y) ^ p =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        ((C (x : ZMod p) + C (y : ZMod p) * X) ^ p) from by rw [QuadAlg.mk, ← map_pow],
    show QuadAlg.mk p D x y =
      Ideal.Quotient.mk (Ideal.span ({X ^ 2 - C (D : ZMod p)} : Set ((ZMod p)[X])))
        (C (x : ZMod p) + C (y : ZMod p) * X) from rfl]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hsub)

set_option maxHeartbeats 2000000 in
def frobenius_split_proof (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = 1) (A : ℤ√D) :
    (p : ℤ√D) ∣ A ^ p - A := by
  have hE : (D : ZMod p) ^ (p / 2) = 1 := by
    have hleg : @legendreSym p ⟨hp⟩ D = 1 := by
      rw [← kroneckerPrime_eq_legendreSym hp hp2]; exact hDp
    rw [← @legendreSym.eq_pow p ⟨hp⟩ D, hleg]
    norm_num
  obtain ⟨a, b⟩ := A
  have hquad := quad_frobenius_split hp hp2 hE a b
  have hred : redHom p D ((⟨a, b⟩ : ℤ√D) ^ p - ⟨a, b⟩) = 0 := id <| by
    rw [map_sub, map_pow, redHom_mk, hquad, sub_self]
  have hcoords := dvd_coords_of_redHom_eq_zero (D := D) hp hred
  rw [show ((p : ℤ√D)) = ((p : ℤ) : ℤ√D) from by push_cast; rfl, Zsqrtd.intCast_dvd]
  exact hcoords

end Frob

set_option maxHeartbeats 2000000 in
def frobenius_inert (hD : IsFundamentalDiscriminant D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hDp : kroneckerPrime D p = -1)
    (A : ℤ√D) : (p : ℤ√D) ∣ A ^ p - star A :=
  Frob.frobenius_inert_proof hD hp hp2 hDp A

namespace PadicM7

set_option maxHeartbeats 2000000 in
def pow_sum_eq_prod_pow {ι : Type*} (s : Finset ι) (b : ℤ) (f : ι → ℕ) :
    b ^ (∑ i ∈ s, f i) = ∏ i ∈ s, b ^ f i := id <| by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, pow_add, ih]

set_option maxHeartbeats 2000000 in
def det_dvd_of_pow_dvd_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (p : ℕ) (a : ι → ℕ)
    (h : ∀ i j, (p : ℤ) ^ (a i + a j) ∣ M i j) :
    (p : ℤ) ^ (2 * ∑ i, a i) ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ => ?_
  have hprod : (p : ℤ) ^ (∑ i, (a (σ i) + a i)) ∣ ∏ i, M (σ i) i := by
    rw [pow_sum_eq_prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
  have hsum : (∑ i, (a (σ i) + a i)) = 2 * ∑ i, a i := id <| by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]; ring
  rw [hsum] at hprod
  exact dvd_mul_of_dvd_right hprod _

set_option maxHeartbeats 2000000 in
def monomial_eq_sum_modified {R : Type*} [CommRing R] (x c : R) (p a n s : ℕ) :
    x ^ (a + p * n) * c ^ s =
      ∑ m ∈ range (n + 1),
        (n.choose m : R) * (x ^ a * (x ^ p - c) ^ m * c ^ (s + n - m)) := id <| by
  have hx : x ^ (a + p * n) = x ^ a * (x ^ p) ^ n := by rw [pow_add, pow_mul]
  rw [hx, ← sub_add_cancel (x ^ p) c, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by simpa using hm
  rw [show s + n - m = n - m + s by omega, pow_add]
  ring

set_option maxHeartbeats 2000000 in
def Omega_expansion_mem {N : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) {p : ℕ} (hp : 1 ≤ p)
    (hp₀p : p₀ ≤ (p : ℝ)) {r s : ℕ} (hrs : (r, s) ∈ Omega N p₀) {m : ℕ}
    (hm : m ≤ r / p) : (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
  obtain ⟨hrN, hsN, hmain⟩ := mem_Omega_iff.mp hrs
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hp₀0 : (0:ℝ) < p₀ := lt_of_lt_of_le (by norm_num) hp₀
  have hn : r / p ≤ r := Nat.div_le_self r p
  have hcast : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      = ((r : ℝ) + p₀ * (s : ℝ)) - (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have hdiv : ((r % p : ℕ) : ℝ) + (p : ℝ) * ((r / p : ℕ) : ℝ) = (r : ℝ) := by
      have h : r % p + p * (r / p) = r := Nat.mod_add_div r p
      exact_mod_cast h
    have hsm : ((s + r / p - m : ℕ) : ℝ) = (s : ℝ) + ((r / p : ℕ) : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ s + r / p), Nat.cast_add]
    rw [hsm]
    push_cast
    nlinarith [hdiv]
  have hnonneg : 0 ≤ (((r / p : ℕ) : ℝ) - (m : ℝ)) * ((p : ℝ) - p₀) := by
    have h1 : (m : ℝ) ≤ ((r / p : ℕ) : ℝ) := by exact_mod_cast hm
    have h2 : p₀ ≤ (p : ℝ) := hp₀p
    nlinarith
  have hle : ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ)
      < (N : ℝ) := by
    rw [hcast]; linarith
  have hab : ((r % p + p * m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have : 0 ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := by positivity
    linarith
  have hsb : ((s + r / p - m : ℕ) : ℝ) ≤
      ((r % p + p * m : ℕ) : ℝ) + p₀ * ((s + r / p - m : ℕ) : ℝ) := by
    have h1 : (0:ℝ) ≤ ((r % p + p * m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((s + r / p - m : ℕ) : ℝ) ≤ p₀ * ((s + r / p - m : ℕ) : ℝ) := id <| by
      have h3 : (0:ℝ) ≤ ((s + r / p - m : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  rw [mem_Omega_iff]
  refine ⟨by exact_mod_cast lt_of_le_of_lt hab hle, by exact_mod_cast lt_of_le_of_lt hsb hle, hle⟩

section Derivative

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000 in
def C_dvd_iterate_derivative_X_pow_sub_C (c : R) {p j : ℕ} (hj : 1 ≤ j) :
    (Polynomial.C (p : R)) ∣
      Polynomial.derivative^[j] ((Polynomial.X : R[X]) ^ p - Polynomial.C c) := by
  have hjc : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj
  rw [Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.iterate_derivative_C hjc, sub_zero]
  have hdvd : p ∣ p.descFactorial j := id <| by
    rw [Nat.descFactorial_eq_prod_range]
    simpa using (Finset.dvd_prod_of_mem (fun i => p - i) (s := Finset.range j) (a := 0)
      (Finset.mem_range.mpr (by omega)))
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  refine ⟨Polynomial.C (k : R) * Polynomial.X ^ (p - j), ?_⟩
  rw [Nat.cast_mul, Polynomial.C_mul, mul_assoc]

set_option maxHeartbeats 2000000 in
def dvd_eval_iterate_derivative_pow (A c : R) (p : ℕ)
    (hp : (p : R) ∣ A ^ p - c) :
    ∀ n k : ℕ, (p : R) ^ n ∣
      Polynomial.eval A (Polynomial.derivative^[k]
        (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)) := by
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    set g : R[X] := (Polynomial.X : R[X]) ^ p - Polynomial.C c with hg
    have hgn : g ^ (n + 1) = g ^ n * g := pow_succ g n
    have hkey : ∀ x y : R, (p : R) ^ n ∣ x → (p : R) ∣ y → (p : R) ^ (n + 1) ∣ x * y := by
      intro x y hx hy
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      refine ⟨x' * y', ?_⟩
      rw [pow_succ]
      ring
    rw [hgn, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
    refine Finset.dvd_sum fun j hj => ?_
    have hval : Polynomial.eval A
        ((k.choose j) • (Polynomial.derivative^[k - j] (g ^ n) * Polynomial.derivative^[j] g))
        = (k.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n))
            * Polynomial.eval A (Polynomial.derivative^[j] g)) := by
      simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
    rw [hval]
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [Nat.sub_zero, Function.iterate_zero_apply]
      have hgA : Polynomial.eval A g = A ^ p - c := by simp [hg]
      obtain ⟨u, hu⟩ := ih (k := k)
      have hy : (p : R) ∣ Polynomial.eval A g := by rw [hgA]; exact hp
      obtain ⟨y', hy'⟩ := hy
      rw [hu, hy']
      refine ⟨(k.choose 0 : R) * (u * y'), ?_⟩
      rw [pow_succ]
      ring
    · have hpdvd : (Polynomial.C (p : R)) ∣ Polynomial.derivative^[j] g := by
        rw [hg]; exact C_dvd_iterate_derivative_X_pow_sub_C c hjpos
      obtain ⟨Q, hQ⟩ := hpdvd
      have hy : (p : R) ∣ Polynomial.eval A (Polynomial.derivative^[j] g) := id <| by
        rw [hQ, Polynomial.eval_mul, Polynomial.eval_C]
        exact dvd_mul_right _ _
      obtain ⟨u, hu⟩ := ih (k := k - j)
      obtain ⟨y', hy'⟩ := hkey (Polynomial.eval A (Polynomial.derivative^[k - j] (g ^ n)))
        (Polynomial.eval A (Polynomial.derivative^[j] g)) ⟨u, hu⟩ hy
      refine ⟨(k.choose j : R) * y', ?_⟩
      rw [hy']; ring

set_option maxHeartbeats 2000000 in
def dvd_eval_iterate_derivative_T (A c : R) (p : ℕ) (hp : (p : R) ∣ A ^ p - c)
    (a n s ℓ : ℕ) :
    (p : R) ^ n ∣ Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)
        * Polynomial.C (c ^ s))) := by
  have hpoly : (Polynomial.X : R[X]) ^ a * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n
        * Polynomial.C (c ^ s)
      = (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * ((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n := by ring
  rw [hpoly, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun j hj => ?_
  have hval : Polynomial.eval A
      ((ℓ.choose j) • (Polynomial.derivative^[ℓ - j] (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)
        * Polynomial.derivative^[j] (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n)))
      = (ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
          (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a))
        * Polynomial.eval A (Polynomial.derivative^[j]
          (((Polynomial.X : R[X]) ^ p - Polynomial.C c) ^ n))) := id <| by
    simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  rw [hval]
  obtain ⟨z, hz⟩ := dvd_eval_iterate_derivative_pow A c p hp n j
  refine ⟨(ℓ.choose j : R) * (Polynomial.eval A (Polynomial.derivative^[ℓ - j]
    (Polynomial.C (c ^ s) * (Polynomial.X : R[X]) ^ a)) * z), ?_⟩
  rw [hz]
  ring

set_option maxHeartbeats 2000000 in
def eval_iterate_derivative_X_pow_mul_C (A c : R) (r s ℓ : ℕ) :
    Polynomial.eval A (Polynomial.derivative^[ℓ]
        ((Polynomial.X : R[X]) ^ r * Polynomial.C (c ^ s)))
      = ((r.descFactorial ℓ : ℕ) : R) * A ^ (r - ℓ) * c ^ s := id <| by
  rw [mul_comm ((Polynomial.X : R[X]) ^ r) (Polynomial.C (c ^ s)),
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [mul_assoc, mul_comm]

end Derivative

set_option maxHeartbeats 2000000 in
noncomputable def Tpoly (D : ℤ) (p r s : ℕ) (c : ℤ√D) : (ℤ√D)[X] :=
  (Polynomial.X : (ℤ√D)[X]) ^ (r % p)
    * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C c) ^ (r / p)
    * Polynomial.C (c ^ s)

set_option maxHeartbeats 2000000 in
noncomputable def Tcoeff (D : ℤ) (p r s ℓ : ℕ) (A : ℤ√D) : ℤ√D :=
  Polynomial.eval A (Polynomial.derivative^[ℓ] (Tpoly D p r s (star A)))

set_option maxHeartbeats 2000000 in
def coeffO_eq_eval (D : ℤ) (r s ℓ : ℕ) (A : ℤ√D) :
    coeffO D r s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      ((Polynomial.X : (ℤ√D)[X]) ^ r * Polynomial.C ((star A) ^ s))) :=
  (eval_iterate_derivative_X_pow_mul_C A (star A) r s ℓ).symm

set_option maxHeartbeats 2000000 in
def Tcoeff_add_mul (D : ℤ) {p a m s ℓ : ℕ} (ha : a < p) (A : ℤ√D) :
    Tcoeff D p (a + p * m) s ℓ A = Polynomial.eval A (Polynomial.derivative^[ℓ]
      (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ s))) := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le a) ha
  have h1 : (a + p * m) % p = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a + p * m) / p = m := id <| by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, Nat.zero_add]
  simp only [Tcoeff, Tpoly, h1, h2]

set_option maxHeartbeats 2000000 in
def dvd_Tcoeff (D : ℤ) (p : ℕ) {A : ℤ√D} (hp : (p : ℤ√D) ∣ A ^ p - star A)
    (r s ℓ : ℕ) :
    (p : ℤ√D) ^ (r / p) ∣ Tcoeff D p r s ℓ A :=
  dvd_eval_iterate_derivative_T A (star A) p hp (r % p) (r / p) s ℓ

set_option maxHeartbeats 2000000 in
def coeffO_eq_sum_Tcoeff (D : ℤ) (p a n s ℓ : ℕ) (ha : a < p) (A : ℤ√D) :
    coeffO D (a + p * n) s ℓ A
      = ∑ m ∈ range (n + 1),
          ((n.choose m : ℤ) : ℤ√D) * Tcoeff D p (a + p * m) (s + n - m) ℓ A := id <| by
  have hT : ∀ m, Tcoeff D p (a + p * m) (s + n - m) ℓ A = Polynomial.eval A
      (Polynomial.derivative^[ℓ] (((Polynomial.X : (ℤ√D)[X]) ^ a
        * ((Polynomial.X : (ℤ√D)[X]) ^ p - Polynomial.C (star A)) ^ m)
        * Polynomial.C ((star A) ^ (s + n - m)))) := fun m =>
    Tcoeff_add_mul D ha A
  rw [coeffO_eq_eval]
  simp only [hT]
  have hexp := monomial_eq_sum_modified (x := (Polynomial.X : (ℤ√D)[X]))
    (c := (Polynomial.C (star A) : (ℤ√D)[X])) p a n s
  simp only [← Polynomial.C_pow] at hexp
  conv_lhs => rw [hexp]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.iterate_derivative_natCast_mul, Polynomial.eval_mul, Polynomial.eval_natCast]
  norm_cast

set_option maxHeartbeats 2000000 in
def tracePair_add_left (D : ℤ) (A B C : ℤ√D) :
    tracePair D (A + B) C = tracePair D A C + tracePair D B C := id <| by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

set_option maxHeartbeats 2000000 in
def tracePair_add_right (D : ℤ) (A B C : ℤ√D) :
    tracePair D A (B + C) = tracePair D A B + tracePair D A C := id <| by
  simp only [tracePair, Zsqrtd.re_add, Zsqrtd.im_add]; ring

set_option maxHeartbeats 2000000 in
def tracePair_int_mul_left (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D ((m : ℤ√D) * A) B = m * tracePair D A B := id <| by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

set_option maxHeartbeats 2000000 in
def tracePair_int_mul_right (D : ℤ) (m : ℤ) (A B : ℤ√D) :
    tracePair D A ((m : ℤ√D) * B) = m * tracePair D A B := id <| by
  simp only [tracePair, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

set_option maxHeartbeats 2000000 in
def tracePair_sum_left (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (B : ℤ√D) :
    tracePair D (∑ i ∈ s, f i) B = ∑ i ∈ s, tracePair D (f i) B := id <| by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_left D, ih]

set_option maxHeartbeats 2000000 in
def tracePair_sum_right (D : ℤ) {ι : Type*} (s : Finset ι) (f : ι → ℤ√D) (A : ℤ√D) :
    tracePair D A (∑ i ∈ s, f i) = ∑ i ∈ s, tracePair D A (f i) := id <| by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_right D, ih]

set_option maxHeartbeats 2000000 in
def tracePair_sum_sum (D : ℤ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℤ) (d : κ → ℤ) (X : ι → ℤ√D) (Y : κ → ℤ√D) :
    tracePair D (∑ i, ((c i : ℤ) : ℤ√D) * X i) (∑ j, ((d j : ℤ) : ℤ√D) * Y j)
      = ∑ i, ∑ j, c i * d j * tracePair D (X i) (Y j) := id <| by
  classical
  rw [tracePair_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tracePair_sum_right]
  exact Finset.sum_congr rfl fun j _ => by
    rw [tracePair_int_mul_left, tracePair_int_mul_right]; ring

set_option maxHeartbeats 2000000 in
def tracePair_dvd (D : ℤ) {p : ℕ} {m n : ℕ} (A B : ℤ√D)
    (hA : (p : ℤ√D) ^ m ∣ A) (hB : (p : ℤ√D) ^ n ∣ B) :
    (p : ℤ) ^ (m + n) ∣ tracePair D A B := id <| by
  have h1 : ((p : ℤ√D) ^ m) = (((p : ℤ) ^ m : ℤ) : ℤ√D) := by push_cast; ring
  have h2 : ((p : ℤ√D) ^ n) = (((p : ℤ) ^ n : ℤ) : ℤ√D) := by push_cast; ring
  rw [h1] at hA
  rw [h2] at hB
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, rfl⟩ := hB
  rw [tracePair_int_mul_left D ((p : ℤ) ^ m) x, tracePair_int_mul_right D ((p : ℤ) ^ n)]
  refine ⟨tracePair D x y, ?_⟩
  rw [pow_add]; ring

set_option maxHeartbeats 2000000 in
noncomputable def gramOf {ι κ : Type*} [Fintype κ] (D : ℤ) (U V : ι → κ → ℤ√D) :
    Matrix ι ι ℤ :=
  Matrix.of fun j j' => ∑ k, tracePair D (U j k) (V j' k)

set_option maxHeartbeats 2000000 in
noncomputable def rowV (D : ℤ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)} (Z : Fin N → ℤ√D)
    (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D := coeffO D j.1.1 j.1.2 k.1 (Z k.2)

set_option maxHeartbeats 2000000 in
noncomputable def rowW (D : ℤ) (p : ℕ) (L : ℕ) {N : ℕ} {Ω : Finset (ℕ × ℕ)}
    (Z : Fin N → ℤ√D) (j : ↥Ω) (k : Fin L × Fin N) : ℤ√D :=
  Tcoeff D p j.1.1 j.1.2 k.1 (Z k.2)

set_option maxHeartbeats 2000000 in
def gramMatrix_eq_gramOf (D : ℤ) (N L : ℕ) (Ω : Finset (ℕ × ℕ)) (Z : Fin N → ℤ√D) :
    gramMatrix D N L Ω Z = gramOf D (rowV D L Z) (rowV D L Z) := rfl

set_option maxHeartbeats 2000000 in
def gramOf_transfer {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {D : ℤ}
    (U V : ι → κ → ℤ√D) (Am : Matrix ι ι ℤ)
    (hV : ∀ j k, U j k = ∑ j', ((Am j j' : ℤ) : ℤ√D) * V j' k) :
    gramOf D U U = Am * gramOf D V V * Matrix.transpose Am := by
  classical
  ext j j'
  have hU : ∀ k, U j k = ∑ i, ((Am j i : ℤ) : ℤ√D) * V i k := fun k => hV j k
  have hU' : ∀ k, U j' k = ∑ i, ((Am j' i : ℤ) : ℤ√D) * V i k := fun k => hV j' k
  have hL : gramOf D U U j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
    simp only [gramOf, Matrix.of_apply]
    calc ∑ k, tracePair D (U j k) (U j' k)
        = ∑ k, ∑ i, ∑ i', Am j i * Am j' i' * tracePair D (V i k) (V i' k) :=
          Finset.sum_congr rfl fun k _ => by rw [hU k, hU' k, tracePair_sum_sum]
      _ = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => (Finset.mul_sum ..).symm
  have hR : (Am * gramOf D V V * Matrix.transpose Am : Matrix ι ι ℤ) j j'
      = ∑ i, ∑ i', (Am j i * Am j' i') * (∑ k, tracePair D (V i k) (V i' k)) := id <| by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, gramOf,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hL, hR]

set_option maxHeartbeats 2000000 in
noncomputable def transMat (p : ℕ) (Ω : Finset (ℕ × ℕ)) : Matrix ↥Ω ↥Ω ℤ :=
  Matrix.of fun j j' =>
    ∑ m ∈ range (j.1.1 / p + 1),
      if j'.1 = (j.1.1 % p + p * m, j.1.2 + j.1.1 / p - m) then (j.1.1 / p).choose m else 0

set_option maxHeartbeats 2000000 in
def rowV_eq_transMat_mul_rowW (D : ℤ) {N L : ℕ} {p₀ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hp₀ : 1 ≤ p₀) (hp₀p : p₀ ≤ (p : ℝ)) (Z : Fin N → ℤ√D)
    (j : ↥(Omega N p₀)) (k : Fin L × Fin N) :
    rowV D L Z j k
      = ∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) j j' : ℤ) : ℤ√D) * rowW D p L Z j' k := id <| by
  obtain ⟨⟨r, s⟩, hrs⟩ := j
  have hp0 : 0 < p := lt_of_lt_of_le Nat.zero_lt_one hp

  have hexp : rowV D L Z ⟨(r, s), hrs⟩ k
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    have h := coeffO_eq_sum_Tcoeff D p (r % p) (r / p) s k.1 (Nat.mod_lt r hp0) (Z k.2)
    rw [Nat.mod_add_div] at h
    simpa only [rowV] using h

  have hmem : ∀ m ∈ range (r / p + 1), (r % p + p * m, s + r / p - m) ∈ Omega N p₀ := by
    intro m hm
    refine Omega_expansion_mem hp₀ hp hp₀p hrs ?_
    simp only [mem_range] at hm
    omega

  have h1 : ∀ j' : ↥(Omega N p₀),
      ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D)
        = ∑ m ∈ range (r / p + 1),
            (((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D) := by
    intro j'
    simp only [transMat, Matrix.of_apply]
    rw [Int.cast_sum]

  have hstep : ∀ m ∈ range (r / p + 1),
      (∑ j' : ↥(Omega N p₀),
          ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2))
        = ((r / p).choose m : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    intro m hm
    rw [Fintype.sum_eq_single (a := (⟨(r % p + p * m, s + r / p - m), hmem m hm⟩ :
      ↥(Omega N p₀)))
      (f := fun b : ↥(Omega N p₀) =>
        ((((if b.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
          : ℤ√D)) * Tcoeff D p b.1.1 b.1.2 k.1 (Z k.2))]
    · simp
    · intro b hb
      have h1' : ¬ b.1 = (r % p + p * m, s + r / p - m) := fun h => hb (Subtype.ext h)
      rw [if_neg h1', Int.cast_zero]
      simp
  have hR : (∑ j' : ↥(Omega N p₀),
          ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k)
      = ∑ m ∈ range (r / p + 1),
          (((r / p).choose m : ℤ) : ℤ√D) *
            Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) := by
    calc ∑ j' : ↥(Omega N p₀),
            ((transMat p (Omega N p₀) ⟨(r, s), hrs⟩ j' : ℤ) : ℤ√D) * rowW D p L Z j' k
        = ∑ j' : ↥(Omega N p₀), ∑ m ∈ range (r / p + 1),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [h1 j', Finset.sum_mul]
          rfl
      _ = ∑ m ∈ range (r / p + 1), ∑ j' : ↥(Omega N p₀),
            ((((if j'.1 = (r % p + p * m, s + r / p - m) then (r / p).choose m else 0 : ℤ))
              : ℤ√D)) * Tcoeff D p j'.1.1 j'.1.2 k.1 (Z k.2) :=
          Finset.sum_comm
      _ = ∑ m ∈ range (r / p + 1),
            (((r / p).choose m : ℤ) : ℤ√D) *
              Tcoeff D p (r % p + p * m) (s + r / p - m) k.1 (Z k.2) :=
          Finset.sum_congr rfl hstep
  rw [hexp, hR]

set_option maxHeartbeats 2000000 in
def padic_divisibility_m7 {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := id <| by
  classical
  have hp1 : 1 ≤ p := hp.one_le

  have hbig : bigM D N L (Omega N p₀) Z
      = (gramOf D (rowV D L Z) (rowV D L Z)).det := rfl

  have htr : gramOf D (rowV D L Z) (rowV D L Z)
      = transMat p (Omega N p₀) * gramOf D (rowW D p L Z) (rowW D p L Z)
        * Matrix.transpose (transMat p (Omega N p₀)) :=
    gramOf_transfer (rowV D L Z) (rowW D p L Z) (transMat p (Omega N p₀))
      (fun j k => rowV_eq_transMat_mul_rowW D hp1 hp₀ hp₀p Z j k)

  have hW : ∀ j j' : ↥(Omega N p₀),
      (p : ℤ) ^ (j.1.1 / p + j'.1.1 / p) ∣
        gramOf D (rowW D p L Z) (rowW D p L Z) j j' := by
    intro j j'
    simp only [gramOf, Matrix.of_apply]
    exact Finset.dvd_sum fun k _ => tracePair_dvd D _ _
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j.1.1 j.1.2 k.1)
      (dvd_Tcoeff D p (frobenius_inert D hD hp hp2 hDp (Z k.2)) j'.1.1 j'.1.2 k.1)

  have hdetW : (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      (gramOf D (rowW D p L Z) (rowW D p L Z)).det :=
    det_dvd_of_pow_dvd_entries _ p (fun q : ↥(Omega N p₀) => q.1.1 / p) hW

  rw [hbig, htr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  obtain ⟨e, he⟩ := hdetW
  refine ⟨(transMat p (Omega N p₀)).det * e * (transMat p (Omega N p₀)).det, ?_⟩
  rw [he]; ring

end PadicM7

set_option maxHeartbeats 2000000 in
def padic_divisibility (hD : IsFundamentalDiscriminant D)
    (hp₀ : 1 ≤ p₀) (Z : Fin N → ℤ√D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp₀p : p₀ ≤ (p : ℝ))
    (hDp : kroneckerPrime D p = -1) :
    (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣
      bigM D N L (Omega N p₀) Z := id <| by
  exact PadicM7.padic_divisibility_m7 hD hp₀ Z hp hp2 hp₀p hDp

section Prop55Aux

open Polynomial
open scoped BigOperators

namespace MonomialSupport

set_option maxHeartbeats 2000000 in
def smul_eq_C_mul' {R : Type*} [CommSemiring R] (a : R) (p : Polynomial R) :
    a • p = Polynomial.C a * p := id <| by
  rw [Algebra.smul_def, Polynomial.C_eq_algebraMap]

set_option maxHeartbeats 2000000 in
def smul_eq_C_C_mul (a : ℂ) (F : Polynomial (Polynomial ℂ)) :
    a • F = Polynomial.C (Polynomial.C a) * F := id <| by
  rw [Algebra.smul_def]
  simp

set_option maxHeartbeats 2000000 in
noncomputable def mon (j k : ℕ) : Polynomial (Polynomial ℂ) := Polynomial.monomial k (Polynomial.X ^ j)

set_option maxHeartbeats 2000000 in
def coeff_mon (j k k' : ℕ) : (mon j k).coeff k' = if k = k' then Polynomial.X ^ j else 0 := id <| by
  simp [mon, Polynomial.coeff_monomial, Finsupp.single_apply]

set_option maxHeartbeats 2000000 in
def natDegree_mon (j k : ℕ) : (mon j k).natDegree ≤ k :=
  Polynomial.natDegree_monomial_le (Polynomial.X ^ j) (m := k)

set_option maxHeartbeats 2000000 in
def coeff_mon_natDegree (j k k' : ℕ) : ((mon j k).coeff k').natDegree ≤ j := id <| by
  rw [coeff_mon]
  split_ifs
  · simp
  · simp

set_option maxHeartbeats 2000000 in
noncomputable def bicoeff (F : Polynomial (Polynomial ℂ)) (j k : ℕ) : ℂ := (F.coeff k).coeff j

set_option maxHeartbeats 2000000 in
def bicoeff_mon_self (j k : ℕ) : bicoeff (mon j k) j k = 1 := id <| by
  rw [bicoeff, coeff_mon, if_pos rfl, Polynomial.coeff_X_pow, if_pos rfl]

set_option maxHeartbeats 2000000 in
def bicoeff_mon_ne {j k j' k' : ℕ} (h : j' ≠ j ∨ k' ≠ k) : bicoeff (mon j k) j' k' = 0 := id <| by
  rcases h with h | h
  · rw [bicoeff, coeff_mon]
    by_cases hc : k = k'
    · rw [if_pos hc, Polynomial.coeff_X_pow, if_neg h]
    · rw [if_neg hc, Polynomial.coeff_zero]
  · rw [bicoeff, coeff_mon, if_neg (Ne.symm h), Polynomial.coeff_zero]

set_option maxHeartbeats 2000000 in
def mon_injective : Function.Injective (fun q : ℕ × ℕ => mon q.1 q.2) := id <| by
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have h' : mon j k = mon j' k' := h
  by_cases hj : j = j'
  · subst hj
    by_cases hk : k = k'
    · subst hk; rfl
    · exfalso
      have h1 : bicoeff (mon j k) j k' = bicoeff (mon j k') j k' := by rw [h']
      rw [bicoeff_mon_ne (Or.inr (Ne.symm hk)), bicoeff_mon_self] at h1
      exact zero_ne_one h1
  · exfalso
    have h1 : bicoeff (mon j k) j' k' = bicoeff (mon j' k') j' k' := by rw [h']
    rw [bicoeff_mon_ne (Or.inl (Ne.symm hj)), bicoeff_mon_self] at h1
    exact zero_ne_one h1

set_option maxHeartbeats 2000000 in
def bicoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (∑ i ∈ s, f i) j k = ∑ i ∈ s, bicoeff (f i) j k := id <| by
  simp only [bicoeff, Polynomial.finsetSum_coeff]

set_option maxHeartbeats 2000000 in
def bicoeff_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (j k : ℕ) :
    bicoeff (a • F) j k = a * bicoeff F j k := id <| by
  rw [smul_eq_C_C_mul, bicoeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rfl

end MonomialSupport

open MonomialSupport

set_option maxHeartbeats 2000000 in
noncomputable def OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) : Polynomial (Polynomial ℂ) :=
  ∑ q : ↥Ω, c q • mon q.1.1 q.1.2

set_option maxHeartbeats 2000000 in
def bicoeff_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (j k : ℕ) :
    bicoeff (OmegaPoly Ω c) j k
      = ∑ q : ↥Ω, c q * bicoeff (mon q.1.1 q.1.2) j k := id <| by
  simp only [OmegaPoly, bicoeff_sum, bicoeff_smul]

set_option maxHeartbeats 2000000 in
def bicoeff_OmegaPoly_mem {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} {q : ℕ × ℕ} (hq : q ∈ Ω) :
    bicoeff (OmegaPoly Ω c) q.1 q.2 = c ⟨q, hq⟩ := by
  have hne : ∀ b : ↥Ω, b ≠ (⟨q, hq⟩ : ↥Ω) → q.1 ≠ b.1.1 ∨ q.2 ≠ b.1.2 := by
    intro b hb
    by_contra hc
    push Not at hc
    exact hb (Subtype.ext (Prod.ext hc.1.symm hc.2.symm))
  have key : ∑ b : ↥Ω, c b * bicoeff (mon b.1.1 b.1.2) q.1 q.2
      = c ⟨q, hq⟩ * bicoeff (mon q.1 q.2) q.1 q.2 := id <| by
    refine Finset.sum_eq_single (a := (⟨q, hq⟩ : ↥Ω)) ?_ ?_
    · intro b _ hb
      rw [bicoeff_mon_ne (hne b hb), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [bicoeff_OmegaPoly, key, bicoeff_mon_self, mul_one]

set_option maxHeartbeats 2000000 in
def OmegaPoly_ne_zero {Ω : Finset (ℕ × ℕ)} {c : ↥Ω → ℂ} (h : ∃ q, c q ≠ 0) :
    OmegaPoly Ω c ≠ 0 := id <| by
  obtain ⟨q, hq⟩ := h
  intro hzero
  have h1 : bicoeff (OmegaPoly Ω c) q.1.1 q.1.2 = c q := bicoeff_OmegaPoly_mem q.2
  rw [hzero] at h1
  simp only [bicoeff, Polynomial.coeff_zero] at h1
  exact hq h1.symm

set_option maxHeartbeats 2000000 in
def natDegree_OmegaPoly_le {Ω : Finset (ℕ × ℕ)} {N : ℕ} {c : ↥Ω → ℂ}
    (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) :
    (OmegaPoly Ω c).natDegree ≤ N - 1 := id <| by
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
    (f := fun q : ↥Ω => c q • mon q.1.1 q.1.2) ?_
  intro q _
  refine le_trans (Polynomial.natDegree_smul_le (c q) (mon q.1.1 q.1.2)) ?_
  exact le_trans (natDegree_mon q.1.1 q.1.2) (by have := hΩ q.1 q.2; omega)

set_option maxHeartbeats 2000000 in
def coeff_natDegree_OmegaPoly_le {Ω : Finset (ℕ × ℕ)} {N : ℕ} {c : ↥Ω → ℂ}
    (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N) (k : ℕ) :
    ((OmegaPoly Ω c).coeff k).natDegree ≤ N - 1 := id <| by
  rw [OmegaPoly, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ ?_
  intro q _
  rw [smul_eq_C_C_mul, Polynomial.coeff_C_mul]
  refine le_trans (Polynomial.natDegree_C_mul_le (c q) ((mon q.1.1 q.1.2).coeff k)) ?_
  exact le_trans (coeff_mon_natDegree q.1.1 q.1.2 k) (by have := hΩ q.1 q.2; omega)

section Dependence

set_option maxHeartbeats 2000000 in
def exists_coeffs_of_gramC_det_zero {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)}
    {Z : Fin N → ℤ√D} (hdet : (gramC D N L Ω Z).det = 0) :
    ∃ c : ↥Ω → ℂ, (∃ q, c q ≠ 0) ∧
      ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0 := by
  have hgram : (Matrix.gram ℂ (Theorem5_2.vLp D N L Ω Z)).det = 0 := by
    have h := Theorem5_2.gramC_eq_transpose_gram D N L Ω Z
    rw [h, Matrix.det_transpose] at hdet
    exact hdet
  have hli : ¬ LinearIndependent ℂ (Theorem5_2.vLp D N L Ω Z) := id <| by
    intro hlin
    have hne := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)
      (v := Theorem5_2.vLp D N L Ω Z)).mpr hlin
    exact hne hgram
  obtain ⟨g, hsum, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨g, ⟨i0, hi0⟩, fun k => ?_⟩
  have h := congrArg (fun w => w.ofLp k) hsum
  simpa [Theorem5_2.ofLp_vLp, Pi.smul_apply, smul_eq_mul] using h

end Dependence

namespace MonomialSupport

set_option maxHeartbeats 2000000 in
noncomputable def wHom (w₀ : ℂ) : Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom (RingHom.id _) (Polynomial.C w₀)

set_option maxHeartbeats 2000000 in
noncomputable def wEval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) : Polynomial ℂ := wHom w₀ F

set_option maxHeartbeats 2000000 in
def wEval_eq_eval (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ = F.eval (Polynomial.C w₀) := rfl

set_option maxHeartbeats 2000000 in
def wEval_mon (j k : ℕ) (w₀ : ℂ) :
    wEval (mon j k) w₀ = (Polynomial.C w₀) ^ k * Polynomial.X ^ j := id <| by
  simp [wEval, wHom, mon, Polynomial.eval₂_monomial, mul_comm]

set_option maxHeartbeats 2000000 in
def wEval_X_sub (a w₀ : ℂ) :
    wEval (Polynomial.X - Polynomial.C (Polynomial.C a)) w₀ = Polynomial.C (w₀ - a) := id <| by
  simp only [wEval, wHom, map_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.id_apply]
  simp [Polynomial.C_sub]

set_option maxHeartbeats 2000000 in
def wEval_C (p : Polynomial ℂ) (w₀ : ℂ) : wEval (Polynomial.C p) w₀ = p := id <| by
  simp [wEval, wHom]

set_option maxHeartbeats 2000000 in
def wEval_mul (F G : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (F * G) w₀ = wEval F w₀ * wEval G w₀ := map_mul _ _ _

set_option maxHeartbeats 2000000 in
def wEval_X_sub_ne_zero (a : ℂ) (w₀ : ℂ) (h : w₀ ≠ a) :
    wEval (Polynomial.X - Polynomial.C (Polynomial.C a)) w₀ ≠ 0 := id <| by
  rw [wEval_X_sub, Polynomial.C_ne_zero, sub_ne_zero]
  exact h

set_option maxHeartbeats 2000000 in
def card_bad_le_natDegree (F : Polynomial (Polynomial ℂ)) {N : ℕ} (w : Fin N → ℂ)
    (hw : Function.Injective w) (hF : F ≠ 0) :
    (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree := by
  suffices H : ∀ n : ℕ, ∀ F : Polynomial (Polynomial ℂ), F ≠ 0 → F.natDegree ≤ n →
      (Finset.univ.filter (fun i => wEval F (w i) = 0)).card ≤ F.natDegree from
    H _ F hF le_rfl
  intro n
  induction n with
  | zero =>
      intro F hF hdeg
      obtain hp := Polynomial.eq_C_of_natDegree_le_zero (le_of_eq (Nat.le_zero.mp hdeg) :
        F.natDegree ≤ 0)
      rw [hp] at hF ⊢
      have hpp : F.coeff 0 ≠ 0 := by simpa [Polynomial.C_eq_zero] using hF
      have hempty : (Finset.univ.filter (fun i => wEval (Polynomial.C (F.coeff 0)) (w i) = 0))
          = ∅ := by
        apply Finset.filter_false_of_mem
        intro i _
        rw [wEval_C]
        exact hpp
      rw [hempty, Finset.card_empty, Polynomial.natDegree_C]
  | succ n ih =>
      intro F hF hdeg
      by_cases hS : (Finset.univ.filter (fun i => wEval F (w i) = 0)).Nonempty
      · obtain ⟨i0, hi0⟩ := hS
        have hi0' : wEval F (w i0) = 0 := (Finset.mem_filter.mp hi0).2
        have hdvd : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ∣ F := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← wEval_eq_eval]
          exact hi0'
        obtain ⟨G, hG⟩ := hdvd
        have hG0 : G ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hG
          exact hF hG
        have hdegG : G.natDegree ≤ n := by
          have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
            Polynomial.natDegree_X_sub_C _
          have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero _
          have hmul : F.natDegree
              = (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree + G.natDegree := by
            rw [hG, Polynomial.natDegree_mul hone hG0]
          omega
        have hsub : (Finset.univ.filter (fun i => wEval F (w i) = 0))
            ⊆ insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hii : i = i0
          · subst hii; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert.mpr (Or.inr ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hfac : wEval F (w i) = Polynomial.C (w i - w i0) * wEval G (w i) := by
              rw [hG, wEval_mul, wEval_X_sub]
            rw [hfac] at hi
            rcases mul_eq_zero.mp hi with h1 | h1
            · exfalso
              rw [Polynomial.C_eq_zero, sub_eq_zero] at h1
              exact hii (hw h1)
            · exact h1
        calc (Finset.univ.filter (fun i => wEval F (w i) = 0)).card
            ≤ (insert i0 (Finset.univ.filter (fun i => wEval G (w i) = 0))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i => wEval G (w i) = 0)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ G.natDegree + 1 := by
              have := ih G hG0 hdegG
              omega
          _ = F.natDegree := id <| by
              have hfac : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))).natDegree = 1 :=
                Polynomial.natDegree_X_sub_C _
              have hone : (Polynomial.X - Polynomial.C (Polynomial.C (w i0))) ≠ 0 :=
                Polynomial.X_sub_C_ne_zero _
              rw [hG, Polynomial.natDegree_mul hone hG0, hfac]
              omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
noncomputable def zDeriv (F : Polynomial (Polynomial ℂ)) (ℓ : ℕ) (z₀ w₀ : ℂ) : ℂ :=
  (((Polynomial.derivative^[ℓ]) (wEval F w₀))).eval z₀

set_option maxHeartbeats 2000000 in
def wEval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (∑ i ∈ s, f i) w₀ = ∑ i ∈ s, wEval (f i) w₀ := map_sum (wHom w₀) _ _

set_option maxHeartbeats 2000000 in
def wEval_smul (a : ℂ) (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval (a • F) w₀ = Polynomial.C a * wEval F w₀ := id <| by
  rw [smul_eq_C_C_mul, wEval_mul]
  congr 1
  simpa using wEval_C (Polynomial.C a) w₀

set_option maxHeartbeats 2000000 in
def zDeriv_mon (j k ℓ : ℕ) (z₀ w₀ : ℂ) :
    zDeriv (mon j k) ℓ z₀ w₀
      = ((Nat.descFactorial j ℓ : ℕ) : ℂ) * z₀ ^ (j - ℓ) * w₀ ^ k := id <| by
  rw [zDeriv, wEval_mon, ← Polynomial.C_pow]
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc, mul_comm, mul_left_comm]

set_option maxHeartbeats 2000000 in
def zDeriv_OmegaPoly (Ω : Finset (ℕ × ℕ)) (c : ↥Ω → ℂ) (ℓ : ℕ) (z₀ w₀ : ℂ) :
    zDeriv (OmegaPoly Ω c) ℓ z₀ w₀
      = ∑ q : ↥Ω, c q * (((Nat.descFactorial q.1.1 ℓ : ℕ) : ℂ) * z₀ ^ (q.1.1 - ℓ)
          * w₀ ^ q.1.2) := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := id <| by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [zDeriv, hw, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, ← Polynomial.C_pow,
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    mul_assoc, mul_comm, mul_left_comm]

section Bridge

variable {D : ℤ} {N L : ℕ} {Ω : Finset (ℕ × ℕ)} {Z : Fin N → ℤ√D}

set_option maxHeartbeats 2000000 in
def vVecC_eq (q : ↥Ω) (ℓ : Fin L) (i : Fin N) :
    vVecC D N L Ω Z q (ℓ, i, 0)
      = ((Nat.descFactorial q.1.1 (ℓ : ℕ) : ℕ) : ℂ) * (embC D (Z i)) ^ (q.1.1 - (ℓ : ℕ))
        * (embC D (star (Z i))) ^ q.1.2 := id <| by
  simp only [vVecC, coeffO, Fin.isValue, if_pos, coeffO]
  rw [Theorem5_2.RowBound.embC_mul, Theorem5_2.RowBound.embC_mul,
    Theorem5_2.RowBound.embC_pow, Theorem5_2.RowBound.embC_pow,
    Theorem5_2.RowBound.embC_natCast]

set_option maxHeartbeats 2000000 in
def zDeriv_OmegaPoly_eq_zero {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (ℓ : Fin L) (i : Fin N) :
    zDeriv (OmegaPoly Ω c) (ℓ : ℕ) (embC D (Z i)) (embC D (star (Z i))) = 0 := id <| by
  rw [zDeriv_OmegaPoly]
  have h := hrel (ℓ, i, 0)
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h
  rw [vVecC_eq]

set_option maxHeartbeats 2000000 in
def le_rootMultiplicity {c : ↥Ω → ℂ}
    (hrel : ∀ k : Fin L × Fin N × Fin 2, ∑ j : ↥Ω, c j * vVecC D N L Ω Z j k = 0)
    (i : Fin N) (hLpos : 1 ≤ L) (hne : wEval (OmegaPoly Ω c) (embC D (star (Z i))) ≠ 0) :
    L ≤ (wEval (OmegaPoly Ω c) (embC D (star (Z i)))).rootMultiplicity (embC D (Z i)) := by
  have hmain := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors
    (p := wEval (OmegaPoly Ω c) (embC D (star (Z i)))) (t := embC D (Z i)) (n := L - 1)
    hne ?_ ?_
  · omega
  · intro m hm
    rw [Polynomial.IsRoot]
    have h := zDeriv_OmegaPoly_eq_zero (L := L) (c := c) hrel ⟨m, by omega⟩ i
    simpa [zDeriv] using h
  · have hfac : ((L - 1).factorial : ℂ) ≠ 0 := id <| by
      exact_mod_cast Nat.factorial_ne_zero (L - 1)
    exact mem_nonZeroDivisors_of_ne_zero hfac

set_option maxHeartbeats 2000000 in
def natDegree_wEval_OmegaPoly_le {c : ↥Ω → ℂ} (hΩ : ∀ q ∈ Ω, q.1 + q.2 < N)
    (w₀ : ℂ) : (wEval (OmegaPoly Ω c) w₀).natDegree ≤ N - 1 := by
  have hw : wEval (OmegaPoly Ω c) w₀
      = ∑ q : ↥Ω, Polynomial.C (c q) * ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1) := by
    rw [OmegaPoly, wEval_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [wEval_smul, wEval_mon]
  rw [hw]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ ?_
  intro q _
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  have h2 : ((Polynomial.C w₀) ^ q.1.2 * Polynomial.X ^ q.1.1).natDegree ≤ q.1.1 := id <| by
    rw [← Polynomial.C_pow]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
  have h1 : (Polynomial.C (c q)).natDegree = 0 := Polynomial.natDegree_C _
  have := hΩ q.1 q.2
  omega

set_option maxHeartbeats 2000000 in
def wEval_X_pow (k : ℕ) (w₀ : ℂ) :
    wEval ((Polynomial.X : Polynomial (Polynomial ℂ)) ^ k) w₀ = (Polynomial.C w₀) ^ k := id <| by
  simp [wEval, wHom]

set_option maxHeartbeats 1000000 in

set_option maxHeartbeats 2000000 in
def wEval_mem_span_coeff (F : Polynomial (Polynomial ℂ)) (w₀ : ℂ) :
    wEval F w₀ ∈ Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) :
        Set (Polynomial ℂ)) := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hgoal : Submodule.span ℂ
      (↑((Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)) : Set (Polynomial ℂ))
      = Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by rw [hT]
  rw [hgoal]
  have hsum : wEval F w₀ = ∑ k ∈ F.support, (w₀ ^ k) • F.coeff k := by
    have hF : F = ∑ k ∈ F.support, Polynomial.C (F.coeff k) * Polynomial.X ^ k :=
      F.as_sum_support_C_mul_X_pow
    conv_lhs => rw [hF]
    rw [wEval_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wEval_mul, wEval_C, wEval_X_pow, smul_eq_C_mul', ← Polynomial.C_pow, mul_comm]
  rw [hsum]
  refine Submodule.sum_mem (p := Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (f := fun k => (w₀ ^ k) • F.coeff k) ?_
  intro k hk
  exact Submodule.smul_mem (Submodule.span ℂ (↑T : Set (Polynomial ℂ)))
    (w₀ ^ k) (by
    by_cases hle : k ≤ F.natDegree
    · have hk' : k ∈ Finset.range (F.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      have hmem : F.coeff k ∈ T := id <| by
        rw [hT]
        exact Finset.mem_image.mpr ⟨k, hk', rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr hmem)
    · have hzero : F.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hle)
      rw [hzero]
      exact Submodule.zero_mem _)

set_option maxHeartbeats 1000000 in

set_option maxHeartbeats 2000000 in
def finrank_polySpan_wEval_le {m : ℕ} (F : Polynomial (Polynomial ℂ)) (w : Fin m → ℂ)
    (f : Fin m → Polynomial ℂ) (hf : ∀ i, f i = wEval F (w i)) :
    Module.finrank ℂ (polySpan f) ≤ F.natDegree + 1 := by
  set T : Finset (Polynomial ℂ) := (Finset.range (F.natDegree + 1)).image (fun k => F.coeff k)
    with hT
  have hle : polySpan f ≤ Submodule.span ℂ (↑T : Set (Polynomial ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [hf i]
    exact wEval_mem_span_coeff F (w i)
  have : Module.Finite ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Module.Finite.span_of_finite ℂ (Finset.finite_toSet T)
  have h1 : Module.finrank ℂ (polySpan f)
      ≤ Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) :=
    Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ ↥(Submodule.span ℂ (↑T : Set (Polynomial ℂ))) ≤ T.card :=
    finrank_span_finset_le_card T
  have h3 : T.card ≤ F.natDegree + 1 := id <| by
    rw [hT]
    exact le_trans Finset.card_image_le (by simp)
  omega

end Bridge

set_option maxHeartbeats 2000000 in
def wdeg_OmegaPoly_lt {D : ℤ} {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀) {c : ↥(Omega N p₀) → ℂ}
    (hc : ∃ q, c q ≠ 0) :
    p₀ * ((OmegaPoly (Omega N p₀) c).natDegree : ℝ) < (N : ℝ) := by
  set F := OmegaPoly (Omega N p₀) c with hF
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hc
  have hcoeff : F.coeff F.natDegree ≠ 0 := id <| by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  by_contra hcon
  push Not at hcon

  have hzero : ∀ q : ↥(Omega N p₀), q.1.2 = F.natDegree → c q = 0 := by
    intro q hq
    by_contra hcq
    have hmem : q.1 ∈ Omega N p₀ := q.2
    have := Omega_mem_wDegree (N := N) (p₀ := p₀) hp₀ (q := q.1) hmem
    rw [hq] at this
    exact absurd this (not_lt.mpr hcon)
  have hcoeffk : ∀ k : ℕ, F.coeff k = ∑ q : ↥(Omega N p₀),
      (if q.1.2 = k then c q • Polynomial.X ^ q.1.1 else 0) := by
    intro k
    rw [hF, OmegaPoly, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_eq_C_C_mul, Polynomial.coeff_C_mul, MonomialSupport.coeff_mon]
    split_ifs with hk
    · exact (smul_eq_C_mul' _ _).symm
    · simp
  have hsum0 : F.coeff F.natDegree = 0 := by
    rw [hcoeffk F.natDegree]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hk : q.1.2 = F.natDegree
    · rw [if_pos hk, hzero q hk, zero_smul]
    · rw [if_neg hk]
  exact hcoeff hsum0

end MonomialSupport

namespace Theorem5_2

set_option maxHeartbeats 2000000 in
def fundamentalDiscriminant_ne_sq {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    ∀ n : ℤ, D ≠ n * n := id <| by
  obtain ⟨-, hD1, hcases⟩ := hD
  intro n hn
  rcases hcases with ⟨-, hSq⟩ | ⟨m, hm, hm4, hmSq⟩
  ·
    have hdvd : n * n ∣ D := ⟨1, by rw [hn, mul_one]⟩
    have hu : IsUnit n := hSq n hdvd
    rw [Int.isUnit_iff] at hu
    rcases hu with h | h
    · exact hD1 (by rw [hn, h]; norm_num)
    · exact hD1 (by rw [hn, h]; norm_num)
  ·

    have h2 : (2 : ℤ) ∣ n := by
      have hdvd : (2 : ℤ) ∣ n ^ 2 := by
        have hnn : (2 : ℤ) ∣ n * n := ⟨2 * m, by rw [← hn, hm]; ring⟩
        simpa [pow_two] using hnn
      exact Int.prime_two.dvd_of_dvd_pow hdvd
    obtain ⟨j, hj⟩ := h2
    have hnn : D = 4 * (j * j) := by
      rw [hn, hj]
      ring
    have hmj : m = j * j := by
      have h4 : 4 * (j * j) = 4 * m := by rw [← hnn, hm]
      linarith
    have hdvdm : j * j ∣ m := ⟨1, by rw [hmj, mul_one]⟩
    have hu : IsUnit j := hmSq j hdvdm
    rw [Int.isUnit_iff] at hu
    rcases hu with h | h
    · rw [h] at hmj
      rw [hmj] at hm4
      norm_num at hm4
    · rw [h] at hmj
      rw [hmj] at hm4
      norm_num at hm4

set_option maxHeartbeats 2000000 in
def embC_re_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).re = (A.re : ℝ) := id <| by
  rw [embC, if_neg hD]
  simp

set_option maxHeartbeats 2000000 in
def embC_im_of_neg {D : ℤ} (hD : ¬ 0 ≤ D) (A : ℤ√D) :
    (embC D A).im = (A.im : ℝ) * Real.sqrt (absD D) := id <| by
  rw [embC, if_neg hD]
  simp

set_option maxHeartbeats 2000000 in
def embC_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    Function.Injective (embC D) := by
  intro A B hAB
  have hnsq := fundamentalDiscriminant_ne_sq hD
  rcases le_or_gt 0 D with hD0 | hDneg
  ·
    have habs : absD D = (D : ℝ) := by
      rw [absD, abs_of_nonneg]
      exact_mod_cast hD0
    have h : Zsqrtd.toReal hD0 A = Zsqrtd.toReal hD0 B := id <| by
      rw [Zsqrtd.toReal_apply, Zsqrtd.toReal_apply]
      have h' := congrArg Complex.re hAB
      simp only [embC, if_pos hD0, Complex.ofReal_re] at h'
      rwa [habs] at h'
    exact Zsqrtd.toReal_injective hD0 hnsq h
  ·

    have hDnot : ¬ 0 ≤ D := not_le.2 hDneg
    have habs : (0 : ℝ) < absD D := by
      have h1 : absD D = -((D : ℝ)) := by
        rw [absD, abs_of_neg]
        exact_mod_cast hDneg
      rw [h1]
      have h2 : (D : ℝ) < 0 := by exact_mod_cast hDneg
      linarith
    have hs : Real.sqrt (absD D) ≠ 0 := (Real.sqrt_pos.2 habs).ne'
    have hre : A.re = B.re := by
      have h' := congrArg Complex.re hAB
      rw [embC_re_of_neg hDnot, embC_re_of_neg hDnot] at h'
      exact_mod_cast h'
    have him : A.im = B.im := by
      have h' := congrArg Complex.im hAB
      rw [embC_im_of_neg hDnot, embC_im_of_neg hDnot] at h'
      have h'' : (A.im : ℝ) = (B.im : ℝ) := mul_right_cancel₀ hs h'
      exact_mod_cast h''
    exact Zsqrtd.ext hre him

set_option maxHeartbeats 2000000 in
def embC_star_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    Function.Injective (fun A : ℤ√D => embC D (star A)) := id <| by
  intro A B hAB
  have h : star A = star B := embC_injective hD hAB
  simpa using h

set_option maxHeartbeats 2000000 in
def embC_comp_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (Z i)) :=
  fun _ _ h => hZ (embC_injective hD h)

set_option maxHeartbeats 2000000 in
def embC_star_comp_injective {D : ℤ} (hD : IsFundamentalDiscriminant D) {N : ℕ}
    {Z : Fin N → ℤ√D} (hZ : Function.Injective Z) :
    Function.Injective (fun i : Fin N => embC D (star (Z i))) :=
  fun _ _ h => hZ (embC_star_injective hD h)

end Theorem5_2

set_option maxHeartbeats 2000000 in
def endgame_real {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : (N : ℝ) - (D : ℝ) ≤ (m : ℝ)) (hmN : (m : ℝ) ≤ (N : ℝ))
    (hr : (r : ℝ) ≤ (D : ℝ) + 1) (hrm : (r : ℝ) ≤ (m : ℝ)) (hr1 : 1 ≤ r) :
    (r : ℝ) * ((N : ℝ) - 1) + ((r : ℝ) - 1) * ((m : ℝ) - (r : ℝ)) < (m : ℝ) * (L : ℝ) := id <| by
  have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r

  have hDN : (D : ℝ) < (N : ℝ) := by
    have h1 : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    linarith

  have h2D : 2 * (D : ℝ) < (L : ℝ) := by
    have h1 : 2 * (D : ℝ) < 2 * (N : ℝ) / p₀ := by
      rw [lt_div_iff₀ hp0]
      nlinarith
    linarith
  have hLge : 2 * (D : ℝ) + 1 ≤ (L : ℝ) := by
    have hlt : 2 * D < L := by
      have hcast : ((2 * D : ℕ) : ℝ) < (L : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hle : 2 * D + 1 ≤ L := by omega
    have : ((2 * D + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
    simpa using this

  have hmain : (r : ℝ) * ((N : ℝ) - (r : ℝ)) < (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
    by_cases hcase : 2 * D + 2 ≤ N
    ·
      have hcaseR : (2 * (D : ℝ) + 2) ≤ (N : ℝ) := by exact_mod_cast hcase
      have hkey : (r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1)
          ≤ ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        have hfac : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
            - ((r : ℝ) * ((N : ℝ) - (r : ℝ)) + ((D : ℝ) + 1))
            = (((D : ℝ) + 1) - (r : ℝ)) * (2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ)) := by
          ring
        have h1 : (0 : ℝ) ≤ ((D : ℝ) + 1) - (r : ℝ) := by linarith
        have h2 : (0 : ℝ) ≤ 2 * (N : ℝ) - 2 * (D : ℝ) - 1 - (r : ℝ) := by
          nlinarith
        nlinarith [mul_nonneg h1 h2]
      have hstep1 : ((N : ℝ) - (D : ℝ)) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hm
        linarith
      have hstep2 : (m : ℝ) * (2 * (D : ℝ) + 2 - (r : ℝ))
          ≤ (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_left _ hm0
        linarith
      linarith
    ·
      have hcaseR : ((N : ℝ)) < 2 * (D : ℝ) + 2 := by
        have : ((2 * D + 2 : ℕ) : ℝ) > (N : ℝ) := by
          have hlt : N < 2 * D + 2 := by omega
          exact_mod_cast hlt
        simpa using this

      have hLN : (N : ℝ) ≤ (L : ℝ) := by
        have hprod : p₀ * ((N : ℝ) - 1) < 2 * (N : ℝ) := by
          have hNI : N ≤ 2 * D + 1 := by omega
          have h2D' : ((N : ℝ) - 1) ≤ 2 * (D : ℝ) := by
            have : (N : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hNI
            linarith
          have h1 : p₀ * ((N : ℝ) - 1) ≤ p₀ * (2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left h2D' (le_of_lt hp0)
          nlinarith
        have hlt : ((N : ℝ) - 1) < (L : ℝ) := by
          rcases Nat.eq_zero_or_pos N with hzero | hpos
          · omega
          · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
            by_contra hcon
            push Not at hcon
            have h2 : p₀ * (L : ℝ) ≤ p₀ * ((N : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hcon (le_of_lt hp0)
            have h3 : 2 * (N : ℝ) ≤ p₀ * (L : ℝ) := by
              have h4 := hL
              rw [div_le_iff₀ hp0] at h4
              linarith
            linarith
        have hcast : ((N - 1 : ℕ) : ℝ) < (L : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          push_cast
          linarith
        have hlt2 : N - 1 < L := by exact_mod_cast hcast
        have : N ≤ L := by omega
        exact_mod_cast this
      have hstep1 : (m : ℝ) * ((L : ℝ) - (r : ℝ) + 1) ≥ (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have : ((N : ℝ) - (r : ℝ) + 1) ≤ ((L : ℝ) - (r : ℝ) + 1) := by linarith
        exact mul_le_mul_of_nonneg_left this hm0
      have hstep2 : (m : ℝ) * ((N : ℝ) - (r : ℝ) + 1) ≥ (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) := by
        have hNr : (0 : ℝ) ≤ (N : ℝ) - (r : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right hrm hNr
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hstep3 : (r : ℝ) * ((N : ℝ) - (r : ℝ) + 1) > (r : ℝ) * ((N : ℝ) - (r : ℝ)) := by
        nlinarith
      linarith
  nlinarith [hmain]

set_option maxHeartbeats 2000000 in
def endgame_int {N L m D r : ℕ} {p₀ : ℝ}
    (hp : 1 ≤ p₀) (hN : 1 ≤ N) (hD : p₀ * (D : ℝ) < (N : ℝ))
    (hL : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (hm : N - D ≤ m) (hmN : m ≤ N) (hr : r ≤ D + 1) (hrm : r ≤ m) (hr1 : 1 ≤ r) :
    (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) := by
  have hDle : D ≤ N := by
    have hp0 : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp
    have hDR : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have : (D : ℝ) ≤ p₀ * (D : ℝ) := by nlinarith
    have : (D : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hmR : (N : ℝ) - (D : ℝ) ≤ (m : ℝ) := by
    have h1 : ((N - D : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rwa [Nat.cast_sub hDle] at h1
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hrR : (r : ℝ) ≤ (D : ℝ) + 1 := by
    have : ((r : ℕ) : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    simpa using this
  have hrmR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
  have hreal := endgame_real hp hN hD hL hmR hmNR hrR hrmR hr1
  have hcast : (((r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) : ℤ) : ℝ)
      < (((m : ℤ) * (L : ℤ) : ℤ) : ℝ) := id <| by
    push_cast
    linarith
  exact_mod_cast hcast

end Prop55Aux

set_option maxHeartbeats 2000000 in
def proposition_5_5 (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hp₀ : 1 ≤ p₀) (hL : 1 ≤ L)
    (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) :
    bigM D N L (Omega N p₀) Z ≠ 0 := id <| by
  classical
  intro hzero
  have hp₀pos : (0 : ℝ) < p₀ := lt_of_lt_of_le zero_lt_one hp₀

  have hdet : (gramC D N L (Omega N p₀) Z).det = 0 := by
    have h := bigM_eq_det_gramC hD N L (Omega N p₀) Z
    rw [hzero] at h
    simpa using h.symm

  obtain ⟨c, hcne, hrel⟩ := exists_coeffs_of_gramC_det_zero hdet

  let F : Polynomial (Polynomial ℂ) := OmegaPoly (Omega N p₀) c
  have hFne : F ≠ 0 := OmegaPoly_ne_zero hcne
  have hΩtot : ∀ q ∈ Omega N p₀, q.1 + q.2 < N := fun q hq => Omega_mem_totalDegree hp₀ hq
  have hDlt : p₀ * (F.natDegree : ℝ) < (N : ℝ) :=
    MonomialSupport.wdeg_OmegaPoly_lt (D := D) hp₀pos hcne

  let w : Fin N → ℂ := fun i => embC D (star (Z i))
  have hw_inj : Function.Injective w := Theorem5_2.embC_star_comp_injective hD hZ
  let bad : Finset (Fin N) := Finset.univ.filter (fun i => MonomialSupport.wEval F (w i) = 0)
  have hbad : bad.card ≤ F.natDegree :=
    MonomialSupport.card_bad_le_natDegree F w hw_inj hFne

  let G := {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
  let m := Fintype.card G
  have hsum_raw : (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) = 0)).card
      + Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0} = N := by
    have hcard : Fintype.card {i : Fin N // MonomialSupport.wEval F (w i) ≠ 0}
        = (Finset.univ.filter (fun i : Fin N => MonomialSupport.wEval F (w i) ≠ 0)).card :=
      Fintype.card_subtype _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N)))
      (p := fun i => MonomialSupport.wEval F (w i) = 0)
    rw [hcard]
    simpa using hsplit
  have hmcard : m = N - bad.card := by
    have h := hsum_raw
    dsimp only [m, G, bad] at h ⊢
    omega
  have hm_le : N - F.natDegree ≤ m := by
    have h := Nat.sub_le_sub_left hbad N
    omega
  have hmN : m ≤ N := by omega
  have hm1 : 1 ≤ m := by
    have h1 : F.natDegree < N := by
      have : (F.natDegree : ℝ) ≤ p₀ * (F.natDegree : ℝ) := by
        nlinarith
      have h2 : (F.natDegree : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast h2
    omega

  let e : G ≃ Fin m := Fintype.equivFin G
  let w' : Fin m → ℂ := fun t => w (e.symm t).1
  let f : Fin m → Polynomial ℂ := fun t => MonomialSupport.wEval F (w' t)
  let z : Fin m → ℂ := fun t => embC D (Z (e.symm t).1)
  have hf : ∀ t, f t ≠ 0 := fun t => (e.symm t).2
  have hz : Function.Injective z := by
    intro s t hst
    have h1 : (e.symm s).1 = (e.symm t).1 := Theorem5_2.embC_comp_injective hD hZ hst
    exact e.symm.injective (Subtype.ext h1)
  have hdeg : ∀ t, (f t).natDegree ≤ N - 1 := fun t =>
    MonomialSupport.natDegree_wEval_OmegaPoly_le hΩtot (w' t)
  have hmult : ∀ t, L ≤ Polynomial.rootMultiplicity (z t) (f t) := fun t =>
    MonomialSupport.le_rootMultiplicity hrel (e.symm t).1 hL (e.symm t).2

  let r : ℕ := Module.finrank ℂ (polySpan f)
  have hstrong : (∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ))
      ≤ (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) := by
    have h := lemma_5_4_strong (k := ℂ) (m := m) (d := N - 1) f z hf hdeg hz
    have hcast : (((N - 1 : ℕ)) : ℤ) = (N : ℤ) - 1 := by
      have h1 : 1 ≤ N := hN
      omega
    simpa [r, hcast] using h
  have hlower : (m : ℤ) * (L : ℤ)
      ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
    have h1 : ∑ t : Fin m, (L : ℤ)
        ≤ ∑ t : Fin m, (Polynomial.rootMultiplicity (z t) (f t) : ℤ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact_mod_cast hmult t
    simpa using h1
  have hrle : r ≤ m := by
    have h : Set.finrank ℂ (Set.range f) ≤ m := by
      simpa using finrank_range_le_card (R := ℂ) f
    exact h
  have hrspan : r ≤ F.natDegree + 1 :=
    MonomialSupport.finrank_polySpan_wEval_le F w' f (fun t => rfl)
  have hr1 : 1 ≤ r := by
    obtain ⟨t⟩ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hne : f t ≠ 0 := hf t
    have : Module.Finite ℂ (polySpan f) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range f)
    have hle : Submodule.span ℂ {f t} ≤ polySpan f := by
      refine Submodule.span_le.mpr ?_
      rintro _ rfl
      exact Submodule.subset_span ⟨t, rfl⟩
    have hone : Module.finrank ℂ (Submodule.span ℂ {f t}) = 1 := finrank_span_singleton hne
    have hmono : Module.finrank ℂ (Submodule.span ℂ {f t}) ≤ Module.finrank ℂ (polySpan f) :=
      Submodule.finrank_mono hle
    omega

  have hend : (r : ℤ) * ((N : ℤ) - 1) + ((r : ℤ) - 1) * ((m : ℤ) - (r : ℤ)) < (m : ℤ) * (L : ℤ) :=
    endgame_int (p₀ := p₀) hp₀ hN hDlt hL_lower hm_le hmN hrspan hrle hr1
  omega

section JmixReduction

set_option maxHeartbeats 2000000 in
def nat_div_cast_sub_one_le (n m : ℕ) : (n : ℝ) / m - 1 ≤ (n / m : ℕ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · have hcast : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
      have h := Nat.div_add_mod n m
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      push_cast at this
      linarith
    have h2 : ((n % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt n hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hkey : (n : ℝ) / (m : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := id <| by
      rw [div_le_iff₀ hmpos]
      nlinarith [hcast, h2]
    linarith

set_option maxHeartbeats 2000000 in
noncomputable def inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) : Finset ℕ :=
  (((range (N + 1)).filter Nat.Prime).filter (fun p : ℕ => p₀ ≤ (p : ℝ))).filter
    (fun p : ℕ => kroneckerPrime D p = -1)

set_option maxHeartbeats 2000000 in
def mem_inertPrimes {D : ℤ} {N : ℕ} {p₀ : ℝ} {p : ℕ} :
    p ∈ inertPrimes D N p₀ ↔
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 := id <| by
  simp [inertPrimes, and_assoc]

set_option maxHeartbeats 2000000 in
def inertSumGe_eq_sum_inertPrimes (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N = ∑ p ∈ inertPrimes D N p₀, Real.log p / p := id <| by
  unfold inertSumGe inertPrimes
  conv_rhs => rw [Finset.sum_filter]

set_option maxHeartbeats 2000000 in
def le_padicValNat_of_dvd {p k : ℕ} (hp : p.Prime) {M : ℤ} (hM : M ≠ 0)
    (h : (p : ℤ) ^ k ∣ M) : k ≤ padicValNat p M.natAbs := by
  have hnat : M.natAbs ≠ 0 := by simpa [Int.natAbs_eq_zero] using hM
  have hdvd : p ^ k ∣ M.natAbs := id <| by
    rw [← Int.natCast_dvd]
    push_cast
    exact h
  exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hnat).mp hdvd

set_option maxHeartbeats 2000000 in
def log_abs_bigM_ge {D : ℤ} {N L : ℕ} {p₀ : ℝ} (hp₀ : 2 < p₀) (hN : 1 ≤ N)
    (Z : Fin N → ℤ√D) (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z) :
    2 * rBareSum N p₀ * inertSumGe D p₀ N - 2 * (J N p₀ : ℝ) * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
  set M := bigM D N L (Omega N p₀) Z with hMdef
  have hM' : M ≠ 0 := hM
  have hmem : ∀ p ∈ inertPrimes D N p₀,
      p ≤ N ∧ p.Prime ∧ p₀ ≤ (p : ℝ) ∧ kroneckerPrime D p = -1 :=
    fun p hp => mem_inertPrimes.mp hp
  have hsub : inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := id <| by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hmem p hp
    simp [Nat.lt_succ_iff, h2, h1]

  have hlog1 : ∑ p ∈ inertPrimes D N p₀,
      ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p
        ≤ Real.log |(M : ℝ)| := by
    refine le_trans (le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)) (log_product_prime_sum_le hM' N)
    · intro p hp
      obtain ⟨-, hpp, hp0, hkr⟩ := hmem p hp
      have hp2 : p ≠ 2 := by
        have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hp₀ hp0
        intro h; rw [h] at this; norm_num at this
      have hk : 2 * ∑ q : ↥(Omega N p₀), q.1.1 / p ≤ padicValNat p M.natAbs :=
        le_padicValNat_of_dvd hpp hM' (hpadic p hpp hp2 hp0 hkr)
      have hcast : ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ)
          ≤ (padicValNat p M.natAbs : ℝ) := by exact_mod_cast hk
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right hcast hlogp
    · intro p hp _
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have h1 : (0 : ℝ) ≤ (padicValNat p M.natAbs : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_nonneg h1 h2

  have hK : ∀ p ∈ inertPrimes D N p₀,
      rBareSum N p₀ / p - (J N p₀ : ℝ)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
    intro p hp
    have hpp : p.Prime := (hmem p hp).2.1
    have hp0 : p ≠ 0 := hpp.ne_zero
    have h1 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        ≤ ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by
      calc ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
          ≤ ∑ q : ↥(Omega N p₀), ((q.1.1 / p : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun q _ => nat_div_cast_sub_one_le _ _)
        _ = ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) := by push_cast; ring
    have hs : ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := by
      rw [rBareSum]
      exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))
    have hc : ∑ _q : ↥(Omega N p₀), (1 : ℝ) = (J N p₀ : ℝ) := by simp [J]
    have hdiv : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p) = rBareSum N p₀ / p := by
      rw [← Finset.sum_div, hs]
    have h2 : ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) / p - 1)
        = rBareSum N p₀ / p - (J N p₀ : ℝ) := by
      rw [Finset.sum_sub_distrib, hdiv, hc]
    linarith [h1, h2]
  have hfloor : rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
      - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p)
      ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    have hstep : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        ≤ ∑ p ∈ inertPrimes D N p₀,
          ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hlogp : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast hpp.one_le)
      exact mul_le_mul_of_nonneg_right (hK p hp) hlogp
    have hsplit : ∑ p ∈ inertPrimes D N p₀,
        (rBareSum N p₀ / p - (J N p₀ : ℝ)) * Real.log p
        = rBareSum N p₀ * (∑ p ∈ inertPrimes D N p₀, Real.log p / p)
          - (J N p₀ : ℝ) * (∑ p ∈ inertPrimes D N p₀, Real.log p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpp : p.Prime := (hmem p hp).2.1
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      field_simp
    rwa [hsplit] at hstep

  have hTle : ∑ p ∈ inertPrimes D N p₀, Real.log p ≤ (N : ℝ) * Real.log 4 := by
    have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p
        ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have h2 : ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p
        = primeSum (fun p => Real.log p) N := rfl
    linarith [h1, chebyshev_theta N]

  have hJnn : (0 : ℝ) ≤ (J N p₀ : ℝ) := Nat.cast_nonneg _
  have hlog2 : 2 * (∑ p ∈ inertPrimes D N p₀,
      ((∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p)
      = ∑ p ∈ inertPrimes D N p₀,
        ((2 * ∑ q : ↥(Omega N p₀), q.1.1 / p : ℕ) : ℝ) * Real.log p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    push_cast
    ring
  rw [inertSumGe_eq_sum_inertPrimes]
  rw [← hlog2] at hlog1
  nlinarith [hlog1, hfloor, hTle, hJnn]

set_option maxHeartbeats 2000000 in
def inertPrimes_subset (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertPrimes D N p₀ ⊆ (range (N + 1)).filter Nat.Prime := id <| by
  intro p hp
  obtain ⟨h1, h2, -, -⟩ := mem_inertPrimes.mp hp
  simp [Nat.lt_succ_iff, h2, h1]

set_option maxHeartbeats 2000000 in
def inertSumGe_le_primeSum (D : ℤ) (N : ℕ) (p₀ : ℝ) :
    inertSumGe D p₀ N ≤ primeSum (fun p => Real.log p / p) N := by
  rw [inertSumGe_eq_sum_inertPrimes]
  have h1 : ∑ p ∈ inertPrimes D N p₀, Real.log p / p
      ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p := id <| by
    refine Finset.sum_le_sum_of_subset_of_nonneg (inertPrimes_subset D N p₀) ?_
    intro p hp _
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le)) (Nat.cast_nonneg _)
  have h2 : (∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p)
      = primeSum (fun p => Real.log p / p) N := rfl
  linarith [h1]

set_option maxHeartbeats 2000000 in
def sum_fst_eq_rBareSum (N : ℕ) (p₀ : ℝ) :
    ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) = rBareSum N p₀ := id <| by
  rw [rBareSum]
  exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.1 : ℝ))

set_option maxHeartbeats 2000000 in
def sum_one_coe (N : ℕ) (p₀ : ℝ) :
    ∑ _q : ↥(Omega N p₀), (1 : ℝ) = (J N p₀ : ℝ) := by simp [J]

set_option maxHeartbeats 2000000 in
def jmix_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ))) :
    rSum N p₀ *
        (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
          1 / 4 * Real.log (absD D)) ≤
      (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) +
        (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) := id <| by
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set Sr : ℝ := ∑ q : ↥(Omega N p₀), (q.1.1 : ℝ) with hSr
  set Ss : ℝ := ∑ q : ↥(Omega N p₀), (q.1.2 : ℝ) with hSs
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set S : ℝ := inertSumGe D p₀ N with hSdef
  set A2 : ℝ := ∑ q : ↥(Omega N p₀),
    (((q.1.1 + q.1.2 : ℕ) : ℝ)) * (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) with hA2
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcard : (((Omega N p₀).card : ℕ) : ℝ) = Jc := by rw [hJc, J]

  have hΩ : ∀ q ∈ Omega N p₀, q.1 + q.2 < N :=
    fun q hq => Omega_mem_totalDegree hp₀1 hq
  have hArch0 := archimedean hD hN hL (Omega N p₀) Z hZb hΩ

  have hLow0 := log_abs_bigM_ge (D := D) (N := N) (L := L) (p₀ := p₀) hp₀ hN Z hM hpadic

  have hmert : S ≤ Real.log (4 * (N : ℝ)) := by
    rw [hSdef]
    linarith [inertSumGe_le_primeSum D N p₀, hmertens]

  have hArch : Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| ≤
      Jc * Real.log (2 * (N : ℝ) * (L : ℝ)) + 2 * (L : ℝ) * Jc * Real.log (N : ℝ) + A2 := by
    have h := hArch0
    rw [hcard, ← hA2] at h
    simpa using h
  have hLow : 2 * Sr * S - 2 * Jc * ((N : ℝ) * Real.log 4)
      ≤ Real.log |(bigM D N L (Omega N p₀) Z : ℝ)| := by
    have h := hLow0
    rw [← sum_fst_eq_rBareSum, ← hSr, ← hSdef, ← hJc] at h
    simpa using h

  have hsumAdd : ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) = Sr + Ss := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) = (q.1.1 : ℝ) + (q.1.2 : ℝ) := by
      intro q; push_cast; ring
    rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_add_distrib, ← hSr, ← hSs]
  have hA2eq : A2 = 2 * (Sr + Ss) * L4 := by
    have hstep : ∀ q : ↥(Omega N p₀),
        (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D))
          = 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
      intro q; rw [hL4]; ring
    calc A2 = ∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ)) *
            (Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (absD D)) := hA2
      _ = ∑ q : ↥(Omega N p₀), 2 * ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) :=
            Finset.sum_congr rfl (fun q _ => hstep q)
      _ = 2 * ∑ q : ↥(Omega N p₀), ((((q.1.1 + q.1.2 : ℕ) : ℝ)) * L4) := by
            rw [Finset.mul_sum]
      _ = 2 * ((∑ q : ↥(Omega N p₀), (((q.1.1 + q.1.2 : ℕ) : ℝ))) * L4) := by
            rw [Finset.sum_mul]
      _ = 2 * ((Sr + Ss) * L4) := by rw [hsumAdd]
      _ = 2 * (Sr + Ss) * L4 := by ring

  have hhalf : ∑ _q : ↥(Omega N p₀), (1 / 2 : ℝ) = Jc / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJc, J]
    simp
    ring
  have hrSum : rSum N p₀ = Sr + Jc / 2 := by
    have hcoe : rSum N p₀ = ∑ q : ↥(Omega N p₀), ((q.1.1 : ℝ) + 1 / 2) := by
      rw [rSum]
      exact (Finset.sum_coe_sort (s := Omega N p₀)
        (f := fun q : ℕ × ℕ => (q.1 : ℝ) + 1 / 2)).symm
    rw [hcoe, Finset.sum_add_distrib, ← hSr, hhalf]

  have hsSum : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4 = Ss * L4 - Jc / 2 * L4 := by
    have hsub : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ss - Jc / 2 := by
      rw [Finset.sum_sub_distrib, ← hSs, hhalf]
    calc ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) * L4
        = (∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2)) * L4 := by rw [Finset.sum_mul]
      _ = (Ss - Jc / 2) * L4 := by rw [hsub]
      _ = Ss * L4 - Jc / 2 * L4 := by ring

  have h1 : Sr * S ≤ Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
      (L : ℝ) * Jc * Real.log (N : ℝ) + (Sr + Ss) * L4 + Jc * ((N : ℝ) * Real.log 4) := by
    rw [hA2eq] at hArch
    linarith [hArch, hLow]
  have h2 : Jc / 2 * S ≤ Jc / 2 * Real.log (4 * (N : ℝ)) := by
    refine mul_le_mul_of_nonneg_left hmert ?_
    rw [hJc]; positivity
  have hgoal : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
      1 / 4 * Real.log (absD D)) = (Sr + Jc / 2) * (S - L4) := by
    rw [hL4, hSdef, hrSum]
    ring
  rw [hgoal, hsSum]
  have hmain : Sr * S - Sr * L4 + Jc / 2 * S - Jc / 2 * L4
      ≤ Jc / 2 * Real.log (4 * (N : ℝ)) + Jc * ((N : ℝ) * Real.log 4) +
        Jc / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * Jc * Real.log (N : ℝ) +
        (Ss * L4 - Jc / 2 * L4) := by
    linarith [h1, h2]
  linarith [hmain]

end JmixReduction

set_option maxHeartbeats 2000000 in
def jmix (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N)
    (hp₀ : 2 < p₀) (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z) :
    rSum N p₀ *
        (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
          1 / 4 * Real.log (absD D)) ≤
      (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) +
        (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) := id <| by
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  exact jmix_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb
    (proposition_5_5 D N L p₀ hD hN hp₀1 hL hL_lower Z hZ)
    (fun p hpp hp2 hp0 hkr => padic_divisibility D N L p₀ hD hp₀1 Z hpp hp2 hp0 hkr)
    (mertens_upper hN)

end Parameters

set_option maxHeartbeats 2000000 in
noncomputable def auxiliaryBound (D : ℤ) (N L : ℕ) (p₀ : ℝ) : ℝ :=
  1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) +
    Real.log p₀ + mfun p₀ +
    3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 *
      (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
        (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ)) / (N : ℝ) +
    (1 + 3 / (N : ℝ)) *
      (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) / p₀

set_option maxHeartbeats 2000000 in
def prime_log_div_nonneg {p : ℕ} (hp : p.Prime) : (0 : ℝ) ≤ Real.log p / p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)

set_option maxHeartbeats 2000000 in
def primeSum_log_div_nonneg (N : ℕ) : (0 : ℝ) ≤ primeSum (fun p => Real.log p / p) N := id <| by
  refine Finset.sum_nonneg (fun p hp => ?_)
  exact prime_log_div_nonneg (Finset.mem_filter.mp hp).2

set_option maxHeartbeats 2000000 in
def log_add_mfun_nonneg (x : ℝ) : 0 ≤ Real.log x + mfun x := id <| by
  have h := primeSum_log_div_nonneg ⌊x⌋₊
  simp only [mfun]
  linarith

set_option maxHeartbeats 2000000 in
def siegel_char_est_of_inputs {D : ℤ} {N L : ℕ} {p₀ : ℝ}
    (hD : IsFundamentalDiscriminant D) (hN : 1 ≤ N) (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z)
    (hM : bigM D N L (Omega N p₀) Z ≠ 0)
    (hpadic : ∀ (p : ℕ), p.Prime → p ≠ 2 → p₀ ≤ (p : ℝ) →
      kroneckerPrime D p = -1 →
      (p : ℤ) ^ (2 * ∑ q : ↥(Omega N p₀), q.1.1 / p) ∣ bigM D N L (Omega N p₀) Z)
    (hmertens : primeSum (fun p => Real.log p / p) N ≤ Real.log (4 * (N : ℝ)))
    (hJ : (J N p₀ : ℝ) ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀))
    (hR : (N : ℝ) ^ 3 / (6 * p₀) ≤ rSum N p₀)
    (hSs : sSum N p₀ ≤ (N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := by
  have hp₀' : (0 : ℝ) < p₀ := lt_trans (by norm_num) hp₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hD3 : (3 : ℝ) ≤ absD D := three_le_absD hD
  have hlog4N : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogD : 0 ≤ Real.log (absD D) := Real.log_nonneg (by linarith)
  have hlog2NL : 0 ≤ Real.log (2 * (N : ℝ) * (L : ℝ)) := Real.log_nonneg (by nlinarith)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set L4 : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D) with hL4
  set R : ℝ := rSum N p₀ with hRdef
  set Jc : ℝ := (J N p₀ : ℝ) with hJc
  set A : ℝ := 1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) +
    (N : ℝ) * Real.log 4 + (L : ℝ) * Real.log (N : ℝ) with hA
  set S : ℝ := inertSumGe D p₀ N with hS
  set Ssm : ℝ := sSum N p₀ with hSsm
  have hL4nn : 0 ≤ L4 := by rw [hL4]; linarith
  have hAnn : 0 ≤ A := by rw [hA]; nlinarith
  have hRpos : 0 < R := id <| by
    have hK : 0 < (N : ℝ) ^ 3 / (6 * p₀) := by positivity
    rw [hRdef]; linarith
  have hcoef : 0 ≤ 6 * p₀ / (N : ℝ) ^ 3 := by positivity

  have hjS : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) = Ssm := by
    rw [hSsm, sSum]
    exact Finset.sum_coe_sort (s := Omega N p₀) (f := fun q : ℕ × ℕ => (q.2 : ℝ) - 1 / 2)
  have hmix0 : R * (S - L4) ≤ Jc * A + Ssm * L4 := by
    have hj := jmix_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb hM hpadic hmertens
    have h1 : rSum N p₀ * (inertSumGe D p₀ N - 1 / 2 * Real.log (4 * (N : ℝ)) -
        1 / 4 * Real.log (absD D)) = R * (S - L4) := by
      rw [hL4, hS, hRdef]; ring
    have hs1 : ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Ssm * L4 := by
      rw [hL4, ← Finset.sum_mul, hjS]
    have h2 : (J N p₀ : ℝ) / 2 * Real.log (4 * (N : ℝ)) + (J N p₀ : ℝ) * (N : ℝ) * Real.log 4 +
        (J N p₀ : ℝ) / 2 * Real.log (2 * (N : ℝ) * (L : ℝ)) + (L : ℝ) * (J N p₀ : ℝ) * Real.log (N : ℝ) +
        ∑ q : ↥(Omega N p₀), ((q.1.2 : ℝ) - 1 / 2) *
          (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) = Jc * A + Ssm * L4 := by
      rw [hs1, hA, hJc]; ring
    rw [h1, h2] at hj
    exact hj

  have hmix : (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) ≤
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have hb1 : Jc * A ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A :=
      mul_le_mul_of_nonneg_right hJ hAnn
    have hb2 : Ssm * L4 ≤ ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 :=
      mul_le_mul_of_nonneg_right hSs hL4nn
    have hkey : Jc * A + Ssm * L4 ≤ ((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
        ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4 := by linarith
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
    have hcalc : (6 * p₀ / (N : ℝ) ^ 3) * (((N : ℝ) + p₀ + 1) ^ 2 / (2 * p₀) * A +
            ((N : ℝ) ^ 3 / (6 * p₀ ^ 2) + (N : ℝ) ^ 2 / (2 * p₀ ^ 2)) * L4)
        = 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
      field_simp
      ring
    exact le_trans (mul_le_mul_of_nonneg_left hkey hcoef) (le_of_eq hcalc)

  have hdiv : S - L4 ≤ (Jc * A + Ssm * L4) / R := by
    rw [le_div_iff₀ hRpos, mul_comm]
    exact hmix0

  have hsmall : inertSum D N ≤ S + (Real.log p₀ + mfun p₀) := by
    have h := inertSum_le_inertSumGe_add (D := D) (N := N) (p₀ := p₀)
    simpa only [add_comm] using h
  have hml : 0 ≤ Real.log p₀ + mfun p₀ := log_add_mfun_nonneg p₀
  have haux : auxiliaryBound D N L p₀ = L4 + (Real.log p₀ + mfun p₀) +
      3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) + (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    rw [auxiliaryBound, hL4, hA]
    ring
  have hnonneg1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 * A / (N : ℝ) := by
    have h1 : 0 ≤ 3 * (1 + (p₀ + 1) / (N : ℝ)) ^ 2 := by positivity
    exact div_nonneg (mul_nonneg h1 hAnn) (le_of_lt hNpos)
  have hnonneg2 : 0 ≤ (1 + 3 / (N : ℝ)) * L4 / p₀ := by
    have h1 : 0 ≤ 1 + 3 / (N : ℝ) := by positivity
    exact div_nonneg (mul_nonneg h1 hL4nn) (le_of_lt hp₀')
  rw [haux]
  by_cases hpos : 0 ≤ Jc * A + Ssm * L4
  · have hcoefR : 1 ≤ (6 * p₀ / (N : ℝ) ^ 3) * R := by
      have h1 : (6 * p₀ / (N : ℝ) ^ 3) * ((N : ℝ) ^ 3 / (6 * p₀)) = 1 := by
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
        have hpne : p₀ ≠ 0 := ne_of_gt hp₀'
        field_simp
      nlinarith [hR, hcoef, h1]
    have hle : (Jc * A + Ssm * L4) / R ≤ (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      rw [div_le_iff₀ hRpos]
      nlinarith [hcoefR, hpos]
    have hbound : S ≤ L4 + (6 * p₀ / (N : ℝ) ^ 3) * (Jc * A + Ssm * L4) := by
      linarith [hdiv, hle]
    linarith [hsmall, hbound, hmix, hml]
  · have hneg : Jc * A + Ssm * L4 ≤ 0 := le_of_lt (not_le.mp hpos)
    have hle0 : (Jc * A + Ssm * L4) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hRpos)
    have hSle : S ≤ L4 := by linarith [hdiv, hle0]
    linarith [hsmall, hSle, hml, hnonneg1, hnonneg2]

set_option maxHeartbeats 2000000 in
def siegel_char_est {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N L : ℕ} (hN : 1 ≤ N) {p₀ : ℝ} (hp₀ : 2 < p₀)
    (hL : 1 ≤ L) (hL_lower : 2 * (N : ℝ) / p₀ ≤ (L : ℝ))
    (Z : Fin N → ℤ√D) (hZ : Function.Injective Z) (hZb : SmallEvaluations D Z) :
    inertSum D N ≤ auxiliaryBound D N L p₀ := id <| by
  have hp₀1 : 1 ≤ p₀ := le_of_lt (lt_trans (by norm_num) hp₀)
  obtain ⟨-, hJ, hR, hSs⟩ := lemma_5_3 hN hp₀1
  exact siegel_char_est_of_inputs hD hN hp₀ hL hL_lower Z hZ hZb
    (proposition_5_5 D N L p₀ hD hN hp₀1 hL hL_lower Z hZ)
    (fun p hpp hp2 hp0 hkr => padic_divisibility D N L p₀ hD hp₀1 Z hpp hp2 hp0 hkr)
    (mertens_upper hN) hJ hR hSs

set_option maxHeartbeats 2000000 in
noncomputable def Aparam (t : ℝ) : ℝ :=
  3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 *
    (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t))

set_option maxHeartbeats 2000000 in
noncomputable def Bparam (s t : ℝ) : ℝ :=
  (1 + 3 / Real.exp t) *
    (1 / 13 + (2 * Real.log s + 4 * Real.log 2) / (26 * t))

set_option maxHeartbeats 2000000 in
noncomputable def p₀Chosen (N : ℕ) : ℝ := (13 / 2 : ℝ) * Real.log N

set_option maxHeartbeats 2000000 in
noncomputable def LChosen (N : ℕ) : ℕ := ⌈2 * (N : ℝ) / p₀Chosen N⌉₊

set_option maxHeartbeats 2000000 in
noncomputable def explicitRemainder (D : ℤ) (N : ℕ) : ℝ :=
  let t := Real.log (N : ℝ)
  Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t + mfun (13 * t / 2)

set_option maxHeartbeats 2000000 in
noncomputable def mainBound (D : ℤ) (N : ℕ) : ℝ :=
  1 / 2 * Real.log (N : ℝ) + 1 / 4 * Real.log (absD D) +
    Real.log (Real.log (N : ℝ)) + explicitRemainder D N

set_option maxHeartbeats 2000000 in
def p₀Chosen_gt_two {N : ℕ} (hN : 2 ≤ N) : 2 < p₀Chosen N := id <| by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN'
  have h2 : (4 / 13 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  unfold p₀Chosen
  linarith

set_option maxHeartbeats 2000000 in
def LChosen_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ LChosen N := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := id <| by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold LChosen
  exact Nat.one_le_ceil_iff.mpr (by positivity)

set_option maxHeartbeats 2000000 in
def LChosen_lower {N : ℕ} (hN : 2 ≤ N) :
    2 * (N : ℝ) / p₀Chosen N ≤ (LChosen N : ℝ) := id <| by
  unfold LChosen
  exact Nat.le_ceil _

set_option maxHeartbeats 2000000 in
def LChosen_upper {N : ℕ} (hN : 2 ≤ N) :
    (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 := by
  have h2 : 2 < p₀Chosen N := p₀Chosen_gt_two hN
  have hNpos : (0 : ℝ) < (N : ℝ) := id <| by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hnn : (0 : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N := by positivity
  unfold LChosen
  have := Nat.ceil_lt_add_one hnn
  linarith

set_option maxHeartbeats 2000000 in
def two_LChosen_le {N : ℕ} (hN : 2 ≤ N) : 2 * LChosen N ≤ N := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  suffices h : 2 * (N : ℝ) / p₀Chosen N ≤ ((N / 2 : ℕ) : ℝ) by
    have hL : LChosen N ≤ N / 2 := by
      rw [LChosen]
      exact Nat.ceil_le.mpr h
    rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (show 0 < 2 by norm_num)]
    exact hL
  rcases lt_or_ge N 4 with h4 | h4
  · interval_cases N
    · have hden : (4 : ℝ) < (13 / 2) * Real.log 2 := by nlinarith
      have h1 : (2 : ℝ) * 2 / ((13 / 2) * Real.log 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
    · have h3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact Real.exp_one_lt_three
      have hden : (6 : ℝ) < (13 / 2) * Real.log 3 := by nlinarith
      have h1 : (2 : ℝ) * 3 / ((13 / 2) * Real.log 3) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      simpa [p₀Chosen] using h1
  · have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
    have hlogN : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rwa [h2] at h1
    have hdiv : ((N : ℝ) - 1) / 2 ≤ ((N / 2 : ℕ) : ℝ) := by
      have h := Nat.div_add_mod N 2
      have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
        have h2 : N % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have h3 : (N % 2 : ℕ) ≤ 1 := by omega
        exact_mod_cast h3
      have hcast : ((N / 2 : ℕ) : ℝ) * 2 + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by
        have := congrArg (fun x : ℕ => (x : ℝ)) h
        push_cast at this
        linarith
      linarith
    have hkey : 2 * (N : ℝ) / p₀Chosen N ≤ ((N : ℝ) - 1) / 2 := id <| by
      rw [p₀Chosen]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith

set_option maxHeartbeats 2000000 in
def auxiliaryBound_le_mainBound {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    auxiliaryBound D N (LChosen N) (p₀Chosen N) ≤ mainBound D N := by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  set t := Real.log (N : ℝ) with ht
  have htpos : 0 < t := Real.log_pos hN1
  have htne : t ≠ 0 := ne_of_gt htpos
  have hexp : Real.exp t = (N : ℝ) := by
    rw [ht]; exact Real.exp_log hNpos
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]; norm_num
  have hlog4N : Real.log (4 * (N : ℝ)) = Real.log 4 + t := by
    rw [Real.log_mul (by norm_num) hNne, ht]
  have hp0eq : p₀Chosen N = 13 * t / 2 := by
    rw [p₀Chosen, ← ht]; ring
  have hlogp0 : Real.log (p₀Chosen N) = Real.log 13 + Real.log t - Real.log 2 := by
    rw [hp0eq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by norm_num) htne]
  have hlogsqrt : Real.log (Real.sqrt (absD D)) = Real.log (absD D) / 2 :=
    Real.log_sqrt (abs_nonneg (D : ℝ))
  have hlogD : Real.log (absD D) = 2 * Real.log (Real.sqrt (absD D)) := id <| by
    rw [hlogsqrt]; ring
  have hL1 : (1 : ℝ) ≤ (LChosen N : ℝ) := by exact_mod_cast LChosen_pos hN2
  have hLposR : (0 : ℝ) < (LChosen N : ℝ) := by linarith
  have h2L : 2 * (LChosen N : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_LChosen_le hN2

  have h1 : 1 / 2 * Real.log (4 * (N : ℝ)) + Real.log (p₀Chosen N)
      = 1 / 2 * t + (Real.log 13 + Real.log t) := by
    rw [hlog4N, hlogp0, hlog4]; ring

  have h2 : mfun (p₀Chosen N) = mfun (13 * t / 2) := by rw [hp0eq]

  have hB : (1 + 3 / (N : ℝ)) *
        (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N) = Bparam (Real.sqrt (absD D)) t := by
    have hinner : (1 / 2 * Real.log (4 * (N : ℝ)) + 1 / 4 * Real.log (absD D)) /
          (p₀Chosen N)
        = 1 / 13 + (2 * Real.log (Real.sqrt (absD D)) + 4 * Real.log 2) /
            (26 * t) := by
      rw [hlog4N, hlog4, hp0eq, hlogD]
      field_simp
      ring
    rw [mul_div_assoc, hinner, Bparam, ← hexp]

  have hlog2NL : Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) ≤ 2 * t := by
    have hpos : (0 : ℝ) < 2 * (N : ℝ) * (LChosen N : ℝ) := by positivity
    have hle : 2 * (N : ℝ) * (LChosen N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    calc Real.log (2 * (N : ℝ) * (LChosen N : ℝ))
        ≤ Real.log ((N : ℝ) * (N : ℝ)) := Real.log_le_log hpos hle
      _ = 2 * t := by rw [Real.log_mul hNne hNne, ← ht]; ring
  have hLt : (LChosen N : ℝ) * t ≤ 4 * (N : ℝ) / 13 + t := by
    have hup : (LChosen N : ℝ) ≤ 2 * (N : ℝ) / p₀Chosen N + 1 :=
      LChosen_upper hN2
    have step1 : (LChosen N : ℝ) * t ≤ (2 * (N : ℝ) / p₀Chosen N + 1) * t :=
      mul_le_mul_of_nonneg_right hup (le_of_lt htpos)
    have step2 : (2 * (N : ℝ) / p₀Chosen N + 1) * t = 4 * (N : ℝ) / 13 + t := by
      rw [hp0eq]; field_simp; ring
    linarith [step1, step2]
  have hlogN : Real.log (N : ℝ) = t := ht.symm
  have hS : 1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)
      ≤ (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
    rw [hlog4N, hlogN]
    nlinarith [hlog2NL, hLt]
  have hbr : (1 / 2 * Real.log (4 * (N : ℝ)) +
        1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
        (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t) := by
    have hgoal : Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)
        = Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ)) := by
      rw [hexp]
    have hkey : (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * (N : ℝ))) *
          (N : ℝ) = (N : ℝ) * (Real.log 4 + 4 / 13) + (Real.log 4 + 5 * t) / 2 := by
      field_simp
    rw [hgoal, div_le_iff₀ hNpos, hkey]
    exact hS
  have hcoef : (0 : ℝ) ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 := by positivity
  have hAcorr : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
        (1 / 2 * Real.log (4 * (N : ℝ)) +
          1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
          (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
      ≤ Aparam t := by
    have hmul : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ))
        ≤ 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (Real.log 4 + 4 / 13 + (Real.log 4 + 5 * t) / (2 * Real.exp t)) :=
      mul_le_mul_of_nonneg_left hbr hcoef
    have hp0div : (p₀Chosen N + 1) / (N : ℝ) = (13 * t + 2) / (2 * Real.exp t) := by
      rw [hp0eq, ← hexp]
      field_simp
    have hcoefeq : 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2
        = 3 * (1 + (13 * t + 2) / (2 * Real.exp t)) ^ 2 := by rw [hp0div]
    calc 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          (1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)
        = 3 * (1 + (p₀Chosen N + 1) / (N : ℝ)) ^ 2 *
          ((1 / 2 * Real.log (4 * (N : ℝ)) +
            1 / 2 * Real.log (2 * (N : ℝ) * (LChosen N : ℝ)) +
            (N : ℝ) * Real.log 4 + (LChosen N : ℝ) * Real.log (N : ℝ)) / (N : ℝ)) := by
          ring
      _ ≤ _ := hmul
      _ = Aparam t := by rw [hcoefeq, Aparam]

  have hmain : mainBound D N = 1 / 2 * t + 1 / 4 * Real.log (absD D) +
      Real.log t + (Real.log 13 + Aparam t + Bparam (Real.sqrt (absD D)) t +
        mfun (13 * t / 2)) := by
    simp only [mainBound, explicitRemainder]
    rw [← ht]
  rw [hmain, auxiliaryBound]
  linarith [h1, h2, hB, hAcorr]

set_option maxHeartbeats 2000000 in
def norm_embC_le_sizeO (D : ℤ) (A : ℤ√D) : ‖embC D A‖ ≤ sizeO D A := by
  rw [embC]
  split_ifs with hD
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, sizeO]
    calc |(A.re : ℝ) + (A.im : ℝ) * Real.sqrt (absD D)|
        ≤ |(A.re : ℝ)| + |(A.im : ℝ) * Real.sqrt (absD D)| := abs_add_le _ _
      _ = |(A.re : ℝ)| + |(A.im : ℝ)| * Real.sqrt (absD D) := id <| by
          rw [abs_mul, abs_of_nonneg hs]
  · have hs : 0 ≤ Real.sqrt (absD D) := Real.sqrt_nonneg _
    rw [sizeO]
    refine le_trans (norm_add_le _ _) ?_
    simp [Complex.norm_intCast, abs_of_nonneg hs]

set_option maxHeartbeats 2000000 in
def sizeO_star (D : ℤ) (A : ℤ√D) : sizeO D (star A) = sizeO D A := id <| by
  simp [sizeO, Zsqrtd.re_star, Zsqrtd.im_star]

set_option maxHeartbeats 2000000 in
def smallEvaluations_of_sizeO (D : ℤ) {N : ℕ} {Z : Fin N → ℤ√D}
    (h : ∀ i, sizeO D (Z i) ≤ evalBound D N) : SmallEvaluations D Z := id <| by
  intro i
  have h1 : ‖embC D (star (Z i))‖ ≤ sizeO D (star (Z i)) := norm_embC_le_sizeO D _
  rw [sizeO_star] at h1
  exact ⟨le_trans (norm_embC_le_sizeO D (Z i)) (h i), le_trans h1 (h i)⟩

set_option maxHeartbeats 2000000 in
def theorem_5_2 {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {N : ℕ} (hND : Real.sqrt (absD D) ≤ (N : ℝ)) :
    inertSum D N ≤ mainBound D N := id <| by
  have hN2 : 2 ≤ N := two_le_N D N hD hND
  have hN : 1 ≤ N := le_trans (by norm_num) hN2
  obtain ⟨S, hScard, hSsize⟩ := exists_small_set D N hD hN
  let e : Fin N ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let Z : Fin N → ℤ√D := fun i => (e i).1
  have hZ : Function.Injective Z := fun i j hij => e.injective (Subtype.ext hij)
  have hZb : SmallEvaluations D Z :=
    smallEvaluations_of_sizeO D (fun i => hSsize (Z i) (e i).2)
  exact le_trans
    (siegel_char_est hD hN (p₀Chosen_gt_two hN2) (LChosen_pos hN2)
      (LChosen_lower hN2) Z hZ hZb)
    (auxiliaryBound_le_mainBound hD hND)

end Theorem5_2
end LandauSiegel
end

-- Module LandauSiegel.Theorem8_2.Basic
section
namespace LandauSiegel.Theorem8_2

noncomputable def splitSum (D : ℤ) (N : ℕ) : ℝ :=
  primeSum (fun p => if kroneckerPrime D p = 1 then Real.log p / p else 0) N

end LandauSiegel.Theorem8_2
end

-- Module LandauSiegel.Prop85.Discrete
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

noncomputable def Lf (d : ℕ) : ℝ := Real.log ((d : ℝ) / 4)

noncomputable def frad (d : ℕ) (t : ℝ) : ℝ :=
  if t ≤ (d : ℝ) / 4 then Lf d / ((d : ℝ) / 4) else Real.log t / t

noncomputable def F (d : ℕ) (w : ℝ × ℝ) : ℝ := frad d (w.1 ^ 2 + w.2 ^ 2)

def Q (N : ℕ) : Set (ℝ × ℝ) := {w | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ (N : ℝ)}

noncomputable def pt (d : ℕ) (u v : ℤ) : ℝ × ℝ :=
  ((u : ℝ) + (v : ℝ) / 2, (v : ℝ) * Real.sqrt (d : ℝ) / 2)

variable {d : ℕ}

def d4_pos (hd : 163 ≤ d) : (0 : ℝ) < (d : ℝ) / 4 := id <| by
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  linarith

def exp_one_le_d4 (hd : 163 ≤ d) : Real.exp 1 ≤ (d : ℝ) / 4 := id <| by
  have h1 : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
  linarith

def log_div_self_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hy : Real.exp 1 ≤ y) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x :=
  Real.log_div_self_antitoneOn hx hy hxy

def frad_eq_const {t : ℝ} (h : t ≤ (d : ℝ) / 4) : frad d t = Lf d / ((d : ℝ) / 4) :=
  if_pos h

def frad_eq_log {t : ℝ} (h : (d : ℝ) / 4 ≤ t) : frad d t = Real.log t / t := id <| by
  rcases eq_or_lt_of_le h with heq | hlt
  · subst heq; simp only [frad, Lf, if_pos le_rfl]
  · simp only [frad, if_neg (not_le.mpr hlt)]

def frad_antitone (hd : 163 ≤ d) : AntitoneOn (frad d) (Set.Ioi 0) := id <| by
  intro x hx y hy hxy
  have hd4 : Real.exp 1 ≤ (d : ℝ) / 4 := exp_one_le_d4 hd
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  by_cases hx4 : x ≤ (d : ℝ) / 4
  · rw [frad_eq_const hx4]
    by_cases hy4 : y ≤ (d : ℝ) / 4
    · rw [frad_eq_const hy4]
    · rw [frad_eq_log (lt_of_not_ge hy4).le]
      exact log_div_self_anti hd4 (le_trans hd4 (lt_of_not_ge hy4).le) (lt_of_not_ge hy4).le
  · rw [frad_eq_log (lt_of_not_ge hx4).le]
    have hy4 : ¬ y ≤ (d : ℝ) / 4 := fun h => hx4 (le_trans hxy h)
    rw [frad_eq_log (lt_of_not_ge hy4).le]
    exact log_div_self_anti (le_trans hd4 (lt_of_not_ge hx4).le)
      (le_trans hd4 (lt_of_not_ge hy4).le) hxy

def frad_pos (hd : 163 ≤ d) {t : ℝ} (ht : 0 < t) : 0 < frad d t := by
  have hd4 : (1 : ℝ) < (d : ℝ) / 4 := id <| by
    have : (163 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  by_cases h : t ≤ (d : ℝ) / 4
  · rw [frad_eq_const h]
    exact div_pos (Real.log_pos hd4) (by linarith)
  · rw [frad_eq_log (lt_of_not_ge h).le]
    have h1 : (1 : ℝ) < t := lt_of_lt_of_le hd4 (lt_of_not_ge h).le
    exact div_pos (Real.log_pos h1) ht

def frad_upper (hd : 163 ≤ d) {t : ℝ} (_ht : 0 < t) :
    frad d t ≤ Lf d / ((d : ℝ) / 4) := id <| by
  by_cases h : t ≤ (d : ℝ) / 4
  · rw [frad_eq_const h]
  · rw [frad_eq_log (lt_of_not_ge h).le]
    have h1 : Real.log t / t ≤ Real.log ((d : ℝ) / 4) / ((d : ℝ) / 4) :=
      log_div_self_anti (exp_one_le_d4 hd) (le_trans (exp_one_le_d4 hd) (lt_of_not_ge h).le)
        (lt_of_not_ge h).le
    rwa [← Lf] at h1

def F_bounds (hd : 163 ≤ d) {w : ℝ × ℝ} (h : 0 < w.1 ^ 2 + w.2 ^ 2) :
    0 ≤ F d w ∧ F d w ≤ Lf d / ((d : ℝ) / 4) :=
  ⟨(frad_pos hd h).le, frad_upper hd h⟩

def F_bounds_Q (hd : 163 ≤ d) {N : ℕ} {w : ℝ × ℝ} (hw : w ∈ Q N) :
    0 ≤ F d w ∧ F d w ≤ Lf d / ((d : ℝ) / 4) :=
  F_bounds hd (by have := hw.1; positivity)

def F_anti (hd : 163 ≤ d) {z w : ℝ × ℝ} (hz1 : 0 < z.1) (hz2 : 0 < z.2)
    (hw1 : 0 < w.1) (hw2 : 0 < w.2) (h1 : w.1 ≤ z.1) (h2 : w.2 ≤ z.2) :
    F d z ≤ F d w := id <| by
  have hz : 0 < z.1 ^ 2 + z.2 ^ 2 := by positivity
  have hw : 0 < w.1 ^ 2 + w.2 ^ 2 := by positivity
  have hle : w.1 ^ 2 + w.2 ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith
  exact frad_antitone hd hw hz hle

def pt_sq (d : ℕ) (u v : ℤ) :
    (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2
      = (u : ℝ) ^ 2 + (u : ℝ) * (v : ℝ) + (((d : ℝ) + 1) / 4) * (v : ℝ) ^ 2 := id <| by
  have hd0 : (0:ℝ) ≤ (d : ℝ) := by positivity
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0
  simp only [pt]
  rw [div_pow, mul_pow, hsq]
  ring

def pt_im (d : ℕ) (u v : ℤ) : (pt d u v).2 = (v : ℝ) * Real.sqrt (d : ℝ) / 2 := rfl

def pt_re (d : ℕ) (u v : ℤ) : (pt d u v).1 = (u : ℝ) + (v : ℝ) / 2 := rfl

def pt_sq_ge_d4 {u v : ℤ} (hv : v ≠ 0) :
    (d : ℝ) / 4 ≤ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := by
  have hd0 : (0:ℝ) ≤ (d : ℝ) := by positivity
  have hv2 : (1 : ℝ) ≤ (v : ℝ) ^ 2 := by
    have h : (1 : ℤ) ≤ v ^ 2 := by
      rcases lt_or_gt_of_ne hv with h' | h'
      · nlinarith
      · nlinarith
    exact_mod_cast h
  rw [pt_sq]
  have key : (u:ℝ)^2 + (u:ℝ)*(v:ℝ) + (((d:ℝ)+1)/4)*(v:ℝ)^2
      = ((u:ℝ) + (v:ℝ)/2)^2 + ((d:ℝ)/4)*(v:ℝ)^2 := by ring
  rw [key]
  have h1 : (0:ℝ) ≤ ((u:ℝ) + (v:ℝ)/2)^2 := sq_nonneg _
  have h2 : (d:ℝ)/4 ≤ ((d:ℝ)/4)*(v:ℝ)^2 := id <| by
    have := mul_le_mul_of_nonneg_left hv2 (by positivity : (0:ℝ) ≤ (d:ℝ)/4)
    simpa using this
  linarith
end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.Rectangles
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

noncomputable def r0 (d : ℕ) : ℝ := Real.sqrt (d : ℝ) / 2

def r0_pos {d : ℕ} (hd : 0 < d) : 0 < r0 d := id <| by
  have : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  rw [r0]; positivity

def r0_nonneg (d : ℕ) : 0 ≤ r0 d := by rw [r0]; positivity

def pt_snd (d : ℕ) (u v : ℤ) : (pt d u v).2 = (v : ℝ) * r0 d := id <| by
  simp only [pt, r0]; ring

def pt_fst (d : ℕ) (u v : ℤ) : (pt d u v).1 = (u : ℝ) + (v : ℝ) / 2 := rfl

def Rrect (d : ℕ) (u v : ℤ) (h : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioc ((pt d u v).1 - h) (pt d u v).1 ×ˢ
    Set.Ioc ((pt d u v).2 - r0 d) (pt d u v).2

def measurableSet_Rrect (d : ℕ) (u v : ℤ) (h : ℝ) : MeasurableSet (Rrect d u v h) :=
  measurableSet_Ioc.prod measurableSet_Ioc

def mem_Rrect {d : ℕ} {u v : ℤ} {h x y : ℝ} :
    (x, y) ∈ Rrect d u v h ↔
      (pt d u v).1 - h < x ∧ x ≤ (pt d u v).1 ∧
        (pt d u v).2 - r0 d < y ∧ y ≤ (pt d u v).2 := id <| by
  simp only [Rrect, Set.mem_prod, Set.mem_Ioc]
  tauto

def volume_Rrect {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)) (Rrect d u v h) = ENNReal.ofReal (h * r0 d) := id <| by
  rw [Rrect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    show (pt d u v).1 - ((pt d u v).1 - h) = h from by ring,
    show (pt d u v).2 - ((pt d u v).2 - r0 d) = r0 d from by ring]
  exact (ENNReal.ofReal_mul hh).symm

def measureReal_Rrect {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)).real (Rrect d u v h) = h * r0 d := id <| by
  rw [measureReal_def, volume_Rrect hh d u v, ENNReal.toReal_ofReal]
  exact mul_nonneg hh (r0_nonneg d)

def volume_Rrect_lt_top {h : ℝ} (hh : 0 ≤ h) (d : ℕ) (u v : ℤ) :
    (volume : Measure (ℝ × ℝ)) (Rrect d u v h) < ⊤ := id <| by
  rw [volume_Rrect hh d u v]; exact ENNReal.ofReal_lt_top

def measurable_frad (d : ℕ) : Measurable (frad d) := id <| by
  have h : frad d = fun t : ℝ =>
      if t ≤ (d:ℝ)/4 then Lf d / ((d:ℝ)/4) else Real.log t / t := rfl
  rw [h]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Real.measurable_log.div measurable_id)

def measurable_F (d : ℕ) : Measurable (F d) := id <| by
  have h : Measurable fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2 := by fun_prop
  have h2 : Measurable fun w : ℝ × ℝ => frad d (w.1 ^ 2 + w.2 ^ 2) :=
    (measurable_frad d).comp h
  exact h2

def measurableSet_Q (N : ℕ) : MeasurableSet (Q N) := id <| by
  rw [Q]
  measurability

def Q_subset_rect (N : ℕ) :
    Q N ⊆ Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N) := id <| by
  rintro ⟨x, y⟩ ⟨hx, hy, hN⟩
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
  refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.le_sqrt_of_sq_le (by nlinarith)

def volume_Q_lt_top (N : ℕ) : (volume : Measure (ℝ × ℝ)) (Q N) < ⊤ := by
  have h1 : (volume : Measure (ℝ × ℝ)) (Q N)
      ≤ (volume : Measure (ℝ × ℝ))
        (Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N)) :=
    measure_mono (Q_subset_rect N)
  have h2 : (volume : Measure (ℝ × ℝ))
      (Set.Ioc (0:ℝ) (Real.sqrt N) ×ˢ Set.Ioc (0:ℝ) (Real.sqrt N))
      = ENNReal.ofReal (Real.sqrt N * Real.sqrt N) := id <| by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      show Real.sqrt (N:ℝ) - 0 = Real.sqrt N from by ring]
    exact (ENNReal.ofReal_mul (Real.sqrt_nonneg (N:ℝ))).symm
  rw [h2] at h1
  exact lt_of_le_of_lt h1 ENNReal.ofReal_lt_top

def integrableOn_F_Q (hd : 163 ≤ d) (N : ℕ) : IntegrableOn (F d) (Q N) := id <| by
  refine IntegrableOn.of_bound (volume_Q_lt_top N) (measurable_F d).aestronglyMeasurable
    (Lf d / ((d : ℝ) / 4)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Q N)] with w hw
  have hb := F_bounds_Q hd hw
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

def Rrect_subset_Q {N : ℕ} {u v : ℤ} {h : ℝ} (hd : 0 < d) (hv : 1 ≤ v)
    (hRe : 0 < (pt d u v).1) (hh : h ≤ (pt d u v).1)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) : Rrect d u v h ⊆ Q N := by
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d u v).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) (r0_pos hd)
  have hy0 : (0:ℝ) ≤ (pt d u v).2 - r0 d := id <| by
    have h5 : (pt d u v).2 - r0 d = ((v : ℝ) - 1) * r0 d := by rw [pt_snd]; ring
    rw [h5]; exact mul_nonneg (by linarith) (r0_nonneg d)
  rintro ⟨x, y⟩ hxy
  rw [mem_Rrect] at hxy
  obtain ⟨h1, h2, h3, h4⟩ := hxy
  have hx0 : 0 < x := by linarith
  have hy0' : 0 < y := by linarith
  refine ⟨hx0, hy0', ?_⟩
  have hx2 : x ^ 2 ≤ (pt d u v).1 ^ 2 := by nlinarith
  have hy2 : y ^ 2 ≤ (pt d u v).2 ^ 2 := by nlinarith
  linarith

def const_mul_le_integral_Rrect (hd : 163 ≤ d) {N : ℕ} {u v : ℤ} (hv : 1 ≤ v) {h : ℝ}
    (hh0 : 0 < h) (hRe : 0 < (pt d u v).1) (hle : h ≤ (pt d u v).1)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) :
    h * r0 d * F d (pt d u v) ≤ ∫ w in Rrect d u v h, F d w := by
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d u v).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) (r0_pos (by omega))
  have hy0 : (0:ℝ) ≤ (pt d u v).2 - r0 d := by
    have h5 : (pt d u v).2 - r0 d = ((v : ℝ) - 1) * r0 d := by rw [pt_snd]; ring
    rw [h5]; exact mul_nonneg (by linarith) (r0_nonneg d)
  have hmono : (∫ w in Rrect d u v h, (fun _ => F d (pt d u v)) w)
      ≤ ∫ w in Rrect d u v h, F d w := by
    refine setIntegral_mono_on (integrableOn_const (volume_Rrect_lt_top hh0.le d u v).ne)
      ((integrableOn_F_Q hd N).mono_set (Rrect_subset_Q (by omega) hv hRe hle hQ))
      (measurableSet_Rrect d u v h) ?_
    intro w hw
    rw [mem_Rrect] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    exact F_anti hd hRe him (by linarith) (by linarith) h2 h4
  calc h * r0 d * F d (pt d u v)
      = ∫ w in Rrect d u v h, (fun _ => F d (pt d u v)) w := id <| by
        rw [setIntegral_const, measureReal_Rrect hh0.le, smul_eq_mul]
    _ ≤ ∫ w in Rrect d u v h, F d w := hmono

end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.RectangleSums
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

variable {d : ℕ}

def sum_ite_neg {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ i ∈ s, (if p i then (0:ℝ) else f i) = ∑ i ∈ s.filter (fun i => ¬ p i), f i := id <| by
  rw [Finset.sum_filter (p := fun i => ¬ p i) (f := f)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : p i <;> simp [h]

def two_re_int (d : ℕ) (u v : ℤ) : ∃ n : ℤ, 2 * (pt d u v).1 = (n : ℝ) :=
  ⟨2 * u + v, by simp only [pt]; push_cast; ring⟩

def re_classify {u v : ℤ} (hpos : 0 < (pt d u v).1) :
    (pt d u v).1 = 1 / 2 ∨ 1 ≤ (pt d u v).1 := by
  obtain ⟨n, hn⟩ := two_re_int d u v
  rcases lt_or_ge (pt d u v).1 1 with h | h
  · left
    have h2 : 2 * (pt d u v).1 < 2 := by linarith
    have h3 : (0:ℝ) < 2 * (pt d u v).1 := by linarith
    have h4 : (0:ℤ) < n := by
      have h4' : (0:ℝ) < (n:ℝ) := by rw [← hn]; linarith
      exact_mod_cast h4'
    have h5 : n < 2 := id <| by
      have h5' : (n:ℝ) < 2 := by rw [← hn]; linarith
      exact_mod_cast h5'
    have hn1 : n = 1 := by omega
    rw [hn1] at hn
    norm_num at hn
    linarith
  · right; exact h

def wid (d : ℕ) (p : ℤ × ℤ) : ℝ := if 1 ≤ (pt d p.1 p.2).1 then 1 else 1 / 2

def rectOf (d : ℕ) (p : ℤ × ℤ) : Set (ℝ × ℝ) := Rrect d p.1 p.2 (wid d p)

def wid_pos (d : ℕ) (p : ℤ × ℤ) : 0 < wid d p := id <| by
  rw [wid]; split <;> norm_num

def wid_le_one (d : ℕ) (p : ℤ × ℤ) : wid d p ≤ 1 := id <| by
  rw [wid]; split <;> norm_num

def wid_le_re {p : ℤ × ℤ} (hpos : 0 < (pt d p.1 p.2).1) : wid d p ≤ (pt d p.1 p.2).1 := id <| by
  rw [wid]
  by_cases hc : 1 ≤ (pt d p.1 p.2).1
  · rw [if_pos hc]; exact hc
  · rw [if_neg hc]
    rcases re_classify hpos with h1 | h1
    · rw [h1]
    · exact absurd h1 hc

def measurableSet_rectOf (d : ℕ) (p : ℤ × ℤ) : MeasurableSet (rectOf d p) :=
  measurableSet_Rrect d p.1 p.2 (wid d p)

def rectOf_subset_Q {N : ℕ} {p : ℤ × ℤ} (hd : 0 < d) (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    rectOf d p ⊆ Q N :=
  Rrect_subset_Q hd hv hpos (wid_le_re hpos) hQ

def integrableOn_rectOf (hd : 163 ≤ d) {N : ℕ} {p : ℤ × ℤ} (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    IntegrableOn (F d) (rectOf d p) :=
  (integrableOn_F_Q hd N).mono_set (rectOf_subset_Q (by omega) hv hpos hQ)

def F_le_axis (hd : 163 ≤ d) {p : ℤ × ℤ} (hv : 1 ≤ p.2) :
    F d (pt d p.1 p.2) ≤ frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
  have hr : (0:ℝ) < r0 d := r0_pos (by omega)
  have hv1 : (1:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast hv
  have him : 0 < (pt d p.1 p.2).2 := by
    rw [pt_snd]; exact mul_pos (by linarith) hr
  have hisq : (pt d p.1 p.2).2 ^ 2 = ((p.2:ℝ) * r0 d) ^ 2 := by rw [pt_snd]
  rw [← hisq]
  have h1 : 0 < (pt d p.1 p.2).2 ^ 2 := by positivity
  have h2 : 0 < (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 := by positivity
  have h3 : (pt d p.1 p.2).2 ^ 2 ≤ (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 := id <| by
    nlinarith [sq_nonneg (pt d p.1 p.2).1]
  exact frad_antitone hd h1 h2 h3

def point_domination (hd : 163 ≤ d) {N : ℕ} {p : ℤ × ℤ} (hv : 1 ≤ p.2)
    (hpos : 0 < (pt d p.1 p.2).1)
    (hQ : (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    F d (pt d p.1 p.2) ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
      + (if 1 ≤ (pt d p.1 p.2).1 then 0 else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2)) := by
  have hbase := const_mul_le_integral_Rrect hd hv (wid_pos d p) hpos (wid_le_re hpos) hQ
  have hsq : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hcoef : (2 / Real.sqrt (d:ℝ)) * r0 d = 1 := by
    rw [r0]
    field_simp
  have hnn : (0:ℝ) ≤ 2 / Real.sqrt (d:ℝ) := le_of_lt (by positivity)
  have hkey : wid d p * F d (pt d p.1 p.2)
      ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w) := by
    have hstep : (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
        = wid d p * F d (pt d p.1 p.2) := id <| by
      calc (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
          = ((2 / Real.sqrt (d:ℝ)) * r0 d) * (wid d p * F d (pt d p.1 p.2)) := by ring
        _ = 1 * (wid d p * F d (pt d p.1 p.2)) := by rw [hcoef]
        _ = wid d p * F d (pt d p.1 p.2) := by ring
    have hmono : (2 / Real.sqrt (d:ℝ)) * (wid d p * r0 d * F d (pt d p.1 p.2))
        ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w) :=
      mul_le_mul_of_nonneg_left hbase hnn
    rwa [hstep] at hmono
  by_cases hc : 1 ≤ (pt d p.1 p.2).1
  · rw [if_pos hc]
    have hwid1 : wid d p = 1 := if_pos hc
    rw [hwid1, one_mul] at hkey
    simpa using hkey
  · rw [if_neg hc]
    have hwid : wid d p = 1 / 2 := if_neg hc
    rw [hwid] at hkey
    have haxis := F_le_axis hd hv
    have h2 : (1/2) * F d (pt d p.1 p.2) ≤ (1/2) * frad d (((p.2 : ℝ) * r0 d) ^ 2) :=
      mul_le_mul_of_nonneg_left haxis (by norm_num)
    have heq : F d (pt d p.1 p.2) = 1/2 * F d (pt d p.1 p.2) + 1/2 * F d (pt d p.1 p.2) := by ring
    calc F d (pt d p.1 p.2) = 1/2 * F d (pt d p.1 p.2) + 1/2 * F d (pt d p.1 p.2) := heq
      _ ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
            + (1/2) * frad d (((p.2 : ℝ) * r0 d) ^ 2) := add_le_add hkey h2

def disjoint_rectOf {d : ℕ} (hd : 0 < d) {p q : ℤ × ℤ} (hp : 1 ≤ p.2) (hq : 1 ≤ q.2)
    (hne : p ≠ q) : Disjoint (rectOf d p) (rectOf d q) := by
  have hr : (0:ℝ) < r0 d := r0_pos hd
  rw [Set.disjoint_left]
  rintro w hw1 hw2
  simp only [rectOf, Rrect, Set.mem_prod, Set.mem_Ioc] at hw1 hw2
  obtain ⟨⟨h1a, h1b⟩, hy1a, hy1b⟩ := hw1
  obtain ⟨⟨h2a, h2b⟩, hy2a, hy2b⟩ := hw2
  have hy1 : (pt d p.1 p.2).2 = (p.2 : ℝ) * r0 d := pt_snd d p.1 p.2
  have hy2 : (pt d q.1 q.2).2 = (q.2 : ℝ) * r0 d := pt_snd d q.1 q.2
  rcases eq_or_ne p.2 q.2 with hvv | hvv
  ·
    have hu : p.1 ≠ q.1 := by
      intro h; exact hne (by ext <;> assumption)
    have hle1 : wid d p ≤ 1 := wid_le_one d p
    have hle2 : wid d q ≤ 1 := wid_le_one d q
    have hrep : (pt d p.1 p.2).1 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := rfl
    have hreq : (pt d q.1 q.2).1 = (q.1 : ℝ) + (p.2 : ℝ) / 2 := by
      simp only [pt]
      rw [hvv]
    rw [hrep] at h1a h1b
    rw [hreq] at h2a h2b
    rcases lt_or_gt_of_ne hu with hlt | hlt
    · have hg : (1:ℝ) ≤ (q.1 : ℝ) - (p.1 : ℝ) := by
        have h' : p.1 + 1 ≤ q.1 := by omega
        have h2 : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast h'
        linarith
      linarith
    · have hg : (1:ℝ) ≤ (p.1 : ℝ) - (q.1 : ℝ) := by
        have h' : q.1 + 1 ≤ p.1 := by omega
        have h2 : ((q.1 : ℝ) + 1) ≤ (p.1 : ℝ) := by exact_mod_cast h'
        linarith
      linarith
  ·
    rw [hy1] at hy1a hy1b
    rw [hy2] at hy2a hy2b
    rcases lt_or_gt_of_ne hvv with hlt | hlt
    · have hg : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by
        have h' : p.2 + 1 ≤ q.2 := by omega
        exact_mod_cast h'
      nlinarith
    · have hg : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := id <| by
        have h' : q.2 + 1 ≤ p.2 := by omega
        exact_mod_cast h'
      nlinarith

def lattice_sum_le_integral (hd : 163 ≤ d) {N : ℕ} (S : Finset (ℤ × ℤ))
    (hv : ∀ p ∈ S, 1 ≤ p.2) (hpos : ∀ p ∈ S, 0 < (pt d p.1 p.2).1)
    (hQ : ∀ p ∈ S, (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ)) :
    ∑ p ∈ S, F d (pt d p.1 p.2) ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w)
      + (1/2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
          frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
  classical
  have hdisj : (↑S : Set (ℤ × ℤ)).Pairwise (fun p q => Disjoint (rectOf d p) (rectOf d q)) := by
    intro p hp q hq hne
    exact disjoint_rectOf (d := d) (lt_of_lt_of_le (by norm_num) hd) (hv p hp) (hv q hq) hne
  have hInt_sum : ∑ p ∈ S, (∫ w in rectOf d p, F d w)
      = ∫ w in ⋃ p ∈ S, rectOf d p, F d w := by
    rw [integral_biUnion_finset S (fun p _ => measurableSet_rectOf d p) hdisj
      (fun p hp => integrableOn_rectOf hd (hv p hp) (hpos p hp) (hQ p hp))]
  have hsubset : ⋃ p ∈ S, rectOf d p ⊆ Q N := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨p, hpS, hwp⟩ := hw
    exact rectOf_subset_Q (by omega) (hv p hpS) (hpos p hpS) (hQ p hpS) hwp
  have hmono : (∫ w in ⋃ p ∈ S, rectOf d p, F d w) ≤ ∫ w in Q N, F d w := by
    refine setIntegral_mono_set (integrableOn_F_Q hd N) ?_ (Filter.Eventually.of_forall hsubset)
    filter_upwards [ae_restrict_mem (measurableSet_Q N)] with w hw
    exact (F_bounds_Q hd hw).1
  have hif : ∑ p ∈ S, (if 1 ≤ (pt d p.1 p.2).1 then (0:ℝ)
        else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2))
      = (1 / 2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
          frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
    rw [sum_ite_neg, Finset.mul_sum]
  calc ∑ p ∈ S, F d (pt d p.1 p.2)
      ≤ ∑ p ∈ S, ((2 / Real.sqrt (d:ℝ)) * (∫ w in rectOf d p, F d w)
          + (if 1 ≤ (pt d p.1 p.2).1 then 0
              else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2))) :=
        Finset.sum_le_sum (fun p hp => point_domination hd (hv p hp) (hpos p hp) (hQ p hp))
    _ = (2 / Real.sqrt (d:ℝ)) * ∑ p ∈ S, (∫ w in rectOf d p, F d w)
          + ∑ p ∈ S, (if 1 ≤ (pt d p.1 p.2).1 then 0
              else (1 / 2) * frad d (((p.2 : ℝ) * r0 d) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w)
          + (1 / 2) * ∑ p ∈ S.filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
              frad d (((p.2 : ℝ) * r0 d) ^ 2) := by
        have hstep : (2 / Real.sqrt (d:ℝ)) * ∑ p ∈ S, (∫ w in rectOf d p, F d w)
            ≤ (2 / Real.sqrt (d:ℝ)) * (∫ w in Q N, F d w) := id <| by
          rw [hInt_sum]
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
        rw [hif]
        exact add_le_add hstep le_rfl

end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.LatticeSums
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section

open LandauSiegel.Theorem8_2 in

set_option maxHeartbeats 1000000 in
def jacobiSym_neg_eq_zero_of_dvd {d p : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    jacobiSym (-(d:ℤ)) p = 0 := by
  rw [jacobiSym.eq_zero_iff]
  refine ⟨hp.ne_zero, ?_⟩
  intro h1
  have hA : (-(d:ℤ)).natAbs = d := by simp
  have hB : (((p:ℕ):ℤ)).natAbs = p := by simp
  have hg : (-(d:ℤ)).gcd ((p:ℕ):ℤ) = p := id <| by
    rw [Int.gcd_eq_natAbs, hA, hB, Nat.gcd_eq_right hpd]
  rw [hg] at h1
  exact hp.ne_one h1

open LandauSiegel.Theorem8_2 in

set_option maxHeartbeats 1000000 in
def kroneckerPrime_neg_eq_zero_of_dvd {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ d) :
    kroneckerPrime (-(d:ℤ)) p = 0 := id <| by
  rw [kroneckerPrime, if_neg hp2]
  exact jacobiSym_neg_eq_zero_of_dvd hp hpd

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
def F_pt {u v : ℤ} (hv : v ≠ 0) :
    F d (pt d u v) = Real.log ((pt d u v).1 ^ 2 + (pt d u v).2 ^ 2)
      / ((pt d u v).1 ^ 2 + (pt d u v).2 ^ 2) := id <| by
  have hge : (d:ℝ)/4 ≤ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 :=
    pt_sq_ge_d4 (d := d) (u := u) (v := v) hv
  simp only [F]
  exact frad_eq_log hge

set_option maxHeartbeats 1000000 in
def sqrt_le_self_nat {N : ℕ} (hN : 1 ≤ N) : Real.sqrt (N:ℝ) ≤ (N:ℝ) := id <| by
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  calc Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ)^2) := Real.sqrt_le_sqrt (by nlinarith)
  _ = (N:ℝ) := Real.sqrt_sq (by linarith)

set_option maxHeartbeats 1000000 in
def box (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (N : ℤ) + 2)) (2 * (N : ℤ) + 2)).product
    (Finset.Icc (1 : ℤ) (2 * (N : ℤ) + 2))

set_option maxHeartbeats 1000000 in
def latticeFinset (d N : ℕ) : Finset (ℤ × ℤ) :=
  (box N).filter (fun p => 0 < (pt d p.1 p.2).1 ∧
    (pt d p.1 p.2).1 ^ 2 + (pt d p.1 p.2).2 ^ 2 ≤ (N : ℝ))

set_option maxHeartbeats 1000000 in
def mem_box {N : ℕ} {u v : ℤ} :
    (u, v) ∈ box N ↔ (-(2 * (N : ℤ) + 2) ≤ u ∧ u ≤ 2 * (N : ℤ) + 2) ∧
      (1 ≤ v ∧ v ≤ 2 * (N : ℤ) + 2) := id <| by
  simp [box, and_assoc]

set_option maxHeartbeats 1000000 in
def mem_latticeFinset {N : ℕ} {u v : ℤ} (hb : (u, v) ∈ box N)
    (h1 : 0 < (pt d u v).1)
    (h2 : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) :
    (u, v) ∈ latticeFinset d N :=
  Finset.mem_filter.mpr ⟨hb, h1, h2⟩

set_option maxHeartbeats 1000000 in
def latticeFinset_subset_box {N : ℕ} : latticeFinset d N ⊆ box N :=
  Finset.filter_subset _ _

set_option maxHeartbeats 1000000 in
def sqrt_ge_twelve (hd : 163 ≤ d) : (12:ℝ) ≤ Real.sqrt (d:ℝ) := by
  have h : (144:ℝ) ≤ (d:ℝ) := id <| by
    have : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  calc (12:ℝ) = Real.sqrt (12 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  _ = Real.sqrt 144 := by norm_num
  _ ≤ Real.sqrt (d:ℝ) := Real.sqrt_le_sqrt h

set_option maxHeartbeats 1000000 in
def mem_box_of (hd : 163 ≤ d) {N : ℕ} (hN : 1 ≤ N) {u v : ℤ} (hv : 1 ≤ v)
    (hQ : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 ≤ (N : ℝ)) : (u, v) ∈ box N := by
  rw [mem_box]
  have hr : (6:ℝ) ≤ r0 d := id <| by
    rw [r0]
    have := sqrt_ge_twelve hd
    linarith
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity

  have him : (pt d u v).2 = (v:ℝ) * r0 d := pt_snd d u v
  have hIm2 : ((v:ℝ) * r0 d) ^ 2 ≤ (N:ℝ) := by
    rw [← him]
    nlinarith [sq_nonneg (pt d u v).1]
  have hsqrtN : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have hvnn : (0:ℝ) ≤ (v:ℝ) := by
    have h1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
    linarith
  have hv6 : (v:ℝ) * 6 ≤ Real.sqrt (N:ℝ) := by
    have h1 : ((v:ℝ) * r0 d) ≤ Real.sqrt (N:ℝ) := by
      have h := Real.sqrt_le_sqrt hIm2
      rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ (v:ℝ) * r0 d)] at h
    nlinarith
  have hvN : (v:ℝ) ≤ (N:ℝ) := by
    have h2 := sqrt_le_self_nat hN
    nlinarith
  have hRe : |(pt d u v).1| ≤ Real.sqrt (N:ℝ) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (pt d u v).1])
  have hu : |(u:ℝ)| ≤ 2 * (N:ℝ) := by
    have h1 : (u:ℝ) = (pt d u v).1 - (v:ℝ) / 2 := by rw [pt_fst]; ring
    calc |(u:ℝ)| = |(pt d u v).1 - (v:ℝ) / 2| := by rw [h1]
      _ ≤ |(pt d u v).1| + |(v:ℝ) / 2| := abs_sub _ _
      _ ≤ Real.sqrt (N:ℝ) + (N:ℝ) := by
          have : |(v:ℝ) / 2| ≤ (N:ℝ) := by
            rw [abs_div]
            rw [abs_of_nonneg hvnn]
            simp only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
            linarith
          linarith
      _ ≤ 2 * (N:ℝ) := by
          have h2 := sqrt_le_self_nat hN
          linarith
  rw [abs_le] at hu
  constructor
  · constructor
    · have h1 : (-(2 * (N:ℤ) + 2) : ℤ) ≤ -(2 * (N:ℤ)) := by omega
      have h2 : (-(2 * (N:ℤ)) : ℤ) ≤ u := by
        have : (-(2 * (N:ℝ)) : ℝ) ≤ (u:ℝ) := hu.1
        exact_mod_cast this
      omega
    · have h2 : (u:ℤ) ≤ 2 * (N:ℤ) := by
        have : (u:ℝ) ≤ 2 * (N:ℝ) := hu.2
        exact_mod_cast this
      omega
  · constructor
    · exact hv
    · have h2 : (v:ℤ) ≤ (N:ℤ) := by exact_mod_cast hvN
      omega

set_option maxHeartbeats 1000000 in
def conj_pt (d : ℕ) (u v : ℤ) :
    pt d (u + v) (-v) = ((pt d u v).1, -(pt d u v).2) := id <| by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
def neg_pt (d : ℕ) (u v : ℤ) :
    pt d (-u) (-v) = (-(pt d u v).1, -(pt d u v).2) := id <| by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
def flip_pt (d : ℕ) (u v : ℤ) :
    pt d (-(u + v)) v = (-(pt d u v).1, (pt d u v).2) := id <| by
  simp only [pt]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
def norm_conj_pt (d : ℕ) (u v : ℤ) :
    (pt d (u + v) (-v)).1 ^ 2 + (pt d (u + v) (-v)).2 ^ 2
      = (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := id <| by
  rw [conj_pt]; ring

set_option maxHeartbeats 1000000 in
def norm_neg_pt (d : ℕ) (u v : ℤ) :
    (pt d (-u) (-v)).1 ^ 2 + (pt d (-u) (-v)).2 ^ 2
      = (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 := id <| by
  rw [neg_pt]; ring

set_option maxHeartbeats 1000000 in
def re_ne_zero_of_norm_prime (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    {p : ℕ} (hp : p.Prime) (hk : kroneckerPrime (-(d:ℤ)) p = 1) {u v : ℤ} (hv : v ≠ 0)
    (hnorm : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) : (pt d u v).1 ≠ 0 := by
  intro h0
  have hdodd : Odd d := by rw [Nat.odd_iff]; omega
  have hr : (0:ℝ) < r0 d := r0_pos (by omega)
  have him : (pt d u v).2 = (v:ℝ) * r0 d := pt_snd d u v
  have hp_eq : (p:ℝ) = ((v:ℝ) * r0 d) ^ 2 := by
    rw [← hnorm, h0, him]; ring
  have h4 : (4:ℝ) * (p:ℝ) = (v:ℝ) ^ 2 * (d:ℝ) := by
    have hsq : (Real.sqrt (d:ℝ)) ^ 2 = (d:ℝ) := Real.sq_sqrt (by positivity)
    rw [hp_eq, r0]
    nlinarith [hsq]
  have h4Z : (4:ℤ) * (p:ℤ) = v ^ 2 * (d:ℤ) := by
    have h := h4
    push_cast at h ⊢
    exact_mod_cast h
  have hdvd : (d:ℕ) ∣ 4 * p := by
    have hZ : ((d:ℤ)) ∣ ((4 * p : ℕ) : ℤ) := id <| by
      refine ⟨v ^ 2, ?_⟩
      push_cast
      linarith [h4Z]
    exact Int.natCast_dvd_natCast.mp hZ
  by_cases hpd : p ∣ d
  · rcases eq_or_ne p 2 with hp2 | hp2
    · subst hp2
      exact (Nat.not_even_iff_odd.mpr hdodd) (even_iff_two_dvd.mpr hpd)
    · have hzero := kroneckerPrime_neg_eq_zero_of_dvd hp hp2 hpd
      rw [hzero] at hk
      norm_num at hk
  · have hcop : Nat.Coprime d p := ((hp.coprime_iff_not_dvd.mpr hpd)).symm
    have hd4 : d ∣ 4 := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
    omega

set_option maxHeartbeats 1000000 in
def quadrant_rep (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d) {p : ℕ}
    (hp : p.Prime) (hk : kroneckerPrime (-(d:ℤ)) p = 1) {u v : ℤ} (hv : v ≠ 0)
    (hnorm : (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) :
    ∃ u' v' : ℤ, 1 ≤ v' ∧ 0 < (pt d u' v').1 ∧
      (pt d u' v').1 ^ 2 + (pt d u' v').2 ^ 2 = (p : ℝ) := id <| by

  obtain ⟨u₁, v₁, hv₁, hnorm₁⟩ : ∃ u₁ v₁ : ℤ, 1 ≤ v₁ ∧
      (pt d u₁ v₁).1 ^ 2 + (pt d u₁ v₁).2 ^ 2 = (p:ℝ) := by
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · exact ⟨u + v, -v, by omega, by rw [norm_conj_pt]; exact hnorm⟩
    · exact ⟨u, v, by omega, hnorm⟩

  rcases lt_trichotomy (pt d u₁ v₁).1 0 with hlt | heq | hgt
  · refine ⟨-(u₁ + v₁), v₁, hv₁, ?_, ?_⟩
    · rw [flip_pt]; simp; linarith
    · rw [flip_pt]; ring_nf; rw [hnorm₁]
  · exfalso
    exact re_ne_zero_of_norm_prime hd hmod hsq hp hk (by omega) hnorm₁ heq
  · exact ⟨u₁, v₁, hv₁, hgt, hnorm₁⟩

set_option maxHeartbeats 1000000 in
def latticeFinset_mem_Q (hd : 0 < d) {N : ℕ} {q : ℤ × ℤ} (hq : q ∈ latticeFinset d N) :
    pt d q.1 q.2 ∈ Q N := by
  obtain ⟨hb, h1, h2⟩ := Finset.mem_filter.mp hq
  have hv : 1 ≤ q.2 := (mem_box.mp hb).2.1
  have hv1 : (1:ℝ) ≤ (q.2:ℝ) := by exact_mod_cast hv
  have hr : (0:ℝ) < r0 d := r0_pos hd
  have him : 0 < (pt d q.1 q.2).2 := id <| by
    rw [pt_snd]; exact mul_pos (by linarith) hr
  exact ⟨h1, him, h2⟩

open LandauSiegel.Theorem8_2 in

set_option maxHeartbeats 1000000 in
def splitSum_le_lattice_sum (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) (N : ℕ) :
    splitSum (-(d:ℤ)) N ≤ ∑ q ∈ latticeFinset d N, F d (pt d q.1 q.2) := by
  classical
  set B : Finset ℕ := ((Finset.range (N + 1)).filter Nat.Prime).filter
    (fun p => kroneckerPrime (-(d:ℤ)) p = 1) with hB
  have hex : ∀ p : ℕ, p ∈ B → ∃ q : ℤ × ℤ, q ∈ latticeFinset d N ∧
      (pt d q.1 q.2).1 ^ 2 + (pt d q.1 q.2).2 ^ 2 = (p:ℝ) := by
    intro p hpB
    rw [hB] at hpB
    obtain ⟨hpN, hk⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hpR, hpp⟩ := Finset.mem_filter.mp hpN
    have hpN' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
    obtain ⟨u, v, hv, hnorm⟩ := hrep p hpp hk
    obtain ⟨u', v', hv', hre', hnorm'⟩ := quadrant_rep hd hmod hsq hpp hk hv hnorm
    have hp2 : 2 ≤ p := hpp.two_le
    have hpN'' : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hpN'
    refine ⟨(u', v'), ?_, hnorm'⟩
    refine mem_latticeFinset (mem_box_of hd (by omega) hv' ?_) hre' ?_
    · rw [hnorm']; exact hpN''
    · rw [hnorm']; exact hpN''
  set q : ℕ → ℤ × ℤ := fun p => if h : p ∈ B then Classical.choose (hex p h) else (0, 1) with hq
  have hqmem : ∀ p ∈ B, q p ∈ latticeFinset d N := by
    intro p hp
    have h : q p = Classical.choose (hex p hp) := by rw [hq]; simp only [dif_pos hp]
    rw [h]
    exact (Classical.choose_spec (hex p hp)).1
  have hqnorm : ∀ p ∈ B, (pt d (q p).1 (q p).2).1 ^ 2 + (pt d (q p).1 (q p).2).2 ^ 2
      = (p:ℝ) := by
    intro p hp
    have h : q p = Classical.choose (hex p hp) := by rw [hq]; simp only [dif_pos hp]
    rw [h]
    exact (Classical.choose_spec (hex p hp)).2
  have hqF : ∀ p ∈ B, F d (pt d (q p).1 (q p).2) = Real.log p / p := by
    intro p hp
    have hv : (q p).2 ≠ 0 := by
      have hb := latticeFinset_subset_box (hqmem p hp)
      have h1 : 1 ≤ (q p).2 := (mem_box.mp hb).2.1
      omega
    rw [F_pt hv, hqnorm p hp]
  have hqinj : ∀ p ∈ B, ∀ p' ∈ B, q p = q p' → p = p' := by
    intro p hp p' hp' he
    have h1 := hqnorm p hp
    have h2 := hqnorm p' hp'
    rw [he] at h1
    have h3 : (p:ℝ) = (p':ℝ) := by rw [← h1, ← h2]
    exact_mod_cast h3
  have hsum : splitSum (-(d:ℤ)) N = ∑ p ∈ B, Real.log p / p := by
    rw [hB, splitSum, primeSum, ← Finset.sum_filter]
  calc splitSum (-(d:ℤ)) N = ∑ p ∈ B, Real.log p / p := hsum
    _ = ∑ p ∈ B, F d (pt d (q p).1 (q p).2) :=
        Finset.sum_congr rfl (fun p hp => (hqF p hp).symm)
    _ = ∑ r ∈ B.image q, F d (pt d r.1 r.2) :=
        (Finset.sum_image (s := B) (g := q) (f := fun r : ℤ × ℤ => F d (pt d r.1 r.2))
          (fun p hp p' hp' he => hqinj p hp p' hp' he)).symm
    _ ≤ ∑ r ∈ latticeFinset d N, F d (pt d r.1 r.2) := id <| by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro r hr
          obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp hr
          exact hqmem p hpB
        · intro r hr _
          exact (F_bounds_Q hd (latticeFinset_mem_Q (by omega) hr)).1

end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.AxisEstimate
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section
variable {d : ℕ}

def exp_36_lt_forty : Real.exp (3.6 : ℝ) < 40 := by
  have h3 : Real.exp (3.6 : ℝ) = Real.exp 3 * Real.exp (0.6 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have he3 : Real.exp (3 : ℝ) < 20.09 := by
    rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have he06 : Real.exp (0.6 : ℝ) ≤ 1.95 := by
    have h : Real.exp (0.6 : ℝ) = Real.exp 1 / Real.exp (0.4 : ℝ) := by
      rw [eq_div_iff (ne_of_gt (Real.exp_pos _)), ← Real.exp_add]; norm_num
    rw [h, div_le_iff₀ (Real.exp_pos (0.4 : ℝ))]
    have h4 : (1.4:ℝ) ≤ Real.exp (0.4 : ℝ) := id <| by
      have := Real.add_one_le_exp (0.4 : ℝ); linarith
    have h5 : Real.exp (1:ℝ) < 2.72 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  rw [h3]
  nlinarith [Real.exp_pos (0.6:ℝ)]

def Lf_ge_36 (hd : 163 ≤ d) : (3.6 : ℝ) ≤ Lf d := by
  rw [Lf]
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : Real.exp (3.6 : ℝ) < 40 := exp_36_lt_forty
  have h2 : (163:ℝ)/4 ≤ (d:ℝ)/4 := id <| by
    have : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  linarith

def log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h0 : (0:ℝ) < x := by linarith
  have hpos : (0:ℝ) < Real.sqrt x := Real.sqrt_pos.mpr h0
  have h := Real.log_le_sub_one_of_pos hpos
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := id <| by
    rw [Real.log_sqrt h0.le]; ring
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0.le
  rw [hlog]
  nlinarith [Real.sqrt_nonneg x]

def sqrt_sub_sqrt {v : ℕ} (hv : 2 ≤ v) :
    Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1)
      = 1/(Real.sqrt (v:ℝ) + Real.sqrt ((v:ℝ)-1)) := by
  have hv2 : (2:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv1 : (0:ℝ) < (v:ℝ) - 1 := by linarith
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
  have ht : Real.sqrt ((v:ℝ)-1) * Real.sqrt ((v:ℝ)-1) = (v:ℝ)-1 :=
    Real.mul_self_sqrt hv1.le
  have hs0 : (0:ℝ) < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hv0
  have ht0 : (0:ℝ) < Real.sqrt ((v:ℝ)-1) := Real.sqrt_pos.mpr hv1
  have hkey : (Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1))
      * (Real.sqrt (v:ℝ) + Real.sqrt ((v:ℝ)-1)) = 1 := id <| by
    nlinarith [hs, ht]
  field_simp
  linarith [hkey]

def inv_mul_sqrt_le {v : ℕ} (hv : 2 ≤ v) :
    (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) ≤ 2*(1/Real.sqrt ((v:ℝ)-1) - 1/Real.sqrt (v:ℝ)) := id <| by
  have hv2 : (2:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv1 : (0:ℝ) < (v:ℝ) - 1 := by linarith
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
  have ht : Real.sqrt ((v:ℝ)-1) * Real.sqrt ((v:ℝ)-1) = (v:ℝ)-1 :=
    Real.mul_self_sqrt hv1.le
  have hs0 : (0:ℝ) < Real.sqrt (v:ℝ) := Real.sqrt_pos.mpr hv0
  have ht0 : (0:ℝ) < Real.sqrt ((v:ℝ)-1) := Real.sqrt_pos.mpr hv1
  have hst := sqrt_sub_sqrt hv

  have hkey : Real.sqrt ((v:ℝ)-1) ≤ 2*(v:ℝ)*(Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1)) := by
    rw [hst, mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [hs, ht]
  have hR : 2*(1/Real.sqrt ((v:ℝ)-1) - 1/Real.sqrt (v:ℝ))
      = 2*(Real.sqrt (v:ℝ) - Real.sqrt ((v:ℝ)-1))
        / (Real.sqrt ((v:ℝ)-1) * Real.sqrt (v:ℝ)) := by
    field_simp
  rw [hR, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hkey, hs, ht, hs0, ht0]

def sum_range_inv_sq_aux (M : ℕ) :
    ∑ k ∈ Finset.range (M+1), (1:ℝ)/((k:ℝ)+1)^2 ≤ 2 - 1/((M:ℝ)+1) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1:ℝ)/((n:ℝ)+1+1)^2 ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) := by
      have he : 1/((n:ℝ)+1) - 1/((n:ℝ)+1+1) = 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := id <| by
        field_simp
        ring
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

def telescope_sqrt (M : ℕ) :
    ∑ k ∈ Finset.range M, ((1:ℝ)/Real.sqrt ((k:ℝ)+1) - 1/Real.sqrt ((k:ℝ)+2))
      = 1 - 1/Real.sqrt ((M:ℝ)+1) := id <| by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

def sum_inv_sq_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, (1:ℝ)/(v:ℝ)^2 ≤ 2 := by
  rcases Finset.eq_empty_or_nonempty V with he | hne
  · rw [he]; simp
  · obtain ⟨v0, hv0⟩ := hne
    set M := V.sup id with hM
    have hsub : V ⊆ Finset.range (M+1) := by
      intro v hv
      rw [Finset.mem_range]
      have h1 : v ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv
      omega
    have hstep : ∑ v ∈ V, (1:ℝ)/(v:ℝ)^2 ≤ ∑ v ∈ Finset.range (M+1), (1:ℝ)/(v:ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    have h0 : ∑ v ∈ Finset.range (M+1), (1:ℝ)/(v:ℝ)^2
        = ∑ k ∈ Finset.range M, (1:ℝ)/((k:ℝ)+1)^2 := id <| by
      rw [Finset.sum_range_succ']
      norm_num
    rw [h0] at hstep
    have h2 := sum_range_inv_sq_aux M
    rw [Finset.sum_range_succ] at h2
    have h4 : (0:ℝ) ≤ 1/((M:ℝ)+1)^2 := by positivity
    have h5 : (0:ℝ) ≤ 1/((M:ℝ)+1) := by positivity
    have h6 : ∑ k ∈ Finset.range M, (1:ℝ)/((k:ℝ)+1)^2 ≤ 2 := by linarith
    linarith

def sum_inv_mul_sqrt_range : ∀ M : ℕ, 1 ≤ M →
    ∑ k ∈ Finset.range M, (1:ℝ)/(((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1))
      ≤ 1 + 2*(1 - 1/Real.sqrt (M:ℝ)) := by
  intro M
  induction M with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with heq | hlt
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hn1 : 1 ≤ n := by omega
      rw [Finset.sum_range_succ]
      have h1 := ih hn1
      have h2 := inv_mul_sqrt_le (v := n+1) (by omega)
      have h3 : ((n:ℝ)+1) ≠ 0 := by positivity
      have h4 : Real.sqrt ((n:ℝ)+1) ≠ 0 := by positivity
      have hcast : (((n+1 : ℕ)):ℝ) = (n:ℝ)+1 := by push_cast; ring
      rw [hcast]
      have h5 : (1:ℝ)/(((n:ℝ)+1) * Real.sqrt ((n:ℝ)+1))
          ≤ 2*(1/Real.sqrt ((n:ℝ)+1-1) - 1/Real.sqrt ((n:ℝ)+1)) := id <| by
        have := h2
        rwa [hcast] at this
      have h6 : ((n:ℝ)+1-1) = (n:ℝ) := by ring
      rw [h6] at h5
      linarith

def sum_inv_mul_sqrt_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) ≤ 3 := by
  rcases Finset.eq_empty_or_nonempty V with he | hne
  · rw [he]; simp
  · obtain ⟨v0, hv0⟩ := hne
    set M := V.sup id with hM
    have hM1 : 1 ≤ M := by
      have h1 : 1 ≤ v0 := hV v0 hv0
      have h2 : v0 ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv0
      omega
    have hsub : V ⊆ Finset.range (M+1) := by
      intro v hv
      rw [Finset.mem_range]
      have h1 : v ≤ M := by rw [hM]; exact Finset.le_sup (f := id) hv
      omega
    have hstep : ∑ v ∈ V, (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ))
        ≤ ∑ v ∈ Finset.range (M+1), (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    have h0 : ∑ v ∈ Finset.range (M+1), (1:ℝ)/((v:ℝ) * Real.sqrt (v:ℝ))
        = ∑ k ∈ Finset.range M, (1:ℝ)/(((k:ℝ)+1) * Real.sqrt ((k:ℝ)+1)) := id <| by
      rw [Finset.sum_range_succ']
      norm_num
    rw [h0] at hstep
    have h2 := sum_inv_mul_sqrt_range M hM1
    have h3 : (0:ℝ) < Real.sqrt (M:ℝ) := by positivity
    have h4 : 1/Real.sqrt (M:ℝ) ≥ 0 := by positivity
    linarith

def sum_log_inv_sq_le {V : Finset ℕ} (hV : ∀ v ∈ V, 1 ≤ v) :
    ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2 ≤ 6 := by
  have h1 : ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2
      ≤ ∑ v ∈ V, 2/((v:ℝ) * Real.sqrt (v:ℝ)) := by
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hV v hv
    have hv0 : (0:ℝ) < (v:ℝ) := by linarith
    have hs : Real.sqrt (v:ℝ) * Real.sqrt (v:ℝ) = (v:ℝ) := Real.mul_self_sqrt hv0.le
    have he : 2/((v:ℝ) * Real.sqrt (v:ℝ)) = 2*Real.sqrt (v:ℝ)/(v:ℝ)^2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hs]
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [log_le_two_sqrt hv1, sq_nonneg (v:ℝ)]
  have h2 : ∑ v ∈ V, 2/((v:ℝ) * Real.sqrt (v:ℝ))
      = 2 * ∑ v ∈ V, 1/((v:ℝ) * Real.sqrt (v:ℝ)) := id <| by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [mul_one_div])
  have h3 := sum_inv_mul_sqrt_le hV
  rw [h2] at h1
  linarith

def frad_axis_eq (d : ℕ) (hd : 0 < d) {v : ℤ} (hv : 1 ≤ v) :
    frad d (((v:ℝ) * r0 d) ^ 2)
      = 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hv1 : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  have hv0 : (0:ℝ) < (v:ℝ) := by linarith
  have hvsq : ((v:ℝ) * r0 d)^2 = (v:ℝ)^2 * ((d:ℝ)/4) := by
    rw [r0, mul_pow, div_pow, Real.sq_sqrt hd0.le]
    ring
  have ht : (d:ℝ)/4 ≤ (v:ℝ)^2 * ((d:ℝ)/4) := id <| by
    have h1 : (1:ℝ) ≤ (v:ℝ)^2 := by nlinarith
    nlinarith
  rw [hvsq, frad_eq_log ht, Real.log_mul (by positivity) (by linarith), Real.log_pow,
    ← Lf]
  field_simp
  ring

def orange_inj {p q : ℤ × ℤ} (hp : 0 < (pt d p.1 p.2).1) (hp2 : ¬ 1 ≤ (pt d p.1 p.2).1)
    (hq : 0 < (pt d q.1 q.2).1) (hq2 : ¬ 1 ≤ (pt d q.1 q.2).1) (h : p.2 = q.2) : p = q := by
  have h1 : (pt d p.1 p.2).1 = 1/2 := by
    rcases re_classify hp with h | h
    · exact h
    · exact absurd h hp2
  have h2 : (pt d q.1 q.2).1 = 1/2 := by
    rcases re_classify hq with h' | h'
    · exact h'
    · exact absurd h' hq2
  have hp1 : 2 * ((p.1 : ℝ) + (p.2 : ℝ)/2) = 1 := by
    rw [← pt_fst, h1]; norm_num
  have hq1 : 2 * ((q.1 : ℝ) + (q.2 : ℝ)/2) = 1 := id <| by
    rw [← pt_fst, h2]; norm_num
  have hZ : 2 * p.1 + p.2 = 1 := by exact_mod_cast (by linarith : (2:ℝ) * p.1 + p.2 = 1)
  have hZ' : 2 * q.1 + q.2 = 1 := by exact_mod_cast (by linarith : (2:ℝ) * q.1 + q.2 = 1)
  have : p.1 = q.1 := by omega
  exact Prod.ext this h

def axis_terms_le (hd : 163 ≤ d) (N : ℕ) :
    (1/2) * ∑ p ∈ (latticeFinset d N).filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1),
        frad d (((p.2 : ℝ) * r0 d) ^ 2) ≤ (4 * Lf d + 24) / (d:ℝ) := by
  classical
  have hd0 : (0:ℝ) < (d:ℝ) := id <| by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  set O := (latticeFinset d N).filter (fun p => ¬ 1 ≤ (pt d p.1 p.2).1) with hO

  have hv1 : ∀ p ∈ O, 1 ≤ p.2 := by
    intro p hp
    exact (mem_box.mp (latticeFinset_subset_box (Finset.mem_filter.mp hp).1)).2.1
  have hpos : ∀ p ∈ O, 0 < (pt d p.1 p.2).1 := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hneg : ∀ p ∈ O, ¬ 1 ≤ (pt d p.1 p.2).1 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hinj : ∀ p ∈ O, ∀ q ∈ O, (p.2).toNat = (q.2).toNat → p = q := by
    intro p hp q hq he
    have h1 : 1 ≤ p.2 := hv1 p hp
    have h2 : 1 ≤ q.2 := hv1 q hq
    have h3 : p.2 = q.2 := by
      have := congrArg (fun n : ℕ => (n:ℤ)) he
      push_cast at this
      rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2),
        Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ q.2)] at this
      exact this
    exact orange_inj (hpos p hp) (hneg p hp) (hpos q hq) (hneg q hq) h3
  set V := O.image (fun p => (p.2).toNat) with hV
  have hVpos : ∀ v ∈ V, 1 ≤ v := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have h1 : 1 ≤ p.2 := hv1 p hp
    have h2 : (1:ℤ) ≤ p.2 := h1
    have := Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2) ▸ h1
    omega

  have hsum : ∑ p ∈ O, frad d (((p.2 : ℝ) * r0 d) ^ 2)
      = ∑ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ)) := by
    rw [hV, Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [frad_axis_eq d (by omega) (hv1 p hp)]
    have h1 : 1 ≤ p.2 := hv1 p hp
    have hcast : (((p.2).toNat : ℕ) : ℝ) = (p.2 : ℝ) := by
      have h2 : (((p.2).toNat : ℕ) : ℤ) = p.2 := Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ p.2)
      calc (((p.2).toNat : ℕ) : ℝ) = ((((p.2).toNat : ℕ) : ℤ) : ℝ) := by push_cast; ring
        _ = ((p.2 : ℤ) : ℝ) := by rw [h2]
    rw [hcast]
  have hsplit : ∑ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ))
      = (4/(d:ℝ)) * (Lf d * ∑ v ∈ V, 1/(v:ℝ)^2
          + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2) := by
    have h1 : ∀ v ∈ V, 4 * (Lf d + 2 * Real.log (v:ℝ)) / ((v:ℝ)^2 * (d:ℝ))
        = (4/(d:ℝ)) * (Lf d * (1/(v:ℝ)^2) + 2 * (Real.log (v:ℝ)/(v:ℝ)^2)) := by
      intro v hv
      have hv1' : (1:ℝ) ≤ (v:ℝ) := by exact_mod_cast hVpos v hv
      have hv0 : (0:ℝ) < (v:ℝ) := by linarith
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, hsplit]
  have hA := sum_inv_sq_le hVpos
  have hB := sum_log_inv_sq_le hVpos
  have hL : (0:ℝ) ≤ Lf d := by linarith [Lf_ge_36 hd]
  have hd4 : (0:ℝ) < 4/(d:ℝ) := by positivity
  have key : Lf d * ∑ v ∈ V, 1/(v:ℝ)^2 + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2
      ≤ Lf d * 2 + 12 := by
    have h1 : Lf d * ∑ v ∈ V, 1/(v:ℝ)^2 ≤ Lf d * 2 :=
      mul_le_mul_of_nonneg_left hA hL
    have h2 : (2:ℝ) * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2 ≤ 2 * 6 :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    linarith
  have step : (4/(d:ℝ)) * (Lf d * ∑ v ∈ V, 1/(v:ℝ)^2
        + 2 * ∑ v ∈ V, Real.log (v:ℝ)/(v:ℝ)^2)
      ≤ (4/(d:ℝ)) * (Lf d * 2 + 12) := mul_le_mul_of_nonneg_left key hd4.le
  have eq1 : (1/2) * ((4/(d:ℝ)) * (Lf d * 2 + 12)) = (4 * Lf d + 24)/(d:ℝ) := by
    field_simp
    ring
  linarith [step, eq1]

end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.Polar
section
open MeasureTheory Real Set
open scoped ENNReal BigOperators

noncomputable section

namespace LandauSiegel
namespace Theorem8_2
namespace Prop85

def quadrant (R : ℝ) : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ ‖z‖ ≤ R}

def fRad (d r : ℝ) : ℝ :=
  if r ≤ Real.sqrt d / 2 then Real.log (d / 4) / (d / 4) else Real.log (r ^ 2) / r ^ 2

def fTrunc (d : ℝ) (z : ℂ) : ℝ := fRad d ‖z‖

def measurableSet_quadrant (R : ℝ) : MeasurableSet (quadrant R) := id <| by
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : ℂ | 0 < z.im} :=
    measurableSet_lt measurable_const Complex.measurable_im
  have h3 : MeasurableSet {z : ℂ | ‖z‖ ≤ R} :=
    measurableSet_le continuous_norm.measurable measurable_const
  exact h1.inter (h2.inter h3)

def polar_symm_eq (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r * Real.cos θ : ℝ) + (r * Real.sin θ : ℝ) * Complex.I := id <| by
  rw [Complex.polarCoord_symm_apply, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

def polar_symm_re (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := id <| by
  rw [polar_symm_eq]
  simp [Complex.cos_ofReal_re]

def polar_symm_im (r θ : ℝ) : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := id <| by
  rw [polar_symm_eq]
  simp [Complex.sin_ofReal_re]

def polar_symm_norm (r θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = |r| :=
  Complex.norm_polarCoord_symm (r, θ)

def polar_symm_re' (p : ℝ × ℝ) : (Complex.polarCoord.symm p).re = p.1 * Real.cos p.2 := id <| by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_re r θ

def polar_symm_im' (p : ℝ × ℝ) : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := id <| by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_im r θ

def polar_symm_norm' (p : ℝ × ℝ) : ‖Complex.polarCoord.symm p‖ = |p.1| := id <| by
  obtain ⟨r, θ⟩ := p
  exact polar_symm_norm r θ

def polar_theta_iff {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    0 < Real.cos θ ∧ 0 < Real.sin θ ↔ θ ∈ Ioo (0:ℝ) (π/2) := id <| by
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hcon (by linarith [hθ.1])
      linarith
    · by_contra hcon
      push Not at hcon
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith [hθ.2])
      linarith
  · rintro ⟨h1, h2⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
      Real.sin_pos_of_mem_Ioo ⟨h1, by linarith [pi_pos]⟩⟩

def setIntegral_indicator_of_measurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {s t : Set X}
    (ht : MeasurableSet t) (hs : MeasurableSet s) (f : X → E) :
    ∫ x in t, s.indicator f x ∂μ = ∫ x in t ∩ s, f x ∂μ := id <| by
  classical
  rw [← integral_indicator ht, ← integral_indicator (ht.inter hs)]
  congr with x
  by_cases hx : x ∈ t <;> by_cases hx2 : x ∈ s <;> simp [Set.indicator, hx, hx2]

def polar_formula (g : ℂ → ℝ) :
    ∫ p in (Ioi (0:ℝ) ×ˢ Ioo (-π) π), p.1 * g (Complex.polarCoord.symm p) = ∫ z, g z := id <| by
  simpa using Complex.integral_comp_polarCoord_symm g

def quadrant_indicator_polar {d R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π) :
    p.1 * (quadrant R).indicator (fTrunc d) (Complex.polarCoord.symm p)
      = (if p.1 ≤ R then p.1 * fRad d p.1 else 0)
        * (if p.2 ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0) := by
  classical
  have hr : 0 < p.1 := hp.1
  have hθ : p.2 ∈ Ioo (-π) π := hp.2
  have hmem : Complex.polarCoord.symm p ∈ quadrant R ↔
      (p.2 ∈ Ioo (0:ℝ) (π/2) ∧ p.1 ≤ R) := by
    rw [quadrant, mem_ofPred_eq, polar_symm_re', polar_symm_im', polar_symm_norm',
      abs_of_pos hr, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    exact ⟨fun h => ⟨(polar_theta_iff hθ).mp ⟨h.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨((polar_theta_iff hθ).mpr h.1).1, ((polar_theta_iff hθ).mpr h.1).2, h.2⟩⟩
  have hn : fTrunc d (Complex.polarCoord.symm p) = fRad d p.1 := id <| by
    simp only [fTrunc, polar_symm_norm', abs_of_pos hr]
  rw [Set.indicator_apply]
  by_cases hQ : Complex.polarCoord.symm p ∈ quadrant R
  · rw [if_pos hQ, hn, if_pos (hmem.mp hQ).2, if_pos (hmem.mp hQ).1]
    ring
  · rw [if_neg hQ]
    have h1 : ¬ (p.2 ∈ Ioo (0:ℝ) (π/2) ∧ p.1 ≤ R) := fun h => hQ (hmem.mpr h)
    by_cases hR : p.1 ≤ R <;> by_cases hT : p.2 ∈ Ioo (0:ℝ) (π/2)
    · exact absurd ⟨hT, hR⟩ h1
    · rw [if_pos hR, if_neg hT]; ring
    · rw [if_neg hR, if_pos hT]; ring
    · rw [if_neg hR, if_neg hT]; ring

def quadrant_integral_eq_prod {d R : ℝ} :
    ∫ z in quadrant R, fTrunc d z
      = (∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0))
        * (∫ θ in Ioo (-π) π, (if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0)) := id <| by
  rw [← integral_indicator (measurableSet_quadrant R)]
  rw [← polar_formula (fun z => (quadrant R).indicator (fTrunc d) z)]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (fun p hp => quadrant_indicator_polar hp)]
  rw [← setIntegral_prod_mul]
  rw [Measure.volume_eq_prod ℝ ℝ]

def integral_theta :
    ∫ θ in Ioo (-π) π, (if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0) = π / 2 := by
  classical
  have hfun : (fun θ : ℝ => if θ ∈ Ioo (0:ℝ) (π/2) then (1:ℝ) else 0)
      = (Ioo (0:ℝ) (π/2)).indicator (fun _ => (1:ℝ)) := by
    funext θ; by_cases h : θ ∈ Ioo (0:ℝ) (π/2) <;> simp [Set.indicator, h]
  have hset : Ioo (-π) π ∩ Ioo (0:ℝ) (π/2) = Ioo (0:ℝ) (π/2) := id <| by
    ext x; simp only [mem_inter_iff, mem_Ioo]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, h1, h2⟩
  rw [hfun, setIntegral_indicator_of_measurable measurableSet_Ioo measurableSet_Ioo, hset]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul, mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  ring

def fRad_mul_eq {d r : ℝ} (hd : 0 ≤ d) (hr : Real.sqrt d / 2 ≤ r) :
    r * fRad d r = Real.log (r ^ 2) / r := by
  have hdsq : (Real.sqrt d / 2) ^ 2 = d / 4 := id <| by
    rw [div_pow, Real.sq_sqrt hd]; norm_num
  by_cases h : r ≤ Real.sqrt d / 2
  · have hr' : r = Real.sqrt d / 2 := le_antisymm h hr
    subst hr'
    unfold fRad
    rw [if_pos h, hdsq]
    rcases eq_or_lt_of_le hd with h0 | h0
    · subst h0; norm_num
    · have hne : Real.sqrt d / 2 ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt h0.le]
      ring
  · have hlt : Real.sqrt d / 2 < r := lt_of_not_ge h
    have hnn : 0 ≤ Real.sqrt d / 2 := by positivity
    have hr0 : 0 < r := lt_of_le_of_lt hnn hlt
    unfold fRad
    rw [if_neg h]
    field_simp

def integral_radial {d R : ℝ} (hd : 4 ≤ d) (hR : Real.sqrt d / 2 ≤ R) :
    ∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
      = Real.log (d / 4) / 2 + Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4 := by
  have hd0 : 0 < d := by linarith
  have hdnn : (0:ℝ) ≤ d := hd0.le
  set r0 := Real.sqrt d / 2 with hr0def
  have hr0 : 0 < r0 := by
    rw [hr0def]; have := Real.sqrt_pos.mpr hd0; positivity
  have hr0sq : r0 ^ 2 = d / 4 := id <| by
    rw [hr0def, div_pow, Real.sq_sqrt hdnn]; norm_num
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hR

  have hstep1 : ∫ r in Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
      = ∫ r in Ioc (0:ℝ) R, r * fRad d r := by
    have hpt : ∀ r ∈ Ioi (0:ℝ), (if r ≤ R then r * fRad d r else 0)
        = (Iic R).indicator (fun r => r * fRad d r) r := by
      intro r _
      by_cases h : r ≤ R <;> simp [Set.indicator, h]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    rw [setIntegral_indicator_of_measurable measurableSet_Ioi measurableSet_Iic]
    rw [show Ioi (0:ℝ) ∩ Iic R = Ioc 0 R from by
      ext x; simp [Ioc, Ioi, Iic, and_assoc]]
  have hne0 : ∀ x : ℝ, r0 ≤ x → x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by linarith)

  have hInt1 : IntervalIntegrable (fun r : ℝ => r * fRad d r) volume 0 r0 := by
    have hcont : Continuous fun r : ℝ => r * (Real.log (d / 4) / (d / 4)) := by fun_prop
    refine IntervalIntegrable.congr ?_ (hcont.intervalIntegrable 0 r0)
    intro r hr
    show r * (Real.log (d / 4) / (d / 4)) = r * fRad d r
    rw [uIoc_of_le hr0.le] at hr
    unfold fRad
    rw [if_pos hr.2]
  have hInt2 : IntervalIntegrable (fun r : ℝ => r * fRad d r) volume r0 R := by
    have hcont : ContinuousOn (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
      apply ContinuousOn.div
      · exact ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono (by
          intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1))
      · exact continuousOn_id
      · intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1
    exact IntervalIntegrable.congr (by
      intro r hr
      show 2 * Real.log r / r = r * fRad d r
      rw [uIoc_of_le hR] at hr
      rw [fRad_mul_eq hdnn (by rw [← hr0def]; exact le_of_lt hr.1), Real.log_pow]
      norm_num) hcont.intervalIntegrable
  rw [hstep1, ← intervalIntegral.integral_of_le hR0.le,
    ← intervalIntegral.integral_add_adjacent_intervals (b := r0) hInt1 hInt2]

  have h1val : ∫ r in (0:ℝ)..r0, r * fRad d r = Real.log (d / 4) / 2 := by
    have hcongr : EqOn (fun r : ℝ => r * fRad d r)
        (fun r : ℝ => r * (Real.log (d / 4) / (d / 4))) (uIcc 0 r0) := by
      intro r hr
      show r * fRad d r = r * (Real.log (d / 4) / (d / 4))
      rw [uIcc_of_le hr0.le] at hr
      unfold fRad
      rw [if_pos hr.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
      integral_id]
    rw [hr0sq]
    have hd4 : (0:ℝ) < d / 4 := by linarith
    field_simp
    ring

  have h2val : ∫ r in r0..R, r * fRad d r
      = Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4 := by
    have hcongr : EqOn (fun r : ℝ => r * fRad d r)
        (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
      intro r hr
      show r * fRad d r = 2 * Real.log r / r
      rw [uIcc_of_le hR] at hr
      rw [fRad_mul_eq hdnn (by rw [← hr0def]; exact hr.1), Real.log_pow]
      norm_num
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ uIcc r0 R,
        HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x / x) x := by
      intro x hx
      rw [uIcc_of_le hR] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h := (Real.hasDerivAt_log hx0).pow 2
      refine h.congr_deriv ?_
      rw [div_eq_mul_inv]; norm_num
    have hint2 : IntervalIntegrable (fun r : ℝ => 2 * Real.log r / r) volume r0 R := by
      have hcont : ContinuousOn (fun r : ℝ => 2 * Real.log r / r) (uIcc r0 R) := by
        apply ContinuousOn.div
        · exact ContinuousOn.mul continuousOn_const (Real.continuousOn_log.mono (by
            intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1))
        · exact continuousOn_id
        · intro x hx; rw [uIcc_of_le hR] at hx; exact hne0 x hx.1
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    have hlogr0 : Real.log r0 = Real.log (d / 4) / 2 := by
      have h2 : Real.log (r0 ^ 2) = 2 * Real.log r0 := by
        rw [Real.log_pow]; norm_num
      rw [hr0sq] at h2
      linarith
    rw [hlogr0]
    ring
  rw [h1val, h2val]
  ring

def integral_quadrant {d R : ℝ} (hd : 4 ≤ d) (hR : Real.sqrt d / 2 ≤ R) :
    ∫ z in quadrant R, fTrunc d z
      = Real.pi / 2 * (Real.log (d / 4) / 2 + Real.log R ^ 2 - Real.log (d / 4) ^ 2 / 4) := id <| by
  rw [quadrant_integral_eq_prod, integral_radial hd hR, integral_theta]
  ring

def integral_quadrant_sqrt {d N : ℝ} (hd : 4 ≤ d) (hN : d / 4 ≤ N) :
    ∫ z in quadrant (Real.sqrt N), fTrunc d z
      = Real.pi / 8 * ((Real.log N) ^ 2 - (Real.log (d / 4)) ^ 2 + 2 * Real.log (d / 4)) := by
  have hd0 : (0:ℝ) < d := by linarith
  have hN0 : (0:ℝ) ≤ N := by linarith
  have hd4 : (0:ℝ) ≤ d / 4 := by linarith
  have h1 : Real.sqrt (d / 4) = Real.sqrt d / 2 := by
    rw [Real.sqrt_div hd0.le 4]
    norm_num
  have hR : Real.sqrt d / 2 ≤ Real.sqrt N := id <| by
    rw [← h1]
    exact Real.sqrt_le_sqrt hN
  rw [integral_quadrant hd hR, Real.log_sqrt hN0]
  ring

def two_div_sqrt_mul_integral {d N : ℝ} (hd : 4 ≤ d) (hN : d / 4 ≤ N) :
    2 / Real.sqrt d * (∫ z in quadrant (Real.sqrt N), fTrunc d z)
      = Real.pi * (Real.log N) ^ 2 / (4 * Real.sqrt d)
        - Real.pi * ((Real.log (d / 4)) ^ 2 - 2 * Real.log (d / 4)) / (4 * Real.sqrt d) := id <| by
  have hd0 : (0:ℝ) < d := by linarith
  have hs : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd0)
  rw [integral_quadrant_sqrt hd hN]
  field_simp
  ring

end Prop85
end Theorem8_2
end LandauSiegel
end
end

-- Module LandauSiegel.Prop85.PolarBridge
section
open MeasureTheory
open scoped ENNReal BigOperators

namespace LandauSiegel.Prop85

noncomputable section

def image_equivRealProd_quadrant (N : ℕ) :
    Complex.measurableEquivRealProd ''
      LandauSiegel.Theorem8_2.Prop85.quadrant (Real.sqrt (N:ℝ)) = Q N := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hz
    rw [Complex.measurableEquivRealProd_apply]
    refine ⟨h1, h2, ?_⟩
    have hsq : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    have hsq2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h4 : ‖z‖ ^ 2 ≤ (N:ℝ) := by
      have h5 : ‖z‖ ^ 2 ≤ (Real.sqrt (N:ℝ)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg z) h3 2
      rwa [Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ))] at h5
    nlinarith [hsq, hsq2, h4]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨Complex.measurableEquivRealProd.symm w, ?_, Complex.measurableEquivRealProd.apply_symm_apply w⟩
    have hs : Complex.measurableEquivRealProd.symm w = ({ re := w.1, im := w.2 } : ℂ) :=
      Complex.measurableEquivRealProd_symm_apply w
    refine ⟨?_, ?_, ?_⟩
    · rw [hs]; simpa using h1
    · rw [hs]; simpa using h2
    · rw [hs]
      have hnorm : (‖({ re := w.1, im := w.2 } : ℂ)‖) ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      calc ‖({ re := w.1, im := w.2 } : ℂ)‖
          = Real.sqrt ((‖({ re := w.1, im := w.2 } : ℂ)‖) ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (N:ℝ) := id <| by
            rw [hnorm]
            exact Real.sqrt_le_sqrt h3

def F_equivRealProd {d : ℕ} (z : ℂ) :
    F d (Complex.measurableEquivRealProd z)
      = LandauSiegel.Theorem8_2.Prop85.fTrunc (d:ℝ) z := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have key : ‖z‖ ≤ Real.sqrt (d:ℝ) / 2 ↔ ‖z‖ ^ 2 ≤ (d:ℝ) / 4 := by
    constructor
    · intro h
      have h1 : ‖z‖ ^ 2 ≤ (Real.sqrt (d:ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h 2
      have h2 : (Real.sqrt (d:ℝ) / 2) ^ 2 = (d:ℝ)/4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith [h1, h2]
    · intro h
      have h1 : Real.sqrt (‖z‖ ^ 2) ≤ Real.sqrt ((d:ℝ)/4) := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (norm_nonneg z)] at h1
      have h2 : Real.sqrt ((d:ℝ)/4) = Real.sqrt (d:ℝ)/2 := id <| by
        rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ (d:ℝ))]
        norm_num
      linarith [h1, h2]
  show frad d ((Complex.measurableEquivRealProd z).1 ^ 2 + (Complex.measurableEquivRealProd z).2 ^ 2)
      = LandauSiegel.Theorem8_2.Prop85.fRad (d:ℝ) ‖z‖
  rw [Complex.measurableEquivRealProd_apply, hsq]
  simp only [LandauSiegel.Theorem8_2.Prop85.fRad, frad, Lf]
  by_cases hr : ‖z‖ ≤ Real.sqrt (d:ℝ) / 2
  · rw [if_pos hr, if_pos (key.mp hr)]
  · rw [if_neg hr, if_neg (fun h => hr (key.mpr h))]

def integral_Q_F {d : ℕ} (hd : 163 ≤ d) {N : ℕ} (hN : (d:ℝ)/4 ≤ (N:ℝ)) :
    ∫ w in Q N, F d w
      = Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2) + Real.pi * Lf d / 4 := by
  have hd4 : (4:ℝ) ≤ (d:ℝ) := by
    have h1 : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  have hmain : ∫ w in Q N, F d w
      = ∫ z in LandauSiegel.Theorem8_2.Prop85.quadrant (Real.sqrt (N:ℝ)),
          LandauSiegel.Theorem8_2.Prop85.fTrunc (d:ℝ) z := id <| by
    rw [← image_equivRealProd_quadrant (N := N)]
    rw [MeasureTheory.MeasurePreserving.setIntegral_image_emb
      Complex.volume_preserving_equiv_real_prod
      Complex.measurableEquivRealProd.measurableEmbedding (F d)]
    refine setIntegral_congr_fun (LandauSiegel.Theorem8_2.Prop85.measurableSet_quadrant _) ?_
    intro z _
    exact F_equivRealProd z
  rw [hmain, LandauSiegel.Theorem8_2.Prop85.integral_quadrant_sqrt hd4 hN]
  simp only [Lf]
  ring

end

end LandauSiegel.Prop85
end

-- Module LandauSiegel.Prop85.Complete
section
open scoped BigOperators
open MeasureTheory

namespace LandauSiegel.Prop85

noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 1000000 in
def final_ineq (hd : 163 ≤ d) :
    16 + 96 / Lf d ≤ Real.pi * (Lf d - 2) * Real.sqrt (d:ℝ) := by
  have hL : (3.6:ℝ) ≤ Lf d := Lf_ge_36 hd
  have hL0 : (0:ℝ) < Lf d := by linarith
  have h64 : 96 / Lf d ≤ 96 / 3.6 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hpi : (3:ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hsq : (12.7:ℝ) ≤ Real.sqrt (d:ℝ) := id <| by
    have h163 : (163:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have h1 : (12.7:ℝ) ^ 2 ≤ (163:ℝ) := by norm_num
    calc (12.7:ℝ) = Real.sqrt ((12.7:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (d:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hL2 : (1.6:ℝ) ≤ Lf d - 2 := by linarith
  have hnum : (16:ℝ) + 96 / 3.6 ≤ (3:ℝ) * 1.6 * 12.7 := by norm_num
  have h1 : Real.pi * (Lf d - 2) ≥ 3 * 1.6 := by nlinarith
  have h2 : (3 * 1.6) * 12.7 ≤ (Real.pi * (Lf d - 2)) * Real.sqrt (d:ℝ) :=
    mul_le_mul h1 hsq (by norm_num) (by nlinarith)
  linarith

set_option maxHeartbeats 1000000 in
def final_algebra (hd : 163 ≤ d) (N : ℕ) :
    (2 / Real.sqrt (d:ℝ)) * (Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2)
        + Real.pi * Lf d / 4) + (4 * Lf d + 24) / (d:ℝ)
      ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hsqd : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hd0
  have hL0 : (0:ℝ) < Lf d := by linarith [Lf_ge_36 hd]
  rw [← sub_nonneg]
  have key : Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ))
      - ((2 / Real.sqrt (d:ℝ)) * (Real.pi / 8 * ((Real.log (N:ℝ)) ^ 2 - (Lf d) ^ 2)
          + Real.pi * Lf d / 4) + (4 * Lf d + 24) / (d:ℝ))
      = (Real.pi * Lf d * (Lf d - 2) * (d:ℝ) - (16 * Lf d + 96) * Real.sqrt (d:ℝ))
        / (4 * (d:ℝ) * Real.sqrt (d:ℝ)) := by
    field_simp
    ring
  rw [key]
  apply div_nonneg _ (by positivity)
  have h5 := final_ineq hd
  have h4 : Real.sqrt (d:ℝ) * Real.sqrt (d:ℝ) = (d:ℝ) := Real.mul_self_sqrt hd0.le
  have h6 := mul_le_mul_of_nonneg_right h5 (le_of_lt hL0)
  have h7 := mul_le_mul_of_nonneg_right h6 (le_of_lt hsqd)
  have h8 : (16 + 96 / Lf d) * Lf d = 16 * Lf d + 96 := id <| by
    field_simp
  rw [h8] at h7
  nlinarith [h7, h4]

set_option maxHeartbeats 1000000 in
def splitSum_eq_zero_of_small (hd : 163 ≤ d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ))
    {N : ℕ} (hN : 4 * N < d) : LandauSiegel.Theorem8_2.splitSum (-(d:ℤ)) N = 0 := by
  classical
  rw [LandauSiegel.Theorem8_2.splitSum]
  show LandauSiegel.primeSum _ N = 0
  rw [LandauSiegel.primeSum]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  obtain ⟨hpR, hpp⟩ := Finset.mem_filter.mp hp
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpR)
  have hlt : (p:ℝ) < (d:ℝ)/4 := by
    have h1 : (4:ℝ) * (N:ℝ) < (d:ℝ) := by exact_mod_cast hN
    have h2 : (p:ℝ) ≤ (N:ℝ) := by exact_mod_cast hpN
    linarith
  rw [if_neg]
  intro hk
  obtain ⟨u, v, hv, hnorm⟩ := hrep p hpp hk
  have hge : (d:ℝ)/4 ≤ (p:ℝ) := id <| by
    rw [← hnorm]
    exact pt_sq_ge_d4 (d := d) (u := u) (v := v) hv
  linarith

open LandauSiegel.Theorem8_2 in

set_option maxHeartbeats 1000000 in
def split_sum_bound (hd : 163 ≤ d) (hmod : d % 4 = 3) (hsq : Squarefree d)
    (hrep : ∀ p : ℕ, p.Prime → kroneckerPrime (-(d:ℤ)) p = 1 →
      ∃ u v : ℤ, v ≠ 0 ∧ (pt d u v).1 ^ 2 + (pt d u v).2 ^ 2 = (p : ℝ)) (N : ℕ) :
    splitSum (-(d:ℤ)) N ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
  have hd0 : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hsqd : (0:ℝ) < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hd0
  rcases lt_or_ge (4 * N) d with hsmall | hbig
  · rw [splitSum_eq_zero_of_small hd hrep hsmall]
    have h1 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ 2 := sq_nonneg _
    have h2 : (0:ℝ) < Real.pi := Real.pi_pos
    have h3 : (0:ℝ) < 4 * Real.sqrt (d:ℝ) := by linarith
    exact div_nonneg (mul_nonneg h2.le h1) h3.le
  · have hNd : (d:ℝ)/4 ≤ (N:ℝ) := id <| by
      have : (d:ℝ) ≤ 4 * (N:ℝ) := by exact_mod_cast hbig
      linarith

    have h1 := splitSum_le_lattice_sum hd hmod hsq hrep N

    have h2 := lattice_sum_le_integral (d := d) hd (N := N) (latticeFinset d N)
      (fun p hp => (mem_box.mp (latticeFinset_subset_box hp)).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.1)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)

    have h3 := integral_Q_F hd hNd

    have h4 := axis_terms_le (d := d) hd N
    have hh := h2
    rw [h3] at hh
    have hsum : ∑ q ∈ latticeFinset d N, F d (pt d q.1 q.2)
        ≤ Real.pi * (Real.log (N:ℝ)) ^ 2 / (4 * Real.sqrt (d:ℝ)) := by
      linarith [hh, h4, final_algebra hd N]
    linarith

end
end LandauSiegel.Prop85
end

-- Module LandauSiegel.Corollary8_4.LogSum
section
open Nat hiding log log_pos
open Finset intervalIntegral MeasureTheory

namespace Cor84LogSum

open Real

variable {x : ℝ} (N : ℕ)

def sum_log_eq_log_factorial : ∑ n ∈ Ioc 0 N, log n = log N.factorial := id <| by
  rw [← prod_Ico_id_eq_factorial, ← log_prod (by intros; simp; grind), prod_natCast]
  rfl

def le_sum_log_nat : N * log N - N ≤ ∑ n ∈ Ioc 0 N, log n := id <| by
  by_cases! hN : N = 0
  · simp [hN]
  have : 0 ≤ log N := by positivity
  have : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [two_le_pi])
  grw [sum_log_eq_log_factorial, ← Stirling.le_log_factorial_stirling hN]
  linarith

end Cor84LogSum
end

-- Module LandauSiegel.Corollary8_4.Reduction
section
open scoped BigOperators
open Finset

namespace LandauSiegel

set_option maxHeartbeats 1000000 in
def sum_log_ge (N : ℕ) (_hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Ioc 0 N, Real.log n :=
  Cor84LogSum.le_sum_log_nat N

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
noncomputable def AΛ (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt d / d

set_option maxHeartbeats 1000000 in
noncomputable def PΛ (N : ℕ) : ℝ := primeSum (fun p => Real.log p / p) N

set_option maxHeartbeats 1000000 in
noncomputable def TΛ (N : ℕ) : ℝ := AΛ N - PΛ N

set_option maxHeartbeats 1000000 in
def AΛ_ge_log (N : ℕ) (hN : 1 ≤ N) : Real.log N - 1 ≤ AΛ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : ∑ n ∈ Ioc 0 N, Real.log (n : ℝ)
      ≤ (N : ℝ) * AΛ N := id <| by
    have hmain := Mertens.sum_log_eq_sum_mangoldt (x := (N : ℝ))
    rw [Nat.floor_natCast] at hmain
    rw [hmain, AΛ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    simp only [mem_Ioc] at hd
    have heq : (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ))
        = ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      ArithmeticFunction.vonMangoldt_nonneg
  have h2 := sum_log_ge N hN
  have h3 : (N : ℝ) * Real.log N - N ≤ (N : ℝ) * AΛ N := le_trans h2 h1
  have h4 : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * AΛ N := by nlinarith [h3]
  have h5 := le_of_mul_le_mul_left h4 hNpos
  linarith

end LandauSiegel
end
-- Module LandauSiegel.Corollary8_4.PrimeTail
section
namespace Cor84PR

open Nat hiding log log_pos
open Finset Filter Real Chebyshev intervalIntegral Asymptotics MeasureTheory Topology
  Measurable ContinuousOn
open ArithmeticFunction hiding log
open scoped Nat.Prime

section ConstructWeights

variable (x : ℝ) (N : ℕ)

noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n
noncomputable def e₁ : ℕ → ℝ := fun p ↦ if p.Prime then log p / (p * (p - 1)) else 0

noncomputable def E₁ : ℝ := ∑' p, e₁ p

def e₁_nonneg (p : ℕ) : 0 ≤ e₁ p := id <| by
  unfold e₁
  split_ifs with h
  · positivity [(mod_cast h.one_le : 1 ≤ (p : ℝ))]
  simp

def e₁_summable : Summable e₁ := id <| by
  refine (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 : ℝ) / 2) |>.const_div
    4).of_nonneg_of_le e₁_nonneg fun p ↦ ?_
  unfold e₁
  split_ifs with h
  · have : 2 ≤ (p : ℝ) := mod_cast h.two_le
    have : p * ((p : ℝ) - 1) ≥ p ^ 2 / 2 := by nlinarith
    grw [log_le_rpow_div (cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2), this]
    · field_simp
      rw [mul_assoc, ← rpow_add (by positivity)]
      ring_nf; norm_cast
    · grind
  · positivity

def E₁_nonneg : 0 ≤ E₁ := tsum_nonneg e₁_nonneg

def E₁_le : E₁ ≤ 1 := by
  refine e₁_summable.tsum_le_of_sum_range_le (fun N ↦ ?_)
  have : ∑ n ∈ range N, _ ≤ ∑ n ∈ range (2 * N + 5), _ :=
    sum_le_sum_of_subset_of_nonneg (by grind) (fun n _ _ ↦ e₁_nonneg n)
  have : ∑ n ∈ range (2 * N + 5), e₁ n = log 2 / 2 + log 3 / 6 + ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n
      := by
    convert sum_union (s₁ := {0,1,2,3,4}) (s₂ := .Ico 5 (2 * N + 5)) (by grind [disjoint_left])
    · ext; simp; omega
    norm_num [e₁]
  have : ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n = ∑ n ∈ .range N, e₁ (2 * n + 5) := by
    apply (sum_of_injOn (2 * · + 5) (by intro; grind) (by intro; grind) _ (by simp)).symm
    simp only [mem_Ico, coe_range, Set.mem_image, Set.mem_Iio, not_exists, e₁, ite_eq_right_iff]
    intro p _ h hp
    obtain ⟨ m, rfl ⟩ := hp.odd_of_ne_two (by omega)
    grind [h (m - 2)]
  let g : ℝ → ℝ := fun t ↦ log (2 * t + 3) / (2 * t + 3) ^ 2
  have : ∑ n ∈ .range N, e₁ (2 * n + 5) ≤ (5 / 4) * ∑ n ∈ .range N, g (n + 1) := id <| by
    simp only [e₁, g, cast_add, cast_mul, cast_ofNat, mul_sum]
    gcongr with i _
    ring_nf
    have : 0 ≤ log (5 + (i : ℝ) * 2) := log_nonneg (by norm_cast; omega)
    split_ifs
    · field_simp; ring_nf; gcongr <;> norm_num
    positivity

  have : ∑ n ∈ .range N, g (n + 1) ≤ ∫ x in 0..N, g x := by
    convert (antitoneOn_of_deriv_nonpos (convex_Icc 0 _) ..).sum_le_integral (a := N) (f := g)
        using 1
    · simp
    · simp
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      have : (2 * t + 3) ≠ 0 := by grind
      fun_prop (disch := grind)
    · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
      rw [interior_Icc] at ht
      have : (2 * t + 3) ^ 2 ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      simp at ht
      rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
        deriv_comp_mul_left 2 (fun t ↦ log (t + 3)), deriv_comp_add_const,
        deriv_comp_mul_left 2 (fun t ↦ (t + 3) ^ 2)]
      simp
      field_simp
      have : 0 ≤ 2 * t + 3 := by linarith
      have : 1 ≤ 2 * log (2 * t + 3) := by grw [← ht.1]; simp; linarith [log_three_gt_d9]
      grw [this]; simp
  have : ∫ x in 0..N, g x ≤ (log 3 + 1) / 6 := by
    let f : ℝ → ℝ := fun t ↦ (-log (2 * t + 3) - 1) / (2 * (2 * t + 3))
    have {x} (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
      have : HasDerivAt (2 * · + 3) 2 x := HasDerivAt.add_const _ (hasDerivAt_const_mul 2)
      convert! HasDerivAt.comp x ?_ this (h₂ := fun t ↦ (-log t - 1) / (2 * t))
        (h₂' := log (2 * x + 3) / (2 * (2 * x + 3)^2)) using 1
      · grind
      convert! HasDerivAt.fun_div (c' := -1 / (2 * x + 3)) _ (hasDerivAt_const_mul 2) _ using 1
      · field
      · convert! hasDerivAt_log (by linarith : 2 * x + 3 ≠ 0)|>.neg.sub_const _ using 1
        grind
      linarith
    have : 0 ≤ (N : ℝ) := cast_nonneg' N
    rw [integral_eq_sub_of_hasDerivAt (f := f)]
    · simp [f]; field_simp; grind [log_nonneg]
    · simp; grind
    · exact ContinuousOn.log (f := (2 * · + 3)) (by fun_prop) (by simp; grind)|>.div₀
        (by fun_prop) (by simp; grind)|>.intervalIntegrable
  linarith [log_two_lt_d9, log_three_lt_d9]

def sum_vonMangoldt_le_sum_prime_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p / p + E₁ := by
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, sum_PrimePow_eq_sum_sum _
    (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x ^ (1 / (k : ℝ))⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Prime.pow_minFac (by simp_all) (by grind)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    rw [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
    grw [← le_max_right]
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p / p +
      ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
  _ ≤ _ := by
    gcongr
    calc
      _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊, e₁ p := id <| by
        unfold e₁
        rw [← sum_filter, ← primesLE_eq_filter_Ioc_zero, sum_comm]
        gcongr with p hp
        simp_rw [← mul_one_div (log p), cast_pow, ← one_div_pow, ← mul_sum]
        rw [primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc] at hp
        gcongr
        grw [← Ico_add_one_add_one_eq_Ioc, geom_sum_Ico_le_of_lt_one (by simp)]
        · have : 0 < (p : ℝ) := mod_cast hp.1.1.pos
          norm_num; field_simp; simp
        · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
      _ ≤ _ := e₁_summable.sum_le_tsum _ fun p _ ↦ e₁_nonneg p

end ConstructWeights

end Cor84PR
end

-- Module LandauSiegel.Corollary8_4.GlobalTail
section
open scoped BigOperators
open Finset

namespace LandauSiegel

def TΛ_le_one (N : ℕ) : TΛ N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : ({0} : Finset ℕ).filter Nat.Prime = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst a
      exact Nat.not_prime_zero
    change AΛ 0 - PΛ 0 ≤ 1
    rw [PΛ, primeSum, Finset.range_one, hzero, Finset.sum_empty]
    simp [AΛ]
  have hN1 : 1 ≤ N := hN
  have h := Cor84PR.sum_vonMangoldt_le_sum_prime_add_E₁
    (x := (N : ℝ)) (by exact_mod_cast hN1)
  rw [Nat.floor_natCast] at h
  have hp : primeSum (fun p => Real.log p / p) N
      = ∑ p ∈ Nat.primesLE N, Real.log p / p := id <| by
    rw [primeSum, Nat.primesLE_eq_filter_range]
  rw [TΛ, AΛ, PΛ, hp]
  linarith [Cor84PR.E₁_le]

end LandauSiegel
end

namespace LandauSiegel.Theorem8_2
open Finset LandauSiegel.Theorem5_2
set_option maxHeartbeats 1000000 in
def not_even_neg_natCast {d : ℕ} (hdodd : Odd d) : ¬ Even (-(d : ℤ)) := id <| by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := hdodd
  have hm' : (d : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  omega

set_option maxHeartbeats 1000000 in
def kroneckerPrime_neg_two {d : ℕ} (hdodd : Odd d) :
    kroneckerPrime (-(d : ℤ)) 2 = 1 ∨ kroneckerPrime (-(d : ℤ)) 2 = -1 := id <| by
  have hne : ¬ Even (-(d : ℤ)) := not_even_neg_natCast hdodd
  rw [kroneckerPrime, if_pos rfl, if_neg hne]
  split <;> simp

set_option maxHeartbeats 1000000 in
def kroneckerPrime_neg_prime_zero {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {p : ℕ}
    (hpp : p.Prime) : kroneckerPrime (-(d : ℤ)) p = 0 ↔ p = d := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · subst hp2
    have hne : ¬ Even (-(d : ℤ)) := not_even_neg_natCast hdodd
    have hd2 : ¬ (2 = d) := id <| by
      rintro rfl
      exact hne ⟨-1, by norm_num⟩
    rw [kroneckerPrime, if_pos rfl, if_neg hne]
    split <;> simp [hd2]
  · haveI : Fact p.Prime := ⟨hpp⟩
    rw [Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2, legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      have h' : (p : ℤ) ∣ (d : ℤ) := (dvd_neg.mp h)
      have h'' : p ∣ d := by exact_mod_cast h'
      exact ((hdp.dvd_iff_eq hpp.ne_one).mp h'').symm
    · intro h
      subst h
      exact ⟨-1, by ring⟩

set_option maxHeartbeats 1000000 in
def kroneckerPrime_neg_prime_ne_zero {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {p : ℕ}
    (hpp : p.Prime) (hpd : p ≠ d) :
    kroneckerPrime (-(d : ℤ)) p = 1 ∨ kroneckerPrime (-(d : ℤ)) p = -1 := by
  rcases eq_or_ne p 2 with hp2 | hp2
  · subst hp2; exact kroneckerPrime_neg_two hdodd
  · haveI : Fact p.Prime := ⟨hpp⟩
    have hz : kroneckerPrime (-(d : ℤ)) p ≠ 0 := id <| by
      intro h0
      exact hpd ((kroneckerPrime_neg_prime_zero hdodd hdp hpp).mp h0)
    rw [Theorem5_2.Frob.kroneckerPrime_eq_legendreSym hpp hp2] at hz ⊢
    refine legendreSym.eq_one_or_neg_one p (a := -(d : ℤ)) ?_
    intro h0
    exact hz ((legendreSym.eq_zero_iff p (-(d : ℤ))).mpr h0)

set_option maxHeartbeats 1000000 in
def primeSum_split_eq {d : ℕ} (hdodd : Odd d) (hdp : d.Prime) {N : ℕ} (hdN : d ≤ N) :
    primeSum (fun p => Real.log p / p) N
      = inertSum (-(d : ℤ)) N + splitSum (-(d : ℤ)) N + Real.log d / d := by
  classical
  set S := (range (N + 1)).filter Nat.Prime with hS
  have hdS : d ∈ S := by
    simp only [hS, mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le hdN, hdp⟩
  have key : ∀ p ∈ S, Real.log p / p
      = (if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
        + ((if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
        + (if p = d then Real.log p / p else 0)) := by
    intro p hp
    have hpp : p.Prime := (mem_filter.mp hp).2
    by_cases hpd : p = d
    · subst hpd
      have h0 : kroneckerPrime (-(p : ℤ)) p = 0 :=
        (kroneckerPrime_neg_prime_zero hdodd hdp hpp).mpr rfl
      simp [h0]
    · rcases kroneckerPrime_neg_prime_ne_zero hdodd hdp hpp hpd with h | h <;> simp [h, hpd]
  calc primeSum (fun p => Real.log p / p) N
      = ∑ p ∈ S, Real.log p / p := by rw [primeSum, hS]
    _ = ∑ p ∈ S, ((if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
          + ((if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
          + (if p = d then Real.log p / p else 0))) := sum_congr rfl key
    _ = (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
          + (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
          + (∑ p ∈ S, if p = d then Real.log p / p else 0) := by
        rw [sum_add_distrib, sum_add_distrib]
        abel
    _ = inertSum (-(d : ℤ)) N + splitSum (-(d : ℤ)) N + Real.log d / d := by
        have h1 : (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = -1 then Real.log p / p else 0)
            = inertSum (-(d : ℤ)) N := by rw [inertSum, primeSum, hS]
        have h2 : (∑ p ∈ S, if kroneckerPrime (-(d : ℤ)) p = 1 then Real.log p / p else 0)
            = splitSum (-(d : ℤ)) N := by rw [splitSum, primeSum, hS]
        have h3 : (∑ p ∈ S, if p = d then Real.log p / p else 0) = Real.log d / d := id <| by
          rw [sum_ite_eq']
          simp [hdS]
        rw [h1, h2, h3]

set_option maxHeartbeats 1000000 in
def mainBound_neg (d N : ℕ) :
    mainBound (-(d : ℤ)) N
      = 1 / 2 * Real.log (N : ℝ) + 1 / 2 * Real.log (Real.sqrt (d : ℝ))
        + Real.log (Real.log (N : ℝ)) + Real.log 13
        + Aparam (Real.log (N : ℝ)) + Bparam (Real.sqrt (d : ℝ)) (Real.log (N : ℝ))
        + mfun (13 * Real.log (N : ℝ) / 2) := id <| by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have habs : absD (-(d : ℤ)) = (d : ℝ) := by simp [absD]
  simp only [mainBound, explicitRemainder, habs, Real.log_sqrt hd0]
  ring

end LandauSiegel.Theorem8_2

open Real
noncomputable section
namespace LandauSiegel.Theorem8_2
open LandauSiegel.Theorem5_2

def log_four : Real.log 4 ≤ 7/5 := id <| by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

def log_thirteen : Real.log 13 ≤ 3 := id <| by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h : (2.7 : ℝ)^3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [Real.exp_one_pow] at h
  norm_num at h
  linarith

def log_small {s : ℝ} (hs : 264 ≤ s) : Real.log s ≤ s/264 + 5 := id <| by
  have h : (2.7 : ℝ)^6 ≤ Real.exp 1 ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [Real.exp_one_pow] at h
  norm_num at h
  have h6 : Real.log 264 ≤ 6 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have h0 : 0 < s := by linarith
  have h' := Real.log_le_sub_one_of_pos (show 0 < s / 264 by positivity)
  rw [Real.log_div h0.ne' (by norm_num)] at h'
  linarith

def exp_large {t : ℝ} (ht : 80 ≤ t) : 1000*t ≤ Real.exp t := id <| by
  have h := Real.pow_div_factorial_le_exp t (by linarith) 3
  norm_num at h
  have h2 : 6000 ≤ t^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ t by linarith),
    show t^2*t=t^3 by ring]

def a_le {t : ℝ} (ht : 80 ≤ t) : Aparam t ≤ 27/5 := by
  have he := exp_large ht
  have hd : 0 < 2*Real.exp t := by positivity
  have h1 : (13*t+2)/(2*Real.exp t) ≤ 1/100 := (div_le_iff₀ hd).mpr (by linarith)
  have h2 : (Real.log 4 + 5*t)/(2*Real.exp t) ≤ 1/100 :=
    (div_le_iff₀ hd).mpr (by linarith [log_four])
  have h3 : 0 ≤ t := by linarith
  unfold Aparam
  calc
    _ ≤ 3 * (1+1/100)^2 * ((7:ℝ)/5+4/13+1/100) := id <| by
      gcongr
      exact log_four
    _ ≤ _ := by norm_num

def b_le {s t : ℝ} (hs : 264 ≤ s) (ht : 80 ≤ t) (hst : s ≤ 4*t) :
    Bparam s t ≤ 1/5 := id <| by
  have he := exp_large ht
  have h0 : 1 ≤ s := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : 3/Real.exp t ≤ 1/100 :=
    (div_le_iff₀ (Real.exp_pos t)).mpr (by linarith)
  have h2 : (2*Real.log s + 4*Real.log 2)/(26*t) ≤ 1/10 :=
    (div_le_iff₀ (by positivity : 0 < 26*t)).mpr (by
      linarith [log_small hs, Real.log_two_lt_d9])
  have hsn := Real.log_nonneg h0
  have hLn := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold Bparam
  calc
    _ ≤ (1 + 1/100) * ((1:ℝ)/13+1/10) := by gcongr
    _ ≤ _ := by norm_num

def scaled_logs {s t : ℝ} (hs : 264 ≤ s) (hst : s / π ≤ t) (hts : t ≤ s / π + 1) :
    80 ≤ t ∧ s ≤ 4*t ∧ Real.log t ≤ Real.log s - 1 := id <| by
  have he : s ≤ t*π := (div_le_iff₀ Real.pi_pos).mp hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) hst
  have hp : π ≤ (13:ℝ)/4 := by linarith [Real.pi_lt_d4]
  have ht : 80 ≤ t := by nlinarith
  refine ⟨ht, by nlinarith, ?_⟩
  have h1 : s/π ≤ s/3 :=
    div_le_div_of_nonneg_left hs0.le (by norm_num) Real.pi_gt_three.le
  have h2 : t*Real.exp 1 ≤ s := by nlinarith [Real.exp_one_lt_d9]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  linarith

def smooth_square {s t : ℝ} (hs : 264 ≤ s) (hst : s / π ≤ t) (hts : t ≤ s / π + 1) :
    -1/2*t + π*t^2/(4*s) ≤ -s/13 + 1/100 := by
  have hs0 : 0 < s := by linarith
  have hp := Real.pi_pos
  have hpi : π < 13/4 := by linarith [Real.pi_lt_d4]
  have hsq : (t-s/π)^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  have h1 : π*(t-s/π)^2 / (4*s) ≤ 1/100 :=
    (div_le_iff₀ (by positivity : 0 < 4*s)).mpr (by nlinarith)
  have h2 : s/13 ≤ s/(4*π) :=
    div_le_div_of_nonneg_left hs0.le (by positivity) (by linarith)
  have he : -1/2*t + π*t^2/(4*s) = -s/(4*π) + π*(t-s/π)^2/(4*s) := id <| by
    field_simp
    ring
  rw [he, neg_div, neg_div]
  exact add_le_add (neg_le_neg h2) h1

def final_analytic {s t : ℝ} (hs : 264 ≤ s) (hst : s / π ≤ t) (hts : t ≤ s / π + 1) :
    -1/2*t + 1/2*Real.log s + Real.log t + Real.log 13 + Aparam t + Bparam s t +
      Real.log 4 + 2 + π*t^2/(4*s) + 2 * Real.log s / s^2 < 0 := id <| by
  obtain ⟨ht, he, hlog⟩ := scaled_logs hs hst hts
  have hs0 : 0 < s := by linarith
  have hlast : 2*Real.log s / s^2 ≤ 1/100 :=
    (div_le_iff₀ (by positivity : 0 < s^2)).mpr (by nlinarith [log_small hs])
  linarith [log_four, log_thirteen, log_small hs, a_le ht, b_le hs ht he,
    smooth_square hs hst hts]

end LandauSiegel.Theorem8_2

open OMA.S_mo_278866
open NumberField
open scoped nonZeroDivisors

noncomputable section

namespace Stick

universe u

def Witness (K : Type u) [Field K] [NumberField K] : Prop :=
  ∃ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    Module.finrank K (CyclotomicField p K) + 1 = p ∧
      ¬ (∀ j ∈ stickelbergerIdeal K p, ∀ I, actOnIdealClass K p j I = 1)

variable (K : Type u) [Field K] [NumberField K]

variable (p : ℕ) [NeZero p]

abbrev exponent : CyclotomicAut K p →* (ZMod p)ˣ :=
  IsPrimitiveRoot.autToPow K
    (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K))

omit [NeZero p] in
def aut_card : Fintype.card (CyclotomicAut K p) = Module.finrank K (CyclotomicField p K) := id <| by
  have := IsCyclotomicExtension.isGalois {p} K (CyclotomicField p K)
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

def degree_le (hp : p.Prime) : Module.finrank K (CyclotomicField p K) ≤ p - 1 := id <| by
  rw [← aut_card, ← Nat.totient_prime hp, ← ZMod.card_units_eq_totient]
  exact Fintype.card_le_of_injective (exponent K p)
    (IsPrimitiveRoot.autToPow_injective K (IsCyclotomicExtension.zeta_spec p K _))

def exponent_bijective (hp : p.Prime)
    (h : Module.finrank K (CyclotomicField p K) + 1 = p) :
    Function.Bijective (exponent K p) := id <| by
  rw [Fintype.bijective_iff_injective_and_card, aut_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]
  exact ⟨IsPrimitiveRoot.autToPow_injective K (IsCyclotomicExtension.zeta_spec p K _), by omega⟩

def weight (σ : CyclotomicAut K p) : ℕ := (exponent K p σ⁻¹ : ZMod p).val

def integralTheta : MonoidAlgebra ℤ (CyclotomicAut K p) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun σ => (weight K p σ : ℤ)))

def integralTheta_mem : integralTheta K p ∈ stickelbergerIdeal K p := id <| by
  refine ⟨p • (1 : MonoidAlgebra ℤ (CyclotomicAut K p)), ?_⟩
  rw [map_nsmul, map_one, smul_mul_assoc, one_mul]
  apply MonoidAlgebra.ext
  ext σ
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply]
  change (↑(↑(weight K p σ) : ℤ) : ℚ) = p • ((weight K p σ : ℚ) / (p : ℚ))
  rw [nsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ (NeZero.ne (p : ℚ))]

omit [NeZero p] in
def conjugate_one (I : (Ideal (𝓞 (CyclotomicField p K)))⁰) :
    conjugateIdealClass K p 1 I = ClassGroup.mk0 I := id <| by
  unfold conjugateIdealClass
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (RingOfIntegers.mapRingEquiv (1 : CyclotomicAut K p).toRingEquiv) I.val = I.val
  have he : RingOfIntegers.mapRingEquiv (1 : CyclotomicAut K p).toRingEquiv =
      RingEquiv.refl _ := by ext x; rfl
  rw [he]
  exact Ideal.map_id _

def pid_of_all_mk0 (R : Type*) [CommRing R] [IsDedekindDomain R]
    (h : ∀ I : (Ideal R)⁰, ClassGroup.mk0 I = 1) : IsPrincipalIdealRing R := id <| by
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]
    exact bot_isPrincipal
  exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI)).mp (h _)

def act_integralTheta (I : (Ideal (𝓞 (CyclotomicField p K)))⁰) :
    actOnIdealClass K p (integralTheta K p) I =
      ∏ σ : CyclotomicAut K p, (conjugateIdealClass K p σ I) ^ (weight K p σ) := id <| by
  rw [actOnIdealClass, Finsupp.prod_fintype _ _ (by simp)]
  apply Finset.prod_congr rfl
  intro σ _
  exact zpow_natCast _ _

def of_not_pid (h : ¬ IsPrincipalIdealRing (𝓞 K)) : Witness K := by
  have hd : Module.finrank K (CyclotomicField 2 K) = 1 := by
    have h₁ := degree_le K 2 Nat.prime_two
    have h₂ : 0 < Module.finrank K (CyclotomicField 2 K) := Module.finrank_pos
    omega
  refine ⟨2, Nat.prime_two, by simpa using hd, ?_⟩
  intro hall
  have : Subsingleton (CyclotomicAut K 2) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq ((aut_card K 2).trans hd))
  have : IsPrincipalIdealRing (𝓞 (CyclotomicField 2 K)) := id <| by
    apply pid_of_all_mk0
    intro I
    have hi := hall _ (integralTheta_mem K 2) I
    rw [act_integralTheta, Fintype.prod_subsingleton _ 1, conjugate_one] at hi
    simpa [weight, ZMod.val_one] using hi
  let e : K ≃+* CyclotomicField 2 K := RingEquiv.ofBijective (algebraMap _ _)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  exact h (IsPrincipalIdealRing.of_surjective (RingOfIntegers.mapRingEquiv e.symm)
    (RingOfIntegers.mapRingEquiv e.symm).surjective)

def sum_weights (hp : p.Prime)
    (hd : Module.finrank K (CyclotomicField p K) + 1 = p) :
    2 * (∑ σ, weight K p σ) = (p - 1) * p := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let e := (Equiv.inv (CyclotomicAut K p)).trans
    (Equiv.ofBijective _ (exponent_bijective K p hp hd))
  rw [Fintype.sum_equiv e (weight K p) (fun a => (a : ZMod p).val) (fun _ => rfl), two_mul]
  conv_lhs =>
    rhs
    rw [← Fintype.sum_equiv (Equiv.neg (ZMod p)ˣ) (fun a => (-(a : ZMod p)).val)
      (fun a => (a : ZMod p).val) (fun _ => rfl)]
  rw [← Finset.sum_add_distrib]
  have h : ∀ a : (ZMod p)ˣ, (a : ZMod p).val + (-(a : ZMod p)).val = p := id <| by
    intro a
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero (a : ZMod p) := ⟨a.ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt _).le]
  simp only [h, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]

def odd_sum (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : Module.finrank K (CyclotomicField p K) + 1 = p) :
    Odd (∑ σ, weight K p σ) := by
  have h := sum_weights K p hp hd
  have h' : ((p - 1) * p) % 4 = 2 := id <| by
    rw [Nat.mul_mod, hp4, show (p - 1) % 4 = 2 by omega]
  rw [← h] at h'
  rw [Nat.odd_iff]
  omega

def principal_odd_power (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : Module.finrank K (CyclotomicField p K) + 1 = p)
    (hall : ∀ j ∈ stickelbergerIdeal K p, ∀ I, actOnIdealClass K p j I = 1)
    (P : Ideal (𝓞 (CyclotomicField p K))) (hP : P ≠ ⊥)
    (hfix : ∀ σ : CyclotomicAut K p,
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) P = P) :
    ∃ n : ℕ, Odd n ∧ (P ^ n).IsPrincipal := id <| by
  let I : (Ideal (𝓞 (CyclotomicField p K)))⁰ :=
    ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP⟩
  have he : ∀ σ, conjugateIdealClass K p σ I = ClassGroup.mk0 I := fun σ =>
    congrArg ClassGroup.mk0 (Subtype.ext (hfix σ))
  have hi := hall _ (integralTheta_mem K p) I
  rw [act_integralTheta] at hi
  simp only [he] at hi
  rw [Finset.prod_pow_eq_pow_sum, ← map_pow] at hi
  exact ⟨_, odd_sum K p hp hp4 hd, (ClassGroup.mk0_eq_one_iff (I ^ ∑ σ, weight K p σ).2).mp hi⟩

open Ideal

abbrev zetaInt : 𝓞 (CyclotomicField p K) :=
  (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)).toInteger

abbrev piElt : 𝓞 (CyclotomicField p K) := zetaInt K p - 1

def pi_pow (hp : p.Prime) :
    span {piElt K p} ^ (p - 1) =
    map (algebraMap ℤ (𝓞 (CyclotomicField p K))) (span {(p : ℤ)}) := id <| by
  have : Fact p.Prime := ⟨hp⟩
  rw [map_span, Set.image_singleton, map_natCast, span_singleton_pow]
  exact span_singleton_eq_span_singleton.mpr
    (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p
      (IsCyclotomicExtension.zeta_spec p K _))

def pi_ne (hp : p.Prime) : piElt K p ≠ 0 :=
  sub_ne_zero.mpr ((IsCyclotomicExtension.zeta_spec p K
    (CyclotomicField p K)).toInteger_isPrimitiveRoot.ne_one hp.one_lt)

def spanPi_ne (hp : p.Prime) :
    span {piElt K p} ≠ (0 : Ideal (𝓞 (CyclotomicField p K))) := id <| by
  exact mt Ideal.span_singleton_eq_bot.mp (pi_ne K p hp)

def full_inertia (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr K)
    (P : Ideal (𝓞 K)) [hP : P.IsMaximal] [hpP : P.LiesOver (span {(p : ℤ)})]
    (Q : Ideal (𝓞 (CyclotomicField p K))) [hQ : Q.IsPrime] [Q.LiesOver P] :
    Module.finrank K (CyclotomicField p K) + 1 = p ∧
    multiplicity Q (span {piElt K p}) = 1 ∧
    Q.inertia (CyclotomicAut K p) = ⊤ := by
  have hgal := IsCyclotomicExtension.isGalois {p} K (CyclotomicField p K)
  have hgalInt : IsGaloisGroup (CyclotomicAut K p) (𝓞 K) (𝓞 (CyclotomicField p K)) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K (CyclotomicField p K)
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hQp : Q.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
  have hQm : Q.IsMaximal := .of_liesOver_isMaximal Q P
  have hQ' := Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q) hQ
  have hm : P.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_eq_one_iff]
    exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hd P hP hpP
  have he : Nat.card (Q.inertia (CyclotomicAut K p)) =
      (p - 1) * multiplicity Q (span {piElt K p}) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q (CyclotomicAut K p),
      ← one_mul (Q.ramificationIdx (𝓞 K)), ← hm, ← Ideal.ramificationIdx_tower,
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ Q
        (Ideal.map_ne_bot_of_ne_bot hp0),
      ← pi_pow K p hp, FiniteMultiplicity.multiplicity_pow hQ'
        (FiniteMultiplicity.of_prime_left hQ' (spanPi_ne K p hp)), hm]
  have hc : Nat.card (CyclotomicAut K p) = Module.finrank K (CyclotomicField p K) := by
    rw [Nat.card_eq_fintype_card, aut_card]
  have hl := (Q.inertia (CyclotomicAut K p)).card_le_card_group
  have hpos : 0 < Nat.card (Q.inertia (CyclotomicAut K p)) := Nat.card_pos
  have hdeg := degree_le K p hp
  have hp1 := hp.one_lt
  have hmul : multiplicity Q (span {piElt K p}) = 1 := by
    rw [he] at hpos
    have hmultle : (p - 1) * multiplicity Q (span {piElt K p}) ≤ (p - 1) * 1 := id <| by
      rw [← he, mul_one]
      omega
    exact le_antisymm (Nat.le_of_mul_le_mul_left hmultle (by omega))
      (Nat.pos_of_mul_pos_left hpos)
  rw [hmul, mul_one] at he
  exact ⟨by omega, hmul, Subgroup.eq_top_of_card_eq _ (by omega)⟩

omit [NumberField K] [NeZero p] in
def map_of_inertia
    (Q : Ideal (𝓞 (CyclotomicField p K)))
    (hin : Q.inertia (CyclotomicAut K p) = ⊤)
    (σ : CyclotomicAut K p) (x : 𝓞 (CyclotomicField p K)) :
    Ideal.Quotient.mk Q (RingOfIntegers.mapRingEquiv σ.toRingEquiv x) =
      Ideal.Quotient.mk Q x := id <| by
  have hσ : σ ∈ Q.inertia (CyclotomicAut K p) := by rw [hin]; trivial
  apply Ideal.Quotient.eq.mpr
  exact hσ x

omit [NumberField K] [NeZero p] in
def invariant_of_inertia
    (Q : Ideal (𝓞 (CyclotomicField p K)))
    (hin : Q.inertia (CyclotomicAut K p) = ⊤)
    (σ : CyclotomicAut K p) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) Q = Q := id <| by
  ext x
  rw [← Ideal.symm_apply_mem_of_equiv_iff, ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact iff_of_eq (congrArg (· = 0) (map_of_inertia K p Q hin σ⁻¹ x))

def inversion_aut (hp : p.Prime)
    (hdeg : Module.finrank K (CyclotomicField p K) + 1 = p) :
    ∃ σ : CyclotomicAut K p,
      σ (IsCyclotomicExtension.zeta p K (CyclotomicField p K)) =
      (IsCyclotomicExtension.zeta p K (CyclotomicField p K))⁻¹ := id <| by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := (exponent_bijective K p hp hdeg).2 (-1)
  let ζ := IsCyclotomicExtension.zeta p K (CyclotomicField p K)
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p K _
  have ha : ζ ^ (exponent K p σ : ZMod p).val = σ ζ := hζ.autToPow_spec K _
  refine ⟨σ, ?_⟩
  change σ ζ = ζ⁻¹
  rw [← ha, hσ, Units.val_neg, Units.val_one, ZMod.val_neg_of_ne_zero,
    ZMod.val_one, ← mul_eq_one_iff_eq_inv₀ (hζ.ne_zero hp.ne_zero), ← pow_succ,
    Nat.sub_add_cancel hp.one_lt.le, hζ.pow_eq_one]

def inversion_complex [IsTotallyReal K] (σ : CyclotomicAut K p)
    (hσ : σ (IsCyclotomicExtension.zeta p K (CyclotomicField p K)) =
      (IsCyclotomicExtension.zeta p K (CyclotomicField p K))⁻¹)
    (φ : CyclotomicField p K →+* ℂ) (x : CyclotomicField p K) :
    φ (σ x) = starRingEnd ℂ (φ x) := by
  let ι := φ.comp (algebraMap K (CyclotomicField p K))
  let : Algebra K ℂ := ι.toAlgebra
  have hι := ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal ι)
  let f : CyclotomicField p K →ₐ[K] ℂ :=
    { φ.comp σ.toRingEquiv.toRingHom with
      commutes' := fun a => by
        change φ (σ (algebraMap K _ a)) = ι a
        rw [σ.commutes]
        rfl }
  let g : CyclotomicField p K →ₐ[K] ℂ :=
    { (starRingEnd ℂ).comp φ with
      commutes' := fun a => DFunLike.congr_fun hι a }
  have hζ := IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)
  have hfg : f = g := id <| by
    apply (hζ.powerBasis K).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change φ (σ _) = starRingEnd ℂ (φ _)
    rw [hσ, map_inv₀, Complex.inv_eq_conj
      ((hζ.map_of_injective φ.injective).norm'_eq_one (NeZero.ne p))]
  exact DFunLike.congr_fun hfg x

def torsion_ratio [IsTotallyReal K] (σ : CyclotomicAut K p)
    (hσ : σ (IsCyclotomicExtension.zeta p K (CyclotomicField p K)) =
      (IsCyclotomicExtension.zeta p K (CyclotomicField p K))⁻¹)
    {a u : 𝓞 (CyclotomicField p K)} (ha : a ≠ 0)
    (he : RingOfIntegers.mapRingEquiv σ.toRingEquiv a = a * u) :
    ∃ n : ℕ, 0 < n ∧ u ^ n = 1 := by
  have hm : σ (a : CyclotomicField p K) = (a : CyclotomicField p K) * u := by
    simpa using congrArg (algebraMap (𝓞 (CyclotomicField p K)) (CyclotomicField p K)) he
  have hn : ∀ φ : CyclotomicField p K →+* ℂ, ‖φ u‖ = 1 := id <| by
    intro φ
    have hne : φ a ≠ 0 := (map_ne_zero φ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha)
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hne)
    rw [mul_one, ← norm_mul, ← map_mul, ← hm, inversion_complex K p σ hσ, Complex.norm_conj]
  obtain ⟨n, hn', hne⟩ := Embeddings.pow_eq_one_of_norm_eq_one _ ℂ u.isIntegral_coe hn
  exact ⟨n, hn', RingOfIntegers.ext (by simpa using hne)⟩

def incompatible_residues {R : Type*} [CommRing R] [IsDomain R]
    {Q T : Ideal R} {u : R}
    (hQ : (-1 : R ⧸ Q) ≠ 1) (hT : (-1 : R ⧸ T) ≠ 1)
    (hq : Ideal.Quotient.mk Q u = -1) (ht : Ideal.Quotient.mk T u = 1)
    (n : ℕ) (hn : 0 < n) (hu : u ^ n = 1) : False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with hn' | hn'
    · obtain ⟨m, hm⟩ := hn'
      have hs : (u ^ m) ^ 2 = 1 := id <| by
        rw [pow_two, ← pow_add, ← hm, hu]
      rcases sq_eq_one_iff.mp hs with hm' | hm'
      · exact ih m (by omega) (by omega) hm'
      · have ha := congrArg (Ideal.Quotient.mk T) hm'
        rw [map_pow, ht, one_pow, map_neg, map_one] at ha
        exact hT ha.symm
    · have ha := congrArg (Ideal.Quotient.mk Q) hu
      rw [map_pow, hq, hn'.neg_one_pow, map_one] at ha
      exact hQ ha

omit [NeZero p] in
def minus_ne_one (_hp : p.Prime) (hp4 : p % 4 = 3)
    {R : Type*} [CommRing R] (Q : Ideal R) [Q.LiesOver (span {(p : ℤ)})] :
    (-1 : R ⧸ Q) ≠ 1 := by
  intro h
  have h₂ : (2 : R) ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_ofNat]
    linear_combination -h
  have hdiv : (p : ℤ) ∣ 2 := id <| by
    rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver Q, map_ofNat]
    exact h₂
  have hp2 : p ∣ 2 := by exact_mod_cast hdiv
  have := Nat.le_of_dvd (by decide : 0 < 2) hp2
  omega

def complement_of_multiplicity_one {R : Type*} [CommRing R] [IsDedekindDomain R]
    (Q : Ideal R) (hQ : Prime Q) {b : R} (hb : (span {b} : Ideal R) ≠ 0)
    (hm : multiplicity Q (span {b}) = 1) {n : ℕ} {a : R}
    (ha : Q ^ n = span {a}) :
    ∃ c : R, b ^ n = a * c ∧ c ∉ Q := by
  have hm' : multiplicity Q (span {b ^ n}) = n := id <| by
    rw [← span_singleton_pow, FiniteMultiplicity.multiplicity_pow hQ
      (FiniteMultiplicity.of_prime_left hQ hb), hm, mul_one]
  have hf := FiniteMultiplicity.of_prime_left hQ (pow_ne_zero n hb)
  rw [span_singleton_pow] at hf
  obtain ⟨hdiv, hn⟩ := hf.multiplicity_eq_iff.mp hm'
  rw [ha, Ideal.dvd_span_singleton, Ideal.mem_span_singleton] at hdiv
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨c, hc, fun hh => hn ?_⟩
  rw [pow_succ, ha, hc, ← span_singleton_mul_span_singleton]
  exact mul_dvd_mul_left _ (Ideal.dvd_span_singleton.mpr hh)

def residue_minus (hp : p.Prime)
    (Q : Ideal (𝓞 (CyclotomicField p K))) [hQ : Q.IsMaximal]
    (hin : Q.inertia (CyclotomicAut K p) = ⊤)
    (hm : multiplicity Q (span {piElt K p}) = 1)
    (σ : CyclotomicAut K p) (hσ : σ (IsCyclotomicExtension.zeta p K (CyclotomicField p K)) =
      (IsCyclotomicExtension.zeta p K (CyclotomicField p K))⁻¹)
    {a u : 𝓞 (CyclotomicField p K)} {n : ℕ} (hn : Odd n)
    (ha : Q ^ n = span {a}) (ha0 : a ≠ 0)
    (he : RingOfIntegers.mapRingEquiv σ.toRingEquiv a = a * u) :
    Ideal.Quotient.mk Q u = -1 := by
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hQ' := Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q) hQ.isPrime
  have hπ : piElt K p ∈ Q := by
    rw [← Ideal.dvd_span_singleton, ← dvd_iff_multiplicity_pos, hm]
    exact Nat.zero_lt_one
  have hz : Ideal.Quotient.mk Q (zetaInt K p) = 1 := by
    rw [← map_one (Ideal.Quotient.mk Q), Ideal.Quotient.eq]
    exact hπ
  have hprod : e (zetaInt K p) * zetaInt K p = 1 := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_one]
    change σ (IsCyclotomicExtension.zeta p K _) * IsCyclotomicExtension.zeta p K _ = 1
    rw [hσ, inv_mul_cancel₀ ((IsCyclotomicExtension.zeta_spec p K _).ne_zero hp.ne_zero)]
  have hpi : e (piElt K p) * zetaInt K p = -(piElt K p) := by
    rw [piElt, map_sub, map_one, sub_mul, hprod, one_mul, neg_sub]
  obtain ⟨c, hc, hcQ⟩ :=
    complement_of_multiplicity_one Q hQ' (spanPi_ne K p hp) hm ha
  have hec : u * e c * zetaInt K p ^ n = -c := id <| by
    apply mul_left_cancel₀ ha0
    rw [← mul_assoc, ← mul_assoc, ← he, ← map_mul, ← hc, map_pow,
      ← mul_pow, hpi, hn.neg_pow, hc, mul_neg]
  have hr := congrArg (Ideal.Quotient.mk Q) hec
  rw [map_mul, map_mul, map_pow, hz, one_pow, mul_one, map_neg,
    map_of_inertia K p Q hin] at hr
  apply mul_right_cancel₀ (Ideal.Quotient.eq_zero_iff_mem.not.mpr hcQ)
  rw [hr, neg_one_mul]

omit [NumberField K] [NeZero p] in
def residue_one (T : Ideal (𝓞 (CyclotomicField p K))) [T.IsPrime]
    (hin : T.inertia (CyclotomicAut K p) = ⊤)
    (σ : CyclotomicAut K p) {a u : 𝓞 (CyclotomicField p K)} (ha : a ∉ T)
    (he : RingOfIntegers.mapRingEquiv σ.toRingEquiv a = a * u) :
    Ideal.Quotient.mk T u = 1 := id <| by
  have hr := map_of_inertia K p T hin σ a
  rw [he, map_mul] at hr
  apply mul_left_cancel₀ (Ideal.Quotient.eq_zero_iff_mem.not.mpr ha)
  rw [hr, mul_one]

def GoodPrime : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ (p : ℤ) ∣ discr K ∧
    ∃ P R : Ideal (𝓞 K), P.IsMaximal ∧ R.IsMaximal ∧
      P.LiesOver (span {(p : ℤ)}) ∧ R.LiesOver (span {(p : ℤ)}) ∧ P ≠ R

def of_good_prime [IsTotallyReal K] (h : GoodPrime K) : Witness K := by
  obtain ⟨p, hp, hp4, hd, P, R, hP, hR, hPp, hRp, hne⟩ := h
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨Q, hQ, hQP⟩ : ∃ Q : Ideal (𝓞 (CyclotomicField p K)), Q.IsMaximal ∧ Q.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  obtain ⟨T, hT, hTR⟩ : ∃ T : Ideal (𝓞 (CyclotomicField p K)), T.IsMaximal ∧ T.LiesOver R :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral R
  have hQp := Ideal.LiesOver.trans Q P (span {(p : ℤ)})
  have hTp := Ideal.LiesOver.trans T R (span {(p : ℤ)})
  have hQT : Q ≠ T := by
    intro h
    exact hne (by rw [Q.over_def P, T.over_def R, h])
  obtain ⟨hdeg, hm, hi⟩ := full_inertia K p hp hd P Q
  have hj := (full_inertia K p hp hd R T).2.2
  refine ⟨p, hp, hdeg, ?_⟩
  intro hall
  have hfix := invariant_of_inertia K p Q hi
  have hQ0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
  obtain ⟨n, hn, hpr⟩ := principal_odd_power K p hp hp4 hdeg hall Q hQ0 hfix
  obtain ⟨a, ha : Q ^ n = span {a}⟩ := hpr.principal
  have ha0 : a ≠ 0 := by
    intro h
    exact pow_ne_zero n hQ0 (ha.trans (Ideal.span_singleton_eq_bot.mpr h))
  have haT : a ∉ T := by
    intro hat
    have hdv : T ∣ Q ^ n := Ideal.dvd_iff_le.mpr (ha.le.trans ((T.span_singleton_le_iff_mem).mpr hat))
    have ht := Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int T) hT.isPrime
    exact hQT (hQ.eq_of_le hT.ne_top (Ideal.dvd_iff_le.mp (ht.dvd_of_dvd_pow hdv)))
  obtain ⟨σ, hσ⟩ := inversion_aut K p hp hdeg
  have hass : Associated a (RingOfIntegers.mapRingEquiv σ.toRingEquiv a) := id <| by
    apply span_singleton_eq_span_singleton.mp
    have hm' := congrArg (Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv)) ha
    rwa [Ideal.map_pow, hfix, ha, map_span, Set.image_singleton] at hm'
  obtain ⟨u, hu⟩ := hass
  obtain ⟨k, hk, he⟩ := torsion_ratio K p σ hσ ha0 hu.symm
  exact incompatible_residues (minus_ne_one p hp hp4 Q) (minus_ne_one p hp hp4 T)
    (residue_minus K p hp Q hi hm σ hσ hn ha ha0 hu.symm)
    (residue_one K p T hj σ haT hu.symm) k hk he

def norm_congr {m : ℤ} {x y : 𝓞 K} (h : (m : 𝓞 K) ∣ x - y) :
    m ∣ Algebra.norm ℤ x - Algebra.norm ℤ y := id <| by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let q := Ideal.Quotient.mk (span {m})
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, Algebra.norm_eq_matrix_det b,
    Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.map_det]
  apply congrArg Matrix.det
  obtain ⟨z, hz⟩ := h
  have he : x = y + m • z := by rw [zsmul_eq_mul, add_comm, ← hz, sub_add_cancel]
  have hm : q m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  ext i j
  change q ((Algebra.leftMulMatrix b x) i j) = q ((Algebra.leftMulMatrix b y) i j)
  rw [he, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, hm, zero_mul, add_zero]

def prime_mod_four (n : ℕ) (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, h3, m, hm⟩
    have hmod : p % 4 * (m % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← hm, h]
    have h3' : m % 4 = 3 := by
      have hp4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases a : p % 4 <;> simp_all
      omega
    have hlt : m < n := id <| by
      rw [hm]
      exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨q, hq, hq3, hqm⟩ := ih m hlt h3'
    exact ⟨q, hq, hq3, hm.symm ▸ dvd_mul_of_dvd_right hqm p⟩

def prime_divisor_of_negative {z : ℤ} (hz : z < 0) (hz4 : 4 ∣ z - 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (p : ℤ) ∣ z := id <| by
  have ha : (z.natAbs : ℤ) = -z := by rw [Int.natCast_natAbs, abs_of_neg hz]
  obtain ⟨p, hp, hp4, hd⟩ := prime_mod_four z.natAbs (by omega)
  exact ⟨p, hp, hp4, by simpa [ha] using Int.ofNat_dvd.mpr hd⟩

omit [NeZero p] in
def common_prime (hp : p.Prime) (x : 𝓞 K) (hx : (p : ℤ) ∣ Algebra.norm ℤ x) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.LiesOver (span {(p : ℤ)}) ∧ x ∈ P := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ht : span {(p : 𝓞 K)} ⊔ span {x} ≠ ⊤ := by
    intro h
    have hc : IsCoprime (p : 𝓞 K) x :=
      (Ideal.isCoprime_span_singleton_iff _ _).mp (Ideal.isCoprime_iff_sup_eq.mpr h)
    obtain ⟨a, b, he⟩ := hc
    have hd : ((p : ℤ) : 𝓞 K) ∣ b * x - 1 := id <| by
      push_cast
      exact ⟨-a, by linear_combination he⟩
    have hv := norm_congr K hd
    rw [map_mul, map_one] at hv
    exact hp'.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right
      (dvd_mul_of_dvd_right hx (Algebra.norm ℤ b))).mp hv))
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ ht
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at hle
  refine ⟨P, hP, (Ideal.liesOver_span_iff hP.ne_top hp').mpr ?_, hle.2⟩
  simpa using hle.1

omit [NeZero p] in
def good_of_norm (hp : p.Prime) (hp4 : p % 4 = 3) (hd : ¬ (p : ℤ) ∣ discr K)
    (x : 𝓞 K) (hx : (p : ℤ) ∣ Algebra.norm ℤ x) (hnd : ¬ (p : 𝓞 K) ∣ x) :
    GoodPrime K := by
  obtain ⟨P, hP, hPp, hPx⟩ := common_prime K p hp x hx
  let I := map (algebraMap ℤ (𝓞 K)) (span {(p : ℤ)})
  have hI : I ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot (by simpa using hp.ne_zero)
  have he : I = span {(p : 𝓞 K)} := by simp [I, map_span]
  have hm : P.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_eq_one_iff]
    exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hd P hP hPp
  obtain ⟨J, hcop, hj⟩ := Ideal.eq_prime_pow_mul_coprime hI P
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ P hI,
    hm, pow_one] at hj
  have hJ : J ≠ ⊤ := id <| by
    intro ht
    rw [ht, Ideal.mul_top] at hj
    exact hnd (Ideal.mem_span_singleton.mp (show x ∈ span {(p : 𝓞 K)} by rw [← he, hj]; exact hPx))
  obtain ⟨R, hR, hJR⟩ := Ideal.exists_le_maximal _ hJ
  refine ⟨p, hp, hp4, hd, P, R, hP, hR, hPp, ?_, ?_⟩
  · rw [Ideal.liesOver_span_iff hR.ne_top (Nat.prime_iff_prime_int.mp hp), map_natCast,
      ← Ideal.span_singleton_le_iff_mem, ← he, hj]
    exact Ideal.mul_le_right.trans hJR
  · intro hpr
    rw [hpr, sup_eq_left.mpr hJR] at hcop
    exact hR.ne_top hcop

open InfinitePlace

def norm_prod_real [IsTotallyReal K] (x : 𝓞 K) :
    (Algebra.norm ℤ x : ℝ) =
      ∏ w : InfinitePlace K, embedding_of_isReal (IsTotallyReal.isReal w) x := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  have he : ((Algebra.norm ℤ x : ℝ) : ℂ) =
      algebraMap ℚ ℂ (Algebra.norm ℚ (x : K)) := id <| by
    rw [← Algebra.coe_norm_int, eq_ratCast]
    norm_cast
  rw [he, Algebra.norm_eq_prod_embeddings,
    ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x)
      (fun φ => φ x) (fun _ => rfl)]
  let e : (K →+* ℂ) ≃ InfinitePlace K :=
    ⟨InfinitePlace.mk, InfinitePlace.embedding,
      fun f => embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal f),
      mk_embedding⟩
  refine Fintype.prod_equiv e _ _ fun f => ?_
  rw [embedding_of_isReal_apply]
  exact congrArg (fun φ : K →+* ℂ => φ x) (e.left_inv f).symm

def unit_at_place (w : InfinitePlace K) (v : InfinitePlace K) (hv : v ≠ w) :
    ∃ u : (𝓞 K)ˣ, 1 < w (u : K) ∧ ∀ z : InfinitePlace K, z ≠ w → z (u : K) < 1 := by
  classical
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w
  refine ⟨u, ?_, fun z hz => (Real.log_neg_iff (NumberField.Units.pos_at_place u z)).mp (hu z hz)⟩
  by_contra! h
  have hh : ∀ z : InfinitePlace K, z ≠ w →
      (z.mult : ℝ) * Real.log (z (u : K)) < 0 := fun z hz =>
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr mult_pos) (hu z hz)
  have hh' : ∀ z : InfinitePlace K, (z.mult : ℝ) * Real.log (z (u : K)) ≤ 0 := id <| by
    intro z
    by_cases he : z = w
    · subst z
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (Real.log_nonpos (NumberField.Units.pos_at_place u w).le h)
    exact (hh z he).le
  have hs := NumberField.Units.sum_mult_mul_log u
  exact hs.not_lt (Finset.sum_neg' (fun z _ => hh' z) ⟨v, Finset.mem_univ _, hh v hv⟩)

def power_unit (w v : InfinitePlace K) (hv : v ≠ w) {m : ℤ} (hm : m ≠ 0) :
    ∃ t : 𝓞 K, IsUnit t ∧ (m : 𝓞 K) ∣ t - 1 ∧
      2 < w (t : K) ∧ ∀ z : InfinitePlace K, z ≠ w → z (t : K) < 1 := id <| by
  obtain ⟨u, hu, huv⟩ := unit_at_place K w v hv
  let I := span {(m : 𝓞 K)}
  have : Finite (𝓞 K ⧸ I) :=
    Ideal.finiteQuotientOfFreeOfNeBot I (by simpa [I] using hm)
  let k := Nat.card (𝓞 K ⧸ I)ˣ
  have hk : 0 < k := Nat.card_pos
  obtain ⟨a, ha⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 by norm_num)
    (one_lt_pow₀ hu hk.ne')
  refine ⟨(u : 𝓞 K) ^ (k * (a + 1)), u.isUnit.pow _, ?_, ?_, ?_⟩
  · have hpow : Ideal.Quotient.mk I (u : 𝓞 K) ^ k = 1 :=
      by
        let v : (𝓞 K ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom u
        have hv : v ^ k = 1 := pow_card_eq_one'
        have hv' := congrArg Units.val hv
        rw [Units.val_pow_eq_pow_val, Units.val_one] at hv'
        exact hv'
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, map_one, pow_mul]
    rw [hpow, one_pow]
  · rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, pow_mul]
    exact ha.2
  · intro z hz
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow]
    exact pow_lt_one₀ (NumberField.Units.pos_at_place u z).le (huv z hz)
      (Nat.mul_pos hk (Nat.succ_pos _)).ne'

def norm_negative [IsTotallyReal K] (w : InfinitePlace K) (t : 𝓞 K)
    (hw : 2 < w t) (ht : ∀ z : InfinitePlace K, z ≠ w → z t < 1) :
    Algebra.norm ℤ (2 - t ^ 2) < 0 := by
  classical
  rw [← Int.cast_lt (R := ℝ), Int.cast_zero, norm_prod_real,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  have he (z : InfinitePlace K) :
      embedding_of_isReal (IsTotallyReal.isReal z) (↑(2 - t ^ 2 : 𝓞 K) : K) =
      2 - (z t)^2 := id <| by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_ofNat, map_sub, map_pow, map_ofNat,
      ← norm_embedding_of_isReal (IsTotallyReal.isReal z), Real.norm_eq_abs, sq_abs]
  apply mul_neg_of_neg_of_pos
  · rw [he]
    nlinarith
  · apply Finset.prod_pos
    intro z hz
    rw [he]
    have h := ht z (Finset.mem_erase.mp hz).1
    have h' : 0 ≤ z (t : K) := by rw [← norm_embedding_eq]; exact norm_nonneg _
    nlinarith

def good_prime [IsTotallyReal K] (hK : 1 < Module.finrank ℚ K) : GoodPrime K := by
  classical
  have hc : 1 < Fintype.card (InfinitePlace K) := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero, ← IsTotallyReal.finrank]
    exact hK
  let w : InfinitePlace K := Classical.arbitrary _
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hc w
  let d : ℤ := 2 ^ Module.finrank ℚ K - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by decide : (1 : ℤ) < 2)
    (show Module.finrank ℚ K ≠ 0 by omega)).ne'
  let m : ℤ := 4 * discr K * d
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (discr_ne_zero K)) hd
  obtain ⟨t, ht, ht₁, htw, hts⟩ := power_unit K w v hv hm
  let x : 𝓞 K := 2 - t ^ 2
  have hx : Algebra.norm ℤ x < 0 := norm_negative K w t htw hts
  have hg : m ∣ Algebra.norm ℤ x - 1 := by
    have h₁ : (m : 𝓞 K) ∣ x - 1 := by
      rw [show x - 1 = (t - 1) * (-(t + 1)) by unfold x; ring]
      exact dvd_mul_of_dvd_left ht₁ _
    simpa only [map_one] using norm_congr K h₁
  have hm4 : (4 : ℤ) ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨p, hp, hp4, hdiv⟩ := prime_divisor_of_negative hx (hm4.trans hg)
  have hpnd : ¬ (p : ℤ) ∣ m := fun h =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_of_dvd_one ((dvd_sub_right hdiv).mp (h.trans hg)))
  have hdisc : ¬ (p : ℤ) ∣ discr K := fun h =>
    hpnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  apply good_of_norm K p hp hp4 hdisc x hdiv
  intro hcontra
  have hcong : ((p : ℤ) : 𝓞 K) ∣ (2 : 𝓞 K) - t ^ 2 := by
    simpa only [Int.cast_natCast] using hcontra
  have hv := norm_congr K hcong
  have hu : Algebra.norm ℤ (t ^ 2) = 1 := by
    rw [map_pow]
    exact sq_eq_one_iff.mpr (Int.isUnit_iff.mp (ht.map (Algebra.norm ℤ)))
  have h₂ : Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℚ K := id <| by
    simpa only [RingOfIntegers.rank, Nat.cast_ofNat] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  rw [h₂, hu] at hv
  exact hpnd (dvd_mul_of_dvd_right hv _)

def totally_real [IsTotallyReal K] (hK : 1 < Module.finrank ℚ K) : Witness K :=
  of_good_prime K (good_prime K hK)

end Stick

open OMA.S_mo_278866 NumberField Ideal Filter Topology
open scoped nonZeroDivisors
noncomputable section
namespace Stick

universe u v
variable (F : Type u) [Field F] [NumberField F]
variable (S : Finset (Ideal (𝓞 F)))

def Clear (I : Ideal (𝓞 F)) : Prop := I ≠ 0 ∧ ∀ P ∈ S, ¬ P ∣ I

def pool (t : ℝ) : Set (Ideal (𝓞 F)) := {I | Clear F S I ∧ (absNorm I : ℝ) ≤ t}

def poolFinite (t : ℝ) : (pool F S t).Finite := id <| by
  refine (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).subset ?_
  intro I h
  exact Nat.le_floor h.2

def pos_norm {I : Ideal (𝓞 F)} (h : I ≠ 0) : 0 < (absNorm I : ℝ) := id <| by
  have : 0 < absNorm I := Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.mp h)
  positivity

def clear_density (hS : ∀ P ∈ S, Prime P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ => ((pool F S t).ncard : ℝ) / t) atTop (𝓝 c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_, ?_, (NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).congr ?_⟩
    · have hu := Units.regulator_pos F
      have hn := Units.torsionOrder_ne_zero F
      have hd := discr_ne_zero F
      have hc := classNumber_pos F
      positivity
    intro t
    congr 2
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact
      { toFun := fun I => ⟨I.1.1, ⟨nonZeroDivisors.ne_zero I.1.2, by simp⟩, I.2⟩
        invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.mpr I.2.1.1⟩, I.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  | @insert P S hP ih =>
    have hp := hS P (Finset.mem_insert_self _ _)
    have hs : ∀ Q ∈ S, Prime Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨c, hc, ht⟩ := ih hs
    have hn : 0 < (absNorm P : ℝ) := pos_norm F hp.ne_zero
    have hn1 : 1 < (absNorm P : ℝ) := by
      have h0 : absNorm P ≠ 0 := mt absNorm_eq_zero_iff.mp hp.ne_zero
      have h1 : absNorm P ≠ 1 := fun h => hp.not_isUnit (Ideal.isUnit_iff.mpr
        (absNorm_eq_one_iff.mp h))
      exact_mod_cast (show 1 < absNorm P by omega)
    have hm : ∀ I, Clear F S (P * I) ↔ Clear F S I := by
      intro I
      rw [Clear, Clear, mul_ne_zero_iff, and_iff_right hp.ne_zero]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro Q
      apply forall_congr'
      intro hQ
      have hnq : ¬ Q ∣ P := by
        intro h
        have he : Q = P := le_antisymm (Ideal.dvd_iff_le.mp
          (((hs Q hQ).dvd_prime_iff_associated hp).mp h).symm.dvd) (Ideal.dvd_iff_le.mp h)
        exact hP (he ▸ hQ)
      rw [(hs Q hQ).dvd_mul, or_iff_right hnq]
    have count (t : ℝ) :
        (pool F S t).ncard =
          (pool F (insert P S) t).ncard + (pool F S (t / absNorm P)).ncard := by
      have he : pool F S t = pool F (insert P S) t ∪
          (P * ·) '' pool F S (t / absNorm P) := by
        ext I
        constructor
        · intro hI
          by_cases h : P ∣ I
          · obtain ⟨J, rfl⟩ := h
            refine Or.inr ⟨J, ⟨(hm J).mp hI.1, (le_div_iff₀ hn).mpr ?_⟩, rfl⟩
            simpa only [map_mul, Nat.cast_mul, mul_comm] using hI.2
          · exact Or.inl ⟨⟨hI.1.1, by simpa using And.intro h hI.1.2⟩, hI.2⟩
        · rintro (hI | ⟨J, hJ, rfl⟩)
          · exact ⟨⟨hI.1.1, fun Q hQ => hI.1.2 Q (Finset.mem_insert_of_mem hQ)⟩, hI.2⟩
          · refine ⟨(hm J).mpr hJ.1, ?_⟩
            rw [map_mul, Nat.cast_mul, mul_comm]
            exact (le_div_iff₀ hn).mp hJ.2
      have hd : Disjoint (pool F (insert P S) t)
          ((P * ·) '' pool F S (t / absNorm P)) := id <| by
        rw [Set.disjoint_left]
        rintro _ h ⟨J, _, rfl⟩
        exact h.1.2 _ (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
      rw [he, Set.ncard_union_eq hd (poolFinite _ _ _) ((poolFinite _ _ _).image _),
        Set.ncard_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]
    refine ⟨c - c / absNorm P, sub_pos.mpr (div_lt_self hc hn1), ?_⟩
    have hcomp := ht.comp (tendsto_id.atTop_div_const hn)
    apply (ht.sub (hcomp.div_const (absNorm P : ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    simp only [Function.comp_apply, id_eq, count t, Nat.cast_add]
    field_simp
    ring

def large_sum (hS : ∀ P ∈ S, Prime P) (x : ℝ) :
    ∃ T : Finset (Ideal (𝓞 F)), (∀ I ∈ T, Clear F S I) ∧
      x < ∑ I ∈ T, (1 : ℝ) / absNorm I := by
  classical
  obtain ⟨c, hc, ht⟩ := clear_density F S hS
  have aux (n : ℕ) :
      ∃ T : Finset (Ideal (𝓞 F)), (∀ I ∈ T, Clear F S I) ∧
        (n : ℝ) * (c / 2) ≤ ∑ I ∈ T, (1 : ℝ) / absNorm I := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨T, hT, hsum⟩ := ih
      have hlim := ht.sub (tendsto_id.const_div_atTop (T.card : ℝ))
      obtain ⟨t, ht0, ht1⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (hlim.eventually_const_lt (show c / 2 < c - 0 by linarith))).exists
      let U := ((poolFinite F S t).sdiff (t := (T : Set (Ideal (𝓞 F))))).toFinset
      have hu : ∀ I, I ∈ U ↔ I ∈ pool F S t ∧ I ∉ T := by simp [U]
      have hd : Disjoint T U := Finset.disjoint_left.mpr fun I hi hj => ((hu I).mp hj).2 hi
      refine ⟨T ∪ U, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_union.mp hI with hi | hi
        · exact hT I hi
        · exact ((hu I).mp hi).1.1
      rw [Finset.sum_union hd, Nat.cast_succ, add_mul, one_mul]
      refine add_le_add hsum ?_
      calc
        _ ≤ (U.card : ℝ) / t := by
          have hcard : (pool F S t).ncard ≤ U.card + T.card := by
            rw [← Finset.card_union_of_disjoint hd.symm, ← Set.ncard_coe_finset]
            refine Set.ncard_le_ncard ?_
            intro I hI
            by_cases hi : I ∈ T
            · exact Finset.mem_union.mpr (.inr hi)
            · exact Finset.mem_union.mpr (.inl ((hu I).mpr ⟨hI, hi⟩))
          have hca : ((pool F S t).ncard : ℝ) ≤ (U.card : ℝ) + T.card := by exact_mod_cast hcard
          have hdiv := div_le_div_of_nonneg_right hca ht0.le
          rw [add_div] at hdiv
          dsimp only [id_eq] at ht1
          linarith
        _ = ∑ _I ∈ U, (1 : ℝ) / t := by simp [div_eq_mul_inv]
        _ ≤ _ := id <| by
          refine Finset.sum_le_sum fun I hi => ?_
          exact one_div_le_one_div_of_le (pos_norm F ((hu I).mp hi).1.1.1) ((hu I).mp hi).1.2
  obtain ⟨n, hn⟩ := exists_nat_gt (x / (c / 2))
  obtain ⟨T, hT, hs⟩ := aux n
  exact ⟨T, hT, lt_of_lt_of_le ((div_lt_iff₀ (by positivity : 0 < c / 2)).mp hn) hs⟩

variable (E : Type v) [Field E] [NumberField E]

def no_pair_injection (hS : ∀ P ∈ S, Prime P)
    (f : Ideal (𝓞 F) → Ideal (𝓞 F) → Ideal (𝓞 E))
    (hn : ∀ I J, Clear F S I → Clear F S J →
      absNorm (f I J) = absNorm I * absNorm J)
    (hin : ∀ I J I' J', Clear F S I → Clear F S J → Clear F S I' → Clear F S J' →
      f I J = f I' J' → I = I' ∧ J = J') : False := by
  classical
  obtain ⟨c, hc, ht⟩ := clear_density F S hS
  obtain ⟨d, _, hu⟩ := clear_density E ∅ (by simp)
  obtain ⟨T, hT, hs⟩ := large_sum F S hS (d / c)
  have hb (t : ℝ) : ∑ J ∈ T, (pool F S (t / absNorm J)).ncard ≤ (pool E ∅ t).ncard := by
    let M (J : T) := (fun I => f I J.1) '' pool F S (t / absNorm J.1)
    have hsub : (⋃ J, M J) ⊆ pool E ∅ t := by
      intro A hA
      obtain ⟨J, I, hI, rfl⟩ := Set.mem_iUnion.mp hA
      have hJ := hT J J.2
      have hp := pos_norm F hJ.1
      have hn' := hn I J hI.1 hJ
      refine ⟨⟨?_, by simp⟩, ?_⟩
      · intro he
        have hpos := mul_pos (pos_norm F hI.1.1) hp
        change f I J.val = 0 at he
        rw [he, show (0 : Ideal (𝓞 E)) = ⊥ from rfl, Ideal.absNorm_bot] at hn'
        exact hpos.ne (by exact_mod_cast hn')
      · rw [hn', Nat.cast_mul]
        exact (le_div_iff₀ hp).mp hI.2
    have hdisj : Pairwise (Function.onFun Disjoint M) := by
      intro J J' hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨I, hI, he⟩ ⟨I', hI', he'⟩
      exact hne (Subtype.ext (hin I J I' J' hI.1 (hT J J.2) hI'.1 (hT J' J'.2)
        (he.trans he'.symm)).2)
    have hcard (J : T) : (M J).ncard = (pool F S (t / absNorm J.1)).ncard := by
      apply Set.InjOn.ncard_image
      intro I hI I' hI' he
      exact (hin I J I' J hI.1 (hT J J.2) hI'.1 (hT J J.2) he).1
    have hle := Set.ncard_le_ncard hsub (poolFinite _ _ _)
    have hfin : ∀ J, (M J).Finite := fun _ => (poolFinite _ _ _).image _
    rw [Set.ncard_iUnion_of_finite hfin hdisj,
      finsum_eq_sum_of_fintype] at hle
    simp_rw [hcard] at hle
    rw [← Finset.sum_attach T (fun J => (pool F S (t / absNorm J)).ncard)]
    exact hle
  have hl : Tendsto
      (fun t : ℝ => ∑ J ∈ T, ((pool F S (t / absNorm J)).ncard : ℝ) / t) atTop
      (𝓝 (∑ J ∈ T, c * (1 / (absNorm J : ℝ)))) := id <| by
    apply tendsto_finsetSum
    intro J hJ
    have hpos := pos_norm F (hT J hJ).1
    have hv := (ht.comp (tendsto_id.atTop_div_const hpos)).div_const (absNorm J : ℝ)
    rw [mul_one_div]
    apply hv.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    simp only [Function.comp_apply, id_eq]
    field_simp
  have hle := le_of_tendsto_of_tendsto hl hu (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ ht0.le
    exact_mod_cast hb t)
  rw [← Finset.mul_sum] at hle
  exact (not_lt_of_ge hle) ((div_lt_iff₀' hc).mp hs)

variable [Algebra F E]

def not_almost_all_split (hS : ∀ P ∈ S, Prime P)
    (hsplit : ∀ P, Prime P → P ∉ S →
      ∃ Q R : Ideal (𝓞 E), Prime Q ∧ Prime R ∧ Q ≠ R ∧ relNorm (𝓞 F) Q = P ∧
        relNorm (𝓞 F) R = P) : False := by
  classical
  let N := relNorm (𝓞 F) (S := 𝓞 E)
  have hchoose (P : Ideal (𝓞 F)) :
      ∃ g : Bool → Ideal (𝓞 E), Prime P → P ∉ S →
        (g true ≠ g false ∧ ∀ b, Prime (g b) ∧ N (g b) = P) := by
    by_cases h : Prime P ∧ P ∉ S
    · obtain ⟨Q, R, hQ, hR, hne, hnQ, hnR⟩ := hsplit P h.1 h.2
      refine ⟨fun b => if b then Q else R, fun _ _ => ⟨hne, ?_⟩⟩
      rintro (_|_)
      · exact ⟨hR, hnR⟩
      · exact ⟨hQ, hnQ⟩
    · exact ⟨fun _ => 0, fun hp hn => (h ⟨hp, hn⟩).elim⟩
  choose g hg using hchoose
  have lift (b : Bool) (I : Ideal (𝓞 F)) :
      ∃ J : Ideal (𝓞 E), Clear F S I → N J = I ∧
        ∀ Q, Prime Q → Q ∣ J → Prime (N Q) ∧ N Q ∉ S ∧ g (N Q) b = Q := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact ⟨0, fun h => (h.1 rfl).elim⟩
    | h₂ I hi =>
      have he : I = 1 := by simpa using (Ideal.isUnit_iff.mp hi)
      exact ⟨1, fun _ => ⟨(map_one N).trans he.symm,
        fun Q hQ h => (hQ.not_isUnit (isUnit_of_dvd_one h)).elim⟩⟩
    | h₃ I P hI hP ih =>
      obtain ⟨J, hJ⟩ := ih
      refine ⟨g P b * J, fun h => ?_⟩
      have hps : P ∉ S := fun h' => h.2 P h' (dvd_mul_right _ _)
      obtain ⟨hpg, hng⟩ := (hg P hP hps).2 b
      obtain ⟨hj, hfac⟩ := hJ ⟨hI, fun Q hQ hQI => h.2 Q hQ (dvd_mul_of_dvd_right hQI P)⟩
      refine ⟨by rw [map_mul, hng, hj], ?_⟩
      intro Q hQ hq
      rcases hQ.dvd_or_dvd hq with h | h
      · have he : Q = g P b := le_antisymm (Ideal.dvd_iff_le.mp
          ((hQ.dvd_prime_iff_associated hpg).mp h).symm.dvd) (Ideal.dvd_iff_le.mp h)
        rw [he, hng]
        exact ⟨hP, hps, rfl⟩
      exact hfac Q hQ h
  choose l hl using lift
  have hcop (I J : Ideal (𝓞 F)) (hI : Clear F S I) (hJ : Clear F S J) :
      IsRelPrime (l true I) (l false J) := by
    apply IsCoprime.isRelPrime
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    have hp := Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q) hQ.isPrime
    obtain ⟨hp', hs, he⟩ := (hl true I hI).2 Q hp
      (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))
    obtain ⟨_, _, he'⟩ := (hl false J hJ).2 Q hp
      (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))
    exact (hg _ hp' hs).1 (he.trans he'.symm)
  apply no_pair_injection F S E hS (fun I J => l true I * l false J)
  · intro I J hI hJ
    rw [← absNorm_relNorm (𝓞 F), map_mul, (hl true I hI).1, (hl false J hJ).1, map_mul]
  · intro I J I' J' hI hJ hI' hJ' he
    have hi : l true I = l true I' := le_antisymm
      (Ideal.dvd_iff_le.mp ((hcop I' J hI' hJ).dvd_of_dvd_mul_right
        (he.symm ▸ dvd_mul_right _ _)))
      (Ideal.dvd_iff_le.mp ((hcop I J' hI hJ').dvd_of_dvd_mul_right
        (he ▸ dvd_mul_right _ _)))
    have hnz : l true I ≠ 0 := id <| by
      intro ha
      exact hI.1 (by rw [← (hl true I hI).1, ha]; exact Ideal.relNorm_bot _)
    rw [← hi] at he
    have hj := mul_left_cancel₀ hnz he
    exact ⟨(hl true I hI).1.symm.trans ((congrArg N hi).trans (hl true I' hI').1),
      (hl false J hJ).1.symm.trans ((congrArg N hj).trans (hl false J' hJ').1)⟩

end Stick

open OMA.S_mo_278866 NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v
variable (F : Type u) [Field F] [NumberField F]
variable (E : Type v) [Field E] [NumberField E] [Algebra F E]

omit [NumberField E] in
def frob_norm (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.LiesOver P] :
    Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = absNorm P := id <| by
  rw [← Ideal.LiesOver.over (P := Q) (p := P)]
  rfl

variable [IsGalois F E]

def frob_dvd (P : Ideal (𝓞 F)) [P.IsMaximal]
    (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P]
    (σ : Gal(E/F)) (hσ : IsArithFrobAt (𝓞 F) σ Q)
    {m : ℕ} (hm : σ ^ m = 1) : Q.inertiaDeg (𝓞 F) ∣ m := by
  classical
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  let := Fintype.ofFinite (𝓞 F ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal P, ← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha (n : ℕ) :
      (FiniteField.frobeniusAlgHom (𝓞 F ⧸ P) (𝓞 E ⧸ Q) ^ n)
      (Ideal.Quotient.mk Q a) = Ideal.Quotient.mk Q ((σ ^ n) • a) := id <| by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx := hσ.mk_apply ((σ ^ n) • a)
      rw [frob_norm F E P Q, show absNorm P = Fintype.card (𝓞 F ⧸ P) from (Nat.card_eq_fintype_card (α := (𝓞 F ⧸ P)))] at hx
      rw [pow_succ', AlgHom.mul_apply, ih, pow_succ', mul_smul]
      exact hx.symm
  rw [ha, hm, one_smul]
  rfl


def trivial_frob_splits (hdeg : Module.finrank F E = 2)
    (P : Ideal (𝓞 F)) [P.IsMaximal] (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P]
    (he : Q.ramificationIdx ℤ = 1) (hσ : IsArithFrobAt (𝓞 F) (1 : Gal(E/F)) Q) :
    ∃ Q R : Ideal (𝓞 E), Prime Q ∧ Prime R ∧ Q ≠ R ∧ relNorm (𝓞 F) Q = P ∧
      relNorm (𝓞 F) R = P := by
  have hgal : IsGaloisGroup (Gal(E/F)) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ F E
  have hd := Nat.eq_one_of_dvd_one (frob_dvd F E P Q 1 hσ (one_pow 1))
  rw [Ideal.ramificationIdx_tower P Q] at he
  have her := Nat.eq_one_of_dvd_one (show Q.ramificationIdx (𝓞 F) ∣ 1 by rw [← he]; exact dvd_mul_left _ _)
  have hi := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 E) (Gal(E/F))
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P Q (Gal(E/F)),
    Ideal.inertiaDegIn_eq_inertiaDeg P Q (Gal(E/F)), hd, her, one_mul, mul_one,
    IsGalois.card_aut_eq_finrank, hdeg] at hi
  have hex : ∃ R ∈ P.primesOver (𝓞 E), Q ≠ R := by
    by_contra! h
    have hsub : P.primesOver (𝓞 E) ⊆ {Q} := fun R hr => (h R hr).symm
    have hle := Set.ncard_le_ncard hsub
    rw [hi, Set.ncard_singleton] at hle
    omega
  obtain ⟨R, ⟨hR, hRP⟩, hne⟩ := hex
  have hRm : R.IsMaximal := .of_liesOver_isMaximal R P
  have hdr : R.inertiaDeg (𝓞 F) = 1 := id <| by
    rwa [← Ideal.inertiaDegIn_eq_inertiaDeg P R (Gal(E/F)),
      Ideal.inertiaDegIn_eq_inertiaDeg P Q (Gal(E/F))]
  exact ⟨Q, R, Ideal.prime_of_isPrime (IsMaximal.ne_bot_of_isIntegral_int Q) inferInstance,
    Ideal.prime_of_isPrime (IsMaximal.ne_bot_of_isIntegral_int R) hR, hne,
    by rw [Ideal.relNorm_eq_pow_of_isMaximal Q P, hd, pow_one],
    by rw [Ideal.relNorm_eq_pow_of_isMaximal R P, hdr, pow_one]⟩

open UniqueFactorizationMonoid

def nontrivial_frob (hdeg : Module.finrank F E = 2) (D : ℤ) (hD : D ≠ 0) :
    ∃ (p : ℕ) (_ : p.Prime) (_ : ¬ (p : ℤ) ∣ D)
      (P : Ideal (𝓞 F)) (_ : P.IsMaximal) (_ : P.LiesOver (span {(p : ℤ)}))
      (Q : Ideal (𝓞 E)) (_ : Q.IsMaximal) (_ : Q.LiesOver P) (σ : Gal(E/F)),
        σ ≠ 1 ∧ IsArithFrobAt (𝓞 F) σ Q := by
  classical
  by_contra! h
  let d := D * discr E
  let I := span {(d : 𝓞 F)}
  have hne : I ≠ ⊥ := by simpa [I, d] using And.intro hD (discr_ne_zero E)
  let S := (normalizedFactors I).toFinset
  have hS : ∀ P ∈ S, Prime P := by
    intro P hP
    exact prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  apply not_almost_all_split F S E hS
  intro P hp hps
  have hP := Ring.DimensionLEOne.maximalOfPrime hp.ne_zero (Ideal.isPrime_of_prime hp)
  obtain ⟨p, n, _, hpP, hpp, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpP' : P.LiesOver (span {(p : ℤ)}) := (Ideal.liesOver_span_iff hP.ne_top
    (Nat.prime_iff_prime_int.mp hpp)).mpr (by simpa using hpP)
  have hd : ¬ (p : ℤ) ∣ d := by
    intro hpd
    apply hps
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hne]
    refine ⟨hP.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
    rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver P] at hpd
    exact hpd
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P (S := 𝓞 E)
  have hQp : Q.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
  have hgal : IsGaloisGroup (Gal(E/F)) (𝓞 F) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ F E
  have he : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_eq_one_iff]
    exact (not_dvd_discr_iff_forall_liesOver E (𝓞 E)
      (Nat.prime_iff_prime_int.mp hpp)).mp (fun hd' => hd (dvd_mul_of_dvd_right hd' D)) Q hQ hQp
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) (Gal(E/F)) Q
  have hσ1 : σ = 1 := id <| by
    by_contra hn
    exact h p hpp (fun h' => hd (dvd_mul_of_dvd_left h' _)) P hP hpP' Q hQ hQP σ hn hσ
  subst σ
  exact trivial_frob_splits F E hdeg P Q he hσ

end Stick

open OMA.S_mo_278866 NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v
variable (K : Type u) [Field K] [NumberField K] (p : ℕ) [NeZero p]

def odd_inertia_aux (_hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (Q : Ideal (𝓞 (CyclotomicField p K))) [Q.IsMaximal] [Q.LiesOver P]
    (hneq : (p : 𝓞 K) ∉ P) (m : ℕ) (hmod : (absNorm P) ^ m ≡ 1 [MOD p]) :
    Q.inertiaDeg (𝓞 K) ∣ m := by
  have hgal := IsCyclotomicExtension.isGalois {p} K (CyclotomicField p K)
  have hgalInt : IsGaloisGroup (CyclotomicAut K p) (𝓞 K) (𝓞 (CyclotomicField p K)) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K (CyclotomicField p K)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (CyclotomicAut K p) Q
  apply frob_dvd K _ P Q σ hσ
  have hz := (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)).toInteger_isPrimitiveRoot
  have hq : (p : 𝓞 (CyclotomicField p K)) ∉ Q := by
    rwa [Ideal.mem_of_liesOver Q P, map_natCast] at hneq
  have he : σ • zetaInt K p = zetaInt K p ^ absNorm P := by
    have ha := hσ.apply_of_pow_eq_one hz.pow_eq_one hq
    rw [frob_norm K _ P Q] at ha
    exact ha
  have he' (n : ℕ) : σ ^ n • zetaInt K p = zetaInt K p ^ ((absNorm P) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, smul_pow', he, ← pow_mul, pow_succ']
  have hfix : σ ^ m • zetaInt K p = zetaInt K p := id <| by
    rw [he', pow_eq_pow_of_modEq hmod hz.pow_eq_one, pow_one]
  apply IsPrimitiveRoot.autToPow_injective K (IsCyclotomicExtension.zeta_spec p K _)
  apply Units.ext
  apply ZMod.val_injective
  have ht := IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)
  apply ht.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [ht.autToPow_spec K, ht.autToPow_spec K]
  exact congrArg (fun a : 𝓞 (CyclotomicField p K) => (a : CyclotomicField p K)) hfix

def norm_congr_square (hp : p.Prime) (hp4 : p % 4 = 3) (hd : ¬ (p : ℤ) ∣ discr K)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})]
    (a : 𝓞 (CyclotomicField p K)) :
    IsSquare (Ideal.Quotient.mk P (Algebra.intNorm (𝓞 K) (𝓞 (CyclotomicField p K)) a)) := by
  classical
  let L := CyclotomicField p K
  have hgal := IsCyclotomicExtension.isGalois {p} K L
  have hgalInt : IsGaloisGroup (CyclotomicAut K p) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P (S := 𝓞 L)
  obtain ⟨hdeg, _, hi⟩ := full_inertia K p hp hd P Q
  have ht : IsArithFrobAt (𝓞 K) (1 : CyclotomicAut K p) Q := by
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (CyclotomicAut K p) Q
    intro x
    have hx : σ • x - x ∈ Q := by
      have hs : σ ∈ Q.inertia (CyclotomicAut K p) := by rw [hi]; trivial
      exact hs x
    change x - x ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q
    convert Q.sub_mem (hσ x) hx using 1
    change x - _ = (σ • x - _) - (σ • x - x)
    abel
  have hf := Nat.eq_one_of_dvd_one (frob_dvd K L P Q 1 ht (one_pow 1))
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  rw [Ideal.inertiaDeg_eq_of_isMaximal P] at hf
  have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf
  apply (show ∀ t : 𝓞 K ⧸ P, IsSquare (algebraMap (𝓞 K ⧸ P) (𝓞 L ⧸ Q) t) → IsSquare t by
    rintro t ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := hbij.2 b
    exact ⟨c, hbij.1 (hb.trans (map_mul _ _ _).symm)⟩)
  have he : algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) a) =
      ∏ σ : CyclotomicAut K p, RingOfIntegers.mapRingEquiv σ.toRingEquiv a := id <| by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms, map_prod]
    rfl
  change IsSquare (Ideal.Quotient.mk Q (algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) a)))
  rw [he, map_prod]
  simp only [map_of_inertia K p Q hi, Finset.prod_const, Finset.card_univ, aut_card]
  exact (show Even (Module.finrank K L) by
    rw [Nat.even_iff]
    change Module.finrank K L + 1 = p at hdeg
    omega).isSquare_pow _

def norm_of_theta (hp : p.Prime) (hp4 : p % 4 = 3)
    (hdeg : Module.finrank K (CyclotomicField p K) + 1 = p)
    (hall : ∀ j ∈ stickelbergerIdeal K p, ∀ I, actOnIdealClass K p j I = 1)
    (y : 𝓞 K) (hy : (span {y}).IsMaximal) (hpq : (p : 𝓞 K) ∉ span {y})
    (hm : ∃ m : ℕ, Odd m ∧ (absNorm (span {y})) ^ m ≡ 1 [MOD p]) :
    ∃ (a : 𝓞 (CyclotomicField p K)) (u : (𝓞 K)ˣ) (n : ℕ), Odd n ∧
      Algebra.intNorm (𝓞 K) (𝓞 (CyclotomicField p K)) a * u.val = y ^ n := by
  let L := CyclotomicField p K
  have hgal := IsCyclotomicExtension.isGalois {p} K L
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (span {y}) (S := 𝓞 L)
  obtain ⟨m, hm, hmod⟩ := hm
  have hodd : Odd (Q.inertiaDeg (𝓞 K)) :=
    hm.of_dvd_nat (odd_inertia_aux K p hp (span {y}) Q hpq m hmod)
  let I : (Ideal (𝓞 L))⁰ := ⟨Q,
    mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q)⟩
  let G (σ : CyclotomicAut K p) : (Ideal (𝓞 L))⁰ :=
    ⟨Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) Q,
      mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
        nonZeroDivisors.ne_zero I.2 ((Ideal.map_eq_bot_iff_of_injective
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).mp h))⟩
  let J := ∏ σ, G σ ^ weight K p σ
  have he : ClassGroup.mk0 J = 1 := by
    rw [show J = _ from rfl, map_prod]
    simp only [map_pow]
    exact (act_integralTheta K p I).symm.trans (hall _ (integralTheta_mem K p) I)
  have hj := (ClassGroup.mk0_eq_one_iff J.2).mp he
  obtain ⟨a, ha : J.val = span {a}⟩ := hj.principal
  have hn (σ : CyclotomicAut K p) : relNorm (𝓞 K) (G σ).val = span {y} ^ Q.inertiaDeg (𝓞 K) :=
    (Ideal.relNorm_map_algEquiv (R := 𝓞 K) (RingOfIntegers.mapAlgEquiv (k := K) σ) Q).trans
      (Ideal.relNorm_eq_pow_of_isMaximal Q (span {y}))
  have hass : Associated (Algebra.intNorm (𝓞 K) (𝓞 L) a)
      (y ^ (Q.inertiaDeg (𝓞 K) * ∑ σ, weight K p σ)) := id <| by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← Ideal.relNorm_singleton, ← ha, ← Ideal.span_singleton_pow, pow_mul]
    dsimp only [J]
    rw [Submonoid.coe_finsetProd, map_prod]
    change (∏ σ, relNorm (𝓞 K) ((G σ).val ^ weight K p σ)) = _
    simp only [map_pow, hn, Finset.prod_pow_eq_pow_sum]
  obtain ⟨u, hu⟩ := hass
  exact ⟨a, u, _, hodd.mul (odd_sum K p hp hp4 hdeg), hu⟩

def square_of_odd_power {R : Type*} [Field R] {x : R} {n : ℕ}
    (hn : Odd n) (hs : IsSquare (x ^ n)) : IsSquare x := id <| by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, by simp⟩
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨z, hz⟩ := hs
  use z / x ^ m
  rw [div_mul_div_comm, ← hz, pow_succ, two_mul, pow_add]
  field_simp

def of_square_obstruction (hp : p.Prime) (hp4 : p % 4 = 3)
    (hd : ¬ (p : ℤ) ∣ discr K)
    (y : 𝓞 K) (hy : (span {y}).IsMaximal) (hpq : (p : 𝓞 K) ∉ span {y})
    (hm : ∃ m : ℕ, Odd m ∧ (absNorm (span {y})) ^ m ≡ 1 [MOD p])
    {R : Type v} [Field R] (f : 𝓞 K →+* R) (hfp : (p : R) = 0)
    (hfu : ∀ u : (𝓞 K)ˣ, IsSquare (f u.val)) (hfy : ¬ IsSquare (f y)) :
    Witness K := id <| by
  let P := RingHom.ker f
  have hpP : (p : 𝓞 K) ∈ P := by simpa [P, RingHom.mem_ker] using hfp
  have hP : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (fun h => (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0)
      ((Ideal.mem_bot.mp (h ▸ hpP)))) (RingHom.ker_isPrime f)
  have hPp : P.LiesOver (span {(p : ℤ)}) := (Ideal.liesOver_span_iff hP.ne_top
    (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hpP)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
    (S := 𝓞 (CyclotomicField p K))
  have hdeg := (full_inertia K p hp hd P Q).1
  refine ⟨p, hp, hdeg, ?_⟩
  intro hall
  obtain ⟨a, u, n, hn, he⟩ := norm_of_theta K p hp hp4 hdeg hall y hy hpq hm
  apply hfy
  apply square_of_odd_power hn
  rw [← map_pow, ← he, map_mul]
  exact (IsSquare.map (Ideal.Quotient.lift P f (fun _ h => h))
    (norm_congr_square K p hp hp4 hd P a)).mul (hfu u)

end Stick

open OMA.S_mo_278866 NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v w

def nonsquare_frob {k : Type*} [Field k] (N m : ℕ) (hm : Odd m)
    (hN : N = 2 * m + 1) (hf : ∀ z : k, (z ^ N) ^ N = z) (h2 : (-1 : k) ≠ 1)
    (x w : k) (hx : x ≠ 0) (hw : w ^ N = w) (he : x * x ^ N = -(w ^ 2)) :
    ¬ IsSquare x := by
  rintro ⟨z, rfl⟩
  have hz := left_ne_zero_of_mul hx
  have hw0 : w ≠ 0 := by
    intro h
    have := mul_ne_zero hx (pow_ne_zero N hx)
    exact this (by simpa [h] using he)
  let r := z * z ^ N / w
  have hr : r ^ N = r := by
    simp only [r, div_pow, mul_pow, hf, hw, mul_comm]
  have hr0 : r ≠ 0 := div_ne_zero (mul_ne_zero hz (pow_ne_zero N hz)) hw0
  have hr2 : r ^ 2 = -1 := by
    rw [show r = _ from rfl, div_pow, div_eq_iff (pow_ne_zero _ hw0), mul_pow, neg_one_mul]
    rw [mul_pow] at he
    calc
      _ = z * z * (z ^ N * z ^ N) := by ring
      _ = _ := he
  have hfix : -1 * r = (1 : k) * r := id <| by
    rw [hN, pow_succ, pow_mul, hr2, hm.neg_one_pow] at hr
    simpa using hr
  exact h2 (mul_right_cancel₀ hr0 hfix)

def lift_square (K : Type u) [Field K] (a : 𝓞 K) (ha : IsSquare (a : K)) :
    IsSquare a := id <| by
  obtain ⟨b, hb⟩ := ha
  have hi : IsIntegral ℤ b := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [pow_two, ← hb]; exact a.2)
  exact ⟨⟨b, hi⟩, RingOfIntegers.ext hb⟩

def flipped_mod_four {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (i : R) (hi : i ^ 2 = -1) (p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : i ^ (p ^ n) = -i) :
    p % 4 = 3 ∧ p ^ n % 4 = 3 := by
  have he : i ≠ -i := by
    intro h
    have h0 : i = 0 := by
      have ht : 2 * i = 0 := by linear_combination h
      exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
    rw [h0] at hi
    norm_num at hi
  have hn : i ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi]; norm_num
  have hn1 : p ^ n % 4 ≠ 1 := by
    intro h
    exact he (by rw [← hf, pow_eq_pow_of_modEq (show p ^ n ≡ 1 [MOD 4] from h) hn, pow_one])
  have hpo := hp.odd_of_ne_two hp2
  have hnodd := Nat.odd_iff.mp (hpo.pow (n := n))
  have hpodd := Nat.odd_iff.mp hpo
  have hp1 : p % 4 ≠ 1 := id <| by
    intro h
    have hh : p ^ n ≡ 1 ^ n [MOD 4] := Nat.ModEq.pow n (show p ≡ 1 [MOD 4] from h)
    rw [one_pow] at hh
    exact hn1 hh
  omega

def witness_of_auxiliary (K : Type u) [Field K] [NumberField K]
    (F : Type v) [Field F] [NumberField F]
    (E : Type w) [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (hdeg : Module.finrank F E = 2)
    (k : K →+* E) (q : ℕ) (hq : q.Prime)
    (y : 𝓞 K) (hyv : (span {y}).IsMaximal)
    (hyq : (span {y}).LiesOver (span {(q : ℤ)}))
    (i t w : E) (hi : i ^ 2 = -1) (ht : t ^ 2 = q)
    (hact : ∀ σ : Gal(E/F), σ ≠ 1 →
      σ i = -i ∧ σ t = t ∧ σ w = w ∧ k y * σ (k y) = -(w ^ 2))
    (hu : ∀ u : (𝓞 K)ˣ, IsSquare (k u.val)) : Witness K := by
  classical
  have hD : (4 : ℤ) * q * discr K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (Int.ofNat_ne_zero.mpr hq.ne_zero)) (discr_ne_zero K)
  obtain ⟨p, hp, hd, P, hP, hpP, Q, hQ, hQP, σ, hσ, hf⟩ := nontrivial_frob F E hdeg _ hD
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp4 : ¬ (p : ℤ) ∣ 4 := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hdK : ¬ (p : ℤ) ∣ discr K := fun h => hd (dvd_mul_of_dvd_right h _)
  have hQp : Q.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
  obtain ⟨hσi, hσt, hσw, hσy⟩ := hact σ hσ
  let N := absNorm P
  let I : 𝓞 E := ⟨i, IsIntegral.of_pow (n := 2) (by decide) (by rw [hi]; exact isIntegral_one.neg)⟩
  have hi2 : I ^ 2 = -1 := RingOfIntegers.ext hi
  have hi4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hi2]; norm_num
  have h4Q : ((4 : ℕ) : 𝓞 E) ∉ Q := by
    rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver Q, map_ofNat] at hp4
    simpa using hp4
  have hiN : I ^ N = -I := by
    have ha := hf.apply_of_pow_eq_one hi4 h4Q
    rw [frob_norm F E P Q] at ha
    exact ha.symm.trans (RingOfIntegers.ext hσi)
  have hN := Ideal.pow_inertiaDeg p P
  have hp2 : p ≠ 2 := by
    intro h
    exact hp4 (by norm_num [h])
  have hfi := flipped_mod_four I hi2 p (P.inertiaDeg ℤ) hp hp2 (by rw [hN]; exact hiN)
  have hp3 := hfi.1
  have hn3 : N % 4 = 3 := by rw [show N = _ from hN.symm]; exact hfi.2
  let m := N / 2
  have hm : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have hNm : N = 2 * m + 1 := by dsimp [m]; omega
  let := Ideal.Quotient.field Q
  let r := Ideal.Quotient.mk Q
  have rf (z : 𝓞 E) : r z ^ N = r (σ • z) := by
    have ha := hf.mk_apply z
    rw [frob_norm F E P Q] at ha
    exact ha.symm
  have rp : (p : (𝓞 E ⧸ Q)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    have hh := (Ideal.mem_of_liesOver Q (span {(p : ℤ)}) (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
    simpa using hh
  have htint : IsIntegral ℤ t := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [ht]; exact isIntegral_natCast q)
  let T : 𝓞 E := ⟨t, htint⟩
  have hT2 : T ^ 2 = q := RingOfIntegers.ext ht
  have hTf : σ • T = T := RingOfIntegers.ext hσt
  have hT0 : r T ≠ 0 := by
    intro h
    apply hpq
    rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver Q, Ideal.Quotient.eq_zero_iff_mem.symm,
      map_natCast, map_natCast]
    rw [← map_natCast r, ← hT2, map_pow, h]
    norm_num
  have hqm : q ^ m ≡ 1 [MOD p] := by
    have ht' := rf T
    rw [hTf, hNm, pow_succ, pow_mul, ← map_pow, hT2, map_natCast] at ht'
    have hq' := mul_right_cancel₀ hT0 (ht'.trans (one_mul _).symm)
    rw [Nat.modEq_iff_dvd, ← Ideal.mem_span_singleton, Ideal.mem_of_liesOver Q,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub,
      map_natCast, map_natCast, map_natCast, map_natCast, Nat.cast_one, Nat.cast_pow, hq', sub_self]
  have hpy : (p : 𝓞 K) ∉ span {y} := by
    intro hm'
    have hdv : (q : ℤ) ∣ p := by
      rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver (span {y})]
      simpa using hm'
    have he : q = p := ((Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp hdv)).resolve_left hq.ne_one
    exact hpq (by rw [he])
  have hmod : absNorm (span {y}) ^ m ≡ 1 [MOD p] := by
    rw [← Ideal.pow_inertiaDeg q, ← pow_mul, mul_comm, pow_mul]
    simpa using hqm.pow ((span {y}).inertiaDeg ℤ)
  let g := RingOfIntegers.mapRingHom k
  let f := r.comp g
  refine of_square_obstruction K p hp hp3 hdK y hyv hpy ⟨m, hm, hmod⟩ f rp
    (fun u => (lift_square E (g u.val) (hu u)).map r) ?_
  have hfy : f y ≠ 0 := by
    intro h
    have he := hyv.eq_of_le (RingHom.ker_ne_top f) ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr h))
    exact hpy (by rw [he, RingHom.mem_ker, map_natCast]; exact rp)
  have hs2 : σ ^ 2 = 1 := by
    rw [← hdeg, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hf2 (z : 𝓞 E ⧸ Q) : (z ^ N) ^ N = z := id <| by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (r a ^ N) ^ N = r a
    rw [rf, rf, ← mul_smul, ← sq, hs2, one_smul]
  have hwint : IsIntegral ℤ w := IsIntegral.of_pow (n := 2) (by decide) (by
    rw [← neg_neg (w ^ 2), ← hσy]
    exact ((g y).2.mul (RingOfIntegers.isIntegral_coe (σ • g y))).neg)
  let W : 𝓞 E := ⟨w, hwint⟩
  have hWf : σ • W = W := RingOfIntegers.ext hσw
  have hW : g y * (σ • g y) = -(W ^ 2) := RingOfIntegers.ext hσy
  apply nonsquare_frob N m hm hNm hf2 (minus_ne_one p hp hp3 Q) (f y) (r W) hfy
  · rw [rf, hWf]
  · change r (g y) * r (g y) ^ N = _
    rw [rf, ← map_mul, hW, map_neg, map_pow]

end Stick

open NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v
variable (K : Type u) [Field K] [NumberField K]

def prime_with_linear_relation [IsPrincipalIdealRing (𝓞 K)] (D : ℤ) (hD : D ≠ 0) (a : 𝓞 K) :
    ∃ (q : ℕ) (_ : q.Prime) (_ : ¬ (q : ℤ) ∣ D) (y : 𝓞 K),
      (span {y}).IsMaximal ∧ (span {y}).LiesOver (span {(q : ℤ)}) ∧
        ∃ b c : ℤ, ¬ (q : ℤ) ∣ b ∧ (c : 𝓞 K) + b * a ∈ span {y} := by
  let c := 1 + D ^ 2
  have hc : (1 : ℤ) < c := by
    dsimp [c]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hD)
  let n := Module.finrank ℤ (𝓞 K)
  have hn : 0 < n := Module.finrank_pos
  have ht := one_lt_pow₀ hc hn.ne'
  let B := 2 * c ^ n + 1
  let b := B * D
  let z : 𝓞 K := c + b * a
  have hz : ¬ IsUnit z := by
    intro h
    have hu := Int.isUnit_iff.mp (h.map (Algebra.norm ℤ))
    have hcon : B ∣ Algebra.norm ℤ z - c ^ n := by
      have hdiv : (B : 𝓞 K) ∣ z - (c : 𝓞 K) := by
        dsimp [z, b]
        rw [Int.cast_mul, add_sub_cancel_left, mul_assoc]
        exact dvd_mul_right _ _
      have hm := norm_congr K hdiv
      have hnc : Algebra.norm ℤ (c : 𝓞 K) = c ^ n := by
        change Algebra.norm ℤ (algebraMap ℤ (𝓞 K) c) = _
        exact Algebra.norm_algebraMap c
      rwa [hnc] at hm
    dsimp only [B] at hcon
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hcon (by omega)
    omega
  obtain ⟨P, hP, hzP⟩ := Ideal.exists_le_maximal (span {z}) (by
    exact mt Ideal.span_singleton_eq_top.mp hz)
  have hz' := (Ideal.span_singleton_le_iff_mem _).mp hzP
  obtain ⟨q, _, _, hqP, hq, _⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpq : P.LiesOver (span {(q : ℤ)}) := (Ideal.liesOver_span_iff hP.ne_top
    (Nat.prime_iff_prime_int.mp hq)).mpr (by simpa using hqP)
  have hb : ¬ (q : ℤ) ∣ b := by
    intro hqb
    have hcq : (q : ℤ) ∣ c := id <| by
      rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver P] at hqb ⊢
      exact (P.add_mem_iff_left (P.mul_mem_right a hqb)).mp hz'
    have hp := Nat.prime_iff_prime_int.mp hq
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rcases hp.dvd_or_dvd hqb with hqB | hqD
    · have hsub := dvd_sub hqB (dvd_mul_of_dvd_right (dvd_pow hcq hn.ne') 2)
      simpa only [B, add_sub_cancel_left] using hsub
    · simpa only [c, add_sub_cancel_right] using dvd_sub hcq (dvd_pow hqD (by decide : 2 ≠ 0))
  obtain ⟨y, hy : P = span {y}⟩ := (IsPrincipalIdealRing.principal P).principal
  subst P
  exact ⟨q, hq, fun h => hb (dvd_mul_of_dvd_right h B), y, hP, hpq, b, c, hb, hz'⟩

variable (M : Type v) [Field M] [NumberField M]

def nonsquare_unramified (q : ℕ) (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ discr M)
    (R : Ideal (𝓞 M)) [hR : R.IsMaximal] [R.LiesOver (span {(q : ℤ)})]
    (x z : 𝓞 M) (hx : x ∈ R) (hxq : x ∣ (q : 𝓞 M)) (hz : z ∉ R) :
    ¬ IsSquare ((x * z : 𝓞 M) : M) := by
  have hR0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int R
  have hp := Ideal.prime_of_isPrime hR0 hR.isPrime
  have hq0 : span {(q : 𝓞 M)} ≠ ⊥ := by simpa using hq.ne_zero
  have hm : multiplicity R (span {(q : 𝓞 M)}) = 1 := by
    have he : R.ramificationIdx ℤ = 1 := by
      rw [Ideal.ramificationIdx_eq_one_iff]
      exact (not_dvd_discr_iff_forall_liesOver M (𝓞 M)
        (Nat.prime_iff_prime_int.mp hq)).mp hd R hR inferInstance
    have hn : span {(q : ℤ)} ≠ ⊥ := by simpa using hq.ne_zero
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ R
      (Ideal.map_ne_bot_of_ne_bot hn), map_span, Set.image_singleton, map_natCast] at he
    exact he
  intro hs
  obtain ⟨w, hw⟩ := lift_square M _ hs
  have hwR : w ∈ R := by
    have hh := R.mul_mem_right z hx
    rw [hw] at hh
    exact (hR.isPrime.mem_or_mem hh).elim id id
  have h2 : R ^ 2 ∣ span {x} * span {z} := id <| by
    rw [Ideal.span_singleton_mul_span_singleton, hw, ← sq, ← Ideal.span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_span_singleton.mpr hwR) 2
  have hcop : IsRelPrime R (span {z}) :=
    hp.irreducible.isRelPrime_iff_not_dvd.mpr (mt Ideal.dvd_span_singleton.mp hz)
  have hdv : R ^ 2 ∣ span {(q : 𝓞 M)} := dvd_trans
    (hcop.pow_left.dvd_of_dvd_mul_right h2) (Ideal.dvd_span_singleton.mpr
      (Ideal.mem_span_singleton.mpr hxq))
  exact (FiniteMultiplicity.of_prime_left hp hq0 |>.multiplicity_eq_iff.mp hm).2 hdv

omit [NumberField K] [NumberField M] in
def lift_prime_embedding (k : K →+* M) (y : 𝓞 K) (hy : (span {y}).IsMaximal)
    (q : ℕ) (hP : (span {y}).LiesOver (span {(q : ℤ)})) :
    ∃ R : Ideal (𝓞 M), R.IsMaximal ∧ R.LiesOver (span {(q : ℤ)}) ∧
      RingOfIntegers.mapRingHom k y ∈ R := id <| by
  let : Algebra K M := k.toAlgebra
  obtain ⟨R, hR, hRP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (span {y}) (S := 𝓞 M)
  exact ⟨R, hR, Ideal.LiesOver.trans R (span {y}) _,
    (Ideal.mem_of_liesOver R _ y).mp (Ideal.mem_span_singleton_self y)⟩

omit [NumberField K] in
def separate_images (q : ℕ) (R : Ideal (𝓞 M)) [hR : R.IsMaximal]
    [R.LiesOver (span {(q : ℤ)})]
    (a y : 𝓞 K) (b c : ℤ) (hb : ¬ (q : ℤ) ∣ b)
    (hc : (c : 𝓞 K) + b * a ∈ span {y})
    (k l : 𝓞 K →+* 𝓞 M)
    (hd : ¬ (q : ℤ) ∣ Algebra.norm ℤ (k a - l a))
    (hk : k y ∈ R) : l y ∉ R := by
  intro hl
  have aux (g : 𝓞 K →+* 𝓞 M) (hg : g y ∈ R) : (c : 𝓞 M) + b * g a ∈ R := by
    have hdv := map_dvd g (Ideal.mem_span_singleton.mp hc)
    rw [map_add, map_mul, map_intCast, map_intCast] at hdv
    exact R.mem_of_dvd hdv hg
  have hmem := R.sub_mem (aux k hk) (aux l hl)
  rw [add_sub_add_left_eq_sub, ← mul_sub] at hmem
  have hb' : (b : 𝓞 M) ∉ R := id <| by
    rw [← Ideal.mem_span_singleton, Ideal.mem_of_liesOver R] at hb
    exact hb
  have hxy := (hR.isPrime.mem_or_mem hmem).resolve_left hb'
  have hdv := Ideal.absNorm_dvd_norm_of_mem hxy
  rw [← Ideal.pow_inertiaDeg q, Nat.cast_pow] at hdv
  exact hd (dvd_trans (dvd_pow_self _ (Ideal.inertiaDeg_pos R ℤ).ne') hdv)

def independent_squares [IsPrincipalIdealRing (𝓞 K)]
    (k l j : K →+* M) (a : 𝓞 K) (hkl : k a ≠ l a) (hjk : j a ≠ k a) (hjl : j a ≠ l a) :
    ∃ (q : ℕ) (_ : q.Prime) (y : 𝓞 K),
      (span {y}).IsMaximal ∧ (span {y}).LiesOver (span {(q : ℤ)}) ∧
        ¬ IsSquare (k y * l y) ∧ ¬ IsSquare ((q : M) * (k y * l y)) := by
  let k' := RingOfIntegers.mapRingHom k
  let l' := RingOfIntegers.mapRingHom l
  let j' := RingOfIntegers.mapRingHom j
  let A := Algebra.norm ℤ (k' a - l' a)
  let B := Algebra.norm ℤ (j' a - k' a)
  let C := Algebra.norm ℤ (j' a - l' a)
  have hA : A ≠ 0 := mt Algebra.norm_eq_zero_iff.mp
    (sub_ne_zero.mpr (fun h => hkl (congrArg (fun x : 𝓞 M => (x : M)) h)))
  have hB : B ≠ 0 := mt Algebra.norm_eq_zero_iff.mp
    (sub_ne_zero.mpr (fun h => hjk (congrArg (fun x : 𝓞 M => (x : M)) h)))
  have hC : C ≠ 0 := mt Algebra.norm_eq_zero_iff.mp
    (sub_ne_zero.mpr (fun h => hjl (congrArg (fun x : 𝓞 M => (x : M)) h)))
  obtain ⟨q, hq, hd, y, hy, hP, b, c, hb, hc⟩ :=
    prime_with_linear_relation K (discr M * A * (B * C))
      (mul_ne_zero (mul_ne_zero (discr_ne_zero M) hA) (mul_ne_zero hB hC)) a
  have hdis : ¬ (q : ℤ) ∣ discr M := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hqa : ¬ (q : ℤ) ∣ A := fun h => hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hqb : ¬ (q : ℤ) ∣ B := fun h => hd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  have hqc : ¬ (q : ℤ) ∣ C := fun h => hd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  refine ⟨q, hq, y, hy, hP, ?_, ?_⟩
  · obtain ⟨R, hR, hRq, hk⟩ := lift_prime_embedding K M k y hy q hP
    have hl := separate_images K M q R a y b c hb hc k' l' hqa hk
    have hqmem := (Ideal.mem_of_liesOver (span {y}) (span {(q : ℤ)}) (q : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    have hdiv : k' y ∣ (q : 𝓞 M) := by
      simpa using map_dvd k' (Ideal.mem_span_singleton.mp hqmem)
    exact nonsquare_unramified M q hq hdis R (k' y) (l' y) hk hdiv hl
  · obtain ⟨R, hR, hRq, hj⟩ := lift_prime_embedding K M j y hy q hP
    have hk := separate_images K M q R a y b c hb hc j' k' hqb hj
    have hl := separate_images K M q R a y b c hb hc j' l' hqc hj
    have hqmem : (q : 𝓞 M) ∈ R := id <| by
      simpa using (Ideal.mem_of_liesOver R (span {(q : ℤ)}) (q : ℤ)).mp
        (Ideal.mem_span_singleton_self _)
    have hkl' : k' y * l' y ∉ R := fun h => (hR.isPrime.mem_or_mem h).elim hk hl
    exact nonsquare_unramified M q hq hdis R q (k' y * l' y) hqmem (dvd_refl _) hkl'

end Stick

open NumberField IntermediateField
open scoped ComplexConjugate
noncomputable section
namespace Stick
universe u

abbrev CF := IntermediateField ℚ ℂ

def adj (F : CF) (x : ℂ) : CF :=
  (IntermediateField.adjoin F {x}).restrictScalars ℚ

def sub_adj (F : CF) (x : ℂ) : F ≤ adj F x := id <| by
  intro a ha
  exact (IntermediateField.adjoin F {x}).algebraMap_mem (⟨a, ha⟩ : F)

def self_adj (F : CF) (x : ℂ) : x ∈ adj F x :=
  IntermediateField.mem_adjoin_simple_self F x

def int_sq (F : CF) {x : ℂ} (hx : x ^ 2 ∈ F) : IsIntegral F x := id <| by
  apply IsIntegral.of_pow (n := 2) (by decide)
  exact isIntegral_algebraMap (x := (⟨x ^ 2, hx⟩ : F))

def finite_adj (F : CF) [NumberField F] {x : ℂ} (hx : x ^ 2 ∈ F) :
    NumberField (adj F x) := id <| by
  let := IntermediateField.adjoin.finiteDimensional (int_sq F hx)
  exact NumberField.of_module_finite F (IntermediateField.adjoin F {x})

def is_mem_or_mul_mem (F : CF) {x y : ℂ} (hx : x ^ 2 ∈ F) (hy : y ^ 2 ∈ F)
    (hyx : y ∈ adj F x) : y ∈ F ∨ y * x ∈ F := by
  have had : y ∈ Algebra.adjoin F ({x} : Set ℂ) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (int_sq F hx).isAlgebraic]
    exact hyx
  have hlin : ∃ a b : ℂ, a ∈ F ∧ b ∈ F ∧ y = a + b * x := by
    clear hy hyx
    induction had using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl : z = x := hz
      exact ⟨0, 1, F.zero_mem, F.one_mem, by ring⟩
    | algebraMap r => exact ⟨r, 0, r.2, F.zero_mem, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hu
      obtain ⟨c, d, hc, hd, rfl⟩ := hv
      exact ⟨a + c, b + d, F.add_mem ha hc, F.add_mem hb hd, by ring⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hu
      obtain ⟨c, d, hc, hd, rfl⟩ := hv
      exact ⟨a*c + b*d*x^2, a*d + b*c, F.add_mem (F.mul_mem ha hc) (F.mul_mem
        (F.mul_mem hb hd) hx), F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc), by ring⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hlin
  by_cases h0 : a = 0
  · right
    rw [h0, zero_add, mul_assoc, ← sq]
    exact F.mul_mem hb hx
  by_cases h1 : b = 0
  · left
    simpa [h1] using ha
  have he : x = ((a + b*x)^2 - a^2 - b^2*x^2) / (2*a*b) := by
    field_simp
    ring
  have hx' : x ∈ F := id <| by
    rw [he]
    exact F.div_mem (F.sub_mem (F.sub_mem hy (F.pow_mem ha 2)) (F.mul_mem
      (F.pow_mem hb 2) hx)) (F.mul_mem (F.mul_mem (by simp) ha) hb)
  exact Or.inl (F.add_mem ha (F.mul_mem hb hx'))

def realPart (M : CF) : CF where
  carrier := {z : ℂ | z ∈ M ∧ conj z = z}
  zero_mem' := ⟨M.zero_mem, map_zero _⟩
  one_mem' := ⟨M.one_mem, map_one _⟩
  add_mem' := fun {x y} a b => ⟨M.add_mem a.1 b.1, by rw [map_add, a.2, b.2]⟩
  mul_mem' := fun {x y} a b => ⟨M.mul_mem a.1 b.1, by rw [map_mul, a.2, b.2]⟩
  inv_mem' := fun {x} a => ⟨M.inv_mem a.1, by rw [map_inv₀, a.2]⟩
  algebraMap_mem' := fun q => ⟨M.algebraMap_mem q, by simp⟩

def finite_realPart (M : CF) [NumberField M] : NumberField (realPart M) := id <| by
  have h : realPart M ≤ M := fun _ hx => hx.1
  have : Module.Finite ℚ (realPart M) := Module.Finite.of_injective
    (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)
  exact NumberField.of_module_finite ℚ _

def sqrt_block (M : CF) {x : ℂ} (hx : x ∈ realPart M)
    (q : ℕ) (hq : q.Prime)
    (hn : ¬ IsSquare (⟨x,hx.1⟩ : M))
    (hnq : ¬ IsSquare ((q : M) * ⟨x,hx.1⟩))
    {t w : ℂ} (ht : t ^ 2 = q) (htr : conj t = t) (hw : w ^ 2 = -x) :
    Complex.I ∉ adj (adj (realPart M) t) w := by
  let A := realPart M
  let B := adj A t
  have htA : t ^ 2 ∈ A := ht.symm ▸ A.natCast_mem q
  have hwB : w ^ 2 ∈ B := by rw [hw]; exact B.neg_mem (sub_adj A t hx)
  have hiA : Complex.I ^ 2 ∈ A := by rw [Complex.I_sq]; exact A.neg_mem A.one_mem
  have hiB : Complex.I ∉ B := by
    intro hi
    have hne : Complex.I ≠ -Complex.I := id <| by
      intro he
      have : (2 : ℂ) * Complex.I = 0 := by linear_combination he
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero this
    rcases is_mem_or_mul_mem A htA hiA hi with h | h
    · exact hne (h.2.symm.trans Complex.conj_I)
    · have ht0 : t ≠ 0 := fun h => (Nat.cast_ne_zero.mpr hq.ne_zero : (q : ℂ) ≠ 0)
        (by rw [← ht, h]; norm_num)
      have hh : conj (Complex.I * t) = Complex.I * t := h.2
      rw [map_mul, Complex.conj_I, htr] at hh
      exact hne (mul_right_cancel₀ ht0 hh.symm)
  intro hi
  have hiw := (is_mem_or_mul_mem B hwB (sub_adj A t hiA) hi).resolve_left hiB
  have hs : (Complex.I * w) ^ 2 = x := by rw [mul_pow, Complex.I_sq, hw]; ring
  have hm : (Complex.I * w) ^ 2 ∈ A := hs.symm ▸ hx
  rcases is_mem_or_mul_mem A htA hm hiw with h | h
  · apply hn
    refine ⟨⟨_, h.1⟩, Subtype.ext ?_⟩
    exact (show x = Complex.I * w * (Complex.I * w) by rw [← sq, hs])
  · apply hnq
    refine ⟨⟨_, h.1⟩, Subtype.ext ?_⟩
    change ((q : M) : ℂ) * x = (Complex.I * w * t) * (Complex.I * w * t)
    rw [← sq, mul_pow, hs, ht]
    simp [mul_comm]

variable (K : Type u) [Field K] [NumberField K]

def separate_homs :
    ∃ a : 𝓞 K, ∀ k l : K →+* ℂ, k a = l a → k = l := id <| by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, hd, hdα⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ α).isAlgebraic).exists_integral_multiple
  refine ⟨⟨d • α, hdα⟩, ?_⟩
  intro k l hkl
  change k (d • α) = l (d • α) at hkl
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast] at hkl
  have he := mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (d : ℂ) ≠ 0) hkl
  ext z
  have hz : z ∈ IntermediateField.adjoin ℚ {α} := by rw [hα]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => obtain rfl : x = α := hx; exact he
  | algebraMap r => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

def three_embeddings (h : ¬ IsTotallyReal K) (hn : 2 < Module.finrank ℚ K) :
    ∃ k j : K →+* ℂ, k ≠ ComplexEmbedding.conjugate k ∧ j ≠ k ∧
      j ≠ ComplexEmbedding.conjugate k := by
  classical
  have hex : ∃ k : K →+* ℂ, k ≠ ComplexEmbedding.conjugate k := by
    by_contra! he
    apply h
    constructor
    intro w
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.isReal_iff.mpr (he w.embedding).symm
  obtain ⟨k, hk⟩ := hex
  by_contra! hall
  have hs : (Finset.univ : Finset (K →+* ℂ)) ⊆ {k, ComplexEmbedding.conjugate k} := id <| by
    intro j _
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (hall k j hk)
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ, NumberField.Embeddings.card, Finset.card_pair hk] at hc
  omega

def finite_container (k : K →+* ℂ) :
    ∃ M : CF, NumberField M ∧ Complex.I ∈ M ∧
      (∀ z ∈ M, conj z ∈ M) ∧
      (∀ (φ : K →+* ℂ) (x : K), φ x ∈ M) ∧
      ∀ u : (𝓞 K)ˣ, ∃ z ∈ M, k u.val = z * z := by
  classical
  obtain ⟨S, hS, hf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG (𝓞 K)ˣ)
  choose r hr using fun u : (𝓞 K)ˣ =>
    IsAlgClosed.exists_pow_nat_eq (k u.val) (by decide : 0 < 2)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let T := insert Complex.I ((Set.range fun φ : K →+* ℂ => φ α) ∪ (r '' S))
  have hfT : T.Finite := Set.Finite.insert Complex.I ((Set.finite_range _).union (hf.image r))
  have hiT : ∀ z ∈ T, IsIntegral ℚ z := by
    rintro z (rfl | ⟨φ, rfl⟩ | ⟨u, _, rfl⟩)
    · exact IsIntegral.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isIntegral_one.neg)
    · exact (IsIntegral.of_finite ℚ α).map φ.toRatAlgHom
    · apply IsIntegral.of_pow (n := 2) (by decide)
      rw [hr]
      exact (IsIntegral.of_finite ℚ (u.val : K)).map k.toRatAlgHom
  let U := T ∪ (conj '' T)
  have hU : U.Finite := hfT.union (hfT.image _)
  have hu : ∀ z ∈ U, IsIntegral ℚ z := id <| by
    rintro z (hz | ⟨z, hz, rfl⟩)
    · exact hiT z hz
    · exact (hiT z hz).map (starRingEnd ℂ).toRatAlgHom
  let M := IntermediateField.adjoin ℚ U
  have : Finite U := hU
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_adjoin hu
  have ht : T ⊆ M := fun _ hz => IntermediateField.subset_adjoin ℚ U (Or.inl hz)
  refine ⟨M, NumberField.of_module_finite ℚ _, ht (Set.mem_insert _ _), ?_, ?_, ?_⟩
  · intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      apply IntermediateField.subset_adjoin
      rcases hx with h | ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, h, rfl⟩
      · rw [starRingEnd_self_apply]
        exact Or.inl hx
    | algebraMap r =>
      change (starRingEnd ℂ).toRatAlgHom _ ∈ M
      rw [AlgHom.commutes]
      exact M.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact M.inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact M.mul_mem ha hb
  · intro φ x
    have hx : x ∈ IntermediateField.adjoin ℚ {α} := by rw [hα]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = α := hy
      exact ht (Or.inr (Or.inl ⟨φ, rfl⟩))
    | algebraMap r =>
      change φ.toRatAlgHom _ ∈ M
      rw [AlgHom.commutes]
      exact M.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact M.inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact M.mul_mem ha hb
  · intro u
    have hm : u ∈ Submonoid.closure S := by rw [hS]; trivial
    induction hm using Submonoid.closure_induction with
    | mem a ha => exact ⟨r a, ht (Or.inr (Or.inr ⟨a, ha, rfl⟩)), by rw [← sq, hr]⟩
    | one => exact ⟨1, M.one_mem, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx, he⟩ := ha
      obtain ⟨y, hy, hf'⟩ := hb
      refine ⟨x*y, M.mul_mem hx hy, ?_⟩
      change k ((a.val : K) * (b.val : K)) = _
      rw [map_mul, he, hf']
      ring

abbrev extI (F : CF) := IntermediateField.adjoin F ({Complex.I} : Set ℂ)

abbrev iElt (F : CF) : extI F := ⟨Complex.I, mem_adjoin_simple_self _ _⟩

def iElt_sq (F : CF) : iElt F ^ 2 = -1 := Subtype.ext Complex.I_sq

open Polynomial in
def degree_extI (F : CF) (hi : Complex.I ∉ F) : Module.finrank F (extI F) = 2 := by
  have hint : IsIntegral F Complex.I := int_sq F (by rw [Complex.I_sq]; simp)
  rw [extI, IntermediateField.adjoin.finrank hint]
  have hne : (minpoly F Complex.I).natDegree ≠ 1 := by
    intro h
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hi (hr ▸ r.2)
  have hpos := minpoly.natDegree_pos hint
  have hpoly : aeval Complex.I (X ^ 2 - C (-1 : F)) = 0 := id <| by
    rw [map_sub, map_pow, aeval_X, aeval_C, Complex.I_sq, map_neg, map_one, sub_self]
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F Complex.I hpoly)
    (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  rw [natDegree_X_pow_sub_C] at hle
  omega

def flip_i (F : CF) (σ : Gal((extI F)/F)) (hσ : σ ≠ 1) : σ (iElt F) = -iElt F := by
  have he : σ (iElt F) ^ 2 = iElt F ^ 2 := by
    rw [← map_pow, iElt_sq, map_neg, map_one]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left ?_
  intro hi
  apply hσ
  have hh : σ.toAlgHom = (1 : Gal((extI F)/F)).toAlgHom := id <| by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    obtain rfl : z = Complex.I := hz
    exact hi
  exact DFunLike.ext _ _ fun z => DFunLike.congr_fun hh z

def fixed_mem (F : CF) (σ : Gal((extI F)/F)) (z : extI F) (hz : (z : ℂ) ∈ F) :
    σ z = z := σ.commutes (⟨z, hz⟩ : F)

def mem_extI (M F : CF) (hi : Complex.I ∈ M) (hconj : ∀ z ∈ M, conj z ∈ M)
    (hF : realPart M ≤ F) (z : ℂ) (hz : z ∈ M) : z ∈ extI F := by
  have h1 : z + conj z ∈ realPart M := ⟨M.add_mem hz (hconj z hz), by simp [add_comm]⟩
  have h2 : Complex.I * (z - conj z) ∈ realPart M := id <| by
    refine ⟨M.mul_mem hi (M.sub_mem hz (hconj z hz)), ?_⟩
    rw [map_mul, map_sub, Complex.conj_I, starRingEnd_self_apply]
    ring
  have h1' : z + conj z ∈ extI F := (extI F).algebraMap_mem (⟨_, hF h1⟩ : F)
  have h2' : Complex.I * (z - conj z) ∈ extI F := (extI F).algebraMap_mem (⟨_, hF h2⟩ : F)
  have hI : Complex.I ∈ extI F := mem_adjoin_simple_self F _
  have h3 := (extI F).div_mem ((extI F).sub_mem h1' ((extI F).mul_mem hI h2'))
    (show (2 : ℂ) ∈ extI F by simp)
  rw [← mul_assoc, Complex.I_mul_I] at h3
  convert h3 using 1
  ring

def apply_extI (M F : CF) (hi : Complex.I ∈ M) (hconj : ∀ z ∈ M, conj z ∈ M)
    (hF : realPart M ≤ F) (z : extI F) (hz : (z : ℂ) ∈ M)
    (σ : Gal((extI F)/F)) (hσ : σ ≠ 1) : (σ z : ℂ) = conj (z : ℂ) := by
  let v : extI F := ⟨conj (z : ℂ), mem_extI M F hi hconj hF _ (hconj _ hz)⟩
  have h1 : σ (z + v) = z + v := fixed_mem F σ _ (hF
    ⟨M.add_mem hz (hconj _ hz), by change conj ((z : ℂ) + conj ↑z) = _; simp [v, add_comm]⟩)
  have h2 : σ (iElt F * (z - v)) = iElt F * (z - v) := id <| by
    apply fixed_mem F
    apply hF
    refine ⟨M.mul_mem hi (M.sub_mem hz (hconj _ hz)), ?_⟩
    change conj (Complex.I * ((z : ℂ) - conj ↑z)) = Complex.I * ((z : ℂ) - conj ↑z)
    rw [map_mul, map_sub, Complex.conj_I, starRingEnd_self_apply]
    ring
  rw [map_add] at h1
  rw [map_mul, map_sub, flip_i F σ hσ, neg_mul, ← mul_neg] at h2
  have hne : iElt F ≠ 0 := fun h => Complex.I_ne_zero (congrArg (fun x : extI F => (x : ℂ)) h)
  have he := mul_left_cancel₀ hne h2
  have hs : σ z = v := by linear_combination h1 / 2 - he / 2
  rw [hs]

end Stick

open NumberField Ideal IntermediateField
open scoped ComplexConjugate
noncomputable section
namespace Stick
universe u
variable (K : Type u) [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
def build_auxiliary (k : K →+* ℂ)
    (M : CF) [NumberField M] (hi : Complex.I ∈ M)
    (hconj : ∀ z ∈ M, conj z ∈ M) (hk : ∀ z, k z ∈ M)
    (hu : ∀ u : (𝓞 K)ˣ, ∃ z ∈ M, k u.val = z * z)
    (q : ℕ) (hq : q.Prime) (y : 𝓞 K) (hy : (span {y}).IsMaximal)
    (hP : (span {y}).LiesOver (span {(q : ℤ)}))
    (x : ℂ) (hx : x = k y * conj (k y)) (hxm : x ∈ M)
    (hn : ¬ IsSquare (⟨x, hxm⟩ : M)) (hnq : ¬ IsSquare ((q : M) * ⟨x, hxm⟩)) :
    Witness K := by
  have hxr : x ∈ realPart M := ⟨hxm, by rw [hx, map_mul, starRingEnd_self_apply, mul_comm]⟩
  let t : ℂ := (Real.sqrt (q : ℝ) : ℂ)
  have ht : t ^ 2 = (q : ℂ) := by
    dsimp [t]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-x) (by decide : 0 < 2)
  let B := adj (realPart M) t
  let F := adj B w
  have hA := finite_realPart M
  have hB : NumberField B := finite_adj (realPart M) (x := t) (by
    rw [ht]; exact (realPart M).natCast_mem q)
  have hF : NumberField F := finite_adj B (x := w) (by
    rw [hw]; exact B.neg_mem (sub_adj _ _ hxr))
  have hif : Complex.I ∉ F := sqrt_block M hxr q hq hn hnq ht (Complex.conj_ofReal _) hw
  have hsub : realPart M ≤ F := (sub_adj (realPart M) t).trans (sub_adj B w)
  have hdeg := degree_extI F hif
  have hIint : IsIntegral F Complex.I := int_sq F (by rw [Complex.I_sq]; simp)
  have hfin : FiniteDimensional F (extI F) := IntermediateField.adjoin.finiteDimensional hIint
  have hE : NumberField (extI F) := NumberField.of_module_finite F _
  have hquad : Algebra.IsQuadraticExtension F (extI F) := ⟨hdeg⟩
  have hgal := Algebra.IsQuadraticExtension.isGalois F (extI F)
  let f := k.codRestrict (extI F) (fun a => mem_extI M F hi hconj hsub _ (hk a))
  have htF : t ∈ F := sub_adj B w (self_adj _ t)
  have hwF : w ∈ F := self_adj _ w
  let T : extI F := algebraMap F (extI F) (⟨t, htF⟩ : F)
  let W : extI F := algebraMap F (extI F) (⟨w, hwF⟩ : F)
  have hT : T ^ 2 = q := id <| by
    apply Subtype.ext
    change t ^ 2 = ((q : extI F) : ℂ)
    simpa using ht
  refine witness_of_auxiliary K F (extI F) hdeg f q hq y hy hP (iElt F) T W
    (iElt_sq F) hT ?_ ?_
  · intro σ hσ
    refine ⟨flip_i F σ hσ, σ.commutes _, σ.commutes _, ?_⟩
    apply Subtype.ext
    change k y * ((σ (f y) : extI F) : ℂ) = -(w ^ 2)
    rw [apply_extI M F hi hconj hsub (f y) (hk _) σ hσ, hw, neg_neg, hx]
    rfl
  · intro u
    obtain ⟨z, hz, he⟩ := hu u
    exact ⟨⟨z, mem_extI M F hi hconj hsub _ hz⟩, Subtype.ext he⟩

def complex_large [IsPrincipalIdealRing (𝓞 K)] (hn : 2 < Module.finrank ℚ K)
    (h : ¬ IsTotallyReal K) : Witness K := by
  obtain ⟨k, j, hkl, hjk, hjl⟩ := three_embeddings K h hn
  obtain ⟨M, hM, hi, hconj, hall, hu⟩ := finite_container K k
  obtain ⟨a, ha⟩ := separate_homs K
  let l := ComplexEmbedding.conjugate k
  let emb (φ : K →+* ℂ) := φ.codRestrict M (hall φ)
  have hin (φ ψ : K →+* ℂ) (hne : φ ≠ ψ) : emb φ a ≠ emb ψ a := id <| by
    intro he
    exact hne (ha φ ψ (congrArg (fun z : M => (z : ℂ)) he))
  obtain ⟨q, hq, y, hy, hyq, hn, hnq⟩ := independent_squares K M (emb k) (emb l) (emb j) a
    (hin k l hkl) (hin j k hjk) (hin j l hjl)
  exact build_auxiliary K k M hi hconj (hall k) hu q hq y hy hyq (k y * l y) rfl
    (M.mul_mem (hall k _) (hall l _)) hn hnq

def degree_gt_two (hn : 2 < Module.finrank ℚ K) : Witness K := id <| by
  by_cases hp : IsPrincipalIdealRing (𝓞 K)
  · by_cases hr : IsTotallyReal K
    · exact totally_real K (by omega)
    · exact complex_large K hn hr
  exact of_not_pid K hp

end Stick

open OMA.S_mo_278866 NumberField Ideal Polynomial
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v

def charSum (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => charSum p n + ((n*n % p : ℕ) : ℤ) - n

def charSum_eq (p n : ℕ) :
    charSum p n = ∑ i ∈ Finset.range n, (((i*i % p : ℕ) : ℤ) - i) := id <| by
  induction n with
  | zero => simp [charSum]
  | succ n ih => rw [charSum, Finset.sum_range_succ, ih]; ring

variable (p : ℕ) [Fact p.Prime]

def sum_quadratic (hp4 : p % 4 = 3) :
    (∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a * ((a : ZMod p).val : ℤ)) = charSum p p := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ha : (∑ a : (ZMod p)ˣ, quadraticChar (ZMod p) a * ((a : ZMod p).val : ℤ)) =
      ∑ a : ZMod p, quadraticChar (ZMod p) a * (a.val : ℤ) := by
    apply Fintype.sum_of_injective (fun a : (ZMod p)ˣ => (a : ZMod p)) Units.val_injective
    · intro i hi
      have he : i = 0 := by
        by_contra h
        exact hi ⟨Units.mk0 _ h, rfl⟩
      simp [he]
    · intro a; rfl
  have hb : (∑ i : ZMod p, ((i^2 : ZMod p).val : ℤ)) =
      ∑ a : ZMod p, (quadraticChar (ZMod p) a + 1) * (a.val : ℤ) := by
    rw [← Fintype.sum_fiberwise (fun i : ZMod p => i^2)]
    apply Finset.sum_congr rfl
    intro a _
    rw [← quadraticChar_card_sqrts hc]
    have hs (i : {x : ZMod p // x ^ 2 = a}) :
        (((i.val^2 : ZMod p).val) : ℤ) = (a.val : ℤ) := by rw [i.2]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    rw [Set.toFinset_card]; rfl
  rw [ha, charSum_eq]
  have he : (∑ i : ZMod p, (((i^2 : ZMod p).val : ℤ) - i.val)) =
      ∑ i ∈ Finset.range p, (((i*i % p : ℕ) : ℤ) - i) := id <| by
    apply Finset.sum_bij (fun a _ => a.val)
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro a _ b _ he
      exact ZMod.val_injective p he
    · intro i hi
      exact ⟨i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro a _
      rw [pow_two, ZMod.val_mul]
  rw [← he, Finset.sum_sub_distrib, hb]
  simp only [add_mul, one_mul, Finset.sum_add_distrib, add_sub_cancel_right]

variable (K : Type u) [Field K] [NumberField K]

def gaussRoot : CyclotomicField p K :=
  gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom (CyclotomicField p K)))
    (AddChar.zmodChar p (IsCyclotomicExtension.zeta_spec p K (CyclotomicField p K)).pow_eq_one)

def gaussRoot_sq (hp4 : p % 4 = 3) : gaussRoot p K ^ 2 = -(p : CyclotomicField p K) := id <| by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let f := Int.castRingHom (CyclotomicField p K)
  have hf : Function.Injective f := Int.cast_injective
  rw [gaussRoot, gaussSum_sq ((MulChar.ringHomComp_ne_one_iff hf).mpr (quadraticChar_ne_one hc))
    ((quadraticChar_isQuadratic _).comp _) (AddChar.zmodChar_primitive_of_primitive_root _
      (IsCyclotomicExtension.zeta_spec p K _)), MulChar.ringHomComp_apply,
      quadraticChar_neg_one hc, ZMod.card, ZMod.χ₄_nat_three_mod_four hp4, map_neg, map_one,
      neg_one_mul]

def gaussRoot_action (σ : CyclotomicAut K p) :
    σ (gaussRoot p K) = (quadraticChar (ZMod p) (exponent K p σ⁻¹) : CyclotomicField p K)
      * gaussRoot p K := by
  let L := CyclotomicField p K
  let ζ := IsCyclotomicExtension.zeta p K L
  have hz := IsCyclotomicExtension.zeta_spec p K L
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom L)
  let ψ := AddChar.zmodChar p hz.pow_eq_one
  let u := exponent K p σ
  have hu : ζ ^ (u : ZMod p).val = σ ζ := hz.autToPow_spec K _
  have he : σ (gaussRoot p K) = gaussSum χ (ψ.mulShift (u : ZMod p)) := by
    change σ (gaussSum χ ψ) = _
    rw [gaussSum, gaussSum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, AddChar.mulShift_apply]
    have hχ : σ (χ a) = χ a := by
      change σ (↑(quadraticChar (ZMod p) a)) = ↑(quadraticChar (ZMod p) a)
      rw [map_intCast]
    rw [hχ]
    congr 1
    have hψ : ψ ((u : ZMod p) * a) = ζ ^ ((u : ZMod p).val * a.val) := id <| by
      rw [← AddChar.zmodChar_apply' hz.pow_eq_one, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [hψ, pow_mul, hu]
    change σ (ζ ^ a.val) = _
    rw [map_pow]
  rw [he, gaussSum_mulShift_eq χ ψ u, map_inv, MulChar.inv_apply', Units.val_inv_eq_inv_val]
  rfl

def sum_exponent (hp4 : p % 4 = 3)
    (hdeg : Module.finrank K (CyclotomicField p K) + 1 = p) :
    (∑ σ : CyclotomicAut K p, quadraticChar (ZMod p) (exponent K p σ⁻¹) *
      (weight K p σ : ℤ)) = charSum p p := id <| by
  rw [← sum_quadratic p hp4]
  let e := (Equiv.inv (CyclotomicAut K p)).trans
    (Equiv.ofBijective _ (exponent_bijective K p (Fact.out : p.Prime) hdeg))
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)


end Stick

open OMA.S_mo_278866 NumberField Ideal Polynomial IntermediateField
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v

def quad_cases (K : Type u) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (σ : Gal(K/ℚ)) (hσ : σ ≠ 1) (τ : Gal(K/ℚ)) : τ = 1 ∨ τ = σ := by
  classical
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hk⟩
  have he : ({1, σ} : Finset Gal(K/ℚ)) = Finset.univ := id <| by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair (Ne.symm hσ), ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, hk]
  simpa only [Finset.mem_insert, Finset.mem_singleton] using
    (show τ ∈ ({1, σ} : Finset Gal(K/ℚ)) from he.symm ▸ Finset.mem_univ τ)

def quad_fixed (K : Type u) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (σ : Gal(K/ℚ)) (hσ : σ ≠ 1) (x : K) (hx : σ x = x) :
    ∃ r : ℚ, algebraMap ℚ K r = x := id <| by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hk⟩
  apply IntermediateField.mem_bot.mp
  rw [IsGalois.mem_bot_iff_fixed]
  intro τ
  rcases quad_cases K hk σ hσ τ with rfl | rfl
  · rfl
  exact hx

def quad_neg_root (K : Type u) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (σ : Gal(K/ℚ)) (hσ : σ ≠ 1)
    {d : ℕ} (hd : 0 < d) (a : K) (ha : a ^ 2 = -(d : K)) : σ a = -a := id <| by
  have he : σ a ^ 2 = a ^ 2 := by rw [← map_pow, ha, map_neg, map_natCast]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left ?_
  intro h
  obtain ⟨r, hr⟩ := quad_fixed K hk σ hσ a h
  have hr' : r ^ 2 = -(d : ℚ) :=
    (algebraMap ℚ K).injective (by rw [map_pow, hr, ha, map_neg, map_natCast])
  have : (0 : ℚ) < d := by positivity
  linarith [sq_nonneg r]

def root_not_rat (K : Type u) [Field K] [CharZero K] {D : ℕ}
    (hD : ¬ IsSquare D) (w : K) (hw : w ^ 2 = D) :
    w ∉ Set.range (algebraMap ℚ K) := id <| by
  rintro ⟨r, hr⟩
  apply hD
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨r, (algebraMap ℚ K).injective ?_⟩
  rw [map_natCast, map_mul, hr, ← sq, hw]

def quadratic_adjoin (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]
    (a : L) (ha : a ∉ Set.range (algebraMap K L)) {z : K}
    (hz : a ^ 2 = algebraMap K L z) :
    Module.finrank K (IntermediateField.adjoin K ({a} : Set L)) = 2 := by
  have h : IsIntegral K a := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hz]; exact isIntegral_algebraMap)
  rw [IntermediateField.adjoin.finrank h]
  have hlo := (minpoly.two_le_natDegree_iff h).mpr ha
  have hp : aeval a (X ^ 2 - C z) = 0 := id <| by
    rw [map_sub, map_pow, aeval_X, aeval_C, hz, sub_self]
  have hhi := Polynomial.natDegree_le_of_dvd (minpoly.dvd K a hp)
    (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  rw [natDegree_X_pow_sub_C] at hhi
  omega

variable (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

def full_quad (hk : Module.finrank ℚ K = 2) {d : ℕ} (hd : 0 < d) (hD : ¬ IsSquare (d*p))
    (a : K) (ha : a ^ 2 = -(d : K)) (hp4 : p % 4 = 3) :
    Module.finrank K (CyclotomicField p K) + 1 = p := by
  let L := CyclotomicField p K
  have hp : p.Prime := Fact.out
  have hb : gaussRoot p K ∉ Set.range (algebraMap K L) := by
    rintro ⟨b, hb⟩
    have hb' : b ^ 2 = -(p : K) := (algebraMap K L).injective (by
      rw [map_pow, hb, gaussRoot_sq p K hp4, map_neg, map_natCast])
    have hw : (a * b) ^ 2 = ((d*p : ℕ) : K) := by rw [mul_pow, ha, hb', neg_mul_neg, Nat.cast_mul]
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hk⟩
    apply root_not_rat K hD _ hw
    apply IntermediateField.mem_bot.mp
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    by_cases hσ : σ = 1
    · rw [hσ]; rfl
    rw [map_mul, quad_neg_root K hk σ hσ hd a ha, quad_neg_root K hk σ hσ hp.pos b hb',
      neg_mul_neg]
  have h2 : 2 ∣ Module.finrank K L := by
    have he := quadratic_adjoin K L (gaussRoot p K) hb (z := -(p : K))
      (by rw [map_neg, map_natCast]; exact gaussRoot_sq p K hp4)
    exact ⟨Module.finrank (IntermediateField.adjoin K {gaussRoot p K}) L, by
      rw [← he, Module.finrank_mul_finrank]⟩
  let ζ := IsCyclotomicExtension.zeta p K L
  have hz := IsCyclotomicExtension.zeta_spec p K L
  have hdeg : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = p - 1 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ ζ),
      ← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos),
      natDegree_cyclotomic, Nat.totient_prime hp]
  have hdv : p - 1 ∣ 2 * Module.finrank K L := id <| by
    rw [← hk, Module.finrank_mul_finrank]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ {ζ}) L,
      by rw [← hdeg, Module.finrank_mul_finrank]⟩
  have ho : Odd (p / 2) := by rw [Nat.odd_iff]; omega
  rw [show p - 1 = 2 * (p / 2) by omega] at hdv
  have hq := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdv
  have hfull := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd h2 hq
  have hl := Nat.le_of_dvd (Module.finrank_pos : 0 < Module.finrank K L) hfull
  have hu : Module.finrank K L ≤ p - 1 := degree_le K p hp
  change Module.finrank K L + 1 = p
  omega

end Stick

open NumberField
noncomputable section
namespace Stick

def ExcludesSq (n : ℤ) := n < 0 ∨ Nat.sqrt n.natAbs ^ 2 ≠ n.natAbs

def excludes_sq_of_sq (n z : ℤ) (h : ExcludesSq n) (he : z ^ 2 = n) : False := id <| by
  subst n
  rcases h with h | h
  · exact (sq_nonneg z).not_gt h
  · apply h
    rw [Int.natAbs_pow, pow_two z.natAbs, Nat.sqrt_eq, pow_two]

def Pell (D q x y : ℤ) := x^2 - D*y^2 = 4*q ∨ x^2 - D*y^2 = -(4*q)

def PellCert (D q U V : ℤ) : Prop :=
  0 < D ∧ 0 < q ∧ 2 < U ∧ 0 < V ∧ U^2 - D*V^2 = 4 ∧
  ((U%2 = 0 ∧ V%2 = 0) ∨ (D%2 = 1 ∧ U%2 = 1 ∧ V%2 = 1)) ∧
  q * V^2 < (U-2) * 8^2 ∧
  ∀ y : Fin 8, ExcludesSq (D*(y.val : ℤ)^2 + 4*q) ∧ ExcludesSq (D*(y.val : ℤ)^2 - 4*q)

def pell_halves {D q U V x y : ℤ} (h : Pell D q x y)
    (hp : (U%2 = 0 ∧ V%2 = 0) ∨ (D%2 = 1 ∧ U%2 = 1 ∧ V%2 = 1)) :
    2 ∣ U*x - V*D*y ∧ 2 ∣ U*y - V*x := by
  rcases hp with ⟨hu, hv⟩ | ⟨hd, hu, hv⟩
  · have hu' := Int.dvd_of_emod_eq_zero hu
    have hv' := Int.dvd_of_emod_eq_zero hv
    exact ⟨dvd_sub (dvd_mul_of_dvd_left hu' _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv' _) _),
      dvd_sub (dvd_mul_of_dvd_left hu' _) (dvd_mul_of_dvd_left hv' _)⟩
  have hh : x^2 % 2 = D*y^2 % 2 := by rcases h with h|h <;> omega
  have hs (z : ℤ) : z^2 % 2 = z % 2 := id <| by
    rw [sq, Int.mul_emod]
    rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with he | he <;> rw [he] <;> decide
  rw [hs, Int.mul_emod, hd, hs, one_mul, Int.emod_emod] at hh
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · rw [Int.mul_emod, Int.mul_emod (V*D), Int.mul_emod V D, hu, hv, hd, hh]
    norm_num
  · rw [Int.mul_emod, Int.mul_emod V, hu, hv, hh]

def pell_decrease {D q U V x y : ℤ} (hc : PellCert D q U V) (h : Pell D q x y)
    (hx : 0 ≤ x) (hy : 8 ≤ y) : ∃ a b, Pell D q a b ∧ b.natAbs < y.natAbs := by
  obtain ⟨hd, hq, hu, hv, he, hp, hb, _⟩ := hc
  have hy' : 0 < y := by omega
  have hbound : q * V^2 < (U-2) * y^2 :=
    hb.trans_le (mul_le_mul_of_nonneg_left (by nlinarith) (by omega))
  have haux : -(4*q)*V^2 ≤ (x^2-D*y^2)*V^2 ∧ (x^2-D*y^2)*V^2 ≤ 4*q*V^2 := by
    have hv0 := sq_nonneg V
    rcases h with h|h <;> rw [h] <;> constructor <;> nlinarith
  have hlo : ((U-2)*y)^2 < (V*x)^2 := by
    have hiden : (V*x)^2 - ((U-2)*y)^2 = (x^2-D*y^2)*V^2 + 4*(U-2)*y^2 := by
      linear_combination -y^2 * he
    linarith
  have hhi : (V*x)^2 < ((U+2)*y)^2 := by
    have hiden : ((U+2)*y)^2 - (V*x)^2 = 4*(U+2)*y^2 - (x^2-D*y^2)*V^2 := by
      linear_combination y^2 * he
    linarith [sq_nonneg y]
  have hlow : (U-2)*y < V*x := by
    nlinarith [mul_nonneg hv.le hx, mul_pos (show 0 < U-2 by omega) hy']
  have hhigh : V*x < (U+2)*y := by
    nlinarith [mul_nonneg hv.le hx, mul_pos (show 0 < U+2 by omega) hy']
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := pell_halves h hp
  refine ⟨a,b,?_,?_⟩
  · have heq : (2*a)^2 - D*(2*b)^2 = (U^2-D*V^2)*(x^2-D*y^2) := id <| by
      rw [← ha, ← hb]
      ring
    rw [he] at heq
    rcases h with h|h
    · left; linarith
    · right; linarith
  · have h1 : -y < b := by linarith
    have h2 : b < y := by linarith
    omega

def no_pell {D q U V : ℤ} (hc : PellCert D q U V) (x y : ℤ) : ¬ Pell D q x y := by
  intro h
  suffices ∀ n : ℕ, ∀ z : ℤ, z.natAbs = n → ∀ w : ℤ, Pell D q w z → False from
    this y.natAbs y rfl x h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzn w hw
    have hw' : Pell D q (w.natAbs : ℤ) (z.natAbs : ℤ) := id <| by
      unfold Pell at *
      rwa [Int.natAbs_sq, Int.natAbs_sq]
    by_cases hz : z.natAbs < 8
    · obtain ⟨h1,h2⟩ := hc.2.2.2.2.2.2.2 ⟨z.natAbs,hz⟩
      dsimp only at h1 h2
      rcases hw' with he|he
      · exact excludes_sq_of_sq _ (w.natAbs : ℤ) h1 (by linarith)
      · exact excludes_sq_of_sq _ (w.natAbs : ℤ) h2 (by linarith)
    · obtain ⟨a,b,hb,hs⟩ := pell_decrease hc hw' (by positivity) (by omega)
      exact ih b.natAbs (by omega) b rfl a hb


end Stick

open OMA.S_mo_278866 NumberField Ideal Polynomial IntermediateField
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v

variable (F : Type u) [Field F] [NumberField F]

def quad_auto (hF : Module.finrank ℚ F = 2) :
    ∃ σ : Gal(F/ℚ), σ ≠ 1 ∧ σ ^ 2 = 1 := id <| by
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hF⟩
  have hcard : Nat.card Gal(F/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ F).trans hF
  obtain ⟨σ, hs, _⟩ := (Nat.card_eq_two_iff' 1).mp hcard
  exact ⟨σ, hs, by rw [← hcard]; exact pow_card_eq_one'⟩

def quad_fixed_int (hF : Module.finrank ℚ F = 2) (σ : Gal(F/ℚ)) (hσ : σ ≠ 1)
    (z : 𝓞 F) (hz : σ z = z) : ∃ n : ℤ, (n : F) = z := by
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hF⟩
  have he : ∀ τ : Gal(F/ℚ), τ • z = z := id <| by
    intro τ
    rcases quad_cases F hF σ hσ τ with rfl | rfl
    · exact one_smul _ _
    exact RingOfIntegers.ext hz
  obtain ⟨n, hn⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) z he
  refine ⟨n, ?_⟩
  have ha := congrArg (algebraMap (𝓞 F) F) hn
  rw [← IsScalarTower.algebraMap_apply] at ha
  exact ha

def quad_norm (hF : Module.finrank ℚ F = 2) (σ : Gal(F/ℚ)) (hσ : σ ≠ 1)
    (z : 𝓞 F) : (Algebra.norm ℤ z : F) = z * σ z := by
  classical
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hF⟩
  have he : ({1, σ} : Finset Gal(F/ℚ)) = Finset.univ := id <| by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair (Ne.symm hσ), ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, hF]
  have ha := Algebra.norm_eq_prod_automorphisms ℚ (z : F)
  rw [← he, Finset.prod_pair (Ne.symm hσ), ← Algebra.coe_norm_int z, map_intCast] at ha
  exact ha

def quad_real_flip (hF : Module.finrank ℚ F = 2) (σ : Gal(F/ℚ)) (hσ : σ ≠ 1)
    {D : ℕ} (hD : ¬ IsSquare D) (w : F) (hw : w ^ 2 = D) : σ w = -w := id <| by
  have he : σ w ^ 2 = w ^ 2 := by rw [← map_pow, hw, map_natCast]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left
    (fun h => root_not_rat F hD _ hw (quad_fixed F hF σ hσ w h))

def no_small_norm (hF : Module.finrank ℚ F = 2) {D q : ℕ} {U V : ℤ}
    (hD : ¬ IsSquare D) (hs : Squarefree D) (w : F) (hw : w ^ 2 = D)
    (hc : PellCert D q U V) (z : 𝓞 F) (hz : (Algebra.norm ℤ z).natAbs = q) : False := by
  obtain ⟨σ, hσ, hσ2⟩ := quad_auto F hF
  have hσw := quad_real_flip F hF σ hσ hD w hw
  have hz2 : σ (σ z) = z := by
    change (σ * σ) z = _
    rw [← sq, hσ2]
    rfl
  have hiw : IsIntegral ℤ w := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hw]; exact isIntegral_natCast D)
  have hiz := RingOfIntegers.isIntegral_coe z
  have his := hiz.map σ
  obtain ⟨x, hx⟩ := quad_fixed_int F hF σ hσ
    ⟨↑z + σ z, hiz.add his⟩ (by
      change σ (↑z + σ z) = ↑z + σ z
      rw [map_add, hz2, add_comm])
  obtain ⟨t, ht⟩ := quad_fixed_int F hF σ hσ
    ⟨w * (↑z - σ z), hiw.mul (hiz.sub his)⟩ (by
      change σ (w * (↑z - σ z)) = w * (↑z - σ z)
      rw [map_mul, map_sub, hz2, hσw]
      ring)
  change (x : F) = ↑z + σ z at hx
  change (t : F) = w * (↑z - σ z) at ht
  have he : t^2 = (D : ℤ) * (x^2 - 4 * Algebra.norm ℤ z) := by
    apply Int.cast_injective (α := F)
    push_cast
    rw [hx, ht, mul_pow, hw, quad_norm F hF σ hσ]
    ring
  have hs' : Squarefree (D : ℤ) := Int.squarefree_natAbs.mp (by simpa using hs)
  obtain ⟨y, hy⟩ := (hs'.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show (D : ℤ) ∣ t^2 from ⟨_, he⟩)
  have h0 := hc.1
  have h1 : (D : ℤ) * y^2 = x^2 - 4 * Algebra.norm ℤ z := id <| by
    rw [hy, mul_pow, sq (D : ℤ), mul_assoc] at he
    exact mul_left_cancel₀ h0.ne' he
  apply no_pell hc x y
  rcases Int.natAbs_eq_iff.mp hz with h|h
  · left; linarith
  · right; linarith

end Stick

open NumberField Ideal Polynomial
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u

def twoIdeal {R : Type*} [CommRing R] (q : ℕ) (a : R) : Ideal R :=
  Ideal.span {(q : R)} ⊔ Ideal.span {a}

def twoIdeal_map {R S : Type*} [CommRing R] [CommRing S] (q : ℕ) (a : R)
    (f : R →+* S) : Ideal.map f (twoIdeal q a) = twoIdeal q (f a) := id <| by
  simp only [twoIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]

def twoIdeal_mul_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {q A r : ℕ} (hr : r ≠ 0) (hqA : q.Coprime A)
    {a b : R} (hab : a + b = A)
    (hm : Ideal.span {a} * Ideal.span {b} = Ideal.span {(q : R)} ^ r) :
    twoIdeal q a * twoIdeal q b = Ideal.span {(q : R)} ∧
    twoIdeal q a ^ r = Ideal.span {a} := by
  let Q := Ideal.span {(q : R)}
  let X := Ideal.span {a}
  let Y := Ideal.span {b}
  have hc : Q ⊔ (X ⊔ Y) = ⊤ := by
    have ht : IsCoprime (q : R) (A : R) := by
      simpa using hqA.isCoprime.map (Int.castRingHom R)
    rw [eq_top_iff, ← Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_span_singleton_iff (q : R) (A : R)).mpr ht)]
    apply sup_le_sup_left
    rw [Ideal.span_singleton_le_iff_mem, ← hab]
    exact Ideal.add_mem _ (Ideal.span_singleton_le_iff_mem _ |>.mp le_sup_left)
      (Ideal.span_singleton_le_iff_mem _ |>.mp le_sup_right)
  have hi : (Q ⊔ X) ⊔ Y = ⊤ := by rw [sup_assoc, hc]
  have hj : X ⊔ (Q ⊔ Y) = ⊤ := by rw [sup_left_comm, hc]
  have hij : (Q ⊔ X) * (Q ⊔ Y) = Q := by
    apply le_antisymm
    · rw [Ideal.sup_mul, Ideal.mul_sup X]
      exact sup_le Ideal.mul_le_left (sup_le Ideal.mul_le_right
        ((le_of_eq hm).trans (Ideal.pow_le_self hr)))
    · rw [Ideal.mul_eq_inf_of_coprime (by rw [← sup_assoc, sup_eq_left.mpr le_sup_left, hi])]
      exact le_inf le_sup_left le_sup_left
  refine ⟨hij, ?_⟩
  have he : (Q ⊔ X) ^ r * (Q ⊔ Y) ^ r = X * Y := id <| by
    rw [← mul_pow, hij, hm]
  exact le_antisymm (Ideal.dvd_iff_le.mp
    ((Ideal.isCoprime_iff_sup_eq.mpr hj).isRelPrime.pow_right.dvd_of_dvd_mul_right
      (he.symm ▸ dvd_mul_right X Y : X ∣ (Q ⊔ X) ^ r * (Q ⊔ Y) ^ r)))
    (Ideal.dvd_iff_le.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr hi).isRelPrime.pow_left.dvd_of_dvd_mul_right
        (he ▸ dvd_mul_right ((Q ⊔ X)^r) ((Q ⊔ Y)^r) : (Q ⊔ X)^r ∣ X * Y)))

def integral_pair {F : Type u} [Field F] [CharZero F] {A : ℕ} {c : ℤ}
    (x y : F) (hx : x + y = A) (hy : x*y = c) : IsIntegral ℤ x := id <| by
  refine ⟨X ^ 2 + (C (-(A : ℤ)) * X + C c), monic_X_pow_add (by compute_degree!), ?_⟩
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast]
  rw [← hx, ← hy]
  ring

variable (F : Type u) [Field F] [NumberField F]

def half (A B : ℕ) (w : F) : F := ((A : F) + B*w)/2

def twoIdeal_data (hF : Module.finrank ℚ F = 2) {D q r A B : ℕ} {U V c : ℤ}
    (hD : ¬ IsSquare D) (hs : Squarefree D) (w : F) (hw : w ^ 2 = D)
    (hc : PellCert D q U V) (hr : r ≠ 0) (hqA : q.Coprime A)
    (he : (A : ℤ)^2 - D*(B : ℤ)^2 = 4*c) (hn : c.natAbs = q^r) :
    ∃ a b : 𝓞 F, (a : F) = half F A B w ∧ (b : F) = half F A B (-w) ∧
      twoIdeal q a * twoIdeal q b = Ideal.span {(q : 𝓞 F)} ∧
      (twoIdeal q a ^ r).IsPrincipal ∧ ¬ (twoIdeal q a).IsPrincipal := by
  let x := half F A B w
  let y := half F A B (-w)
  have hx : x+y = A := by unfold x y half; ring
  have hy : x*y = c := by
    have he' : (A : F)^2 - D*(B : F)^2 = 4*c := by exact_mod_cast he
    unfold x y half
    linear_combination he' / 4 - (B : F) ^ 2 * hw / 4
  let a : 𝓞 F := ⟨x, integral_pair x y hx hy⟩
  let b : 𝓞 F := ⟨y, integral_pair y x ((add_comm _ _).trans hx) ((mul_comm _ _).trans hy)⟩
  have hab : a+b = (A : 𝓞 F) := by
    apply RingOfIntegers.ext
    simpa using! hx
  have hm : a*b = (c : 𝓞 F) := by
    apply RingOfIntegers.ext
    simpa using! hy
  have hm' : Ideal.span {a} * Ideal.span {b} = Ideal.span {(q : 𝓞 F)} ^ r := by
    rw [Ideal.span_singleton_mul_span_singleton, hm, Ideal.span_singleton_pow]
    rcases Int.natAbs_eq_iff.mp hn with hn | hn
    · rw [hn, Int.cast_natCast, Nat.cast_pow]
    · rw [hn, Int.cast_neg, Int.cast_natCast, Nat.cast_pow, Ideal.span_singleton_neg]
  obtain ⟨h1, h2⟩ := twoIdeal_mul_pow hr hqA hab hm'
  refine ⟨a, b, rfl, rfl, h1, by rw [h2]; exact ⟨a, rfl⟩, ?_⟩
  intro h
  obtain ⟨z, hz⟩ := h.principal
  apply no_small_norm F hF hD hs w hw hc z
  obtain ⟨σ, hσ, _⟩ := quad_auto F hF
  have hna : Algebra.norm ℤ a = c := by
    apply Int.cast_injective (α := F)
    rw [quad_norm F hF σ hσ]
    have hf : σ a = y := id <| by
      change σ (half F A B w) = half F A B (-w)
      simp only [half, map_div₀, map_add, map_mul, map_natCast, map_ofNat,
        quad_real_flip F hF σ hσ hD w hw]
    rw [hf]
    exact hy
  rw [← Ideal.absNorm_span_singleton]
  apply Nat.pow_left_injective hr
  change Ideal.absNorm (Ideal.span {z}) ^ r = q ^ r
  rw [← map_pow, ← show twoIdeal q a = Ideal.span {z} from hz, h2,
    Ideal.absNorm_span_singleton, hna, hn]

end Stick

open OMA.S_mo_278866 NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u v

def mk_pow_principal {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I : (Ideal R)⁰) (r : ℕ) : ClassGroup.mk0 I ^ r = 1 ↔ (I.val ^ r).IsPrincipal := id <| by
  rw [← map_pow]
  exact ClassGroup.mk0_eq_one_iff (I ^ r).property

def zpow_sum_eq {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (g : G) (f : ι → ℤ) :
    (g ^ ∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i := id <| by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add, ih]

def principal_descend (F : Type u) [Field F] [NumberField F]
    (L : Type v) [Field L] [NumberField L] [Algebra F L]
    (I : Ideal (𝓞 F)) (J : (Ideal (𝓞 L))⁰) (hJ : J.val = Ideal.map (algebraMap _ _) I)
    {r : ℕ} {s : ℤ} (h : r.Coprime (s.natAbs * Module.finrank F L))
    (hp : (I ^ r).IsPrincipal) (hs : ClassGroup.mk0 J ^ s = 1) : I.IsPrincipal := by
  have hs' : ClassGroup.mk0 J ^ s.natAbs = 1 := id <| by
    rcases Int.natAbs_eq s with he | he
    · conv_rhs => rw [← hs, he, zpow_natCast]
    · rw [he, zpow_neg, zpow_natCast, inv_eq_one] at hs
      exact hs
  have hpr := (mk_pow_principal J _).mp hs'
  obtain ⟨z, hz⟩ := hpr.principal
  change J.val ^ s.natAbs = Ideal.span {z} at hz
  rw [hJ] at hz
  have hd := congrArg (Ideal.relNorm (𝓞 F)) hz
  rw [map_pow, Ideal.relNorm_algebraMap, Ideal.relNorm_singleton,
    ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, ← pow_mul, mul_comm] at hd
  by_cases hi : I = 0
  · rw [hi]
    exact bot_isPrincipal
  let A : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
  have hr := orderOf_dvd_of_pow_eq_one ((mk_pow_principal A _).mpr hp)
  have hsr := orderOf_dvd_of_pow_eq_one ((mk_pow_principal A
    (s.natAbs * Module.finrank F L)).mpr (show (I ^ _).IsPrincipal from ⟨_, hd⟩))
  exact (ClassGroup.mk0_eq_one_iff A.property).mp
    (orderOf_eq_one_iff.mp ((Nat.Coprime.of_dvd_left hr h).eq_one_of_dvd hsr))

variable (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

def charSum_kills (hp4 : p % 4 = 3)
    (hdeg : Module.finrank K (CyclotomicField p K) + 1 = p)
    (J : (Ideal (𝓞 (CyclotomicField p K)))⁰)
    (hall : ∀ j ∈ stickelbergerIdeal K p, ∀ I, actOnIdealClass K p j I = 1)
    (he : ∀ σ : CyclotomicAut K p, conjugateIdealClass K p σ J =
      ClassGroup.mk0 J ^ quadraticChar (ZMod p) (exponent K p σ⁻¹)) :
    ClassGroup.mk0 J ^ charSum p p = 1 := id <| by
  have h := hall _ (integralTheta_mem K p) J
  rw [act_integralTheta] at h
  rw [← sum_exponent p K hp4 hdeg, zpow_sum_eq, ← h]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [he, zpow_mul, zpow_natCast]

def twoIdeal_action (q A B : ℕ)
    (J : (Ideal (𝓞 (CyclotomicField p K)))⁰)
    (a b : 𝓞 (CyclotomicField p K)) (hJ : J.val = twoIdeal q a)
    (hm : twoIdeal q a * twoIdeal q b = Ideal.span {(q : 𝓞 (CyclotomicField p K))})
    (w : CyclotomicField p K)
    (ha : (a : CyclotomicField p K) = half _ A B w)
    (hb : (b : CyclotomicField p K) = half _ A B (-w))
    (σ : CyclotomicAut K p)
    (hw : σ w = (quadraticChar (ZMod p) (exponent K p σ⁻¹) : CyclotomicField p K) * w) :
    conjugateIdealClass K p σ J = ClassGroup.mk0 J ^
      quadraticChar (ZMod p) (exponent K p σ⁻¹) := by
  let L := CyclotomicField p K
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let T : (Ideal (𝓞 L))⁰ := ⟨Ideal.map e J.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h => nonZeroDivisors.ne_zero J.property
      ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h))⟩
  have ht : T.val = twoIdeal q (e a) := by
    change Ideal.map e.toRingHom J.val = _
    rw [hJ, twoIdeal_map]
    rfl
  change ClassGroup.mk0 T = _
  rcases quadraticChar_dichotomy (exponent K p σ⁻¹).ne_zero with h|h
  · rw [h, zpow_one]
    have he : e a = a := by
      apply RingOfIntegers.ext
      change σ a = ↑a
      rw [ha, half, map_div₀, map_add, map_natCast, map_mul, map_natCast, hw, h, Int.cast_one,
        one_mul, map_ofNat]
    exact congrArg ClassGroup.mk0 (Subtype.ext (by rw [ht, he, hJ]))
  · rw [h, zpow_neg_one]
    have he : e a = b := id <| by
      apply RingOfIntegers.ext
      change σ a = ↑b
      rw [ha, hb, half, half, map_div₀, map_add, map_natCast, map_mul, map_natCast, hw, h,
        Int.cast_neg, Int.cast_one, neg_one_mul, map_ofNat]
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    apply (ClassGroup.mk0_eq_one_iff (J*T).property).mpr
    change (J.val * T.val).IsPrincipal
    rw [ht, he, hJ, hm]
    exact ⟨_, rfl⟩

def transfer_half {F : Type v} [Field F] [NumberField F] {L : Type u} [Field L]
    [NumberField L] [Algebra F L] {a : 𝓞 F} {w : F} {A B : ℕ}
    (ha : (a : F) = half _ A B w) :
    ((algebraMap (𝓞 F) (𝓞 L) a : 𝓞 L) : L) = half _ A B (algebraMap F L w) := id <| by
  change algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) a) = _
  change algebraMap (𝓞 F) F a = _ at ha
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 F) F L, ha]
  simp [half, map_ofNat]

end Stick

open OMA.S_mo_278866 NumberField Ideal
open scoped nonZeroDivisors
noncomputable section
namespace Stick
universe u

def QuadCert (d p q r A B : ℕ) (c U V : ℤ) : Prop :=
  p.Prime ∧ p % 4 = 3 ∧ 0 < d ∧ ExcludesSq (d*p) ∧ Squarefree (d*p) ∧
  PellCert (d*p) q U V ∧ r ≠ 0 ∧ q.Coprime A ∧ (A : ℤ)^2 - (d*p : ℤ)*(B : ℤ)^2 = 4*c ∧
  c.natAbs = q^r ∧ r.Coprime ((charSum p p).natAbs * (p-1))

set_option maxHeartbeats 1600000 in
def of_quadCert (K : Type u) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (d p q r A B : ℕ) (c U V : ℤ) (a : K) (ha : a ^ 2 = -(d : K))
    (hc : QuadCert d p q r A B c U V) : Witness K := by
  obtain ⟨hp, hp4, hd, hD, hs, hP, hr, hqA, he, hn, hc⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (d*p) := by
    rintro ⟨t, ht⟩
    apply excludes_sq_of_sq _ (t : ℤ) hD
    rw [pow_two]
    exact_mod_cast ht.symm
  have hdeg := full_quad K p hk hd hns a ha hp4
  refine ⟨p, hp, hdeg, ?_⟩
  intro hall
  let L := CyclotomicField p K
  let w : L := algebraMap K L a * gaussRoot p K
  have hw : w^2 = ((d*p : ℕ) : L) := by
    unfold w
    rw [mul_pow, ← map_pow, ha, map_neg, map_natCast,
      gaussRoot_sq p K hp4, neg_mul_neg, Nat.cast_mul]
  let F := IntermediateField.adjoin ℚ ({w} : Set L)
  let v : F := ⟨w, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hv : v^2 = ((d*p : ℕ) : F) := by
    apply (algebraMap F L).injective
    rw [map_pow, map_natCast]
    exact hw
  have hF : Module.finrank ℚ F = 2 := quadratic_adjoin ℚ L w (root_not_rat L hns _ hw)
    (z := ↑(d*p : ℕ)) (by rw [map_natCast]; exact hw)
  have hFL : Module.finrank F L = p-1 := by
    have hf := (Module.finrank_mul_finrank ℚ F L).trans (Module.finrank_mul_finrank ℚ K L).symm
    rw [hF, hk] at hf
    change Module.finrank K L + 1 = p at hdeg
    omega
  rw [← Nat.cast_mul] at hP he
  obtain ⟨x, y, hx, hy, hm, hi, hi'⟩ := twoIdeal_data F hF hns hs v hv hP hr hqA he hn
  let f := algebraMap (𝓞 F) (𝓞 L)
  have hI : twoIdeal q x ≠ ⊥ := id <| by
    intro h
    exact hi' (h.symm ▸ bot_isPrincipal)
  let J : (Ideal (𝓞 L))⁰ := ⟨Ideal.map f (twoIdeal q x),
    mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.map_ne_bot_of_ne_bot hI)⟩
  apply hi'
  apply principal_descend F L _ J rfl (s := charSum p p) (by rw [hFL]; exact hc) hi
  apply charSum_kills K p hp4 hdeg J hall
  intro σ
  refine twoIdeal_action K p q A B J (f x) (f y) (twoIdeal_map q x f) ?_ w ?_ ?_ σ ?_
  · have hz := congrArg (Ideal.map f) hm
    rw [Ideal.map_mul, twoIdeal_map, twoIdeal_map, Ideal.map_span, Set.image_singleton,
      map_natCast] at hz
    exact hz
  · exact transfer_half (L := L) hx
  · have h := transfer_half (L := L) hy
    rw [map_neg] at h
    exact h
  · unfold w
    rw [map_mul, σ.commutes, gaussRoot_action]
    ring

end Stick

open NumberField
noncomputable section
namespace Stick
universe u

def Heegner (d : ℕ) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 ∨
    d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163

def cert1 : QuadCert 1 359 5 3 44 2 (125) 720 38 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert2 : QuadCert 2 71 3 3 26 2 (27) 286 24 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert3 : QuadCert 3 547 5 5 556 14 (-3125) 8750 216 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert7 : QuadCert 7 199 3 5 146 4 (-243) 7166 192 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert11 : QuadCert 11 191 3 3 47 1 (27) 27502 600 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert19 : QuadCert 19 43 3 5 110 4 (-243) 686 24 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert43 : QuadCert 43 11 7 3 170 8 (-343) 174 8 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert67 : QuadCert 67 599 11 3 798 4 (-1331) 601 3 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def cert163 : QuadCert 163 167 5 9 7056 46 (-1953125) 165 1 := id <| by
  unfold QuadCert PellCert ExcludesSq
  decide +kernel

def of_heegner (K : Type u) [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (d : ℕ) (hd : Heegner d) (a : K) (ha : a^2 = -(d : K)) : Witness K := id <| by
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact of_quadCert K hk 1 359 5 3 44 2 (125) 720 38 a ha cert1
  · exact of_quadCert K hk 2 71 3 3 26 2 (27) 286 24 a ha cert2
  · exact of_quadCert K hk 3 547 5 5 556 14 (-3125) 8750 216 a ha cert3
  · exact of_quadCert K hk 7 199 3 5 146 4 (-243) 7166 192 a ha cert7
  · exact of_quadCert K hk 11 191 3 3 47 1 (27) 27502 600 a ha cert11
  · exact of_quadCert K hk 19 43 3 5 110 4 (-243) 686 24 a ha cert19
  · exact of_quadCert K hk 43 11 7 3 170 8 (-343) 174 8 a ha cert43
  · exact of_quadCert K hk 67 599 11 3 798 4 (-1331) 601 3 a ha cert67
  · exact of_quadCert K hk 163 167 5 9 7056 46 (-1953125) 165 1 a ha cert163

end Stick

open OMA.S_mo_278866 NumberField
namespace Stick
universe u

def reduction
    (classify : ∀ (K : Type u) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ¬ IsTotallyReal K → IsPrincipalIdealRing (𝓞 K) →
        ∃ d : ℕ, Heegner d ∧ ∃ a : K, a^2 = -(d : K)) :
    type_of% @OMA.S_mo_278866.main.{u} := id <| by
  intro K _ _ hn
  change Witness K
  by_cases h : 2 < Module.finrank ℚ K
  · exact degree_gt_two K h
  by_cases ht : IsTotallyReal K
  · exact totally_real K hn
  by_cases hp : IsPrincipalIdealRing (𝓞 K)
  · have h2 : Module.finrank ℚ K = 2 := by omega
    obtain ⟨d, hd, a, ha⟩ := classify K h2 ht hp
    exact of_heegner K h2 d hd a ha
  exact of_not_pid K hp

end Stick

open NumberField Ideal IntermediateField
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
namespace Stick
universe u

variable (K : Type u) [Field K] [NumberField K]

def neg_integral_root (hK : Module.finrank ℚ K = 2) (ht : ¬ IsTotallyReal K) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : K, a ^ 2 = -(d : K) := by
  classical
  have hex : ∃ k : K →+* ℂ, k ≠ ComplexEmbedding.conjugate k := by
    by_contra! he
    apply ht
    constructor
    intro w
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.isReal_iff.mpr (he w.embedding).symm
  obtain ⟨k, hk⟩ := hex
  obtain ⟨σ, hσ, hσ2⟩ := quad_auto K hK
  have hke : k.comp σ.toRingEquiv.toRingHom = ComplexEmbedding.conjugate k := by
    have hne : k ≠ k.comp σ.toRingEquiv.toRingHom := by
      intro he
      apply hσ
      ext x
      exact k.injective (congrArg (fun f : K →+* ℂ => f x) he.symm)
    have he : ({k, ComplexEmbedding.conjugate k} : Finset (K →+* ℂ)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hk, NumberField.Embeddings.card, hK]
    have hmem : k.comp σ.toRingEquiv.toRingHom ∈
        ({k, ComplexEmbedding.conjugate k} : Finset (K →+* ℂ)) := he.symm ▸ Finset.mem_univ _
    exact (Finset.mem_insert.mp hmem).resolve_left hne.symm |> Finset.mem_singleton.mp
  obtain ⟨z, hz⟩ := separate_homs K
  let w := (z : K) - σ z
  have hw : IsIntegral ℤ w := (RingOfIntegers.isIntegral_coe z).sub
    ((RingOfIntegers.isIntegral_coe z).map σ)
  have hwσ : σ w = -w := by
    have hz2 : σ (σ z) = z := by
      change (σ * σ) z = _
      rw [← sq, hσ2]
      rfl
    rw [show σ w = _ from map_sub σ (z : K) (σ z), hz2, neg_sub]
  obtain ⟨n, hn⟩ := quad_fixed_int K hK σ hσ ⟨w^2, hw.pow 2⟩ (by
    change σ (w^2) = w^2
    rw [map_pow, hwσ, neg_sq])
  change (n : K) = w^2 at hn
  have hkz : k (σ z) = conj (k z) := congrArg (fun f : K →+* ℂ => f z) hke
  have hkw : k w ≠ 0 := by
    rw [show k w = _ from map_sub k (z : K) (σ z), hkz]
    exact sub_ne_zero.mpr fun h => hk (hz k _ h)
  have hk' : k (σ w) = conj (k w) := congrArg (fun f : K →+* ℂ => f w) hke
  have he : (-(n : ℂ)) = (Complex.normSq (k w) : ℂ) := by
    rw [← Complex.mul_conj, ← hk', hwσ, map_neg, ← map_intCast k, hn, map_pow, sq, mul_neg]
  have hn0 : n < 0 := id <| by
    have h := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.intCast_re, Complex.ofReal_re] at h
    have : (n : ℝ) < 0 := by linarith [Complex.normSq_pos.mpr hkw]
    exact_mod_cast this
  exact ⟨n.natAbs, Int.natAbs_pos.mpr hn0.ne, w, by
    rw [← hn, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hn0, Int.cast_neg, neg_neg]⟩

end Stick

namespace Stick
universe u

def squarefree_root (K : Type u) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (ht : ¬ IsTotallyReal K) :
    ∃ d : ℕ, Squarefree d ∧ ∃ a : K, a ^ 2 = -(d : K) := by
  classical
  have h := neg_integral_root K hK ht
  let d := Nat.find h
  obtain ⟨hd, a, ha⟩ := Nat.find_spec h
  refine ⟨d, ?_, a, ha⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdq
  obtain ⟨e, he⟩ := hdq
  change d = _ at he
  change 0 < d at hd
  change a^2 = -(d : K) at ha
  have hq' := hq
  have hq0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq'.ne_zero
  have he0 : 0 < e := Nat.pos_of_ne_zero fun he0 => (by simp [he0] at he; omega)
  have hse : e < d := id <| by
    rw [he]
    exact lt_mul_of_one_lt_left he0 (one_lt_mul_of_lt_of_le hq'.one_lt hq'.one_lt.le)
  apply hse.not_ge
  refine Nat.find_min' h ⟨he0, a/q, ?_⟩
  rw [div_pow, ha, he, Nat.cast_mul, Nat.cast_mul, sq, div_eq_iff (mul_ne_zero hq0 hq0)]
  ring

end Stick

open NumberField Ideal IntermediateField
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
namespace Stick
universe u
variable (K : Type u) [Field K] [NumberField K]

def prime_or_norm [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (hp : p.Prime) (h : ¬ Prime (p : 𝓞 K)) :
    ∃ z : 𝓞 K, (Algebra.norm ℤ z).natAbs = p := by
  by_contra! he
  have hn : (Algebra.norm ℤ (p : 𝓞 K)).natAbs = p^2 := by
    rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast]
  have hunit (z : 𝓞 K) : IsUnit z ↔ (Algebra.norm ℤ z).natAbs = 1 := id <| by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top]
  apply h
  apply irreducible_iff_prime.mp
  constructor
  · rw [hunit, hn]
    exact (one_lt_pow₀ hp.one_lt (by decide : (2 : ℕ) ≠ 0)).ne'
  intro a b hab
  rw [hab, map_mul, Int.natAbs_mul] at hn
  rw [hunit, hunit]
  obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow hp).mp
    (show (Algebra.norm ℤ a).natAbs ∣ p^2 from ⟨_, hn.symm⟩)
  interval_cases k
  · exact Or.inl (by simpa using heq)
  · exact (he a (by simpa using heq)).elim
  · right
    rw [heq] at hn
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hn, mul_one])

def neg_norm_form (hK : Module.finrank ℚ K = 2) {d : ℕ} (hs : Squarefree d)
    (w : K) (hw : w ^ 2 = -(d : K)) (z : 𝓞 K) :
    ∃ x y : ℤ, x^2 + (d : ℤ)*y^2 = 4*Algebra.norm ℤ z := by
  have hd : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  obtain ⟨σ, hσ, hσ2⟩ := quad_auto K hK
  have hσw := quad_neg_root K hK σ hσ hd w hw
  have hz2 : σ (σ z) = z := by
    change (σ * σ) z = _
    rw [← sq, hσ2]
    rfl
  have hiw : IsIntegral ℤ w := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hw]; exact (isIntegral_natCast d).neg)
  have hiz := RingOfIntegers.isIntegral_coe z
  have his := hiz.map σ
  obtain ⟨x, hx⟩ := quad_fixed_int K hK σ hσ
    ⟨↑z + σ z, hiz.add his⟩ (by
      change σ (↑z + σ z) = ↑z + σ z
      rw [map_add, hz2, add_comm])
  obtain ⟨t, ht⟩ := quad_fixed_int K hK σ hσ
    ⟨w * (↑z - σ z), hiw.mul (hiz.sub his)⟩ (by
      change σ (w * (↑z - σ z)) = w * (↑z - σ z)
      rw [map_mul, map_sub, hz2, hσw]
      ring)
  change (x : K) = ↑z + σ z at hx
  change (t : K) = w * (↑z - σ z) at ht
  have he : t^2 = (d : ℤ) * (4 * Algebra.norm ℤ z - x^2) := id <| by
    apply Int.cast_injective (α := K)
    push_cast
    rw [hx, ht, mul_pow, hw, quad_norm K hK σ hσ]
    ring
  have hs' : Squarefree (d : ℤ) := Int.squarefree_natAbs.mp (by simpa using hs)
  obtain ⟨y, hy⟩ := (hs'.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show (d : ℤ) ∣ t^2 from ⟨_, he⟩)
  rw [hy, mul_pow, sq (d : ℤ), mul_assoc] at he
  have h1 := mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) he
  exact ⟨x, y, by linarith⟩

def Rep (d p : ℕ) : Prop := ∃ x y : ℤ, y ≠ 0 ∧ x^2 + (d : ℤ)*y^2 = 4*p

def rep_of_not_prime [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    {p : ℕ} (hp : p.Prime) (h : ¬ Prime (p : 𝓞 K)) : Rep d p := by
  obtain ⟨z, hz⟩ := prime_or_norm K hK hp h
  obtain ⟨x, y, he⟩ := neg_norm_form K hK hs w hw z
  have hn : Algebra.norm ℤ z = p := by
    rcases Int.natAbs_eq_iff.mp hz with h | h
    · exact h
    have := hp.pos
    have hnonneg : 0 ≤ x^2 + (d : ℤ)*y^2 := by positivity
    omega
  rw [hn] at he
  refine ⟨x, y, ?_, he⟩
  rintro rfl
  norm_num at he
  have hsq : IsSquare (p : ℚ) := id <| by
    use (x : ℚ) / 2
    have he' : (x : ℚ)^2 = 4*p := by exact_mod_cast he
    linarith
  obtain ⟨t, ht⟩ := Rat.isSquare_natCast_iff.mp hsq
  have hdt : p ∣ t := hp.dvd_of_dvd_pow (n := 2) (by rw [sq, ← ht])
  exact Nat.squarefree_iff_prime_squarefree.mp hp.squarefree p hp
    (dvd_trans (mul_dvd_mul hdt hdt) (dvd_of_eq ht.symm))

def norm_of_divisible (hK : Module.finrank ℚ K = 2)
    (p : ℕ) (z : 𝓞 K) (h : (p : 𝓞 K) ∣ z) :
    p*p ∣ (Algebra.norm ℤ z).natAbs := id <| by
  have hd := map_dvd (Algebra.norm ℤ) h
  rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, sq, ← Nat.cast_mul] at hd
  exact Int.natCast_dvd.mp hd

def rep_ramified [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ d) : Rep d p := by
  apply rep_of_not_prime K hK hs w hw hp
  intro hp'
  let z : 𝓞 K := ⟨w, IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hw]; exact (isIntegral_natCast d).neg)⟩
  have hz : z^2 = -(d : 𝓞 K) := by
    apply RingOfIntegers.ext
    simpa using! hw
  have hz' := hp'.dvd_of_dvd_pow (show (p : 𝓞 K) ∣ z^2 from by
    rw [hz, dvd_neg]
    exact Nat.cast_dvd_cast hd)
  obtain ⟨σ, hσ, _⟩ := quad_auto K hK
  have hn : Algebra.norm ℤ z = d := id <| by
    apply Int.cast_injective (α := K)
    rw [quad_norm K hK σ hσ, Int.cast_natCast]
    change w * σ w = _
    rw [quad_neg_root K hK σ hσ (Nat.pos_of_ne_zero hs.ne_zero) w hw,
      mul_neg, ← sq, hw, neg_neg]
  have h := norm_of_divisible K hK p z hz'
  rw [hn, Int.natAbs_natCast] at h
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp h

def rep_pair [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    {p : ℕ} (hp : p.Prime) (A B c : ℕ) (he : A^2 + d * B^2 = 4*c)
    (hc : p ∣ c) (hA : ¬ p ∣ A) : Rep d p := by
  apply rep_of_not_prime K hK hs w hw hp
  intro hp'
  obtain ⟨σ, hσ, _⟩ := quad_auto K hK
  have hσw := quad_neg_root K hK σ hσ (Nat.pos_of_ne_zero hs.ne_zero) w hw
  let x := half K A B w
  let y := half K A B (-w)
  have hx : x+y = A := by unfold x y half; ring
  have hy : x*y = ((c : ℤ) : K) := by
    have he' : (A : K)^2 + d*(B : K)^2 = 4*c := by exact_mod_cast he
    unfold x y half
    rw [Int.cast_natCast]
    linear_combination he' / 4 - (B : K)^2 * hw / 4
  let a : 𝓞 K := ⟨x, integral_pair x y hx hy⟩
  let b : 𝓞 K := ⟨y, integral_pair y x ((add_comm _ _).trans hx) ((mul_comm _ _).trans hy)⟩
  have hab : a+b = (A : 𝓞 K) := by
    apply RingOfIntegers.ext
    simpa using! hx
  have hm : a*b = (c : 𝓞 K) := by
    apply RingOfIntegers.ext
    simpa using! hy
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hea : e a = b := by
    apply RingOfIntegers.ext
    change σ (half K A B w) = half K A B (-w)
    simp only [half, map_div₀, map_add, map_natCast, map_mul, hσw, map_ofNat]
  have heb : e b = a := by
    apply RingOfIntegers.ext
    change σ (half K A B (-w)) = half K A B w
    simp only [half, map_div₀, map_add, map_natCast, map_mul, hσw, map_neg, neg_neg, map_ofNat]
  have hdv : (p : 𝓞 K) ∣ A := id <| by
    rw [← hab]
    rcases hp'.dvd_or_dvd (show (p : 𝓞 K) ∣ a*b by rw [hm]; exact Nat.cast_dvd_cast hc)
      with h|h
    · exact dvd_add h (by simpa only [map_natCast, hea] using map_dvd e h)
    · exact dvd_add (by simpa only [map_natCast, heb] using map_dvd e h) h
  have h := norm_of_divisible K hK p _ hdv
  rw [Algebra.norm_natCast, RingOfIntegers.rank, hK, Int.natAbs_pow, Int.natAbs_natCast] at h
  exact hA (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p p) h))

def rep_two [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    (hd : d % 8 = 7) : Rep d 2 :=
  rep_pair K hK hs w hw Nat.prime_two 1 1 ((d+1)/4) (by norm_num; omega)
    (by omega) (by decide)

def rep_one_mod_four [IsPrincipalIdealRing (𝓞 K)] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    (hd : d % 4 = 1) : Rep d 2 := by
  apply rep_of_not_prime K hK hs w hw Nat.prime_two
  intro hp'
  let z : 𝓞 K := ⟨w, IsIntegral.of_pow (n := 2) (by decide)
    (by rw [hw]; exact (isIntegral_natCast d).neg)⟩
  have hz : z^2 = -(d : 𝓞 K) := by
    apply RingOfIntegers.ext
    simpa using! hw
  have hd' : 2 ∣ d+1 := by omega
  have he : (↑(2 : ℕ) : 𝓞 K) ∣ (1+z)^2 := by
    have h : (↑(2 : ℕ) : 𝓞 K) ∣ (↑(d+1) : 𝓞 K) := Nat.cast_dvd_cast hd'
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [show (1+z)^2 = ↑(2 : ℕ)*(1+z) - (d+1) by push_cast; linear_combination hz]
    exact dvd_sub (dvd_mul_right _ _) h
  have hz' := hp'.dvd_of_dvd_pow he
  obtain ⟨σ, hσ, _⟩ := quad_auto K hK
  have hn : Algebra.norm ℤ (1+z) = ↑(d+1 : ℕ) := by
    apply Int.cast_injective (α := K)
    rw [quad_norm K hK σ hσ, Int.cast_natCast]
    have hzw : ((1+z : 𝓞 K) : K) = 1+w := id <| by
      change algebraMap (𝓞 K) K (1+z) = _
      rw [map_add, map_one]; rfl
    rw [hzw, map_add, map_one, quad_neg_root K hK σ hσ (Nat.pos_of_ne_zero hs.ne_zero) w hw]
    push_cast
    linear_combination -hw
  have h := norm_of_divisible K hK 2 _ hz'
  rw [hn, Int.natAbs_natCast] at h
  omega

end Stick

open NumberField
noncomputable section
namespace Stick
universe u

def Rep.le {d p : ℕ} (h : Rep d p) : d ≤ 4*p := by
  obtain ⟨x, y, hy, he⟩ := h
  have hy' : 1 ≤ y^2 := id <| by
    rcases lt_or_gt_of_ne hy with h|h <;> nlinarith
  have h' : (d : ℤ) ≤ 4*p := by nlinarith [Nat.cast_nonneg (α := ℤ) d, sq_nonneg x]
  exact_mod_cast h'

def no_two {d : ℕ} (hd : 4 < d) (hd' : d < 7) (h : Rep d 2) : False := by
  obtain ⟨x, y, hy, he⟩ := h
  norm_num at he
  have hd4 : (5 : ℤ) ≤ d := by omega
  have hy' : y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have hys : y^2 = 1 := id <| by
    rcases lt_or_gt_of_ne hy with h|h <;> nlinarith
  rw [hys, mul_one] at he
  have hx : x^2 ≤ 3 := by omega
  have hx' : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hx1,hx2⟩ := hx'
  interval_cases x <;> norm_num at he <;> omega

variable (K : Type u) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]

def radicand_form (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K)) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ (d.Prime ∧ d % 8 = 3 ∧ 11 ≤ d) := by
  have h4 : ¬ 4 ∣ d := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have hd := Nat.pos_of_ne_zero hs.ne_zero
  have hf : Rep d 2 → d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 := by
    intro h
    have hl := h.le
    have he : ¬(4 < d ∧ d < 7) := fun ht => no_two ht.1 ht.2 h
    omega
  by_cases he : Rep d 2
  · tauto
  have he1 : ¬ 2 ∣ d := fun h => he (rep_ramified K hK hs w hw Nat.prime_two h)
  have he2 : d % 4 ≠ 1 := fun h => he (rep_one_mod_four K hK hs w hw h)
  have he3 : d % 8 ≠ 7 := fun h => he (rep_two K hK hs w hw h)
  have h8 : d % 8 = 3 := by omega
  by_cases h11 : 11 ≤ d
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, h8, h11⟩)))
    by_contra hn
    have hmin := Nat.minFac_sq_le_self hd hn
    have hmin' := (rep_ramified K hK hs w hw (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d)).le
    have h5 : 5 ≤ d.minFac := by
      have h19 : 19 ≤ d := id <| by
        by_contra hn'
        obtain rfl : d = 11 := by omega
        exact hn (by norm_num)
      omega
    nlinarith
  · omega

def rep_odd {p : ℕ} [Fact p.Prime] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    (hp2 : p ≠ 2) (t : ℕ) (ht : p ∣ t^2+d) : Rep d p := id <| by
  have hp : p.Prime := Fact.out
  by_cases hpd : p ∣ d
  · exact rep_ramified K hK hs w hw hp hpd
  refine rep_pair K hK hs w hw hp (2*t) 2 (t^2+d) (by ring) ht ?_
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact hpd ((Nat.dvd_add_right (dvd_pow h (by decide : 2 ≠ 0))).mp ht)

def rep_legendre {p : ℕ} [Fact p.Prime] (hK : Module.finrank ℚ K = 2)
    {d : ℕ} (hs : Squarefree d) (w : K) (hw : w ^ 2 = -(d : K))
    (hp2 : p ≠ 2) (ht : legendreSym p (-(d : ℤ)) = 1) : Rep d p := id <| by
  have h0 : (↑(-(d : ℤ)) : ZMod p) ≠ 0 := fun h =>
    one_ne_zero (ht.symm.trans ((legendreSym.eq_zero_iff p _).mpr h))
  obtain ⟨z, hz⟩ := (legendreSym.eq_one_iff p h0).mp ht
  apply rep_odd K hK hs w hw hp2 z.val
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val, sq,
    ← hz, Int.cast_neg, Int.cast_natCast, neg_add_cancel]

end Stick

open NumberField
noncomputable section
namespace Stick
universe u

def SplitsRepresented (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ t : ℕ, p ∣ t^2+d → Rep d p

def Allowed (p mask r : ℕ) := mask / 2^(r%p) % 2 = 1

def allowed_of_splits {d : ℕ} (h : SplitsRepresented d) (p m : ℕ)
    (hp : p.Prime) (h2 : p ≠ 2) (hle : 4*p < d)
    (test : ∀ r : Fin p, (∀ t : Fin (p/2+1), (t.val^2+r.val)%p ≠ 0) →
      m / 2^r.val % 2 = 1) : Allowed p m d := id <| by
  refine test ⟨d%p, Nat.mod_lt _ hp.pos⟩ ?_
  intro t eq
  apply hle.not_ge
  refine (h p hp h2 t.val (Nat.dvd_of_mod_eq_zero ?_)).le
  simpa only [Nat.add_mod_mod] using eq

def allow3 {d : ℕ} (h : SplitsRepresented d) (h' : 12 < d) : Allowed 3 2 d :=
  allowed_of_splits h 3 2 (by decide) (by decide) h' (by decide +kernel)

def allow5 {d : ℕ} (h : SplitsRepresented d) (h' : 20 < d) : Allowed 5 12 d :=
  allowed_of_splits h 5 12 (by decide) (by decide) h' (by decide +kernel)

def allow7 {d : ℕ} (h : SplitsRepresented d) (h' : 28 < d) : Allowed 7 22 d :=
  allowed_of_splits h 7 22 (by decide) (by decide) h' (by decide +kernel)

def allow11 {d : ℕ} (h : SplitsRepresented d) (h' : 44 < d) : Allowed 11 570 d :=
  allowed_of_splits h 11 570 (by decide) (by decide) h' (by decide +kernel)

def allow13 {d : ℕ} (h : SplitsRepresented d) (h' : 52 < d) : Allowed 13 2532 d :=
  allowed_of_splits h 13 2532 (by decide) (by decide) h' (by decide +kernel)

def allow17 {d : ℕ} (h : SplitsRepresented d) (h' : 68 < d) : Allowed 17 23784 d :=
  allowed_of_splits h 17 23784 (by decide) (by decide) h' (by decide +kernel)

def allow19 {d : ℕ} (h : SplitsRepresented d) (h' : 76 < d) : Allowed 19 199410 d :=
  allowed_of_splits h 19 199410 (by decide) (by decide) h' (by decide +kernel)

def allow23 {d : ℕ} (h : SplitsRepresented d) (h' : 92 < d) : Allowed 23 340830 d :=
  allowed_of_splits h 23 340830 (by decide) (by decide) h' (by decide +kernel)

def allow29 {d : ℕ} (h : SplitsRepresented d) (h' : 116 < d) : Allowed 29 204397836 d :=
  allowed_of_splits h 29 204397836 (by decide) (by decide) h' (by decide +kernel)

def allow31 {d : ℕ} (h : SplitsRepresented d) (h' : 124 < d) : Allowed 31 303908790 d :=
  allowed_of_splits h 31 303908790 (by decide) (by decide) h' (by decide +kernel)

def allow37 {d : ℕ} (h : SplitsRepresented d) (h' : 148 < d) : Allowed 37 41370444132 d :=
  allowed_of_splits h 37 41370444132 (by decide) (by decide) h' (by decide +kernel)

def BaseSieve (d : ℕ) : Prop :=
    Allowed 3 2 d ∧
    Allowed 5 12 d ∧
    Allowed 7 22 d

def RestSieve (d : ℕ) : Prop :=
    Allowed 11 570 d ∧
    Allowed 13 2532 d ∧
    Allowed 17 23784 d ∧
    Allowed 19 199410 d ∧
    Allowed 23 340830 d ∧
    Allowed 29 204397836 d ∧
    Allowed 31 303908790 d ∧
    Allowed 37 41370444132 d

def small_sieve : ∀ i : Fin 21, let d := 8*i.val+3
    d = 3 ∨ d = 11 ∨ d = 19 ∨ BaseSieve d → d = 3 ∨ d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163 := id <| by
  unfold BaseSieve Allowed
  decide +kernel

def base_sieve : ∀ i : Fin 105, let d := 8*i.val+3
    BaseSieve d → d = 43 ∨ d = 67 ∨ d = 163 ∨ d = 403 ∨ d = 547 ∨ d = 667 := id <| by
  unfold BaseSieve Allowed
  decide +kernel

def rest43 : ∀ i : Fin 84, let d := i.val*840+43
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def rest67 : ∀ i : Fin 84, let d := i.val*840+67
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def rest163 : ∀ i : Fin 84, let d := i.val*840+163
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def rest403 : ∀ i : Fin 84, let d := i.val*840+403
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def rest547 : ∀ i : Fin 84, let d := i.val*840+547
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def rest667 : ∀ i : Fin 84, let d := i.val*840+667
    163 < d → ¬ RestSieve d := id <| by
  unfold RestSieve Allowed
  decide +kernel

def sieve {d : ℕ} (hm : d % 8 = 3) (hlt : d < 70000) (h : SplitsRepresented d) :
    d = 3 ∨ d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨ d = 163 := by
  by_cases hd : d ≤ 163
  · have hi := small_sieve ⟨d/8, by omega⟩
    dsimp only at hi
    rw [show 8*(d/8)+3=d by omega] at hi
    apply hi
    by_cases h28 : d ≤ 28
    · by_cases he : d = 27
      · subst d
        have ha := allow3 h (by decide)
        exact False.elim ((by unfold Allowed; decide : ¬ Allowed 3 2 27) ha)
      omega
    exact Or.inr (Or.inr (Or.inr ⟨allow3 h (by omega), allow5 h (by omega), allow7 h (by omega)⟩))
  have hb : BaseSieve d := ⟨allow3 h (by omega), allow5 h (by omega), allow7 h (by omega)⟩
  have hr : RestSieve d := ⟨allow11 h (by omega), allow13 h (by omega), allow17 h (by omega), allow19 h (by omega), allow23 h (by omega), allow29 h (by omega), allow31 h (by omega), allow37 h (by omega)⟩
  have hm' : BaseSieve (d%840) := id <| by
    simpa only [BaseSieve, Allowed, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 840),
      Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 840), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 840)]
      using hb
  have hi := base_sieve ⟨d%840/8, by omega⟩
  dsimp only at hi
  rw [show 8 * (d%840/8) + 3 = d%840 by omega] at hi
  let q : Fin 84 := ⟨d/840, by omega⟩
  have hq : q.val = d/840 := rfl
  exfalso
  rcases hi hm' with he|he|he|he|he|he
  · have eh := rest43 q
    dsimp only at eh
    rw [show q.val*840+43=d by omega] at eh
    exact eh (by omega) hr
  · have eh := rest67 q
    dsimp only at eh
    rw [show q.val*840+67=d by omega] at eh
    exact eh (by omega) hr
  · have eh := rest163 q
    dsimp only at eh
    rw [show q.val*840+163=d by omega] at eh
    exact eh (by omega) hr
  · have eh := rest403 q
    dsimp only at eh
    rw [show q.val*840+403=d by omega] at eh
    exact eh (by omega) hr
  · have eh := rest547 q
    dsimp only at eh
    rw [show q.val*840+547=d by omega] at eh
    exact eh (by omega) hr
  · have eh := rest667 q
    dsimp only at eh
    rw [show q.val*840+667=d by omega] at eh
    exact eh (by omega) hr

end Stick

open NumberField
namespace Stick
universe u

def Bound : Prop := ∀ d : ℕ, d.Prime → d % 8 = 3 → 11 ≤ d → SplitsRepresented d → d < 70000

def classify_of_bound (hb : Bound) (K : Type u) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (ht : ¬ IsTotallyReal K) (hP : IsPrincipalIdealRing (𝓞 K)) :
    ∃ d : ℕ, Heegner d ∧ ∃ a : K, a^2 = -(d : K) := by
  obtain ⟨d, hs, w, hw⟩ := squarefree_root K hK ht
  refine ⟨d, ?_, w, hw⟩
  have h := radicand_form K hK hs w hw
  unfold Heegner
  rcases h with h | h | h | h | ⟨hp, hm, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hre : SplitsRepresented d := id <| by
    intro p hpp hp2 t htp
    have : Fact p.Prime := ⟨hpp⟩
    exact rep_odd K hK hs w hw hp2 t htp
  have hlt := hb d hp hm hd hre
  have hsieve := sieve hm hlt hre
  omega

def reduction_bound (hb : Bound) :
    type_of% @OMA.S_mo_278866.main.{u} :=
  reduction (classify_of_bound hb)

end Stick

open Real
noncomputable section
namespace LandauSiegel.Theorem8_2
open LandauSiegel.Theorem5_2 Stick

def split_point {d : ℕ} (hm : d % 8 = 3) (hre : SplitsRepresented d) (p : ℕ) (hp : p.Prime)
    (hk : kroneckerPrime (-(d:ℤ)) p = 1) :
    ∃ u v : ℤ, v ≠ 0 ∧ (LandauSiegel.Prop85.pt d u v).1 ^ 2 +
      (LandauSiegel.Prop85.pt d u v).2 ^ 2 = (p : ℝ) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he : ¬ Even (-(d : ℤ)) := not_even_neg_natCast (by rw [Nat.odd_iff]; omega)
    rw [kroneckerPrime, if_pos rfl, if_neg he] at hk
    split at hk <;> omega
  have : Fact p.Prime := ⟨hp⟩
  rw [Frob.kroneckerPrime_eq_legendreSym hp hp2] at hk
  have h0 : (↑(-(d : ℤ)) : ZMod p) ≠ 0 := fun h =>
    one_ne_zero (hk.symm.trans ((legendreSym.eq_zero_iff p _).mpr h))
  obtain ⟨z, hz⟩ := (legendreSym.eq_one_iff p h0).mp hk
  have htp : p ∣ z.val^2+d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val,
      sq, ← hz, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
  obtain ⟨x,y,hy,he⟩ := hre p hp hp2 _ htp
  have hd2 : (d : ℤ) % 2 = 1 := by omega
  have hm2 := congrArg (fun n : ℤ => n % 2) he
  change (x^2 + d*y^2) % 2 = (4*(p:ℤ)) % 2 at hm2
  rw [Int.add_emod, Int.mul_emod, hd2, one_mul, sq x, sq y, Int.mul_emod x x, Int.mul_emod y y] at hm2
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy' : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hdv : 2 ∣ x-y := id <| by
    rcases hx with hx|hx <;> rcases hy' with h|h <;>
      rw [hx, h] at hm2 <;> norm_num at hm2 <;> omega
  obtain ⟨u, hu⟩ := hdv
  refine ⟨u, y, hy, ?_⟩
  rw [LandauSiegel.Prop85.pt_sq]
  have hx' : (x:ℝ) - y = 2*u := by exact_mod_cast hu
  have he' : (x:ℝ)^2 + d*(y:ℝ)^2 = 4*p := by exact_mod_cast he
  rw [show (x:ℝ) = 2*u+y by linarith] at he'
  linarith

def choose_size (s : ℝ) (hs : 264 ≤ s) :
    ∃ N : ℕ, s^2 ≤ N ∧ s / π ≤ Real.log N ∧ Real.log N ≤ s / π + 1 := by
  let x := s / π
  have hx : 80 ≤ x := by
    rw [show x = s/π from rfl, le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have hx0 : 0 < x := by linarith
  have hsx : s ≤ 4*x := by
    have he : x * π = s := div_mul_cancel₀ _ Real.pi_pos.ne'
    nlinarith [Real.pi_lt_d4]
  have hs2 : s^2 ≤ Real.exp x := id <| by
    have h4 := Real.pow_div_factorial_le_exp x hx0.le 4
    norm_num at h4
    have h2 : 400 ≤ x^2 := by nlinarith
    have hbig := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    have h16 : s^2 ≤ (4*x)^2 := pow_le_pow_left₀ (by linarith) hsx 2
    nlinarith
  have he := Nat.le_ceil (Real.exp x)
  have hn : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) he
  refine ⟨⌈Real.exp x⌉₊, hs2.trans he, (Real.le_log_iff_exp_le hn).mpr he,
    (Real.log_le_iff_le_exp hn).mpr ?_⟩
  rw [Real.exp_add]
  have hu := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have hlo := exp_large hx
  change (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp x * Real.exp 1
  nlinarith [Real.exp_one_gt_d9]

def bound_of_estimate
    (h52 : ∀ {D : ℤ}, IsFundamentalDiscriminant D → ∀ {N : ℕ},
      Real.sqrt (absD D) ≤ (N : ℝ) → inertSum D N ≤ mainBound D N) : Stick.Bound := by
  intro d hp hm _ hre
  by_contra! hd
  have h4 : d % 4 = 3 := by omega
  have hs : Squarefree d := hp.squarefree
  have hD : IsFundamentalDiscriminant (-(d:ℤ)) :=
    ⟨by omega, by omega, Or.inl ⟨by omega, Int.squarefree_natAbs.mp (by simpa using hs)⟩⟩
  let s := Real.sqrt (d : ℝ)
  have hs2 : s^2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hsr : 264 ≤ s := by
    have h1 : (70000:ℝ) ≤ d := by exact_mod_cast hd
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  obtain ⟨N, hN, hst, hts⟩ := choose_size s hsr
  rw [hs2] at hN
  have hdN : d ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ N := by omega
  have hin := h52 hD (N := N) (by
    have hle : s ≤ (N:ℝ) := by nlinarith
    simpa [absD] using hle)
  rw [mainBound_neg] at hin
  have hsp := LandauSiegel.Prop85.split_sum_bound (by omega : 163 ≤ d) h4 hs
    (split_point hm hre) N
  have hid := primeSum_split_eq (by rw [Nat.odd_iff]; omega) hp hdN
  have hm1 : Real.log N - 2 ≤ primeSum (fun p => Real.log p / p) N := by
    have hv := TΛ_le_one N
    unfold TΛ PΛ at hv
    linarith [AΛ_ge_log N h1]
  have ht := (scaled_logs hsr hst hts).1
  have hm2 := mfun_le_log4 (x := 13 * Real.log N / 2) (by linarith)
  have hlog : Real.log d / d = 2 * Real.log s / s^2 := id <| by
    rw [hs2]
    unfold s
    rw [Real.log_sqrt (by positivity : 0 ≤ (d:ℝ))]
    ring
  have hf := final_analytic hsr hst hts
  unfold s at hf hlog
  linarith only [hf, hlog, hm2, hm1, hid, hsp, hin]

end LandauSiegel.Theorem8_2

open OMA.S_mo_278866

theorem OMA.solution : type_of% @OMA.S_mo_278866.main := by
  apply Stick.reduction_bound
  apply LandauSiegel.Theorem8_2.bound_of_estimate
  intro D hD N hN
  exact LandauSiegel.Theorem5_2.theorem_5_2 hD hN
