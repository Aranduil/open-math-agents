import OMAStatements.S_arxiv_2506_06463
import Mathlib
/- SPDX-License-Identifier: Apache-2.0
The lower bound and dimension two are adapted from @pmaster and @sonyafarmer54-art,
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2506.06463.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.06463.R1.H1.lean
The upper bound is split into the reducible contribution, irreducible exceptions, and
a uniform bound for a prescribed characteristic polynomial, following L. Blanchi.
-/
namespace OMA.R_arxiv_2506_06463_R3
open OMA.S_arxiv_2506_06463 Polynomial Filter

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ,
    (fun T : ℝ => (Nat.card {A : Matrix (Fin n) (Fin n) ℚ //
        (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ ¬Irreducible A.charpoly} : ℝ) - c * T^(n^2-n+1) * Real.log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
      ∀ {T : ℝ}, 2 ≤ T → (Nat.card {A : Matrix (Fin n) (Fin n) ℚ //
        (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ A.charpoly = f.map (Int.castRingHom ℚ)} : ℝ) ≤
        C * T^((n:ℝ)*(n-1)/2+ε)) →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      (OMA.S_arxiv_2506_06463.exceptionalCount n T : ℝ) ≤
        (Nat.card {A : Matrix (Fin n) (Fin n) ℚ //
        (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ ¬Irreducible A.charpoly} : ℝ) + K * T^(n^2-n+1)

def H3 : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
      ∀ {T : ℝ}, 2 ≤ T → (Nat.card {A : Matrix (Fin n) (Fin n) ℚ //
        (∀ i j, ∃ z : ℤ, A i j = z ∧ |(z : ℝ)| ≤ T) ∧ A.charpoly = f.map (Int.castRingHom ℚ)} : ℝ) ≤
        C * T^((n:ℝ)*(n-1)/2+ε)

theorem card_gal_le_factorial (q : ℚ[X]) : Nat.card q.Gal ≤ q.natDegree.factorial := by
  have : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  have h1 : Nat.card q.Gal ≤ Nat.card (Equiv.Perm (q.rootSet q.SplittingField)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective q q.SplittingField)
  rw [Nat.card_perm, Nat.card_coe_set_eq] at h1
  exact h1.trans (Nat.factorial_le (ncard_rootSet_le q _))
theorem card_gal_mul_le (f g : ℚ[X]) :
    Nat.card (f * g).Gal ≤ f.natDegree.factorial * g.natDegree.factorial := by
  have h1 : Nat.card (f * g).Gal ≤ Nat.card (f.Gal × g.Gal) :=
    Nat.card_le_card_of_injective _ (Gal.restrictProd_injective f g)
  rw [Nat.card_prod] at h1
  exact h1.trans (Nat.mul_le_mul (card_gal_le_factorial f) (card_gal_le_factorial g))
theorem factorial_mul_factorial_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.factorial * b.factorial < (a + b).factorial := by
  induction b, hb using Nat.le_induction with
  | base =>
    rw [Nat.factorial_one, mul_one, Nat.factorial_succ]
    exact lt_mul_of_one_lt_left (Nat.factorial_pos a) (by omega)
  | succ b hb ih =>
    calc a.factorial * (b + 1).factorial
        = (b + 1) * (a.factorial * b.factorial) := by rw [Nat.factorial_succ]; ring
      _ < (b + 1) * (a + b).factorial := mul_lt_mul_of_pos_left ih (Nat.succ_pos b)
      _ ≤ (a + b + 1) * (a + b).factorial :=
          Nat.mul_le_mul_right (a + b).factorial (by omega)
      _ = (a + (b + 1)).factorial := by rw [← add_assoc, Nat.factorial_succ]
theorem not_gal_equiv_perm_of_mul {n : ℕ} {f g : ℚ[X]} (hdeg : (f * g).natDegree = n)
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) :
    ¬ Nonempty ((f * g).Gal ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  have hcard : Nat.card (f * g).Gal = n.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hsum : f.natDegree + g.natDegree = n := by rw [← natDegree_mul hf0 hg0, hdeg]
  have hle := card_gal_mul_le f g
  have hlt := factorial_mul_factorial_lt hf hg
  rw [hsum] at hlt
  omega
theorem not_gal_equiv_perm_of_isRoot {n : ℕ} (hn : 2 ≤ n) {p : ℚ[X]} (hdeg : p.natDegree = n)
    {r : ℚ} (hr : p.IsRoot r) : ¬ Nonempty (p.Gal ≃* Equiv.Perm (Fin n)) := by
  rintro ⟨e⟩
  have hcard : Nat.card p.Gal = n.factorial := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
  have hfac : (X - C r) * (p /ₘ (X - C r)) = p := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hqdeg : (p /ₘ (X - C r)).natDegree = n - 1 := by
    rw [natDegree_divByMonic p (monic_X_sub_C r), natDegree_X_sub_C, hdeg]
  have hle : Nat.card p.Gal ≤ (n - 1).factorial := by
    have h := card_gal_mul_le (X - C r) (p /ₘ (X - C r))
    rwa [hfac, hqdeg, natDegree_X_sub_C, Nat.factorial_one, one_mul] at h
  have hlt : (n - 1).factorial < n.factorial := (Nat.factorial_lt (by omega)).mpr (by omega)
  omega
theorem exceptional_of_isRoot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {r : ℚ}
    (hr : (A.map (fun x : ℤ => (x : ℚ))).charpoly.IsRoot r) : Exceptional A := by
  have hdeg : (A.map (fun x : ℤ => (x : ℚ))).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact not_gal_equiv_perm_of_isRoot hn hdeg hr
theorem exceptional_of_int_isRoot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) {k : ℤ}
    (hk : A.charpoly.IsRoot k) : Exceptional A := by
  refine exceptional_of_isRoot hn A (r := (k : ℚ)) ?_
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  rw [hmap, IsRoot.def, eval_intCast_map, Int.cast_id, hk.eq_zero, map_zero]
theorem charpoly_isRoot_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) :
    A.charpoly.IsRoot k ↔ (Matrix.scalar (Fin n) k - A).det = 0 := by
  rw [IsRoot.def, Matrix.eval_charpoly]
theorem exceptional_of_det_eq_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (h : (Matrix.scalar (Fin n) k - A).det = 0) : Exceptional A :=
  exceptional_of_int_isRoot hn A ((charpoly_isRoot_iff A k).mpr h)
theorem exceptional_of_mulVec_eq {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (v : Fin n → ℤ) (hv : v ≠ 0) (h : A.mulVec v = k • v) : Exceptional A := by
  refine exceptional_of_det_eq_zero hn A k ?_
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h]
  ext i
  simp
theorem finite_box (n : ℕ) (T : ℝ) :
    {A : Matrix (Fin n) (Fin n) ℤ | ∀ i j, |(A i j : ℝ)| ≤ T}.Finite := by
  have hsub : {A : Matrix (Fin n) (Fin n) ℤ | ∀ i j, |(A i j : ℝ)| ≤ T} ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
        (fun _ : Fin n => Set.Icc (-⌈T⌉) ⌈T⌉)) := by
    intro A hA i _ j _
    have h := abs_le.mp (hA i j)
    have hT := Int.le_ceil T
    constructor
    · have h1 : ((-⌈T⌉ : ℤ) : ℝ) ≤ (A i j : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    · have h1 : (A i j : ℝ) ≤ ((⌈T⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast h1
  exact (Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset hsub
theorem card_intEigen_le_exceptionalCount {n : ℕ} (hn : 2 ≤ n) (T : ℝ) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} ≤ exceptionalCount n T := by
  unfold exceptionalCount
  have : Finite {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} :=
    ((finite_box n T).subset fun A h => h.1).to_subtype
  exact Nat.card_le_card_of_injective
    (fun A => ⟨A.1, A.2.1, by
      obtain ⟨k, hk⟩ := A.2.2
      exact exceptional_of_int_isRoot hn A.1 hk⟩)
    (fun A B h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h')
theorem isRoot_charpoly_add_scalar {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (hB : B.det = 0) : (B + Matrix.scalar (Fin n) k).charpoly.IsRoot k := by
  rw [charpoly_isRoot_iff]
  have h : Matrix.scalar (Fin n) k - (B + Matrix.scalar (Fin n) k) = -B := by abel
  rw [h, Matrix.det_neg, hB, mul_zero]
theorem shift_count {n : ℕ} (N : ℕ) (T : ℝ) (hN : (N : ℝ) ≤ T / 2) :
    (N + 1) * Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} ≤
      n * Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} := by
  have hfS : {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0}.Finite :=
    (finite_box n (T / 2)).subset fun B h => h.1
  have hfE : {A : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k}.Finite :=
    (finite_box n T).subset fun A h => h.1
  have hS : Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} = hfS.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfS]
    exact Nat.card_coe_set_eq {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0}
  have hE : Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} = hfE.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfE]
    exact Nat.card_coe_set_eq {A : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k}
  rw [hS, hE]
  let f : ℕ × Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ :=
    fun x => x.2 + Matrix.scalar (Fin n) (x.1 : ℤ)
  have hT2 : (0 : ℝ) ≤ T / 2 := le_trans (Nat.cast_nonneg N) hN
  have himg : (Finset.range (N + 1) ×ˢ hfS.toFinset).image f ⊆ hfE.toFinset := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hk, hB⟩ := Finset.mem_product.mp hx
    have hB' := hfS.mem_toFinset.mp hB
    refine hfE.mem_toFinset.mpr
      ⟨fun i j => ?_, (x.1 : ℤ), isRoot_charpoly_add_scalar x.2 x.1 hB'.2⟩
    have hk' : (x.1 : ℝ) ≤ T / 2 :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hN
    have hb := abs_le.mp (hB'.1 i j)
    have hentry : f x i j = x.2 i j + if i = j then (x.1 : ℤ) else 0 := by
      show (x.2 + Matrix.scalar (Fin n) (x.1 : ℤ)) i j = _
      rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hentry, Int.cast_add]
    have hδ : (0 : ℝ) ≤ ((if i = j then (x.1 : ℤ) else 0 : ℤ) : ℝ) ∧
        ((if i = j then (x.1 : ℤ) else 0 : ℤ) : ℝ) ≤ T / 2 := by
      split_ifs
      · exact ⟨by positivity, by exact_mod_cast hk'⟩
      · exact ⟨by simp, by simpa using hT2⟩
    exact abs_le.mpr ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1, hδ.2]⟩
  have hfib : ∀ A ∈ (Finset.range (N + 1) ×ˢ hfS.toFinset).image f,
      ((Finset.range (N + 1) ×ˢ hfS.toFinset).filter (fun x => f x = A)).card ≤ n := by
    intro A _
    have hroots : A.charpoly.roots.toFinset.card ≤ n :=
      calc A.charpoly.roots.toFinset.card ≤ Multiset.card A.charpoly.roots :=
            Multiset.toFinset_card_le _
        _ ≤ A.charpoly.natDegree := Polynomial.card_roots' _
        _ = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    refine (Finset.card_le_card_of_injOn (fun x => (x.1 : ℤ)) ?_ ?_).trans hroots
    · intro x hx
      obtain ⟨hxs, hxA⟩ := Finset.mem_filter.mp hx
      have hB' := hfS.mem_toFinset.mp (Finset.mem_product.mp hxs).2
      have hroot := isRoot_charpoly_add_scalar x.2 x.1 hB'.2
      rw [show x.2 + Matrix.scalar (Fin n) (x.1 : ℤ) = A from hxA] at hroot
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hroot)
    · intro x hx y hy hxy
      have hxA : x.2 + Matrix.scalar (Fin n) (x.1 : ℤ) = A := (Finset.mem_filter.mp hx).2
      have hyA : y.2 + Matrix.scalar (Fin n) (y.1 : ℤ) = A := (Finset.mem_filter.mp hy).2
      have hxy' : (x.1 : ℤ) = (y.1 : ℤ) := hxy
      have h1 : x.1 = y.1 := by exact_mod_cast hxy'
      have h2 := hxA.trans hyA.symm
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
  have h := Finset.card_le_mul_card_image (Finset.range (N + 1) ×ˢ hfS.toFinset) n hfib
  rw [Finset.card_product, Finset.card_range] at h
  exact h.trans (Nat.mul_le_mul_left n (Finset.card_le_card himg))
theorem lower_algebra (c T S E nR : ℝ) (m : ℕ) (F : ℝ) (hc : 0 < c) (hT4 : 4 ≤ T)
    (hn : 0 < nR) (hS0 : 0 ≤ S) (hS : c * ((T / 2) ^ m * Real.log (T / 2)) ≤ S)
    (hF : T / 2 ≤ F) (hshift : F * S ≤ nR * E) :
    c / (nR * 2 ^ (m + 2)) * (T ^ (m + 1) * Real.log T) ≤ E := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hlog : Real.log T / 2 ≤ Real.log (T / 2) := by
    rw [Real.log_div hTpos.ne' (by norm_num)]
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hW : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hP : T ^ (m + 1) = 2 ^ (m + 1) * (T / 2) ^ (m + 1) := by
    rw [← mul_pow]
    congr 1
    ring
  have hTm : (0 : ℝ) ≤ (T / 2) ^ m := by positivity
  have key : c * (T / 2) ^ (m + 1) * (Real.log T / 2) ≤ nR * E :=
    calc c * (T / 2) ^ (m + 1) * (Real.log T / 2)
        = T / 2 * (c * ((T / 2) ^ m * (Real.log T / 2))) := by ring
      _ ≤ T / 2 * (c * ((T / 2) ^ m * Real.log (T / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact mul_le_mul_of_nonneg_left hlog hTm
      _ ≤ T / 2 * S := mul_le_mul_of_nonneg_left hS (by linarith)
      _ ≤ F * S := mul_le_mul_of_nonneg_right hF hS0
      _ ≤ nR * E := hshift
  have hden : (0 : ℝ) < nR * 2 ^ (m + 2) := mul_pos hn (by positivity)
  have h2 : (2 : ℝ) ^ (m + 2) = 2 ^ (m + 1) * 2 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, hP, h2]
  have h3 := mul_le_mul_of_nonneg_left key (mul_pos hW (by norm_num : (0 : ℝ) < 2)).le
  nlinarith [h3]
theorem intEigen_lower_of_singular {n : ℕ} (hn : 2 ≤ n)
    (h : ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * (T ^ (n ^ 2 - n) * Real.log T) ≤
        (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ)) :
    ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * scale n T ≤
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) := by
  obtain ⟨c, T₀, hc, hT₀, hS⟩ := h
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨c / (n * 2 ^ (n ^ 2 - n + 2)), max (2 * T₀) 4,
    div_pos hc (mul_pos hnpos (by positivity)), lt_max_of_lt_right (by norm_num),
    fun T hT => ?_⟩
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : T₀ ≤ T / 2 := by linarith [le_max_left (2 * T₀) 4]
  have hshift : (((⌊T / 2⌋₊ : ℕ) : ℝ) + 1) *
      (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T / 2) ∧ B.det = 0} : ℝ) ≤
      n * (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) := by
    exact_mod_cast shift_count (n := n) ⌊T / 2⌋₊ T (Nat.floor_le (by linarith))
  exact lower_algebra c T _ _ n (n ^ 2 - n) _ hc hT4 hnpos (Nat.cast_nonneg _)
    (hS (T / 2) hT2) (Nat.lt_floor_add_one _).le hshift
theorem gal_equiv_perm_of_irreducible {p : ℚ[X]} (hirr : Irreducible p)
    (hdeg : p.natDegree = 2) : Nonempty (p.Gal ≃* Equiv.Perm (Fin 2)) := by
  have hdvd : 2 ∣ Nat.card p.Gal := by
    have h := Gal.prime_degree_dvd_card hirr (by rw [hdeg]; exact Nat.prime_two)
    rwa [hdeg] at h
  have hle : Nat.card p.Gal ≤ 2 := by
    have h := card_gal_le_factorial p
    rwa [hdeg, Nat.factorial_two] at h
  have hpos : 0 < Nat.card p.Gal := Nat.card_pos
  have hcard : Nat.card p.Gal = 2 := by omega
  have hperm : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_perm, Nat.card_fin, Nat.factorial_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨mulEquivOfPrimeCardEq hcard hperm⟩
theorem exists_int_root_of_exceptional (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : Exceptional A) :
    ∃ k : ℤ, A.charpoly.IsRoot k := by
  by_contra hno
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  have hdeg : (A.map (fun x : ℤ => (x : ℚ))).charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : (A.map (fun x : ℤ => (x : ℚ))).charpoly.Monic := Matrix.charpoly_monic _
  have hirr : Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly := by
    rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (le_of_eq hdeg.symm)
      (by rw [hdeg]; norm_num)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => hno ?_
    have hr' : (A.charpoly.map (Int.castRingHom ℚ)).IsRoot r := by
      rw [← hmap]
      exact (mem_roots hmonic.ne_zero).mp hr
    have haeval : aeval r A.charpoly = 0 := by
      rw [aeval_def, ← eval_map]
      exact hr'
    obtain ⟨k, hk⟩ := RingHom.mem_rangeS.mp
      (isInteger_of_is_root_of_monic (Matrix.charpoly_monic A) haeval)
    have hk' : (k : ℚ) = r := by simpa using hk
    have h4 := hr'.eq_zero
    rw [← hk', eval_intCast_map, Int.cast_id] at h4
    exact ⟨k, by simpa using h4⟩
  exact hA (gal_equiv_perm_of_irreducible hirr hdeg)
theorem isRoot_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) (k : ℤ) :
    A.charpoly.IsRoot k ↔ (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0 := by
  have h00 : (Matrix.scalar (Fin 2) k - A) 0 0 = k - A 0 0 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h11 : (Matrix.scalar (Fin 2) k - A) 1 1 = k - A 1 1 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h01 : (Matrix.scalar (Fin 2) k - A) 0 1 = -A 0 1 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide),
      zero_sub]
  have h10 : (Matrix.scalar (Fin 2) k - A) 1 0 = -A 1 0 := by
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide),
      zero_sub]
  rw [charpoly_isRoot_iff, Matrix.det_fin_two, h00, h11, h01, h10]
  constructor <;> intro h <;> linear_combination h
theorem int_bounds {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : -(N : ℤ) ≤ z ∧ z ≤ N := by omega
theorem exists_sign (b : ℤ) (m : ℕ) (h : b.natAbs = m) :
    ∃ s ∈ ({1, -1} : Finset ℤ), b = s * (m : ℤ) := by
  rcases Int.natAbs_eq b with hb | hb
  · exact ⟨1, by simp, by rw [one_mul, ← h]; exact hb⟩
  · exact ⟨-1, by simp, by rw [neg_one_mul, ← h]; exact hb⟩
theorem exists_four (p q b c : ℕ) (hp : 0 < p) (h : p * q = b * c) :
    ∃ x y z w : ℕ, p = x * y ∧ b = x * z ∧ c = y * w ∧ q = z * w := by
  obtain ⟨x, y, ⟨z, hz⟩, ⟨w, hw⟩, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul (Dvd.intro q h)
  refine ⟨x, y, z, w, hxy, hz, hw, ?_⟩
  subst hxy hz hw
  exact Nat.eq_of_mul_eq_mul_left hp (by rw [h]; ring)
theorem card_quad_le (M : ℕ) :
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
        t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)).card : ℝ) ≤
      2 * ((M : ℝ) ^ 2 * (1 + Real.log M)) := by
  have hnat : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
        t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)).card ≤
      2 * ∑ x ∈ Finset.Icc 1 M, M / x * (M / x) * x := by
    have hsub : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ M ∧ t.2.2.1 * t.2.2.2 ≤ M ∧
          t.1 * t.2.2.1 ≤ M ∧ t.2.1 * t.2.2.2 ≤ M)) ⊆
        (Finset.Icc 1 M).biUnion (fun x => ({x} : Finset ℕ) ×ˢ Finset.Icc 1 (M / x) ×ˢ
          Finset.Icc 1 (M / x) ×ˢ Finset.Icc 1 x) ∪
        (Finset.Icc 1 M).biUnion (fun w => Finset.Icc 1 w ×ˢ Finset.Icc 1 (M / w) ×ˢ
          Finset.Icc 1 (M / w) ×ˢ ({w} : Finset ℕ)) := by
      rintro ⟨x, y, z, w⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      obtain ⟨⟨⟨hx1, hxM⟩, ⟨hy1, hyM⟩, ⟨hz1, hzM⟩, hw1, hwM⟩, hxy, hzw, hxz, hyw⟩ := ht
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_singleton]
      rcases le_total w x with h | h
      · refine Or.inl ⟨x, ⟨hx1, hxM⟩, rfl, ⟨hy1, ?_⟩, ⟨hz1, ?_⟩, hw1, h⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hxy)
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hxz)
      · refine Or.inr ⟨w, ⟨hw1, hwM⟩, ⟨hx1, h⟩, ⟨hy1, ?_⟩, ⟨hz1, ?_⟩, rfl⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hyw
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr hzw
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [two_mul]
    refine Nat.add_le_add ?_ ?_
    · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => ?_)
      simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc, Nat.add_sub_cancel,
        one_mul]
      exact le_of_eq (by ring)
    · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
      simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc, Nat.add_sub_cancel,
        mul_one]
      exact le_of_eq (by ring)
  have hH : (∑ x ∈ Finset.Icc 1 M, ((x : ℝ))⁻¹) ≤ 1 + Real.log M := by
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hsum : ((∑ x ∈ Finset.Icc 1 M, M / x * (M / x) * x : ℕ) : ℝ) ≤
      (M : ℝ) ^ 2 * (1 + Real.log M) := by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun x _ => ?_ : ∀ x ∈ Finset.Icc 1 M,
      ((M / x * (M / x) * x : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 * (x : ℝ)⁻¹)).trans ?_
    · have hax : ((M / x : ℕ) : ℝ) * (x : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self M x
      have ha : ((M / x : ℕ) : ℝ) ≤ (M : ℝ) * (x : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
      have ha0 : (0 : ℝ) ≤ ((M / x : ℕ) : ℝ) := Nat.cast_nonneg _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_mul, Nat.cast_mul]
      calc ((M / x : ℕ) : ℝ) * ((M / x : ℕ) : ℝ) * (x : ℝ)
          = ((M / x : ℕ) : ℝ) * (((M / x : ℕ) : ℝ) * (x : ℝ)) := by ring
        _ ≤ ((M / x : ℕ) : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hax ha0
        _ ≤ (M : ℝ) * (x : ℝ)⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_right ha hM0
        _ = (M : ℝ) ^ 2 * (x : ℝ)⁻¹ := by ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith
theorem ncard_fin_two_le (N : ℕ) :
    Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
        ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ≤
      2 * (2 * N + 1) ^ 3 + (2 * N + 1) * 16 *
        ((Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ
          Finset.Icc 1 (3 * N)).filter
          (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ 3 * N ∧ t.2.2.1 * t.2.2.2 ≤ 3 * N ∧
            t.1 * t.2.2.1 ≤ 3 * N ∧ t.2.1 * t.2.2.2 ≤ 3 * N)).card := by
  set Q : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ Finset.Icc 1 (3 * N) ×ˢ
      Finset.Icc 1 (3 * N)).filter
      (fun t : ℕ × ℕ × ℕ × ℕ => t.1 * t.2.1 ≤ 3 * N ∧ t.2.2.1 * t.2.2.2 ≤ 3 * N ∧
        t.1 * t.2.2.1 ≤ 3 * N ∧ t.2.1 * t.2.2.2 ≤ 3 * N) with hQdef
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let S : Finset ℤ := {1, -1}
  let P₀ : Finset (Bool × ℤ × ℤ × ℤ) := Finset.univ ×ˢ I ×ˢ I ×ˢ I
  let g₀ : Bool × ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun ⟨β, a, e, d⟩ =>
    bif β then !![a, 0; e, d] else !![a, e; 0, d]
  let P : Finset ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)) := (I ×ˢ S ×ˢ S ×ˢ S ×ˢ S) ×ˢ Q
  let g : (ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun ⟨⟨a, sb, sc, sp, sq⟩, ⟨x, y, z, w⟩⟩ =>
      !![a, sb * ((x * z : ℕ) : ℤ); sc * ((y * w : ℕ) : ℤ),
        a + sp * ((x * y : ℕ) : ℤ) - sq * ((z * w : ℕ) : ℤ)]
  have hsub : {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ⊆
      g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
        g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ))) := by
    rintro A ⟨hbox, k, hk⟩
    have ha := int_bounds (hbox 0 0)
    have hb := int_bounds (hbox 0 1)
    have hc := int_bounds (hbox 1 0)
    have hd := int_bounds (hbox 1 1)
    have hIa : A 0 0 ∈ I := Finset.mem_Icc.mpr ha
    have hIb : A 0 1 ∈ I := Finset.mem_Icc.mpr hb
    have hIc : A 1 0 ∈ I := Finset.mem_Icc.mpr hc
    have hId : A 1 1 ∈ I := Finset.mem_Icc.mpr hd
    by_cases hbc : A 0 1 * A 1 0 = 0
    · left
      rcases mul_eq_zero.mp hbc with h | h
      · refine ⟨(true, A 0 0, A 1 0, A 1 1), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hIa, Finset.mem_product.mpr ⟨hIc, hId⟩⟩⟩)
        · ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · exact h.symm
          · rfl
          · rfl
      · refine ⟨(false, A 0 0, A 0 1, A 1 1), ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hIa, Finset.mem_product.mpr ⟨hIb, hId⟩⟩⟩)
        · ext i j
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · exact h.symm
          · rfl
    · right
      have hb0 : A 0 1 ≠ 0 := left_ne_zero_of_mul hbc
      have hc0 : A 1 0 ≠ 0 := right_ne_zero_of_mul hbc
      have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
      have hnat : (k - A 0 0).natAbs * (k - A 1 1).natAbs =
          (A 0 1).natAbs * (A 1 0).natAbs := by
        rw [← Int.natAbs_mul, ← Int.natAbs_mul, hk]
      have hp0 : 0 < (k - A 0 0).natAbs := by
        refine Int.natAbs_pos.mpr fun h0 => hbc ?_
        rw [← hk, h0, zero_mul]
      obtain ⟨x, y, z, w, hp, hbx, hcy, hq⟩ := exists_four _ _ _ _ hp0 hnat
      have h1 : (A 1 1 - A 0 0) ^ 2 ≤ 4 * (N : ℤ) ^ 2 := by
        nlinarith [mul_nonneg
          (by linarith [ha.1, ha.2, hd.1, hd.2] : (0 : ℤ) ≤ 2 * N - (A 1 1 - A 0 0))
          (by linarith [ha.1, ha.2, hd.1, hd.2] : (0 : ℤ) ≤ 2 * N + (A 1 1 - A 0 0))]
      have h2 : A 0 1 * A 1 0 ≤ (N : ℤ) ^ 2 := by
        nlinarith [mul_nonneg (by linarith [hb.2] : (0 : ℤ) ≤ N - A 0 1)
            (by linarith [hc.1] : (0 : ℤ) ≤ N + A 1 0),
          mul_nonneg (by linarith [hb.1] : (0 : ℤ) ≤ N + A 0 1)
            (by linarith [hc.2] : (0 : ℤ) ≤ N - A 1 0)]
      have h3 : (k - A 0 0) ^ 2 + (k - A 1 1) ^ 2 =
          (A 1 1 - A 0 0) ^ 2 + 2 * (A 0 1 * A 1 0) := by
        rw [← hk]
        ring
      have hp2 : (k - A 0 0) ^ 2 ≤ (3 * (N : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg (k - A 1 1), sq_nonneg (N : ℤ)]
      have hq2 : (k - A 1 1) ^ 2 ≤ (3 * (N : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg (k - A 0 0), sq_nonneg (N : ℤ)]
      have hpN : (k - A 0 0).natAbs ≤ 3 * N := by
        have h := abs_le_of_sq_le_sq hp2 (by linarith)
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      have hqN : (k - A 1 1).natAbs ≤ 3 * N := by
        have h := abs_le_of_sq_le_sq hq2 (by linarith)
        rw [Int.abs_eq_natAbs] at h
        exact_mod_cast h
      have hxy : x * y ≤ 3 * N := by rw [← hp]; exact hpN
      have hzw : z * w ≤ 3 * N := by rw [← hq]; exact hqN
      have hxz : x * z ≤ N := by rw [← hbx]; exact hbox 0 1
      have hyw : y * w ≤ N := by rw [← hcy]; exact hbox 1 0
      have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [zero_mul, Int.natAbs_eq_zero] at hbx
        exact hb0 hbx)
      have hz1 : 1 ≤ z := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero, Int.natAbs_eq_zero] at hbx
        exact hb0 hbx)
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [zero_mul, Int.natAbs_eq_zero] at hcy
        exact hc0 hcy)
      have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (by
        rintro rfl
        rw [mul_zero, Int.natAbs_eq_zero] at hcy
        exact hc0 hcy)
      have hxN : x ≤ 3 * N := by linarith [Nat.mul_le_mul_left x hz1]
      have hzN : z ≤ 3 * N := by linarith [Nat.mul_le_mul_right z hx1]
      have hyN : y ≤ 3 * N := by linarith [Nat.mul_le_mul_left y hw1]
      have hwN : w ≤ 3 * N := by linarith [Nat.mul_le_mul_right w hy1]
      have hxz3 : x * z ≤ 3 * N := by linarith
      have hyw3 : y * w ≤ 3 * N := by linarith
      obtain ⟨sb, hsb, hb'⟩ := exists_sign (A 0 1) (x * z) hbx
      obtain ⟨sc, hsc, hc'⟩ := exists_sign (A 1 0) (y * w) hcy
      obtain ⟨sp, hsp, hp'⟩ := exists_sign (k - A 0 0) (x * y) hp
      obtain ⟨sq, hsq, hq'⟩ := exists_sign (k - A 1 1) (z * w) hq
      refine ⟨((A 0 0, sb, sc, sp, sq), (x, y, z, w)), ?_, ?_⟩
      · have hQ : (x, y, z, w) ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyN⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz1, hzN⟩,
              Finset.mem_Icc.mpr ⟨hw1, hwN⟩⟩⟩⟩, hxy, hzw, hxz3, hyw3⟩
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hIa,
          Finset.mem_product.mpr ⟨hsb, Finset.mem_product.mpr ⟨hsc,
            Finset.mem_product.mpr ⟨hsp, hsq⟩⟩⟩⟩, hQ⟩)
      · ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact hb'.symm
        · exact hc'.symm
        · show A 0 0 + sp * ((x * y : ℕ) : ℤ) - sq * ((z * w : ℕ) : ℤ) = A 1 1
          linarith
  have hfin : (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
      g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).Finite :=
    ((Finset.finite_toSet P₀).image g₀).union ((Finset.finite_toSet P).image g)
  have hI : I.card = 2 * N + 1 := by
    show (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1
    rw [Int.card_Icc]
    omega
  have hS : S.card = 2 := rfl
  have hP₀ : P₀.card = 2 * ((2 * N + 1) * ((2 * N + 1) * (2 * N + 1))) := by
    show (Finset.univ ×ˢ I ×ˢ I ×ˢ I : Finset (Bool × ℤ × ℤ × ℤ)).card = _
    rw [Finset.card_product, Finset.card_product, Finset.card_product, hI, Finset.card_univ,
      Fintype.card_bool]
  have hP : P.card = (2 * N + 1) * (2 * (2 * (2 * 2))) * Q.card := by
    show ((I ×ˢ S ×ˢ S ×ˢ S ×ˢ S) ×ˢ Q).card = _
    rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_product, hI, hS]
  have hle : Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} ≤ P₀.card + P.card :=
    calc Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ N) ∧
          ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0}
        ≤ (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ)) ∪
          g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (g₀ '' (P₀ : Set (Bool × ℤ × ℤ × ℤ))).ncard +
          (g '' (P : Set ((ℤ × ℤ × ℤ × ℤ × ℤ) × (ℕ × ℕ × ℕ × ℕ)))).ncard :=
          Set.ncard_union_le _ _
      _ ≤ P₀.card + P.card := Nat.add_le_add
          ((Set.ncard_image_le (Finset.finite_toSet P₀)).trans (Set.ncard_coe_finset P₀).le)
          ((Set.ncard_image_le (Finset.finite_toSet P)).trans (Set.ncard_coe_finset P).le)
  rw [hP₀, hP] at hle
  linarith
theorem real_bound (T : ℝ) (N : ℕ) (hT : 3 ≤ T) (hN1 : 1 ≤ N) (hNT : (N : ℝ) ≤ T) (q : ℝ)
    (hq : q ≤ 2 * (((3 * N : ℕ) : ℝ) ^ 2 * (1 + Real.log ((3 * N : ℕ) : ℝ)))) :
    2 * (2 * (N : ℝ) + 1) ^ 3 + (2 * (N : ℝ) + 1) * 16 * q ≤
      2646 * (T ^ 3 * Real.log T) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hT0 : (0 : ℝ) < T := by linarith
  have hm : ((3 * N : ℕ) : ℝ) = 3 * (N : ℝ) := by
    push_cast
    ring
  rw [hm] at hq
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_three.le
  have hL3 : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL1 : 1 ≤ Real.log T := hlog3.trans hL3
  have hlm : Real.log (3 * (N : ℝ)) ≤ 2 * Real.log T := by
    have h1 : Real.log (3 * (N : ℝ)) ≤ Real.log (3 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne'] at h1
    linarith
  have hlm0 : 0 ≤ Real.log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hm2 : (3 * (N : ℝ)) ^ 2 ≤ 9 * T ^ 2 := by nlinarith
  have hB : (3 * (N : ℝ)) ^ 2 * (1 + Real.log (3 * (N : ℝ))) ≤
      9 * T ^ 2 * (3 * Real.log T) :=
    mul_le_mul hm2 (by linarith) (by linarith) (by positivity)
  have hTL : 0 ≤ T ^ 2 * Real.log T := mul_nonneg (by positivity) (by linarith)
  have hq' : q ≤ 54 * (T ^ 2 * Real.log T) := by linarith
  have hA1 : (2 * (N : ℝ) + 1) ^ 3 ≤ (3 * T) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hA2 : (2 * (N : ℝ) + 1) * 16 * q ≤ 3 * T * 16 * (54 * (T ^ 2 * Real.log T)) :=
    calc (2 * (N : ℝ) + 1) * 16 * q
        ≤ (2 * (N : ℝ) + 1) * 16 * (54 * (T ^ 2 * Real.log T)) :=
          mul_le_mul_of_nonneg_left hq' (by linarith)
      _ ≤ 3 * T * 16 * (54 * (T ^ 2 * Real.log T)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hT3 : T ^ 3 ≤ T ^ 3 * Real.log T := le_mul_of_one_le_right (by positivity) hL1
  nlinarith [hA1, hA2, hT3]
theorem upper_bound_two :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount 2 T : ℝ) ≤ C * scale 2 T := by
  refine ⟨2646, 3, by norm_num, by norm_num, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hNT : ((⌊T⌋₊ : ℕ) : ℝ) ≤ T := Nat.floor_le hT0
  have hN1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hfinE : {A : Matrix (Fin 2) (Fin 2) ℤ | (∀ i j, (A i j).natAbs ≤ ⌊T⌋₊) ∧
      ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0}.Finite := by
    refine (finite_box 2 ((⌊T⌋₊ : ℕ) : ℝ)).subset fun A hA i j => ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hA.1 i j
  have h1 : exceptionalCount 2 T ≤ Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ |
      (∀ i j, (A i j).natAbs ≤ ⌊T⌋₊) ∧
        ∃ k : ℤ, (k - A 0 0) * (k - A 1 1) = A 0 1 * A 1 0} := by
    have he : exceptionalCount 2 T = Set.ncard {A : Matrix (Fin 2) (Fin 2) ℤ |
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} :=
      Nat.card_coe_set_eq {A : Matrix (Fin 2) (Fin 2) ℤ |
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A}
    rw [he]
    refine Set.ncard_le_ncard (fun A hA => ⟨fun i j => ?_, ?_⟩) hfinE
    · refine Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hA.1 i j
    · obtain ⟨k, hk⟩ := exists_int_root_of_exceptional A hA.2
      exact ⟨k, (isRoot_charpoly_fin_two A k).mp hk⟩
  have hcast := (Nat.cast_le (α := ℝ)).mpr (h1.trans (ncard_fin_two_le ⌊T⌋₊))
  push_cast at hcast
  have hb := real_bound T ⌊T⌋₊ hT hN1 hNT _ (card_quad_le (3 * ⌊T⌋₊))
  have hscale : scale 2 T = T ^ 3 * Real.log T := by
    unfold scale
    norm_num
  rw [hscale]
  linarith
end OMA.R_arxiv_2506_06463_R3

theorem OMA.katz_totient_sum (D : ℕ) :
    ∑ d ∈ Finset.Ioc 0 D, Nat.totient d * (D / d) = ∑ e ∈ Finset.Ioc 0 D, e := by
  have h1 : ∀ e ∈ Finset.Ioc 0 D,
      ∑ d ∈ (Finset.Ioc 0 D).filter (· ∣ e), Nat.totient d = e := by
    intro e he
    rw [Finset.mem_Ioc] at he
    have h2 : (Finset.Ioc 0 D).filter (· ∣ e) = e.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd he.1, (Nat.le_of_dvd he.1 hd).trans he.2⟩, hd⟩
    rw [h2, Nat.sum_totient]
  calc ∑ d ∈ Finset.Ioc 0 D, Nat.totient d * (D / d)
      = ∑ d ∈ Finset.Ioc 0 D, ∑ e ∈ (Finset.Ioc 0 D).filter (d ∣ ·), Nat.totient d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ = ∑ e ∈ Finset.Ioc 0 D, ∑ d ∈ (Finset.Ioc 0 D).filter (· ∣ e), Nat.totient d := by
        refine Finset.sum_comm' fun d e => ?_
        simp only [Finset.mem_filter]
        tauto
    _ = ∑ e ∈ Finset.Ioc 0 D, e := Finset.sum_congr rfl h1
theorem OMA.katz_gauss (D : ℕ) : ∑ e ∈ Finset.Ioc 0 D, (e : ℝ) = (D : ℝ) * (D + 1) / 2 := by
  induction D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih]
    push_cast
    ring
theorem OMA.katz_avg (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) + 1) / 2 ≤ ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d := by
  have h1 := OMA.katz_totient_sum D
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (D : ℝ) * (((D : ℝ) + 1) / 2) ≤
      (D : ℝ) * ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d := by
    have h3 : (D : ℝ) * (((D : ℝ) + 1) / 2) =
        ∑ d ∈ Finset.Ioc 0 D, ((Nat.totient d * (D / d) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, h1, Nat.cast_sum, OMA.katz_gauss]
      ring
    rw [h3, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have h4 : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := Nat.cast_div_le
    rw [Nat.cast_mul]
    calc (Nat.totient d : ℝ) * ((D / d : ℕ) : ℝ)
        ≤ (Nat.totient d : ℝ) * ((D : ℝ) / d) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = (D : ℝ) * ((Nat.totient d : ℝ) / d) := by ring
  exact le_of_mul_le_mul_left h2 hDpos
theorem OMA.katz_density (D : ℕ) (hD : 1 ≤ D) :
    Real.log D / 2 ≤ ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
  have key : ∀ D : ℕ, 1 ≤ D →
      (∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d) / D + Real.log D / 2 ≤
        ∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := by
    intro D hD
    induction D, hD using Nat.le_induction with
    | base =>
      rw [show Finset.Ioc 0 1 = {1} by decide]
      simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), Finset.sum_Ioc_succ_top (Nat.zero_le n)]
      have hA := OMA.katz_avg n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ 1 / n := by
        rw [← Real.log_div hn1.ne' hnpos.ne']
        have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
        have e : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by
          push_cast
          field_simp
          ring
        linarith
      have h5 : (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / ((n + 1 : ℕ) : ℝ) + 1 / (2 * n) ≤
          (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / n := by
        rw [div_add_div _ _ hn1.ne' (by positivity), div_le_div_iff₀ (by positivity) hnpos]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hA hnpos.le, mul_pos hnpos hnpos]
      have h6 : (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d +
            (Nat.totient (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) =
          (∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d) / ((n + 1 : ℕ) : ℝ) +
            (Nat.totient (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        field_simp
      have h8 : 1 / (2 * (n : ℝ)) = (1 / n) / 2 := by ring
      rw [h6]
      linarith
  have h := key D hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h9 : 0 ≤ (∑ d ∈ Finset.Ioc 0 D, (Nat.totient d : ℝ) / d) / D := by positivity
  linarith
theorem OMA.katz_unique (k M : ℕ) (hk : 1 ≤ k) (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hoff : ∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |B r j.succ| ≤ (M : ℤ))
    (hdiag : ∀ j : Fin k, (k : ℤ) * M - M < B j.succ j.succ)
    (d d' : ℕ) (a a' : Fin k → ℕ)
    (h1 : ∀ r, (d : ℤ) * B r 0 = ∑ j : Fin k, (a j : ℤ) * B r j.succ)
    (h2 : ∀ r, (d' : ℤ) * B r 0 = ∑ j : Fin k, (a' j : ℤ) * B r j.succ) :
    ∀ j, (d' : ℤ) * a j = d * a' j := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin k) (Fin k) ℤ, ∀ i j, N i j = B i.succ j.succ :=
    ⟨Matrix.of (fun i j => B i.succ j.succ), fun _ _ => rfl⟩
  have hdet : N.det ≠ 0 := by
    intro h0
    have hreal : (N.map (fun x : ℤ => (x : ℝ))).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro i
      simp only [Matrix.map_apply, hN, Real.norm_eq_abs]
      have hd := hdiag i
      have hsum : ∑ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)| ≤
          ((k - 1 : ℕ) : ℝ) * M := by
        have h3 : ∀ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)| ≤ (M : ℝ) := by
          intro j hj
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          have := hoff i.succ j (fun h => hji (Fin.succ_injective _ h))
          exact_mod_cast this
        have h4 := Finset.sum_le_card_nsmul _ _ _ h3
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h4
        exact h4
      have hd' : ((k - 1 : ℕ) : ℝ) * M < ((B i.succ i.succ : ℤ) : ℝ) := by
        have h5 : (k : ℝ) * M - M < ((B i.succ i.succ : ℤ) : ℝ) := by exact_mod_cast hd
        rw [Nat.cast_sub hk]
        push_cast
        linarith
      calc ∑ j ∈ Finset.univ.erase i, |((B i.succ j.succ : ℤ) : ℝ)|
          ≤ ((k - 1 : ℕ) : ℝ) * M := hsum
        _ < ((B i.succ i.succ : ℤ) : ℝ) := hd'
        _ ≤ |((B i.succ i.succ : ℤ) : ℝ)| := le_abs_self _
    apply hreal
    rw [← Int.cast_det, h0, Int.cast_zero]
  have hv : Matrix.mulVec N (fun j => (d' : ℤ) * a j - d * a' j) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hN, Pi.zero_apply]
    have e1 := h1 i.succ
    have e2 := h2 i.succ
    calc ∑ j, B i.succ j.succ * ((d' : ℤ) * a j - d * a' j)
        = (d' : ℤ) * ∑ j, (a j : ℤ) * B i.succ j.succ -
            d * ∑ j, (a' j : ℤ) * B i.succ j.succ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [← e1, ← e2]; ring
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  intro j
  have h6 := congrFun hzero j
  simp only [Pi.zero_apply] at h6
  linarith
theorem OMA.katz_family (k M : ℕ) (hk : 1 ≤ k) (d : ℕ) (a : Fin k → ℕ) :
    ∃ S : Finset (Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ),
      1 ≤ d → d ≤ M → (∀ j, a j < d) →
      ((M + 1) ^ k / d) ^ (k + 1) ≤ S.card ∧
      ∀ B ∈ S,
        (∀ r, (d : ℤ) * B r 0 = ∑ j : Fin k, (a j : ℤ) * B r j.succ) ∧
        (∀ r i, |B r i| ≤ ((k * (k + 2) * M : ℕ) : ℤ)) ∧
        (∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |B r j.succ| ≤ (M : ℤ)) ∧
        (∀ j : Fin k, (k : ℤ) * M - M < B j.succ j.succ) := by
  classical
  by_cases hcond : 1 ≤ d ∧ d ≤ M ∧ ∀ j, a j < d
  swap
  · exact ⟨∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hcond⟩
  obtain ⟨hd, hdM, ha⟩ := hcond
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Q, hQmem, hQ⟩ : ∃ Q : Finset (Fin k → ℕ), (∀ z ∈ Q, ∀ j, z j ≤ M) ∧
      Q.card = (M + 1) ^ k := by
    refine ⟨Fintype.piFinset (fun _ => Finset.range (M + 1)), ?_, ?_⟩
    · intro z hz j
      have := Fintype.mem_piFinset.1 hz j
      rw [Finset.mem_range] at this
      omega
    · rw [Fintype.card_piFinset]
      simp
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Q) (t := (Finset.univ : Finset (ZMod d)))
    (f := fun z => ((∑ j, a j * z j : ℕ) : ZMod d)) (n := (M + 1) ^ k / d)
    (fun z _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ, ZMod.card, hQ]; exact Nat.mul_div_le _ _)
  have hdle : d ≤ (M + 1) ^ k := by
    calc d ≤ M + 1 := by omega
      _ = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hPpos : 0 < (Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ)).card :=
    lt_of_lt_of_le (Nat.div_pos hdle (by omega)) hρ
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.1 hPpos
  obtain ⟨cN, hc1, hc2, hdc⟩ : ∃ cN : ℕ, k * M < cN ∧ cN ≤ k * M + d ∧ d ∣ cN := by
    refine ⟨d * (k * M / d + 1), Nat.lt_mul_div_succ _ (by omega), ?_, dvd_mul_right _ _⟩
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (k + 1) → (Fin k → ℕ) → Fin k → ℤ, ∀ r z j,
      Y r z j = (z j : ℤ) - (z₀ j : ℤ) + (if j.succ = r then (cN : ℤ) else 0) :=
    ⟨fun r z j => (z j : ℤ) - (z₀ j : ℤ) + (if j.succ = r then (cN : ℤ) else 0),
      fun _ _ _ => rfl⟩
  obtain ⟨mk, hmk0, hmks⟩ : ∃ mk : (Fin (k + 1) → (Fin k → ℕ)) →
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      (∀ g r, mk g r 0 = (∑ j, (a j : ℤ) * Y r (g r) j) / (d : ℤ)) ∧
      (∀ g r (j : Fin k), mk g r j.succ = Y r (g r) j) :=
    ⟨fun g => Matrix.of (fun r =>
      (Fin.cons ((∑ j, (a j : ℤ) * Y r (g r) j) / (d : ℤ)) (Y r (g r)) : Fin (k + 1) → ℤ)),
      fun g r => rfl, fun g r j => rfl⟩
  have hz₀M : ∀ j, z₀ j ≤ M := hQmem z₀ (Finset.mem_filter.1 hz₀).1
  have hdvd : ∀ z ∈ Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ), ∀ r,
      (d : ℤ) ∣ ∑ j, (a j : ℤ) * Y r z j := by
    intro z hz r
    have e1 : ((∑ j, a j * z j : ℕ) : ZMod d) = ((∑ j, a j * z₀ j : ℕ) : ZMod d) := by
      rw [(Finset.mem_filter.1 hz).2, (Finset.mem_filter.1 hz₀).2]
    have e2 : (d : ℤ) ∣ ((∑ j, a j * z j : ℕ) : ℤ) - ((∑ j, a j * z₀ j : ℕ) : ℤ) :=
      Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 e1).symm
    have e3 : ∑ j, (a j : ℤ) * Y r z j =
        (((∑ j, a j * z j : ℕ) : ℤ) - ((∑ j, a j * z₀ j : ℕ) : ℤ)) +
          ∑ j, (a j : ℤ) * (if j.succ = r then (cN : ℤ) else 0) := by
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hY]; ring
    rw [e3]
    refine dvd_add e2 (Finset.dvd_sum fun j _ => ?_)
    split_ifs
    · exact Dvd.dvd.mul_left (by exact_mod_cast hdc) _
    · simp
  have hYoff : ∀ z ∈ Q, ∀ (r : Fin (k + 1)) (j : Fin k), j.succ ≠ r → |Y r z j| ≤ (M : ℤ) := by
    intro z hz r j hjr
    have h1 := hQmem z hz j
    have h2 := hz₀M j
    rw [hY, if_neg hjr, abs_le]
    constructor <;> omega
  have hYall : ∀ z ∈ Q, ∀ (r : Fin (k + 1)) (j : Fin k),
      |Y r z j| ≤ (((k + 2) * M : ℕ) : ℤ) := by
    intro z hz r j
    have h1 := hQmem z hz j
    have h2 := hz₀M j
    have h3 : ((k * M : ℕ) : ℤ) = (k : ℤ) * M := by push_cast; ring
    have h4 : (((k + 2) * M : ℕ) : ℤ) = (k : ℤ) * M + 2 * M := by push_cast; ring
    rw [hY, h4, abs_le]
    split_ifs <;> constructor <;> nlinarith [h3, hc2, hdM, h1, h2]
  refine ⟨(Fintype.piFinset (fun _ : Fin (k + 1) =>
    Q.filter (fun z => ((∑ j, a j * z j : ℕ) : ZMod d) = ρ))).image mk, fun _ _ _ => ⟨?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    · exact Nat.pow_le_pow_left hρ _
    · intro g hg g' hg' h
      funext r j
      have h1 := congrFun (congrFun h r) j.succ
      rw [hmks, hmks, hY, hY] at h1
      have h2 : (g r j : ℤ) = (g' r j : ℤ) := by linarith
      exact_mod_cast h2
  · intro B hB
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hB
    have hgP := fun r => Fintype.mem_piFinset.1 hg r
    have hgQ := fun r => (Finset.mem_filter.1 (hgP r)).1
    have hP1 : ∀ r, (d : ℤ) * mk g r 0 = ∑ j : Fin k, (a j : ℤ) * mk g r j.succ := by
      intro r
      rw [hmk0, Int.mul_ediv_cancel' (hdvd _ (hgP r) r)]
      exact Finset.sum_congr rfl fun j _ => by rw [hmks]
    have hbig : (((k + 2) * M : ℕ) : ℤ) ≤ ((k * (k + 2) * M : ℕ) : ℤ) := by
      have : (k + 2) * M ≤ k * (k + 2) * M := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hk
      exact_mod_cast this
    refine ⟨hP1, ?_, ?_, ?_⟩
    · intro r i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
        have h1 : (d : ℤ) * |mk g r 0| ≤ (d : ℤ) * ((k * (k + 2) * M : ℕ) : ℤ) := by
          rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos, hP1 r]
          calc |∑ j : Fin k, (a j : ℤ) * mk g r j.succ|
              ≤ ∑ j : Fin k, |(a j : ℤ) * mk g r j.succ| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, (d : ℤ) * (((k + 2) * M : ℕ) : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, hmks]
                have h2 : |(a j : ℤ)| ≤ (d : ℤ) := by
                  rw [abs_of_nonneg (Int.natCast_nonneg _)]
                  exact_mod_cast (ha j).le
                exact mul_le_mul h2 (hYall _ (hgQ r) r j) (abs_nonneg _) hdpos.le
            _ = (d : ℤ) * ((k * (k + 2) * M : ℕ) : ℤ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast
                ring
        exact le_of_mul_le_mul_left h1 hdpos
      · rw [hmks]
        exact (hYall _ (hgQ r) r j).trans hbig
    · intro r j hjr
      rw [hmks]
      exact hYoff _ (hgQ r) r j hjr
    · intro j
      rw [hmks, hY, if_pos rfl]
      have h1 := hQmem _ (hgQ j.succ) j
      have h2 := hz₀M j
      have h3 : (k : ℤ) * M < (cN : ℤ) := by exact_mod_cast hc1
      have h4 : (0 : ℤ) ≤ (g j.succ j : ℤ) := Int.natCast_nonneg _
      have h5 : (z₀ j : ℤ) ≤ M := by exact_mod_cast h2
      linarith
theorem OMA.katz_count (k M : ℕ) (hk : 1 ≤ k) (T : ℝ)
    (hT : ((k * (k + 2) * M : ℕ) : ℝ) ≤ T) :
    ∑ d ∈ Finset.Ioc 0 M, Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) ≤
      Nat.card {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} := by
  classical
  choose S hS using fun x : (Σ _ : ℕ, Fin k → ℕ) => OMA.katz_family k M hk x.1 x.2
  obtain ⟨Aset, hAmem, hAcard⟩ : ∃ Aset : ℕ → Finset (Fin k → ℕ),
      (∀ d, ∀ a ∈ Aset d, (∀ j, a j < d) ∧ d.Coprime (a ⟨0, hk⟩)) ∧
      ∀ d, (Aset d).card = Nat.totient d * d ^ (k - 1) := by
    refine ⟨fun d => Fintype.piFinset (fun j : Fin k =>
      if (j : ℕ) = 0 then (Finset.range d).filter (fun x => d.Coprime x) else Finset.range d),
      ?_, ?_⟩
    · intro d a ha
      have h := Fintype.mem_piFinset.1 ha
      constructor
      · intro j
        have hj := h j
        split_ifs at hj
        · exact Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        · exact Finset.mem_range.1 hj
      · have h0 := h ⟨0, hk⟩
        rw [if_pos rfl] at h0
        exact (Finset.mem_filter.1 h0).2
    · intro d
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Fintype.card_piFinset, Fin.prod_univ_succ]
      simp [Nat.totient_eq_card_coprime]
  have hdisj : (((Finset.Ioc 0 M).sigma Aset : Finset (Σ _ : ℕ, Fin k → ℕ)) :
      Set (Σ _ : ℕ, Fin k → ℕ)).PairwiseDisjoint S := by
    intro x hx y hy hxy
    show Disjoint (S x) (S y)
    rw [Finset.disjoint_left]
    intro B hBx hBy
    apply hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
    obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hy)
    rw [Finset.mem_Ioc] at hx1 hy1
    obtain ⟨hax, hcx⟩ := hAmem _ _ hx2
    obtain ⟨hay, hcy⟩ := hAmem _ _ hy2
    obtain ⟨px1, -, px3, px4⟩ := (hS x hx1.1 hx1.2 hax).2 B hBx
    obtain ⟨py1, -, -, -⟩ := (hS y hy1.1 hy1.2 hay).2 B hBy
    have key := OMA.katz_unique k M hk B px3 px4 x.1 y.1 x.2 y.2 px1 py1
    have key' : ∀ j, y.1 * x.2 j = x.1 * y.2 j := fun j => by exact_mod_cast key j
    have h0 := key' ⟨0, hk⟩
    have hd1 : x.1 ∣ y.1 := hcx.dvd_of_dvd_mul_right ⟨y.2 ⟨0, hk⟩, h0⟩
    have hd2 : y.1 ∣ x.1 := hcy.dvd_of_dvd_mul_right ⟨x.2 ⟨0, hk⟩, h0.symm⟩
    have hdd : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    obtain ⟨d, a⟩ := x
    obtain ⟨d', a'⟩ := y
    simp only at hdd key' hx1
    subst hdd
    have haa : a = a' := funext fun j => (Nat.eq_of_mul_eq_mul_left hx1.1 (key' j))
    rw [haa]
  have hUcard : ∑ d ∈ Finset.Ioc 0 M,
      Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) ≤
      (((Finset.Ioc 0 M).sigma Aset).biUnion S).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_sigma]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [← hAcard d, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ioc] at hd
    exact (hS ⟨d, a⟩ hd.1 hd.2 (hAmem d a ha).1).1
  have hUmem : ∀ B ∈ ((Finset.Ioc 0 M).sigma Aset).biUnion S,
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0 := by
    intro B hB
    obtain ⟨x, hx, hBx⟩ := Finset.mem_biUnion.1 hB
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 hx
    rw [Finset.mem_Ioc] at hx1
    obtain ⟨hax, -⟩ := hAmem _ _ hx2
    obtain ⟨p1, p2, -, -⟩ := (hS x hx1.1 hx1.2 hax).2 B hBx
    constructor
    · intro i j
      have h2 : |(B i j : ℝ)| ≤ ((k * (k + 2) * M : ℕ) : ℝ) := by exact_mod_cast p2 i j
      exact h2.trans hT
    · apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨Fin.cons (-(x.1 : ℤ)) (fun j => (x.2 j : ℤ)), ?_, ?_⟩
      · intro h
        have h3 := congrFun h 0
        simp only [Fin.cons_zero, Pi.zero_apply, neg_eq_zero] at h3
        have h4 : x.1 = 0 := by exact_mod_cast h3
        omega
      · funext r
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply]
        have h5 := p1 r
        have e : ∑ j : Fin k, B r j.succ * (x.2 j : ℤ) =
            ∑ j : Fin k, (x.2 j : ℤ) * B r j.succ :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [e, ← h5]
        ring
  have hfin : Finite {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} :=
    ((OMA.R_arxiv_2506_06463_R3.finite_box (k + 1) T).subset fun A h => h.1).to_subtype
  calc ∑ d ∈ Finset.Ioc 0 M, Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1)
      ≤ (((Finset.Ioc 0 M).sigma Aset).biUnion S).card := hUcard
    _ = Nat.card (((Finset.Ioc 0 M).sigma Aset).biUnion S) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ //
        (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} :=
        Nat.card_le_card_of_injective (fun B => ⟨B.1, hUmem B.1 B.2⟩)
          (fun B B' h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext h')
theorem OMA.katz_term (k M d : ℕ) (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) ≤
      ((Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hXd0 : d ≤ (M + 1) ^ k :=
    calc d ≤ M + 1 := by omega
      _ = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hpow0 : ((M : ℝ) + 1) ^ (k * (k + 1)) = (((M + 1) ^ k : ℕ) : ℝ) ^ (k + 1) := by
    rw [pow_mul]; push_cast; ring
  rw [hpow0]
  generalize (M + 1) ^ k = X at hXd0 ⊢
  have hq1 : 1 ≤ X / d := (Nat.one_le_div_iff (by omega)).2 hXd0
  have hlt : X < d * (X / d + 1) := Nat.lt_mul_div_succ X (by omega)
  have hq : (X : ℝ) / (2 * d) ≤ ((X / d : ℕ) : ℝ) := by
    have h1 : (X : ℝ) < d * (((X / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have h2 : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hq1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hdpos.le (sub_nonneg.2 h2)]
  have hd : (d : ℝ) ^ (k + 1) = (d : ℝ) ^ (k - 1) * (d : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h2 : ((X : ℝ) / (2 * d)) ^ (k + 1) =
      (X : ℝ) ^ (k + 1) / (2 ^ (k + 1) * ((d : ℝ) ^ (k - 1) * (d : ℝ) ^ 2)) := by
    rw [div_pow, mul_pow, hd]
  have hEq : (X : ℝ) ^ (k + 1) / 2 ^ (k + 1) * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) =
      (Nat.totient d : ℝ) * (d : ℝ) ^ (k - 1) * ((X : ℝ) / (2 * d)) ^ (k + 1) := by
    rw [h2]; field_simp
  rw [hEq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
theorem OMA.singular_box :
    ∀ n : ℕ, 2 ≤ n →
    ∃ c T₀ : ℝ, 0 < c ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        c * (T ^ (n ^ 2 - n) * Real.log T) ≤
          (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = k * (k + 2) := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by rw [hm]; nlinarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  refine ⟨1 / ((m : ℝ) ^ (k * (k + 1)) * 2 ^ (k + 3)), 4 * (m : ℝ) ^ 2,
    one_div_pos.2 (mul_pos (pow_pos hmpos _) (by positivity)), by nlinarith, ?_⟩
  intro T hT
  have hTpos : 0 < T := by nlinarith
  have hT1 : 1 ≤ T := by nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊T / m⌋₊ := ⟨_, rfl⟩
  have hTm : 0 ≤ T / m := div_nonneg hTpos.le hmpos.le
  have hMle : (M : ℝ) ≤ T / m := by rw [hM]; exact Nat.floor_le hTm
  have hMlt : T / m < (M : ℝ) + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
  have hs2m : 2 * (m : ℝ) ≤ Real.sqrt T := by
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith [mul_self_lt_mul_self hs0 hc']
  have hs1 : 1 ≤ Real.sqrt T := by linarith
  have h2s : 2 * Real.sqrt T ≤ T / m := by
    rw [le_div_iff₀ hmpos]
    nlinarith [mul_le_mul_of_nonneg_left hs2m hs0]
  have hsqrt : Real.sqrt T ≤ (M : ℝ) := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := le_trans hs1 hsqrt
    exact_mod_cast this
  have hlog : Real.log T / 2 ≤ Real.log M := by
    have h := Real.log_le_log (Real.sqrt_pos.2 hTpos) hsqrt
    rwa [Real.log_sqrt hTpos.le] at h
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hcount := OMA.katz_count k M hk T (by
    rw [← hm, Nat.cast_mul]
    have := (le_div_iff₀ hmpos).1 hMle
    linarith)
  have hsum : ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2) ≤
      ((∑ d ∈ Finset.Ioc 0 M,
        Nat.totient d * d ^ (k - 1) * ((M + 1) ^ k / d) ^ (k + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2)
        ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) *
            ∑ d ∈ Finset.Ioc 0 M, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (OMA.katz_density M hM1) (by positivity)
      _ = ∑ d ∈ Finset.Ioc 0 M, ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) *
            ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun d hd => by
          have h := Finset.mem_Ioc.1 hd
          exact OMA.katz_term k M d hk (by omega) h.2)
  refine le_trans ?_ (le_trans hsum (Nat.cast_le.2 hcount))
  have hexp : (k + 1) ^ 2 - (k + 1) = k * (k + 1) := by
    have : (k + 1) ^ 2 = k * (k + 1) + (k + 1) := by ring
    omega
  rw [hexp]
  have hpow : (T / m) ^ (k * (k + 1)) ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) :=
    pow_le_pow_left₀ hTm hMlt.le _
  have h23 : (2 : ℝ) ^ (k + 3) = 2 ^ (k + 1) * 4 := by ring
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  calc 1 / ((m : ℝ) ^ (k * (k + 1)) * 2 ^ (k + 3)) * (T ^ (k * (k + 1)) * Real.log T)
      = (T / m) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log T / 2 / 2) := by
        rw [div_pow, h23]; field_simp; ring
    _ ≤ ((M : ℝ) + 1) ^ (k * (k + 1)) / 2 ^ (k + 1) * (Real.log M / 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity)) (by linarith)
          (by linarith) (by positivity)

namespace OMA.R_arxiv_2506_06463_R3
open OMA.S_arxiv_2506_06463 Filter

theorem upper (ha : H1) (hb : H2) (hu : H3) :
    ∀ n : ℕ, 3 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount n T : ℝ) ≤ C * scale n T := by
  intro n hn
  obtain ⟨c,hc⟩ := ha n hn
  obtain ⟨L,hL,hl⟩ := hc.exists_pos
  obtain ⟨K,hK,hk⟩ := hb n hn (hu n)
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hl.bound.and hk)
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨|c| + L + K, max t (Real.exp 1), by positivity, he.trans_le (le_max_right _ _),?_⟩
  intro T hT
  have hT' := (le_max_right t (Real.exp 1)).trans hT
  have hp : 0 < T := (Real.exp_pos 1).trans_le hT'
  have hg : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hp).mpr hT'
  obtain ⟨hx,hy⟩ := ht T ((le_max_left _ _).trans hT)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.le _)] at hx
  have h₁ := (le_abs_self _).trans hx
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self c)
    (mul_nonneg (pow_nonneg hp.le (n^2-n+1)) (show 0 ≤ Real.log T by linarith))
  have h₃ := le_mul_of_one_le_right
    (show 0 ≤ (L + K) * T^(n^2-n+1) by positivity) hg
  unfold scale
  linarith only [hy,h₁,h₂,h₃]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2506_06463.main := by
  intro ha hb hu n hn
  obtain ⟨c, T₁, hc, hT₁, hlow⟩ := intEigen_lower_of_singular hn (OMA.singular_box n hn)
  have hupper : ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → (exceptionalCount n T : ℝ) ≤ C * scale n T := by
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      exact upper_bound_two
    · exact upper ha hb hu n h
  obtain ⟨C, T₂, hC, _, hup⟩ := hupper
  refine ⟨c, C, max T₁ T₂, hc, hC, lt_max_of_lt_left hT₁, fun T hT => ⟨?_, ?_⟩⟩
  · have hle : (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) ≤
        (exceptionalCount n T : ℝ) := by
      exact_mod_cast card_intEigen_le_exceptionalCount hn T
    exact (hlow T (le_trans (le_max_left _ _) hT)).trans hle
  · exact hup T (le_trans (le_max_right _ _) hT)
end OMA.R_arxiv_2506_06463_R3
