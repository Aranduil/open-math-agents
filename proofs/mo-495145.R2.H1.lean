import OMAReductions.R_mo_495145_R2
import Mathlib

-- Problem: mo-495145.R2.H1 (Global polynomial Lojasiewicz / semialgebraic zero-distance bound)
-- Credit: @PythonProgrammer77
--
-- Self-contained proof of mo-495145.R2.H1:
-- 1. Cohen-Hormander one-variable quantifier elimination for real polynomials
--    via polynomial sign-table closure (using pseudo-division, Rolle/MVT, IVT,
--    and piecewise-linear order isomorphisms of R).
-- 2. Compactness on [-R, R]^(2n) shows that for every R > 0 there exists eps > 0
--    for which every point x in [-R, R]^(2n) with |P(x)| <= eps has a zero of P
--    within l_infinity distance < R^(-2).
-- 3. Quantifier elimination expresses the bad-point predicate BadPt(R, eps) in terms
--    of finitely many 2-variable polynomials g(R, eps), whose signs stabilize for
--    R >= R0 and 0 < eps <= R^(-M), yielding the quantitative bound for all R >= R0
--    and in particular for R = 2^H, eps = 3^(-(H^2)) <= R^(-M).

namespace OMA.Sol_mo_495145_R2_H1

open Finset Polynomial MvPolynomial Set Filter Topology

/-! ### Section 1: Real sign function and basic algebra -/

noncomputable def rsign (x : ℝ) : ℤ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

private lemma rsign_eq_neg_one_iff {x : ℝ} : rsign x = -1 ↔ x < 0 := by
  unfold rsign
  split_ifs with h1 h2 <;> simp [h1]

private lemma rsign_eq_zero_iff {x : ℝ} : rsign x = 0 ↔ x = 0 := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨fun h => by norm_num at h, fun h => absurd h (ne_of_lt h1)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd h h2⟩

private lemma rsign_eq_one_iff {x : ℝ} : rsign x = 1 ↔ 0 < x := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨fun h => by norm_num at h, fun h => absurd (lt_trans h h1) (lt_irrefl _)⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd h2 (ne_of_gt h)⟩
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    push Not at h1
    exact lt_of_le_of_ne h1 (Ne.symm h2)

private lemma rsign_zero : rsign 0 = 0 := rsign_eq_zero_iff.mpr rfl

private lemma rsign_pos {x : ℝ} (h : 0 < x) : rsign x = 1 := rsign_eq_one_iff.mpr h

private lemma rsign_neg {x : ℝ} (h : x < 0) : rsign x = -1 := rsign_eq_neg_one_iff.mpr h

private lemma rsign_neg_val (x : ℝ) : rsign (-x) = -rsign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [rsign_neg h, rsign_pos (neg_pos.mpr h)]; ring
  · simp [rsign_zero]
  · rw [rsign_pos h, rsign_neg (neg_neg_of_pos h)]

private lemma rsign_mul (x y : ℝ) : rsign (x * y) = rsign x * rsign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [rsign_neg hx, rsign_neg hy, rsign_pos (mul_pos_of_neg_of_neg hx hy)]; ring
  · simp [rsign_zero]
  · rw [rsign_neg hx, rsign_pos hy, rsign_neg (mul_neg_of_neg_of_pos hx hy)]; ring
  · simp [rsign_zero]
  · simp [rsign_zero]
  · simp [rsign_zero]
  · rw [rsign_pos hx, rsign_neg hy, rsign_neg (mul_neg_of_pos_of_neg hx hy)]; ring
  · simp [rsign_zero]
  · rw [rsign_pos hx, rsign_pos hy, rsign_pos (mul_pos hx hy)]; ring

private lemma rsign_pow (x : ℝ) (n : ℕ) : rsign (x ^ n) = (rsign x) ^ n := by
  induction n with
  | zero => simp [rsign_pos zero_lt_one]
  | succ n ih => rw [pow_succ, pow_succ, rsign_mul, ih]

private lemma rsign_eq_iff_zero {x y : ℝ} (h : rsign x = rsign y) : x = 0 ↔ y = 0 := by
  rw [← rsign_eq_zero_iff, ← rsign_eq_zero_iff, h]

private lemma rsign_eq_iff_pos {x y : ℝ} (h : rsign x = rsign y) : 0 < x ↔ 0 < y := by
  rw [← rsign_eq_one_iff, ← rsign_eq_one_iff, h]

private lemma rsign_eq_iff_neg {x y : ℝ} (h : rsign x = rsign y) : x < 0 ↔ y < 0 := by
  rw [← rsign_eq_neg_one_iff, ← rsign_eq_neg_one_iff, h]

private lemma rsign_eq_iff_nonneg {x y : ℝ} (h : rsign x = rsign y) : 0 ≤ x ↔ 0 ≤ y := by
  rw [← not_lt, ← not_lt, rsign_eq_iff_neg h]

private lemma rsign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : rsign x * rsign x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [rsign_neg h]; ring
  · rw [rsign_pos h]; ring

private lemma rsign_cancel_left {c x y : ℝ} (hc : c ≠ 0)
    (h : rsign c * rsign x = rsign c * rsign y) : rsign x = rsign y := by
  have h1 := congrArg (rsign c * ·) h
  rw [← mul_assoc, ← mul_assoc, rsign_sq_of_ne_zero hc, one_mul, one_mul] at h1
  exact h1

/-! ### Section 2: Polynomial truncation and pseudo-division over any CommRing -/

noncomputable def polyTruncLe {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i

private lemma polyTruncLe_coeff {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) (i : ℕ) :
    (polyTruncLe k f).coeff i = if i ≤ k then f.coeff i else 0 := by
  unfold polyTruncLe
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ k
  · have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < k + 1 := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [hne]

private lemma polyTruncLe_natDegree_le {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) :
    (polyTruncLe k f).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [polyTruncLe_coeff, if_neg (not_le.mpr hi)]

private lemma polyTruncLe_eq_self {R : Type*} [CommRing R] {k : ℕ} {f : Polynomial R}
    (hf : f.natDegree ≤ k) : polyTruncLe k f = f := by
  ext i
  rw [polyTruncLe_coeff]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf (not_le.mp hi))).symm

private lemma map_polyTruncLe {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (f : Polynomial R) :
    (polyTruncLe k f).map φ = polyTruncLe k (f.map φ) := by
  ext i
  rw [Polynomial.coeff_map, polyTruncLe_coeff, polyTruncLe_coeff, Polynomial.coeff_map]
  split_ifs <;> simp

noncomputable def pseudoRemAux {R : Type*} [CommRing R] (k : ℕ) (g : Polynomial R) :
    ℕ → Polynomial R → Polynomial R
  | 0, f => f
  | m + 1, f =>
    if m < k then f
    else
      let f₁ := Polynomial.C (g.coeff k) * f - Polynomial.C (f.coeff m) * Polynomial.X ^ (m - k) * g
      pseudoRemAux k g m f₁

noncomputable def pseudoRem {R : Type*} [CommRing R] (k : ℕ) (f g : Polynomial R) : Polynomial R :=
  pseudoRemAux k g (f.natDegree + 1) f

private lemma pseudoRemStep_coeff_zero {R : Type*} [CommRing R] {k m : ℕ}
    {f g : Polynomial R} (hkm : k ≤ m)
    (hf : ∀ i, m < i → f.coeff i = 0)
    (hg : ∀ i, k < i → g.coeff i = 0) :
    ∀ i, m ≤ i →
      (Polynomial.C (g.coeff k) * f - Polynomial.C (f.coeff m) * Polynomial.X ^ (m - k) * g).coeff i = 0 := by
  intro i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases him : i = m
  · rw [him]
    have hsub : m - (m - k) = k := by omega
    rw [if_pos (Nat.sub_le m k), hsub]
    ring
  · have hlt : m < i := lt_of_le_of_ne hi (Ne.symm him)
    rw [hf i hlt, mul_zero]
    split_ifs with hge
    · have hklt : k < i - (m - k) := by omega
      rw [hg _ hklt, mul_zero, sub_zero]
    · simp

private lemma pseudoRemAux_spec {R : Type*} [CommRing R] (k : ℕ) (g : Polynomial R)
    (hg : ∀ i, k < i → g.coeff i = 0) :
    ∀ (n : ℕ) (f : Polynomial R), (∀ i, n ≤ i → f.coeff i = 0) →
      (∀ i, k ≤ i → (pseudoRemAux k g n f).coeff i = 0) ∧
      ∃ q : Polynomial R,
        Polynomial.C (g.coeff k) ^ (n - k) * f = q * g + pseudoRemAux k g n f := by
  intro n
  induction n with
  | zero =>
    intro f hf
    refine ⟨fun i _ => hf i (Nat.zero_le i), 0, ?_⟩
    simp [pseudoRemAux]
  | succ m ih =>
    intro f hf
    unfold pseudoRemAux
    split_ifs with hmk
    · have hsub : m + 1 - k = 0 := by omega
      refine ⟨fun i hi => hf i (by omega), 0, ?_⟩
      simp [hsub]
    · have hkm : k ≤ m := not_lt.mp hmk
      set f₁ := Polynomial.C (g.coeff k) * f - Polynomial.C (f.coeff m) * Polynomial.X ^ (m - k) * g
      have hf₁ : ∀ i, m ≤ i → f₁.coeff i = 0 :=
        pseudoRemStep_coeff_zero hkm (fun i hi => hf i (by omega)) hg
      obtain ⟨hdeg, q, hq⟩ := ih f₁ hf₁
      refine ⟨hdeg, Polynomial.C (g.coeff k) ^ (m - k) * (Polynomial.C (f.coeff m) * Polynomial.X ^ (m - k)) + q, ?_⟩
      have hexp : m + 1 - k = (m - k) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc]
      have hf_eq : Polynomial.C (g.coeff k) * f =
          Polynomial.C (f.coeff m) * Polynomial.X ^ (m - k) * g + f₁ := by
        dsimp [f₁]; ring
      rw [hf_eq, mul_add, hq]
      ring

private lemma pseudoRem_natDegree_lt {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (f g : Polynomial R) (hg : g.natDegree ≤ k) :
    (pseudoRem k f g).natDegree < k := by
  have hg' : ∀ i, k < i → g.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
  have hf' : ∀ i, f.natDegree + 1 ≤ i → f.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hzero := (pseudoRemAux_spec k g hg' (f.natDegree + 1) f hf').1
  by_cases hr : pseudoRem k f g = 0
  · rw [hr, Polynomial.natDegree_zero]; omega
  · by_contra! hge
    have hlc : (pseudoRem k f g).coeff (pseudoRem k f g).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hr
    exact hlc (hzero _ hge)

private lemma pseudoRem_eq {R : Type*} [CommRing R] (k : ℕ) (f g : Polynomial R)
    (hg : g.natDegree ≤ k) :
    ∃ q : Polynomial R,
      Polynomial.C (g.coeff k) ^ (f.natDegree + 1 - k) * f = q * g + pseudoRem k f g := by
  have hg' : ∀ i, k < i → g.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
  have hf' : ∀ i, f.natDegree + 1 ≤ i → f.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact (pseudoRemAux_spec k g hg' (f.natDegree + 1) f hf').2

/-! ### Section 3: Piecewise-linear order isomorphisms of R -/

private noncomputable def hingeIso (z c : ℝ) (hc : 0 < c) : ℝ ≃o ℝ where
  toFun t := if t ≤ z then z - c * (z - t) else t
  invFun t := if t ≤ z then z - c⁻¹ * (z - t) else t
  left_inv t := by
    dsimp
    split_ifs with h1 h2
    · have : c⁻¹ * (c * (z - t)) = z - t := by field_simp [hc.ne']
      linarith
    · exfalso; apply h2
      have : 0 ≤ c * (z - t) := mul_nonneg hc.le (sub_nonneg.mpr h1)
      linarith
    · rfl
  right_inv t := by
    dsimp
    split_ifs with h1 h2
    · have : c * (c⁻¹ * (z - t)) = z - t := by field_simp [hc.ne']
      linarith
    · exfalso; apply h2
      have : 0 ≤ c⁻¹ * (z - t) := mul_nonneg (inv_nonneg.mpr hc.le) (sub_nonneg.mpr h1)
      linarith
    · rfl
  map_rel_iff' := by
    intro a b
    dsimp
    split_ifs with ha hb hb
    · constructor <;> intro h
      · nlinarith
      · nlinarith
    · push Not at hb
      constructor <;> intro h
      · linarith
      · have : 0 ≤ c * (z - a) := mul_nonneg hc.le (sub_nonneg.mpr ha)
        linarith
    · push Not at ha
      constructor <;> intro h
      · have : 0 ≤ c * (z - b) := mul_nonneg hc.le (sub_nonneg.mpr hb)
        linarith
      · linarith
    · rfl

private lemma exists_orderIso_of_list :
    ∀ (la lb : List ℝ), (hlen : la.length = lb.length) →
      la.Pairwise (· < ·) → lb.Pairwise (· < ·) →
      ∃ φ : ℝ ≃o ℝ, ∀ i : Fin la.length, φ la[i] = lb[i.val]'(by omega)
  | [], [], _, _, _ => ⟨OrderIso.refl ℝ, fun i => Fin.elim0 i⟩
  | [x], [y], _, _, _ => by
    refine ⟨OrderIso.addRight (y - x), fun i => ?_⟩
    fin_cases i
    simp
  | x₁ :: x₂ :: xs, y₁ :: y₂ :: ys, hlen, ha, hb => by
    have hlen' : (x₂ :: xs).length = (y₂ :: ys).length := by simp at hlen ⊢; omega
    have ha' : (x₂ :: xs).Pairwise (· < ·) := (List.pairwise_cons.mp ha).2
    have hb' : (y₂ :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hb).2
    obtain ⟨ψ, hψ⟩ := exists_orderIso_of_list (x₂ :: xs) (y₂ :: ys) hlen' ha' hb'
    have hx12 : x₁ < x₂ := (List.pairwise_cons.mp ha).1 x₂ (by simp)
    have hy12 : y₁ < y₂ := (List.pairwise_cons.mp hb).1 y₂ (by simp)
    have hψx2 : ψ x₂ = y₂ := by simpa using hψ ⟨0, by simp⟩
    have hψx1 : ψ x₁ < y₂ := hψx2 ▸ ψ.strictMono hx12
    have hc : 0 < (y₂ - y₁) / (y₂ - ψ x₁) := div_pos (sub_pos.mpr hy12) (sub_pos.mpr hψx1)
    let χ := hingeIso y₂ ((y₂ - y₁) / (y₂ - ψ x₁)) hc
    refine ⟨ψ.trans χ, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      change χ (ψ x₁) = y₁
      dsimp [χ, hingeIso]
      rw [if_pos hψx1.le]
      have hne : y₂ - ψ x₁ ≠ 0 := (sub_pos.mpr hψx1).ne'
      field_simp [hne]
      ring
    | succ j =>
      have hj : j < (x₂ :: xs).length := by simp at hi ⊢; omega
      have hval : ψ (x₂ :: xs)[j] = (y₂ :: ys)[j]'(by omega) := hψ ⟨j, hj⟩
      have hge : y₂ ≤ (y₂ :: ys)[j]'(by omega) := by
        cases j with
        | zero => simp
        | succ k =>
          have hmem : ys[k]'(by simp only [List.length_cons] at hj hlen'; omega) ∈ ys := List.getElem_mem _
          exact ((List.pairwise_cons.mp hb').1 _ hmem).le
      change χ (ψ ((x₂ :: xs)[j])) = (y₂ :: ys)[j]'(by omega)
      rw [hval]
      dsimp [χ, hingeIso]
      split_ifs with hle
      · have heq : (y₂ :: ys)[j]'(by omega) = y₂ := le_antisymm hle hge
        simp [heq]
      · rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

private lemma exists_orderIso_of_finset_bij {Sx Sy : Finset ℝ} (g : ℝ → ℝ)
    (_hg_mem : ∀ x ∈ Sx, g x ∈ Sy)
    (hg_mono : ∀ x ∈ Sx, ∀ y ∈ Sx, x < y → g x < g y)
    (_hg_surj : ∀ y ∈ Sy, ∃ x ∈ Sx, g x = y) :
    ∃ φ : ℝ ≃o ℝ, ∀ x ∈ Sx, φ x = g x := by
  let la := Sx.sort (· ≤ ·)
  let lb := la.map g
  have hla_nodup : la.Pairwise (· ≠ ·) := Sx.sort_nodup (· ≤ ·)
  have hla_sorted : la.Pairwise (· ≤ ·) := Sx.pairwise_sort (· ≤ ·)
  have hla_lt : la.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hla_sorted hla_nodup ⊢
    intro i j hi hj hij
    have hle := hla_sorted i j hi hj hij
    have hne : la[i] ≠ la[j] := hla_nodup i j hi hj hij
    exact lt_of_le_of_ne hle hne
  have hlb_lt : lb.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hla_lt.imp_of_mem fun {a b} ha hb hab => ?_
    exact hg_mono a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb) hab
  obtain ⟨φ, hφ⟩ := exists_orderIso_of_list la lb (by simp [lb]) hla_lt hlb_lt
  refine ⟨φ, fun x hx => ?_⟩
  have hmem : x ∈ la := (Finset.mem_sort _).mpr hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  simpa [lb] using hφ ⟨i, hi⟩

/-! ### Section 4: Univariate root gaps, MVT/IVT sign characterization, and lifting -/

private noncomputable def polyRootsFinset (S : Finset (Polynomial ℝ)) : Finset ℝ :=
  S.biUnion fun f => if f = 0 then ∅ else f.roots.toFinset

private lemma mem_polyRootsFinset {S : Finset (Polynomial ℝ)} {r : ℝ} :
    r ∈ polyRootsFinset S ↔ ∃ f ∈ S, f ≠ 0 ∧ f.eval r = 0 := by
  unfold polyRootsFinset
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, hr⟩
    split_ifs at hr with hf0
    · simp at hr
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0] at hr
      exact ⟨f, hf, hf0, hr⟩
  · rintro ⟨f, hf, hf0, hr⟩
    refine ⟨f, hf, ?_⟩
    rw [if_neg hf0, Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    exact hr

private def SameGap (R : Finset ℝ) (t₁ t₂ : ℝ) : Prop :=
  ∀ r ∈ R, (r < t₁ ↔ r < t₂) ∧ (t₁ < r ↔ t₂ < r)

private lemma sameGap_refl (R : Finset ℝ) (t : ℝ) : SameGap R t t :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

private lemma sameGap_symm {R : Finset ℝ} {t₁ t₂ : ℝ} (h : SameGap R t₁ t₂) :
    SameGap R t₂ t₁ :=
  fun r hr => ⟨(h r hr).1.symm, (h r hr).2.symm⟩

private lemma sameGap_trans {R : Finset ℝ} {t₁ t₂ t₃ : ℝ}
    (h1 : SameGap R t₁ t₂) (h2 : SameGap R t₂ t₃) : SameGap R t₁ t₃ :=
  fun r hr => ⟨(h1 r hr).1.trans (h2 r hr).1, (h1 r hr).2.trans (h2 r hr).2⟩

private lemma sameGap_notMem {R : Finset ℝ} {t₁ t₂ : ℝ} (h : SameGap R t₁ t₂)
    (ht1 : t₁ ∉ R) : t₂ ∉ R := by
  intro ht2
  have h1 := (h t₂ ht2).1.mpr
  have h2 := (h t₂ ht2).2.mpr
  rcases lt_trichotomy t₂ t₁ with hlt | heq | hgt
  · exact (lt_irrefl t₂) ((h t₂ ht2).1.mp hlt)
  · exact ht1 (heq ▸ ht2)
  · exact (lt_irrefl t₂) ((h t₂ ht2).2.mp hgt)

private lemma sameGap_Icc_disjoint {R : Finset ℝ} {t₁ t₂ : ℝ}
    (h : SameGap R t₁ t₂) (ht1 : t₁ ∉ R) (_hle : t₁ ≤ t₂) :
    ∀ t ∈ Set.Icc t₁ t₂, t ∉ R := by
  intro t ⟨h1, h2⟩ hr
  have ht2 : t₂ ∉ R := sameGap_notMem h ht1
  have hlt1 : t₁ < t := lt_of_le_of_ne h1 (fun he => ht1 (he ▸ hr))
  have hlt2 : t < t₂ := lt_of_le_of_ne h2 (fun he => ht2 (he ▸ hr))
  have := (h t hr).2.mp hlt1
  linarith

private lemma sameGap_between {R : Finset ℝ} {t₁ t₂ t : ℝ}
    (h : SameGap R t₁ t₂) (ht1 : t₁ ∉ R) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) :
    SameGap R t₁ t := by
  intro r hr
  have hdisj : r ∉ Set.Icc t₁ t₂ := fun hmem => sameGap_Icc_disjoint h ht1 (h1.trans h2) r hmem hr
  have hr_out : r < t₁ ∨ t₂ < r := by
    by_contra hnot
    push Not at hnot
    exact hdisj hnot
  rcases hr_out with hl | hg
  · constructor
    · exact ⟨fun _ => lt_of_lt_of_le hl h1, fun _ => hl⟩
    · exact ⟨fun h' => absurd (lt_trans hl h') (lt_irrefl _),
        fun h' => absurd (lt_trans (lt_of_lt_of_le hl h1) h') (lt_irrefl _)⟩
  · constructor
    · exact ⟨fun h' => absurd (lt_trans (lt_of_le_of_lt (h1.trans h2) hg) h') (lt_irrefl _),
        fun h' => absurd (lt_trans (lt_of_le_of_lt h2 hg) h') (lt_irrefl _)⟩
    · exact ⟨fun _ => lt_of_le_of_lt h2 hg, fun _ => lt_of_le_of_lt (h1.trans h2) hg⟩

private lemma poly_rsign_const_on_gap {R : Finset ℝ} {q : Polynomial ℝ}
    (hq : q ≠ 0 → ∀ r, q.eval r = 0 → r ∈ R)
    {t₁ t₂ : ℝ} (h : SameGap R t₁ t₂) (ht1 : t₁ ∉ R) :
    rsign (q.eval t₁) = rsign (q.eval t₂) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hno : ∀ t ∈ Set.Icc (min t₁ t₂) (max t₁ t₂), q.eval t ≠ 0 := by
    intro t ht hz
    have hr : t ∈ R := hq hq0 t hz
    rcases le_total t₁ t₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at ht
      exact sameGap_Icc_disjoint h ht1 hle t ht hr
    · rw [min_eq_right hle, max_eq_left hle] at ht
      exact sameGap_Icc_disjoint (sameGap_symm h) (sameGap_notMem h ht1) hle t ht hr
  have ht1_ne : q.eval t₁ ≠ 0 := fun hz => ht1 (hq hq0 t₁ hz)
  have ht2_ne : q.eval t₂ ≠ 0 := fun hz => sameGap_notMem h ht1 (hq hq0 t₂ hz)
  have hcont : ContinuousOn (fun t => q.eval t) (Set.Icc (min t₁ t₂) (max t₁ t₂)) :=
    q.continuous.continuousOn
  rcases lt_or_gt_of_ne ht1_ne with h1n | h1p <;>
  rcases lt_or_gt_of_ne ht2_ne with h2n | h2p
  · rw [rsign_neg h1n, rsign_neg h2n]
  · exfalso
    rcases le_total t₁ t₂ with hle | hle
    · have h0 : (0 : ℝ) ∈ Set.Icc (q.eval t₁) (q.eval t₂) := ⟨h1n.le, h2p.le⟩
      rw [min_eq_left hle, max_eq_right hle] at hcont hno
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle hcont h0
      exact hno c hc hcz
    · have h0 : (0 : ℝ) ∈ Set.Icc (q.eval t₁) (q.eval t₂) := ⟨h1n.le, h2p.le⟩
      rw [min_eq_right hle, max_eq_left hle] at hcont hno
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle hcont h0
      exact hno c hc hcz
  · exfalso
    rcases le_total t₁ t₂ with hle | hle
    · have h0 : (0 : ℝ) ∈ Set.Icc (q.eval t₂) (q.eval t₁) := ⟨h2n.le, h1p.le⟩
      rw [min_eq_left hle, max_eq_right hle] at hcont hno
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle hcont h0
      exact hno c hc hcz
    · have h0 : (0 : ℝ) ∈ Set.Icc (q.eval t₂) (q.eval t₁) := ⟨h2n.le, h1p.le⟩
      rw [min_eq_right hle, max_eq_left hle] at hcont hno
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle hcont h0
      exact hno c hc hcz
  · rw [rsign_pos h1p, rsign_pos h2p]

private lemma poly_mvt_rsign {R : Finset ℝ} {f : Polynomial ℝ}
    (_hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ a b : ℝ} (ht0 : t₀ ∉ R) (hab : a < b)
    (hgap : ∀ c ∈ Set.Ioo a b, SameGap R t₀ c) :
    rsign (f.eval b - f.eval a) = rsign (f.derivative.eval t₀) := by
  have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc a b) := f.continuous.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => f.eval t) (f.derivative.eval x) x :=
    fun x _ => f.hasDerivAt x
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => f.eval t) (fun t => f.derivative.eval t) hab hcont hdiff
  have heq : f.eval b - f.eval a = f.derivative.eval c * (b - a) := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba] at hslope
    linarith
  rw [heq, rsign_mul, rsign_pos (sub_pos.mpr hab), mul_one]
  exact (poly_rsign_const_on_gap (fun _ => hroots) (hgap c hc) ht0).symm

private lemma univ_poly_abs_le (q : Polynomial ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → |q.eval R| ≤ B * R ^ q.natDegree := by
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun R hR => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * R ^ i|
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i * R ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * R ^ q.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow, abs_of_pos (lt_of_lt_of_le zero_lt_one hR)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact pow_le_pow_right₀ hR (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|) * R ^ q.natDegree :=
        (Finset.sum_mul _ _ _).symm

private lemma univ_poly_lower_bound {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      |q.leadingCoeff| / 2 ≤ |q.eval R| ∧ rsign (q.eval R) = rsign q.leadingCoeff := by
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hlc_pos : 0 < |q.leadingCoeff| := abs_pos.mpr hlc
  by_cases hd : q.natDegree = 0
  · refine ⟨1, le_rfl, fun R _ => ?_⟩
    have hqC : q = Polynomial.C q.leadingCoeff := by
      have := Polynomial.eq_C_of_natDegree_eq_zero hd
      rwa [Polynomial.leadingCoeff, hd]
    have hev : q.eval R = q.leadingCoeff := by conv_lhs => rw [hqC]; simp
    rw [hev]
    exact ⟨by linarith, rfl⟩
  · set d := q.natDegree
    let r := polyTruncLe (d - 1) q
    have hr_deg : r.natDegree ≤ d - 1 := polyTruncLe_natDegree_le (d - 1) q
    obtain ⟨B, hB0, hB⟩ := univ_poly_abs_le r
    have hq_eq : ∀ R, q.eval R = q.leadingCoeff * R ^ d + r.eval R := by
      intro R
      have hpoly : q = Polynomial.C q.leadingCoeff * Polynomial.X ^ d + r := by
        ext i
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            polyTruncLe_coeff]
        by_cases hi : i < d
        · have hle : i ≤ d - 1 := by omega
          rw [if_neg (ne_of_lt hi), mul_zero, zero_add, if_pos hle]
        · by_cases hid : i = d
          · subst hid
            have hnot : ¬ d ≤ d - 1 := by omega
            rw [if_pos rfl, mul_one, if_neg hnot, add_zero]; rfl
          · have hgt : d < i := by omega
            have hnot : ¬ i ≤ d - 1 := by omega
            rw [if_neg (ne_of_gt hgt), mul_zero, zero_add, if_neg hnot,
                Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      conv_lhs => rw [hpoly]
      simp
    let R₀ := max 1 (2 * B / |q.leadingCoeff| + 1)
    refine ⟨R₀, le_max_left _ _, fun R hR => ?_⟩
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hR_big : 2 * B / |q.leadingCoeff| < R := lt_of_lt_of_le (by linarith [le_max_right 1 (2 * B / |q.leadingCoeff| + 1)]) hR
    have hr_est : |r.eval R| ≤ B * R ^ (d - 1) :=
      (hB R hR1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hr_deg) hB0)
    have hB_lt : B * R ^ (d - 1) < (|q.leadingCoeff| / 2) * R ^ d := by
      have hd1 : R ^ d = R * R ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [hd1]
      have hBR : B < (|q.leadingCoeff| / 2) * R := by
        have := (div_lt_iff₀ hlc_pos).mp hR_big
        linarith
      nlinarith [pow_pos hR0 (d - 1)]
    have hdiff : |r.eval R| < (|q.leadingCoeff| / 2) * R ^ d := lt_of_le_of_lt hr_est hB_lt
    have hRd1 : 1 ≤ R ^ d := one_le_pow₀ hR1
    have hmain_ge : |q.leadingCoeff| / 2 ≤ |q.eval R| := by
      rw [hq_eq R]
      have htri := abs_sub_abs_le_abs_sub (q.leadingCoeff * R ^ d) (-r.eval R)
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_pow, abs_of_pos hR0] at htri
      nlinarith
    refine ⟨hmain_ge, ?_⟩
    rw [hq_eq R]
    rcases lt_or_gt_of_ne hlc with hn | hp
    · rw [abs_of_neg hn] at hdiff
      have hval : q.leadingCoeff * R ^ d + r.eval R < 0 := by
        have := (abs_lt.mp hdiff).2
        nlinarith [pow_pos hR0 d]
      rw [rsign_neg hval, rsign_neg hn]
    · rw [abs_of_pos hp] at hdiff
      have hval : 0 < q.leadingCoeff * R ^ d + r.eval R := by
        have := (abs_lt.mp hdiff).1
        nlinarith [pow_pos hR0 d]
      rw [rsign_pos hval, rsign_pos hp]

private lemma poly_rsign_atTop {f : Polynomial ℝ} (hf : f ≠ 0) :
    ∃ M : ℝ, ∀ t : ℝ, M ≤ t → rsign (f.eval t) = rsign f.leadingCoeff := by
  obtain ⟨R₀, _, hR⟩ := univ_poly_lower_bound hf
  exact ⟨R₀, fun t ht => (hR t ht).2⟩

private lemma poly_rsign_atBot {f : Polynomial ℝ} (hf : f ≠ 0) :
    ∃ M : ℝ, ∀ t : ℝ, t ≤ M → rsign (f.eval t) = rsign f.leadingCoeff * (-1) ^ f.natDegree := by
  let g := f.comp (-Polynomial.X)
  have hg_deg : g.natDegree = f.natDegree := by
    dsimp [g]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hg_lc : g.leadingCoeff = f.leadingCoeff * (-1) ^ f.natDegree := by
    dsimp [g]
    rw [Polynomial.leadingCoeff_comp (by simp), Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
  have hg0 : g ≠ 0 := by
    intro h0
    have : g.leadingCoeff = 0 := by rw [h0]; simp
    rw [hg_lc] at this
    rcases mul_eq_zero.mp this with hlc | hpow
    · exact Polynomial.leadingCoeff_ne_zero.mpr hf hlc
    · exact pow_ne_zero _ (by norm_num) hpow
  obtain ⟨M, hM⟩ := poly_rsign_atTop hg0
  refine ⟨-M, fun t ht => ?_⟩
  have h1 := hM (-t) (by linarith)
  have hev : g.eval (-t) = f.eval t := by simp [g]
  rw [hev, hg_lc, rsign_mul, rsign_pow, rsign_neg (by norm_num : (-1 : ℝ) < 0)] at h1
  exact h1

/-- Left boundary sign of a monotone polynomial `f` on the gap of `t₀` in `ℝ \ R`. -/
private noncomputable def gapLeftSign (R : Finset ℝ) (f : Polynomial ℝ) (t₀ : ℝ) : ℤ :=
  if hL : (R.filter (· < t₀)).Nonempty then
    let a := (R.filter (· < t₀)).max' hL
    if f.eval a = 0 then rsign (f.derivative.eval t₀) else rsign (f.eval a)
  else
    rsign f.leadingCoeff * (-1) ^ f.natDegree

/-- Right boundary sign of a monotone polynomial `f` on the gap of `t₀` in `ℝ \ R`. -/
private noncomputable def gapRightSign (R : Finset ℝ) (f : Polynomial ℝ) (t₀ : ℝ) : ℤ :=
  if hR : (R.filter (t₀ < ·)).Nonempty then
    let b := (R.filter (t₀ < ·)).min' hR
    if f.eval b = 0 then -rsign (f.derivative.eval t₀) else rsign (f.eval b)
  else
    rsign f.leadingCoeff

private lemma gap_contains_left_near {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hL : (R.filter (· < t₀)).Nonempty) :
    let a := (R.filter (· < t₀)).max' hL
    a < t₀ ∧ ∀ t ∈ Set.Ioo a t₀, SameGap R t₀ t := by
  intro a
  have ha_mem : a ∈ R.filter (· < t₀) := Finset.max'_mem _ hL
  have ha_lt : a < t₀ := (Finset.mem_filter.mp ha_mem).2
  refine ⟨ha_lt, fun t ⟨hat, htt0⟩ r hr => ?_⟩
  by_cases hrt0 : r < t₀
  · have hra : r ≤ a := Finset.le_max' _ r (Finset.mem_filter.mpr ⟨hr, hrt0⟩)
    have hrt : r < t := lt_of_le_of_lt hra hat
    exact ⟨⟨fun _ => hrt, fun _ => hrt0⟩,
      ⟨fun h => absurd (lt_trans hrt0 h) (lt_irrefl _),
       fun h => absurd (lt_trans hrt h) (lt_irrefl _)⟩⟩
  · have ht0r : t₀ < r := lt_of_le_of_ne (not_lt.mp hrt0) (fun he => ht0 (he ▸ hr))
    have htr : t < r := lt_trans htt0 ht0r
    exact ⟨⟨fun h => absurd h hrt0, fun h => absurd (lt_trans htr h) (lt_irrefl _)⟩,
      ⟨fun _ => htr, fun _ => ht0r⟩⟩

private lemma gap_contains_right_near {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hR : (R.filter (t₀ < ·)).Nonempty) :
    let b := (R.filter (t₀ < ·)).min' hR
    t₀ < b ∧ ∀ t ∈ Set.Ioo t₀ b, SameGap R t₀ t := by
  intro b
  have hb_mem : b ∈ R.filter (t₀ < ·) := Finset.min'_mem _ hR
  have ht0_lt : t₀ < b := (Finset.mem_filter.mp hb_mem).2
  refine ⟨ht0_lt, fun t ⟨ht0t, htb⟩ r hr => ?_⟩
  by_cases ht0r : t₀ < r
  · have hbr : b ≤ r := Finset.min'_le _ r (Finset.mem_filter.mpr ⟨hr, ht0r⟩)
    have htr : t < r := lt_of_lt_of_le htb hbr
    exact ⟨⟨fun h => absurd (lt_trans ht0r h) (lt_irrefl _),
            fun h => absurd (lt_trans htr h) (lt_irrefl _)⟩,
      ⟨fun _ => htr, fun _ => ht0r⟩⟩
  · have hrt0 : r < t₀ := lt_of_le_of_ne (not_lt.mp ht0r) (fun he => ht0 (he.symm ▸ hr))
    have hrt : r < t := lt_trans hrt0 ht0t
    exact ⟨⟨fun _ => hrt, fun _ => hrt0⟩,
      ⟨fun h => absurd h ht0r, fun h => absurd (lt_trans hrt h) (lt_irrefl _)⟩⟩

private lemma gap_unbounded_left {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hL : ¬ (R.filter (· < t₀)).Nonempty) :
    ∀ t ≤ t₀, SameGap R t₀ t := by
  intro t ht r hr
  have hnotlt : ¬ r < t₀ := fun hlt => hL ⟨r, Finset.mem_filter.mpr ⟨hr, hlt⟩⟩
  have ht0r : t₀ < r := lt_of_le_of_ne (not_lt.mp hnotlt) (fun he => ht0 (he ▸ hr))
  have htr : t < r := lt_of_le_of_lt ht ht0r
  exact ⟨⟨fun h => absurd h hnotlt, fun h => absurd (lt_trans htr h) (lt_irrefl _)⟩,
    ⟨fun _ => htr, fun _ => ht0r⟩⟩

private lemma gap_unbounded_right {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hR : ¬ (R.filter (t₀ < ·)).Nonempty) :
    ∀ t, t₀ ≤ t → SameGap R t₀ t := by
  intro t ht r hr
  have hnotgt : ¬ t₀ < r := fun hgt => hR ⟨r, Finset.mem_filter.mpr ⟨hr, hgt⟩⟩
  have hrt0 : r < t₀ := lt_of_le_of_ne (not_lt.mp hnotgt) (fun he => ht0 (he.symm ▸ hr))
  have hrt : r < t := lt_of_lt_of_le hrt0 ht
  exact ⟨⟨fun _ => hrt, fun _ => hrt0⟩,
    ⟨fun h => absurd h hnotgt, fun h => absurd (lt_trans hrt h) (lt_irrefl _)⟩⟩

private lemma exists_in_gap_rsign_left {R : Finset ℝ} {f : Polynomial ℝ}
    (hf : f ≠ 0) (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ : ℝ} (ht0 : t₀ ∉ R) :
    ∃ t : ℝ, SameGap R t₀ t ∧ rsign (f.eval t) = gapLeftSign R f t₀ := by
  unfold gapLeftSign
  by_cases hL : (R.filter (· < t₀)).Nonempty
  · rw [dif_pos hL]
    obtain ⟨ha_lt, hgap⟩ := gap_contains_left_near ht0 hL
    set a := (R.filter (· < t₀)).max' hL
    by_cases hfa : f.eval a = 0
    · rw [if_pos hfa]
      let t := (a + t₀) / 2
      have hat : a < t := by dsimp [t]; linarith
      have htt0 : t < t₀ := by dsimp [t]; linarith
      refine ⟨t, hgap t ⟨hat, htt0⟩, ?_⟩
      have hmvt := poly_mvt_rsign hderiv hroots ht0 hat (fun c ⟨hc1, hc2⟩ => hgap c ⟨hc1, lt_trans hc2 htt0⟩)
      rw [hfa, sub_zero] at hmvt
      exact hmvt
    · rw [if_neg hfa]
      rcases lt_or_gt_of_ne hfa with hneg | hpos
      · have hnhd : {t : ℝ | f.eval t < 0} ∈ 𝓝 a :=
          f.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
        let t := a + min (δ / 2) ((t₀ - a) / 2)
        have hat : a < t := by
          dsimp [t]; linarith [lt_min (half_pos hδpos) (half_pos (sub_pos.mpr ha_lt))]
        have htt0 : t < t₀ := by dsimp [t]; linarith [min_le_right (δ / 2) ((t₀ - a) / 2)]
        have hdist : dist t a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]
          dsimp [t]; linarith [min_le_left (δ / 2) ((t₀ - a) / 2)]
        exact ⟨t, hgap t ⟨hat, htt0⟩, by rw [rsign_neg (hδ (Metric.mem_ball.mpr hdist)), rsign_neg hneg]⟩
      · have hnhd : {t : ℝ | 0 < f.eval t} ∈ 𝓝 a :=
          f.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
        let t := a + min (δ / 2) ((t₀ - a) / 2)
        have hat : a < t := by
          dsimp [t]; linarith [lt_min (half_pos hδpos) (half_pos (sub_pos.mpr ha_lt))]
        have htt0 : t < t₀ := by dsimp [t]; linarith [min_le_right (δ / 2) ((t₀ - a) / 2)]
        have hdist : dist t a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)]
          dsimp [t]; linarith [min_le_left (δ / 2) ((t₀ - a) / 2)]
        exact ⟨t, hgap t ⟨hat, htt0⟩, by rw [rsign_pos (hδ (Metric.mem_ball.mpr hdist)), rsign_pos hpos]⟩
  · rw [dif_neg hL]
    obtain ⟨M, hM⟩ := poly_rsign_atBot hf
    let t := min M t₀
    exact ⟨t, gap_unbounded_left ht0 hL t (min_le_right M t₀), hM t (min_le_left M t₀)⟩

private lemma exists_in_gap_rsign_right {R : Finset ℝ} {f : Polynomial ℝ}
    (hf : f ≠ 0) (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ : ℝ} (ht0 : t₀ ∉ R) :
    ∃ t : ℝ, SameGap R t₀ t ∧ rsign (f.eval t) = gapRightSign R f t₀ := by
  unfold gapRightSign
  by_cases hR : (R.filter (t₀ < ·)).Nonempty
  · rw [dif_pos hR]
    obtain ⟨ht0_lt, hgap⟩ := gap_contains_right_near ht0 hR
    set b := (R.filter (t₀ < ·)).min' hR
    by_cases hfb : f.eval b = 0
    · rw [if_pos hfb]
      let t := (t₀ + b) / 2
      have ht0t : t₀ < t := by dsimp [t]; linarith
      have htb : t < b := by dsimp [t]; linarith
      refine ⟨t, hgap t ⟨ht0t, htb⟩, ?_⟩
      have hmvt := poly_mvt_rsign hderiv hroots ht0 htb (fun c ⟨hc1, hc2⟩ => hgap c ⟨lt_trans ht0t hc1, hc2⟩)
      rw [hfb, zero_sub, rsign_neg_val] at hmvt
      linarith
    · rw [if_neg hfb]
      rcases lt_or_gt_of_ne hfb with hneg | hpos
      · have hnhd : {t : ℝ | f.eval t < 0} ∈ 𝓝 b :=
          f.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hneg)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
        let t := b - min (δ / 2) ((b - t₀) / 2)
        have htb : t < b := by dsimp [t]; linarith [lt_min (half_pos hδpos) (half_pos (sub_pos.mpr ht0_lt))]
        have ht0t : t₀ < t := by dsimp [t]; linarith [min_le_right (δ / 2) ((b - t₀) / 2)]
        have hdist : dist t b < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htb)]
          dsimp [t]; linarith [min_le_left (δ / 2) ((b - t₀) / 2)]
        exact ⟨t, hgap t ⟨ht0t, htb⟩, by rw [rsign_neg (hδ (Metric.mem_ball.mpr hdist)), rsign_neg hneg]⟩
      · have hnhd : {t : ℝ | 0 < f.eval t} ∈ 𝓝 b :=
          f.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
        let t := b - min (δ / 2) ((b - t₀) / 2)
        have htb : t < b := by dsimp [t]; linarith [lt_min (half_pos hδpos) (half_pos (sub_pos.mpr ht0_lt))]
        have ht0t : t₀ < t := by dsimp [t]; linarith [min_le_right (δ / 2) ((b - t₀) / 2)]
        have hdist : dist t b < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htb)]
          dsimp [t]; linarith [min_le_left (δ / 2) ((b - t₀) / 2)]
        exact ⟨t, hgap t ⟨ht0t, htb⟩, by rw [rsign_pos (hδ (Metric.mem_ball.mpr hdist)), rsign_pos hpos]⟩
  · rw [dif_neg hR]
    obtain ⟨M, hM⟩ := poly_rsign_atTop hf
    let t := max M t₀
    exact ⟨t, gap_unbounded_right ht0 hR t (le_max_right M t₀), hM t (le_max_left M t₀)⟩

private lemma gap_strict_mono_or_anti {R : Finset ℝ} {f : Polynomial ℝ}
    (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ t₁ t₂ : ℝ} (ht0 : t₀ ∉ R) (h1 : SameGap R t₀ t₁) (h2 : SameGap R t₀ t₂)
    (hlt : t₁ < t₂) :
    rsign (f.eval t₂ - f.eval t₁) = rsign (f.derivative.eval t₀) := by
  have h12 : SameGap R t₁ t₂ := sameGap_trans (sameGap_symm h1) h2
  have ht1 : t₁ ∉ R := sameGap_notMem h1 ht0
  exact poly_mvt_rsign hderiv hroots ht0 hlt fun c ⟨hc1, hc2⟩ =>
    sameGap_trans h1 (sameGap_between h12 ht1 hc1.le hc2.le)

private lemma gap_has_root_iff {R : Finset ℝ} {f : Polynomial ℝ}
    (hf : f ≠ 0) (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ : ℝ} (ht0 : t₀ ∉ R) :
    (∃ r : ℝ, SameGap R t₀ r ∧ f.eval r = 0) ↔
      gapLeftSign R f t₀ ≠ gapRightSign R f t₀ := by
  have hd0 : f.derivative.eval t₀ ≠ 0 := fun hz => ht0 (hroots t₀ hz)
  have hds : rsign (f.derivative.eval t₀) = 1 ∨ rsign (f.derivative.eval t₀) = -1 := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact Or.inr (rsign_neg h)
    · exact Or.inl (rsign_pos h)
  constructor
  · rintro ⟨r, hr_gap, hr0⟩
    have hr_not : r ∉ R := sameGap_notMem hr_gap ht0
    have hL_eq : gapLeftSign R f t₀ = -rsign (f.derivative.eval t₀) := by
      unfold gapLeftSign
      by_cases hL : (R.filter (· < t₀)).Nonempty
      · rw [dif_pos hL]
        obtain ⟨ha_lt, hgap⟩ := gap_contains_left_near ht0 hL
        set a := (R.filter (· < t₀)).max' hL
        have har : a < r := (hr_gap a (Finset.mem_filter.mp (Finset.max'_mem _ hL)).1).1.mp ha_lt
        have hmvt := poly_mvt_rsign hderiv hroots ht0 har fun c ⟨hc1, hc2⟩ => by
          by_cases hct0 : c < t₀
          · exact hgap c ⟨hc1, hct0⟩
          · push Not at hct0
            exact sameGap_between hr_gap ht0 hct0 hc2.le
        by_cases hfa : f.eval a = 0
        · exfalso
          rw [hr0, hfa, sub_self, rsign_zero] at hmvt
          rcases hds with h1 | h1 <;> omega
        · rw [if_neg hfa]
          rw [hr0, zero_sub, rsign_neg_val] at hmvt
          linarith
      · rw [dif_neg hL]
        obtain ⟨M, hM⟩ := poly_rsign_atBot hf
        let t := min (M - 1) (r - 1)
        have htM : t ≤ M := by dsimp [t]; linarith [min_le_left (M - 1) (r - 1)]
        have htr : t < r := by dsimp [t]; linarith [min_le_right (M - 1) (r - 1)]
        have ht_gap : SameGap R t₀ t := by
          have hrL : ¬ (R.filter (· < r)).Nonempty := by
            rintro ⟨x, hx⟩
            have hxr := (Finset.mem_filter.mp hx).2
            have hxR := (Finset.mem_filter.mp hx).1
            exact hL ⟨x, Finset.mem_filter.mpr ⟨hxR, (hr_gap x hxR).1.mpr hxr⟩⟩
          exact sameGap_trans hr_gap (gap_unbounded_left hr_not hrL t htr.le)
        have hmvt := gap_strict_mono_or_anti hderiv hroots ht0 ht_gap hr_gap htr
        rw [hr0, zero_sub, rsign_neg_val, hM t htM] at hmvt
        linarith
    have hR_eq : gapRightSign R f t₀ = rsign (f.derivative.eval t₀) := by
      unfold gapRightSign
      by_cases hR : (R.filter (t₀ < ·)).Nonempty
      · rw [dif_pos hR]
        obtain ⟨ht0_lt, hgap⟩ := gap_contains_right_near ht0 hR
        set b := (R.filter (t₀ < ·)).min' hR
        have hrb : r < b := (hr_gap b (Finset.mem_filter.mp (Finset.min'_mem _ hR)).1).2.mp ht0_lt
        have hmvt := poly_mvt_rsign hderiv hroots ht0 hrb fun c ⟨hc1, hc2⟩ => by
          by_cases ht0c : t₀ < c
          · exact hgap c ⟨ht0c, hc2⟩
          · push Not at ht0c
            exact sameGap_trans hr_gap (sameGap_between (sameGap_symm hr_gap) hr_not hc1.le ht0c)
        by_cases hfb : f.eval b = 0
        · exfalso
          rw [hfb, hr0, sub_self, rsign_zero] at hmvt
          rcases hds with h1 | h1 <;> omega
        · rw [if_neg hfb]
          rw [hr0, sub_zero] at hmvt
          exact hmvt
      · rw [dif_neg hR]
        obtain ⟨M, hM⟩ := poly_rsign_atTop hf
        let t := max (M + 1) (r + 1)
        have htM : M ≤ t := by dsimp [t]; linarith [le_max_left (M + 1) (r + 1)]
        have hrt : r < t := by dsimp [t]; linarith [le_max_right (M + 1) (r + 1)]
        have ht_gap : SameGap R t₀ t := by
          have hrR : ¬ (R.filter (r < ·)).Nonempty := by
            rintro ⟨x, hx⟩
            have hrx := (Finset.mem_filter.mp hx).2
            have hxR := (Finset.mem_filter.mp hx).1
            exact hR ⟨x, Finset.mem_filter.mpr ⟨hxR, (hr_gap x hxR).2.mpr hrx⟩⟩
          exact sameGap_trans hr_gap (gap_unbounded_right hr_not hrR t hrt.le)
        have hmvt := gap_strict_mono_or_anti hderiv hroots ht0 hr_gap ht_gap hrt
        rw [hr0, sub_zero, hM t htM] at hmvt
        exact hmvt
    rw [hL_eq, hR_eq]
    rcases hds with h1 | h1 <;> omega
  · intro hne
    obtain ⟨t₁, hg1, hs1⟩ := exists_in_gap_rsign_left hf hderiv hroots ht0
    obtain ⟨t₂, hg2, hs2⟩ := exists_in_gap_rsign_right hf hderiv hroots ht0
    have hL_nz : gapLeftSign R f t₀ ≠ 0 := by
      unfold gapLeftSign
      by_cases hL : (R.filter (· < t₀)).Nonempty
      · rw [dif_pos hL]
        set a := (R.filter (· < t₀)).max' hL
        by_cases hfa : f.eval a = 0
        · rw [if_pos hfa]; rcases hds with h1 | h1 <;> omega
        · rw [if_neg hfa]; exact mt rsign_eq_zero_iff.mp hfa
      · rw [dif_neg hL]
        have hlc : rsign f.leadingCoeff ≠ 0 :=
          mt rsign_eq_zero_iff.mp (Polynomial.leadingCoeff_ne_zero.mpr hf)
        exact mul_ne_zero hlc (pow_ne_zero _ (by norm_num))
    have hR_nz : gapRightSign R f t₀ ≠ 0 := by
      unfold gapRightSign
      by_cases hR : (R.filter (t₀ < ·)).Nonempty
      · rw [dif_pos hR]
        set b := (R.filter (t₀ < ·)).min' hR
        by_cases hfb : f.eval b = 0
        · rw [if_pos hfb]; rcases hds with h1 | h1 <;> omega
        · rw [if_neg hfb]; exact mt rsign_eq_zero_iff.mp hfb
      · rw [dif_neg hR]
        exact mt rsign_eq_zero_iff.mp (Polynomial.leadingCoeff_ne_zero.mpr hf)
    have hvals : ∀ z : ℤ, z = rsign (f.eval t₁) → z ≠ 0 → z = 1 ∨ z = -1 := by
      intro z hz hnz
      subst hz
      rcases lt_trichotomy (f.eval t₁) 0 with h | h | h
      · exact Or.inr (rsign_neg h)
      · exact absurd (rsign_eq_zero_iff.mpr h) hnz
      · exact Or.inl (rsign_pos h)
    have h1_pm : rsign (f.eval t₁) = 1 ∨ rsign (f.eval t₁) = -1 := hvals _ rfl (hs1.symm ▸ hL_nz)
    have h2_pm : rsign (f.eval t₂) = 1 ∨ rsign (f.eval t₂) = -1 := by
      rcases lt_trichotomy (f.eval t₂) 0 with h | h | h
      · exact Or.inr (rsign_neg h)
      · exact absurd (hs2 ▸ rsign_eq_zero_iff.mpr h) hR_nz
      · exact Or.inl (rsign_pos h)
    have h12 : SameGap R t₁ t₂ := sameGap_trans (sameGap_symm hg1) hg2
    have ht1 : t₁ ∉ R := sameGap_notMem hg1 ht0
    have ht2 : t₂ ∉ R := sameGap_notMem hg2 ht0
    rcases h1_pm with h1p | h1n <;> rcases h2_pm with h2p | h2n
    · exact absurd (by omega : gapLeftSign R f t₀ = gapRightSign R f t₀) hne
    · have hf1 : 0 < f.eval t₁ := rsign_eq_one_iff.mp h1p
      have hf2 : f.eval t₂ < 0 := rsign_eq_neg_one_iff.mp h2n
      rcases le_total t₁ t₂ with hle | hle
      · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' hle f.continuous.continuousOn ⟨hf2.le, hf1.le⟩
        exact ⟨r, sameGap_trans hg1 (sameGap_between h12 ht1 hr.1 hr.2), hrz⟩
      · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc hle f.continuous.continuousOn ⟨hf2.le, hf1.le⟩
        exact ⟨r, sameGap_trans hg2 (sameGap_between (sameGap_symm h12) ht2 hr.1 hr.2), hrz⟩
    · have hf1 : f.eval t₁ < 0 := rsign_eq_neg_one_iff.mp h1n
      have hf2 : 0 < f.eval t₂ := rsign_eq_one_iff.mp h2p
      rcases le_total t₁ t₂ with hle | hle
      · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc hle f.continuous.continuousOn ⟨hf1.le, hf2.le⟩
        exact ⟨r, sameGap_trans hg1 (sameGap_between h12 ht1 hr.1 hr.2), hrz⟩
      · obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc' hle f.continuous.continuousOn ⟨hf1.le, hf2.le⟩
        exact ⟨r, sameGap_trans hg2 (sameGap_between (sameGap_symm h12) ht2 hr.1 hr.2), hrz⟩
    · exact absurd (by omega : gapLeftSign R f t₀ = gapRightSign R f t₀) hne

private lemma gap_root_unique {R : Finset ℝ} {f : Polynomial ℝ}
    (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ r₁ r₂ : ℝ} (ht0 : t₀ ∉ R)
    (hg1 : SameGap R t₀ r₁) (hg2 : SameGap R t₀ r₂)
    (hz1 : f.eval r₁ = 0) (hz2 : f.eval r₂ = 0) : r₁ = r₂ := by
  have hd0 : f.derivative.eval t₀ ≠ 0 := fun hz => ht0 (hroots t₀ hz)
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have hm := gap_strict_mono_or_anti hderiv hroots ht0 hg1 hg2 hlt
    rw [hz1, hz2, sub_self, rsign_zero] at hm
    exact absurd (rsign_eq_zero_iff.mp hm.symm) hd0
  · exact heq
  · have hm := gap_strict_mono_or_anti hderiv hroots ht0 hg2 hg1 hgt
    rw [hz1, hz2, sub_self, rsign_zero] at hm
    exact absurd (rsign_eq_zero_iff.mp hm.symm) hd0

private lemma gap_rsign_of_root {R : Finset ℝ} {f : Polynomial ℝ}
    (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ r t : ℝ} (ht0 : t₀ ∉ R) (hgr : SameGap R t₀ r) (hgt : SameGap R t₀ t)
    (hz : f.eval r = 0) :
    (t < r → rsign (f.eval t) = -rsign (f.derivative.eval t₀)) ∧
    (r < t → rsign (f.eval t) = rsign (f.derivative.eval t₀)) := by
  constructor
  · intro hlt
    have hm := gap_strict_mono_or_anti hderiv hroots ht0 hgt hgr hlt
    rw [hz, zero_sub, rsign_neg_val] at hm
    linarith
  · intro hgt'
    have hm := gap_strict_mono_or_anti hderiv hroots ht0 hgr hgt hgt'
    rw [hz, sub_zero] at hm
    exact hm

/-! ### Section 5: Cohen-Hormander sign-table closure (1-variable QE) -/

private noncomputable def evalPoly {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) : Polynomial ℝ :=
  f.map (MvPolynomial.eval x)

private lemma evalPoly_coeff {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) (i : ℕ) :
    (evalPoly x f).coeff i = (f.coeff i).eval x := by
  simp [evalPoly]

private lemma evalPoly_C {k : ℕ} (x : Fin k → ℝ) (c : MvPolynomial (Fin k) ℝ) :
    evalPoly x (Polynomial.C c) = Polynomial.C (c.eval x) := by
  simp [evalPoly]

private lemma evalPoly_derivative {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) :
    evalPoly x f.derivative = (evalPoly x f).derivative := by
  simp [evalPoly, Polynomial.derivative_map]

private lemma evalPoly_zero_iff_forall_rsign {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) :
    evalPoly x f = 0 ↔ ∀ t : ℝ, rsign ((evalPoly x f).eval t) = 0 := by
  constructor
  · intro h t; simp [h, rsign_zero]
  · intro h
    by_contra hne
    obtain ⟨M, hM⟩ := poly_rsign_atTop hne
    have h1 := hM M le_rfl
    rw [h M] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (rsign_eq_zero_iff.mp h1.symm)

private lemma evalPoly_natDegree_le {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) :
    (evalPoly x f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_map_le

private lemma evalPoly_sub_comb {k : ℕ} (x : Fin k → ℝ) (d : ℕ)
    (f₁ f₂ : Polynomial (MvPolynomial (Fin k) ℝ)) :
    evalPoly x (Polynomial.C (f₂.coeff d) * f₁ - Polynomial.C (f₁.coeff d) * f₂) =
      Polynomial.C ((f₂.coeff d).eval x) * evalPoly x f₁ -
      Polynomial.C ((f₁.coeff d).eval x) * evalPoly x f₂ := by
  simp [evalPoly]

private lemma comb_natDegree_le {R : Type*} [CommRing R] {d' : ℕ}
    {f₁ f₂ : Polynomial R} (h1 : f₁.natDegree ≤ d' + 1) (h2 : f₂.natDegree ≤ d' + 1) :
    (Polynomial.C (f₂.coeff (d' + 1)) * f₁ - Polynomial.C (f₁.coeff (d' + 1)) * f₂).natDegree ≤ d' := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  by_cases hi1 : i = d' + 1
  · subst hi1; ring
  · have hlt : d' + 1 < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hlt)]
    ring

private lemma sign_table_closure (k : ℕ) :
    ∀ (d : ℕ) (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ))),
      (∀ f ∈ F, f.natDegree ≤ d) →
      ∃ G : Finset (MvPolynomial (Fin k) ℝ),
        ∀ x y : Fin k → ℝ,
          (∀ g ∈ G, rsign (g.eval x) = rsign (g.eval y)) →
          ∃ φ : ℝ ≃o ℝ, ∀ f ∈ F, ∀ t : ℝ,
            rsign ((evalPoly x f).eval t) = rsign ((evalPoly y f).eval (φ t)) := by
  intro d
  induction d with
  | zero =>
    intro F hF
    refine ⟨F.image (fun f => f.coeff 0), fun x y hxy => ⟨OrderIso.refl ℝ, fun f hf t => ?_⟩⟩
    have hf0 : f.natDegree = 0 := Nat.le_zero.mp (hF f hf)
    have hfx : evalPoly x f = Polynomial.C ((f.coeff 0).eval x) := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hf0]
      rw [evalPoly_C]
    have hfy : evalPoly y f = Polynomial.C ((f.coeff 0).eval y) := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hf0]
      rw [evalPoly_C]
    rw [hfx, hfy, Polynomial.eval_C, Polynomial.eval_C]
    exact hxy _ (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
  | succ d' ih =>
    intro F hF
    let d := d' + 1
    -- Stage 1: F1 of degree <= d'
    let F_lc : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      F.image (fun f => Polynomial.C (f.coeff d))
    let F_tr : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      F.image (fun f => polyTruncLe d' f)
    let F_der : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      F.image (fun f => f.derivative)
    let F_comb : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      (F ×ˢ F).image (fun p => Polynomial.C (p.2.coeff d) * p.1 - Polynomial.C (p.1.coeff d) * p.2)
    let F₁ : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) := F_lc ∪ F_tr ∪ F_der ∪ F_comb
    -- Stage 2: coefficients of F1 and truncations of F1
    let F_coeffs : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      (F₁ ×ˢ Finset.range (d' + 1)).image (fun p => Polynomial.C (p.1.coeff p.2))
    let F_truncs : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      (F₁ ×ˢ Finset.range (d' + 1)).image (fun p => polyTruncLe p.2 p.1)
    -- Stage 3: pseudo-remainders of F against truncations of F1 at degrees 1..d'
    let F_rems : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      ((F ×ˢ F₁) ×ˢ Finset.Icc 1 d').image (fun p => pseudoRem p.2 p.1.1 (polyTruncLe p.2 p.1.2))
    let F' : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      F₁ ∪ F_coeffs ∪ F_truncs ∪ F_rems
    have hF1_deg : ∀ q ∈ F₁, q.natDegree ≤ d' := by
      intro q hq
      simp only [F₁, Finset.mem_union] at hq
      rcases hq with ((hq | hq) | hq) | hq
      · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hq
        simp
      · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hq
        exact polyTruncLe_natDegree_le d' f
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hq
        exact (Polynomial.natDegree_derivative_le f).trans (Nat.sub_le_of_le_add (hF f hf))
      · obtain ⟨⟨f₁, f₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
        have hmem' := Finset.mem_product.mp hmem
        exact comb_natDegree_le (hF f₁ hmem'.1) (hF f₂ hmem'.2)
    have hF'_deg : ∀ q ∈ F', q.natDegree ≤ d' := by
      intro q hq
      simp only [F', Finset.mem_union] at hq
      rcases hq with ((hq | hq) | hq) | hq
      · exact hF1_deg q hq
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq; simp
      · obtain ⟨⟨p, m⟩, hm, rfl⟩ := Finset.mem_image.mp hq
        have hm' : m ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hm).2)
        exact (polyTruncLe_natDegree_le m p).trans hm'
      · obtain ⟨⟨⟨f, p⟩, m⟩, hm, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hm).2
        have hlt := pseudoRem_natDegree_lt hm1 f (polyTruncLe m p) (polyTruncLe_natDegree_le m p)
        dsimp only at hlt ⊢
        omega
    obtain ⟨G, hG⟩ := ih F' hF'_deg
    refine ⟨G, fun x y hxy => ?_⟩
    obtain ⟨φ', hφ'⟩ := hG x y hxy
    have hF1_sub : F₁ ⊆ F' := fun q hq =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
    have hφ1 : ∀ q ∈ F₁, ∀ t : ℝ, rsign ((evalPoly x q).eval t) = rsign ((evalPoly y q).eval (φ' t)) :=
      fun q hq t => hφ' q (hF1_sub hq) t
    -- Zero equivalence on F'
    have hzero_iff : ∀ q ∈ F', evalPoly x q = 0 ↔ evalPoly y q = 0 := by
      intro q hq
      rw [evalPoly_zero_iff_forall_rsign, evalPoly_zero_iff_forall_rsign]
      constructor
      · intro hx s
        have := hx (φ'.symm s)
        rw [hφ' q hq] at this
        simpa using this
      · intro hy t
        rw [hφ' q hq]
        exact hy (φ' t)
    -- Leading-coeff sign equality for all f in F
    have hlc_eq : ∀ f ∈ F, rsign ((f.coeff d).eval x) = rsign ((f.coeff d).eval y) := by
      intro f hf
      have hmem : Polynomial.C (f.coeff d) ∈ F₁ :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hf)))
      simpa [evalPoly_C] using hφ1 _ hmem 0
    -- All coefficients of q in F1 have matching rsign
    have hcoeff_F1_eq : ∀ q ∈ F₁, ∀ m ≤ d', rsign ((q.coeff m).eval x) = rsign ((q.coeff m).eval y) := by
      intro q hq m hm
      have hmem : Polynomial.C (q.coeff m) ∈ F' := by
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(q, m),
          Finset.mem_product.mpr ⟨hq, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩, rfl⟩
      simpa [evalPoly_C] using hφ' _ hmem 0
    -- Hence natDegree of evalPoly x q and evalPoly y q agree for all q in F1!
    have hdeg_F1_eq : ∀ q ∈ F₁, (evalPoly x q).natDegree = (evalPoly y q).natDegree := by
      intro q hq
      have hqdeg : q.natDegree ≤ d' := hF1_deg q hq
      have hc0 : ∀ i, (evalPoly x q).coeff i = 0 ↔ (evalPoly y q).coeff i = 0 := by
        intro i
        by_cases hi : i ≤ d'
        · rw [evalPoly_coeff, evalPoly_coeff]
          exact rsign_eq_iff_zero (hcoeff_F1_eq q hq i hi)
        · have hgt : q.natDegree < i := lt_of_le_of_lt hqdeg (not_le.mp hi)
          rw [evalPoly_coeff, evalPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          simp
      apply le_antisymm <;> refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      · exact (hc0 i).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
      · exact (hc0 i).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
    -- Root sets of F1
    let Rx := polyRootsFinset (F₁.image (evalPoly x))
    let Ry := polyRootsFinset (F₁.image (evalPoly y))
    have hR_bij : ∀ r : ℝ, r ∈ Rx ↔ φ' r ∈ Ry := by
      intro r
      simp only [Rx, Ry, mem_polyRootsFinset, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hnz, hzr⟩
        refine ⟨evalPoly y q, ⟨q, hq, rfl⟩, (hzero_iff q (hF1_sub hq)).not.mp hnz, ?_⟩
        exact (rsign_eq_iff_zero (hφ1 q hq r)).mp hzr
      · rintro ⟨_, ⟨q, hq, rfl⟩, hnz, hzr⟩
        refine ⟨evalPoly x q, ⟨q, hq, rfl⟩, (hzero_iff q (hF1_sub hq)).not.mpr hnz, ?_⟩
        exact (rsign_eq_iff_zero (hφ1 q hq r)).mpr hzr
    have hSameGap_iff : ∀ t₁ t₂ : ℝ, SameGap Rx t₁ t₂ ↔ SameGap Ry (φ' t₁) (φ' t₂) := by
      intro t₁ t₂
      have hlt_iff : ∀ a b, a < φ' b ↔ φ'.symm a < b := fun a b =>
        ⟨fun h => by simpa using φ'.symm.strictMono h, fun h => by simpa using φ'.strictMono h⟩
      have hgt_iff : ∀ a b, φ' a < b ↔ a < φ'.symm b := fun a b =>
        ⟨fun h => by simpa using φ'.symm.strictMono h, fun h => by simpa using φ'.strictMono h⟩
      constructor
      · intro h s hs
        have hmem : φ'.symm s ∈ Rx := (hR_bij (φ'.symm s)).mpr (by simpa using hs)
        have h1 := h (φ'.symm s) hmem
        exact ⟨by rw [hlt_iff, hlt_iff]; exact h1.1, by rw [hgt_iff, hgt_iff]; exact h1.2⟩
      · intro h r hr
        have h1 := h (φ' r) ((hR_bij r).mp hr)
        simp only [φ'.lt_iff_lt] at h1
        exact h1
    -- Step 2: Every f in F has matching rsign at every r in Rx!
    have hF_at_Rx : ∀ f ∈ F, ∀ r ∈ Rx,
        rsign ((evalPoly x f).eval r) = rsign ((evalPoly y f).eval (φ' r)) := by
      intro f hf r hr
      rw [mem_polyRootsFinset] at hr
      obtain ⟨_, hq_img, hqx_nz, hqx_r⟩ := hr
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq_img
      set m := (evalPoly x q).natDegree
      have hmy : (evalPoly y q).natDegree = m := (hdeg_F1_eq q hq).symm
      have hm_le : m ≤ d' := (evalPoly_natDegree_le x q).trans (hF1_deg q hq)
      have hm_pos : 1 ≤ m := by
        by_contra! hm0
        have hm_eq0 : m = 0 := by omega
        have hconst := Polynomial.eq_C_of_natDegree_eq_zero hm_eq0
        rw [hconst, Polynomial.eval_C] at hqx_r
        apply hqx_nz
        rw [hconst, hqx_r, map_zero]
      have hqy_nz : evalPoly y q ≠ 0 := (hzero_iff q (hF1_sub hq)).not.mp hqx_nz
      have hqy_r : (evalPoly y q).eval (φ' r) = 0 := (rsign_eq_iff_zero (hφ1 q hq r)).mp hqx_r
      let p := polyTruncLe m q
      have hrem_mem : pseudoRem m f p ∈ F' := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨((f, q), m),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hf, hq⟩, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩,
          rfl⟩
      have hp_deg : p.natDegree ≤ m := polyTruncLe_natDegree_le m q
      obtain ⟨quot, hdiv⟩ := pseudoRem_eq m f p hp_deg
      have hpx : evalPoly x p = evalPoly x q := by
        change (polyTruncLe m q).map (MvPolynomial.eval x) = evalPoly x q
        rw [map_polyTruncLe]
        exact polyTruncLe_eq_self (le_rfl : (evalPoly x q).natDegree ≤ m)
      have hpy : evalPoly y p = evalPoly y q := by
        change (polyTruncLe m q).map (MvPolynomial.eval y) = evalPoly y q
        rw [map_polyTruncLe]
        exact polyTruncLe_eq_self hmy.le
      have hpm_x : (p.coeff m).eval x = (evalPoly x q).leadingCoeff := by
        dsimp [p]; rw [polyTruncLe_coeff, if_pos le_rfl, ← evalPoly_coeff]; rfl
      have hpm_y : (p.coeff m).eval y = (evalPoly y q).leadingCoeff := by
        dsimp [p]; rw [polyTruncLe_coeff, if_pos le_rfl, ← evalPoly_coeff, ← hmy]; rfl
      have hdiv_x := congrArg (fun P => (evalPoly x P).eval r) hdiv
      have hdiv_y := congrArg (fun P => (evalPoly y P).eval (φ' r)) hdiv
      simp only [evalPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_add] at hdiv_x hdiv_y
      change ((p.coeff m).eval x) ^ (f.natDegree + 1 - m) * (evalPoly x f).eval r =
        (evalPoly x quot).eval r * (evalPoly x p).eval r + (evalPoly x (pseudoRem m f p)).eval r at hdiv_x
      change ((p.coeff m).eval y) ^ (f.natDegree + 1 - m) * (evalPoly y f).eval (φ' r) =
        (evalPoly y quot).eval (φ' r) * (evalPoly y p).eval (φ' r) +
          (evalPoly y (pseudoRem m f p)).eval (φ' r) at hdiv_y
      rw [hpx, hqx_r, mul_zero, zero_add, hpm_x] at hdiv_x
      rw [hpy, hqy_r, mul_zero, zero_add, hpm_y] at hdiv_y
      have hrem_sig : rsign ((evalPoly x (pseudoRem m f p)).eval r) =
          rsign ((evalPoly y (pseudoRem m f p)).eval (φ' r)) := hφ' _ hrem_mem r
      rw [← hdiv_x, ← hdiv_y, rsign_mul, rsign_mul, rsign_pow, rsign_pow] at hrem_sig
      have hlc_q : rsign (evalPoly x q).leadingCoeff = rsign (evalPoly y q).leadingCoeff := by
        rw [← hpm_x, ← hpm_y]
        dsimp [p]; rw [polyTruncLe_coeff, if_pos le_rfl]
        exact hcoeff_F1_eq q hq m hm_le
      rw [hlc_q] at hrem_sig
      have hlc_ynz : (evalPoly y q).leadingCoeff ^ (f.natDegree + 1 - m) ≠ 0 :=
        pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hqy_nz)
      rw [← rsign_pow] at hrem_sig
      exact rsign_cancel_left hlc_ynz hrem_sig
    -- Helper: for active f in F (leading coeff at d nonzero), derivative roots lie in Rx/Ry
    have hact_props : ∀ f ∈ F, (f.coeff d).eval x ≠ 0 →
        evalPoly x f ≠ 0 ∧ evalPoly y f ≠ 0 ∧
        (evalPoly x f).natDegree = d ∧ (evalPoly y f).natDegree = d ∧
        (evalPoly x f).leadingCoeff = (f.coeff d).eval x ∧
        (evalPoly y f).leadingCoeff = (f.coeff d).eval y ∧
        (evalPoly x f).derivative ≠ 0 ∧ (evalPoly y f).derivative ≠ 0 ∧
        (∀ r, (evalPoly x f).derivative.eval r = 0 → r ∈ Rx) ∧
        (∀ r, (evalPoly y f).derivative.eval r = 0 → r ∈ Ry) := by
      intro f hf hlcx
      have hlcy : (f.coeff d).eval y ≠ 0 := (rsign_eq_iff_zero (hlc_eq f hf)).not.mp hlcx
      have hdx : (evalPoly x f).natDegree = d := by
        apply le_antisymm ((evalPoly_natDegree_le x f).trans (hF f hf))
        exact Polynomial.le_natDegree_of_ne_zero (by rw [evalPoly_coeff]; exact hlcx)
      have hdy : (evalPoly y f).natDegree = d := by
        apply le_antisymm ((evalPoly_natDegree_le y f).trans (hF f hf))
        exact Polynomial.le_natDegree_of_ne_zero (by rw [evalPoly_coeff]; exact hlcy)
      have hfx0 : evalPoly x f ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdx; omega
      have hfy0 : evalPoly y f ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdy; omega
      have hlcx_eq : (evalPoly x f).leadingCoeff = (f.coeff d).eval x := by
        rw [Polynomial.leadingCoeff, hdx, evalPoly_coeff]
      have hlcy_eq : (evalPoly y f).leadingCoeff = (f.coeff d).eval y := by
        rw [Polynomial.leadingCoeff, hdy, evalPoly_coeff]
      have hderx0 : (evalPoly x f).derivative ≠ 0 := by
        intro h0
        have hc := congrArg (fun p => p.coeff d') h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, evalPoly_coeff] at hc
        have hcast : (d' : ℝ) + 1 ≠ 0 := by positivity
        exact hlcx ((mul_eq_zero.mp hc).resolve_right hcast)
      have hdery0 : (evalPoly y f).derivative ≠ 0 := by
        intro h0
        have hc := congrArg (fun p => p.coeff d') h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, evalPoly_coeff] at hc
        have hcast : (d' : ℝ) + 1 ≠ 0 := by positivity
        exact hlcy ((mul_eq_zero.mp hc).resolve_right hcast)
      have hder_mem : f.derivative ∈ F₁ :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
      refine ⟨hfx0, hfy0, hdx, hdy, hlcx_eq, hlcy_eq, hderx0, hdery0, ?_, ?_⟩
      · intro r hr
        rw [mem_polyRootsFinset]
        refine ⟨evalPoly x f.derivative, Finset.mem_image.mpr ⟨f.derivative, hder_mem, rfl⟩,
          by rwa [evalPoly_derivative], by rwa [evalPoly_derivative]⟩
      · intro r hr
        rw [mem_polyRootsFinset]
        refine ⟨evalPoly y f.derivative, Finset.mem_image.mpr ⟨f.derivative, hder_mem, rfl⟩,
          by rwa [evalPoly_derivative], by rwa [evalPoly_derivative]⟩
    -- Helper: gapLeftSign and gapRightSign agree between (Rx, evalPoly x f, t₀) and (Ry, evalPoly y f, φ' t₀)
    have hgapLR_eq : ∀ f ∈ F, (f.coeff d).eval x ≠ 0 → ∀ t₀ : ℝ, t₀ ∉ Rx →
        gapLeftSign Rx (evalPoly x f) t₀ = gapLeftSign Ry (evalPoly y f) (φ' t₀) ∧
        gapRightSign Rx (evalPoly x f) t₀ = gapRightSign Ry (evalPoly y f) (φ' t₀) := by
      intro f hf hlcx t₀ ht0
      obtain ⟨_, _, hdx, hdy, hlcx_eq, hlcy_eq, _, _, _, _⟩ := hact_props f hf hlcx
      have hder_mem : f.derivative ∈ F₁ :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
      have hder_eq : rsign ((evalPoly x f).derivative.eval t₀) =
          rsign ((evalPoly y f).derivative.eval (φ' t₀)) := by
        rw [← evalPoly_derivative, ← evalPoly_derivative]
        exact hφ1 _ hder_mem t₀
      have hfiltL : (Ry.filter (· < φ' t₀)) = (Rx.filter (· < t₀)).image φ' := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · intro ⟨hsR, hslt⟩
          refine ⟨φ'.symm s, ⟨(hR_bij _).mpr (by simpa using hsR), ?_⟩, by simp⟩
          rw [← φ'.lt_iff_lt]; simpa using hslt
        · rintro ⟨r, ⟨hrR, hrlt⟩, rfl⟩
          exact ⟨(hR_bij r).mp hrR, φ'.strictMono hrlt⟩
      have hfiltR : (Ry.filter (φ' t₀ < ·)) = (Rx.filter (t₀ < ·)).image φ' := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · intro ⟨hsR, hslt⟩
          refine ⟨φ'.symm s, ⟨(hR_bij _).mpr (by simpa using hsR), ?_⟩, by simp⟩
          rw [← φ'.lt_iff_lt]; simpa using hslt
        · rintro ⟨r, ⟨hrR, hrlt⟩, rfl⟩
          exact ⟨(hR_bij r).mp hrR, φ'.strictMono hrlt⟩
      constructor
      · unfold gapLeftSign
        by_cases hLx : (Rx.filter (· < t₀)).Nonempty
        · have hLy : (Ry.filter (· < φ' t₀)).Nonempty := by rw [hfiltL]; exact hLx.image _
          rw [dif_pos hLx, dif_pos hLy]
          set a := (Rx.filter (· < t₀)).max' hLx
          have hmax : (Ry.filter (· < φ' t₀)).max' hLy = φ' a := by
            apply le_antisymm
            · apply Finset.max'_le
              intro s hs
              rw [hfiltL, Finset.mem_image] at hs
              obtain ⟨r, hr, rfl⟩ := hs
              exact φ'.monotone (Finset.le_max' _ r hr)
            · apply Finset.le_max'
              rw [hfiltL]
              exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hLx)
          rw [hmax]
          have haRx : a ∈ Rx := (Finset.mem_filter.mp (Finset.max'_mem _ hLx)).1
          have hfa_sig := hF_at_Rx f hf a haRx
          by_cases hfa : (evalPoly x f).eval a = 0
          · have hfb : (evalPoly y f).eval (φ' a) = 0 := (rsign_eq_iff_zero hfa_sig).mp hfa
            rw [if_pos hfa, if_pos hfb, hder_eq]
          · have hfb : (evalPoly y f).eval (φ' a) ≠ 0 := (rsign_eq_iff_zero hfa_sig).not.mp hfa
            rw [if_neg hfa, if_neg hfb, hfa_sig]
        · have hLy : ¬ (Ry.filter (· < φ' t₀)).Nonempty := by
            rw [hfiltL]; intro ⟨_, hmem⟩; obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hmem; exact hLx ⟨r, hr⟩
          rw [dif_neg hLx, dif_neg hLy, hdx, hdy, hlcx_eq, hlcy_eq, hlc_eq f hf]
      · unfold gapRightSign
        by_cases hRx' : (Rx.filter (t₀ < ·)).Nonempty
        · have hRy' : (Ry.filter (φ' t₀ < ·)).Nonempty := by rw [hfiltR]; exact hRx'.image _
          rw [dif_pos hRx', dif_pos hRy']
          set b := (Rx.filter (t₀ < ·)).min' hRx'
          have hmin : (Ry.filter (φ' t₀ < ·)).min' hRy' = φ' b := by
            apply le_antisymm
            · apply Finset.min'_le
              rw [hfiltR]
              exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hRx')
            · apply Finset.le_min'
              intro s hs
              rw [hfiltR, Finset.mem_image] at hs
              obtain ⟨r, hr, rfl⟩ := hs
              exact φ'.monotone (Finset.min'_le _ r hr)
          rw [hmin]
          have hbRx : b ∈ Rx := (Finset.mem_filter.mp (Finset.min'_mem _ hRx')).1
          have hfb_sig := hF_at_Rx f hf b hbRx
          by_cases hfb : (evalPoly x f).eval b = 0
          · have hfc : (evalPoly y f).eval (φ' b) = 0 := (rsign_eq_iff_zero hfb_sig).mp hfb
            rw [if_pos hfb, if_pos hfc, hder_eq]
          · have hfc : (evalPoly y f).eval (φ' b) ≠ 0 := (rsign_eq_iff_zero hfb_sig).not.mp hfb
            rw [if_neg hfb, if_neg hfc, hfb_sig]
        · have hRy' : ¬ (Ry.filter (φ' t₀ < ·)).Nonempty := by
            rw [hfiltR]; intro ⟨_, hmem⟩; obtain ⟨r, hr, _⟩ := Finset.mem_image.mp hmem; exact hRx' ⟨r, hr⟩
          rw [dif_neg hRx', dif_neg hRy', hlcx_eq, hlcy_eq, hlc_eq f hf]
    -- Helper: relative sign of f₂ at a gap root of f₁
    have hrel_sign : ∀ f₁ ∈ F, ∀ f₂ ∈ F,
        (f₁.coeff d).eval x ≠ 0 →
        ∀ t₁ u₁ : ℝ, t₁ ∉ Rx → SameGap Ry (φ' t₁) u₁ →
          (evalPoly x f₁).eval t₁ = 0 → (evalPoly y f₁).eval u₁ = 0 →
          rsign ((evalPoly x f₂).eval t₁) = rsign ((evalPoly y f₂).eval u₁) := by
      intro f₁ hf₁ f₂ hf₂ hlc1x t₁ u₁ ht1 hgu1 h1x h1y
      let h := Polynomial.C (f₂.coeff d) * f₁ - Polynomial.C (f₁.coeff d) * f₂
      have hh_mem : h ∈ F₁ := by
        simp only [F₁, F_comb, Finset.mem_union, Finset.mem_image]
        right
        exact ⟨(f₁, f₂), Finset.mem_product.mpr ⟨hf₁, hf₂⟩, rfl⟩
      have hh_eq_x : (evalPoly x h).eval t₁ = -((f₁.coeff d).eval x) * (evalPoly x f₂).eval t₁ := by
        dsimp [h]; rw [evalPoly_sub_comb]; simp [h1x]
      have hh_eq_y : (evalPoly y h).eval u₁ = -((f₁.coeff d).eval y) * (evalPoly y f₂).eval u₁ := by
        dsimp [h]; rw [evalPoly_sub_comb]; simp [h1y]
      have hh_gap : rsign ((evalPoly y h).eval (φ' t₁)) = rsign ((evalPoly y h).eval u₁) := by
        apply poly_rsign_const_on_gap _ hgu1 ((hR_bij t₁).not.mp ht1)
        intro hnz r hr
        rw [mem_polyRootsFinset]
        exact ⟨evalPoly y h, Finset.mem_image.mpr ⟨h, hh_mem, rfl⟩, hnz, hr⟩
      have hh_sig : rsign ((evalPoly x h).eval t₁) = rsign ((evalPoly y h).eval u₁) :=
        (hφ1 h hh_mem t₁).trans hh_gap
      rw [hh_eq_x, hh_eq_y, rsign_mul, rsign_mul, rsign_neg_val, rsign_neg_val,
        hlc_eq f₁ hf₁] at hh_sig
      have hlc1y : -((f₁.coeff d).eval y) ≠ 0 :=
        neg_ne_zero.mpr ((rsign_eq_iff_zero (hlc_eq f₁ hf₁)).not.mp hlc1x)
      rw [← rsign_neg_val] at hh_sig
      exact rsign_cancel_left hlc1y hh_sig
    -- Full root sets Sx = Rx ∪ roots(F_x), Sy = Ry ∪ roots(F_y)
    let Sx : Finset ℝ := Rx ∪ polyRootsFinset (F.image (evalPoly x))
    let Sy : Finset ℝ := Ry ∪ polyRootsFinset (F.image (evalPoly y))
    -- Every t in Sx \ Rx is a root of some active f in F
    have hSx_act : ∀ t ∈ Sx, t ∉ Rx →
        ∃ f ∈ F, (f.coeff d).eval x ≠ 0 ∧ (evalPoly x f).eval t = 0 := by
      intro t ht htRx
      have htF : t ∈ polyRootsFinset (F.image (evalPoly x)) :=
        (Finset.mem_union.mp ht).resolve_left htRx
      rw [mem_polyRootsFinset] at htF
      obtain ⟨_, hf_img, hfx_nz, hfx_t⟩ := htF
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf_img
      by_cases hlc : (f.coeff d).eval x = 0
      · exfalso
        apply htRx
        have heq_tr : evalPoly x f = evalPoly x (polyTruncLe d' f) := by
          ext i
          rw [evalPoly_coeff, evalPoly_coeff, polyTruncLe_coeff]
          by_cases hi : i ≤ d'
          · rw [if_pos hi]
          · rw [if_neg hi]
            by_cases hid : i = d
            · subst hid; exact hlc
            · have hgt : f.natDegree < i := lt_of_le_of_lt (hF f hf) (by omega)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have htr_mem : polyTruncLe d' f ∈ F₁ :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hf)))
        rw [mem_polyRootsFinset]
        exact ⟨evalPoly x (polyTruncLe d' f), Finset.mem_image.mpr ⟨_, htr_mem, rfl⟩,
          by rwa [← heq_tr], by rwa [← heq_tr]⟩
      · exact ⟨f, hf, hlc, hfx_t⟩
    have hSy_act : ∀ u ∈ Sy, u ∉ Ry →
        ∃ f ∈ F, (f.coeff d).eval x ≠ 0 ∧ (evalPoly y f).eval u = 0 := by
      intro u hu huRy
      have huF : u ∈ polyRootsFinset (F.image (evalPoly y)) :=
        (Finset.mem_union.mp hu).resolve_left huRy
      rw [mem_polyRootsFinset] at huF
      obtain ⟨_, hf_img, hfy_nz, hfy_u⟩ := huF
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf_img
      by_cases hlc : (f.coeff d).eval x = 0
      · exfalso
        apply huRy
        have hlcy : (f.coeff d).eval y = 0 := (rsign_eq_iff_zero (hlc_eq f hf)).mp hlc
        have heq_tr : evalPoly y f = evalPoly y (polyTruncLe d' f) := by
          ext i
          rw [evalPoly_coeff, evalPoly_coeff, polyTruncLe_coeff]
          by_cases hi : i ≤ d'
          · rw [if_pos hi]
          · rw [if_neg hi]
            by_cases hid : i = d
            · subst hid; exact hlcy
            · have hgt : f.natDegree < i := lt_of_le_of_lt (hF f hf) (by omega)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have htr_mem : polyTruncLe d' f ∈ F₁ :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hf)))
        rw [mem_polyRootsFinset]
        exact ⟨evalPoly y (polyTruncLe d' f), Finset.mem_image.mpr ⟨_, htr_mem, rfl⟩,
          by rwa [← heq_tr], by rwa [← heq_tr]⟩
      · exact ⟨f, hf, hlc, hfy_u⟩
    -- Existence of matching root in y-gap for any active root in x-gap
    have hex_y_root : ∀ t : ℝ, t ∉ Rx → ∀ f ∈ F, (f.coeff d).eval x ≠ 0 →
        (evalPoly x f).eval t = 0 →
        ∃ u : ℝ, SameGap Ry (φ' t) u ∧ (evalPoly y f).eval u = 0 := by
      intro t htRx f hf hlc hft
      obtain ⟨hfx0, hfy0, _, _, _, _, hderx0, hdery0, hrx, hry⟩ := hact_props f hf hlc
      have hne_x : gapLeftSign Rx (evalPoly x f) t ≠ gapRightSign Rx (evalPoly x f) t :=
        (gap_has_root_iff hfx0 hderx0 hrx htRx).mp ⟨t, sameGap_refl Rx t, hft⟩
      have ⟨hL, hR⟩ := hgapLR_eq f hf hlc t htRx
      rw [hL, hR] at hne_x
      exact (gap_has_root_iff hfy0 hdery0 hry ((hR_bij t).not.mp htRx)).mpr hne_x
    have hex_x_root : ∀ u : ℝ, u ∉ Ry → ∀ f ∈ F, (f.coeff d).eval x ≠ 0 →
        (evalPoly y f).eval u = 0 →
        ∃ t : ℝ, SameGap Rx (φ'.symm u) t ∧ (evalPoly x f).eval t = 0 := by
      intro u huRy f hf hlc hfu
      obtain ⟨hfx0, hfy0, _, _, _, _, hderx0, hdery0, hrx, hry⟩ := hact_props f hf hlc
      have ht0 : φ'.symm u ∉ Rx := fun h => huRy (by simpa using (hR_bij _).mp h)
      have hne_y : gapLeftSign Ry (evalPoly y f) (φ' (φ'.symm u)) ≠
          gapRightSign Ry (evalPoly y f) (φ' (φ'.symm u)) := by
        simp only [OrderIso.apply_symm_apply]
        exact (gap_has_root_iff hfy0 hdery0 hry huRy).mp ⟨u, sameGap_refl Ry u, hfu⟩
      have ⟨hL, hR⟩ := hgapLR_eq f hf hlc (φ'.symm u) ht0
      rw [← hL, ← hR] at hne_y
      exact (gap_has_root_iff hfx0 hderx0 hrx ht0).mpr hne_y
    -- Define the matching map g : ℝ → ℝ on Sx
    let g : ℝ → ℝ := fun t =>
      if h : t ∈ Rx then φ' t
      else if h2 : t ∈ Sx then
        let f := (hSx_act t h2 h).choose
        let hf := (hSx_act t h2 h).choose_spec
        (hex_y_root t h f hf.1 hf.2.1 hf.2.2).choose
      else φ' t
    -- Key specification of g on Sx \ Rx: for EVERY f in F with active lc, g t is in the same gap as φ' t
    -- and preserves roots of ALL active f in F!
    have hg_gap_root : ∀ t ∈ Sx, t ∉ Rx →
        SameGap Ry (φ' t) (g t) ∧
        ∀ f ∈ F, (f.coeff d).eval x ≠ 0 →
          ((evalPoly x f).eval t = 0 ↔ (evalPoly y f).eval (g t) = 0) := by
      intro t htSx htRx
      have hg_def : g t = (hex_y_root t htRx (hSx_act t htSx htRx).choose
          (hSx_act t htSx htRx).choose_spec.1
          (hSx_act t htSx htRx).choose_spec.2.1
          (hSx_act t htSx htRx).choose_spec.2.2).choose := by
        dsimp [g]; rw [dif_neg htRx, dif_pos htSx]
      set f₁ := (hSx_act t htSx htRx).choose
      have hf₁ := (hSx_act t htSx htRx).choose_spec
      have hspec := (hex_y_root t htRx f₁ hf₁.1 hf₁.2.1 hf₁.2.2).choose_spec
      rw [← hg_def] at hspec
      refine ⟨hspec.1, fun f hf _ => ?_⟩
      have hrel := hrel_sign f₁ hf₁.1 f hf hf₁.2.1 t (g t) htRx hspec.1 hf₁.2.2 hspec.2
      exact rsign_eq_iff_zero hrel
    have hg_mem : ∀ t ∈ Sx, g t ∈ Sy := by
      intro t htSx
      by_cases htRx : t ∈ Rx
      · have : g t = φ' t := by dsimp [g]; rw [dif_pos htRx]
        rw [this]
        exact Finset.mem_union_left _ ((hR_bij t).mp htRx)
      · obtain ⟨f, hf, hlc, hft⟩ := hSx_act t htSx htRx
        obtain ⟨_, hiff⟩ := hg_gap_root t htSx htRx
        have hfy_gt : (evalPoly y f).eval (g t) = 0 := (hiff f hf hlc).mp hft
        have hfy0 := (hact_props f hf hlc).2.1
        apply Finset.mem_union_right
        rw [mem_polyRootsFinset]
        exact ⟨evalPoly y f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, hfy0, hfy_gt⟩
    -- Strict monotonicity of g on Sx!
    have hg_mono : ∀ t₁ ∈ Sx, ∀ t₂ ∈ Sx, t₁ < t₂ → g t₁ < g t₂ := by
      intro t₁ ht₁ t₂ ht₂ hlt
      by_cases h1R : t₁ ∈ Rx <;> by_cases h2R : t₂ ∈ Rx
      · have e1 : g t₁ = φ' t₁ := by dsimp [g]; rw [dif_pos h1R]
        have e2 : g t₂ = φ' t₂ := by dsimp [g]; rw [dif_pos h2R]
        rw [e1, e2]; exact φ'.strictMono hlt
      · have e1 : g t₁ = φ' t₁ := by dsimp [g]; rw [dif_pos h1R]
        obtain ⟨hgap2, _⟩ := hg_gap_root t₂ ht₂ h2R
        rw [e1]
        exact (hgap2 (φ' t₁) ((hR_bij t₁).mp h1R)).1.mp (φ'.strictMono hlt)
      · have e2 : g t₂ = φ' t₂ := by dsimp [g]; rw [dif_pos h2R]
        obtain ⟨hgap1, _⟩ := hg_gap_root t₁ ht₁ h1R
        rw [e2]
        exact (hgap1 (φ' t₂) ((hR_bij t₂).mp h2R)).2.mp (φ'.strictMono hlt)
      · obtain ⟨hgap1, hiff1⟩ := hg_gap_root t₁ ht₁ h1R
        obtain ⟨hgap2, hiff2⟩ := hg_gap_root t₂ ht₂ h2R
        by_cases hsg : SameGap Rx t₁ t₂
        · -- Same gap! Use f₂ active at t₂ and hrel_sign!
          obtain ⟨f₁, hf₁, hlc₁, h1x⟩ := hSx_act t₁ ht₁ h1R
          obtain ⟨f₂, hf₂, hlc₂, h2x⟩ := hSx_act t₂ ht₂ h2R
          have h1y : (evalPoly y f₁).eval (g t₁) = 0 := (hiff1 f₁ hf₁ hlc₁).mp h1x
          have h2y : (evalPoly y f₂).eval (g t₂) = 0 := (hiff2 f₂ hf₂ hlc₂).mp h2x
          have hrel := hrel_sign f₁ hf₁ f₂ hf₂ hlc₁ t₁ (g t₁) h1R hgap1 h1x h1y
          obtain ⟨_, _, _, _, _, _, hder2x, hder2y, hr2x, hr2y⟩ := hact_props f₂ hf₂ hlc₂
          have hsign_x := (gap_rsign_of_root hder2x hr2x h1R hsg (sameGap_refl Rx t₁) h2x).1 hlt
          have hsg_y : SameGap Ry (φ' t₁) (φ' t₂) := (hSameGap_iff t₁ t₂).mp hsg
          have hgt1_gt2 : SameGap Ry (g t₁) (g t₂) :=
            sameGap_trans (sameGap_symm hgap1) (sameGap_trans hsg_y hgap2)
          have hder2_mem : f₂.derivative ∈ F₁ :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf₂))
          have hder2_eq : rsign ((evalPoly x f₂).derivative.eval t₁) =
              rsign ((evalPoly y f₂).derivative.eval (g t₁)) := by
            rw [← evalPoly_derivative, ← evalPoly_derivative]
            refine (hφ1 _ hder2_mem t₁).trans ?_
            apply poly_rsign_const_on_gap _ hgap1 ((hR_bij t₁).not.mp h1R)
            intro hnz r hr
            rw [mem_polyRootsFinset]
            exact ⟨evalPoly y f₂.derivative, Finset.mem_image.mpr ⟨_, hder2_mem, rfl⟩, hnz, hr⟩
          have hgt1_not : g t₁ ∉ Ry := sameGap_notMem hgap1 ((hR_bij t₁).not.mp h1R)
          have hd2y_nz : (evalPoly y f₂).derivative.eval (g t₁) ≠ 0 :=
            fun hz => hgt1_not (hr2y (g t₁) hz)
          have hsign_y : rsign ((evalPoly y f₂).eval (g t₁)) =
              -rsign ((evalPoly y f₂).derivative.eval (g t₁)) := by
            rw [← hrel, hsign_x, hder2_eq]
          rcases lt_trichotomy (g t₁) (g t₂) with hlt' | heq' | hgt'
          · exact hlt'
          · exfalso
            rw [heq'] at hd2y_nz
            rw [heq', h2y, rsign_zero] at hsign_y
            exact hd2y_nz (rsign_eq_zero_iff.mp (by omega))
          · exfalso
            have hcontra := (gap_rsign_of_root hder2y hr2y hgt1_not hgt1_gt2 (sameGap_refl Ry (g t₁)) h2y).2 hgt'
            have hds : rsign ((evalPoly y f₂).derivative.eval (g t₁)) = 1 ∨
                rsign ((evalPoly y f₂).derivative.eval (g t₁)) = -1 := by
              rcases lt_or_gt_of_ne hd2y_nz with h | h
              · exact Or.inr (rsign_neg h)
              · exact Or.inl (rsign_pos h)
            rcases hds with h1 | h1 <;> omega
        · -- Different gaps: some r in Rx separates t₁ < r < t₂!
          have hsep : ∃ r ∈ Rx, t₁ < r ∧ r < t₂ := by
            by_contra hno
            push Not at hno
            apply hsg
            intro r hr
            have hne1 : r ≠ t₁ := fun he => h1R (he ▸ hr)
            have hne2 : r ≠ t₂ := fun he => h2R (he ▸ hr)
            constructor
            · constructor
              · intro h; exact lt_trans h hlt
              · intro h
                rcases lt_or_gt_of_ne hne1 with h1 | h1
                · exact h1
                · exact absurd (hno r hr h1) (not_le.mpr h)
            · constructor
              · intro h; exact lt_of_le_of_ne (hno r hr h) hne2.symm
              · intro h; exact lt_trans hlt h
          obtain ⟨r, hr, hr1, hr2⟩ := hsep
          have h1 : g t₁ < φ' r := (hgap1 (φ' r) ((hR_bij r).mp hr)).2.mp (φ'.strictMono hr1)
          have h2 : φ' r < g t₂ := (hgap2 (φ' r) ((hR_bij r).mp hr)).1.mp (φ'.strictMono hr2)
          exact lt_trans h1 h2
    -- Surjectivity of g onto Sy
    have hg_surj : ∀ u ∈ Sy, ∃ t ∈ Sx, g t = u := by
      intro u huSy
      by_cases huRy : u ∈ Ry
      · refine ⟨φ'.symm u, Finset.mem_union_left _ ((hR_bij _).mpr (by simpa using huRy)), ?_⟩
        dsimp [g]
        rw [dif_pos ((hR_bij _).mpr (by simpa using huRy))]
        simp
      · obtain ⟨f, hf, hlc, hfu⟩ := hSy_act u huSy huRy
        obtain ⟨t, hgt, hft⟩ := hex_x_root u huRy f hf hlc hfu
        have ht0 : φ'.symm u ∉ Rx := fun h => huRy (by simpa using (hR_bij _).mp h)
        have htRx : t ∉ Rx := sameGap_notMem hgt ht0
        have htSx : t ∈ Sx := by
          apply Finset.mem_union_right
          rw [mem_polyRootsFinset]
          exact ⟨evalPoly x f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, (hact_props f hf hlc).1, hft⟩
        obtain ⟨hgap_gt, hiff_gt⟩ := hg_gap_root t htSx htRx
        have hfy_gt : (evalPoly y f).eval (g t) = 0 := (hiff_gt f hf hlc).mp hft
        have hsg_y : SameGap Ry u (φ' t) := by
          have := (hSameGap_iff (φ'.symm u) t).mp hgt
          simpa using this
        have hsame_u_gt : SameGap Ry u (g t) := sameGap_trans hsg_y hgap_gt
        obtain ⟨_, _, _, _, _, _, _, hdery, _, hry⟩ := hact_props f hf hlc
        have heq : g t = u :=
          gap_root_unique hdery hry huRy hsame_u_gt (sameGap_refl Ry u) hfy_gt hfu
        exact ⟨t, htSx, heq⟩
    -- Build the piecewise-linear OrderIso φ : ℝ ≃o ℝ extending g on Sx!
    obtain ⟨φ, hφ_eq⟩ := exists_orderIso_of_finset_bij g hg_mem hg_mono hg_surj
    refine ⟨φ, fun f hf t => ?_⟩
    -- First check that φ maps Rx onto Ry via φ'
    have hφ_on_Rx : ∀ r ∈ Rx, φ r = φ' r := by
      intro r hr
      rw [hφ_eq r (Finset.mem_union_left _ hr)]
      dsimp [g]; rw [dif_pos hr]
    have hφ_gap : ∀ t₀ : ℝ, t₀ ∉ Rx → SameGap Ry (φ' t₀) (φ t₀) := by
      intro t₀ ht0 s hs
      have hr : φ'.symm s ∈ Rx := (hR_bij _).mpr (by simpa using hs)
      have hφr : φ (φ'.symm s) = s := by rw [hφ_on_Rx _ hr]; simp
      constructor
      · calc s < φ' t₀ ↔ φ'.symm s < t₀ :=
            ⟨fun h => by simpa using φ'.symm.strictMono h, fun h => by simpa using φ'.strictMono h⟩
          _ ↔ φ (φ'.symm s) < φ t₀ := φ.lt_iff_lt.symm
          _ ↔ s < φ t₀ := by rw [hφr]
      · calc φ' t₀ < s ↔ t₀ < φ'.symm s :=
            ⟨fun h => by simpa using φ'.symm.strictMono h, fun h => by simpa using φ'.strictMono h⟩
          _ ↔ φ t₀ < φ (φ'.symm s) := φ.lt_iff_lt.symm
          _ ↔ φ t₀ < s := by rw [hφr]
    -- Case A: (f.coeff d).eval x = 0 (reduces to polyTruncLe d' f ∈ F₁)
    by_cases hlc : (f.coeff d).eval x = 0
    · have hlcy : (f.coeff d).eval y = 0 := (rsign_eq_iff_zero (hlc_eq f hf)).mp hlc
      have heq_x : evalPoly x f = evalPoly x (polyTruncLe d' f) := by
        ext i; rw [evalPoly_coeff, evalPoly_coeff, polyTruncLe_coeff]
        by_cases hi : i ≤ d'
        · rw [if_pos hi]
        · rw [if_neg hi]
          by_cases hid : i = d
          · subst hid; exact hlc
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hF f hf) (by omega))]
      have heq_y : evalPoly y f = evalPoly y (polyTruncLe d' f) := by
        ext i; rw [evalPoly_coeff, evalPoly_coeff, polyTruncLe_coeff]
        by_cases hi : i ≤ d'
        · rw [if_pos hi]
        · rw [if_neg hi]
          by_cases hid : i = d
          · subst hid; exact hlcy
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hF f hf) (by omega))]
      have htr_mem : polyTruncLe d' f ∈ F₁ :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hf)))
      rw [heq_x, heq_y]
      by_cases htRx : t ∈ Rx
      · rw [hφ_on_Rx t htRx]; exact hφ1 _ htr_mem t
      · refine (hφ1 _ htr_mem t).trans ?_
        apply poly_rsign_const_on_gap _ (hφ_gap t htRx) ((hR_bij t).not.mp htRx)
        intro hnz r hr
        rw [mem_polyRootsFinset]
        exact ⟨evalPoly y (polyTruncLe d' f), Finset.mem_image.mpr ⟨_, htr_mem, rfl⟩, hnz, hr⟩
    -- Case B: (f.coeff d).eval x ≠ 0 (active polynomial of degree d >= 1)
    · by_cases htRx : t ∈ Rx
      · rw [hφ_on_Rx t htRx]; exact hF_at_Rx f hf t htRx
      · obtain ⟨hfx0, hfy0, _, _, _, _, hderx, hdery, hrx, hry⟩ := hact_props f hf hlc
        have hder_mem : f.derivative ∈ F₁ :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
        have hder_eq : rsign ((evalPoly x f).derivative.eval t) =
            rsign ((evalPoly y f).derivative.eval (φ t)) := by
          rw [← evalPoly_derivative, ← evalPoly_derivative]
          refine (hφ1 _ hder_mem t).trans ?_
          apply poly_rsign_const_on_gap _ (hφ_gap t htRx) ((hR_bij t).not.mp htRx)
          intro hnz r hr
          rw [mem_polyRootsFinset]
          exact ⟨evalPoly y f.derivative, Finset.mem_image.mpr ⟨_, hder_mem, rfl⟩, hnz, hr⟩
        have hφt_not : φ t ∉ Ry := sameGap_notMem (hφ_gap t htRx) ((hR_bij t).not.mp htRx)
        -- Check whether f_x has a root in the Rx-gap of t
        by_cases hhas : ∃ r : ℝ, SameGap Rx t r ∧ (evalPoly x f).eval r = 0
        · obtain ⟨r, hr_gap, hfr0⟩ := hhas
          have hr_not : r ∉ Rx := sameGap_notMem hr_gap htRx
          have hr_Sx : r ∈ Sx := by
            apply Finset.mem_union_right
            rw [mem_polyRootsFinset]
            exact ⟨evalPoly x f, Finset.mem_image.mpr ⟨f, hf, rfl⟩, hfx0, hfr0⟩
          have hφr_eq : φ r = g r := hφ_eq r hr_Sx
          obtain ⟨hgr_gap, hgr_iff⟩ := hg_gap_root r hr_Sx hr_not
          have hfy_φr : (evalPoly y f).eval (φ r) = 0 := hφr_eq ▸ (hgr_iff f hf hlc).mp hfr0
          have hφr_gap_φt : SameGap Ry (φ t) (φ r) := by
            have h1 := (hSameGap_iff t r).mp hr_gap
            rw [hφr_eq]
            exact sameGap_trans (sameGap_symm (hφ_gap t htRx)) (sameGap_trans h1 hgr_gap)
          rcases lt_trichotomy t r with hlt | rfl | hgt
          · rw [(gap_rsign_of_root hderx hrx htRx hr_gap (sameGap_refl Rx t) hfr0).1 hlt,
                (gap_rsign_of_root hdery hry hφt_not hφr_gap_φt (sameGap_refl Ry (φ t)) hfy_φr).1
                  (φ.strictMono hlt),
                hder_eq]
          · rw [hfr0, hfy_φr]
          · rw [(gap_rsign_of_root hderx hrx htRx hr_gap (sameGap_refl Rx t) hfr0).2 hgt,
                (gap_rsign_of_root hdery hry hφt_not hφr_gap_φt (sameGap_refl Ry (φ t)) hfy_φr).2
                  (φ.strictMono hgt),
                hder_eq]
        · -- No root in the Rx-gap of t, hence also no root in the Ry-gap of φ' t (and φ t)!
          have hLR_x : gapLeftSign Rx (evalPoly x f) t = gapRightSign Rx (evalPoly x f) t :=
            not_ne_iff.mp ((gap_has_root_iff hfx0 hderx hrx htRx).not.mp hhas)
          have ⟨hLeq, hReq⟩ := hgapLR_eq f hf hlc t htRx
          have hhas_y : ¬ ∃ u : ℝ, SameGap Ry (φ' t) u ∧ (evalPoly y f).eval u = 0 :=
            (gap_has_root_iff hfy0 hdery hry ((hR_bij t).not.mp htRx)).not.mpr
              (not_ne_iff.mpr (hLeq.symm.trans (hLR_x.trans hReq)))
          obtain ⟨t₁, hgt1, hst1⟩ := exists_in_gap_rsign_left hfx0 hderx hrx htRx
          obtain ⟨u₁, hgu1, hsu1⟩ := exists_in_gap_rsign_left hfy0 hdery hry ((hR_bij t).not.mp htRx)
          have hconst_x : rsign ((evalPoly x f).eval t) = rsign ((evalPoly x f).eval t₁) := by
            have hno : ∀ s ∈ Set.Icc (min t t₁) (max t t₁), (evalPoly x f).eval s ≠ 0 := by
              intro s hs hz
              rcases le_total t t₁ with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hs
                exact hhas ⟨s, sameGap_between hgt1 htRx hs.1 hs.2, hz⟩
              · rw [min_eq_right hle, max_eq_left hle] at hs
                exact hhas ⟨s, sameGap_trans hgt1 (sameGap_between (sameGap_symm hgt1)
                  (sameGap_notMem hgt1 htRx) hs.1 hs.2), hz⟩
            have hne1 : (evalPoly x f).eval t ≠ 0 := fun hz => hhas ⟨t, sameGap_refl Rx t, hz⟩
            have hne2 : (evalPoly x f).eval t₁ ≠ 0 := fun hz => hhas ⟨t₁, hgt1, hz⟩
            rcases lt_or_gt_of_ne hne1 with h1n | h1p <;> rcases lt_or_gt_of_ne hne2 with h2n | h2p
            · rw [rsign_neg h1n, rsign_neg h2n]
            · exfalso
              rcases le_total t t₁ with hle | hle
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle (evalPoly x f).continuous.continuousOn ⟨h1n.le, h2p.le⟩
                rw [min_eq_left hle, max_eq_right hle] at hno; exact hno c hc hcz
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle (evalPoly x f).continuous.continuousOn ⟨h1n.le, h2p.le⟩
                rw [min_eq_right hle, max_eq_left hle] at hno; exact hno c hc hcz
            · exfalso
              rcases le_total t t₁ with hle | hle
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle (evalPoly x f).continuous.continuousOn ⟨h2n.le, h1p.le⟩
                rw [min_eq_left hle, max_eq_right hle] at hno; exact hno c hc hcz
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle (evalPoly x f).continuous.continuousOn ⟨h2n.le, h1p.le⟩
                rw [min_eq_right hle, max_eq_left hle] at hno; exact hno c hc hcz
            · rw [rsign_pos h1p, rsign_pos h2p]
          have hconst_y : rsign ((evalPoly y f).eval (φ t)) = rsign ((evalPoly y f).eval u₁) := by
            have hφu : SameGap Ry (φ t) u₁ := sameGap_trans (sameGap_symm (hφ_gap t htRx)) hgu1
            have hno : ∀ s ∈ Set.Icc (min (φ t) u₁) (max (φ t) u₁), (evalPoly y f).eval s ≠ 0 := by
              intro s hs hz
              rcases le_total (φ t) u₁ with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hs
                exact hhas_y ⟨s, sameGap_trans (hφ_gap t htRx) (sameGap_between hφu hφt_not hs.1 hs.2), hz⟩
              · rw [min_eq_right hle, max_eq_left hle] at hs
                exact hhas_y ⟨s, sameGap_trans hgu1 (sameGap_between (sameGap_symm hφu)
                  (sameGap_notMem hφu hφt_not) hs.1 hs.2), hz⟩
            have hne1 : (evalPoly y f).eval (φ t) ≠ 0 := fun hz => hhas_y ⟨φ t, hφ_gap t htRx, hz⟩
            have hne2 : (evalPoly y f).eval u₁ ≠ 0 := fun hz => hhas_y ⟨u₁, hgu1, hz⟩
            rcases lt_or_gt_of_ne hne1 with h1n | h1p <;> rcases lt_or_gt_of_ne hne2 with h2n | h2p
            · rw [rsign_neg h1n, rsign_neg h2n]
            · exfalso
              rcases le_total (φ t) u₁ with hle | hle
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle (evalPoly y f).continuous.continuousOn ⟨h1n.le, h2p.le⟩
                rw [min_eq_left hle, max_eq_right hle] at hno; exact hno c hc hcz
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle (evalPoly y f).continuous.continuousOn ⟨h1n.le, h2p.le⟩
                rw [min_eq_right hle, max_eq_left hle] at hno; exact hno c hc hcz
            · exfalso
              rcases le_total (φ t) u₁ with hle | hle
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle (evalPoly y f).continuous.continuousOn ⟨h2n.le, h1p.le⟩
                rw [min_eq_left hle, max_eq_right hle] at hno; exact hno c hc hcz
              · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hle (evalPoly y f).continuous.continuousOn ⟨h2n.le, h1p.le⟩
                rw [min_eq_right hle, max_eq_left hle] at hno; exact hno c hc hcz
            · rw [rsign_pos h1p, rsign_pos h2p]
          rw [hconst_x, hst1, hconst_y, hsu1, hLeq]

/-! ### Section 6: Semialgebraic predicates and closure under quantifiers -/

def Semialg (k : ℕ) (P : (Fin k → ℝ) → Prop) : Prop :=
  ∃ G : Finset (MvPolynomial (Fin k) ℝ),
    ∀ x y : Fin k → ℝ, (∀ g ∈ G, rsign (g.eval x) = rsign (g.eval y)) → (P x ↔ P y)

private lemma semialg_true (k : ℕ) : Semialg k (fun _ => True) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

private lemma semialg_eq_zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => p.eval x = 0) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_zero (h p (Finset.mem_singleton_self p))⟩

private lemma semialg_pos {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => 0 < p.eval x) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_pos (h p (Finset.mem_singleton_self p))⟩

private lemma semialg_nonneg {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => 0 ≤ p.eval x) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_nonneg (h p (Finset.mem_singleton_self p))⟩

private lemma semialg_not {k : ℕ} {P : (Fin k → ℝ) → Prop} (hP : Semialg k P) :
    Semialg k (fun x => ¬ P x) := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun x y h => not_congr (hG x y h)⟩

private lemma semialg_and {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (hP : Semialg k P) (hQ : Semialg k Q) :
    Semialg k (fun x => P x ∧ Q x) := by
  obtain ⟨G₁, hG₁⟩ := hP
  obtain ⟨G₂, hG₂⟩ := hQ
  refine ⟨G₁ ∪ G₂, fun x y h => and_congr
    (hG₁ x y fun g hg => h g (Finset.mem_union_left _ hg))
    (hG₂ x y fun g hg => h g (Finset.mem_union_right _ hg))⟩

private lemma semialg_imp {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (hP : Semialg k P) (hQ : Semialg k Q) :
    Semialg k (fun x => P x → Q x) := by
  obtain ⟨G₁, hG₁⟩ := hP
  obtain ⟨G₂, hG₂⟩ := hQ
  refine ⟨G₁ ∪ G₂, fun x y h => imp_congr
    (hG₁ x y fun g hg => h g (Finset.mem_union_left _ hg))
    (hG₂ x y fun g hg => h g (Finset.mem_union_right _ hg))⟩

private lemma semialg_congr {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (h : ∀ x, P x ↔ Q x) (hP : Semialg k P) : Semialg k Q := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun x y hxy => (h x).symm.trans ((hG x y hxy).trans (h y))⟩

private lemma semialg_forall_fin {k m : ℕ} {P : Fin m → (Fin k → ℝ) → Prop}
    (hP : ∀ i : Fin m, Semialg k (P i)) :
    Semialg k (fun x => ∀ i : Fin m, P i x) := by
  induction m with
  | zero =>
    refine ⟨∅, fun _ _ _ => ?_⟩
    simp
  | succ m ih =>
    have h0 := hP 0
    have hs := ih (fun i => hP i.succ)
    obtain ⟨G, hG⟩ := semialg_and h0 hs
    refine ⟨G, fun x y h => ?_⟩
    have hiff : ∀ w : Fin k → ℝ, (∀ i : Fin (m + 1), P i w) ↔ P 0 w ∧ ∀ i : Fin m, P i.succ w := fun w =>
      ⟨fun hw => ⟨hw 0, fun i => hw i.succ⟩, fun ⟨h0w, hsw⟩ i => Fin.cases h0w hsw i⟩
    dsimp only
    rw [hiff x, hiff y]
    exact hG x y h

private lemma eval_finSuccEquiv_eq {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (t : ℝ) (x : Fin k → ℝ) :
    p.eval (Fin.cons t x) = (evalPoly x (MvPolynomial.finSuccEquiv ℝ k p)).eval t := by
  unfold evalPoly
  rw [MvPolynomial.eval_eq_eval_mv_eval' x t p]

private lemma semialg_exists {k : ℕ} {P : (Fin (k + 1) → ℝ) → Prop} (hP : Semialg (k + 1) P) :
    Semialg k (fun x => ∃ t : ℝ, P (Fin.cons t x)) := by
  obtain ⟨G₁, hG₁⟩ := hP
  let F := G₁.image (MvPolynomial.finSuccEquiv ℝ k)
  let d := F.sup Polynomial.natDegree
  have hFd : ∀ f ∈ F, f.natDegree ≤ d := fun f hf => Finset.le_sup (f := Polynomial.natDegree) hf
  obtain ⟨G, hG⟩ := sign_table_closure k d F hFd
  refine ⟨G, fun x y hxy => ?_⟩
  obtain ⟨φ, hφ⟩ := hG x y hxy
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨φ t, (hG₁ (Fin.cons t x) (Fin.cons (φ t) y) ?_).mp ht⟩
    intro g hg
    rw [eval_finSuccEquiv_eq, eval_finSuccEquiv_eq]
    exact hφ _ (Finset.mem_image_of_mem _ hg) t
  · rintro ⟨s, hs⟩
    refine ⟨φ.symm s, (hG₁ (Fin.cons (φ.symm s) x) (Fin.cons s y) ?_).mpr hs⟩
    intro g hg
    rw [eval_finSuccEquiv_eq, eval_finSuccEquiv_eq]
    simpa using hφ _ (Finset.mem_image_of_mem _ hg) (φ.symm s)

private lemma semialg_forall {k : ℕ} {P : (Fin (k + 1) → ℝ) → Prop} (hP : Semialg (k + 1) P) :
    Semialg k (fun x => ∀ t : ℝ, P (Fin.cons t x)) := by
  have h1 := semialg_not (semialg_exists (semialg_not hP))
  obtain ⟨G, hG⟩ := h1
  refine ⟨G, fun x y h => ?_⟩
  simpa [not_exists, not_not] using hG x y h

private lemma semialg_exists_vec {k : ℕ} :
    ∀ (m : ℕ) (P : (Fin m → ℝ) → (Fin k → ℝ) → Prop),
      Semialg (m + k) (fun z => P (fun i => z (Fin.castAdd k i)) (fun j => z (Fin.natAdd m j))) →
      Semialg k (fun x => ∃ v : Fin m → ℝ, P v x)
  | 0, P, hP => by
    obtain ⟨G, hG⟩ := hP
    let e : Fin (0 + k) ≃ Fin k := Fin.castOrderIso (Nat.zero_add k) |>.toEquiv
    refine ⟨G.image (MvPolynomial.rename e), fun x y hxy => ?_⟩
    have hxy' : ∀ g ∈ G, rsign (g.eval (fun i => x (e i))) = rsign (g.eval (fun i => y (e i))) := by
      intro g hg
      have h1 := hxy _ (Finset.mem_image_of_mem _ hg)
      rwa [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at h1
    have hiff := hG (fun i => x (e i)) (fun i => y (e i)) hxy'
    dsimp only at hiff
    have hcast : ∀ (w : Fin k → ℝ), (fun j : Fin k => w (e (Fin.natAdd 0 j))) = w := by
      intro w; ext j; congr 1; ext; simp [e]
    rw [hcast x, hcast y] at hiff
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have hv' : (fun i : Fin 0 => x (e (Fin.castAdd k i))) = v := funext fun i => Fin.elim0 i
      rw [hv'] at hiff
      have hv'' : (fun i : Fin 0 => y (e (Fin.castAdd k i))) = v := funext fun i => Fin.elim0 i
      rw [hv''] at hiff
      exact hiff.mp hv
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have hv' : (fun i : Fin 0 => x (e (Fin.castAdd k i))) = v := funext fun i => Fin.elim0 i
      have hv'' : (fun i : Fin 0 => y (e (Fin.castAdd k i))) = v := funext fun i => Fin.elim0 i
      rw [hv', hv''] at hiff
      exact hiff.mpr hv
  | m + 1, P, hP => by
    -- Split off coordinate 0 directly: Fin (m + 1 + k) = Fin ((m + k) + 1) via Fin.cons
    let P' : (Fin (m + k + 1) → ℝ) → Prop :=
      fun z => P (Fin.cons (z 0) (fun i => z (Fin.castAdd k i).succ))
                 (fun j => z (Fin.natAdd m j).succ)
    have hP' : Semialg (m + k + 1) P' := by
      obtain ⟨G, hG⟩ := hP
      let e0 : Fin (m + 1 + k) ≃ Fin (m + k + 1) :=
        (Fin.castOrderIso (by omega : m + 1 + k = m + k + 1)).toEquiv
      refine ⟨G.image (MvPolynomial.rename e0), fun z₁ z₂ hz => ?_⟩
      have hz' : ∀ g ∈ G, rsign (g.eval (z₁ ∘ e0)) = rsign (g.eval (z₂ ∘ e0)) := by
        intro g hg
        have h1 := hz _ (Finset.mem_image_of_mem _ hg)
        rwa [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at h1
      have hiff := hG (z₁ ∘ e0) (z₂ ∘ e0) hz'
      dsimp only at hiff
      have hEq : ∀ z : Fin (m + k + 1) → ℝ,
          P (fun i => (z ∘ e0) (Fin.castAdd k i)) (fun j => (z ∘ e0) (Fin.natAdd (m + 1) j)) =
          P' z := by
        intro z
        dsimp [P']
        congr 1
        · ext i
          cases i using Fin.cases with
          | zero =>
            change z (e0 (Fin.castAdd k 0)) = z 0
            refine congrArg z (Fin.ext ?_); simp [e0]
          | succ i =>
            change z (e0 (Fin.castAdd k i.succ)) = z (Fin.castAdd k i).succ
            refine congrArg z (Fin.ext ?_); simp [e0]
        · ext j
          refine congrArg z (Fin.ext ?_); simp [e0]; omega
      rwa [hEq z₁, hEq z₂] at hiff
    have h1 := semialg_exists hP'
    have h2 := semialg_exists_vec m
      (fun (v : Fin m → ℝ) (x : Fin k → ℝ) => ∃ t : ℝ, P (Fin.cons t v) x)
      (by
        obtain ⟨G, hG⟩ := h1
        refine ⟨G, fun z₁ z₂ hz => ?_⟩
        simpa [P'] using hG z₁ z₂ hz)
    obtain ⟨G, hG⟩ := h2
    refine ⟨G, fun x y hxy => ?_⟩
    have hiff := hG x y hxy
    dsimp only at hiff
    have heq : ∀ w : Fin k → ℝ, (∃ v : Fin m → ℝ, ∃ t : ℝ, P (Fin.cons t v) w) ↔
        (∃ v : Fin (m + 1) → ℝ, P v w) := by
      intro w
      constructor
      · rintro ⟨v, t, h⟩; exact ⟨Fin.cons t v, h⟩
      · rintro ⟨v, h⟩
        have hv : Fin.cons (v 0) (fun i : Fin m => v i.succ) = v := by
          ext i; cases i using Fin.cases <;> simp
        exact ⟨fun i => v i.succ, v 0, hv.symm ▸ h⟩
    rwa [heq x, heq y] at hiff

private lemma semialg_forall_vec {k : ℕ} (m : ℕ) (P : (Fin m → ℝ) → (Fin k → ℝ) → Prop)
    (hP : Semialg (m + k) (fun z => P (fun i => z (Fin.castAdd k i)) (fun j => z (Fin.natAdd m j)))) :
    Semialg k (fun x => ∀ v : Fin m → ℝ, P v x) := by
  have h1 := semialg_not (semialg_exists_vec m (fun v x => ¬ P v x) (semialg_not hP))
  obtain ⟨G, hG⟩ := h1
  refine ⟨G, fun x y hxy => ?_⟩
  simpa [not_exists, not_not] using hG x y hxy

/-! ### Section 7: BadPt is semialgebraic and vanishes for small eps by compactness -/

private def BadPt (m : ℕ) (P : MvPolynomial (Fin m) ℝ) (p : Fin 2 → ℝ) : Prop :=
  let R := p 0
  let ε := p 1
  ∃ x : Fin m → ℝ,
    (∀ i : Fin m, 0 ≤ x i + R ∧ 0 ≤ R - x i) ∧
    (0 ≤ P.eval x + ε ∧ 0 ≤ ε - P.eval x) ∧
    ∀ y : Fin m → ℝ,
      (∀ i : Fin m, 0 < R ^ 2 * (y i - x i) + 1 ∧ 0 < 1 - R ^ 2 * (y i - x i)) →
      ¬ (P.eval y = 0)

private lemma badPt_semialg (m : ℕ) (P : MvPolynomial (Fin m) ℝ) :
    Semialg 2 (BadPt m P) := by
  -- Express BadPt via nested semialg_exists_vec and semialg_forall_vec
  apply semialg_exists_vec m
    (fun (x : Fin m → ℝ) (p : Fin 2 → ℝ) =>
      (∀ i : Fin m, 0 ≤ x i + p 0 ∧ 0 ≤ p 0 - x i) ∧
      (0 ≤ P.eval x + p 1 ∧ 0 ≤ p 1 - P.eval x) ∧
      ∀ y : Fin m → ℝ,
        (∀ i : Fin m, 0 < (p 0) ^ 2 * (y i - x i) + 1 ∧ 0 < 1 - (p 0) ^ 2 * (y i - x i)) →
        ¬ (P.eval y = 0))
  -- Now in Fin (m + 2) -> ℝ, with x_i = z (castAdd 2 i), R = z (natAdd m 0), ε = z (natAdd m 1)
  have h1 : Semialg (m + 2) (fun z => ∀ i : Fin m,
      0 ≤ z (Fin.castAdd 2 i) + z (Fin.natAdd m 0) ∧
      0 ≤ z (Fin.natAdd m 0) - z (Fin.castAdd 2 i)) := by
    apply semialg_forall_fin
    intro i
    apply semialg_and
    · refine semialg_congr (fun z => ?_)
        (semialg_nonneg (MvPolynomial.X (Fin.castAdd 2 i) + MvPolynomial.X (Fin.natAdd m 0)))
      simp [map_add, MvPolynomial.eval_X]
    · refine semialg_congr (fun z => ?_)
        (semialg_nonneg (MvPolynomial.X (Fin.natAdd m 0) - MvPolynomial.X (Fin.castAdd 2 i)))
      simp [map_sub, MvPolynomial.eval_X]
  have h2 : Semialg (m + 2) (fun z =>
      0 ≤ P.eval (fun i => z (Fin.castAdd 2 i)) + z (Fin.natAdd m 1) ∧
      0 ≤ z (Fin.natAdd m 1) - P.eval (fun i => z (Fin.castAdd 2 i))) := by
    let Px : MvPolynomial (Fin (m + 2)) ℝ := MvPolynomial.rename (Fin.castAdd 2) P
    have hPx : ∀ z, Px.eval z = P.eval (fun i => z (Fin.castAdd 2 i)) := fun z => by
      dsimp [Px]; rw [MvPolynomial.eval_rename]; rfl
    apply semialg_and
    · refine semialg_congr (fun z => ?_) (semialg_nonneg (Px + MvPolynomial.X (Fin.natAdd m 1)))
      simp [map_add, hPx, MvPolynomial.eval_X]
    · refine semialg_congr (fun z => ?_) (semialg_nonneg (MvPolynomial.X (Fin.natAdd m 1) - Px))
      simp [map_sub, hPx, MvPolynomial.eval_X]
  have h3 : Semialg (m + 2) (fun z =>
      ∀ y : Fin m → ℝ,
        (∀ i : Fin m,
          0 < (z (Fin.natAdd m 0)) ^ 2 * (y i - z (Fin.castAdd 2 i)) + 1 ∧
          0 < 1 - (z (Fin.natAdd m 0)) ^ 2 * (y i - z (Fin.castAdd 2 i))) →
        ¬ (P.eval y = 0)) := by
    apply semialg_forall_vec m
      (fun (y : Fin m → ℝ) (z : Fin (m + 2) → ℝ) =>
        (∀ i : Fin m,
          0 < (z (Fin.natAdd m 0)) ^ 2 * (y i - z (Fin.castAdd 2 i)) + 1 ∧
          0 < 1 - (z (Fin.natAdd m 0)) ^ 2 * (y i - z (Fin.castAdd 2 i))) →
        ¬ (P.eval y = 0))
    -- Now in Fin (m + (m + 2)) -> ℝ
    apply semialg_imp
    · apply semialg_forall_fin
      intro i
      let rVar : MvPolynomial (Fin (m + (m + 2))) ℝ :=
        MvPolynomial.X (Fin.natAdd m (Fin.natAdd m 0))
      let yVar : MvPolynomial (Fin (m + (m + 2))) ℝ :=
        MvPolynomial.X (Fin.castAdd (m + 2) i)
      let xVar : MvPolynomial (Fin (m + (m + 2))) ℝ :=
        MvPolynomial.X (Fin.natAdd m (Fin.castAdd 2 i))
      apply semialg_and
      · refine semialg_congr (fun w => ?_) (semialg_pos (rVar ^ 2 * (yVar - xVar) + 1))
        simp [rVar, yVar, xVar, map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_X]
      · refine semialg_congr (fun w => ?_) (semialg_pos (1 - rVar ^ 2 * (yVar - xVar)))
        simp [rVar, yVar, xVar, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X]
    · apply semialg_not
      let Py : MvPolynomial (Fin (m + (m + 2))) ℝ := MvPolynomial.rename (Fin.castAdd (m + 2)) P
      have hPy : ∀ w, Py.eval w = P.eval (fun i => w (Fin.castAdd (m + 2) i)) := fun w => by
        dsimp [Py]; rw [MvPolynomial.eval_rename]; rfl
      refine semialg_congr (fun w => ?_) (semialg_eq_zero Py)
      simp [hPy]
  exact semialg_and h1 (semialg_and h2 h3)

private lemma badPt_mono_eps {m : ℕ} {P : MvPolynomial (Fin m) ℝ} {R ε₁ ε₂ : ℝ}
    (hle : ε₁ ≤ ε₂) (h : BadPt m P ![R, ε₁]) : BadPt m P ![R, ε₂] := by
  obtain ⟨x, hxR, ⟨h1, h2⟩, hy⟩ := h
  refine ⟨x, hxR, ⟨?_, ?_⟩, hy⟩ <;> dsimp at h1 h2 ⊢ <;> linarith

private lemma exists_eps_not_badPt (m : ℕ) (P : MvPolynomial (Fin m) ℝ) {R : ℝ} (_hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ BadPt m P ![R, ε] := by
  let B : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  let U : Set (Fin m → ℝ) :=
    ⋃ y ∈ {y : Fin m → ℝ | P.eval y = 0},
      ⋂ i : Fin m, {x : Fin m → ℝ | -1 < R ^ 2 * (y i - x i) ∧ R ^ 2 * (y i - x i) < 1}
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hU_open : IsOpen U := by
    refine isOpen_biUnion fun y _ => isOpen_iInter_of_finite fun i => ?_
    have hcont : Continuous (fun x : Fin m → ℝ => R ^ 2 * (y i - x i)) := by fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  let K : Set (Fin m → ℝ) := B ∩ Uᶜ
  have hK_comp : IsCompact K := hB_comp.inter_right hU_open.isClosed_compl
  have hK_pos : ∀ x ∈ K, 0 < |P.eval x| := by
    intro x hx
    apply abs_pos.mpr
    intro hPx0
    apply hx.2
    refine Set.mem_biUnion hPx0 ?_
    refine Set.mem_iInter.mpr fun i => ?_
    simp only [Set.mem_ofPred_eq, sub_self, mul_zero]
    norm_num
  have hK_mem : ∀ x, (∀ i, 0 ≤ x i + R ∧ 0 ≤ R - x i) →
      (∀ y, (∀ i, 0 < R ^ 2 * (y i - x i) + 1 ∧ 0 < 1 - R ^ 2 * (y i - x i)) → P.eval y ≠ 0) →
      x ∈ K := by
    intro x hxR hno
    refine ⟨fun i _ => ⟨by linarith [(hxR i).1], by linarith [(hxR i).2]⟩, ?_⟩
    intro hxU
    obtain ⟨y, hy0, hyi⟩ := Set.mem_iUnion₂.mp hxU
    apply hno y _ hy0
    intro i
    have hi := Set.mem_iInter.mp hyi i
    dsimp at hi
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  by_cases hKne : K.Nonempty
  · have hcont : Continuous (fun x : Fin m → ℝ => |P.eval x|) := P.continuous_eval.abs
    obtain ⟨x₀, hx0, hmin⟩ := hK_comp.exists_isMinOn hKne hcont.continuousOn
    have hm_pos : 0 < |P.eval x₀| := hK_pos x₀ hx0
    refine ⟨|P.eval x₀| / 2, half_pos hm_pos, ?_⟩
    rintro ⟨x, hxR, ⟨h1, h2⟩, hno⟩
    have hxK : x ∈ K := hK_mem x hxR hno
    have hle : |P.eval x₀| ≤ |P.eval x| := hmin hxK
    dsimp at h1 h2
    have habs : |P.eval x| ≤ |P.eval x₀| / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, ?_⟩
    rintro ⟨x, hxR, _, hno⟩
    have hxK : x ∈ K := hK_mem x hxR hno
    rw [hKne] at hxK
    exact hxK

/-! ### Section 8: Asymptotic sign stabilization of 2-variable polynomials as R -> +inf, eps -> 0+ -/

private lemma bivar_poly_sign_stable (g : MvPolynomial (Fin 2) ℝ) :
    ∃ (R₀ : ℝ) (M : ℕ), 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ ε₁ ε₂ : ℝ,
        0 < ε₁ → ε₁ ≤ R⁻¹ ^ M → 0 < ε₂ → ε₂ ≤ R⁻¹ ^ M →
        rsign (g.eval ![R, ε₁]) = rsign (g.eval ![R, ε₂]) := by
  -- Express g as a polynomial in ε (= X 1) with coefficients in Polynomial ℝ (variable R = X 0)
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let g' : MvPolynomial (Fin 2) ℝ := MvPolynomial.rename sw g
  let Q : Polynomial (MvPolynomial (Fin 1) ℝ) := MvPolynomial.finSuccEquiv ℝ 1 g'
  let toUniv : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
    (MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)).toRingHom
  let c : ℕ → Polynomial ℝ := fun i => toUniv (Q.coeff i)
  have hQ_eval : ∀ R ε : ℝ, g.eval ![R, ε] =
      ∑ i ∈ Finset.range (Q.natDegree + 1), (c i).eval R * ε ^ i := by
    intro R ε
    have h1 : g.eval ![R, ε] = g'.eval (Fin.cons ε (fun _ : Fin 1 => R)) := by
      dsimp [g']
      rw [MvPolynomial.eval_rename]
      refine congrArg (fun f => MvPolynomial.eval f g) ?_
      ext i; fin_cases i <;> simp [sw]
    rw [h1, eval_finSuccEquiv_eq]
    dsimp [evalPoly, Q]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Polynomial.coeff_map]
    dsimp [c, toUniv]
    induction (Q.coeff i) using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [map_mul, hp]
  by_cases hall : ∀ i ∈ Finset.range (Q.natDegree + 1), c i = 0
  · refine ⟨1, 0, le_rfl, fun R _ ε₁ ε₂ _ _ _ _ => ?_⟩
    rw [hQ_eval R ε₁, hQ_eval R ε₂]
    have hz : ∀ ε, ∑ i ∈ Finset.range (Q.natDegree + 1), (c i).eval R * ε ^ i = 0 := fun ε =>
      Finset.sum_eq_zero fun i hi => by rw [hall i hi]; simp
    rw [hz ε₁, hz ε₂]
  · push Not at hall
    have hex : ∃ i, i < Q.natDegree + 1 ∧ c i ≠ 0 := by
      obtain ⟨i, hi, hne⟩ := hall
      exact ⟨i, Finset.mem_range.mp hi, hne⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_lt : k < Q.natDegree + 1 := hk_spec.1
    have hck_ne : c k ≠ 0 := hk_spec.2
    have hbelow : ∀ i < k, c i = 0 := fun i hi => by
      by_contra hne
      exact Nat.find_min hex hi ⟨lt_trans hi hk_lt, hne⟩
    obtain ⟨R₁, hR₁, hck_lb⟩ := univ_poly_lower_bound hck_ne
    have hlc_pos : 0 < |(c k).leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hck_ne)
    -- Uniform bound on tail coefficients c (k + 1 + j)
    let tail := Finset.range (Q.natDegree - k)
    let E := tail.sup (fun j => (c (k + 1 + j)).natDegree)
    choose Bs hBs0 hBs using fun j : ℕ => univ_poly_abs_le (c (k + 1 + j))
    let B : ℝ := ∑ j ∈ tail, Bs j
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hBs0 j
    let R₀ : ℝ := max R₁ (4 * B / |(c k).leadingCoeff| + 1)
    let M : ℕ := E + 1
    have hR₀1 : 1 ≤ R₀ := hR₁.trans (le_max_left _ _)
    have hconst_sign : ∀ R : ℝ, R₀ ≤ R → ∀ ε : ℝ, 0 < ε → ε ≤ R⁻¹ ^ M →
        rsign (g.eval ![R, ε]) = rsign (c k).leadingCoeff := by
      intro R hR ε hε_pos hε_le
      have hR1 : 1 ≤ R := hR₀1.trans hR
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      have hε1 : ε ≤ 1 := hε_le.trans (pow_le_one₀ (inv_nonneg.mpr hRpos.le) (inv_le_one_of_one_le₀ hR1))
      have ⟨hck_abs, hck_sig⟩ := hck_lb R ((le_max_left _ _).trans hR)
      -- Split the sum at k
      have hsplit : g.eval ![R, ε] =
          ε ^ k * ((c k).eval R +
            ε * ∑ j ∈ tail, (c (k + 1 + j)).eval R * ε ^ j) := by
        rw [hQ_eval R ε]
        have hrange : Q.natDegree + 1 = (k + 1) + (Q.natDegree - k) := by omega
        rw [hrange, Finset.sum_range_add, Finset.sum_range_succ]
        have hlow : ∑ i ∈ Finset.range k, (c i).eval R * ε ^ i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hbelow i (Finset.mem_range.mp hi)]; simp
        rw [hlow, zero_add, mul_add, mul_comm ((c k).eval R) (ε ^ k),
            ← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + 1 + j = k + (1 + j) by omega, pow_add, pow_add, pow_one]
        ring
      -- Bound the tail sum
      have htail_le : |∑ j ∈ tail, (c (k + 1 + j)).eval R * ε ^ j| ≤ B * R ^ E := by
        calc |∑ j ∈ tail, (c (k + 1 + j)).eval R * ε ^ j|
            ≤ ∑ j ∈ tail, |(c (k + 1 + j)).eval R * ε ^ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ tail, Bs j * R ^ E := by
              apply Finset.sum_le_sum
              intro j hj
              rw [abs_mul, abs_pow, abs_of_pos hε_pos]
              have hεj : ε ^ j ≤ 1 := pow_le_one₀ hε_pos.le hε1
              have hcj : |(c (k + 1 + j)).eval R| ≤ Bs j * R ^ E :=
                (hBs j R hR1).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hR1 (Finset.le_sup (f := fun j => (c (k + 1 + j)).natDegree) hj))
                  (hBs0 j))
              calc |(c (k + 1 + j)).eval R| * ε ^ j
                  ≤ |(c (k + 1 + j)).eval R| * 1 := mul_le_mul_of_nonneg_left hεj (abs_nonneg _)
                _ = |(c (k + 1 + j)).eval R| := mul_one _
                _ ≤ Bs j * R ^ E := hcj
          _ = B * R ^ E := (Finset.sum_mul _ _ _).symm
      have herr_lt : |ε * ∑ j ∈ tail, (c (k + 1 + j)).eval R * ε ^ j| < |(c k).eval R| := by
        rw [abs_mul, abs_of_pos hε_pos]
        have hstep1 : ε * |∑ j ∈ tail, (c (k + 1 + j)).eval R * ε ^ j| ≤
            R⁻¹ ^ (E + 1) * (B * R ^ E) :=
          mul_le_mul hε_le htail_le (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hRpos.le) _)
        have hstep2 : R⁻¹ ^ (E + 1) * (B * R ^ E) = B / R := by
          rw [pow_succ', inv_pow]
          have hRE : R ^ E ≠ 0 := pow_ne_zero E hRpos.ne'
          field_simp [hRpos.ne', hRE]
        have hRbig : 4 * B / |(c k).leadingCoeff| < R :=
          lt_of_lt_of_le (by linarith [le_max_right R₁ (4 * B / |(c k).leadingCoeff| + 1)]) hR
        have hBR : B / R < |(c k).leadingCoeff| / 4 := by
          rw [div_lt_iff₀ hRpos]
          have := (div_lt_iff₀ hlc_pos).mp hRbig
          linarith
        linarith
      rw [hsplit, rsign_mul, rsign_pos (pow_pos hε_pos k), one_mul]
      rw [← hck_sig]
      rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_lt_of_le (half_pos hlc_pos) hck_abs)) with hn | hp
      · rw [abs_of_neg hn] at herr_lt
        have := (abs_lt.mp herr_lt).2
        rw [rsign_neg hn, rsign_neg (by linarith)]
      · rw [abs_of_pos hp] at herr_lt
        have := (abs_lt.mp herr_lt).1
        rw [rsign_pos hp, rsign_pos (by linarith)]
    exact ⟨R₀, M, hR₀1, fun R hR ε₁ ε₂ h1p h1l h2p h2l =>
      (hconst_sign R hR ε₁ h1p h1l).trans (hconst_sign R hR ε₂ h2p h2l).symm⟩

/-! ### Section 9: Global quantitative bound and proof of mo-495145.R2.H1 -/

private lemma global_poly_zero_distance (m : ℕ) (P : MvPolynomial (Fin m) ℝ) :
    ∃ (R₀ : ℝ) (M : ℕ), 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ x : Fin m → ℝ,
        (∀ i, |x i| ≤ R) → |P.eval x| ≤ R⁻¹ ^ M →
        ∃ y : Fin m → ℝ, P.eval y = 0 ∧ ∀ i, |y i - x i| ≤ R⁻¹ ^ 2 := by
  obtain ⟨G, hG⟩ := badPt_semialg m P
  choose Rgs Mgs hRgs1 hGstab using fun g : MvPolynomial (Fin 2) ℝ => bivar_poly_sign_stable g
  let R₀_nat : ℕ := 1 + G.sup (fun g => Nat.ceil (Rgs g))
  let M : ℕ := G.sup Mgs
  refine ⟨(R₀_nat : ℝ), M, by exact_mod_cast (show 1 ≤ R₀_nat by omega), fun R hR x hxR hPx => ?_⟩
  have hR1 : 1 ≤ R := (by exact_mod_cast (show 1 ≤ R₀_nat by omega) : (1 : ℝ) ≤ R₀_nat).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hnot_bad : ¬ BadPt m P ![R, R⁻¹ ^ M] := by
    obtain ⟨ε₀, hε0_pos, hnot0⟩ := exists_eps_not_badPt m P hRpos
    let ε₁ := min ε₀ (R⁻¹ ^ M)
    have hε1_pos : 0 < ε₁ := lt_min hε0_pos (pow_pos (inv_pos.mpr hRpos) M)
    have hnot1 : ¬ BadPt m P ![R, ε₁] := fun hb =>
      hnot0 (badPt_mono_eps (min_le_left _ _) hb)
    have hsign_eq : ∀ g ∈ G, rsign (g.eval ![R, R⁻¹ ^ M]) = rsign (g.eval ![R, ε₁]) := by
      intro g hg
      have hRg_le : Rgs g ≤ R := by
        have h1 : Rgs g ≤ (Nat.ceil (Rgs g) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (Rgs g) ≤ R₀_nat := by
          have := Finset.le_sup (f := fun g => Nat.ceil (Rgs g)) hg
          omega
        exact h1.trans ((Nat.cast_le.mpr h2).trans hR)
      have hMg_le : Mgs g ≤ M := Finset.le_sup (f := Mgs) hg
      have hpow_le : R⁻¹ ^ M ≤ R⁻¹ ^ Mgs g :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hRpos.le) (inv_le_one_of_one_le₀ hR1) hMg_le
      exact hGstab g R hRg_le (R⁻¹ ^ M) ε₁
        (pow_pos (inv_pos.mpr hRpos) M) hpow_le
        hε1_pos ((min_le_right _ _).trans hpow_le)
    exact fun hb => hnot1 ((hG ![R, R⁻¹ ^ M] ![R, ε₁] hsign_eq).mp hb)
  by_contra hno
  apply hnot_bad
  refine ⟨x, fun i => ⟨by dsimp; linarith [(abs_le.mp (hxR i)).1], by dsimp; linarith [(abs_le.mp (hxR i)).2]⟩,
    ⟨by dsimp; linarith [(abs_le.mp hPx).1], by dsimp; linarith [(abs_le.mp hPx).2]⟩, ?_⟩
  intro y hy hPy0
  apply hno
  refine ⟨y, hPy0, fun i => ?_⟩
  have hi := hy i
  dsimp at hi
  have hR2 : 0 < R ^ 2 := pow_pos hRpos 2
  have hinv2 : R⁻¹ ^ 2 = (R ^ 2)⁻¹ := inv_pow R 2
  rw [hinv2, abs_le]
  constructor
  · have : -1 < R ^ 2 * (y i - x i) := by linarith [hi.1]
    have hmul := mul_lt_mul_of_pos_left this (inv_pos.mpr hR2)
    rw [← mul_assoc, inv_mul_cancel₀ hR2.ne', one_mul] at hmul
    linarith
  · have : R ^ 2 * (y i - x i) < 1 := by linarith [hi.2]
    have hmul := mul_lt_mul_of_pos_left this (inv_pos.mpr hR2)
    rw [← mul_assoc, inv_mul_cancel₀ hR2.ne', one_mul] at hmul
    linarith

private theorem main_proof : OMA.R_mo_495145_R2.H1 := by
  intro n p
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let P : MvPolynomial (Fin (n + n)) ℝ :=
    MvPolynomial.rename e (MvPolynomial.map (Int.castRingHom ℝ) p)
  have hP_eval : ∀ (u v : Fin n → ℝ),
      P.eval (Sum.elim u v ∘ e.symm) = p.eval₂ (Int.castRingHom ℝ) (Sum.elim u v) := by
    intro u v
    dsimp [P]
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_map]
    congr 1
    ext i
    simp
  obtain ⟨R₀, M, hR₀1, hbound⟩ := global_poly_zero_distance (n + n) P
  let A : ℕ := max (Nat.ceil R₀) (M + 1)
  refine ⟨A, 2, fun H hH u v hu hv hp => ?_⟩
  have hH_M : M ≤ H := by
    have : M + 1 ≤ A := le_max_right _ _
    omega
  have hH_R0 : R₀ ≤ (2 : ℝ) ^ H := by
    have h1 : R₀ ≤ (Nat.ceil R₀ : ℝ) := Nat.le_ceil R₀
    have h2 : Nat.ceil R₀ ≤ H := (le_max_left _ _).trans hH
    have h3 : (H : ℝ) ≤ (2 : ℝ) ^ H := by
      exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
    exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
  let x : Fin (n + n) → ℝ := Sum.elim u v ∘ e.symm
  have hxR : ∀ j : Fin (n + n), |x j| ≤ (2 : ℝ) ^ H := by
    intro j
    dsimp [x]
    rcases he : e.symm j with i | i
    · simpa using hu i
    · simpa using hv i
  have hPx : |P.eval x| ≤ ((2 : ℝ) ^ H)⁻¹ ^ M := by
    rw [hP_eval u v]
    refine hp.trans ?_
    rw [one_div, inv_pow, ← pow_mul]
    have hle_exp : H * M ≤ H ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left H hH_M
    have hbase : (2 : ℝ) ^ (H * M) ≤ (3 : ℝ) ^ (H ^ 2) := by
      calc (2 : ℝ) ^ (H * M) ≤ (3 : ℝ) ^ (H * M) := by gcongr; norm_num
        _ ≤ (3 : ℝ) ^ (H ^ 2) := pow_le_pow_right₀ (by norm_num) hle_exp
    exact inv_anti₀ (by positivity) hbase
  obtain ⟨y, hy0, hydist⟩ := hbound ((2 : ℝ) ^ H) hH_R0 x hxR hPx
  let s : Fin n → ℝ := fun i => y (e (Sum.inl i))
  let t : Fin n → ℝ := fun i => y (e (Sum.inr i))
  have hy_eq : Sum.elim s t ∘ e.symm = y := by
    ext j
    rcases he : e.symm j with i | i
    · have hj : e (Sum.inl i) = j := by rw [← he, e.apply_symm_apply]
      simp [s, he, hj]
    · have hj : e (Sum.inr i) = j := by rw [← he, e.apply_symm_apply]
      simp [t, he, hj]
  have h43 : ((2 : ℝ) ^ H)⁻¹ ^ 2 ≤ 1 / (3 : ℝ) ^ H := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm H 2, pow_mul]
    have h4 : ((2 : ℝ) ^ 2) ^ H = (4 : ℝ) ^ H := by norm_num
    rw [h4]
    exact inv_anti₀ (by positivity) (by gcongr; norm_num)
  refine ⟨s, t, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← hP_eval s t, hy_eq, hy0]
  · have hdi := hydist (e (Sum.inl i))
    have hxi : x (e (Sum.inl i)) = u i := by simp [x]
    rw [hxi] at hdi
    exact hdi.trans h43
  · have hdi := hydist (e (Sum.inr i))
    have hxi : x (e (Sum.inr i)) = v i := by simp [x]
    rw [hxi] at hdi
    exact hdi.trans h43

end OMA.Sol_mo_495145_R2_H1

theorem OMA.solution : OMA.R_mo_495145_R2.H1 :=
  OMA.Sol_mo_495145_R2_H1.main_proof
