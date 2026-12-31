import OMAStatements.S_mo_244419_c2
-- Earlier partial proof by: claude-opus-5-5-high
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-495145.R2.H1.lean (via LTS Wiki)
-- Sections 1-6 of that proof: Cohen-Hormander quantifier elimination for real polynomials.
namespace QE
section
open Finset Polynomial MvPolynomial Set Filter Topology

/-! ### Section 1: Real sign function and basic algebra -/

noncomputable def rsign (x : ℝ) : ℤ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

theorem rsign_eq_neg_one_iff {x : ℝ} : rsign x = -1 ↔ x < 0 := by
  unfold rsign
  split_ifs with h1 h2 <;> simp [h1]

theorem rsign_eq_zero_iff {x : ℝ} : rsign x = 0 ↔ x = 0 := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨fun h => by norm_num at h, fun h => absurd h (ne_of_lt h1)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd h h2⟩

theorem rsign_eq_one_iff {x : ℝ} : rsign x = 1 ↔ 0 < x := by
  unfold rsign
  split_ifs with h1 h2
  · exact ⟨fun h => by norm_num at h, fun h => absurd (lt_trans h h1) (lt_irrefl _)⟩
  · exact ⟨fun h => by norm_num at h, fun h => absurd h2 (ne_of_gt h)⟩
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    push Not at h1
    exact lt_of_le_of_ne h1 (Ne.symm h2)

theorem rsign_zero : rsign 0 = 0 := rsign_eq_zero_iff.mpr rfl

theorem rsign_pos {x : ℝ} (h : 0 < x) : rsign x = 1 := rsign_eq_one_iff.mpr h

theorem rsign_neg {x : ℝ} (h : x < 0) : rsign x = -1 := rsign_eq_neg_one_iff.mpr h

theorem rsign_neg_val (x : ℝ) : rsign (-x) = -rsign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [rsign_neg h, rsign_pos (neg_pos.mpr h)]; ring
  · simp [rsign_zero]
  · rw [rsign_pos h, rsign_neg (neg_neg_of_pos h)]

theorem rsign_mul (x y : ℝ) : rsign (x * y) = rsign x * rsign y := by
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

theorem rsign_pow (x : ℝ) (n : ℕ) : rsign (x ^ n) = (rsign x) ^ n := by
  induction n with
  | zero => simp [rsign_pos zero_lt_one]
  | succ n ih => rw [pow_succ, pow_succ, rsign_mul, ih]

theorem rsign_eq_iff_zero {x y : ℝ} (h : rsign x = rsign y) : x = 0 ↔ y = 0 := by
  rw [← rsign_eq_zero_iff, ← rsign_eq_zero_iff, h]

theorem rsign_eq_iff_pos {x y : ℝ} (h : rsign x = rsign y) : 0 < x ↔ 0 < y := by
  rw [← rsign_eq_one_iff, ← rsign_eq_one_iff, h]

theorem rsign_eq_iff_neg {x y : ℝ} (h : rsign x = rsign y) : x < 0 ↔ y < 0 := by
  rw [← rsign_eq_neg_one_iff, ← rsign_eq_neg_one_iff, h]

theorem rsign_eq_iff_nonneg {x y : ℝ} (h : rsign x = rsign y) : 0 ≤ x ↔ 0 ≤ y := by
  rw [← not_lt, ← not_lt, rsign_eq_iff_neg h]

theorem rsign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : rsign x * rsign x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [rsign_neg h]; ring
  · rw [rsign_pos h]; ring

theorem rsign_cancel_left {c x y : ℝ} (hc : c ≠ 0)
    (h : rsign c * rsign x = rsign c * rsign y) : rsign x = rsign y := by
  have h1 := congrArg (rsign c * ·) h
  rw [← mul_assoc, ← mul_assoc, rsign_sq_of_ne_zero hc, one_mul, one_mul] at h1
  exact h1

/-! ### Section 2: Polynomial truncation and pseudo-division over any CommRing -/

noncomputable def polyTruncLe {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i

theorem polyTruncLe_coeff {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) (i : ℕ) :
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

theorem polyTruncLe_natDegree_le {R : Type*} [CommRing R] (k : ℕ) (f : Polynomial R) :
    (polyTruncLe k f).natDegree ≤ k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [polyTruncLe_coeff, if_neg (not_le.mpr hi)]

theorem polyTruncLe_eq_self {R : Type*} [CommRing R] {k : ℕ} {f : Polynomial R}
    (hf : f.natDegree ≤ k) : polyTruncLe k f = f := by
  ext i
  rw [polyTruncLe_coeff]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf (not_le.mp hi))).symm

theorem map_polyTruncLe {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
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

theorem pseudoRemStep_coeff_zero {R : Type*} [CommRing R] {k m : ℕ}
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

theorem pseudoRemAux_spec {R : Type*} [CommRing R] (k : ℕ) (g : Polynomial R)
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

theorem pseudoRem_natDegree_lt {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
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

theorem pseudoRem_eq {R : Type*} [CommRing R] (k : ℕ) (f g : Polynomial R)
    (hg : g.natDegree ≤ k) :
    ∃ q : Polynomial R,
      Polynomial.C (g.coeff k) ^ (f.natDegree + 1 - k) * f = q * g + pseudoRem k f g := by
  have hg' : ∀ i, k < i → g.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hi)
  have hf' : ∀ i, f.natDegree + 1 ≤ i → f.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact (pseudoRemAux_spec k g hg' (f.natDegree + 1) f hf').2

/-! ### Section 3: Piecewise-linear order isomorphisms of R -/

noncomputable def hingeIso (z c : ℝ) (hc : 0 < c) : ℝ ≃o ℝ where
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

theorem exists_orderIso_of_list :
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

theorem exists_orderIso_of_finset_bij {Sx Sy : Finset ℝ} (g : ℝ → ℝ)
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

noncomputable def polyRootsFinset (S : Finset (Polynomial ℝ)) : Finset ℝ :=
  S.biUnion fun f => if f = 0 then ∅ else f.roots.toFinset

theorem mem_polyRootsFinset {S : Finset (Polynomial ℝ)} {r : ℝ} :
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

def SameGap (R : Finset ℝ) (t₁ t₂ : ℝ) : Prop :=
  ∀ r ∈ R, (r < t₁ ↔ r < t₂) ∧ (t₁ < r ↔ t₂ < r)

theorem sameGap_refl (R : Finset ℝ) (t : ℝ) : SameGap R t t :=
  fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

theorem sameGap_symm {R : Finset ℝ} {t₁ t₂ : ℝ} (h : SameGap R t₁ t₂) :
    SameGap R t₂ t₁ :=
  fun r hr => ⟨(h r hr).1.symm, (h r hr).2.symm⟩

theorem sameGap_trans {R : Finset ℝ} {t₁ t₂ t₃ : ℝ}
    (h1 : SameGap R t₁ t₂) (h2 : SameGap R t₂ t₃) : SameGap R t₁ t₃ :=
  fun r hr => ⟨(h1 r hr).1.trans (h2 r hr).1, (h1 r hr).2.trans (h2 r hr).2⟩

theorem sameGap_notMem {R : Finset ℝ} {t₁ t₂ : ℝ} (h : SameGap R t₁ t₂)
    (ht1 : t₁ ∉ R) : t₂ ∉ R := by
  intro ht2
  have h1 := (h t₂ ht2).1.mpr
  have h2 := (h t₂ ht2).2.mpr
  rcases lt_trichotomy t₂ t₁ with hlt | heq | hgt
  · exact (lt_irrefl t₂) ((h t₂ ht2).1.mp hlt)
  · exact ht1 (heq ▸ ht2)
  · exact (lt_irrefl t₂) ((h t₂ ht2).2.mp hgt)

theorem sameGap_Icc_disjoint {R : Finset ℝ} {t₁ t₂ : ℝ}
    (h : SameGap R t₁ t₂) (ht1 : t₁ ∉ R) (_hle : t₁ ≤ t₂) :
    ∀ t ∈ Set.Icc t₁ t₂, t ∉ R := by
  intro t ⟨h1, h2⟩ hr
  have ht2 : t₂ ∉ R := sameGap_notMem h ht1
  have hlt1 : t₁ < t := lt_of_le_of_ne h1 (fun he => ht1 (he ▸ hr))
  have hlt2 : t < t₂ := lt_of_le_of_ne h2 (fun he => ht2 (he ▸ hr))
  have := (h t hr).2.mp hlt1
  linarith

theorem sameGap_between {R : Finset ℝ} {t₁ t₂ t : ℝ}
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

theorem poly_rsign_const_on_gap {R : Finset ℝ} {q : Polynomial ℝ}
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

theorem poly_mvt_rsign {R : Finset ℝ} {f : Polynomial ℝ}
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

theorem univ_poly_abs_le (q : Polynomial ℝ) :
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

theorem univ_poly_lower_bound {q : Polynomial ℝ} (hq : q ≠ 0) :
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

theorem poly_rsign_atTop {f : Polynomial ℝ} (hf : f ≠ 0) :
    ∃ M : ℝ, ∀ t : ℝ, M ≤ t → rsign (f.eval t) = rsign f.leadingCoeff := by
  obtain ⟨R₀, _, hR⟩ := univ_poly_lower_bound hf
  exact ⟨R₀, fun t ht => (hR t ht).2⟩

theorem poly_rsign_atBot {f : Polynomial ℝ} (hf : f ≠ 0) :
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
noncomputable def gapLeftSign (R : Finset ℝ) (f : Polynomial ℝ) (t₀ : ℝ) : ℤ :=
  if hL : (R.filter (· < t₀)).Nonempty then
    let a := (R.filter (· < t₀)).max' hL
    if f.eval a = 0 then rsign (f.derivative.eval t₀) else rsign (f.eval a)
  else
    rsign f.leadingCoeff * (-1) ^ f.natDegree

/-- Right boundary sign of a monotone polynomial `f` on the gap of `t₀` in `ℝ \ R`. -/
noncomputable def gapRightSign (R : Finset ℝ) (f : Polynomial ℝ) (t₀ : ℝ) : ℤ :=
  if hR : (R.filter (t₀ < ·)).Nonempty then
    let b := (R.filter (t₀ < ·)).min' hR
    if f.eval b = 0 then -rsign (f.derivative.eval t₀) else rsign (f.eval b)
  else
    rsign f.leadingCoeff

theorem gap_contains_left_near {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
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

theorem gap_contains_right_near {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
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

theorem gap_unbounded_left {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hL : ¬ (R.filter (· < t₀)).Nonempty) :
    ∀ t ≤ t₀, SameGap R t₀ t := by
  intro t ht r hr
  have hnotlt : ¬ r < t₀ := fun hlt => hL ⟨r, Finset.mem_filter.mpr ⟨hr, hlt⟩⟩
  have ht0r : t₀ < r := lt_of_le_of_ne (not_lt.mp hnotlt) (fun he => ht0 (he ▸ hr))
  have htr : t < r := lt_of_le_of_lt ht ht0r
  exact ⟨⟨fun h => absurd h hnotlt, fun h => absurd (lt_trans htr h) (lt_irrefl _)⟩,
    ⟨fun _ => htr, fun _ => ht0r⟩⟩

theorem gap_unbounded_right {R : Finset ℝ} {t₀ : ℝ} (ht0 : t₀ ∉ R)
    (hR : ¬ (R.filter (t₀ < ·)).Nonempty) :
    ∀ t, t₀ ≤ t → SameGap R t₀ t := by
  intro t ht r hr
  have hnotgt : ¬ t₀ < r := fun hgt => hR ⟨r, Finset.mem_filter.mpr ⟨hr, hgt⟩⟩
  have hrt0 : r < t₀ := lt_of_le_of_ne (not_lt.mp hnotgt) (fun he => ht0 (he.symm ▸ hr))
  have hrt : r < t := lt_of_lt_of_le hrt0 ht
  exact ⟨⟨fun _ => hrt, fun _ => hrt0⟩,
    ⟨fun h => absurd h hnotgt, fun h => absurd (lt_trans hrt h) (lt_irrefl _)⟩⟩

theorem exists_in_gap_rsign_left {R : Finset ℝ} {f : Polynomial ℝ}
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

theorem exists_in_gap_rsign_right {R : Finset ℝ} {f : Polynomial ℝ}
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

theorem gap_strict_mono_or_anti {R : Finset ℝ} {f : Polynomial ℝ}
    (hderiv : f.derivative ≠ 0)
    (hroots : ∀ r, f.derivative.eval r = 0 → r ∈ R)
    {t₀ t₁ t₂ : ℝ} (ht0 : t₀ ∉ R) (h1 : SameGap R t₀ t₁) (h2 : SameGap R t₀ t₂)
    (hlt : t₁ < t₂) :
    rsign (f.eval t₂ - f.eval t₁) = rsign (f.derivative.eval t₀) := by
  have h12 : SameGap R t₁ t₂ := sameGap_trans (sameGap_symm h1) h2
  have ht1 : t₁ ∉ R := sameGap_notMem h1 ht0
  exact poly_mvt_rsign hderiv hroots ht0 hlt fun c ⟨hc1, hc2⟩ =>
    sameGap_trans h1 (sameGap_between h12 ht1 hc1.le hc2.le)

theorem gap_has_root_iff {R : Finset ℝ} {f : Polynomial ℝ}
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

theorem gap_root_unique {R : Finset ℝ} {f : Polynomial ℝ}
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

theorem gap_rsign_of_root {R : Finset ℝ} {f : Polynomial ℝ}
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

noncomputable def evalPoly {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) : Polynomial ℝ :=
  f.map (MvPolynomial.eval x)

theorem evalPoly_coeff {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) (i : ℕ) :
    (evalPoly x f).coeff i = (f.coeff i).eval x := by
  simp [evalPoly]

theorem evalPoly_C {k : ℕ} (x : Fin k → ℝ) (c : MvPolynomial (Fin k) ℝ) :
    evalPoly x (Polynomial.C c) = Polynomial.C (c.eval x) := by
  simp [evalPoly]

theorem evalPoly_derivative {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) :
    evalPoly x f.derivative = (evalPoly x f).derivative := by
  simp [evalPoly, Polynomial.derivative_map]

theorem evalPoly_zero_iff_forall_rsign {k : ℕ} (x : Fin k → ℝ)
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

theorem evalPoly_natDegree_le {k : ℕ} (x : Fin k → ℝ)
    (f : Polynomial (MvPolynomial (Fin k) ℝ)) :
    (evalPoly x f).natDegree ≤ f.natDegree :=
  Polynomial.natDegree_map_le

theorem evalPoly_sub_comb {k : ℕ} (x : Fin k → ℝ) (d : ℕ)
    (f₁ f₂ : Polynomial (MvPolynomial (Fin k) ℝ)) :
    evalPoly x (Polynomial.C (f₂.coeff d) * f₁ - Polynomial.C (f₁.coeff d) * f₂) =
      Polynomial.C ((f₂.coeff d).eval x) * evalPoly x f₁ -
      Polynomial.C ((f₁.coeff d).eval x) * evalPoly x f₂ := by
  simp [evalPoly]

theorem comb_natDegree_le {R : Type*} [CommRing R] {d' : ℕ}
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

theorem sign_table_closure (k : ℕ) :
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

theorem semialg_true (k : ℕ) : Semialg k (fun _ => True) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

theorem semialg_eq_zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => p.eval x = 0) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_zero (h p (Finset.mem_singleton_self p))⟩

theorem semialg_pos {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => 0 < p.eval x) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_pos (h p (Finset.mem_singleton_self p))⟩

theorem semialg_nonneg {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialg k (fun x => 0 ≤ p.eval x) :=
  ⟨{p}, fun _ _ h => rsign_eq_iff_nonneg (h p (Finset.mem_singleton_self p))⟩

theorem semialg_not {k : ℕ} {P : (Fin k → ℝ) → Prop} (hP : Semialg k P) :
    Semialg k (fun x => ¬ P x) := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun x y h => not_congr (hG x y h)⟩

theorem semialg_and {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (hP : Semialg k P) (hQ : Semialg k Q) :
    Semialg k (fun x => P x ∧ Q x) := by
  obtain ⟨G₁, hG₁⟩ := hP
  obtain ⟨G₂, hG₂⟩ := hQ
  refine ⟨G₁ ∪ G₂, fun x y h => and_congr
    (hG₁ x y fun g hg => h g (Finset.mem_union_left _ hg))
    (hG₂ x y fun g hg => h g (Finset.mem_union_right _ hg))⟩

theorem semialg_imp {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (hP : Semialg k P) (hQ : Semialg k Q) :
    Semialg k (fun x => P x → Q x) := by
  obtain ⟨G₁, hG₁⟩ := hP
  obtain ⟨G₂, hG₂⟩ := hQ
  refine ⟨G₁ ∪ G₂, fun x y h => imp_congr
    (hG₁ x y fun g hg => h g (Finset.mem_union_left _ hg))
    (hG₂ x y fun g hg => h g (Finset.mem_union_right _ hg))⟩

theorem semialg_congr {k : ℕ} {P Q : (Fin k → ℝ) → Prop}
    (h : ∀ x, P x ↔ Q x) (hP : Semialg k P) : Semialg k Q := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun x y hxy => (h x).symm.trans ((hG x y hxy).trans (h y))⟩

theorem semialg_forall_fin {k m : ℕ} {P : Fin m → (Fin k → ℝ) → Prop}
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

theorem eval_finSuccEquiv_eq {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (t : ℝ) (x : Fin k → ℝ) :
    p.eval (Fin.cons t x) = (evalPoly x (MvPolynomial.finSuccEquiv ℝ k p)).eval t := by
  unfold evalPoly
  rw [MvPolynomial.eval_eq_eval_mv_eval' x t p]

theorem semialg_exists {k : ℕ} {P : (Fin (k + 1) → ℝ) → Prop} (hP : Semialg (k + 1) P) :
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

theorem semialg_forall {k : ℕ} {P : (Fin (k + 1) → ℝ) → Prop} (hP : Semialg (k + 1) P) :
    Semialg k (fun x => ∀ t : ℝ, P (Fin.cons t x)) := by
  have h1 := semialg_not (semialg_exists (semialg_not hP))
  obtain ⟨G, hG⟩ := h1
  refine ⟨G, fun x y h => ?_⟩
  simpa [not_exists, not_not] using hG x y h

theorem semialg_exists_vec {k : ℕ} :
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

theorem semialg_forall_vec {k : ℕ} (m : ℕ) (P : (Fin m → ℝ) → (Fin k → ℝ) → Prop)
    (hP : Semialg (m + k) (fun z => P (fun i => z (Fin.castAdd k i)) (fun j => z (Fin.natAdd m j)))) :
    Semialg k (fun x => ∀ v : Fin m → ℝ, P v x) := by
  have h1 := semialg_not (semialg_exists_vec m (fun v x => ¬ P v x) (semialg_not hP))
  obtain ⟨G, hG⟩ := h1
  refine ⟨G, fun x y hxy => ?_⟩
  simpa [not_exists, not_not] using hG x y hxy


end
end QE
open OMA.S_mo_244419_c2 MeasureTheory

namespace Sol244419

/-- `x` and `y` have the same sign vector for the family `G`. -/
def SgnEq {k : ℕ} (G : Finset (MvPolynomial (Fin k) ℝ)) (x y : Fin k → ℝ) : Prop :=
  ∀ g ∈ G, QE.rsign (MvPolynomial.eval x g) = QE.rsign (MvPolynomial.eval y g)

/-- The sign class of `x` for the family `G`. -/
def cls {k : ℕ} (G : Finset (MvPolynomial (Fin k) ℝ)) (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {y | SgnEq G x y}

/-- Restriction of polynomials to a set, as a linear map. -/
noncomputable def resOn {k : ℕ} (Z : Set (Fin k → ℝ)) :
    MvPolynomial (Fin k) ℝ →ₗ[ℝ] (Z → ℝ) where
  toFun q := fun z => MvPolynomial.eval z.1 q
  map_add' p q := by ext z; simp
  map_smul' c q := by ext z; simp [MvPolynomial.smul_eval]

/-- Dimension of the space of polynomials of degree at most `K` restricted to `Z`. -/
noncomputable def hdim {k : ℕ} (Z : Set (Fin k → ℝ)) (K : ℕ) : ℕ :=
  Module.finrank ℝ ((MvPolynomial.restrictTotalDegree (Fin k) ℝ K).map (resOn Z))

/-- `Z` has dimension less than `d` (growth of `hdim`); for `d = 0` it says `Z` is empty. -/
def DimLT {k : ℕ} (Z : Set (Fin k → ℝ)) (d : ℕ) : Prop :=
  ∃ c : ℕ, ∀ K : ℕ, (K + 1) * hdim Z K ≤ c * (K + 1) ^ d

/-- `C` is a connected analytic graph over an open subset `Ω` of the coordinate plane `ι`. -/
structure IsCell {k : ℕ} (C : Set (Fin k → ℝ)) (d : ℕ) (ι : Fin d → Fin k)
    (Ω : Set (Fin d → ℝ)) (σ : (Fin d → ℝ) → Fin k → ℝ) : Prop where
  inj : Function.Injective ι
  openΩ : IsOpen Ω
  conn : IsConnected C
  an : AnalyticOnNhd ℝ σ Ω
  maps : ∀ u ∈ Ω, σ u ∈ C
  sec : ∀ u ∈ Ω, ∀ i, σ u (ι i) = u i
  coord : ∀ x ∈ C, (fun i => x (ι i)) ∈ Ω ∧ σ (fun i => x (ι i)) = x
  alg : ∃ H : MvPolynomial (Fin k) ℝ, (∀ x ∈ C, MvPolynomial.eval x H ≠ 0) ∧
    ∀ (l : Fin d) (j : Fin k), ∃ q : MvPolynomial (Fin k) ℝ, ∀ u ∈ Ω,
      MvPolynomial.eval (σ u) H * fderiv ℝ σ u (Pi.single l 1) j = MvPolynomial.eval (σ u) q
  growth : DimLT C (d + 1)

/-- Evaluation of a polynomial in `y` with coefficients polynomials in `x`. -/
noncomputable def ev {k N : ℕ} (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ))
    (x : Fin k → ℝ) (y : Fin N → ℝ) : ℝ :=
  MvPolynomial.eval y (MvPolynomial.map (MvPolynomial.eval x) g)

/-! Rings used for the integrals over a cell. -/

noncomputable def evC {k : ℕ} (C : Set (Fin k → ℝ)) : MvPolynomial (Fin k) ℝ →+* (C → ℝ) :=
  Pi.ringHom (fun x : C => MvPolynomial.eval x.1)

/-- Polynomial functions on `C`. -/
abbrev PF {k : ℕ} (C : Set (Fin k → ℝ)) : Type := (evC C).range

/-- Polynomials in `s` over polynomial functions on `C`. -/
abbrev Rs {k : ℕ} (C : Set (Fin k → ℝ)) : Type := Polynomial (PF C)

/-- Polynomials in `y` over `Rs C`. -/
abbrev Rsy {k : ℕ} (C : Set (Fin k → ℝ)) (N : ℕ) : Type := MvPolynomial (Fin N) (Rs C)

noncomputable def evPF {k : ℕ} {C : Set (Fin k → ℝ)} (x : C) : PF C →+* ℝ :=
  (Pi.evalRingHom (fun _ : C => ℝ) x).comp (evC C).range.subtype

noncomputable def evR {k : ℕ} {C : Set (Fin k → ℝ)} (s : ℝ) (x : C) : Rs C →+* ℝ :=
  Polynomial.eval₂RingHom (evPF x) s

noncomputable def evP {k : ℕ} {C : Set (Fin k → ℝ)} {N : ℕ} (s : ℝ) (x : C) (y : Fin N → ℝ) :
    Rsy C N →+* ℝ :=
  MvPolynomial.eval₂Hom (evR s x) y

/-- A polynomial in `(x, y)` as an element of `Rsy C N`. -/
noncomputable def lft {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ} :
    MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ) →+* Rsy C N :=
  MvPolynomial.map (Polynomial.C.comp (evC C).rangeRestrict)

section integrals
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

noncomputable def pp : Rsy C N := ∏ g ∈ S, lft C g

noncomputable def Dy : Rsy C N := 1 + ∑ j, MvPolynomial.X j ^ 2

noncomputable def lam : ℕ := (pp C S).totalDegree + 1

noncomputable def QQ : Rsy C N := pp C S * Dy C

noncomputable def EE (j : Fin N) : Rsy C N :=
  MvPolynomial.C Polynomial.X *
    (Dy C * MvPolynomial.pderiv j (pp C S) - (lam C S : Rsy C N) * pp C S * MvPolynomial.pderiv j (Dy C))

/-- The fibre over `x`. -/
def fib (x : Fin k → ℝ) : Set (Fin N → ℝ) := {y | ∀ g ∈ S, 0 < ev g x y}

/-- `a (p D)^(-K) (p / D^lam)^s` on the fibre, zero elsewhere. -/
noncomputable def Psi (K : ℕ) (a : Rsy C N) (s : ℝ) (x : C) : (Fin N → ℝ) → ℝ :=
  (fib S x.1).indicator fun y =>
    evP s x y a / (evP s x y (QQ C S)) ^ K * (evP s x y (pp C S) / (evP s x y (Dy C)) ^ (lam C S)) ^ s

noncomputable def II (K : ℕ) (a : Rsy C N) (s : ℝ) (x : C) : ℝ := ∫ y, Psi C S K a s x y

end integrals

noncomputable def thr {k : ℕ} {C : Set (Fin k → ℝ)} {N : ℕ} (K : ℕ) (a : Rsy C N) : ℝ :=
  ((K + a.totalDegree + N + 3 : ℕ) : ℝ)
end Sol244419
namespace Sol244419

open MvPolynomial in
theorem cell_hasFDerivAt {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun x : Fin k → ℝ => MvPolynomial.eval x p)
      (∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p n hp =>
    have h := hp.mul (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj n : (Fin k → ℝ) →L[ℝ] ℝ) (x := x))
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    ext v
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, add_mul,
      Finset.mul_sum, apply_ite, ite_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem cell_finSucc {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (K : ℕ) (hp : p.totalDegree ≤ K) :
    (∀ i, ((MvPolynomial.finSuccEquiv ℝ k p).coeff i).totalDegree ≤ K) ∧
    ∀ z : Fin (k + 1) → ℝ, MvPolynomial.eval z p = ∑ i ∈ Finset.range (K + 1),
      z 0 ^ i * MvPolynomial.eval (Fin.tail z) ((MvPolynomial.finSuccEquiv ℝ k p).coeff i) := by
  constructor
  · intro i
    by_cases h : (MvPolynomial.finSuccEquiv ℝ k p).coeff i = 0
    · simp [h]
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h
      omega
  · intro z
    conv_lhs => rw [← Fin.cons_self_tail z]
    rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' (n := K + 1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map]; ring
    · have h1 := Polynomial.natDegree_map_le (f := MvPolynomial.eval (Fin.tail z))
        (p := MvPolynomial.finSuccEquiv ℝ k p)
      have h2 := MvPolynomial.degreeOf_le_totalDegree p 0
      rw [MvPolynomial.natDegree_finSuccEquiv] at h1
      omega

theorem cell_growth {k : ℕ} (C : Set (Fin k → ℝ)) (E : Set (Fin (k + 1) → ℝ))
    (hEC : ∀ z ∈ E, Fin.tail z ∈ C) (m L K : ℕ) (A : (Fin (k + 1) → ℝ) → ℝ)
    (hA : ∀ z ∈ E, A z ≠ 0)
    (h : ∀ p : MvPolynomial (Fin (k + 1)) ℝ, p.totalDegree ≤ K →
      ∃ q : Fin m → MvPolynomial (Fin k) ℝ, (∀ i, (q i).totalDegree ≤ L) ∧
        ∀ z ∈ E, A z * MvPolynomial.eval z p =
          ∑ i : Fin m, z 0 ^ (i : ℕ) * MvPolynomial.eval (Fin.tail z) (q i)) :
    hdim E K ≤ m * hdim C L := by
  let W := (MvPolynomial.restrictTotalDegree (Fin k) ℝ L).map (resOn C)
  let Φ : (Fin m → W) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun h z => (A z.1)⁻¹ * ∑ i : Fin m, z.1 0 ^ (i : ℕ) * (h i).1 ⟨Fin.tail z.1, hEC _ z.2⟩
      map_add' := by
        intro f g; ext z
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c f; ext z
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hle : (MvPolynomial.restrictTotalDegree (Fin (k + 1)) ℝ K).map (resOn E) ≤
      LinearMap.range Φ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq'⟩ := h p ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp)
    refine ⟨fun i => ⟨resOn C (q i), Submodule.mem_map_of_mem
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hq i))⟩, ?_⟩
    ext z
    change (A z.1)⁻¹ * ∑ i : Fin m, z.1 0 ^ (i : ℕ) * MvPolynomial.eval (Fin.tail z.1) (q i) =
      MvPolynomial.eval z.1 p
    rw [← hq' z.1 z.2, inv_mul_cancel_left₀ (hA _ z.2)]
  have : Module.finrank ℝ (Fin m → W) = m * hdim C L := by
    rw [Module.finrank_pi_fintype]; simp [hdim, W]
  rw [← this]
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le Φ)

theorem cell_eval_cons_rename {k : ℕ} (t : ℝ) (x : Fin k → ℝ) (p : MvPolynomial (Fin k) ℝ) :
    MvPolynomial.eval (Fin.cons t x : Fin (k + 1) → ℝ) (MvPolynomial.rename Fin.succ p) =
      MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_rename]
  congr 1

theorem cell_root_pow {k n : ℕ} {C : Set (Fin k → ℝ)} (ξ : (Fin k → ℝ) → ℝ)
    (a : MvPolynomial (Fin k) ℝ) (b : Fin (n + 1) → MvPolynomial (Fin k) ℝ)
    (hab : ∀ x ∈ C, MvPolynomial.eval x a * ξ x ^ (n + 1) =
      ∑ i, MvPolynomial.eval x (b i) * ξ x ^ (i : ℕ)) (c : ℕ) (hac : a.totalDegree ≤ c)
    (hbc : ∀ i, (b i).totalDegree ≤ c) (j : ℕ) :
    ∃ q : Fin (n + 1) → MvPolynomial (Fin k) ℝ, (∀ i, (q i).totalDegree ≤ c * j) ∧
      ∀ x ∈ C, MvPolynomial.eval x a ^ j * ξ x ^ j =
        ∑ i : Fin (n + 1), ξ x ^ (i : ℕ) * MvPolynomial.eval x (q i) := by
  induction j with
  | zero =>
    refine ⟨Fin.cons 1 (fun _ => 0), ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · intro x _; simp [Fin.sum_univ_succ]
  | succ j ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    refine ⟨fun i => (Fin.cons 0 (fun i' : Fin n => a * q i'.castSucc) :
      Fin (n + 1) → MvPolynomial (Fin k) ℝ) i + b i * q (Fin.last n), ?_, ?_⟩
    · intro i
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · change (a * q i.castSucc).totalDegree ≤ _
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have := hq i.castSucc
          rw [mul_add]; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have := hq (Fin.last n)
        have := hbc i
        rw [mul_add]; omega
    · intro x hx
      have h1 := hq' x hx
      have h2 := hab x hx
      simp only [map_add, map_mul, mul_add, Finset.sum_add_distrib]
      have h3 : ∑ i : Fin (n + 1), ξ x ^ (i : ℕ) * (MvPolynomial.eval x (b i) *
          MvPolynomial.eval x (q (Fin.last n))) =
          (MvPolynomial.eval x a * ξ x ^ (n + 1)) * MvPolynomial.eval x (q (Fin.last n)) := by
        rw [h2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3, Fin.sum_univ_succ, pow_succ, pow_succ]
      calc _ = (MvPolynomial.eval x a * ξ x) * (MvPolynomial.eval x a ^ j * ξ x ^ j) := by ring
        _ = _ := by
          rw [h1, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
          simp only [Fin.cons_zero, Fin.cons_succ, map_zero, mul_zero, zero_add, map_mul,
            Fin.val_succ, Fin.val_castSucc, Fin.val_last]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · ring

theorem cell_root_growth {k d : ℕ} {C : Set (Fin k → ℝ)} (hCne : C.Nonempty)
    (hC : DimLT C (d + 1)) (ξ : (Fin k → ℝ) → ℝ) (E : Set (Fin (k + 1) → ℝ))
    (hE : E = {z : Fin (k + 1) → ℝ | Fin.tail z ∈ C ∧ z 0 = ξ (Fin.tail z)})
    (m : ℕ) (a : MvPolynomial (Fin k) ℝ) (b : Fin m → MvPolynomial (Fin k) ℝ)
    (ha : ∀ x ∈ C, MvPolynomial.eval x a ≠ 0)
    (hab : ∀ x ∈ C, MvPolynomial.eval x a * ξ x ^ m =
      ∑ i, MvPolynomial.eval x (b i) * ξ x ^ (i : ℕ)) : DimLT E (d + 1) := by
  subst hE
  rcases m with _ | n
  · obtain ⟨x, hx⟩ := hCne
    exact absurd (by simpa using hab x hx) (ha x hx)
  obtain ⟨c, hac, hbc⟩ : ∃ c : ℕ, a.totalDegree ≤ c ∧ ∀ i, (b i).totalDegree ≤ c :=
    ⟨a.totalDegree + ∑ i, (b i).totalDegree, by omega, fun i =>
      (Finset.single_le_sum (f := fun i => (b i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  choose q hq hq' using cell_root_pow ξ a b hab c hac hbc
  have key : ∀ K, hdim {z : Fin (k + 1) → ℝ | Fin.tail z ∈ C ∧ z 0 = ξ (Fin.tail z)} K ≤
      (n + 1) * hdim C ((c + 1) * K) := by
    intro K
    refine cell_growth C _ (fun z hz => hz.1) (n + 1) _ K
      (fun z => MvPolynomial.eval (Fin.tail z) a ^ K) (fun z hz => pow_ne_zero _ (ha _ hz.1)) ?_
    intro p hp
    obtain ⟨hp1, hp2⟩ := cell_finSucc p K hp
    refine ⟨fun i => ∑ j ∈ Finset.range (K + 1),
      a ^ (K - j) * (MvPolynomial.finSuccEquiv ℝ k p).coeff j * q j i, ?_, ?_⟩
    · intro i
      refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
      have hj : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_mul (a ^ (K - j))
        ((MvPolynomial.finSuccEquiv ℝ k p).coeff j)
      have h2 := (MvPolynomial.totalDegree_pow a (K - j)).trans (Nat.mul_le_mul_left _ hac)
      have h3 := hp1 j
      have h4 := hq j i
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      simp only [Nat.add_sub_cancel_left] at *
      nlinarith
    · intro z hz
      rw [hp2 z, Finset.mul_sum]
      simp only [map_sum, map_mul, map_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ K := by simpa [Nat.lt_succ_iff] using hj
      have h1 := hq' j _ hz.1
      rw [← hz.2] at h1
      calc _ = MvPolynomial.eval (Fin.tail z) a ^ (K - j) *
            MvPolynomial.eval (Fin.tail z) ((MvPolynomial.finSuccEquiv ℝ k p).coeff j) *
            (MvPolynomial.eval (Fin.tail z) a ^ j * z 0 ^ j) := by
              rw [← Nat.sub_add_cancel hj, pow_add, Nat.add_sub_cancel]; ring
        _ = _ := by
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨c', hc'⟩ := hC
  refine ⟨(n + 1) * c' * (c + 1) ^ (d + 1), fun K => ?_⟩
  have h1 := hc' ((c + 1) * K)
  calc _ ≤ ((c + 1) * K + 1) * ((n + 1) * hdim C ((c + 1) * K)) :=
        Nat.mul_le_mul (by nlinarith) (key K)
    _ = (n + 1) * (((c + 1) * K + 1) * hdim C ((c + 1) * K)) := by ring
    _ ≤ (n + 1) * (c' * ((c + 1) * K + 1) ^ (d + 1)) := Nat.mul_le_mul_left _ h1
    _ ≤ (n + 1) * (c' * ((c + 1) * (K + 1)) ^ (d + 1)) := by
        gcongr; nlinarith
    _ = _ := by rw [mul_pow]; ring

theorem cell_band_growth {k d : ℕ} {C : Set (Fin k → ℝ)}
    (hC : DimLT C (d + 1)) (E : Set (Fin (k + 1) → ℝ)) (hE : ∀ z ∈ E, Fin.tail z ∈ C) :
    DimLT E (d + 1 + 1) := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨c, fun K => ?_⟩
  have key : hdim E K ≤ (K + 1) * hdim C K := by
    refine cell_growth C E hE (K + 1) K K (fun _ => 1) (fun _ _ => one_ne_zero) fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := cell_finSucc p K hp
    refine ⟨fun i => (MvPolynomial.finSuccEquiv ℝ k p).coeff i, fun i => hp1 i, fun z _ => ?_⟩
    rw [one_mul, hp2 z, Finset.sum_range]
  calc _ ≤ (K + 1) * ((K + 1) * hdim C K) := Nat.mul_le_mul_left _ key
    _ ≤ (K + 1) * (c * (K + 1) ^ (d + 1)) := Nat.mul_le_mul_left _ (hc K)
    _ = _ := by ring

theorem cell_fderiv_apply {n k : ℕ} {f : (Fin n → ℝ) → Fin k → ℝ} {u : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f u) (v : Fin n → ℝ) (j : Fin k) :
    fderiv ℝ f u v j = fderiv ℝ (fun w => f w j) u v := by
  have h := (hasFDerivAt_pi'.1 hf.hasFDerivAt) j
  rw [h.fderiv]; rfl

theorem band_cell {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ)
    (P : Finset (MvPolynomial (Fin (k + 1)) ℝ)) (E : Set (Fin (k + 1) → ℝ))
    (hE : E = {z : Fin (k + 1) → ℝ | Fin.tail z ∈ C ∧ ∀ g ∈ P, 0 < MvPolynomial.eval z g}) (hconn : IsConnected E) :
    ∃ (ι' : Fin (d + 1) → Fin (k + 1)) (Ω' : Set (Fin (d + 1) → ℝ))
      (σ' : (Fin (d + 1) → ℝ) → Fin (k + 1) → ℝ), IsCell E (d + 1) ι' Ω' σ' := by
  let T : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  let σ' : (Fin (d + 1) → ℝ) → Fin (k + 1) → ℝ := fun v => Fin.cons (v 0) (σ (T v))
  let U : Set (Fin (d + 1) → ℝ) := T ⁻¹' Ω
  let W : Set (Fin (k + 1) → ℝ) := {z | ∀ g ∈ P, 0 < MvPolynomial.eval z g}
  have hU : IsOpen U := hC.openΩ.preimage T.continuous
  have hW : IsOpen W := by
    have : W = ⋂ g ∈ P, {z | 0 < MvPolynomial.eval z g} := by ext; simp [W]
    rw [this]
    exact isOpen_biInter_finset fun g _ =>
      isOpen_lt continuous_const (MvPolynomial.continuous_eval g)
  have han0 : AnalyticOnNhd ℝ (fun v => σ (T v)) U := fun v hv =>
    (hC.an (T v) hv).comp (T.analyticAt v)
  have han : AnalyticOnNhd ℝ σ' U := by
    intro v hv
    rw [analyticAt_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ).analyticAt v
    · exact (analyticAt_pi_iff.1 (han0 v hv)) i
  have htail : ∀ v, Fin.tail (σ' v) = σ (T v) := fun v => Fin.tail_cons _ _
  refine ⟨Fin.cons 0 (Fin.succ ∘ ι), U ∩ σ' ⁻¹' W, σ', ?_⟩
  subst hE
  refine ⟨?_, han.continuousOn.isOpen_inter_preimage hU hW, hconn, han.mono Set.inter_subset_left,
    ?_, ?_, ?_, ?_, cell_band_growth hC.growth _ fun z hz => hz.1⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, (Fin.succ_injective _).comp hC.inj⟩
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero _ hi
  · intro v hv
    exact ⟨by rw [htail]; exact hC.maps _ hv.1, hv.2⟩
  · intro v hv i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [σ']
    · simpa [σ', T] using hC.sec _ hv.1 i
  · intro z hz
    obtain ⟨u, hu⟩ : ∃ u : Fin (d + 1) → ℝ,
      u = fun i => z ((Fin.cons 0 (Fin.succ ∘ ι) : Fin (d + 1) → Fin (k + 1)) i) := ⟨_, rfl⟩
    rw [← hu]
    have h0 : T u = fun i => Fin.tail z (ι i) := by
      ext i; simp [T, Fin.tail, hu]
    have hu0 : u 0 = z 0 := by simp [hu]
    have h1 := hC.coord _ hz.1
    have h2 : σ' u = z := by
      simp only [σ']
      rw [h0, h1.2, hu0, Fin.cons_self_tail]
    have h3 : σ' u ∈ W := by rw [h2]; exact hz.2
    have h4 : T u ∈ Ω := by rw [h0]; exact h1.1
    exact ⟨⟨h4, h3⟩, h2⟩
  · obtain ⟨H, hH, hq⟩ := hC.alg
    have hev : ∀ (v : Fin (d + 1) → ℝ) (p : MvPolynomial (Fin k) ℝ),
        MvPolynomial.eval (σ' v) (MvPolynomial.rename Fin.succ p) =
          MvPolynomial.eval (σ (T v)) p := fun v p => cell_eval_cons_rename _ _ p
    refine ⟨MvPolynomial.rename Fin.succ H, ?_, ?_⟩
    · intro z hz
      rw [← Fin.cons_self_tail z, cell_eval_cons_rename]
      exact hH _ hz.1
    · intro l j
      have hd : ∀ v ∈ U, DifferentiableAt ℝ σ' v := fun v hv => (han v hv).differentiableAt
      refine Fin.cases ?_ (fun i => ?_) j
      · refine ⟨MvPolynomial.rename Fin.succ H * MvPolynomial.C ((Pi.single l 1 : Fin (d + 1) → ℝ) 0),
          fun v hv => ?_⟩
        rw [cell_fderiv_apply (hd v hv.1)]
        have : (fun w => σ' w 0) = (ContinuousLinearMap.proj 0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ) := rfl
        rw [this, ContinuousLinearMap.fderiv]
        simp
      · have hs : ∀ v ∈ U, ∀ w, fderiv ℝ σ' v w i.succ = fderiv ℝ σ (T v) (T w) i := by
          intro v hv w
          rw [cell_fderiv_apply (hd v hv)]
          have h1 : (fun w => σ' w i.succ) = fun w => (σ ∘ T) w i := rfl
          have h2 : DifferentiableAt ℝ σ (T v) := (hC.an _ hv).differentiableAt
          rw [h1, ← cell_fderiv_apply (h2.comp v T.differentiableAt),
            fderiv_comp v h2 T.differentiableAt, ContinuousLinearMap.fderiv]
          rfl
        refine Fin.cases ?_ (fun l => ?_) l
        · refine ⟨0, fun v hv => ?_⟩
          have : T (Pi.single 0 1) = 0 := by ext i; simp [T]
          rw [hs v hv.1, this]; simp
        · obtain ⟨q, hq⟩ := hq l i
          refine ⟨MvPolynomial.rename Fin.succ q, fun v hv => ?_⟩
          have : T (Pi.single l.succ 1) = Pi.single l 1 := by
            ext i; simp [T, Pi.single_apply]
          rw [hs v hv.1, this, hev, hev, hq _ hv.1]


open scoped ContDiff Topology in
theorem cell_root_analytic {k d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hσ : AnalyticOnNhd ℝ σ Ω) (η : (Fin d → ℝ) → ℝ)
    (hη : ContinuousOn η Ω) (g : MvPolynomial (Fin (k + 1)) ℝ)
    (hg0 : ∀ u ∈ Ω, MvPolynomial.eval (Fin.cons (η u) (σ u) : Fin (k + 1) → ℝ) g = 0)
    (hg1 : ∀ u ∈ Ω, MvPolynomial.eval (Fin.cons (η u) (σ u) : Fin (k + 1) → ℝ)
      (MvPolynomial.pderiv 0 g) ≠ 0) : AnalyticOnNhd ℝ η Ω := by
  intro u hu
  let f : (Fin d → ℝ) × ℝ → ℝ := fun v => MvPolynomial.eval (Fin.cons v.2 (σ v.1) : Fin (k + 1) → ℝ) g
  have hcons : AnalyticAt ℝ (fun v : (Fin d → ℝ) × ℝ => (Fin.cons v.2 (σ v.1) : Fin (k + 1) → ℝ))
      (u, η u) := by
    rw [analyticAt_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact analyticAt_snd
    · change AnalyticAt ℝ (fun v : (Fin d → ℝ) × ℝ => σ v.1 i) (u, η u)
      exact AnalyticAt.fun_comp (g := fun w => σ w i) (f := Prod.fst)
        (analyticAt_pi_iff.1 (hσ u hu) i) analyticAt_fst
  have hf : AnalyticAt ℝ f (u, η u) :=
    (AnalyticOnNhd.eval_mvPolynomial g _ (Set.mem_univ _)).comp hcons
  have cdf : ContDiffAt ℝ ω f (u, η u) := hf.contDiffAt
  have hinr : fderiv ℝ f (u, η u) ∘L .inr ℝ (Fin d → ℝ) ℝ =
      MvPolynomial.eval (Fin.cons (η u) (σ u) : Fin (k + 1) → ℝ) (MvPolynomial.pderiv 0 g) •
        ContinuousLinearMap.id ℝ ℝ := by
    have h1 : HasFDerivAt (fun t : ℝ => f (u, t))
        (fderiv ℝ f (u, η u) ∘L .inr ℝ (Fin d → ℝ) ℝ) (η u) :=
      hf.differentiableAt.hasFDerivAt.comp (η u) (hasFDerivAt_prodMk_right u (η u))
    have h2 : HasFDerivAt (fun t : ℝ => (Fin.cons t (σ u) : Fin (k + 1) → ℝ))
        (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.id ℝ ℝ) fun _ => 0)) (η u) := by
      rw [hasFDerivAt_pi']
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hasFDerivAt_id _
      · exact hasFDerivAt_const _ _
    have h3 := (cell_hasFDerivAt g (Fin.cons (η u) (σ u))).comp (η u) h2
    rw [h1.unique h3]
    ext
    simp [Fin.sum_univ_succ]
  have hinv : (fderiv ℝ f (u, η u) ∘L .inr ℝ (Fin d → ℝ) ℝ).IsInvertible := by
    rw [hinr]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hg1 u hu)), ?_⟩
    ext; simp
  have hψ := (cdf.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  refine hψ.congr ?_
  have hηc : ContinuousAt η u := hη.continuousAt (hΩ.mem_nhds hu)
  have ht : Filter.Tendsto (fun w => (w, η w)) (𝓝 u) (𝓝 (u, η u)) :=
    Filter.Tendsto.prodMk_nhds Filter.tendsto_id hηc
  filter_upwards [ht.eventually (cdf.eventually_apply_eq_iff_implicitFunction (by simp) hinv),
    hΩ.mem_nhds hu] with w hw hwΩ
  exact hw.1 ((hg0 w hwΩ).trans (hg0 u hu).symm)

theorem root_cell {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ)
    (ξ : (Fin k → ℝ) → ℝ) (hξ : ContinuousOn ξ C) (E : Set (Fin (k + 1) → ℝ))
    (hE : E = {z : Fin (k + 1) → ℝ | Fin.tail z ∈ C ∧ z 0 = ξ (Fin.tail z)})
    (g : MvPolynomial (Fin (k + 1)) ℝ) (hg0 : ∀ z ∈ E, MvPolynomial.eval z g = 0)
    (hg1 : ∀ z ∈ E, MvPolynomial.eval z (MvPolynomial.pderiv 0 g) ≠ 0)
    (m : ℕ) (a : MvPolynomial (Fin k) ℝ) (b : Fin m → MvPolynomial (Fin k) ℝ)
    (ha : ∀ x ∈ C, MvPolynomial.eval x a ≠ 0)
    (hab : ∀ x ∈ C, MvPolynomial.eval x a * ξ x ^ m =
      ∑ i, MvPolynomial.eval x (b i) * ξ x ^ (i : ℕ)) :
    ∃ (ι' : Fin d → Fin (k + 1)) (Ω' : Set (Fin d → ℝ))
      (σ' : (Fin d → ℝ) → Fin (k + 1) → ℝ), IsCell E d ι' Ω' σ' := by
  have hgr : DimLT E (d + 1) :=
    cell_root_growth hC.conn.nonempty hC.growth ξ E hE m a b ha hab
  let σ' : (Fin d → ℝ) → Fin (k + 1) → ℝ := fun u => Fin.cons (ξ (σ u)) (σ u)
  have hmem : ∀ x ∈ C, (Fin.cons (ξ x) x : Fin (k + 1) → ℝ) ∈ E := by
    intro x hx; rw [hE]; exact ⟨by simpa using hx, by simp⟩
  have hmem' : ∀ u ∈ Ω, σ' u ∈ E := fun u hu => hmem _ (hC.maps u hu)
  have hη : AnalyticOnNhd ℝ (fun u => ξ (σ u)) Ω :=
    cell_root_analytic hC.openΩ hC.an _ (hξ.comp hC.an.continuousOn hC.maps) g
      (fun u hu => hg0 _ (hmem' u hu)) (fun u hu => hg1 _ (hmem' u hu))
  have han : AnalyticOnNhd ℝ σ' Ω := by
    intro v hv
    rw [analyticAt_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hη v hv
    · exact (analyticAt_pi_iff.1 (hC.an v hv)) i
  have hconn : IsConnected E := by
    have : E = (fun x => (Fin.cons (ξ x) x : Fin (k + 1) → ℝ)) '' C := by
      ext z
      constructor
      · intro hz
        rw [hE] at hz
        exact ⟨Fin.tail z, hz.1, by simp only []; rw [← hz.2, Fin.cons_self_tail]⟩
      · rintro ⟨x, hx, rfl⟩
        exact hmem x hx
    rw [this]
    refine hC.conn.image _ ?_
    rw [continuousOn_pi]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hξ
    · exact (continuous_apply i).continuousOn
  refine ⟨Fin.succ ∘ ι, Ω, σ', (Fin.succ_injective _).comp hC.inj, hC.openΩ, hconn, han, hmem',
    fun u hu i => hC.sec u hu i, ?_, ?_, hgr⟩
  · intro z hz
    rw [hE] at hz
    have h1 := hC.coord _ hz.1
    refine ⟨h1.1, ?_⟩
    change (Fin.cons (ξ (σ fun i => Fin.tail z (ι i))) (σ fun i => Fin.tail z (ι i)) :
      Fin (k + 1) → ℝ) = z
    rw [h1.2, ← hz.2, Fin.cons_self_tail]
  · obtain ⟨H, hH, hq⟩ := hC.alg
    have hev : ∀ (v : Fin d → ℝ) (p : MvPolynomial (Fin k) ℝ),
        MvPolynomial.eval (σ' v) (MvPolynomial.rename Fin.succ p) =
          MvPolynomial.eval (σ v) p := fun v p => cell_eval_cons_rename _ _ p
    have hs : ∀ u ∈ Ω, ∀ w i, fderiv ℝ σ' u w (Fin.succ i) = fderiv ℝ σ u w i := by
      intro u hu w i
      rw [cell_fderiv_apply (han u hu).differentiableAt,
        cell_fderiv_apply (hC.an u hu).differentiableAt]
      rfl
    refine ⟨MvPolynomial.rename Fin.succ H * MvPolynomial.pderiv 0 g, ?_, ?_⟩
    · intro z hz
      rw [map_mul]
      refine mul_ne_zero ?_ (hg1 z hz)
      rw [hE] at hz
      rw [← Fin.cons_self_tail z, cell_eval_cons_rename]
      exact hH _ hz.1
    · intro l j
      choose q hq using hq l
      refine Fin.cases ?_ (fun i => ?_) j
      · refine ⟨-∑ i, MvPolynomial.pderiv (Fin.succ i) g * MvPolynomial.rename Fin.succ (q i),
          fun u hu => ?_⟩
        have h1 := (cell_hasFDerivAt g (σ' u)).comp u (han u hu).differentiableAt.hasFDerivAt
        have h2 : HasFDerivAt ((fun x => MvPolynomial.eval x g) ∘ σ')
            (0 : (Fin d → ℝ) →L[ℝ] ℝ) u := by
          refine (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq ?_
          filter_upwards [hC.openΩ.mem_nhds hu] with w hw
          exact hg0 _ (hmem' w hw)
        have h3 := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (Pi.single l 1)) (h1.unique h2)
        simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, _root_.zero_apply] at h3
        rw [Fin.sum_univ_succ] at h3
        simp only [hs u hu] at h3
        simp only [map_mul, map_neg, map_sum, hev, ← hq _ u hu]
        have h4 : ∑ i, MvPolynomial.eval (σ' u) (MvPolynomial.pderiv (Fin.succ i) g) *
            (MvPolynomial.eval (σ u) H * fderiv ℝ σ u (Pi.single l 1) i) =
            MvPolynomial.eval (σ u) H * ∑ i, MvPolynomial.eval (σ' u)
              (MvPolynomial.pderiv (Fin.succ i) g) * fderiv ℝ σ u (Pi.single l 1) i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h4]
        linear_combination MvPolynomial.eval (σ u) H * h3
      · refine ⟨MvPolynomial.rename Fin.succ (q i) * MvPolynomial.pderiv 0 g, fun u hu => ?_⟩
        rw [hs u hu, map_mul, map_mul, hev, hev, ← hq i u hu]
        ring

end Sol244419
namespace Sol244419

theorem cad_rs0 {x : ℝ} : QE.rsign x = 0 ↔ x = 0 := by
  unfold QE.rsign; split_ifs with h1 h2 <;> simp_all <;> linarith
theorem cad_rs1 {x : ℝ} : QE.rsign x = 1 ↔ 0 < x := by
  unfold QE.rsign; split_ifs with h1 h2
  · constructor
    · intro h; norm_num at h
    · intro h; linarith
  · subst h2; simp
  · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
theorem cad_rsn {x : ℝ} : QE.rsign x = -1 ↔ x < 0 := by
  unfold QE.rsign; split_ifs with h1 h2
  · simp [h1]
  · subst h2; simp
  · simp [h1]

/-- sign between -/
theorem cad_rs_between {a b c : ℝ} (h : QE.rsign a = QE.rsign b) (h1 : a ≤ c) (h2 : c ≤ b) :
    QE.rsign c = QE.rsign a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [cad_rsn.2 ha] at h ⊢
    exact cad_rsn.2 (lt_of_le_of_lt h2 (cad_rsn.1 h.symm))
  · rw [cad_rs0.2 ha] at h ⊢
    have := cad_rs0.1 h.symm
    exact cad_rs0.2 (le_antisymm (by linarith) (by linarith))
  · rw [cad_rs1.2 ha]
    exact cad_rs1.2 (by linarith)

/-- Thom: convexity of sign classes of a derivative-closed family. -/
theorem cad_thom (S : Set (Polynomial ℝ)) (hS : ∀ f ∈ S, Polynomial.derivative f ∈ S)
    {a b : ℝ} (hsig : ∀ f ∈ S, QE.rsign (f.eval a) = QE.rsign (f.eval b)) :
    ∀ (n : ℕ), ∀ f ∈ S, f.natDegree ≤ n → ∀ c ∈ Set.Icc a b,
      QE.rsign (f.eval c) = QE.rsign (f.eval a) := by
  intro n
  induction n with
  | zero =>
    intro f hf hn c hc
    rw [Polynomial.eq_C_of_natDegree_le_zero hn]; simp
  | succ n ih =>
    intro f hf hn c hc
    have hab : a ≤ b := hc.1.trans hc.2
    have hd := ih (Polynomial.derivative f) (hS f hf)
      (by have := Polynomial.natDegree_derivative_le f; omega)
    have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc a b) := f.continuous.continuousOn
    have hdiff : DifferentiableOn ℝ (fun t => f.eval t) (interior (Set.Icc a b)) :=
      f.differentiable.differentiableOn
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    rcases le_or_gt 0 ((Polynomial.derivative f).eval a) with h0 | h0
    · have hm : MonotoneOn (fun t => f.eval t) (Set.Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff
        intro x hx
        have hx' := interior_subset hx
        rw [Polynomial.deriv]
        by_contra hneg
        have h1 := hd x hx'
        rw [cad_rsn.2 (not_le.1 hneg)] at h1
        have := cad_rsn.1 h1.symm
        linarith
      exact cad_rs_between (hsig f hf) (hm ha hc hc.1) (hm hc hb hc.2)
    · have hm : AntitoneOn (fun t => f.eval t) (Set.Icc a b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff
        intro x hx
        have hx' := interior_subset hx
        rw [Polynomial.deriv]
        have h1 := hd x hx'
        rw [cad_rsn.2 h0] at h1
        exact (cad_rsn.1 h1).le
      rw [cad_rs_between (hsig f hf).symm (hm hc hb hc.2) (hm ha hc hc.1)]
      exact (hsig f hf).symm

/-- sign of `f` at `(x,t)` -/
noncomputable def cadS {k : ℕ} (f : Polynomial (MvPolynomial (Fin k) ℝ)) (x : Fin k → ℝ) (t : ℝ) : ℤ :=
  QE.rsign ((QE.evalPoly x f).eval t)

theorem cad_eval {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (z : Fin (k + 1) → ℝ) :
    MvPolynomial.eval z p = (QE.evalPoly (Fin.tail z) (MvPolynomial.finSuccEquiv ℝ k p)).eval (z 0) := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  exact MvPolynomial.eval_eq_eval_mv_eval' _ _ _

theorem cad_eval' {k : ℕ} (f : Polynomial (MvPolynomial (Fin k) ℝ)) (z : Fin (k + 1) → ℝ) :
    MvPolynomial.eval z ((MvPolynomial.finSuccEquiv ℝ k).symm f) =
      (QE.evalPoly (Fin.tail z) f).eval (z 0) := by
  rw [cad_eval, AlgEquiv.apply_symm_apply]

theorem cad_cons_cont {k : ℕ} :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

theorem cad_pder {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) :
    MvPolynomial.finSuccEquiv ℝ k (MvPolynomial.pderiv 0 p) =
      Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hp]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [MvPolynomial.pderiv_X_self, MvPolynomial.finSuccEquiv_X_zero, Polynomial.derivative_X,
        map_one]; ring
    · rw [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j), MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.derivative_C, map_zero]; ring

theorem cad_deriv {k : ℕ} (f : Polynomial (MvPolynomial (Fin k) ℝ)) (x : Fin k → ℝ) :
    QE.evalPoly x (Polynomial.derivative f) = Polynomial.derivative (QE.evalPoly x f) := by
  unfold QE.evalPoly; exact (Polynomial.derivative_map _ _).symm

theorem cad_convex {k : ℕ} (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (hF : ∀ f ∈ F, Polynomial.derivative f ∈ F) (x : Fin k → ℝ) {a b c : ℝ}
    (h : ∀ f ∈ F, cadS f x a = cadS f x b) (hac : a ≤ c) (hcb : c ≤ b) :
    ∀ f ∈ F, cadS f x c = cadS f x a := by
  intro f hf
  refine cad_thom (QE.evalPoly x '' (F : Set _)) ?_ ?_ _ (QE.evalPoly x f) ⟨f, hf, rfl⟩ le_rfl c ⟨hac, hcb⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, hF g hg, cad_deriv g x⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact h g hg

theorem cad_cont {k : ℕ} (f : Polynomial (MvPolynomial (Fin k) ℝ)) (t : ℝ) :
    Continuous (fun x : Fin k → ℝ => (QE.evalPoly x f).eval t) := by
  have h : (fun x : Fin k → ℝ => (QE.evalPoly x f).eval t) = fun x =>
      MvPolynomial.eval (Fin.cons t x : Fin (k + 1) → ℝ) ((MvPolynomial.finSuccEquiv ℝ k).symm f) := by
    ext x; rw [cad_eval']; simp
  rw [h]
  refine (MvPolynomial.continuous_eval _).comp ?_
  exact continuous_const.finCons continuous_id

/-- signs are locally constant where nonzero or identically zero -/
theorem cad_loc {k : ℕ} (C : Set (Fin k → ℝ)) (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (hφ : ∀ x ∈ C, ∀ y ∈ C, ∃ φ : ℝ ≃o ℝ, ∀ f ∈ F, ∀ t, cadS f x t = cadS f y (φ t))
    {x1 : Fin k → ℝ} (hx1 : x1 ∈ C) (s : ℝ)
    (hs : ∀ f ∈ F, QE.evalPoly x1 f = 0 ∨ (QE.evalPoly x1 f).eval s ≠ 0) :
    ∀ᶠ x in nhdsWithin x1 C, ∀ f ∈ F, cadS f x s = cadS f x1 s := by
  rw [Filter.eventually_all_finset]
  intro f hf
  rcases hs f hf with h | h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨φ, hφ⟩ := hφ x hx x1 hx1
    have := hφ f hf s
    rw [this]; simp [cadS, h]
  · have hc := (cad_cont f s).continuousAt (x := x1)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with x hx
      simp only [cadS]; rw [cad_rsn.2 hx, cad_rsn.2 h]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
      simp only [cadS]; rw [cad_rs1.2 hx, cad_rs1.2 h]

/-- a non-root point near t1 on either side -/
theorem cad_near (S : Finset (Polynomial ℝ)) (a b : ℝ) (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, ∀ f ∈ S, f = 0 ∨ f.eval s ≠ 0 := by
  classical
  have hfin : (⋃ f ∈ (S.erase 0), {x | f.IsRoot x}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) ?_
    intro f hf
    exact Polynomial.finite_setOfPred_isRoot (Finset.ne_of_mem_erase hf)
  obtain ⟨s, hs, hs'⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hfin
  refine ⟨s, hs, fun f hf => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hs'
  simp only [Set.mem_iUnion]
  exact ⟨f, Finset.mem_erase.2 ⟨hcon.1, hf⟩, hcon.2⟩

theorem cad_open {k : ℕ} (C : Set (Fin k → ℝ)) (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (hF : ∀ f ∈ F, Polynomial.derivative f ∈ F)
    (hφ : ∀ x ∈ C, ∀ y ∈ C, ∃ φ : ℝ ≃o ℝ, ∀ f ∈ F, ∀ t, cadS f x t = cadS f y (φ t))
    {x1 : Fin k → ℝ} (hx1 : x1 ∈ C) (t1 ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in nhdsWithin x1 C, ∃ t, |t - t1| < ε ∧ ∀ f ∈ F, cadS f x t = cadS f x1 t1 := by
  classical
  by_cases hall : ∀ f ∈ F, QE.evalPoly x1 f = 0 ∨ (QE.evalPoly x1 f).eval t1 ≠ 0
  · filter_upwards [cad_loc C F hφ hx1 t1 hall] with x hx
    exact ⟨t1, by simpa using hε, hx⟩
  · push Not at hall
    obtain ⟨f0, hf0, hne, hrt⟩ := hall
    obtain ⟨s, hs, hs'⟩ := cad_near (F.image (QE.evalPoly x1)) (t1 - ε) t1 (by linarith)
    obtain ⟨r, hr, hr'⟩ := cad_near (F.image (QE.evalPoly x1)) t1 (t1 + ε) (by linarith)
    have hs2 : ∀ f ∈ F, QE.evalPoly x1 f = 0 ∨ (QE.evalPoly x1 f).eval s ≠ 0 :=
      fun f hf => hs' _ (Finset.mem_image_of_mem _ hf)
    have hr2 : ∀ f ∈ F, QE.evalPoly x1 f = 0 ∨ (QE.evalPoly x1 f).eval r ≠ 0 :=
      fun f hf => hr' _ (Finset.mem_image_of_mem _ hf)
    have hs0 : cadS f0 x1 s ≠ 0 := fun h => ((hs2 f0 hf0).resolve_left hne) (cad_rs0.1 h)
    have hr0 : cadS f0 x1 r ≠ 0 := fun h => ((hr2 f0 hf0).resolve_left hne) (cad_rs0.1 h)
    have ht0 : cadS f0 x1 t1 = 0 := cad_rs0.2 hrt
    filter_upwards [cad_loc C F hφ hx1 s hs2, cad_loc C F hφ hx1 r hr2, self_mem_nhdsWithin]
      with x hxs hxr hxC
    obtain ⟨φ, hφ⟩ := hφ x1 hx1 x hxC
    refine ⟨φ t1, ?_, fun f hf => (hφ f hf t1).symm⟩
    have h1 : s < φ t1 := by
      by_contra hcon
      have hlt : φ s < φ t1 := φ.lt_iff_lt.2 hs.2
      have := cad_convex F hF x (a := φ s) (b := s) (c := φ t1)
        (fun f hf => by rw [← hφ f hf s, hxs f hf]) hlt.le (not_lt.1 hcon) f0 hf0
      rw [← hφ f0 hf0, ← hφ f0 hf0, ht0] at this
      exact hs0 this.symm
    have h2 : φ t1 < r := by
      by_contra hcon
      have hlt : φ t1 < φ r := φ.lt_iff_lt.2 hr.1
      have := cad_convex F hF x (a := r) (b := φ r) (c := φ t1)
        (fun f hf => by rw [← hφ f hf r, hxr f hf]) (not_lt.1 hcon) hlt.le f0 hf0
      rw [← hφ f0 hf0, hxr f0 hf0, ht0] at this
      exact hr0 this.symm
    rw [abs_lt]; constructor <;> linarith [hs.1, hr.2]

theorem cad_relopen {X : Type*} [TopologicalSpace X] (C U : Set X)
    (h : ∀ x ∈ C, x ∈ U → U ∈ nhdsWithin x C) :
    ∃ U' : Set X, IsOpen U' ∧ ∀ x ∈ C, (x ∈ U' ↔ x ∈ U) := by
  refine ⟨⋃₀ {W | IsOpen W ∧ W ∩ C ⊆ U}, isOpen_sUnion fun W hW => hW.1, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨W, hW, hxW⟩
    exact hW.2 ⟨hxW, hx⟩
  · intro hxU
    obtain ⟨W, hW, hxW, hWU⟩ := mem_nhdsWithin.1 (h x hx hxU)
    exact ⟨W, ⟨hW, hWU⟩, hxW⟩

/-- the class over a set -/
def cadE {k : ℕ} (C : Set (Fin k → ℝ)) (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (x0 : Fin k → ℝ) (t0 : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {z | Fin.tail z ∈ C ∧ ∀ f ∈ F, cadS f (Fin.tail z) (z 0) = cadS f x0 t0}

theorem cad_conn {k : ℕ} (C : Set (Fin k → ℝ)) (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (hF : ∀ f ∈ F, Polynomial.derivative f ∈ F)
    (hφ : ∀ x ∈ C, ∀ y ∈ C, ∃ φ : ℝ ≃o ℝ, ∀ f ∈ F, ∀ t, cadS f x t = cadS f y (φ t))
    (hC : IsConnected C) {x0 : Fin k → ℝ} (hx0 : x0 ∈ C) (t0 : ℝ) :
    IsConnected (cadE C F x0 t0) := by
  refine ⟨⟨Fin.cons t0 x0, by simpa using hx0, fun f _ => by simp⟩, ?_⟩
  have key : ∀ u : Set (Fin (k + 1) → ℝ), IsOpen u → ∃ U : Set (Fin k → ℝ), IsOpen U ∧
      ∀ x ∈ C, (x ∈ U ↔ ∃ t : ℝ, (Fin.cons t x : Fin (k + 1) → ℝ) ∈ cadE C F x0 t0 ∩ u) := by
    intro u hu
    apply cad_relopen C {x | ∃ t : ℝ, (Fin.cons t x : Fin (k + 1) → ℝ) ∈ cadE C F x0 t0 ∩ u}
    rintro x1 hx1 ⟨t1, ht1, ht1u⟩
    have hcont : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
      cad_cons_cont
    have hnh := (hu.preimage hcont).mem_nhds (x := (t1, x1)) ht1u
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnh
    obtain ⟨T, hT, W, hW, hTW⟩ := hnh
    obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
    filter_upwards [cad_open C F hF hφ hx1 t1 ε hε, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hW] with x hx hxC hxW
    obtain ⟨t, ht, hts⟩ := hx
    refine ⟨t, ⟨by simpa using hxC, fun f hf => ?_⟩, ?_⟩
    · have := ht1.2 f hf
      simp only [Fin.tail_cons, Fin.cons_zero] at this ⊢
      rw [hts f hf, this]
    · exact hTW (Set.mk_mem_prod (hεT (by simpa [Real.dist_eq] using ht)) hxW)
  intro u v hu hv huv ⟨zu, hzu, hzu'⟩ ⟨zv, hzv, hzv'⟩
  obtain ⟨U, hU, hU'⟩ := key u hu
  obtain ⟨V, hV, hV'⟩ := key v hv
  have hne : ∀ x ∈ C, ∃ t : ℝ, (Fin.cons t x : Fin (k + 1) → ℝ) ∈ cadE C F x0 t0 := by
    intro x hx
    obtain ⟨φ, hφ⟩ := hφ x0 hx0 x hx
    exact ⟨φ t0, by simpa using hx, fun f hf => by simpa using (hφ f hf t0).symm⟩
  obtain ⟨x, hxC, hxU, hxV⟩ := hC.isPreconnected U V hU hV
    (fun x hx => by
      obtain ⟨t, ht⟩ := hne x hx
      rcases huv ht with h | h
      · exact Or.inl ((hU' x hx).2 ⟨t, ht, h⟩)
      · exact Or.inr ((hV' x hx).2 ⟨t, ht, h⟩))
    ⟨Fin.tail zu, hzu.1, (hU' _ hzu.1).2 ⟨zu 0, by simpa [Fin.cons_self_tail] using ⟨hzu, hzu'⟩⟩⟩
    ⟨Fin.tail zv, hzv.1, (hV' _ hzv.1).2 ⟨zv 0, by simpa [Fin.cons_self_tail] using ⟨hzv, hzv'⟩⟩⟩
  obtain ⟨a, haE, hau⟩ := (hU' x hxC).1 hxU
  obtain ⟨b, hbE, hbv⟩ := (hV' x hxC).1 hxV
  have hcont : Continuous (fun t : ℝ => (Fin.cons t x : Fin (k + 1) → ℝ)) :=
    cad_cons_cont.comp (continuous_id.prodMk continuous_const)
  have hoc : Set.OrdConnected {t : ℝ | (Fin.cons t x : Fin (k + 1) → ℝ) ∈ cadE C F x0 t0} := by
    refine ⟨fun a ha b hb c hc => ⟨by simpa using hxC, fun f hf => ?_⟩⟩
    have ha2 := ha.2
    have hb2 := hb.2
    simp only [Fin.tail_cons, Fin.cons_zero] at ha2 hb2 ⊢
    rw [cad_convex F hF x (a := a) (b := b) (c := c)
      (fun f hf => by rw [ha2 f hf, hb2 f hf]) hc.1 hc.2 f hf, ha2 f hf]
  obtain ⟨c, hcE, hcu, hcv⟩ := hoc.isPreconnected _ _ (hu.preimage hcont) (hv.preimage hcont)
    (fun t ht => huv ht) ⟨a, haE, hau⟩ ⟨b, hbE, hbv⟩
  exact ⟨_, hcE, hcu, hcv⟩

theorem cad_zero (G : Finset (MvPolynomial (Fin 0) ℝ)) (x : Fin 0 → ℝ) :
    IsCell (cls G x) 0 Fin.elim0 Set.univ (fun _ => x) where
  inj := fun a => a.elim0
  openΩ := isOpen_univ
  conn := by
    have : cls G x = {x} := by
      ext y; rw [Subsingleton.elim y x]; simp [cls, SgnEq]
    rw [this]; exact isConnected_singleton
  an := analyticOnNhd_const
  maps := fun u _ g _ => rfl
  sec := fun u _ i => i.elim0
  coord := fun y _ => ⟨trivial, Subsingleton.elim _ _⟩
  alg := ⟨1, fun x _ => by simp, fun l => l.elim0⟩
  growth := by
    refine ⟨1, fun K => ?_⟩
    have h1 : hdim (cls G x) K ≤ 1 := by
      unfold hdim
      refine (Submodule.finrank_le _).trans ?_
      have : Fintype (cls G x) := Fintype.ofFinite _
      rw [Module.finrank_fintype_fun_eq_card]
      exact Fintype.card_le_one_iff_subsingleton.2 inferInstance
    rw [zero_add, pow_one, one_mul]
    exact (Nat.mul_le_mul_left _ h1).trans (by omega)

theorem cad_step {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ)
    (F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)))
    (hF : ∀ f ∈ F, Polynomial.derivative f ∈ F)
    (hφ : ∀ x ∈ C, ∀ y ∈ C, ∃ φ : ℝ ≃o ℝ, ∀ f ∈ F, ∀ t, cadS f x t = cadS f y (φ t))
    {x0 : Fin k → ℝ} (hx0 : x0 ∈ C) (t0 : ℝ)
    (hco : ∀ f ∈ F, ∀ i, ∀ x ∈ C, MvPolynomial.eval x (f.coeff i) = 0 ↔
      MvPolynomial.eval x0 (f.coeff i) = 0) :
    ∃ (d' : ℕ) (ι' : Fin d' → Fin (k + 1)) (Ω' : Set (Fin d' → ℝ))
      (σ' : (Fin d' → ℝ) → Fin (k + 1) → ℝ), IsCell (cadE C F x0 t0) d' ι' Ω' σ' := by
  classical
  have hconn := cad_conn C F hF hφ hC.conn hx0 t0
  by_cases hall : ∀ f ∈ F, QE.evalPoly x0 f = 0 ∨ (QE.evalPoly x0 f).eval t0 ≠ 0
  · -- band
    let e := (MvPolynomial.finSuccEquiv ℝ k).symm
    let P : Finset (MvPolynomial (Fin (k + 1)) ℝ) :=
      (F.filter (fun f => 0 < (QE.evalPoly x0 f).eval t0)).image (fun f => e f) ∪
      (F.filter (fun f => (QE.evalPoly x0 f).eval t0 < 0)).image (fun f => - e f)
    refine ⟨d + 1, band_cell hC P _ ?_ hconn⟩
    ext z
    refine and_congr_right fun hz => ⟨fun h g hg => ?_, fun h f hf => ?_⟩
    · rcases Finset.mem_union.1 hg with hg | hg
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
        obtain ⟨hf, hpos⟩ := Finset.mem_filter.1 hf
        have := h f hf
        unfold cadS at this
        rw [cad_rs1.2 hpos] at this
        simp only [e, cad_eval']
        exact cad_rs1.1 this
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
        obtain ⟨hf, hpos⟩ := Finset.mem_filter.1 hf
        have := h f hf
        unfold cadS at this
        rw [cad_rsn.2 hpos] at this
        simp only [e, map_neg, cad_eval']
        linarith [cad_rsn.1 this]
    · rcases hall f hf with h0 | h0
      · obtain ⟨φ, hφ⟩ := hφ _ hz x0 hx0
        rw [hφ f hf]; simp [cadS, h0]
      · unfold cadS
        rcases lt_or_gt_of_ne h0 with h0 | h0
        · have := h (- e f) (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨f, Finset.mem_filter.2 ⟨hf, h0⟩, rfl⟩))
          simp only [e, map_neg, cad_eval'] at this
          rw [cad_rsn.2 h0]; exact cad_rsn.2 (by linarith)
        · have := h (e f) (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨f, Finset.mem_filter.2 ⟨hf, h0⟩, rfl⟩))
          simp only [e, cad_eval'] at this
          rw [cad_rs1.2 h0]; exact cad_rs1.2 this
  · -- root
    have hex : (F.filter (fun f => QE.evalPoly x0 f ≠ 0 ∧ (QE.evalPoly x0 f).eval t0 = 0)).Nonempty := by
      push Not at hall
      obtain ⟨f, hf, h1, h2⟩ := hall
      exact ⟨f, Finset.mem_filter.2 ⟨hf, h1, h2⟩⟩
    obtain ⟨f, hfm, hmin⟩ := Finset.exists_min_image _ (fun f => (QE.evalPoly x0 f).natDegree) hex
    obtain ⟨hf, hne, hrt⟩ := Finset.mem_filter.1 hfm
    have hd1 : (QE.evalPoly x0 (Polynomial.derivative f)).eval t0 ≠ 0 := by
      intro h0
      have hdeg : (QE.evalPoly x0 f).natDegree ≠ 0 := by
        intro hdeg
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hrt hne
        simp only [Polynomial.eval_C] at hrt
        rw [hrt] at hne; simp at hne
      have hne' : QE.evalPoly x0 (Polynomial.derivative f) ≠ 0 := by
        rw [cad_deriv]
        intro h
        exact hdeg (Polynomial.derivative_eq_zero.1 h)
      have := hmin _ (Finset.mem_filter.2 ⟨hF f hf, hne', h0⟩)
      rw [cad_deriv] at this
      have := Polynomial.natDegree_derivative_lt hdeg
      omega
    have hz0 : ∀ x t, (∀ g ∈ F, cadS g x t = cadS g x0 t0) → (QE.evalPoly x f).eval t = 0 := by
      intro x t h
      have := h f hf
      unfold cadS at this
      rw [cad_rs0.2 hrt] at this
      exact cad_rs0.1 this
    have hz1 : ∀ x t, (∀ g ∈ F, cadS g x t = cadS g x0 t0) →
        (QE.evalPoly x (Polynomial.derivative f)).eval t ≠ 0 := by
      intro x t h h0
      have := h _ (hF f hf)
      unfold cadS at this
      rw [cad_rs0.2 h0] at this
      exact hd1 (cad_rs0.1 this.symm)
    have huniq : ∀ x a b, (∀ g ∈ F, cadS g x a = cadS g x0 t0) →
        (∀ g ∈ F, cadS g x b = cadS g x0 t0) → ¬ a < b := by
      intro x a b ha hb hab
      obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (f := fun t => (QE.evalPoly x f).eval t) hab
        (QE.evalPoly x f).continuous.continuousOn (by rw [hz0 x a ha, hz0 x b hb])
      rw [Polynomial.deriv, ← cad_deriv] at hc'
      refine hz1 x c (fun g hg => ?_) hc'
      rw [cad_convex F hF x (fun g hg => by rw [ha g hg, hb g hg]) hc.1.le hc.2.le g hg, ha g hg]
    have huniq' : ∀ x a b, (∀ g ∈ F, cadS g x a = cadS g x0 t0) →
        (∀ g ∈ F, cadS g x b = cadS g x0 t0) → a = b := fun x a b ha hb =>
      le_antisymm (not_lt.1 (huniq x b a hb ha)) (not_lt.1 (huniq x a b ha hb))
    have hne : ∀ x, ∃ t : ℝ, x ∈ C → ∀ g ∈ F, cadS g x t = cadS g x0 t0 := by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨φ, hφ⟩ := hφ x0 hx0 x hx
        exact ⟨φ t0, fun _ g hg => (hφ g hg t0).symm⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose ξ hξ using hne
    have hE : cadE C F x0 t0 = {z : Fin (k + 1) → ℝ | Fin.tail z ∈ C ∧ z 0 = ξ (Fin.tail z)} := by
      ext z
      refine and_congr_right fun hz => ⟨fun h => huniq' _ _ _ h (hξ _ hz), fun h => ?_⟩
      rw [h]; exact hξ _ hz
    have hcoef : ∀ x i, (QE.evalPoly x f).coeff i = MvPolynomial.eval x (f.coeff i) := by
      intro x i; unfold QE.evalPoly; rw [Polynomial.coeff_map]
    refine ⟨d, root_cell hC ξ ?_ _ hE ((MvPolynomial.finSuccEquiv ℝ k).symm f) ?_ ?_
      (QE.evalPoly x0 f).natDegree (f.coeff (QE.evalPoly x0 f).natDegree)
      (fun i => - f.coeff i) ?_ ?_⟩
    · intro x1 hx1
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [cad_open C F hF hφ hx1 (ξ x1) ε hε, self_mem_nhdsWithin] with x hx hxC
      obtain ⟨t, ht, hts⟩ := hx
      rw [huniq' x (ξ x) t (hξ x hxC) (fun g hg => by rw [hts g hg, hξ x1 hx1 g hg])]
      rwa [Real.dist_eq]
    · intro z hz
      rw [cad_eval']; exact hz0 _ _ hz.2
    · intro z hz
      have : MvPolynomial.pderiv 0 ((MvPolynomial.finSuccEquiv ℝ k).symm f) =
          (MvPolynomial.finSuccEquiv ℝ k).symm (Polynomial.derivative f) := by
        rw [AlgEquiv.eq_symm_apply, cad_pder, AlgEquiv.apply_symm_apply]
      rw [this, cad_eval']; exact hz1 _ _ hz.2
    · intro x hx h
      rw [hco f hf _ x hx, ← hcoef] at h
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at h
      exact (Finset.mem_filter.1 hfm).2.1 h
    · intro x hx
      have h0 := hz0 x (ξ x) (hξ x hx)
      have hdeg : (QE.evalPoly x f).natDegree < (QE.evalPoly x0 f).natDegree + 1 := by
        rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [hcoef, hco f hf i x hx, ← hcoef]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range] at h0
      simp only [hcoef] at h0
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
      linarith

theorem cad (k : ℕ) (G₀ : Finset (MvPolynomial (Fin k) ℝ)) :
    ∃ G : Finset (MvPolynomial (Fin k) ℝ), G₀ ⊆ G ∧ ∀ x : Fin k → ℝ,
      ∃ (d : ℕ) (ι : Fin d → Fin k) (Ω : Set (Fin d → ℝ)) (σ : (Fin d → ℝ) → Fin k → ℝ),
        IsCell (cls G x) d ι Ω σ := by
  classical
  induction k with
  | zero => exact ⟨G₀, subset_rfl, fun x => ⟨0, _, _, _, cad_zero G₀ x⟩⟩
  | succ k ih =>
    let e := MvPolynomial.finSuccEquiv ℝ k
    let F : Finset (Polynomial (MvPolynomial (Fin k) ℝ)) :=
      insert 0 (G₀.biUnion fun p => (Finset.range ((e p).natDegree + 1)).image
        fun i => Polynomial.derivative^[i] (e p))
    have hF : ∀ f ∈ F, Polynomial.derivative f ∈ F := by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [Polynomial.derivative_zero]; exact Finset.mem_insert_self _ _
      · obtain ⟨p, hp, hf⟩ := Finset.mem_biUnion.1 hf
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hf
        rw [← Function.iterate_succ_apply' (Polynomial.derivative)]
        by_cases h : i + 1 < (e p).natDegree + 1
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hp,
            Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h, rfl⟩⟩)
        · rw [Polynomial.iterate_derivative_eq_zero (by omega)]
          exact Finset.mem_insert_self _ _
    obtain ⟨G1, hG1⟩ := QE.sign_table_closure k (F.sup Polynomial.natDegree) F
      (fun f hf => Finset.le_sup (f := Polynomial.natDegree) hf)
    obtain ⟨G2, hG2, hcell⟩ := ih (G1 ∪ F.biUnion fun f => f.support.image f.coeff)
    refine ⟨F.image (fun f => e.symm f) ∪ G2.image (MvPolynomial.rename Fin.succ), ?_, ?_⟩
    · intro p hp
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨e p, ?_, e.symm_apply_apply p⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨p, hp,
            Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩⟩)
    · intro z0
      obtain ⟨d, ι, Ω, σ, hC⟩ := hcell (Fin.tail z0)
      have hEq : cls (F.image (fun f => e.symm f) ∪ G2.image (MvPolynomial.rename Fin.succ)) z0 =
          cadE (cls G2 (Fin.tail z0)) F (Fin.tail z0) (z0 0) := by
        ext z
        have hren : ∀ (w : Fin (k + 1) → ℝ) (g : MvPolynomial (Fin k) ℝ),
            MvPolynomial.eval w (MvPolynomial.rename Fin.succ g) =
              MvPolynomial.eval (Fin.tail w) g := by
          intro w g; rw [MvPolynomial.eval_rename]; rfl
        constructor
        · intro h
          refine ⟨fun g hg => ?_, fun f hf => ?_⟩
          · have := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
            rwa [hren, hren] at this
          · have := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
            simp only [e, cad_eval'] at this
            exact this.symm
        · rintro ⟨h1, h2⟩ g hg
          rcases Finset.mem_union.1 hg with hg | hg
          · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
            simp only [e, cad_eval']
            exact (h2 f hf).symm
          · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
            rw [hren, hren]; exact h1 f hf
      rw [hEq]
      refine cad_step hC F hF ?_ (fun g _ => rfl) (z0 0) ?_
      · intro x hx y hy
        obtain ⟨φ, hφ⟩ := hG1 x y (fun g hg => by
          have hg' := hG2 (Finset.mem_union_left _ hg)
          rw [← hx g hg', ← hy g hg'])
        exact ⟨φ, hφ⟩
      · intro f hf i x hx
        by_cases hi : i ∈ f.support
        · have := hx _ (hG2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, hf,
            Finset.mem_image_of_mem _ hi⟩)))
          rw [← cad_rs0, ← this, cad_rs0]
        · rw [Polynomial.notMem_support_iff.1 hi]; simp

end Sol244419
namespace Sol244419

noncomputable def dimPK (k K : ℕ) : Submodule ℝ (MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin k) ℝ K

theorem dim_mem_PK {k K : ℕ} {p : MvPolynomial (Fin k) ℝ} : p ∈ dimPK k K ↔ p.totalDegree ≤ K := by
  unfold dimPK
  rw [MvPolynomial.mem_restrictTotalDegree]

instance dim_finite_PK (k K : ℕ) : Module.Finite ℝ (dimPK k K) := by
  unfold dimPK; infer_instance

theorem dim_hdim_eq {k : ℕ} (Z : Set (Fin k → ℝ)) (K : ℕ) :
    hdim Z K = Module.finrank ℝ ((dimPK k K).map (resOn Z)) := rfl

theorem dim_resOn_apply {k : ℕ} (Z : Set (Fin k → ℝ)) (p : MvPolynomial (Fin k) ℝ) (z : Z) :
    resOn Z p z = MvPolynomial.eval z.1 p := rfl

/-- comparison principle -/
theorem dim_hdim_le {k : ℕ} {Z Z' : Set (Fin k → ℝ)} {K : ℕ}
    (h : ∀ p : MvPolynomial (Fin k) ℝ, (∀ z ∈ Z', MvPolynomial.eval z p = 0) →
      ∀ z ∈ Z, MvPolynomial.eval z p = 0) : hdim Z K ≤ hdim Z' K := by
  have key : LinearMap.ker ((resOn Z').domRestrict (dimPK k K)) ≤
      LinearMap.ker ((resOn Z).domRestrict (dimPK k K)) := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have := h p.1 (fun z hz => congrFun hp ⟨z, hz⟩)
    ext z
    exact this z.1 z.2
  have e : ∀ Y : Set (Fin k → ℝ), hdim Y K =
      Module.finrank ℝ (LinearMap.range ((resOn Y).domRestrict (dimPK k K))) := by
    intro Y
    rw [dim_hdim_eq, LinearMap.range_domRestrict]
  have h1 := LinearMap.finrank_range_add_finrank_ker ((resOn Z').domRestrict (dimPK k K))
  have h2 := LinearMap.finrank_range_add_finrank_ker ((resOn Z).domRestrict (dimPK k K))
  have h3 := Submodule.finrank_mono key
  rw [e Z, e Z']
  omega

theorem dim_hdim_mono {k : ℕ} (Z : Set (Fin k → ℝ)) {K L : ℕ} (h : K ≤ L) :
    hdim Z K ≤ hdim Z L := by
  rw [dim_hdim_eq, dim_hdim_eq]
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  intro p hp
  rw [dim_mem_PK] at hp ⊢
  omega

theorem dimLT_mono {k d : ℕ} {Z Z' : Set (Fin k → ℝ)} (h : Z ⊆ Z') (hZ : DimLT Z' d) : DimLT Z d := by
  obtain ⟨c, hc⟩ := hZ
  refine ⟨c, fun K => le_trans (Nat.mul_le_mul_left _ ?_) (hc K)⟩
  exact dim_hdim_le (fun p hp z hz => hp z (h hz))

theorem dimLT_le {k d e : ℕ} {Z : Set (Fin k → ℝ)} (h : d ≤ e) (hZ : DimLT Z d) : DimLT Z e := by
  obtain ⟨c, hc⟩ := hZ
  exact ⟨c, fun K => (hc K).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos K) h))⟩

theorem dim_hdim_iUnion {k : ℕ} {β : Type} [Fintype β] (Z : β → Set (Fin k → ℝ)) (K : ℕ) :
    hdim (⋃ i, Z i) K ≤ ∑ i, hdim (Z i) K := by
  let W : β → Type := fun i => (dimPK k K).map (resOn (Z i))
  let L : dimPK k K →ₗ[ℝ] (∀ i, ((dimPK k K).map (resOn (Z i)))) :=
    LinearMap.pi (fun i => (resOn (Z i)).submoduleMap (dimPK k K))
  have key : LinearMap.ker L ≤
      LinearMap.ker ((resOn (⋃ i, Z i)).domRestrict (dimPK k K)) := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    ext z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 z.2
    have := congrArg Subtype.val (congrFun hp i)
    exact congrFun this ⟨z.1, hi⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker ((resOn (⋃ i, Z i)).domRestrict (dimPK k K))
  have h3 := Submodule.finrank_mono key
  have h4 := Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_pi_fintype] at h4
  rw [LinearMap.range_domRestrict] at h2
  simp only [dim_hdim_eq]
  omega

theorem dimLT_iUnion {k d : ℕ} {β : Type} [Finite β] {Z : β → Set (Fin k → ℝ)}
    (h : ∀ i, DimLT (Z i) d) : DimLT (⋃ i, Z i) d := by
  have := Fintype.ofFinite β
  choose c hc using h
  refine ⟨∑ i, c i, fun K => ?_⟩
  refine (Nat.mul_le_mul_left _ (dim_hdim_iUnion Z K)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => hc i K)

theorem dimLT_closure {k d : ℕ} {Z : Set (Fin k → ℝ)} (hZ : DimLT Z d) : DimLT (closure Z) d := by
  obtain ⟨c, hc⟩ := hZ
  refine ⟨c, fun K => le_trans (Nat.mul_le_mul_left _ ?_) (hc K)⟩
  apply dim_hdim_le
  intro p hp z hz
  have hcl : IsClosed {z : Fin k → ℝ | MvPolynomial.eval z p = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  exact closure_minimal hp hcl hz

theorem dim_one_le {k : ℕ} {Z : Set (Fin k → ℝ)} (h : Z.Nonempty) (K : ℕ) : 1 ≤ hdim Z K := by
  obtain ⟨z, hz⟩ := h
  rw [dim_hdim_eq]
  have hm : resOn Z 1 ∈ (dimPK k K).map (resOn Z) :=
    Submodule.mem_map_of_mem (dim_mem_PK.2 (by simp))
  rw [Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨_, hm⟩, fun h0 => ?_⟩
  have : MvPolynomial.eval z (1 : MvPolynomial (Fin k) ℝ) = 0 := congrFun (congrArg Subtype.val h0) ⟨z, hz⟩
  simp at this

theorem dimLT_zero {k : ℕ} {Z : Set (Fin k → ℝ)} (hZ : DimLT Z 0) : Z = ∅ := by
  by_contra hne
  obtain ⟨c, hc⟩ := hZ
  have h1 := hc c
  have h2 := dim_one_le (Set.nonempty_iff_ne_empty.2 hne) c
  rw [pow_zero, mul_one] at h1
  nlinarith

theorem dim_cell_Ω {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) :
    Ω = (fun (x : Fin k → ℝ) (i : Fin d) => x (ι i)) '' C := by
  ext u
  constructor
  · intro hu
    exact ⟨σ u, hC.maps u hu, funext (hC.sec u hu)⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hC.coord x hx).1

theorem dim_cell_conn {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) : IsConnected Ω := by
  rw [dim_cell_Ω hC]
  exact hC.conn.image _ (continuous_pi (fun i => continuous_apply (ι i))).continuousOn

theorem dim_cell_an {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (p : MvPolynomial (Fin k) ℝ) :
    AnalyticOnNhd ℝ (fun u => MvPolynomial.eval (σ u) p) Ω := by
  intro u hu
  exact (AnalyticOnNhd.eval_mvPolynomial p (σ u) (Set.mem_univ _)).comp (hC.an u hu)

theorem cell_irred {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (p q : MvPolynomial (Fin k) ℝ)
    (h : ∀ x ∈ C, MvPolynomial.eval x (p * q) = 0) :
    (∀ x ∈ C, MvPolynomial.eval x p = 0) ∨ (∀ x ∈ C, MvPolynomial.eval x q = 0) := by
  by_cases hp : ∀ x ∈ C, MvPolynomial.eval x p = 0
  · exact Or.inl hp
  right
  push Not at hp
  obtain ⟨x, hx, hpx⟩ := hp
  obtain ⟨hu, hs⟩ := hC.coord x hx
  set u := (fun i => x (ι i)) with hudef
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (σ u) p) u := (dim_cell_an hC p u hu).continuousAt
  have hne : ∀ᶠ v in nhds u, MvPolynomial.eval (σ v) p ≠ 0 :=
    hcont.eventually_ne (by simpa only [hs] using hpx)
  have hz : (fun u => MvPolynomial.eval (σ u) q) =ᶠ[nhds u] 0 := by
    filter_upwards [hne, hC.openΩ.mem_nhds hu] with v hv hvΩ
    have := h _ (hC.maps v hvΩ)
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hv
  have := (dim_cell_an hC q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (dim_cell_conn hC).isPreconnected hu hz
  intro y hy
  obtain ⟨hv, hs'⟩ := hC.coord y hy
  have h2 := this hv
  simp only [hs'] at h2
  exact h2

theorem dim_zero_step {k : ℕ} {Z : Set (Fin k → ℝ)} (q : MvPolynomial (Fin k) ℝ)
    (hirr : ∀ p : MvPolynomial (Fin k) ℝ, (∀ x ∈ Z, MvPolynomial.eval x (p * q) = 0) →
      ∀ x ∈ Z, MvPolynomial.eval x p = 0) (K : ℕ) :
    hdim (Z ∩ {x | MvPolynomial.eval x q = 0}) (K + q.totalDegree) + hdim Z K ≤
      hdim Z (K + q.totalDegree) := by
  set L := K + q.totalDegree
  set Y := Z ∩ {x | MvPolynomial.eval x q = 0}
  -- restriction from Z to Y
  let r : (Z → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.funLeft ℝ ℝ (fun y : Y => (⟨y.1, y.2.1⟩ : Z))
  let m : (Z → ℝ) →ₗ[ℝ] (Z → ℝ) := LinearMap.mulLeft ℝ (resOn Z q)
  let V := (dimPK k L).map (resOn Z)
  let U := (dimPK k K).map (resOn Z)
  have hr : LinearMap.range (r.domRestrict V) = (dimPK k L).map (resOn Y) := by
    rw [LinearMap.range_domRestrict, ← Submodule.map_comp]
    rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker (r.domRestrict V)
  rw [hr] at h1
  have h2 : Module.finrank ℝ U ≤ Module.finrank ℝ (LinearMap.ker (r.domRestrict V)) := by
    have hmV : ∀ x ∈ U, m x ∈ V := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨q * p, ?_, ?_⟩
      · have hp' := dim_mem_PK.1 hp
        refine dim_mem_PK.2 ((MvPolynomial.totalDegree_mul _ _).trans ?_)
        omega
      · ext z
        simp [m, dim_resOn_apply]
    let g : U →ₗ[ℝ] LinearMap.ker (r.domRestrict V) :=
      LinearMap.codRestrict _ (m.restrict hmV) (by
        intro x
        rw [LinearMap.mem_ker]
        ext y
        have hy : MvPolynomial.eval y.1 q = 0 := y.2.2
        change resOn Z q ⟨y.1, y.2.1⟩ * x.1 ⟨y.1, y.2.1⟩ = 0
        rw [dim_resOn_apply, hy, zero_mul])
    apply LinearMap.finrank_le_finrank_of_injective (f := g)
    refine (injective_iff_map_eq_zero g).2 ?_
    rintro ⟨_, p, hp, rfl⟩ h0
    have h0' : m (resOn Z p) = 0 := congrArg (fun t => t.1.1) h0
    apply Subtype.ext
    ext z
    refine hirr p (fun x hx => ?_) z.1 z.2
    have := congrFun h0' ⟨x, hx⟩
    rw [map_mul, mul_comm]
    exact this
  rw [dim_hdim_eq, dim_hdim_eq, dim_hdim_eq]
  change _ + Module.finrank ℝ U ≤ Module.finrank ℝ V
  omega

theorem cell_zero {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (q : MvPolynomial (Fin k) ℝ)
    (h : ∃ x ∈ C, MvPolynomial.eval x q ≠ 0) :
    DimLT (closure C ∩ {x | MvPolynomial.eval x q = 0}) d := by
  obtain ⟨x0, hx0, hq0⟩ := h
  have hirr : ∀ p : MvPolynomial (Fin k) ℝ, (∀ x ∈ closure C, MvPolynomial.eval x (p * q) = 0) →
      ∀ x ∈ closure C, MvPolynomial.eval x p = 0 := by
    intro p hp
    have h1 := (cell_irred hC p q (fun x hx => hp x (subset_closure hx))).resolve_right
      (fun h => hq0 (h x0 hx0))
    have hcl : IsClosed {z : Fin k → ℝ | MvPolynomial.eval z p = 0} :=
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
    exact fun x hx => closure_minimal h1 hcl hx
  obtain ⟨c, hc⟩ := dimLT_closure hC.growth
  set D := q.totalDegree with hD
  have hstep : ∀ K J : ℕ, J * hdim (closure C ∩ {x | MvPolynomial.eval x q = 0}) K ≤
      hdim (closure C) (K + J * D) := by
    intro K J
    induction J with
    | zero => simp
    | succ J ih =>
      have h1 := dim_zero_step q hirr (K + J * D)
      have h2 := dim_hdim_mono (closure C ∩ {x | MvPolynomial.eval x q = 0})
        (show K ≤ K + J * D + q.totalDegree by omega)
      have h3 : K + (J + 1) * D = K + J * D + q.totalDegree := by rw [← hD]; ring
      rw [h3, Nat.succ_mul]
      omega
  refine ⟨c * (D + 1) ^ d, fun K => ?_⟩
  refine (hstep K (K + 1)).trans ?_
  set M := K + (K + 1) * D with hM
  have h1 := hc M
  have h2 : hdim (closure C) M ≤ c * (M + 1) ^ d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos M)
    calc (M + 1) * hdim (closure C) M ≤ c * (M + 1) ^ (d + 1) := h1
      _ = (M + 1) * (c * (M + 1) ^ d) := by ring
  refine h2.trans (le_of_eq ?_)
  have : M + 1 = (D + 1) * (K + 1) := by rw [hM]; ring
  rw [this, mul_pow]
  ring

theorem cell_frontier {k d : ℕ} {G : Finset (MvPolynomial (Fin k) ℝ)} {x₀ : Fin k → ℝ}
    {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)} {σ : (Fin d → ℝ) → Fin k → ℝ}
    (hC : IsCell (cls G x₀) d ι Ω σ) : DimLT (closure (cls G x₀) \ cls G x₀) d := by
  have hx0 : x₀ ∈ cls G x₀ := fun g _ => rfl
  let β := {g : MvPolynomial (Fin k) ℝ // g ∈ G ∧ MvPolynomial.eval x₀ g ≠ 0}
  have : Finite β := Finite.of_injective (fun b : β => (⟨b.1, b.2.1⟩ : G))
    (fun a b h => Subtype.ext (congrArg (fun t : G => t.1) h))
  have hU : DimLT (⋃ b : β, closure (cls G x₀) ∩ {x | MvPolynomial.eval x b.1 = 0}) d :=
    dimLT_iUnion (fun b => cell_zero hC b.1 ⟨x₀, hx0, b.2.2⟩)
  refine dimLT_mono ?_ hU
  rintro z ⟨hz, hzn⟩
  have : ∃ g ∈ G, QE.rsign (MvPolynomial.eval x₀ g) ≠ QE.rsign (MvPolynomial.eval z g) := by
    by_contra hcon
    push Not at hcon
    exact hzn hcon
  obtain ⟨g, hg, hne⟩ := this
  have hcont := MvPolynomial.continuous_eval g
  rw [Set.mem_iUnion]
  rcases lt_trichotomy (MvPolynomial.eval x₀ g) 0 with h | h | h
  · have hle : MvPolynomial.eval z g ≤ 0 := by
      refine closure_minimal (s := cls G x₀) (t := {y | MvPolynomial.eval y g ≤ 0}) ?_
        (isClosed_le hcont continuous_const) hz
      intro y hy
      have := hy g hg
      by_contra hy'
      simp only [Set.mem_ofPred_eq, not_le] at hy'
      simp [QE.rsign, h, hy'.ne', not_lt.2 hy'.le] at this
    refine ⟨⟨g, hg, h.ne⟩, hz, le_antisymm hle (not_lt.1 fun hlt => hne ?_)⟩
    simp [QE.rsign, h, hlt]
  · exfalso
    apply hne
    have : MvPolynomial.eval z g = 0 := by
      refine closure_minimal (s := cls G x₀) (t := {y | MvPolynomial.eval y g = 0}) ?_
        (isClosed_eq hcont continuous_const) hz
      intro y hy
      have := hy g hg
      by_contra hy'
      simp only [Set.mem_ofPred_eq] at hy'
      rcases lt_or_gt_of_ne hy' with h1 | h1
      · simp [QE.rsign, h, h1] at this
      · simp [QE.rsign, h, h1.ne', not_lt.2 h1.le] at this
    rw [h, this]
  · have hle : 0 ≤ MvPolynomial.eval z g := by
      refine closure_minimal (s := cls G x₀) (t := {y | 0 ≤ MvPolynomial.eval y g}) ?_
        (isClosed_le continuous_const hcont) hz
      intro y hy
      have := hy g hg
      by_contra hy'
      simp only [Set.mem_ofPred_eq, not_le] at hy'
      simp [QE.rsign, h.ne', hy', not_lt.2 h.le] at this
    refine ⟨⟨g, hg, h.ne'⟩, hz, le_antisymm (not_lt.1 fun hlt => hne ?_) hle⟩
    simp [QE.rsign, h.ne', not_lt.2 h.le, hlt.ne', not_lt.2 hlt.le]

theorem dim_box {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (m : ℕ) :
    (m + 1) ^ d ≤ hdim C (d * m) := by
  let expo : (Fin d → Fin (m + 1)) → (Fin d →₀ ℕ) := fun a => Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))
  have hexpo : Function.Injective expo := by
    intro a b h
    funext i
    apply Fin.ext
    exact DFunLike.congr_fun h i
  let mon : (Fin d → Fin (m + 1)) → MvPolynomial (Fin d) ℝ := fun a => MvPolynomial.monomial (expo a) 1
  have hmon : LinearIndependent ℝ mon := by
    have := (MvPolynomial.basisMonomials (Fin d) ℝ).linearIndependent.comp expo hexpo
    have e : mon = (MvPolynomial.basisMonomials (Fin d) ℝ) ∘ expo := by
      funext a
      simp [mon]
    rw [e]
    exact this
  -- restriction to C of renamed polynomials is injective
  let T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (C → ℝ) :=
    (resOn C).comp (MvPolynomial.rename ι).toLinearMap
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    obtain ⟨u, hu⟩ := (dim_cell_conn hC).nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.openΩ u hu
    apply MvPolynomial.funext_set (fun i => Metric.ball (u i) ε)
    · intro i
      rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
    · intro x hx
      have hxΩ : x ∈ Ω := by
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i
        exact hx i (Set.mem_univ i)
      have := congrFun hp ⟨σ x, hC.maps x hxΩ⟩
      change MvPolynomial.eval (σ x) (MvPolynomial.rename ι p) = 0 at this
      rw [MvPolynomial.eval_rename] at this
      rw [map_zero, ← this]
      congr 1
      congr 1
      funext i
      exact (hC.sec x hxΩ i).symm
  have hind : LinearIndependent ℝ (fun a => T (mon a)) := hmon.map' T hT
  have hmem : ∀ a, T (mon a) ∈ (dimPK k (d * m)).map (resOn C) := by
    intro a
    refine Submodule.mem_map_of_mem (dim_mem_PK.2 ?_)
    refine (MvPolynomial.totalDegree_rename_le ι _).trans ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, (expo a) i ≤ ∑ _i : Fin d, m := Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.1 (a i).2)
      _ = d * m := by simp
  have hind' : LinearIndependent ℝ (fun a => (⟨T (mon a), hmem a⟩ : (dimPK k (d * m)).map (resOn C))) := by
    apply LinearIndependent.of_comp ((dimPK k (d * m)).map (resOn C)).subtype
    exact hind
  have := hind'.fintype_card_le_finrank
  simpa [dim_hdim_eq] using this

theorem cell_lt_of_dimLT {k d e : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (h : DimLT C e) : d < e := by
  by_contra hed
  push Not at hed
  obtain ⟨c, hc⟩ := dimLT_le hed h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := dimLT_zero ⟨c, hc⟩
    exact hC.conn.nonempty.ne_empty this
  · set m := c * d ^ d with hm
    have h1 := hc (d * m)
    have h2 := dim_box hC m
    have h3 : d * m + 1 ≤ d * (m + 1) := by nlinarith
    have h4 : (d * m + 1) * (m + 1) ^ d ≤ m * (m + 1) ^ d :=
      calc (d * m + 1) * (m + 1) ^ d ≤ (d * m + 1) * hdim C (d * m) := Nat.mul_le_mul_left _ h2
        _ ≤ c * (d * m + 1) ^ d := h1
        _ ≤ c * (d * (m + 1)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 d)
        _ = m * (m + 1) ^ d := by rw [hm, mul_pow]; ring
    have h5 := Nat.le_of_mul_le_mul_right h4 (by positivity)
    nlinarith
end Sol244419
namespace Sol244419
section
variable {k : ℕ} {C : Set (Fin k → ℝ)} {N : ℕ}

theorem Int_evP_lft (s : ℝ) (x : C) (y : Fin N → ℝ)
    (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)) : evP s x y (lft C g) = ev g x.1 y := by
  unfold evP lft ev
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, MvPolynomial.eval_map]
  congr 1
  · ext i
    · simp [evR, evPF, evC]
    · simp only [evR, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change MvPolynomial.eval x.1 (MvPolynomial.X i) = _
      simp

noncomputable def Int_dd (y : Fin N → ℝ) : ℝ := 1 + ∑ j, y j ^ 2

theorem Int_dd_one (y : Fin N → ℝ) : 1 ≤ Int_dd y := by
  unfold Int_dd
  have : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem Int_dd_pos (y : Fin N → ℝ) : 0 < Int_dd y := lt_of_lt_of_le one_pos (Int_dd_one y)

theorem Int_abs_le_dd (y : Fin N → ℝ) (j : Fin N) : |y j| ≤ Int_dd y := by
  unfold Int_dd
  have h : y j ^ 2 ≤ ∑ j, y j ^ 2 :=
    Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : |y j| ≤ 1 + y j ^ 2 := by
    rw [← sq_abs]; nlinarith [sq_nonneg (|y j| - 1), abs_nonneg (y j)]
  linarith

theorem Int_norm_le_dd (y : Fin N → ℝ) : (1 + ‖y‖) / 2 ≤ Int_dd y := by
  have h : ‖y‖ ≤ Int_dd y :=
    (pi_norm_le_iff_of_nonneg (Int_dd_pos y).le).2 fun j => Int_abs_le_dd y j
  have := Int_dd_one y
  linarith

theorem Int_dd_cont : Continuous (Int_dd (N := N)) := by
  unfold Int_dd; fun_prop

theorem Int_dd_integrable :
    Integrable (fun y : Fin N → ℝ => Int_dd y ^ (-((N : ℝ) + 1))) := by
  have h1 : Integrable (fun y : Fin N → ℝ => (1 + ‖y‖) ^ (-((N : ℝ) + 1))) := by
    apply integrable_one_add_norm
    simp
  refine (h1.const_mul ((1 / 2 : ℝ) ^ (-((N : ℝ) + 1)))).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    exact Int_dd_cont.rpow_const fun y => Or.inl (Int_dd_pos y).ne'
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Int_dd_pos y).le _),
      ← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
    have := Int_norm_le_dd y
    linarith

theorem Int_evP_Dy (s : ℝ) (x : C) (y : Fin N → ℝ) : evP s x y (Dy C) = Int_dd y := by
  simp [evP, Dy, Int_dd]

noncomputable def Int_B (s : ℝ) (x : C) (a : Rsy C N) : ℝ :=
  ∑ m ∈ a.support, |evR s x (a.coeff m)|

theorem Int_B_nonneg (s : ℝ) (x : C) (a : Rsy C N) : 0 ≤ Int_B s x a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Int_evP_eq (s : ℝ) (x : C) (y : Fin N → ℝ) (a : Rsy C N) :
    evP s x y a = ∑ m ∈ a.support, evR s x (a.coeff m) * ∏ i, y i ^ m i := by
  unfold evP
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

theorem Int_evP_le (s : ℝ) (x : C) (y : Fin N → ℝ) (a : Rsy C N) :
    |evP s x y a| ≤ Int_B s x a * Int_dd y ^ a.totalDegree := by
  rw [Int_evP_eq, Int_B, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  calc ∏ i, |y i ^ m i| ≤ ∏ i, Int_dd y ^ m i := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (Int_abs_le_dd y i) _
    _ = Int_dd y ^ (∑ i, m i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
        refine pow_le_pow_right₀ (Int_dd_one y) ?_
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

theorem Int_evPF_cont (c : PF C) : Continuous fun x : C => evPF x c := by
  obtain ⟨_, q, rfl⟩ := c
  change Continuous fun x : C => MvPolynomial.eval x.1 q
  exact (MvPolynomial.continuous_eval q).comp continuous_subtype_val

theorem Int_evR_cont (s : ℝ) (c : Rs C) : Continuous fun x : C => evR s x c := by
  unfold evR
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum]
  exact continuous_finsetSum _ fun i _ => (Int_evPF_cont _).mul continuous_const

theorem Int_B_cont (s : ℝ) (a : Rsy C N) : Continuous fun x : C => Int_B s x a :=
  continuous_finsetSum _ fun _ _ => (Int_evR_cont _ _).abs

theorem Int_evP_cont (s : ℝ) (x : C) (a : Rsy C N) : Continuous fun y => evP s x y a := by
  simp only [Int_evP_eq]
  fun_prop

theorem Int_evP_contx (s : ℝ) (y : Fin N → ℝ) (a : Rsy C N) : Continuous fun x : C => evP s x y a := by
  simp only [Int_evP_eq]
  exact continuous_finsetSum _ fun i _ => (Int_evR_cont _ _).mul continuous_const

variable (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Int_pp (s : ℝ) (x : C) (y : Fin N → ℝ) :
    evP s x y (pp C S) = ∏ g ∈ S, ev g x.1 y := by
  simp only [pp, map_prod, Int_evP_lft]

theorem Int_pp_pos (s : ℝ) (x : C) (y : Fin N → ℝ) (hy : y ∈ fib S x.1) :
    0 < evP s x y (pp C S) := by
  rw [Int_pp]; exact Finset.prod_pos hy

theorem Int_QQ (s : ℝ) (x : C) (y : Fin N → ℝ) :
    evP s x y (QQ C S) = evP s x y (pp C S) * Int_dd y := by
  rw [QQ, map_mul, Int_evP_Dy]

theorem Int_fib_open (x : C) : IsOpen (fib S x.1 : Set (Fin N → ℝ)) := by
  have : (fib S x.1 : Set (Fin N → ℝ)) = ⋂ g ∈ S, {y | 0 < ev g x.1 y} := by
    ext y; simp [fib]
  rw [this]
  refine isOpen_biInter_finset fun g _ => isOpen_lt continuous_const ?_
  exact MvPolynomial.continuous_eval _

theorem Int_w_le (s : ℝ) (x : C) (y : Fin N → ℝ) :
    evP s x y (pp C S) / Int_dd y ^ lam C S ≤ Int_B s x (pp C S) / Int_dd y := by
  have hD := Int_dd_pos y
  rw [div_le_div_iff₀ (pow_pos hD _) hD, lam, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Int_evP_le s x y _)) hD.le

theorem Int_rpow_aux (p D s : ℝ) (hp : 0 < p) (hD : 1 ≤ D) (l K : ℕ) :
    (p / D ^ l) ^ s / (p * D) ^ K ≤ (p / D ^ l) ^ (s - K) := by
  have hD0 : 0 < D := by linarith
  have hw : 0 < p / D ^ l := by positivity
  rw [Real.rpow_sub hw, Real.rpow_natCast]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine pow_le_pow_left₀ hw.le ?_ _
  calc p / D ^ l ≤ p := div_le_self hp.le (one_le_pow₀ hD)
    _ ≤ p * D := le_mul_of_one_le_right hp.le hD

theorem Int_bound (K : ℕ) (a : Rsy C N) (s : ℝ) (hs : thr K a < s) (x : C) (y : Fin N → ℝ) :
    ‖Psi C S K a s x y‖ ≤
      Int_B s x a * Int_B s x (pp C S) ^ (s - K) * Int_dd y ^ (-((N : ℝ) + 1)) := by
  have hD := Int_dd_pos y
  have hB := Int_B_nonneg s x a
  have hB' := Int_B_nonneg s x (pp C S)
  have hr : 0 ≤ Int_B s x a * Int_B s x (pp C S) ^ (s - K) * Int_dd y ^ (-((N : ℝ) + 1)) := by
    positivity
  by_cases hy : y ∈ fib S x.1
  swap
  · rw [Psi, Set.indicator_of_notMem hy, norm_zero]; exact hr
  rw [Psi, Set.indicator_of_mem hy, Int_QQ, Int_evP_Dy]
  have hp := Int_pp_pos S s x y hy
  simp only [thr] at hs
  push_cast at hs
  have hsK : 0 ≤ s - K := by
    have : (0:ℝ) ≤ a.totalDegree := Nat.cast_nonneg _
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    linarith
  have hw : 0 < evP s x y (pp C S) / Int_dd y ^ lam C S := by positivity
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, mul_div_assoc, abs_mul,
    abs_of_nonneg (a := _ / _) (by positivity)]
  have h1 := Int_rpow_aux _ _ s hp (Int_dd_one y) (lam C S) K
  have h2 : (evP s x y (pp C S) / Int_dd y ^ lam C S) ^ (s - K) ≤
      Int_B s x (pp C S) ^ (s - K) * Int_dd y ^ (-(s - K)) := by
    refine (Real.rpow_le_rpow hw.le (Int_w_le S s x y) hsK).trans (le_of_eq ?_)
    rw [Real.div_rpow hB' hD.le, Real.rpow_neg hD.le, div_eq_mul_inv]
  calc _ ≤ (Int_B s x a * Int_dd y ^ a.totalDegree) *
        (Int_B s x (pp C S) ^ (s - K) * Int_dd y ^ (-(s - K))) :=
        mul_le_mul (Int_evP_le s x y a) (h1.trans h2) (by positivity) (by positivity)
    _ = Int_B s x a * Int_B s x (pp C S) ^ (s - K) *
        Int_dd y ^ ((a.totalDegree : ℝ) + -(s - K)) := by
        rw [Real.rpow_add hD, Real.rpow_natCast]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (Int_dd_one y) (by linarith)

theorem Int_Psi_meas (K : ℕ) (a : Rsy C N) (s : ℝ) (x : C) :
    Measurable (Psi C S K a s x) := by
  unfold Psi
  refine Measurable.indicator ?_ (Int_fib_open S x).measurableSet
  have h := fun a : Rsy C N => (Int_evP_cont s x a).measurable
  exact ((h _).div ((h _).pow_const _)).mul (((h _).div ((h _).pow_const _)).pow_const _)

end
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Psi_integrable (K : ℕ) (a : Rsy C N) (s : ℝ) (hs : thr K a < s) (x : C) :
    Integrable (Psi C S K a s x) :=
  (Int_dd_integrable.const_mul _).mono' (Int_Psi_meas S K a s x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => Int_bound S K a s hs x y)

theorem II_Q (K : ℕ) (a : Rsy C N) (s : ℝ) (x : C) :
    II C S (K + 1) (QQ C S * a) s x = II C S K a s x := by
  unfold II
  congr 1
  ext y
  by_cases hy : y ∈ fib S x.1
  swap
  · rw [Psi, Psi, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [Psi, Psi, Set.indicator_of_mem hy, Set.indicator_of_mem hy, map_mul, pow_succ']
  have h : evP s x y (QQ C S) ≠ 0 := by
    rw [Int_QQ]; exact (mul_pos (Int_pp_pos S s x y hy) (Int_dd_pos y)).ne'
  rw [mul_div_mul_left _ _ h]

theorem II_shift (K : ℕ) (a : Rsy C N) (M : ℕ) : ∃ (K' : ℕ) (a' : Rsy C N), ∀ (s : ℝ) (x : C),
    II C S K a (s + M) x = II C S K' a' s x := by
  refine ⟨K + lam C S * M, MvPolynomial.map (Polynomial.compRingHom (Polynomial.X + Polynomial.C (M : PF C))) a *
    pp C S ^ ((lam C S + 1) * M), fun s x => ?_⟩
  unfold II
  congr 1
  ext y
  by_cases hy : y ∈ fib S x.1
  swap
  · rw [Psi, Psi, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [Psi, Psi, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  have h1 : evP s x y (MvPolynomial.map (Polynomial.compRingHom
      (Polynomial.X + Polynomial.C (M : PF C))) a) = evP (s + M) x y a := by
    unfold evP
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
    ext c
    · simp [evR]
    · simp [evR]
  rw [map_mul, h1, map_pow]
  have hpp : evP (s + M) x y (pp C S) = evP s x y (pp C S) := by rw [Int_pp, Int_pp]
  simp only [Int_QQ, Int_evP_Dy, hpp]
  have hp := Int_pp_pos S s x y hy
  have hD := Int_dd_pos y
  rw [Real.rpow_add_natCast (by positivity), div_pow, ← pow_mul]
  have e1 : (lam C S + 1) * M = lam C S * M + M := by ring
  rw [e1, pow_add, pow_add, mul_pow, mul_pow]
  field_simp

end
end Sol244419
namespace Sol244419

theorem Int_core {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset ι)
    (g : ι → E → ℝ) (p D a : E → ℝ) (p' D' a' : E →L[ℝ] ℝ) (e : E) (hp : ∀ z, p z = ∏ i ∈ S, g i z)
    (hg : ∀ i ∈ S, ContinuousAt (g i) e) (hp' : HasFDerivAt p p' e) (hD' : HasFDerivAt D D' e)
    (ha' : HasFDerivAt a a' e) (hD : ∀ z, 1 ≤ D z) (K l : ℕ) (s : ℝ) (hs : (K : ℝ) + 2 < s)
    (F : Set E) (hF : F = {z | ∀ i ∈ S, 0 < g i z}) :
    HasFDerivAt (F.indicator fun z => a z / (p z * D z) ^ K * (p z / D z ^ l) ^ s)
      (F.indicator (fun z => ((1 / (p z * D z) ^ (K + 1)) * (p z / D z ^ l) ^ s) •
        ((p z * D z) • a' - (K * a z) • (p z • D' + D z • p') +
          (s * a z) • (D z • p' - (l * p z) • D'))) e) e := by
  have hD0 : ∀ z, 0 < D z := fun z => lt_of_lt_of_le one_pos (hD z)
  by_cases he : e ∈ F
  · have hev : ∀ᶠ z in nhds e, z ∈ F := by
      subst hF
      simp only [Set.mem_ofPred_eq]
      rw [Filter.eventually_all_finset]
      intro i hi
      exact (hg i hi).eventually (lt_mem_nhds (he i hi))
    have hpe : 0 < p e := by
      rw [hp]; subst hF; exact Finset.prod_pos he
    have hDe := hD0 e
    rw [Set.indicator_of_mem he]
    have hw : 0 < p e / D e ^ l := by positivity
    have h1 := (hp'.mul hD').pow K
    have h2 : HasFDerivAt (fun z => p z / D z ^ l)
        ((p e / D e ^ l) • ((p e)⁻¹ • p' - ((l:ℝ) * (D e)⁻¹) • D')) e := by
      have h3 := hp'.mul ((hasDerivAt_inv (pow_pos hDe l).ne').comp_hasFDerivAt e (hD'.pow l))
      refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      · ext v
        rcases l with _ | l
        · simp
          field_simp
        · simp
          field_simp
          ring
      · simp [div_eq_mul_inv]
    have h4 := h2.rpow_const (p := s) (Or.inl hw.ne')
    have h5 := (ha'.mul ((hasDerivAt_inv (pow_pos (mul_pos hpe hDe) K).ne').comp_hasFDerivAt e h1)).mul h4
    refine (h5.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext v
      have hws : (p e / D e ^ l) ^ (s - 1) = (p e / D e ^ l) ^ s / (p e / D e ^ l) := by
        rw [Real.rpow_sub_one hw.ne']
      rcases K with _ | K
      · simp [hws]
        field_simp
        ring
      · simp [hws]
        field_simp
        ring
    · filter_upwards [hev] with z hz
      rw [Set.indicator_of_mem hz]
      simp [div_eq_mul_inv]
  · rw [Set.indicator_of_notMem he]
    by_cases hneg : ∃ i ∈ S, g i e < 0
    · obtain ⟨i, hi, hlt⟩ := hneg
      have hev : ∀ᶠ z in nhds e, z ∉ F := by
        filter_upwards [(hg i hi).eventually (gt_mem_nhds hlt)] with z hz hzF
        subst hF
        exact lt_asymm hz (hzF i hi)
      refine (hasFDerivAt_const (0:ℝ) e).congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      rw [Set.indicator_of_notMem hz]
    · push Not at hneg
      have hpe : p e = 0 := by
        subst hF
        simp only [Set.mem_ofPred_eq, not_forall] at he
        obtain ⟨i, hi, h⟩ := he
        rw [hp]
        exact Finset.prod_eq_zero hi (le_antisymm (not_lt.1 h) (hneg i hi))
      have hG : HasFDerivAt (fun z => a z * p z ^ 2) (0 : E →L[ℝ] ℝ) e := by
        refine (ha'.mul (hp'.pow 2)).congr_fderiv ?_
        ext v; simp [hpe]
      have hlt : ∀ᶠ z in nhds e, p z < 1 :=
        hp'.continuousAt.eventually (gt_mem_nhds (by rw [hpe]; exact one_pos))
      rw [hasFDerivAt_iff_isLittleO] at hG ⊢
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hG
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hlt] with z hz
      rw [Set.indicator_of_notMem he]
      simp only [hpe, zero_apply, sub_zero, one_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      by_cases hzF : z ∈ F
      swap
      · rw [Set.indicator_of_notMem hzF, norm_zero]; exact norm_nonneg _
      rw [Set.indicator_of_mem hzF]
      have hpz : 0 < p z := by
        rw [hp]; subst hF; exact Finset.prod_pos hzF
      have hDz := hD0 z
      rw [norm_mul, norm_mul, norm_div, div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      have hw : 0 < p z / D z ^ l := by positivity
      have hwp : p z / D z ^ l ≤ p z := div_le_self hpz.le (one_le_pow₀ (hD z))
      calc (p z / D z ^ l) ^ s / (p z * D z) ^ K ≤ p z ^ s / p z ^ K := by
            refine div_le_div₀ (by positivity) (Real.rpow_le_rpow hw.le hwp ?_) (by positivity) ?_
            · have : (0:ℝ) ≤ K := Nat.cast_nonneg _
              linarith
            · exact pow_le_pow_left₀ hpz.le (le_mul_of_one_le_right hpz.le (hD z)) _
        _ = p z ^ (s - K) := by rw [Real.rpow_sub hpz, Real.rpow_natCast]
        _ ≤ p z ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hpz hz.le (by linarith)
        _ = p z ^ 2 := by norm_num
end Sol244419
namespace Sol244419

theorem Int_mgf {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (h X : Y → ℝ) (hh : Measurable h)
    (hX : Measurable X) (h0 : ∀ y, 0 ≤ h y) (U : Set ℝ) (hU : IsOpen U)
    (hi : ∀ s ∈ U, Integrable (fun y => h y * Real.exp (s * X y)) μ) :
    AnalyticOnNhd ℝ (fun s => ∫ y, h y * Real.exp (s * X y) ∂μ) U := by
  have hm : Measurable fun y => Real.toNNReal (h y) := hh.real_toNNReal
  have h1 : ∀ s, ProbabilityTheory.mgf X (μ.withDensity fun y => (Real.toNNReal (h y) : ENNReal)) s =
      ∫ y, h y * Real.exp (s * X y) ∂μ := by
    intro s
    unfold ProbabilityTheory.mgf
    rw [integral_withDensity_eq_integral_smul hm]
    congr 1; ext y
    rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 y), smul_eq_mul]
  have h2 := ProbabilityTheory.analyticOnNhd_mgf (X := X)
    (μ := μ.withDensity fun y => (Real.toNNReal (h y) : ENNReal))
  have h3 : U ⊆ interior (ProbabilityTheory.integrableExpSet X
      (μ.withDensity fun y => (Real.toNNReal (h y) : ENNReal))) := by
    refine interior_maximal ?_ hU
    intro s hs
    show Integrable _ _
    rw [integrable_withDensity_iff_integrable_smul hm]
    refine (hi s hs).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (h0 y), smul_eq_mul]
  refine (h2.mono h3).congr hU fun s _ => ?_
  exact h1 s

theorem Int_mgf2 {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (h X : Y → ℝ) (hh : Measurable h)
    (hX : Measurable X) (U : Set ℝ) (hU : IsOpen U)
    (hi : ∀ s ∈ U, Integrable (fun y => h y * Real.exp (s * X y)) μ) :
    AnalyticOnNhd ℝ (fun s => ∫ y, h y * Real.exp (s * X y) ∂μ) U := by
  have hp : ∀ s ∈ U, Integrable (fun y => max (h y) 0 * Real.exp (s * X y)) μ := by
    intro s hs
    refine (hi s hs).pos_part.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le, zero_mul]
  have hn : ∀ s ∈ U, Integrable (fun y => max (-h y) 0 * Real.exp (s * X y)) μ := by
    intro s hs
    refine (hi s hs).neg_part.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le, zero_mul, neg_mul]
  have h1 := Int_mgf μ _ X (hh.max measurable_const) hX (fun y => le_max_right _ _) U hU hp
  have h2 := Int_mgf μ _ X (hh.neg.max measurable_const) hX (fun y => le_max_right _ _) U hU hn
  refine (h1.sub h2).congr hU fun s hs => ?_
  simp only [Pi.sub_apply, Pi.neg_apply]
  rw [← integral_sub (hp s hs) (hn s hs)]
  congr 1; ext y
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (h y) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
end Sol244419
namespace Sol244419
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Int_thr_mono (K : ℕ) (a b : Rsy C N) (h : b.totalDegree ≤ a.totalDegree) :
    thr K b ≤ thr K a := by
  unfold thr
  exact_mod_cast (by omega : K + b.totalDegree + N + 3 ≤ K + a.totalDegree + N + 3)

theorem Int_Psi_exp (K : ℕ) (a : Rsy C N) (s t : ℝ) (x : C) (y : Fin N → ℝ)
    (ha : evP s x y a = evP t x y a) :
    Psi C S K a s x y = (fib S x.1).indicator (fun y => evP t x y a / (evP t x y (QQ C S)) ^ K) y *
      Real.exp (s * Real.log (evP t x y (pp C S) / Int_dd y ^ lam C S)) := by
  by_cases hy : y ∈ fib S x.1
  swap
  · rw [Psi, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have hw : 0 < evP t x y (pp C S) / Int_dd y ^ lam C S :=
    div_pos (Int_pp_pos S t x y hy) (pow_pos (Int_dd_pos y) _)
  rw [Psi, Set.indicator_of_mem hy, Set.indicator_of_mem hy, ha, Int_QQ, Int_QQ, Int_evP_Dy,
    Int_pp, ← Int_pp S t, Real.rpow_def_of_pos hw, mul_comm s]

theorem Int_analytic_aux (K : ℕ) (a : Rsy C N) (x : C) (U : Set ℝ) (hU : IsOpen U)
    (ha : ∀ s t y, evP s x y a = evP t x y a) (hi : ∀ s ∈ U, Integrable (Psi C S K a s x)) :
    AnalyticOnNhd ℝ (fun s => II C S K a s x) U := by
  have hm := fun a : Rsy C N => (Int_evP_cont 0 x a).measurable
  have h := Int_mgf2 (volume : Measure (Fin N → ℝ))
    ((fib S x.1).indicator (fun y => evP 0 x y a / (evP 0 x y (QQ C S)) ^ K))
    (fun y => Real.log (evP 0 x y (pp C S) / Int_dd y ^ lam C S))
    (((hm _).div ((hm _).pow_const _)).indicator (Int_fib_open S x).measurableSet)
    (Real.measurable_log.comp ((hm _).div (Int_dd_cont.measurable.pow_const _))) U hU
    (fun s hs => (hi s hs).congr (Filter.Eventually.of_forall fun y =>
      Int_Psi_exp C S K a s 0 x y (ha s 0 y)))
  refine h.congr hU fun s _ => ?_
  unfold II
  congr 1
  ext y
  exact (Int_Psi_exp C S K a s 0 x y (ha s 0 y)).symm

theorem II_analytic (K : ℕ) (a : Rsy C N) (x : C) :
    AnalyticOnNhd ℝ (fun s => II C S K a s x) (Set.Ioi (thr K a)) := by
  have hmon : ∀ (m : Fin N →₀ ℕ) (s : ℝ) (y : Fin N → ℝ),
      evP s x y (MvPolynomial.monomial m 1 : Rsy C N) = ∏ i, y i ^ m i := by
    intro m s y
    simp [evP, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]
  have hd : ∀ m ∈ a.support, thr K (MvPolynomial.monomial m 1 : Rsy C N) ≤ thr K a := by
    intro m hm
    refine Int_thr_mono C K _ _ ?_
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)
  have h1 : AnalyticOnNhd ℝ (fun s => ∑ m ∈ a.support, evR s x (a.coeff m) *
      II C S K (MvPolynomial.monomial m 1 : Rsy C N) s x) (Set.Ioi (thr K a)) := by
    refine Finset.analyticOnNhd_fun_sum _ fun m hm => ?_
    refine AnalyticOnNhd.mul ?_ ?_
    · have : (fun s => evR s x (a.coeff m)) =
          fun s => Polynomial.eval s ((a.coeff m).map (evPF x)) := by
        ext s
        simp [evR, Polynomial.eval_map]
      rw [this]
      exact fun s _ => AnalyticAt.aeval_polynomial (f := fun s : ℝ => s) analyticAt_id _
    · refine Int_analytic_aux C S K _ x _ isOpen_Ioi (fun s t y => by rw [hmon, hmon]) ?_
      intro s hs
      exact Psi_integrable C S K _ s (lt_of_le_of_lt (hd m hm) hs) x
  refine h1.congr isOpen_Ioi fun s hs => ?_
  simp only [II]
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum]
  · congr 1
    ext y
    by_cases hy : y ∈ fib S x.1
    swap
    · simp only [Psi, Set.indicator_of_notMem hy, mul_zero, Finset.sum_const_zero]
    simp only [Psi, Set.indicator_of_mem hy, hmon]
    rw [Int_evP_eq s x y a, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · intro m hm
    exact (Psi_integrable C S K _ s (lt_of_le_of_lt (hd m hm) hs) x).const_mul _

theorem Int_zero_eq (s : ℝ) (x : C) : Psi C S 0 1 s x = (fib S x.1).indicator fun y =>
    (evP 0 x y (pp C S) / Int_dd y ^ lam C S) ^ s := by
  unfold Psi
  congr 1
  ext y
  rw [Int_evP_Dy, Int_pp, ← Int_pp S 0]
  simp

theorem Int_zero_bound (s : ℝ) (hs : 0 ≤ s) (x : C) (y : Fin N → ℝ) :
    ‖Psi C S 0 1 s x y‖ ≤ (fib S x.1).indicator (fun _ => Int_B 0 x (pp C S) ^ s) y := by
  rw [Int_zero_eq]
  by_cases hy : y ∈ fib S x.1
  swap
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
  rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  have hw : 0 < evP 0 x y (pp C S) / Int_dd y ^ lam C S :=
    div_pos (Int_pp_pos S 0 x y hy) (pow_pos (Int_dd_pos y) _)
  rw [Real.norm_of_nonneg (by positivity)]
  refine Real.rpow_le_rpow hw.le ((Int_w_le S 0 x y).trans ?_) hs
  exact div_le_self (Int_B_nonneg _ _ _) (Int_dd_one y)

theorem Int_zero_integrable (s : ℝ) (hs : 0 ≤ s) (x : C) (hfin : volume (fib S x.1) < ⊤) :
    Integrable (Psi C S 0 1 s x) := by
  refine Integrable.mono' (g := (fib S x.1).indicator fun _ => Int_B 0 x (pp C S) ^ s) ?_
    (Int_Psi_meas S 0 1 s x).aestronglyMeasurable
    (Filter.Eventually.of_forall (Int_zero_bound C S s hs x))
  exact (integrable_indicator_iff (Int_fib_open S x).measurableSet).2 (integrableOn_const hfin.ne)

theorem II_zero_analytic (x : C) (hfin : volume (fib S x.1) < ⊤) :
    AnalyticOnNhd ℝ (fun s => II C S 0 1 s x) (Set.Ioi 0) :=
  Int_analytic_aux C S 0 1 x _ isOpen_Ioi (fun s t y => by simp)
    fun s hs => Int_zero_integrable C S s (le_of_lt hs) x hfin

theorem II_zero_tendsto (x : C) (hfin : volume (fib S x.1) < ⊤) :
    Filter.Tendsto (fun s => II C S 0 1 s x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (volume (fib S x.1)).toReal) := by
  have h0 : (volume (fib S x.1)).toReal = ∫ y, (fib S x.1).indicator (fun _ => (1:ℝ)) y := by
    rw [integral_indicator (Int_fib_open S x).measurableSet]
    simp [Measure.real]
  rw [h0]
  unfold II
  refine tendsto_integral_filter_of_dominated_convergence
    ((fib S x.1).indicator fun _ => max 1 (Int_B 0 x (pp C S))) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun s => (Int_Psi_meas S 0 1 s x).aestronglyMeasurable
  · have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with s hs
    refine Filter.Eventually.of_forall fun y => (Int_zero_bound C S s hs.1.le x y).trans ?_
    refine Set.indicator_le_indicator ?_
    have hB := Int_B_nonneg 0 x (pp C S)
    calc Int_B 0 x (pp C S) ^ s ≤ (max 1 (Int_B 0 x (pp C S))) ^ s :=
          Real.rpow_le_rpow hB (le_max_right _ _) hs.1.le
      _ ≤ (max 1 (Int_B 0 x (pp C S))) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs.2.le
      _ = _ := Real.rpow_one _
  · exact (integrable_indicator_iff (Int_fib_open S x).measurableSet).2 (integrableOn_const hfin.ne)
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [Int_zero_eq]
    by_cases hy : y ∈ fib S x.1
    swap
    · simp only [Set.indicator_of_notMem hy]; exact tendsto_const_nhds
    simp only [Set.indicator_of_mem hy]
    have hw : 0 < evP 0 x y (pp C S) / Int_dd y ^ lam C S :=
      div_pos (Int_pp_pos S 0 x y hy) (pow_pos (Int_dd_pos y) _)
    have := (Real.continuous_const_rpow hw.ne').tendsto 0
    rw [Real.rpow_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

end
end Sol244419
namespace Sol244419
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Int_ydiff (s : ℝ) (x : C) (y : Fin N → ℝ) (b : Rsy C N) :
    ∃ L : (Fin N → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => evP s x y b) L y ∧
      ∀ j, L (Pi.single j 1) = evP s x y (MvPolynomial.pderiv j b) := by
  induction b using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, fun j => by simp⟩
    have : (fun y : Fin N → ℝ => evP s x y (MvPolynomial.C c : Rsy C N)) = fun _ => evR s x c := by
      ext y; simp [evP]
    rw [this]
    exact hasFDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨L1, h1, h1'⟩ := hp
    obtain ⟨L2, h2, h2'⟩ := hq
    refine ⟨L1 + L2, ?_, fun j => ?_⟩
    · simp only [map_add]
      exact h1.add h2
    · rw [add_apply, h1', h2', map_add, map_add]
  | mul_X p i hp =>
    obtain ⟨L1, h1, h1'⟩ := hp
    have hX : ∀ y : Fin N → ℝ, evP s x y (MvPolynomial.X i : Rsy C N) = y i := by
      intro y; simp [evP]
    refine ⟨evP s x y p • ContinuousLinearMap.proj i + y i • L1, ?_, fun j => ?_⟩
    · simp only [map_mul, hX]
      exact h1.mul (hasFDerivAt_apply i y)
    · rw [add_apply, smul_apply, smul_apply, h1', Derivation.leibniz, map_add, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [Ne.symm hij]

theorem Int_ev_cont (x : Fin k → ℝ) (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)) :
    Continuous fun y => ev g x y := MvPolynomial.continuous_eval _

theorem II_T (K : ℕ) (a : Rsy C N) (j : Fin N) : ∃ s₀ : ℝ, ∀ s > s₀, ∀ x : C,
    II C S (K + 1) (QQ C S * MvPolynomial.pderiv j a +
      a * (EE C S j - (K : Rsy C N) * MvPolynomial.pderiv j (QQ C S))) s x = 0 := by
  set T := QQ C S * MvPolynomial.pderiv j a +
      a * (EE C S j - (K : Rsy C N) * MvPolynomial.pderiv j (QQ C S)) with hT
  refine ⟨max (thr K a) (max (thr (K + 1) T) (K + 2)), fun s hs x => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hs
  obtain ⟨hs1, hs2, hs3⟩ := hs
  have hder : ∀ y, HasLineDerivAt ℝ (Psi C S K a s x) (Psi C S (K + 1) T s x y) y
      (Pi.single j 1) := by
    intro y
    obtain ⟨p', hp', hp2⟩ := Int_ydiff C s x y (pp C S)
    obtain ⟨D', hD', hD2⟩ := Int_ydiff C s x y (Dy C)
    obtain ⟨a', ha', ha2⟩ := Int_ydiff C s x y a
    have h := Int_core S (fun g y => ev g x.1 y) (fun y => evP s x y (pp C S))
      (fun y => evP s x y (Dy C)) (fun y => evP s x y a) p' D' a' y (fun z => Int_pp S s x z)
      (fun g _ => (Int_ev_cont x.1 g).continuousAt) hp' hD' ha'
      (fun z => by rw [Int_evP_Dy]; exact Int_dd_one z) K (lam C S) s hs3 (fib S x.1) rfl
    have h2 := h.hasLineDerivAt (Pi.single j 1)
    have e1 : Psi C S K a s x = (fib S x.1).indicator fun z => evP s x z a /
        (evP s x z (pp C S) * evP s x z (Dy C)) ^ K *
        (evP s x z (pp C S) / evP s x z (Dy C) ^ lam C S) ^ s := by
      unfold Psi; simp only [QQ, map_mul]
    rw [e1]
    have key : ∀ (f : (Fin N → ℝ) → ℝ) (v w : ℝ), w = v →
        HasLineDerivAt ℝ f v y (Pi.single j 1) → HasLineDerivAt ℝ f w y (Pi.single j 1) := by
      rintro f v _ rfl h; exact h
    refine key _ _ _ ?_ h2
    by_cases hy : y ∈ fib S x.1
    swap
    · simp only [Psi, Set.indicator_of_notMem hy, zero_apply]
    simp only [Psi, Set.indicator_of_mem hy]
    have hX : evP s x y (MvPolynomial.C Polynomial.X : Rsy C N) = s := by simp [evP, evR]
    simp only [hT, QQ, EE, map_add, map_mul, map_sub, map_natCast, Derivation.leibniz, hX,
      add_apply, sub_apply, smul_apply, smul_eq_mul, hp2, hD2, ha2]
    ring
  have h1 := Psi_integrable C S K a s hs1 x
  have h2 := Psi_integrable C S (K + 1) T s hs2 x
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin N → ℝ))) (f := fun _ => (1:ℝ)) (f' := fun _ => (0:ℝ))
    (g := Psi C S K a s x) (g' := Psi C S (K + 1) T s x) (v := Pi.single j 1)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using h2) (by simpa using h1)
    (fun y _ => (hasFDerivAt_const (1:ℝ) y).hasLineDerivAt _) (fun y _ => hder y)
  simpa [II] using h

end
end Sol244419
namespace Sol244419
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

/-- `H` times each directional derivative of `b` along the cell is again in the ring. -/
def Int_P {C : Set (Fin k → ℝ)} {N d : ℕ} (Ω : Set (Fin d → ℝ)) (xh : (Fin d → ℝ) → C)
    (H : MvPolynomial (Fin k) ℝ) (b : Rsy C N) : Prop :=
  ∃ b' : Fin d → Rsy C N, ∀ (s : ℝ), ∀ u ∈ Ω, ∀ y : Fin N → ℝ, ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
    HasFDerivAt (fun u' => evP s (xh u') y b) L u ∧
      ∀ l, MvPolynomial.eval (xh u).1 H * L (Pi.single l 1) = evP s (xh u) y (b' l)

section
variable {C} {d : ℕ} {Ω : Set (Fin d → ℝ)} {xh : (Fin d → ℝ) → C} {H : MvPolynomial (Fin k) ℝ}

theorem Int_P_add {a b : Rsy C N} (ha : Int_P Ω xh H a) (hb : Int_P Ω xh H b) :
    Int_P Ω xh H (a + b) := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  refine ⟨fun l => a' l + b' l, fun s u hu y => ?_⟩
  obtain ⟨L1, h1, h1'⟩ := ha s u hu y
  obtain ⟨L2, h2, h2'⟩ := hb s u hu y
  refine ⟨L1 + L2, ?_, fun l => ?_⟩
  · simp only [map_add]; exact h1.add h2
  · rw [add_apply, mul_add, h1', h2', map_add]

theorem Int_P_mul {a b : Rsy C N} (ha : Int_P Ω xh H a) (hb : Int_P Ω xh H b) :
    Int_P Ω xh H (a * b) := by
  obtain ⟨a', ha⟩ := ha
  obtain ⟨b', hb⟩ := hb
  refine ⟨fun l => a * b' l + b * a' l, fun s u hu y => ?_⟩
  obtain ⟨L1, h1, h1'⟩ := ha s u hu y
  obtain ⟨L2, h2, h2'⟩ := hb s u hu y
  refine ⟨evP s (xh u) y a • L2 + evP s (xh u) y b • L1, ?_, fun l => ?_⟩
  · simp only [map_mul]; exact h1.mul h2
  · rw [map_add, map_mul, map_mul, ← h1', ← h2', add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring

theorem Int_P_const {b : Rsy C N} (c : ℝ → (Fin N → ℝ) → ℝ) (h : ∀ s x y, evP s x y b = c s y) :
    Int_P Ω xh H b := by
  refine ⟨0, fun s u hu y => ⟨0, ?_, fun l => by simp⟩⟩
  simp only [h]
  exact hasFDerivAt_const _ _

theorem Int_evP_CC (s : ℝ) (x : C) (y : Fin N → ℝ) (q : MvPolynomial (Fin k) ℝ) :
    evP s x y (MvPolynomial.C (Polynomial.C ((evC C).rangeRestrict q)) : Rsy C N) =
      MvPolynomial.eval x.1 q := by
  unfold evP evR
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C]
  rfl

theorem Int_P_all {ι : Fin d → Fin k} {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ)
    (hxh : ∀ u ∈ Ω, (xh u).1 = σ u)
    (hH : ∀ (l : Fin d) (j : Fin k), ∃ q : MvPolynomial (Fin k) ℝ, ∀ u ∈ Ω,
      MvPolynomial.eval (σ u) H * fderiv ℝ σ u (Pi.single l 1) j = MvPolynomial.eval (σ u) q)
    (b : Rsy C N) : Int_P Ω xh H b := by
  have h1 : ∀ q : MvPolynomial (Fin k) ℝ,
      Int_P Ω xh H (MvPolynomial.C (Polynomial.C ((evC C).rangeRestrict q)) : Rsy C N) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => exact Int_P_const (fun _ _ => r) fun s x y => by rw [Int_evP_CC]; simp
    | add p q hp hq => rw [map_add, map_add, map_add]; exact Int_P_add hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul]
      refine Int_P_mul hp ?_
      choose q hq using hH
      refine ⟨fun l => MvPolynomial.C (Polynomial.C ((evC C).rangeRestrict (q l j))),
        fun s u hu y => ⟨(ContinuousLinearMap.proj j).comp (fderiv ℝ σ u), ?_, fun l => ?_⟩⟩
      · have hd := (hC.an u hu).differentiableAt.hasFDerivAt
        have h2 := (hasFDerivAt_apply (𝕜 := ℝ) j (σ u)).comp u hd
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [hC.openΩ.mem_nhds hu] with v hv
        rw [Int_evP_CC, MvPolynomial.eval_X, hxh v hv]; rfl
      · rw [Int_evP_CC, hxh u hu, ← hq l j u hu]; rfl
  induction b using MvPolynomial.induction_on with
  | C c =>
    induction c using Polynomial.induction_on with
    | C a =>
      obtain ⟨q, rfl⟩ := (evC C).rangeRestrict_surjective a
      exact h1 q
    | add p q hp hq => rw [map_add]; exact Int_P_add hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact Int_P_mul h (Int_P_const (fun s _ => s) fun s x y => by simp [evP, evR])
  | add p q hp hq => exact Int_P_add hp hq
  | mul_X p i hp => exact Int_P_mul hp (Int_P_const (fun _ y => y i) fun s x y => by simp [evP])
end

end
end Sol244419
namespace Sol244419
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Int_clm_eq {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin d → ℝ)
    (h : ∀ l, L (Pi.single l 1) = c l) :
    L = ∑ l, c l • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun l => ?_)
  ext
  simp only [LinearMap.comp_apply, LinearMap.single_apply, ContinuousLinearMap.coe_coe, h l,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Int_uder {d : ℕ} (xh : (Fin d → ℝ) → C) (h : ℝ) (hh : h ≠ 0) (K : ℕ) (a : Rsy C N)
    (ba bp T : Fin d → Rsy C N) (hT : ∀ l, T l = QQ C S * ba l - (K : Rsy C N) * a * (Dy C * bp l) +
      MvPolynomial.C Polynomial.X * a * (Dy C * bp l)) (s : ℝ) (hs : (K : ℝ) + 2 < s)
    (v : Fin d → ℝ) (hv : ContinuousAt xh v) (y : Fin N → ℝ) (p1 a1 : (Fin d → ℝ) →L[ℝ] ℝ)
    (hp1 : HasFDerivAt (fun u => evP s (xh u) y (pp C S)) p1 v)
    (hp2 : ∀ l, h * p1 (Pi.single l 1) = evP s (xh v) y (bp l))
    (ha1 : HasFDerivAt (fun u => evP s (xh u) y a) a1 v)
    (ha2 : ∀ l, h * a1 (Pi.single l 1) = evP s (xh v) y (ba l)) :
    HasFDerivAt (fun v => Psi C S K a s (xh v) y)
      (∑ l, (h⁻¹ * Psi C S (K + 1) (T l) s (xh v) y) •
        (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) v := by
  have hg : ∀ g ∈ S, ContinuousAt (fun v => ev g (xh v).1 y) v := by
    intro g _
    have h1 : Continuous fun x : C => ev g x.1 y := by
      have := Int_evP_contx s y (lft C g)
      simpa only [Int_evP_lft] using this
    exact h1.continuousAt.comp hv
  have hD : HasFDerivAt (fun v => evP s (xh v) y (Dy C)) (0 : (Fin d → ℝ) →L[ℝ] ℝ) v := by
    simp only [Int_evP_Dy]; exact hasFDerivAt_const _ _
  have hc := Int_core S (fun g v => ev g (xh v).1 y) (fun v => evP s (xh v) y (pp C S))
    (fun v => evP s (xh v) y (Dy C)) (fun v => evP s (xh v) y a) p1 0 a1 v
    (fun z => Int_pp S s (xh z) y) hg hp1 hD ha1
    (fun z => by rw [Int_evP_Dy]; exact Int_dd_one y) K (lam C S) s hs
    {v | y ∈ fib S (xh v).1} rfl
  have hF : (fun v => Psi C S K a s (xh v) y) = {v | y ∈ fib S (xh v).1}.indicator fun z =>
      evP s (xh z) y a / (evP s (xh z) y (pp C S) * evP s (xh z) y (Dy C)) ^ K *
        (evP s (xh z) y (pp C S) / evP s (xh z) y (Dy C) ^ lam C S) ^ s := by
    ext z
    by_cases hy : y ∈ fib S (xh z).1
    · have hz : z ∈ {v | y ∈ fib S (xh v).1} := hy
      rw [Set.indicator_of_mem hz]
      unfold Psi
      rw [Set.indicator_of_mem hy, QQ, map_mul]
    · have hz : z ∉ {v | y ∈ fib S (xh v).1} := hy
      rw [Set.indicator_of_notMem hz]
      unfold Psi
      rw [Set.indicator_of_notMem hy]
  rw [hF]
  refine hc.congr_fderiv (Int_clm_eq _ _ fun l => ?_)
  by_cases hy : y ∈ fib S (xh v).1
  swap
  · have hz : v ∉ {v | y ∈ fib S (xh v).1} := hy
    rw [Set.indicator_of_notMem hz]
    unfold Psi
    rw [Set.indicator_of_notMem hy, mul_zero]; rfl
  have hz : v ∈ {v | y ∈ fib S (xh v).1} := hy
  rw [Set.indicator_of_mem hz]
  unfold Psi
  rw [Set.indicator_of_mem hy, eq_inv_mul_iff_mul_eq₀ hh, hT]
  have hX : evP s (xh v) y (MvPolynomial.C Polynomial.X : Rsy C N) = s := by simp [evP, evR]
  simp only [QQ, map_add, map_mul, map_sub, map_natCast, hX, ← hp2, ← ha2,
    add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply]
  ring

end
end Sol244419
namespace Sol244419

theorem Int_dom {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : IsOpen Ω) (F : (Fin d → ℝ) → Y → ℝ) (f : Fin d → (Fin d → ℝ) → Y → ℝ)
    (G : Fin d → (Fin d → ℝ) → ℝ) (φ : Y → ℝ) (hφ : Integrable φ μ) (hφ0 : ∀ y, 0 ≤ φ y)
    (u : Fin d → ℝ) (hu : u ∈ Ω) (hF : ∀ v, AEStronglyMeasurable (F v) μ) (hFi : Integrable (F u) μ)
    (hf : ∀ l, Integrable (f l u) μ) (hfG : ∀ l v y, ‖f l v y‖ ≤ G l v * φ y)
    (hG : ∀ l, ContinuousAt (G l) u)
    (hder : ∀ y, ∀ v ∈ Ω, HasFDerivAt (fun v => F v y)
      (∑ l, f l v y • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) v) :
    ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun v => ∫ y, F v y ∂μ) L u ∧
      ∀ l, L (Pi.single l 1) = ∫ y, f l u y ∂μ := by
  have h1 : ∀ l, Integrable (fun y =>
      f l u y • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) μ := by
    intro l
    exact Integrable.smul_const (hf l) (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)
  have hF'int : Integrable (fun y =>
      ∑ l, f l u y • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) μ :=
    integrable_finsetSum (f := fun l y =>
      f l u y • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) _ fun l _ => h1 l
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := u)
    (s := {v | v ∈ Ω ∧ ∀ l, G l v < G l u + 1}) (F := F)
    (F' := fun v y => ∑ l, f l v y • (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ))
    (bound := fun y => ∑ l, (G l u + 1) * φ y) ?_
    (Filter.Eventually.of_forall hF) hFi hF'int.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y v hv => ?_)
    (integrable_finsetSum _ fun l _ => hφ.const_mul _)
    (Filter.Eventually.of_forall fun y v hv => hder y v hv.1)
  rotate_left
  · refine Filter.inter_mem (hΩ.mem_nhds hu) ?_
    show ∀ᶠ v in nhds u, ∀ l, G l v < G l u + 1
    rw [Filter.eventually_all]
    intro l
    exact (hG l).eventually (gt_mem_nhds (by simp))
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul]
    have hpr : ‖(ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [one_mul]; exact norm_le_pi_norm z l
    refine (mul_le_of_le_one_right (norm_nonneg _) hpr).trans ((hfG l _ y).trans ?_)
    exact mul_le_mul_of_nonneg_right (hv.2 l).le (hφ0 y)
  refine ⟨_, hmain, fun l => ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'int]
  congr 1
  ext y
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
end Sol244419
namespace Sol244419
section
variable {k : ℕ} (C : Set (Fin k → ℝ)) {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem Int_thr_nonneg (K : ℕ) (a : Rsy C N) : 0 ≤ thr K a := Nat.cast_nonneg _

theorem II_deriv {d : ℕ} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (K : ℕ) (a : Rsy C N) :
    ∃ (H : MvPolynomial (Fin k) ℝ) (a' : Fin d → Rsy C N) (s₀ : ℝ),
      (∀ x ∈ C, MvPolynomial.eval x H ≠ 0) ∧
      ∀ s > s₀, ∀ (u : Fin d → ℝ) (hu : u ∈ Ω), ∃ L : (Fin d → ℝ) →L[ℝ] ℝ,
        (∀ J : (Fin d → ℝ) → ℝ, (∀ (u' : Fin d → ℝ) (hu' : u' ∈ Ω),
          J u' = II C S K a s ⟨σ u', hC.maps u' hu'⟩) → HasFDerivAt J L u) ∧
        ∀ l, MvPolynomial.eval (σ u) H * L (Pi.single l 1) =
          II C S (K + 1) (a' l) s ⟨σ u, hC.maps u hu⟩ := by
  classical
  obtain ⟨H, hH0, hH⟩ := hC.alg
  obtain ⟨c0, hc0⟩ := hC.conn.nonempty
  obtain ⟨xh, hxe⟩ : ∃ xh : (Fin d → ℝ) → C, ∀ u (hu : u ∈ Ω), xh u = ⟨σ u, hC.maps u hu⟩ :=
    ⟨fun u => if h : u ∈ Ω then ⟨σ u, hC.maps u h⟩ else ⟨c0, hc0⟩, fun u hu => dif_pos hu⟩
  have hxh : ∀ u ∈ Ω, (xh u).1 = σ u := fun u hu => by rw [hxe u hu]
  have hxc : ∀ u ∈ Ω, ContinuousAt xh u := by
    intro u hu
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine ((hC.an u hu).continuousAt).congr ?_
    filter_upwards [hC.openΩ.mem_nhds hu] with v hv
    exact (hxh v hv).symm
  obtain ⟨bp, hbp⟩ := Int_P_all (N := N) hC hxh hH (pp C S)
  obtain ⟨ba, hba⟩ := Int_P_all (N := N) hC hxh hH a
  obtain ⟨a', ha'⟩ : ∃ a' : Fin d → Rsy C N, ∀ l, a' l = QQ C S * ba l -
      (K : Rsy C N) * a * (Dy C * bp l) + MvPolynomial.C Polynomial.X * a * (Dy C * bp l) :=
    ⟨_, fun l => rfl⟩
  refine ⟨H, a', (K + 2) + thr K a + ∑ l, thr (K + 1) (a' l), hH0, fun s hs u hu => ?_⟩
  have hsum : 0 ≤ ∑ l, thr (K + 1) (a' l) := Finset.sum_nonneg fun l _ => Int_thr_nonneg C _ _
  have hKn : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hs1 : thr K a < s := by linarith
  have hs2 : (K:ℝ) + 2 < s := by linarith [Int_thr_nonneg C K a]
  have hs3 : ∀ l, thr (K + 1) (a' l) < s := by
    intro l
    have := Finset.single_le_sum (f := fun l => thr (K + 1) (a' l))
      (fun l _ => Int_thr_nonneg C _ _) (Finset.mem_univ l)
    linarith [Int_thr_nonneg C K a]
  have hder : ∀ y, ∀ v ∈ Ω, HasFDerivAt (fun v => Psi C S K a s (xh v) y)
      (∑ l, ((MvPolynomial.eval (xh v).1 H)⁻¹ * Psi C S (K + 1) (a' l) s (xh v) y) •
        (ContinuousLinearMap.proj l : (Fin d → ℝ) →L[ℝ] ℝ)) v := by
    intro y v hv
    obtain ⟨p1, hp1, hp2⟩ := hbp s v hv y
    obtain ⟨a1, ha1, ha2⟩ := hba s v hv y
    exact Int_uder C S xh _ (hH0 _ (xh v).2) K a ba bp a' ha' s hs2 v (hxc v hv) y
      p1 a1 hp1 hp2 ha1 ha2
  have hG : ∀ l, Continuous fun x : C => ‖(MvPolynomial.eval x.1 H)⁻¹‖ *
      (Int_B s x (a' l) * Int_B s x (pp C S) ^ (s - ((K + 1 : ℕ) : ℝ))) := by
    intro l
    refine Continuous.mul ?_ ((Int_B_cont _ _).mul ((Int_B_cont _ _).rpow_const fun x => Or.inr ?_))
    · refine Continuous.norm (Continuous.inv₀ ?_ fun x => hH0 _ x.2)
      exact (MvPolynomial.continuous_eval H).comp continuous_subtype_val
    · push_cast; linarith
  obtain ⟨L, hL1, hL2⟩ := Int_dom (μ := (volume : Measure (Fin N → ℝ))) hC.openΩ
    (fun v y => Psi C S K a s (xh v) y)
    (fun l v y => (MvPolynomial.eval (xh v).1 H)⁻¹ * Psi C S (K + 1) (a' l) s (xh v) y)
    (fun l v => ‖(MvPolynomial.eval (xh v).1 H)⁻¹‖ *
      (Int_B s (xh v) (a' l) * Int_B s (xh v) (pp C S) ^ (s - ((K + 1 : ℕ) : ℝ))))
    (fun y => Int_dd y ^ (-((N : ℝ) + 1))) Int_dd_integrable
    (fun y => Real.rpow_nonneg (Int_dd_pos y).le _) u hu
    (fun v => (Int_Psi_meas S K a s (xh v)).aestronglyMeasurable)
    (Psi_integrable C S K a s hs1 (xh u))
    (fun l => (Psi_integrable C S (K + 1) (a' l) s (hs3 l) (xh u)).const_mul _)
    (fun l v y => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Int_bound S (K + 1) (a' l) s (hs3 l) (xh v) y)
        (norm_nonneg _))
    (fun l => (hG l).continuousAt.comp (hxc u hu)) hder
  refine ⟨L, fun J hJ => hL1.congr_of_eventuallyEq ?_, fun l => ?_⟩
  · filter_upwards [hC.openΩ.mem_nhds hu] with v hv
    rw [hJ v hv, II, hxe v hv]
  · have hHv : MvPolynomial.eval (xh u).1 H ≠ 0 := hH0 _ (xh u).2
    rw [hL2, integral_const_mul, ← hxe u hu, ← hxh u hu, mul_inv_cancel_left₀ hHv, II]

end
end Sol244419
namespace Sol244419
open MvPolynomial in
theorem alg_deg_pderiv {R : Type} [CommRing R] {N : ℕ} (j i : Fin N) (p : MvPolynomial (Fin N) R) :
    degreeOf i (pderiv j p) ≤ degreeOf i p := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have h : coeff m (pderiv j p) ≠ 0 := by simpa [mem_support_iff] using hm
  have h2 : coeff (m + Finsupp.single j 1) p ≠ 0 := by
    intro h0
    apply h
    have key : ∀ p : MvPolynomial (Fin N) R, coeff m (pderiv j p) = coeff (m + Finsupp.single j 1) p * ((m j : R) + 1) := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial u a =>
        rw [pderiv_monomial, coeff_monomial, coeff_monomial]
        by_cases hu : u = m + Finsupp.single j 1
        · subst hu
          simp
        · rw [if_neg hu]
          split_ifs with h1
          · by_cases huj : u j = 0
            · simp [huj]
            · exfalso
              apply hu
              rw [← h1]
              ext k
              by_cases hk : k = j
              · subst hk; simp; omega
              · simp [Ne.symm hk]
          · simp
      | add p q hp hq => simp [hp, hq, add_mul]
    rw [key, h0, zero_mul]
  have h3 := monomial_le_degreeOf i (mem_support_iff.2 h2)
  refine le_trans ?_ h3
  simp

/-- twisted derivative -/
noncomputable def algT {R : Type} [CommRing R] {N : ℕ} (Q : MvPolynomial (Fin N) R)
    (E : Fin N → MvPolynomial (Fin N) R) (j : Fin N) (K : ℕ) (b : MvPolynomial (Fin N) R) :
    MvPolynomial (Fin N) R :=
  Q * MvPolynomial.pderiv j b + b * (E j - (K : MvPolynomial (Fin N) R) * MvPolynomial.pderiv j Q)

noncomputable def algW {R : Type} [CommRing R] {N : ℕ} (Q : MvPolynomial (Fin N) R)
    (E : Fin N → MvPolynomial (Fin N) R) (K : ℕ) (a : MvPolynomial (Fin N) R) :
    List (Fin N) → MvPolynomial (Fin N) R
  | [] => a
  | j :: l => algT Q E j (K + l.length) (algW Q E K a l)

noncomputable def algD {R : Type} [CommRing R] {N : ℕ} :
    List (Fin N) → MvPolynomial (Fin N) R → MvPolynomial (Fin N) R
  | [], g => g
  | j :: l, g => algD l (MvPolynomial.pderiv j g)

theorem alg_adj {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : ℕ} (Q : MvPolynomial (Fin N) R) (E : Fin N → MvPolynomial (Fin N) R)
    (I : ℕ → MvPolynomial (Fin N) R →ₗ[R] V)
    (h1 : ∀ K a, I (K + 1) (Q * a) = I K a)
    (h2 : ∀ K j a, I (K + 1) (Q * MvPolynomial.pderiv j a +
      a * (E j - (K : MvPolynomial (Fin N) R) * MvPolynomial.pderiv j Q)) = 0)
    (K : ℕ) (a : MvPolynomial (Fin N) R) (l : List (Fin N)) :
    ∀ g, I (K + l.length) (g * algW Q E K a l) = (-1 : R) ^ l.length • I K (algD l g * a) := by
  induction l with
  | nil => intro g; simp [algW, algD]
  | cons j l ih =>
    intro g
    have h := h2 (K + l.length) j (g * algW Q E K a l)
    have e : Q * MvPolynomial.pderiv j (g * algW Q E K a l) + (g * algW Q E K a l) *
        (E j - ((K + l.length : ℕ) : MvPolynomial (Fin N) R) * MvPolynomial.pderiv j Q) =
        g * algW Q E K a (j :: l) + Q * (MvPolynomial.pderiv j g * algW Q E K a l) := by
      rw [MvPolynomial.pderiv_mul, algW, algT]; ring
    rw [e, map_add, h1, ih] at h
    rw [List.length_cons, ← add_assoc, eq_neg_of_add_eq_zero_left h, algD, pow_succ]
    simp

theorem algD_zero {R : Type} [CommRing R] {N : ℕ} (l : List (Fin N)) :
    algD l (0 : MvPolynomial (Fin N) R) = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [algD, ih]

theorem algD_lt {R : Type} [CommRing R] {N : ℕ} (l : List (Fin N)) :
    ∀ (γ : Fin N →₀ ℕ) (s : R), (∃ j, γ j < l.count j) →
      algD l (MvPolynomial.monomial γ s) = 0 := by
  classical
  induction l with
  | nil => intro γ s ⟨j, hj⟩; simp at hj
  | cons i l ih =>
    intro γ s ⟨j, hj⟩
    rw [algD, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij
      rcases Nat.eq_zero_or_pos (γ i) with h0 | h0
      · simp [h0, algD_zero]
      · apply ih
        refine ⟨i, ?_⟩
        simp at hj ⊢
        omega
    · apply ih
      refine ⟨j, ?_⟩
      rw [List.count_cons_of_ne hij] at hj
      simpa [Finsupp.single_apply, hij] using hj

theorem algD_eq {R : Type} [CommRing R] {N : ℕ} (l : List (Fin N)) :
    ∀ (γ : Fin N →₀ ℕ) (s : R), (∀ j, l.count j = γ j) →
      ∃ m : ℕ, m ≠ 0 ∧ algD l (MvPolynomial.monomial γ s) = MvPolynomial.C (s * m) := by
  classical
  induction l with
  | nil =>
    intro γ s h
    have : γ = 0 := by ext j; simpa using (h j).symm
    subst this
    exact ⟨1, one_ne_zero, by simp [algD]⟩
  | cons i l ih =>
    intro γ s h
    rw [algD, MvPolynomial.pderiv_monomial]
    obtain ⟨m, hm, e⟩ := ih (γ - Finsupp.single i 1) (s * γ i) (by
      intro j
      have := h j
      by_cases hij : i = j
      · subst hij
        simp at this ⊢
        omega
      · rw [List.count_cons_of_ne hij] at this
        simpa [Finsupp.single_apply, hij] using this)
    refine ⟨γ i * m, ?_, ?_⟩
    · apply mul_ne_zero _ hm
      have := h i
      simp at this
      omega
    · rw [e]; push_cast; rw [mul_assoc]

theorem algW_deg {R : Type} [CommRing R] {N : ℕ} (Q : MvPolynomial (Fin N) R)
    (E : Fin N → MvPolynomial (Fin N) R) (δ : ℕ) (hQ : ∀ i, Q.degreeOf i ≤ δ)
    (hE : ∀ j i, (E j).degreeOf i ≤ δ) (K : ℕ) (a : MvPolynomial (Fin N) R) (i : Fin N)
    (l : List (Fin N)) :
    (algW Q E K a l).degreeOf i ≤ a.degreeOf i + l.length * δ := by
  induction l with
  | nil => simp [algW]
  | cons j l ih =>
    rw [algW, algT]
    have hK : ((K + l.length : ℕ) : MvPolynomial (Fin N) R) = MvPolynomial.C ((K + l.length : ℕ) : R) := by simp
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have := alg_deg_pderiv j i (algW Q E K a l)
      have := hQ i
      rw [List.length_cons, add_mul]
      omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have h3 : (E j - ((K + l.length : ℕ) : MvPolynomial (Fin N) R) * MvPolynomial.pderiv j Q).degreeOf i ≤ δ := by
        rw [sub_eq_add_neg]
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hE j i) ?_)
        rw [hK, ← neg_mul, ← map_neg]
        exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((alg_deg_pderiv j i Q).trans (hQ i))
      rw [List.length_cons, add_mul]
      omega

theorem alg_span {R : Type} [CommRing R] [IsDomain R] {N : ℕ} {ι : Type} [Fintype ι] (m : ℕ)
    (e : ι → MvPolynomial (Fin N) R) (he : ∀ i j, (e i).degreeOf j ≤ m)
    (hl : LinearIndependent R e) : Fintype.card ι ≤ (m + 1) ^ N := by
  classical
  let w : Finset (MvPolynomial (Fin N) R) := Finset.univ.image (fun c : Fin N → Fin (m + 1) =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun j => (c j : ℕ))) (1 : R))
  have h1 : Set.range e ≤ Submodule.span R (w : Set (MvPolynomial (Fin N) R)) := by
    rintro _ ⟨i, rfl⟩
    rw [(e i).as_sum]
    refine Submodule.sum_mem _ fun γ hγ => ?_
    have : MvPolynomial.monomial γ ((e i).coeff γ) = (e i).coeff γ • MvPolynomial.monomial γ (1 : R) := by
      simp [MvPolynomial.smul_monomial]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [w, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun j => ⟨γ j, Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf j hγ).trans (he i j))⟩, ?_⟩
    congr 2
    ext j
    rfl
  have h2 := linearIndependent_le_span' e hl (w : Set (MvPolynomial (Fin N) R)) h1
  rw [Cardinal.mk_fintype, Nat.cast_le] at h2
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at h2
  refine h2.trans (Finset.card_image_le.trans ?_)
  simp

theorem alg_raise {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : ℕ} (Q : MvPolynomial (Fin N) R) (I : ℕ → MvPolynomial (Fin N) R →ₗ[R] V)
    (h1 : ∀ K a, I (K + 1) (Q * a) = I K a) (K m : ℕ) (a : MvPolynomial (Fin N) R) :
    I (K + m) (Q ^ m * a) = I K a := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', mul_assoc, h1, ih]

/-- Zeilberger/Bernstein counting: the values of `I` have bounded rank. -/
theorem rank_bound {R V : Type} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup V] [Module R V]
    {N : ℕ} (Q : MvPolynomial (Fin N) R) (E : Fin N → MvPolynomial (Fin N) R)
    (I : ℕ → MvPolynomial (Fin N) R →ₗ[R] V)
    (h1 : ∀ K a, I (K + 1) (Q * a) = I K a)
    (h2 : ∀ K j a, I (K + 1) (Q * MvPolynomial.pderiv j a +
      a * (E j - (K : MvPolynomial (Fin N) R) * MvPolynomial.pderiv j Q)) = 0) :
    ∃ r₀ : ℕ, ∀ (r : ℕ) (v : Fin r → V), (∀ i, ∃ K a, v i = I K a) →
      LinearIndependent R v → r ≤ r₀ := by
  classical
  obtain ⟨δ, hQ, hE⟩ : ∃ δ : ℕ, (∀ i, Q.degreeOf i ≤ δ) ∧ ∀ j i, (E j).degreeOf i ≤ δ := by
    refine ⟨Q.totalDegree + ∑ j, (E j).totalDegree, fun i => ?_, fun j i => ?_⟩
    · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (Nat.le_add_right _ _)
    · refine (MvPolynomial.degreeOf_le_totalDegree _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
      exact Finset.single_le_sum (f := fun j => (E j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨(1 + N * δ) ^ N, fun r v hv hind => ?_⟩
  choose K a ha using hv
  let K0 := ∑ i, K i
  have hK0 : ∀ i, K i ≤ K0 := fun i => Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let b : Fin r → MvPolynomial (Fin N) R := fun i => Q ^ (K0 - K i) * a i
  have hb : ∀ i, v i = I K0 (b i) := by
    intro i
    have := alg_raise Q I h1 (K i) (K0 - K i) (a i)
    rw [Nat.add_sub_cancel' (hK0 i)] at this
    rw [ha, ← this]
  let n := ∑ i, (b i).totalDegree
  have hn : ∀ i j, (b i).degreeOf j ≤ n := fun i j => (MvPolynomial.degreeOf_le_totalDegree _ _).trans
    (Finset.single_le_sum (f := fun j => (b j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let L : (Fin N → Fin (n + 1)) → List (Fin N) := fun c =>
    (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm (fun j => (c j : ℕ)))).toList
  have hLc : ∀ c j, (L c).count j = c j := by
    intro c j
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
    rfl
  have hLs : ∀ c, (L c).length = ∑ j, (c j : ℕ) := by
    intro c
    rw [← Multiset.coe_card, Multiset.coe_toList, Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  have hLn : ∀ c, (L c).length ≤ N * n := by
    intro c
    rw [hLs]
    calc ∑ j, (c j : ℕ) ≤ ∑ j : Fin N, n := Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (c j).2
      _ = N * n := by simp
  let e : Fin r × (Fin N → Fin (n + 1)) → MvPolynomial (Fin N) R := fun z =>
    Q ^ (N * n - (L z.2).length) * algW Q E K0 (b z.1) (L z.2)
  have hdeg : ∀ z j, (e z).degreeOf j ≤ n + N * n * δ := by
    intro z j
    have a1 := algW_deg Q E δ hQ hE K0 (b z.1) j (L z.2)
    have a2 : (Q ^ (N * n - (L z.2).length)).degreeOf j ≤ (N * n - (L z.2).length) * δ :=
      (MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hQ j))
    have a3 : (N * n - (L z.2).length) * δ + (L z.2).length * δ = N * n * δ := by
      rw [← add_mul, Nat.sub_add_cancel (hLn _)]
    have a4 := hn z.1 j
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    omega
  have hval : ∀ z g, I (K0 + N * n) (g * e z) = (-1 : R) ^ (L z.2).length • I K0 (algD (L z.2) g * b z.1) := by
    intro z g
    rw [← alg_adj Q E I h1 h2, ← alg_raise Q I h1 (K0 + (L z.2).length) (N * n - (L z.2).length),
      add_assoc, Nat.add_sub_cancel' (hLn _)]
    congr 1
    simp only [e]; ring
  have hli : LinearIndependent R e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : ∀ s : ℕ, ∀ c : Fin N → Fin (n + 1), (L c).length = s → ∀ i, g (i, c) = 0 := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro c hc
        let γ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (c j : ℕ))
        have hγ : ∀ j, γ j = c j := fun j => rfl
        obtain ⟨m, hm, hD⟩ := algD_eq (R := R) (L c) γ 1 (fun j => hLc c j)
        have h0 : ∑ z, g z • I (K0 + N * n) (MvPolynomial.monomial γ 1 * e z) = 0 := by
          have := congrArg (fun q => I (K0 + N * n) (MvPolynomial.monomial γ 1 * q)) hg
          simpa [Finset.mul_sum, map_sum] using this
        rw [Fintype.sum_prod_type] at h0
        have h3 : ∀ i, ∑ c', g (i, c') • I (K0 + N * n) (MvPolynomial.monomial γ 1 * e (i, c')) =
            (g (i, c) * (-1) ^ s * m) • v i := by
          intro i
          rw [Finset.sum_eq_single c]
          · rw [hval]
            simp only
            rw [hD, hc, hb, one_mul, MvPolynomial.C_mul', map_smul, smul_smul, smul_smul, mul_assoc]
          · intro c' _ hne
            rcases lt_or_ge (L c').length s with hlt | hge
            · rw [ih _ hlt c' rfl i, zero_smul]
            · rw [hval]
              simp only
              rw [algD_lt, zero_mul, map_zero, smul_zero, smul_zero]
              by_contra hcon
              push Not at hcon
              apply hne
              have hle : ∀ j ∈ Finset.univ, (c' j : ℕ) ≤ c j := fun j _ => by
                have := hcon j
                rwa [hLc, hγ] at this
              have hsum : ∑ j, (c' j : ℕ) = ∑ j, (c j : ℕ) := by
                apply le_antisymm (Finset.sum_le_sum hle)
                rw [← hLs, ← hLs, hc]; exact hge
              have := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
              funext j
              exact Fin.ext (this j (Finset.mem_univ j))
          · intro h; exact absurd (Finset.mem_univ c) h
        simp only [h3] at h0
        intro i
        have := Fintype.linearIndependent_iff.1 hind _ h0 i
        have hm' : (m : R) ≠ 0 := Nat.cast_ne_zero.2 hm
        have h1' : ((-1 : R)) ^ s ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
        rcases mul_eq_zero.1 this with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h h1'
        · exact absurd h hm'
    rintro ⟨i, c⟩
    exact key _ c rfl i
  have hcard := alg_span _ e hdeg hli
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  have hfin : (n + N * n * δ + 1) ^ N ≤ (1 + N * δ) ^ N * (n + 1) ^ N := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    nlinarith [Nat.zero_le (N * δ)]
  exact Nat.le_of_mul_le_mul_right (hcard.trans hfin) (by positivity)

theorem max_family {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
    (T : Set V) (r₀ : ℕ) (hr : ∀ (r : ℕ) (v : Fin r → V), (∀ i, v i ∈ T) →
      LinearIndependent R v → r ≤ r₀) :
    ∃ (r : ℕ) (v : Fin r → V), (∀ i, v i ∈ T) ∧ LinearIndependent R v ∧
      ∀ v' : Fin r → V, (∀ i, v' i ∈ T) → LinearIndependent R v' → ∀ t ∈ T,
        ∃ b : R, b ≠ 0 ∧ ∃ c : Fin r → R, b • t = ∑ i, c i • v' i := by
  classical
  let S : ℕ → Prop := fun r => ∃ v : Fin r → V, (∀ i, v i ∈ T) ∧ LinearIndependent R v
  have h0 : S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  have hS : S (Nat.findGreatest S r₀) := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨v, hv, hl⟩ := hS
  refine ⟨Nat.findGreatest S r₀, v, hv, hl, fun v' hv' hl' t ht => ?_⟩
  have hn : ¬ LinearIndependent R (Fin.cons t v' : Fin (Nat.findGreatest S r₀ + 1) → V) := by
    intro h
    have hm : ∀ i, (Fin.cons t v' : Fin (Nat.findGreatest S r₀ + 1) → V) i ∈ T := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ht
      · simpa using hv' i
    have h1 := Nat.le_findGreatest (P := S) (hr _ _ hm h) ⟨_, hm, h⟩
    omega
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨g, hg, i, hi⟩ := hn
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  refine ⟨g 0, ?_, fun i => - g i.succ, ?_⟩
  · intro h00
    rw [h00, zero_smul, zero_add] at hg
    have h2 := Fintype.linearIndependent_iff.1 hl' _ hg
    apply hi
    refine Fin.cases h00 (fun i => ?_) i
    exact h2 i
  · rw [eq_neg_of_add_eq_zero_left hg]
    simp
end Sol244419
namespace Sol244419
theorem ode_lift {K Z H : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (L : K → Z →L[ℝ] Z) (hL : Continuous L)
    (hL1 : ∀ θ z, ‖L θ z‖ ≤ ‖z‖) (f : Z → H) (z₀ : Z) (hf : AnalyticAt ℝ f z₀) :
    ∃ g : Z → C(K, H), AnalyticAt ℝ g 0 ∧ ∀ᶠ z in nhds (0 : Z), ∀ θ, g z θ = f (z₀ + L θ z) := by
  classical
  obtain ⟨p, r, hp⟩ := hf
  let m : ∀ n, MultilinearMap ℝ (fun _ : Fin n => Z) C(K, H) := fun n =>
    { toFun := fun v => ⟨fun θ => p n (fun i => L θ (v i)), (p n).cont.comp
        (continuous_pi fun i => hL.clm_apply continuous_const)⟩
      map_update_add' := by
        intro _ v i x y
        ext θ
        have : ∀ x, (fun j => L θ (Function.update v i x j)) = Function.update (fun j => L θ (v j)) i (L θ x) := by
          intro x; funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [this, this, this, map_add, (p n).map_update_add]
      map_update_smul' := by
        intro _ v i c x
        ext θ
        have : ∀ x, (fun j => L θ (Function.update v i x j)) = Function.update (fun j => L θ (v j)) i (L θ x) := by
          intro x; funext j
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
        rw [this, this, map_smul, (p n).map_update_smul] }
  have hm : ∀ n v, ‖m n v‖ ≤ ‖p n‖ * ∏ i, ‖v i‖ := by
    intro n v
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro θ
    refine ((p n).le_opNorm _).trans ?_
    gcongr
    exact hL1 _ _
  let q : FormalMultilinearSeries ℝ Z C(K, H) := fun n => (m n).mkContinuous ‖p n‖ (hm n)
  have hq : ∀ n, ‖q n‖ ≤ ‖p n‖ := fun n => MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  have hrad : r ≤ q.radius := by
    refine hp.r_le.trans ?_
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hs
    exact q.le_radius_of_bound C fun n => (mul_le_mul_of_nonneg_right (hq n) (by positivity)).trans (hC n)
  have hq0 : 0 < q.radius := lt_of_lt_of_le hp.r_pos hrad
  have hs := q.hasFPowerSeriesOnBall hq0
  refine ⟨q.sum, hs.analyticAt, ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : Z) hp.r_pos] with z hz θ
  have h1 := q.hasSum (Metric.eball_subset_eball hrad hz)
  have h2 := h1.mapL (ContinuousMap.evalCLM ℝ θ)
  have hz' : L θ z ∈ Metric.eball (0 : Z) r := by
    rw [mem_eball_zero_iff] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hL1 θ z)
  have h3 := hp.hasSum hz'
  exact h2.unique h3

theorem ode_clm {Z B₁ B₂ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (f : Z → B₁ →L[ℝ] B₂) (g : Z → B₁) (z : Z) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun x => f x (g x)) z :=
  AnalyticAt.comp (g := fun x : (B₁ →L[ℝ] B₂) × B₁ => x.1 x.2) (f := fun x => (f x, g x))
    ((ContinuousLinearMap.id ℝ (B₁ →L[ℝ] B₂)).analyticAt_bilinear _) (hf.prod hg)

theorem ode_lin {Z B₁ B₂ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (l : B₁ →L[ℝ] B₂) (g : Z → B₁) (z : Z) (hg : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun x => l (g x)) z :=
  AnalyticAt.comp (g := l) (f := g) (l.analyticAt _) hg

theorem ode_bil {Z B₁ B₂ B₃ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    [NormedAddCommGroup B₃] [NormedSpace ℝ B₃] (β : B₁ →L[ℝ] B₂ →L[ℝ] B₃)
    (f : Z → B₁) (g : Z → B₂) (z : Z) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun x => β (f x) (g x)) z :=
  ode_clm _ _ _ (ode_lin β f z hf) hg

theorem ode_unit {Z R : Type} [TopologicalSpace Z] [NormedRing R] [CompleteSpace R] (T : Z → R) (z : Z)
    (hT : ContinuousAt T z) (h0 : T z = 0) : ∀ᶠ x in nhds z, IsUnit (1 - T x) := by
  have h1 : ContinuousAt (fun z => 1 - T z) z := continuousAt_const.sub hT
  have h3 : IsUnit (1 - T z) := by rw [h0, sub_zero]; exact isUnit_one
  exact h1.eventually (Units.isOpen.mem_nhds h3)

/-- pointwise bilinear map -/
noncomputable def odeBil {K G₁ G₂ G₃ : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] (β : G₁ →L[ℝ] G₂ →L[ℝ] G₃) :
    C(K, G₁) →L[ℝ] C(K, G₂) →L[ℝ] C(K, G₃) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun (a : C(K, G₁)) (b : C(K, G₂)) => (⟨fun θ => β (a θ) (b θ),
      (β.continuous.comp a.continuous).clm_apply b.continuous⟩ : C(K, G₃)))
    (by intro a b c; ext θ; simp) (by intro a b c; ext θ; simp)
    (by intro a b c; ext θ; simp) (by intro a b c; ext θ; simp)) ‖β‖ (by
      intro a b
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro θ
      refine (β.le_opNorm₂ _ _).trans ?_
      gcongr
      · exact a.norm_coe_le_norm θ
      · exact b.norm_coe_le_norm θ)

theorem odeBil_apply {K G₁ G₂ G₃ : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    [NormedAddCommGroup G₃] [NormedSpace ℝ G₃] (β : G₁ →L[ℝ] G₂ →L[ℝ] G₃) (a : C(K, G₁)) (b : C(K, G₂)) (θ : K) :
    odeBil β a b θ = β (a θ) (b θ) := rfl

noncomputable def odeConst (K G : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : G →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous { toFun := fun x => ContinuousMap.const K x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 (by
    intro x
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro θ
    rw [one_mul]
    exact le_rfl)

theorem odeConst_apply (K G : Type) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (x : G) (θ : K) : odeConst K G x θ = x := rfl

theorem ode_ext_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : C(Set.Icc (0:ℝ) 1, F)) :
    Continuous (fun x : ℝ => φ (Set.projIcc 0 1 zero_le_one x)) :=
  φ.continuous.comp continuous_projIcc

noncomputable def odeJ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(Set.Icc (0:ℝ) 1, F) →L[ℝ] C(Set.Icc (0:ℝ) 1, F) :=
  LinearMap.mkContinuous
    { toFun := fun φ => ⟨fun τ => ∫ x in (0:ℝ)..τ, φ (Set.projIcc 0 1 zero_le_one x),
        (intervalIntegral.continuous_primitive (fun a b => (ode_ext_cont φ).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := by
        intro a b; ext τ
        exact intervalIntegral.integral_add ((ode_ext_cont a).intervalIntegrable _ _) ((ode_ext_cont b).intervalIntegrable _ _)
      map_smul' := by
        intro c a; ext τ
        exact intervalIntegral.integral_smul c _ } 1 (by
    intro φ
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro τ
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖φ‖) fun x _ => φ.norm_coe_le_norm _).trans ?_
    have h1 := τ.2.1
    have h2 := τ.2.2
    rw [sub_zero, abs_of_nonneg h1, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) h2)

theorem odeJ_apply (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : C(Set.Icc (0:ℝ) 1, F)) (τ) :
    odeJ F φ τ = ∫ x in (0:ℝ)..τ, φ (Set.projIcc 0 1 zero_le_one x) := rfl

theorem ode_core {P E F D M : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [CompleteSpace F] [CompleteSpace D] (β₁ : D →L[ℝ] E →L[ℝ] M) (β₂ : M →L[ℝ] F →L[ℝ] F)
    (G : P → E → F) (A : P × E → D) (p₀ : P) (u₀ : E)
    (hA : AnalyticAt ℝ A (p₀, u₀))
    (hG : ∀ᶠ z in nhds (p₀, u₀), ∃ l : E →L[ℝ] F, (∀ v, l v = β₂ (β₁ (A z) v) (G z.1 z.2)) ∧
      HasFDerivAt (G z.1) l z.2)
    (h0 : AnalyticAt ℝ (fun p => G p u₀) p₀) :
    AnalyticAt ℝ (fun z : P × E => G z.1 z.2) (p₀, u₀) := by
  let L : Set.Icc (0:ℝ) 1 → (P × E) →L[ℝ] (P × E) := fun θ =>
    (ContinuousLinearMap.inl ℝ P E).comp (ContinuousLinearMap.fst ℝ P E) +
      (θ : ℝ) • (ContinuousLinearMap.inr ℝ P E).comp (ContinuousLinearMap.snd ℝ P E)
  have hLv : ∀ θ z, L θ z = (z.1, (θ : ℝ) • z.2) := by intro θ z; simp [L]
  have hLc : Continuous L := by
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hL1 : ∀ θ z, ‖L θ z‖ ≤ ‖z‖ := by
    intro θ z
    rw [hLv, Prod.norm_def, Prod.norm_def]
    refine max_le_max le_rfl ?_
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg θ.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) θ.2.2
  obtain ⟨g, hg, hgv⟩ := ode_lift L hLc hL1 A (p₀, u₀) hA
  let T : P × E → C(Set.Icc (0:ℝ) 1, F) →L[ℝ] C(Set.Icc (0:ℝ) 1, F) := fun z =>
    ContinuousLinearMap.compL ℝ _ _ _ (odeJ F) (odeBil β₂
      (odeBil β₁ (g z) (odeConst _ E z.2)))
  have hT : AnalyticAt ℝ T 0 := by
    have a1 : AnalyticAt ℝ (fun z : P × E => odeConst (Set.Icc (0:ℝ) 1) E z.2) 0 :=
      ode_lin (odeConst (Set.Icc (0:ℝ) 1) E) _ _ analyticAt_snd
    have a3 := ode_bil (odeBil β₁) _ _ _ hg a1
    have a4 := ode_lin (B₁ := C(Set.Icc (0:ℝ) 1, M)) (B₂ := C(Set.Icc (0:ℝ) 1, F) →L[ℝ] C(Set.Icc (0:ℝ) 1, F))
      (odeBil β₂) _ _ a3
    exact ode_lin (B₁ := C(Set.Icc (0:ℝ) 1, F) →L[ℝ] C(Set.Icc (0:ℝ) 1, F))
      (B₂ := C(Set.Icc (0:ℝ) 1, F) →L[ℝ] C(Set.Icc (0:ℝ) 1, F))
      (ContinuousLinearMap.compL ℝ C(Set.Icc (0:ℝ) 1, F) C(Set.Icc (0:ℝ) 1, F) C(Set.Icc (0:ℝ) 1, F) (odeJ F)) _ _ a4
  have hT0 : T 0 = 0 := by
    have b1 : odeConst (Set.Icc (0:ℝ) 1) E (0 : P × E).2 = 0 := (odeConst (Set.Icc (0:ℝ) 1) E).map_zero
    have b2 := (odeBil β₁ (g 0)).map_zero
    have b3 := (odeBil (K := Set.Icc (0:ℝ) 1) β₂).map_zero
    have b4 := (ContinuousLinearMap.compL ℝ C(Set.Icc (0:ℝ) 1, F) _ _ (odeJ F)).map_zero
    simp only [T]
    rw [b1, b2, b3, b4]
  let c : P × E → C(Set.Icc (0:ℝ) 1, F) := fun z => odeConst _ F (G (p₀ + z.1) u₀)
  have hc : AnalyticAt ℝ c 0 := by
    refine ode_lin (odeConst (Set.Icc (0:ℝ) 1) F) _ _ ?_
    refine AnalyticAt.comp_of_eq (g := fun p => G p u₀) (f := fun z : P × E => p₀ + z.1) h0
      (analyticAt_const.add analyticAt_fst) (by simp)
  let one : Set.Icc (0:ℝ) 1 := ⟨1, by simp⟩
  let ev : C(Set.Icc (0:ℝ) 1, F) →L[ℝ] F := ContinuousMap.evalCLM ℝ one
  let S : P × E → F := fun z => ev (Ring.inverse (1 - T z) (c z))
  have hS : AnalyticAt ℝ S 0 := by
    refine ode_lin ev _ _ (ode_clm _ _ _ ?_ hc)
    exact AnalyticAt.comp_of_eq (analyticAt_inverse_one_sub ℝ _) hT hT0
  have hunit : ∀ᶠ z in nhds (0 : P × E), IsUnit (1 - T z) := ode_unit T 0 hT.continuousAt hT0
  have main : ∀ᶠ z in nhds (0 : P × E), S z = G (p₀ + z.1) (u₀ + z.2) := by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hG
    filter_upwards [hunit, hgv, Metric.ball_mem_nhds (0 : P × E) hε] with z hu hgz hz
    have hd : ∀ θ : Set.Icc (0:ℝ) 1, HasDerivAt (fun x : ℝ => G (p₀ + z.1) (u₀ + x • z.2))
        (β₂ (β₁ (g z θ) z.2) (G (p₀ + z.1) (u₀ + (θ:ℝ) • z.2))) θ := by
      intro θ
      obtain ⟨l, hl, h1⟩ := hb ((p₀, u₀) + L θ z) (by
        rw [mem_ball_iff_norm, add_sub_cancel_left]
        exact (hL1 θ z).trans_lt (by simpa using hz))
      rw [hgz θ]
      have h2 : HasDerivAt (fun x : ℝ => u₀ + x • z.2) z.2 (θ:ℝ) := by
        simpa using ((hasDerivAt_id (θ:ℝ)).smul_const z.2).const_add u₀
      rw [hLv] at h1 hl ⊢
      have := HasFDerivAt.comp_hasDerivAt (θ:ℝ) h1 h2
      have hl' := hl z.2
      simp only [Prod.mk_add_mk] at hl' this ⊢
      rw [← hl']
      exact this
    let ψ : C(Set.Icc (0:ℝ) 1, F) := ⟨fun θ => G (p₀ + z.1) (u₀ + (θ:ℝ) • z.2), by
      rw [continuous_iff_continuousAt]
      intro θ
      exact ContinuousAt.comp (g := fun x : ℝ => G (p₀ + z.1) (u₀ + x • z.2)) (hd θ).continuousAt
        continuous_subtype_val.continuousAt⟩
    have heq : (1 - T z) ψ = c z := by
      ext τ
      have h3 : T z ψ τ = ψ τ - c z τ := by
        change odeJ F _ τ = _
        rw [odeJ_apply]
        have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (τ:ℝ))
          (f := fun x : ℝ => G (p₀ + z.1) (u₀ + x • z.2))
          (f' := fun x : ℝ => (odeBil β₂
            (odeBil β₁ (g z) (odeConst _ E z.2)) ψ)
              (Set.projIcc 0 1 zero_le_one x)) (by
            intro x hx
            rw [Set.uIcc_of_le τ.2.1] at hx
            have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans τ.2.2⟩
            rw [Set.projIcc_of_mem zero_le_one hx']
            exact hd ⟨x, hx'⟩) ((ode_ext_cont _).intervalIntegrable _ _)
        refine h4.trans ?_
        simp [ψ, c, odeConst_apply]
      simp [h3]
    have hinv : Ring.inverse (1 - T z) (c z) = ψ := by
      rw [← heq, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu]
      rfl
    change (Ring.inverse (1 - T z) (c z)) one = _
    rw [hinv]
    simp [ψ, one]
  have hfin : AnalyticAt ℝ (fun z : P × E => S (z - (p₀, u₀))) (p₀, u₀) :=
    AnalyticAt.comp_of_eq (g := S) (f := fun z : P × E => z - (p₀, u₀)) hS (analyticAt_id.sub analyticAt_const) (by simp)
  refine hfin.congr ?_
  have ht : Filter.Tendsto (fun z : P × E => z - (p₀, u₀)) (nhds (p₀, u₀)) (nhds 0) := by
    have : ContinuousAt (fun z : P × E => z - (p₀, u₀)) (p₀, u₀) := by fun_prop
    simpa [ContinuousAt] using this
  filter_upwards [ht.eventually main] with z hz
  simpa using hz

/-- Linear total differential equation with analytic coefficients and analytic parameter. -/
theorem ode_analytic {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (G : P → E → F) (A : P × E → E →L[ℝ] F →L[ℝ] F) (p₀ : P) (u₀ : E)
    (hA : AnalyticAt ℝ A (p₀, u₀))
    (hG : ∀ᶠ z in nhds (p₀, u₀), HasFDerivAt (G z.1) ((A z).flip (G z.1 z.2)) z.2)
    (h0 : AnalyticAt ℝ (fun p => G p u₀) p₀) :
    AnalyticAt ℝ (fun z : P × E => G z.1 z.2) (p₀, u₀) := by
  refine ode_core (D := E →L[ℝ] F →L[ℝ] F) (M := F →L[ℝ] F) (ContinuousLinearMap.id ℝ (E →L[ℝ] F →L[ℝ] F))
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) G A p₀ u₀ hA ?_ h0
  filter_upwards [hG] with z hz
  exact ⟨_, fun v => rfl, hz⟩

theorem ode_lim_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u₀ : E) (φ : E → ℝ) (ρ : ℕ) :
    ∀ (W : ℝ × E → ℝ), AnalyticAt ℝ W (0, u₀) →
    (∀ᶠ u in nhds u₀, ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = φ u ∧
      ∀ᶠ s in nhds (0:ℝ), W (s, u) = s ^ ρ * g s) → AnalyticAt ℝ φ u₀ := by
  induction ρ with
  | zero =>
    intro W hW h
    have h1 : AnalyticAt ℝ (fun u : E => W (0, u)) u₀ :=
      AnalyticAt.comp (g := W) (f := fun u : E => ((0:ℝ), u)) hW (analyticAt_const.prod analyticAt_id)
    refine h1.congr ?_
    filter_upwards [h] with u hu
    obtain ⟨g, _, hg0, hg⟩ := hu
    have := hg.self_of_nhds
    simpa [hg0] using this
  | succ ρ ih =>
    intro W hW h
    have hW' : AnalyticAt ℝ (fun z : ℝ × E => ((ρ:ℝ) + 1)⁻¹ * fderiv ℝ W z (1, 0)) (0, u₀) :=
      analyticAt_const.mul (AnalyticAt.comp (g := fun l : (ℝ × E) →L[ℝ] ℝ => l (1, 0)) (f := fderiv ℝ W)
        ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ), (0:E))).analyticAt _) hW.fderiv)
    refine ih _ hW' ?_
    have h2 : ∀ᶠ u in nhds u₀, AnalyticAt ℝ W (0, u) := by
      have hc : Filter.Tendsto (fun u : E => ((0:ℝ), u)) (nhds u₀) (nhds (0, u₀)) :=
        (Continuous.prodMk continuous_const continuous_id).tendsto u₀
      exact hc.eventually hW.eventually_analyticAt
    filter_upwards [h, h2] with u hu hWu
    obtain ⟨g, hga, hg0, hg⟩ := hu
    refine ⟨fun s => g s + ((ρ:ℝ) + 1)⁻¹ * s * deriv g s, ?_, by simp [hg0], ?_⟩
    · exact hga.add ((analyticAt_const.mul analyticAt_id).mul hga.deriv)
    · have hc : Filter.Tendsto (fun s : ℝ => (s, u)) (nhds 0) (nhds (0, u)) :=
        (Continuous.prodMk continuous_id continuous_const).tendsto 0
      filter_upwards [hg.eventually_nhds, hc.eventually hWu.eventually_analyticAt,
        hga.eventually_analyticAt] with s h3 h4 h5
      have d1 : HasDerivAt (fun s : ℝ => W (s, u)) (fderiv ℝ W (s, u) (1, 0)) s := by
        have e : HasDerivAt (fun s : ℝ => (s, u)) ((1:ℝ), (0:E)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
        exact h4.differentiableAt.hasFDerivAt.comp_hasDerivAt s e
      have d2 : HasDerivAt (fun s : ℝ => s ^ (ρ + 1) * g s)
          (((ρ + 1 : ℕ) : ℝ) * s ^ ρ * g s + s ^ (ρ + 1) * deriv g s) s := by
        have := (hasDerivAt_pow (ρ + 1) s).mul h5.differentiableAt.hasDerivAt
        simpa [Pi.mul_def] using this
      have d3 := d1.unique (d2.congr_of_eventuallyEq h3)
      rw [d3]
      have : (ρ:ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

theorem limit_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ × E → ℝ) (u₀ : E)
    (hW : AnalyticAt ℝ W (0, u₀)) (ρ : ℕ) (Φ : ℝ → E → ℝ) (φ : E → ℝ)
    (h : ∀ᶠ u in nhds u₀, ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), s ^ ρ * Φ s u = W (s, u))
    (hlim : ∀ᶠ u in nhds u₀, Filter.Tendsto (fun s => Φ s u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ u))) :
    AnalyticAt ℝ φ u₀ := by
  refine ode_lim_aux u₀ φ ρ W hW ?_
  have h2 : ∀ᶠ u in nhds u₀, AnalyticAt ℝ W (0, u) := by
    have hc : Filter.Tendsto (fun u : E => ((0:ℝ), u)) (nhds u₀) (nhds (0, u₀)) :=
      (Continuous.prodMk continuous_const continuous_id).tendsto u₀
    exact hc.eventually hW.eventually_analyticAt
  filter_upwards [h, hlim, h2] with u hu hl hWu
  have hw : AnalyticAt ℝ (fun s : ℝ => W (s, u)) 0 :=
    AnalyticAt.comp (g := W) (f := fun s : ℝ => (s, u)) hWu (analyticAt_id.prod analyticAt_const)
  have hle : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0 := nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < s := self_mem_nhdsWithin
  have key : ∀ n ≤ ρ, ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ s in nhds (0:ℝ), W (s, u) = s ^ n * g s := by
    intro n
    induction n with
    | zero => intro _; exact ⟨_, hw, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨g, hg, hgs⟩ := ih (by omega)
      have e1 : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ^ (ρ - n) * Φ s u = g s := by
        filter_upwards [hu, hle hgs, hpos] with s a1 a2 a3
        have a4 : s ^ n ≠ 0 := (pow_pos a3 n).ne'
        apply mul_left_cancel₀ a4
        rw [← a2, ← a1, ← mul_assoc, ← pow_add]
        congr 2; omega
      have t1 : Filter.Tendsto (fun s : ℝ => s ^ (ρ - n) * Φ s u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * φ u)) := by
        refine Filter.Tendsto.mul ?_ hl
        have : Filter.Tendsto (fun s : ℝ => s ^ (ρ - n)) (nhds 0) (nhds (0 ^ (ρ - n))) :=
          (continuous_pow _).tendsto 0
        rw [zero_pow (by omega)] at this
        exact this.mono_left hle
      have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
        hg.continuousAt.tendsto.mono_left hle
      have g0 : g 0 = 0 := by
        rw [zero_mul] at t1
        exact tendsto_nhds_unique t2 (t1.congr' e1)
      have : (1 : ℕ∞) ≤ analyticOrderAt g 0 := by
        rw [Order.one_le_iff_ne_zero]
        intro hz
        exact (hg.analyticOrderAt_eq_zero.1 hz) g0
      obtain ⟨k, hk, hks⟩ := (natCast_le_analyticOrderAt hg (n := 1)).1 (by simpa using this)
      refine ⟨k, hk, ?_⟩
      filter_upwards [hgs, hks] with s b1 b2
      rw [b1, b2]; simp [pow_succ, mul_assoc]
  obtain ⟨g, hg, hgs⟩ := key ρ le_rfl
  refine ⟨g, hg, ?_, hgs⟩
  have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg.continuousAt.tendsto.mono_left hle
  refine tendsto_nhds_unique t2 (hl.congr' ?_)
  filter_upwards [hu, hle hgs, hpos] with s a1 a2 a3
  exact mul_left_cancel₀ (pow_pos a3 ρ).ne' (a1.trans a2)
end Sol244419
namespace Sol244419
open Set Filter Topology

section gv
variable {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ}

theorem gv_domain (hC : IsCell C d ι Ω σ) : IsDomain (PF C) := by
  obtain ⟨x₀, hx₀⟩ := hC.conn.nonempty
  have : Nontrivial (PF C) := ⟨0, 1, fun h => by
    have := congrArg (evPF ⟨x₀, hx₀⟩) h
    simp at this⟩
  have : NoZeroDivisors (PF C) := ⟨by
    rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ h
    have h' : ∀ x ∈ C, MvPolynomial.eval x (p * q) = 0 := fun x hx => by
      have h2 : MvPolynomial.eval x p * MvPolynomial.eval x q = 0 := congrFun (congrArg Subtype.val h) ⟨x, hx⟩
      rw [map_mul]; exact h2
    rcases cell_irred hC p q h' with h | h
    · left; apply Subtype.ext; funext x; exact h x.1 x.2
    · right; apply Subtype.ext; funext x; exact h x.1 x.2⟩
  exact NoZeroDivisors.to_isDomain _

theorem gv_charZero (hC : IsCell C d ι Ω σ) : CharZero (PF C) := by
  obtain ⟨x₀, hx₀⟩ := hC.conn.nonempty
  refine ⟨fun m n h => ?_⟩
  have := congrArg (evPF ⟨x₀, hx₀⟩) h
  simpa using this

theorem gv_lift (e : PF C) : ∃ q : MvPolynomial (Fin k) ℝ, ∀ x : C, evPF x e = MvPolynomial.eval x.1 q := by
  obtain ⟨_, q, rfl⟩ := e
  exact ⟨q, fun x => rfl⟩

theorem gv_an (hC : IsCell C d ι Ω σ) (c : Rs C) : ∃ f : ℝ × (Fin d → ℝ) → ℝ,
    (∀ z, z.2 ∈ Ω → AnalyticAt ℝ f z) ∧
    ∀ (s : ℝ) (u : Fin d → ℝ) (hu : u ∈ Ω), f (s, u) = evR s ⟨σ u, hC.maps u hu⟩ c := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf, hf'⟩ := hp
    obtain ⟨g, hg, hg'⟩ := hq
    exact ⟨fun z => f z + g z, fun z hz => (hf z hz).add (hg z hz), fun s u hu => by
      rw [map_add]; dsimp only; rw [hf' s u hu, hg' s u hu]⟩
  | monomial n e =>
    obtain ⟨q, hq⟩ := gv_lift e
    refine ⟨fun z => MvPolynomial.eval (σ z.2) q * z.1 ^ n, fun z hz => ?_, fun s u hu => ?_⟩
    · refine AnalyticAt.mul ?_ (analyticAt_fst.pow n)
      have h1 : ∀ i, AnalyticAt ℝ (fun z : ℝ × (Fin d → ℝ) => σ z.2 i) z := fun i =>
        AnalyticAt.fun_comp (g := fun u => σ u i) (f := fun z : ℝ × (Fin d → ℝ) => z.2)
          ((analyticAt_pi_iff.1 (hC.an _ hz)) i) analyticAt_snd
      have := AnalyticAt.aeval_mvPolynomial h1 q
      simpa [MvPolynomial.coe_aeval_eq_eval] using this
    · simp [evR, Polynomial.eval₂_monomial, hq]

theorem gv_ext {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticOnNhd ℝ f (Ioi t))
    (h : ∀ᶠ s in atTop, f s = 0) : ∀ s > t, f s = 0 := by
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp h
  have hz : max s₁ t + 1 ∈ Ioi t := by
    have := le_max_right s₁ t; simp only [mem_Ioi]; linarith
  have h2 : f =ᶠ[𝓝 (max s₁ t + 1)] 0 := by
    have : Ioi s₁ ∈ 𝓝 (max s₁ t + 1) := Ioi_mem_nhds (by have := le_max_left s₁ t; linarith)
    filter_upwards [this] with s hs
    exact hs₁ s (le_of_lt hs)
  intro s hs
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hz h2 hs

/-- Evaluation in germs at infinity. -/
noncomputable def gvV (C : Set (Fin k → ℝ)) : Rs C →+* (C → Germ (atTop : Filter ℝ) ℝ) :=
  RingHom.pi fun x => (Germ.coeRingHom atTop).comp (RingHom.pi fun s => evR s x)

theorem gvV_apply (c : Rs C) (x : C) :
    gvV C c x = ((fun s => evR s x c : ℝ → ℝ) : Germ atTop ℝ) := rfl

theorem gv_evR_shift (c : Rs C) (t s : ℝ) (x : C) (m : ℕ) (e : ℝ) (he : e = 1 ∨ e = -1) :
    evR s x (c.comp (Polynomial.X + Polynomial.C ((if e = 1 then 1 else -1) * (m : PF C)))) =
      evR (s + e * m) x c := by
  simp only [evR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp]
  congr 1
  rcases he with rfl | rfl
  · simp
  · have : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [this]
end gv

section gv2
variable {k : ℕ} {C : Set (Fin k → ℝ)} {N : ℕ}
  (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))

theorem gv_II_add (K : ℕ) (a b : Rsy C N) (s : ℝ) (ha : thr K a < s) (hb : thr K b < s) (x : C) :
    II C S K (a + b) s x = II C S K a s x + II C S K b s x := by
  unfold II
  rw [← integral_add (Psi_integrable C S K a s ha x) (Psi_integrable C S K b s hb x)]
  congr 1; funext y
  unfold Psi
  by_cases hy : y ∈ fib S x.1
  · simp only [indicator_of_mem hy, map_add]; ring
  · simp only [indicator_of_notMem hy, add_zero]

theorem gv_II_smul (K : ℕ) (c : Rs C) (a : Rsy C N) (s : ℝ) (x : C) :
    II C S K (c • a) s x = evR s x c * II C S K a s x := by
  unfold II
  rw [← integral_const_mul]
  congr 1; funext y
  unfold Psi
  by_cases hy : y ∈ fib S x.1
  · simp only [indicator_of_mem hy, MvPolynomial.smul_eq_C_mul, map_mul]
    have : evP s x y (MvPolynomial.C c) = evR s x c := by simp [evP]
    rw [this]; ring
  · simp only [indicator_of_notMem hy, mul_zero]

/-- Relation between integrals from the rank bound; `shift` version included. -/
theorem gv_relations {d : ℕ} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) :
    ∃ (r K₀ : ℕ) (a : Fin r → Rsy C N), ∀ (M K : ℕ) (t : Rsy C N),
      ∃ (b : Rs C) (c : Fin r → Rs C), b ≠ 0 ∧ ∀ x : C, ∀ᶠ s in atTop,
        evR s x b * II C S K t s x = ∑ i, evR s x (c i) * II C S K₀ (a i) (s + M) x := by
  classical
  have := gv_domain hC
  have := gv_charZero hC
  letI : Module (Rs C) (C → Germ (atTop : Filter ℝ) ℝ) := Module.compHom _ (gvV C)
  have hsmul : ∀ (c : Rs C) (f : C → Germ (atTop : Filter ℝ) ℝ), c • f = gvV C c * f :=
    fun _ _ => rfl
  let I : ℕ → Rsy C N →ₗ[Rs C] (C → Germ (atTop : Filter ℝ) ℝ) := fun K =>
    { toFun := fun a x => ((fun s => II C S K a s x : ℝ → ℝ) : Germ atTop ℝ)
      map_add' := by
        intro a b; funext x
        show _ = (Germ.ofFun (fun s => II C S K a s x + II C S K b s x) : Germ (atTop : Filter ℝ) ℝ)
        refine Germ.coe_eq.mpr ?_
        filter_upwards [eventually_gt_atTop (thr K a), eventually_gt_atTop (thr K b)] with s h1 h2
        exact gv_II_add S K a b s h1 h2 x
      map_smul' := by
        intro c a; funext x
        show _ = (Germ.ofFun (fun s => evR s x c * II C S K a s x) : Germ (atTop : Filter ℝ) ℝ)
        refine Germ.coe_eq.mpr (Eventually.of_forall fun s => ?_)
        exact gv_II_smul S K c a s x }
  have hI : ∀ K a x, I K a x = ((fun s => II C S K a s x : ℝ → ℝ) : Germ atTop ℝ) := fun _ _ _ => rfl
  have h1 : ∀ K a, I (K + 1) (QQ C S * a) = I K a := by
    intro K a; funext x
    rw [hI, hI]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun s => II_Q C S K a s x)
  have h2 : ∀ K j a, I (K + 1) (QQ C S * MvPolynomial.pderiv j a +
      a * (EE C S j - (K : MvPolynomial (Fin N) (Rs C)) * MvPolynomial.pderiv j (QQ C S))) = 0 := by
    intro K j a; funext x
    obtain ⟨s₀, hs₀⟩ := II_T C S K a j
    rw [hI]
    show _ = (Germ.ofFun (fun _ => 0) : Germ (atTop : Filter ℝ) ℝ)
    refine Germ.coe_eq.mpr ?_
    filter_upwards [eventually_gt_atTop s₀] with s hs
    exact hs₀ s hs x
  obtain ⟨r₀, hr₀⟩ := rank_bound (QQ C S) (EE C S) I h1 h2
  obtain ⟨r, v, hvT, hv, hmax⟩ := max_family (R := Rs C) {t | ∃ K a, t = I K a} r₀ hr₀
  -- common level
  have hraise : ∀ j K a, I (K + j) (QQ C S ^ j * a) = I K a := by
    intro j; induction j with
    | zero => intro K a; simp
    | succ j ih => intro K a; rw [← add_assoc, pow_succ', mul_assoc, h1, ih]
  choose Ki ai hai using hvT
  let K₀ := Finset.univ.sup Ki
  let a : Fin r → Rsy C N := fun i => QQ C S ^ (K₀ - Ki i) * ai i
  have hva : ∀ i, v i = I K₀ (a i) := by
    intro i
    have := hraise (K₀ - Ki i) (Ki i) (ai i)
    rw [Nat.add_sub_cancel' (Finset.le_sup (f := Ki) (Finset.mem_univ i))] at this
    rw [hai i, ← this]
  refine ⟨r, K₀, a, fun M K t => ?_⟩
  let v' : Fin r → C → Germ (atTop : Filter ℝ) ℝ := fun i x =>
    ((fun s => II C S K₀ (a i) (s + M) x : ℝ → ℝ) : Germ atTop ℝ)
  have hsum : ∀ (g : Fin r → Rs C) (f : Fin r → ℝ → C → ℝ) (x : C),
      (∑ i, g i • (fun x => ((fun s => f i s x : ℝ → ℝ) : Germ (atTop : Filter ℝ) ℝ))) x =
        ((fun s => ∑ i, evR s x (g i) * f i s x : ℝ → ℝ) : Germ atTop ℝ) := by
    intro g f x
    rw [Finset.sum_apply]
    have : (fun s => ∑ i, evR s x (g i) * f i s x : ℝ → ℝ) =
        ∑ i, (fun s => evR s x (g i) * f i s x : ℝ → ℝ) := by funext s; simp
    rw [this]
    have := map_sum (Germ.coeRingHom (atTop : Filter ℝ) (R := ℝ))
      (fun i => (fun s => evR s x (g i) * f i s x : ℝ → ℝ)) Finset.univ
    exact this.symm
  have hv'T : ∀ i, v' i ∈ {t | ∃ K a, t = I K a} := by
    intro i
    obtain ⟨K', a', h⟩ := II_shift C S K₀ (a i) M
    refine ⟨K', a', funext fun x => ?_⟩
    rw [hI]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun s => h s x)
  have hv' : LinearIndependent (Rs C) v' := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    let P : ℝ → Polynomial (PF C) := fun e =>
      Polynomial.X + Polynomial.C ((if e = 1 then 1 else -1) * (M : PF C))
    have h3 := hv (fun i => (g i).comp (P (-1))) (by
      funext x
      have e1 : v = fun i => fun x => ((fun s => II C S K₀ (a i) s x : ℝ → ℝ) : Germ (atTop : Filter ℝ) ℝ) :=
        funext hva
      rw [e1, hsum (fun i => (g i).comp (P (-1))) (fun i s x => II C S K₀ (a i) s x)]
      show _ = (Germ.ofFun (fun _ => 0) : Germ (atTop : Filter ℝ) ℝ)
      refine Germ.coe_eq.mpr ?_
      have h4 := congrFun hg x
      rw [hsum g (fun i s x => II C S K₀ (a i) (s + M) x)] at h4
      have h5 : (fun s => ∑ i, evR s x (g i) * II C S K₀ (a i) (s + M) x) =ᶠ[atTop] fun _ => 0 :=
        Germ.coe_eq.mp h4
      have h6 := (tendsto_atTop_add_const_right atTop (-(M : ℝ)) tendsto_id).eventually h5
      filter_upwards [h6] with s hs
      simp only [id] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gv_evR_shift (g i) 0 s x M (-1) (Or.inr rfl)]
      congr 2 <;> ring)
    intro i
    have h4 := h3 i
    have h5 : ((g i).comp (P (-1))).comp (P 1) = g i := by
      rw [Polynomial.comp_assoc]
      have : ¬ ((-1 : ℝ) = 1) := by norm_num
      have : (P (-1)).comp (P 1) = Polynomial.X := by
        simp [P, this]
      rw [this, Polynomial.comp_X]
    rw [← h5]
    rw [h4, Polynomial.zero_comp]
  obtain ⟨b, hb, c, hbc⟩ := hmax v' hv'T hv' (I K t) ⟨K, t, rfl⟩
  refine ⟨b, c, hb, fun x => ?_⟩
  have h3 := congrFun hbc x
  rw [hsum c (fun i s x => II C S K₀ (a i) (s + M) x)] at h3
  exact Germ.coe_eq.mp h3
end gv2
end Sol244419
namespace Sol244419
open Set Filter Topology

/-- The bilinear map `e ↦ y ↦ e l * y i • single j`. -/
noncomputable def gvE {d r : ℕ} (l : Fin d) (j i : Fin r) :
    (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).smulRight
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight
      (Pi.single j (1 : ℝ) : Fin r → ℝ))

theorem gvE_apply {d r : ℕ} (l : Fin d) (j i : Fin r) (e : Fin d → ℝ) (y : Fin r → ℝ) (j' : Fin r) :
    gvE l j i e y j' = if j' = j then e l * y i else 0 := by
  simp only [gvE, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

theorem gv_smul_const {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → ℝ) (v : E) (x : X) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun z => f z • v) x :=
  hf.smul analyticAt_const

/-- Analyticity of the vector of integrals, jointly in the exponent and the base point. -/
theorem gv_joint {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {N : ℕ}
    (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ))) (r K₀ : ℕ) (a : Fin r → Rsy C N)
    (hrel : ∀ (K : ℕ) (t : Rsy C N), ∃ (b : Rs C) (c : Fin r → Rs C), b ≠ 0 ∧
      ∀ x : C, ∀ᶠ s in atTop, evR s x b * II C S K t s x = ∑ i, evR s x (c i) * II C S K₀ (a i) s x) :
    ∃ (b : Rs C) (t₀ : ℝ), b ≠ 0 ∧ (∀ i, thr K₀ (a i) ≤ t₀) ∧ ∀ (M : ℝ) (u₀ : Fin d → ℝ) (hu₀ : u₀ ∈ Ω), t₀ < M →
      evR M ⟨σ u₀, hC.maps u₀ hu₀⟩ b ≠ 0 → ∀ G : ℝ → (Fin d → ℝ) → Fin r → ℝ,
        (∀ s u (hu : u ∈ Ω) j, G s u j = II C S K₀ (a j) (s + M) ⟨σ u, hC.maps u hu⟩) →
        AnalyticAt ℝ (fun z : ℝ × (Fin d → ℝ) => G z.1 z.2) (0, u₀) := by
  classical
  have := gv_domain hC
  choose H a' s₀ hH hder using fun j : Fin r => II_deriv C S hC K₀ (a j)
  choose b c hb hbc using fun (l : Fin d) (j : Fin r) => hrel (K₀ + 1) (a' j l)
  choose fb hfb hfb' using fun (l : Fin d) (j : Fin r) => gv_an hC (b l j)
  choose fc hfc hfc' using fun (l : Fin d) (j i : Fin r) => gv_an hC (c l j i)
  choose fH hfH hfH' using fun (j : Fin r) => gv_an hC
    (Polynomial.C (⟨evC C (H j), H j, rfl⟩ : PF C))
  have hfH2 : ∀ j s u (hu : u ∈ Ω), fH j (s, u) = MvPolynomial.eval (σ u) (H j) := by
    intro j s u hu
    rw [hfH' j s u hu]
    simp only [evR, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  -- threshold
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (∀ j, thr K₀ (a j) ≤ t₀) ∧ (∀ j, s₀ j ≤ t₀) ∧
      ∀ j l, thr (K₀ + 1) (a' j l) ≤ t₀ := by
    obtain ⟨t1, h1⟩ := (Set.finite_range fun j => thr K₀ (a j)).bddAbove
    obtain ⟨t2, h2⟩ := (Set.finite_range s₀).bddAbove
    obtain ⟨t3, h3⟩ := (Set.finite_range fun p : Fin r × Fin d => thr (K₀ + 1) (a' p.1 p.2)).bddAbove
    exact ⟨max t1 (max t2 t3), fun j => (h1 ⟨j, rfl⟩).trans (le_max_left _ _),
      fun j => (h2 ⟨j, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun j l => (h3 ⟨(j, l), rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨ht1, ht2, ht3⟩ := ht₀
  -- the relations hold beyond the threshold
  have hrel2 : ∀ l j (x : C) s, t₀ < s → evR s x (b l j) * II C S (K₀ + 1) (a' j l) s x =
      ∑ i, evR s x (c l j i) * II C S K₀ (a i) s x := by
    intro l j x s hs
    have han : ∀ e : Rs C, AnalyticOnNhd ℝ (fun s => evR s x e) (Ioi t₀) := by
      intro e s _
      have : (fun s => evR s x e) = fun s => (e.map (evPF x)).eval s := by
        funext s; simp [evR, Polynomial.eval_map]
      rw [this]
      exact AnalyticOnNhd.eval_polynomial _ s trivial
    have hII : ∀ K t, thr K t ≤ t₀ → AnalyticOnNhd ℝ (fun s => II C S K t s x) (Ioi t₀) :=
      fun K t ht => (II_analytic C S K t x).mono (Ioi_subset_Ioi ht)
    have h := gv_ext (f := fun s => evR s x (b l j) * II C S (K₀ + 1) (a' j l) s x -
      ∑ i, evR s x (c l j i) * II C S K₀ (a i) s x) (t := t₀) ?_ ?_ s hs
    · exact sub_eq_zero.mp h
    · intro s hs
      exact ((han _ s hs).mul (hII _ _ (ht3 j l) s hs)).sub
        (Finset.analyticAt_fun_sum _ fun i _ => (han _ s hs).mul (hII _ _ (ht1 i) s hs))
    · filter_upwards [hbc l j x] with s hs using sub_eq_zero.mpr hs
  refine ⟨∏ l, ∏ j, b l j, t₀, ?_, ht1, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun l _ => Finset.prod_ne_zero_iff.mpr fun j _ => hb l j
  intro M u₀ hu₀ hM hbM G hG
  have hb0 : ∀ l j, evR M ⟨σ u₀, hC.maps u₀ hu₀⟩ (b l j) ≠ 0 := by
    intro l j h
    apply hbM
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h
  let sh : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) := fun z => (z.1 + M, z.2)
  have hsh : ∀ z, AnalyticAt ℝ sh z := fun z =>
    (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  have hsh0 : sh (0, u₀) = (M, u₀) := by simp [sh]
  let coef : Fin d → Fin r → Fin r → ℝ × (Fin d → ℝ) → ℝ := fun l j i z =>
    fc l j i (sh z) / (fb l j (sh z) * fH j (sh z))
  let A : ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := fun z =>
    ∑ l, ∑ j, ∑ i, coef l j i z • gvE l j i
  have hfb0 : ∀ l j, fb l j (sh (0, u₀)) ≠ 0 := by
    intro l j; rw [hsh0, hfb' l j M u₀ hu₀]; exact hb0 l j
  have hfH0 : ∀ j, fH j (sh (0, u₀)) ≠ 0 := by
    intro j; rw [hsh0, hfH2 j M u₀ hu₀]; exact hH j _ (hC.maps _ hu₀)
  have hcomp : ∀ f : ℝ × (Fin d → ℝ) → ℝ, (∀ z : ℝ × (Fin d → ℝ), z.2 ∈ Ω → AnalyticAt ℝ f z) →
      AnalyticAt ℝ (fun z => f (sh z)) (0, u₀) := fun f hf =>
    AnalyticAt.fun_comp (g := f) (f := sh) (hf _ hu₀) (hsh _)
  have hA : AnalyticAt ℝ A (0, u₀) := by
    refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun i _ => 
        gv_smul_const (E := (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) (coef l j i) _ _ ?_
    exact (hcomp _ (hfc l j i)).div ((hcomp _ (hfb l j)).mul (hcomp _ (hfH j)))
      (mul_ne_zero (hfb0 l j) (hfH0 j))
  refine ode_analytic G A 0 u₀ hA ?_ ?_
  · have e1 : ∀ᶠ z : ℝ × (Fin d → ℝ) in 𝓝 (0, u₀), z.2 ∈ Ω :=
      continuousAt_snd.eventually (hC.openΩ.mem_nhds hu₀)
    have e2 : ∀ᶠ z : ℝ × (Fin d → ℝ) in 𝓝 (0, u₀), t₀ < z.1 + M := by
      have : ContinuousAt (fun z : ℝ × (Fin d → ℝ) => z.1 + M) (0, u₀) := by fun_prop
      exact this.eventually (lt_mem_nhds (by simpa using hM))
    have e3 : ∀ᶠ z : ℝ × (Fin d → ℝ) in 𝓝 (0, u₀), ∀ l j, fb l j (sh z) ≠ 0 := by
      rw [eventually_all]; intro l; rw [eventually_all]; intro j
      exact (hcomp _ (hfb l j)).continuousAt.eventually_ne (hfb0 l j)
    filter_upwards [e1, e2, e3] with z hz1 hz2 hz3
    obtain ⟨s, u⟩ := z
    dsimp only at hz1 hz2 ⊢
    rw [hasFDerivAt_pi']
    intro j
    obtain ⟨L, hL, hL2⟩ := hder j (s + M) (lt_of_le_of_lt (ht2 j) hz2) u hz1
    have hL' := hL (fun u' => G s u' j) (fun u' hu' => hG s u' hu' j)
    refine hL'.congr_fderiv ?_
    symm
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℝ (Fin d)).ext fun l => ?_
    have hHu : MvPolynomial.eval (σ u) (H j) ≠ 0 := hH j _ (hC.maps _ hz1)
    have hbu : evR (s + M) ⟨σ u, hC.maps u hz1⟩ (b l j) ≠ 0 := by
      have := hz3 l j
      rwa [show sh (s, u) = (s + M, u) from rfl, hfb' l j _ u hz1] at this
    have key : L (Pi.single l 1) = ∑ i, coef l j i (s, u) * G s u i := by
      have h1 := hrel2 l j ⟨σ u, hC.maps u hz1⟩ (s + M) hz2
      rw [← hL2 l] at h1
      have h2 : ∀ i, coef l j i (s, u) = evR (s + M) ⟨σ u, hC.maps u hz1⟩ (c l j i) /
          (evR (s + M) ⟨σ u, hC.maps u hz1⟩ (b l j) * MvPolynomial.eval (σ u) (H j)) := by
        intro i
        simp only [coef, sh]
        rw [hfc' l j i _ u hz1, hfb' l j _ u hz1, hfH2 j _ u hz1]
      have h3 : ∑ i, coef l j i (s, u) * G s u i =
          (∑ i, evR (s + M) ⟨σ u, hC.maps u hz1⟩ (c l j i) *
            II C S K₀ (a i) (s + M) ⟨σ u, hC.maps u hz1⟩) /
          (evR (s + M) ⟨σ u, hC.maps u hz1⟩ (b l j) * MvPolynomial.eval (σ u) (H j)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2, hG s u hz1 i]; ring
      rw [h3, ← h1]
      field_simp
    rw [Pi.basisFun_apply]
    show (A (s, u)) (Pi.single l 1) (G s u) j = L (Pi.single l 1)
    rw [key]
    simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, gvE_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun i _ => by simp
      · intro j' _ hj'; exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hj']
      · simp
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i _ => by
        simp [Pi.single_apply, hl']
    · simp
  · refine AnalyticAt.pi fun j => ?_
    have h1 : (fun s => G s u₀ j) = fun s => II C S K₀ (a j) (s + M) ⟨σ u₀, hC.maps u₀ hu₀⟩ :=
      funext fun s => hG s u₀ hu₀ j
    rw [h1]
    exact AnalyticAt.fun_comp (g := fun s => II C S K₀ (a j) s ⟨σ u₀, hC.maps u₀ hu₀⟩)
      (f := fun s => s + M)
      (II_analytic C S K₀ (a j) _ _ (by simpa using lt_of_le_of_lt (ht1 j) hM))
      (analyticAt_id.add analyticAt_const)

theorem generic_vol {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {N : ℕ}
    (S : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))
    (hS : ∀ g ∈ S, ∃ x ∈ C, ∃ y, ev g x y ≠ 0)
    (hfin : ∀ x ∈ C, volume (fib S x) < ⊤) :
    ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 →
        AnalyticAt ℝ (fun u' => (volume (fib S (σ u'))).toReal) u := by
  classical
  have := gv_domain hC
  have := gv_charZero hC
  obtain ⟨r, K₀, a, hrel⟩ := gv_relations S hC
  obtain ⟨b, t₀, hb, ht₀, hjoint⟩ := gv_joint hC S r K₀ a (fun K t => by
    obtain ⟨b, c, hb, h⟩ := hrel 0 K t
    exact ⟨b, c, hb, fun x => by simpa using h x⟩)
  -- choice of the shift
  obtain ⟨M, hM, hbM⟩ : ∃ M : ℕ, t₀ < M ∧ b.eval (M : PF C) ≠ 0 := by
    have h1 : {M : ℕ | b.eval (M : PF C) = 0}.Finite :=
      (Polynomial.finite_setOf_isRoot hb).preimage (Nat.cast_injective.injOn)
    obtain ⟨B, hB⟩ := h1.bddAbove
    refine ⟨max (B + 1) (⌈t₀⌉₊ + 1), ?_, fun h => ?_⟩
    · have : t₀ < (⌈t₀⌉₊ + 1 : ℕ) := by push_cast; exact (Nat.le_ceil t₀).trans_lt (by linarith)
      exact this.trans_le (by exact_mod_cast le_max_right _ _)
    · have := hB h
      have := le_max_left (B + 1) (⌈t₀⌉₊ + 1)
      omega
  obtain ⟨B, β, hB, hBβ⟩ := hrel M 0 1
  obtain ⟨B', hB', hB'0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  let ρ := B.rootMultiplicity 0
  have he0 : B'.eval 0 ≠ 0 := fun h => hB'0 (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨q, hq⟩ := gv_lift (b.eval (M : PF C) * B'.eval 0)
  have hevM : ∀ x : C, evPF x (b.eval (M : PF C)) = evR M x b := by
    intro x
    have := Polynomial.eval₂_at_apply (p := b) (evPF x) (M : PF C)
    rw [map_natCast] at this
    exact this.symm
  have hev0 : ∀ x : C, evPF x (B'.eval 0) = evR 0 x B' := by
    intro x
    have := Polynomial.eval₂_at_apply (p := B') (evPF x) (0 : PF C)
    rw [map_zero] at this
    exact this.symm
  refine ⟨q, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    refine mul_ne_zero hbM he0 (Subtype.ext (funext fun x => ?_))
    have h1 : evPF x (b.eval (M : PF C) * B'.eval 0) = 0 := by rw [hq x]; exact hn x.1 x.2
    exact h1
  intro u₀ hu₀ hqu
  have hqu' := hq ⟨σ u₀, hC.maps u₀ hu₀⟩
  rw [map_mul, hevM, hev0] at hqu'
  dsimp only at hqu'
  rw [← hqu'] at hqu
  have hbu := left_ne_zero_of_mul hqu
  have hBu := right_ne_zero_of_mul hqu
  let G : ℝ → (Fin d → ℝ) → Fin r → ℝ := fun s u j =>
    if hu : u ∈ Ω then II C S K₀ (a j) (s + M) ⟨σ u, hC.maps u hu⟩ else 0
  have hG : ∀ s u (hu : u ∈ Ω) j, G s u j = II C S K₀ (a j) (s + M) ⟨σ u, hC.maps u hu⟩ :=
    fun s u hu j => by simp only [G, dif_pos hu]
  have hGan := hjoint M u₀ hu₀ hM hbu G hG
  obtain ⟨fB, hfB, hfB'⟩ := gv_an hC B'
  choose fβ hfβ hfβ' using fun j => gv_an hC (β j)
  let W : ℝ × (Fin d → ℝ) → ℝ := fun z => (∑ j, fβ j z * G z.1 z.2 j) / fB z
  have hB00 : fB (0, u₀) ≠ 0 := by rw [hfB' 0 u₀ hu₀]; exact hBu
  have hW : AnalyticAt ℝ W (0, u₀) := by
    refine AnalyticAt.div (Finset.analyticAt_fun_sum _ fun j _ => (hfβ j _ hu₀).mul ?_)
      (hfB _ hu₀) hB00
    exact (analyticAt_pi_iff.1 hGan) j
  let Φ : ℝ → (Fin d → ℝ) → ℝ := fun s u =>
    if hu : u ∈ Ω then II C S 0 1 s ⟨σ u, hC.maps u hu⟩ else 0
  have hΩ : ∀ᶠ u in 𝓝 u₀, u ∈ Ω := hC.openΩ.mem_nhds hu₀
  have hslice : ∀ u ∈ Ω, ContinuousAt (fun s : ℝ => fB (s, u)) 0 := fun u hu =>
    ContinuousAt.comp (f := fun s : ℝ => (s, u)) (g := fB) (hfB (0, u) hu).continuousAt (by fun_prop)
  have hslice' : ContinuousAt (fun u : Fin d → ℝ => fB (0, u)) u₀ :=
    ContinuousAt.comp (f := fun u : Fin d → ℝ => ((0 : ℝ), u)) (g := fB)
      (hfB (0, u₀) hu₀).continuousAt (by fun_prop)
  refine limit_analytic W u₀ hW ρ Φ _ ?_ ?_
  · filter_upwards [hΩ, hslice'.eventually_ne hB00] with u hu hBu'
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), fB (s, u) ≠ 0 :=
      ((hslice u hu).eventually_ne hBu').filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
    have hs0' : 0 < s := hs0
    let x : C := ⟨σ u, hC.maps u hu⟩
    have han : ∀ (e : Rs C) (s : ℝ), AnalyticAt ℝ (fun s => evR s x e) s := by
      intro e s
      have : (fun s => evR s x e) = fun s => (e.map (evPF x)).eval s := by
        funext s; simp [evR, Polynomial.eval_map]
      rw [this]
      exact AnalyticOnNhd.eval_polynomial _ s trivial
    have hid := gv_ext (f := fun s => evR s x B * II C S 0 1 s x -
      ∑ i, evR s x (β i) * II C S K₀ (a i) (s + M) x) (t := 0) ?_ ?_ s hs0
    · have h2 := sub_eq_zero.mp hid
      have h3 : evR s x B = s ^ ρ * evR s x B' := by
        conv_lhs => rw [hB']
        simp [evR, ρ]
      simp only [Φ, W, dif_pos hu]
      rw [eq_div_iff hs, hfB' s u hu]
      rw [h3] at h2
      calc s ^ ρ * II C S 0 1 s x * evR s x B' = s ^ ρ * evR s x B' * II C S 0 1 s x := by ring
        _ = _ := h2
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [hfβ' j s u hu, hG s u hu j]
    · intro s hs
      refine ((han _ s).mul (II_zero_analytic C S x (hfin _ x.2) s hs)).sub
        (Finset.analyticAt_fun_sum _ fun i _ => (han _ s).mul ?_)
      refine AnalyticAt.fun_comp (g := fun s => II C S K₀ (a i) s x) (f := fun s => s + (M : ℝ))
        (II_analytic C S K₀ (a i) x _ ?_) (analyticAt_id.add analyticAt_const)
      have := ht₀ i
      have hs' : (0 : ℝ) < s := hs
      show thr K₀ (a i) < s + M
      linarith
    · filter_upwards [hBβ x] with s hs using sub_eq_zero.mpr hs
  · filter_upwards [hΩ] with u hu
    have := II_zero_tendsto C S ⟨σ u, hC.maps u hu⟩ (hfin _ (hC.maps u hu))
    simpa only [Φ, dif_pos hu] using this
end Sol244419
namespace Sol244419

noncomputable def fubE (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

theorem fubE_apply (n : ℕ) (z : (Fin n → ℝ) × ℝ) :
    fubE n z = (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ) := by
  change Fin.insertNth (α := fun _ => ℝ) 0 z.2 z.1 = _
  rw [Fin.insertNth_zero']

theorem fubE_mp (n : ℕ) : MeasurePreserving (fubE n) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm.comp Measure.measurePreserving_swap

theorem fub_volume (n : ℕ) (s : Set (Fin (n + 1) → ℝ)) :
    volume s = volume {z : (Fin n → ℝ) × ℝ | (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ) ∈ s} := by
  rw [← (fubE_mp n).measure_preimage_equiv s]
  congr 1
  ext z
  rw [Set.mem_preimage, fubE_apply]
  rfl

theorem fub_null : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
    volume {y : Fin n → ℝ | MvPolynomial.eval y p = 0} = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    convert measure_empty (μ := (volume : Measure (Fin 0 → ℝ)))
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    apply hp
    apply MvPolynomial.funext
    intro x
    rw [Subsingleton.elim x y, map_zero]
    exact hy
  | succ n ih =>
    intro p hp
    set P := MvPolynomial.finSuccEquiv ℝ n p with hP
    have hP0 : P ≠ 0 := by
      rw [hP]
      exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ n).injective).2 hp
    have hl := ih P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rw [fub_volume, Measure.volume_eq_prod, Measure.measure_prod_null]
    · have hae : ∀ᵐ y : Fin n → ℝ, MvPolynomial.eval y P.leadingCoeff ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using hl
      filter_upwards [hae] with y hy
      have hne : P.map (MvPolynomial.eval y) ≠ 0 := by
        intro h0
        apply hy
        have := congrArg (fun q => Polynomial.coeff q P.natDegree) h0
        simpa [Polynomial.coeff_map] using this
      have hfin : (Prod.mk y ⁻¹' {z : (Fin n → ℝ) × ℝ | (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ) ∈
          {y | MvPolynomial.eval y p = 0}}).Finite := by
        refine (Polynomial.finite_setOfPred_isRoot hne).subset ?_
        intro t ht
        have ht' : MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℝ) p = 0 := ht
        rw [MvPolynomial.eval_eq_eval_mv_eval'] at ht'
        exact ht'
      exact hfin.measure_zero _
    · have hcl : IsClosed {y : Fin (n + 1) → ℝ | MvPolynomial.eval y p = 0} :=
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
      have := (fubE n).measurable hcl.measurableSet
      convert this using 1
      ext z
      rw [Set.mem_preimage, fubE_apply]
      rfl

/-! semialgebraic sets over any index type -/

def FubSA {ι : Type} (A : Set (ι → ℝ)) : Prop :=
  ∃ G : Finset (MvPolynomial ι ℝ), ∀ x y : ι → ℝ,
    (∀ g ∈ G, QE.rsign (MvPolynomial.eval x g) = QE.rsign (MvPolynomial.eval y g)) → (x ∈ A ↔ y ∈ A)

theorem fub_rsign_pos {a b : ℝ} (h : QE.rsign a = QE.rsign b) : 0 < a ↔ 0 < b := by
  unfold QE.rsign at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
    first
    | omega
    | (constructor <;> intro h' <;> first | linarith |
        exact lt_of_le_of_ne (not_lt.1 (by assumption)) (Ne.symm (by assumption)))

theorem fub_of_isSemialg {ι : Type} {A : Set (ι → ℝ)} (h : IsSemialg A) : FubSA A := by
  classical
  induction h with
  | pos p => exact ⟨{p}, fun x y hxy => fub_rsign_pos (hxy p (Finset.mem_singleton_self p))⟩
  | compl S _ ih =>
    obtain ⟨G, hG⟩ := ih
    exact ⟨G, fun x y hxy => not_congr (hG x y hxy)⟩
  | union S T _ _ ih1 ih2 =>
    obtain ⟨G, hG⟩ := ih1
    obtain ⟨H, hH⟩ := ih2
    exact ⟨G ∪ H, fun x y hxy => or_congr
      (hG x y (fun g hg => hxy g (Finset.mem_union_left _ hg)))
      (hH x y (fun g hg => hxy g (Finset.mem_union_right _ hg)))⟩

theorem fub_semialg_of_isSemialg {k : ℕ} {Z : Set (Fin k → ℝ)} (h : IsSemialg Z) :
    QE.Semialg k (fun x => x ∈ Z) := fub_of_isSemialg h

theorem fub_comap {ι κ : Type} {A : Set (ι → ℝ)} (h : FubSA A) (P : ι → MvPolynomial κ ℝ) :
    FubSA {x : κ → ℝ | (fun i => MvPolynomial.eval x (P i)) ∈ A} := by
  classical
  obtain ⟨G, hG⟩ := h
  refine ⟨G.image (MvPolynomial.bind₁ P), fun x y hxy => hG _ _ (fun g hg => ?_)⟩
  have := hxy _ (Finset.mem_image_of_mem _ hg)
  have e : ∀ z : κ → ℝ, MvPolynomial.eval z (MvPolynomial.bind₁ P g) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (P i)) g := by
    intro z
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) z P g
  rw [e, e] at this
  exact this

theorem fub_pos {κ : Type} (p : MvPolynomial κ ℝ) : FubSA {x : κ → ℝ | 0 < MvPolynomial.eval x p} :=
  fub_of_isSemialg (IsSemialg.pos p)

/-- the region between 0 and `ε f` -/
theorem fub_region {k n : ℕ} (f : Space k → Space n → ℝ)
    (hsa : IsSemialg {z : (Fin k ⊕ Option (Fin n)) → ℝ |
        z (.inr none) = f (fun i => z (.inl i)) (fun j => z (.inr (some j)))}) (ε : ℝ) :
    QE.Semialg (k + (n + 1)) (fun w => 0 < w (Fin.natAdd k 0) ∧ w (Fin.natAdd k 0) <
      ε * f (fun i => w (Fin.castAdd (n + 1) i)) (fun j => w (Fin.natAdd k j.succ))) := by
  have h1 := fub_comap (κ := Fin (1 + (k + (n + 1)))) (fub_of_isSemialg hsa)
    (Sum.elim (fun i => MvPolynomial.X (Fin.natAdd 1 (Fin.castAdd (n + 1) i)))
      (fun o => o.elim (MvPolynomial.X (Fin.castAdd (k + (n + 1)) 0))
        (fun j => MvPolynomial.X (Fin.natAdd 1 (Fin.natAdd k j.succ)))))
  have h2 := fub_pos (κ := Fin (1 + (k + (n + 1)))) (MvPolynomial.X (Fin.natAdd 1 (Fin.natAdd k 0)))
  have h3 := fub_pos (κ := Fin (1 + (k + (n + 1))))
    (MvPolynomial.C ε * MvPolynomial.X (Fin.castAdd (k + (n + 1)) 0) -
      MvPolynomial.X (Fin.natAdd 1 (Fin.natAdd k 0)))
  have h := QE.semialg_exists_vec (k := k + (n + 1)) 1
    (fun v w => v 0 = f (fun i => w (Fin.castAdd (n + 1) i)) (fun j => w (Fin.natAdd k j.succ)) ∧
      0 < w (Fin.natAdd k 0) ∧ w (Fin.natAdd k 0) < ε * v 0) (by
        refine QE.semialg_and ?_ (QE.semialg_and ?_ ?_)
        · simpa [FubSA, QE.Semialg] using h1
        · simpa [FubSA, QE.Semialg] using h2
        · simpa [FubSA, QE.Semialg] using h3)
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun x y hxy => ?_⟩
  have := hG x y hxy
  have e : ∀ w : Fin (k + (n + 1)) → ℝ, (∃ v : Fin 1 → ℝ,
      v 0 = f (fun i => w (Fin.castAdd (n + 1) i)) (fun j => w (Fin.natAdd k j.succ)) ∧
      0 < w (Fin.natAdd k 0) ∧ w (Fin.natAdd k 0) < ε * v 0) ↔
      (0 < w (Fin.natAdd k 0) ∧ w (Fin.natAdd k 0) <
      ε * f (fun i => w (Fin.castAdd (n + 1) i)) (fun j => w (Fin.natAdd k j.succ))) := by
    intro w
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      rw [hv] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ => _, rfl, h1, h2⟩
  exact (e x).symm.trans (this.trans (e y))

noncomputable def fubSplit (k N : ℕ) :
    MvPolynomial (Fin (k + N)) ℝ →+* MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.addCases (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun j => MvPolynomial.X j))

theorem fub_ev_split {k N : ℕ} (g : MvPolynomial (Fin (k + N)) ℝ) (x : Fin k → ℝ) (y : Fin N → ℝ) :
    ev (fubSplit k N g) x y = MvPolynomial.eval (Fin.addCases x y : Fin (k + N) → ℝ) g := by
  have : ((MvPolynomial.eval y).comp (MvPolynomial.map (MvPolynomial.eval x))).comp (fubSplit k N) =
      MvPolynomial.eval (Fin.addCases x y : Fin (k + N) → ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [fubSplit]
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [fubSplit]
  exact congrArg (fun φ : MvPolynomial (Fin (k + N)) ℝ →+* ℝ => φ g) this

theorem fub_ev_neg {k N : ℕ} (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ))
    (x : Fin k → ℝ) (y : Fin N → ℝ) : ev (-g) x y = - ev g x y := by
  simp [ev]

theorem fub_ev_cont {k N : ℕ} (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ))
    (x : Fin k → ℝ) : Continuous (fun y => ev g x y) :=
  MvPolynomial.continuous_eval _

theorem fub_prod {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {β : Type} (s : Finset β)
    (q : β → MvPolynomial (Fin k) ℝ) (h : ∀ b ∈ s, ∃ x ∈ C, MvPolynomial.eval x (q b) ≠ 0) :
    ∃ x ∈ C, MvPolynomial.eval x (∏ b ∈ s, q b) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hC.conn.nonempty
    exact ⟨x, hx, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    by_contra hcon
    push Not at hcon
    rcases cell_irred hC _ _ hcon with h1 | h1
    · obtain ⟨x, hx, hne⟩ := h a (Finset.mem_insert_self a s)
      exact hne (h1 x hx)
    · obtain ⟨x, hx, hne⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
      exact hne (h1 x hx)

theorem fub_coeff {k N : ℕ} {C : Set (Fin k → ℝ)} (g : MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ))
    (h : ∃ x ∈ C, ∃ y, ev g x y ≠ 0) :
    ∃ c : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x c ≠ 0) ∧
      ∀ x, MvPolynomial.eval x c ≠ 0 → volume {y | ev g x y = 0} = 0 := by
  obtain ⟨x, hx, y, hy⟩ := h
  have h0 : MvPolynomial.map (MvPolynomial.eval x) g ≠ 0 := by
    intro h0
    apply hy
    simp [ev, h0]
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h0
  rw [MvPolynomial.coeff_map] at hm
  refine ⟨MvPolynomial.coeff m g, ⟨x, hx, hm⟩, fun x' hx' => ?_⟩
  apply fub_null N (MvPolynomial.map (MvPolynomial.eval x') g)
  intro h1
  apply hx'
  rw [← MvPolynomial.coeff_map, h1, MvPolynomial.coeff_zero]

theorem fub_vol {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {N : ℕ}
    (G : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)))
    (A : (Fin k → ℝ) → Set (Fin N → ℝ))
    (hA : ∀ x y x' y', (∀ g ∈ G, QE.rsign (ev g x y) = QE.rsign (ev g x' y')) → (y ∈ A x ↔ y' ∈ A x'))
    (hfin : ∀ x ∈ C, volume (A x) < ⊤) :
    ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 →
        AnalyticAt ℝ (fun u' => (volume (A (σ u'))).toReal) u := by
  classical
  let G' := G.filter (fun g => ∃ x ∈ C, ∃ y, ev g x y ≠ 0)
  let sg : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)) →
    MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ) → MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ) :=
    fun T g => if g ∈ T then g else -g
  let st : Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)) →
    Finset (MvPolynomial (Fin N) (MvPolynomial (Fin k) ℝ)) := fun T => G'.image (sg T)
  have hfib : ∀ T x y, y ∈ fib (st T) x ↔ ∀ g ∈ G', 0 < ev (sg T g) x y := by
    intro T x y
    simp only [fib, st, Set.mem_ofPred_eq, Finset.forall_mem_image]
  have hin : ∀ T g x y, g ∈ T → ev (sg T g) x y = ev g x y := by
    intro T g x y h
    simp only [sg, if_pos h]
  have hout : ∀ T g x y, g ∉ T → ev (sg T g) x y = - ev g x y := by
    intro T g x y h
    simp only [sg, if_neg h, fub_ev_neg]
  have hS : ∀ T, ∀ g ∈ st T, ∃ x ∈ C, ∃ y, ev g x y ≠ 0 := by
    intro T g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨x, hx, y, hy⟩ := (Finset.mem_filter.1 hg').2
    refine ⟨x, hx, y, ?_⟩
    by_cases h : g' ∈ T
    · rwa [hin T g' x y h]
    · rw [hout T g' x y h]
      exact neg_ne_zero.2 hy
  have hsame : ∀ T, ∀ x ∈ C, ∀ x' ∈ C, ∀ y ∈ fib (st T) x, ∀ y' ∈ fib (st T) x', (y ∈ A x ↔ y' ∈ A x') := by
    intro T x hx x' hx' y hy y' hy'
    apply hA
    intro g hg
    by_cases hg' : ∃ x ∈ C, ∃ y, ev g x y ≠ 0
    · have hgG : g ∈ G' := Finset.mem_filter.2 ⟨hg, hg'⟩
      have h1 := (hfib T x y).1 hy g hgG
      have h2 := (hfib T x' y').1 hy' g hgG
      by_cases h : g ∈ T
      · rw [hin T g _ _ h] at h1 h2
        simp [QE.rsign, not_lt.2 h1.le, not_lt.2 h2.le, h1.ne', h2.ne']
      · rw [hout T g _ _ h] at h1 h2
        simp [QE.rsign, neg_pos.1 h1, neg_pos.1 h2]
    · push Not at hg'
      rw [hg' x hx y, hg' x' hx' y']
  let TT := G'.powerset.filter (fun T => ∃ x ∈ C, ∃ y ∈ fib (st T) x, y ∈ A x)
  have hsub : ∀ T ∈ TT, ∀ x ∈ C, fib (st T) x ⊆ A x := by
    intro T hT x hx y hy
    obtain ⟨x', hx', y', hy', hA'⟩ := (Finset.mem_filter.1 hT).2
    exact (hsame T x hx x' hx' y hy y' hy').2 hA'
  have hgen : ∀ T ∈ TT, ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 →
        AnalyticAt ℝ (fun u' => (volume (fib (st T) (σ u'))).toReal) u := fun T hT =>
    generic_vol hC (st T) (hS T) (fun x hx => (measure_mono (hsub T hT x hx)).trans_lt (hfin x hx))
  choose! q hq1 hq2 using hgen
  have hco : ∀ g ∈ G', ∃ c : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x c ≠ 0) ∧
      ∀ x, MvPolynomial.eval x c ≠ 0 → volume {y | ev g x y = 0} = 0 := fun g hg =>
    fub_coeff g (Finset.mem_filter.1 hg).2
  choose! c hc1 hc2 using hco
  have hvol : ∀ x ∈ C, MvPolynomial.eval x (∏ g ∈ G', c g) ≠ 0 →
      (volume (A x)).toReal = ∑ T ∈ TT, (volume (fib (st T) x)).toReal := by
    intro x hx hne
    rw [map_prod, Finset.prod_ne_zero_iff] at hne
    have hU : volume (⋃ T ∈ TT, fib (st T) x) = ∑ T ∈ TT, volume (fib (st T) x) := by
      apply measure_biUnion_finset
      · intro T hT T' hT' hTT
        rw [Function.onFun, Set.disjoint_left]
        intro y hy hy'
        apply hTT
        have hTs := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
        have hTs' := Finset.mem_powerset.1 (Finset.mem_filter.1 hT').1
        ext g
        constructor
        · intro hg
          by_contra hg'
          have h1 := (hfib T x y).1 hy g (hTs hg)
          have h2 := (hfib T' x y).1 hy' g (hTs hg)
          rw [hin T g _ _ hg] at h1
          rw [hout T' g _ _ hg'] at h2
          linarith
        · intro hg
          by_contra hg'
          have h1 := (hfib T' x y).1 hy' g (hTs' hg)
          have h2 := (hfib T x y).1 hy g (hTs' hg)
          rw [hin T' g _ _ hg] at h1
          rw [hout T g _ _ hg'] at h2
          linarith
      · intro T _
        have : fib (st T) x = ⋂ g ∈ st T, {y | 0 < ev g x y} := by
          ext y
          simp [fib]
        rw [this]
        exact (isOpen_biInter_finset (fun g _ =>
          isOpen_lt continuous_const (fub_ev_cont g x))).measurableSet
    have hnull : volume (⋃ g ∈ G', {y | ev g x y = 0}) = 0 :=
      (measure_biUnion_null_iff G'.countable_toSet).2 (fun g hg => hc2 g hg x (hne g hg))
    have heq : volume (A x) = volume (⋃ T ∈ TT, fib (st T) x) := by
      apply le_antisymm
      · refine (measure_mono (t := (⋃ T ∈ TT, fib (st T) x) ∪ ⋃ g ∈ G', {y | ev g x y = 0}) ?_).trans
          ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
        intro y hy
        by_cases hz : ∃ g ∈ G', ev g x y = 0
        · right
          obtain ⟨g, hg, h0⟩ := hz
          exact Set.mem_biUnion hg h0
        · left
          push Not at hz
          have hyf : y ∈ fib (st (G'.filter (fun g => 0 < ev g x y))) x := by
            rw [hfib]
            intro g hg
            by_cases h : 0 < ev g x y
            · rw [hin _ g _ _ (Finset.mem_filter.2 ⟨hg, h⟩)]
              exact h
            · rw [hout _ g _ _ (fun h' => h (Finset.mem_filter.1 h').2)]
              exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) (hz g hg))
          refine Set.mem_biUnion (x := G'.filter (fun g => 0 < ev g x y)) ?_ hyf
          exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), x, hx, y, hyf, hy⟩
      · exact measure_mono (Set.iUnion₂_subset (fun T hT => hsub T hT x hx))
    rw [heq, hU, ENNReal.toReal_sum]
    intro T hT
    exact ((measure_mono (hsub T hT x hx)).trans_lt (hfin x hx)).ne
  refine ⟨(∏ T ∈ TT, q T) * ∏ g ∈ G', c g, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    rcases cell_irred hC _ _ hcon with h1 | h1
    · obtain ⟨x, hx, hne⟩ := fub_prod hC TT q hq1
      exact hne (h1 x hx)
    · obtain ⟨x, hx, hne⟩ := fub_prod hC G' c hc1
      exact hne (h1 x hx)
  · intro u hu hne
    rw [map_mul] at hne
    have hne1 := left_ne_zero_of_mul hne
    have hne2 := right_ne_zero_of_mul hne
    rw [map_prod, Finset.prod_ne_zero_iff] at hne1
    have han : AnalyticAt ℝ (fun u' => ∑ T ∈ TT, (volume (fib (st T) (σ u'))).toReal) u :=
      Finset.analyticAt_fun_sum _ (fun T hT => hq2 T hT u hu (hne1 T hT))
    refine han.congr ?_
    have hcont : ContinuousAt (fun u => MvPolynomial.eval (σ u) (∏ g ∈ G', c g)) u :=
      (MvPolynomial.continuous_eval _).continuousAt.comp (hC.an u hu).continuousAt
    filter_upwards [hcont.eventually_ne hne2, hC.openΩ.mem_nhds hu] with v hv hvΩ
    exact (hvol (σ v) (hC.maps v hvΩ) hv).symm

theorem fub_vol_region {n : ℕ} (h : Space n → ℝ) (hh : Integrable h) :
    volume {y : Fin (n + 1) → ℝ | 0 < y 0 ∧ y 0 < h (fun j => y j.succ)} =
      ∫⁻ y, ENNReal.ofReal (h y) := by
  rw [fub_volume]
  have := volume_regionBetween_eq_lintegral (μ := (volume : Measure (Space n))) (s := Set.univ)
    (f := fun _ => 0) (g := h) aemeasurable_const hh.aemeasurable.restrict MeasurableSet.univ
  rw [Measure.restrict_univ] at this
  simp only [Pi.sub_apply, sub_zero] at this
  rw [← this, Measure.volume_eq_prod]
  congr 1
  ext z
  simp [regionBetween]

theorem generic_int {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {n : ℕ} (f : Space k → Space n → ℝ)
    (hsa : IsSemialg {z : (Fin k ⊕ Option (Fin n)) → ℝ |
        z (.inr none) = f (fun i => z (.inl i)) (fun j => z (.inr (some j)))})
    (hint : ∀ x, Integrable (f x)) :
    ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 →
        AnalyticAt ℝ (fun u' => ∫ y, f (σ u') y) u := by
  classical
  have key : ∀ ε : ℝ, ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 →
        AnalyticAt ℝ (fun u' => (∫⁻ y, ENNReal.ofReal (ε * f (σ u') y)).toReal) u := by
    intro ε
    obtain ⟨G, hG⟩ := fub_region f hsa ε
    have hv : ∀ x, volume {y : Fin (n + 1) → ℝ | 0 < y 0 ∧ y 0 < ε * f x (fun j => y j.succ)} =
        ∫⁻ y, ENNReal.ofReal (ε * f x y) := fun x =>
      fub_vol_region (fun y => ε * f x y) ((hint x).const_mul ε)
    have := fub_vol hC (G.image (fubSplit k (n + 1)))
      (fun x => {y : Fin (n + 1) → ℝ | 0 < y 0 ∧ y 0 < ε * f x (fun j => y j.succ)}) (by
        intro x y x' y' hxy
        have := hG (Fin.addCases x y) (Fin.addCases x' y') (fun g hg => by
          have := hxy _ (Finset.mem_image_of_mem _ hg)
          rwa [fub_ev_split, fub_ev_split] at this)
        simp only [Fin.addCases_left, Fin.addCases_right] at this
        exact this) (by
        intro x _
        rw [hv]
        exact ((hint x).const_mul ε).lintegral_lt_top)
    simpa only [hv] using this
  obtain ⟨q1, h1, h1'⟩ := key 1
  obtain ⟨q2, h2, h2'⟩ := key (-1)
  refine ⟨q1 * q2, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    rcases cell_irred hC _ _ hcon with h | h
    · obtain ⟨x, hx, hne⟩ := h1
      exact hne (h x hx)
    · obtain ⟨x, hx, hne⟩ := h2
      exact hne (h x hx)
  · intro u hu hne
    rw [map_mul] at hne
    have := (h1' u hu (left_ne_zero_of_mul hne)).sub (h2' u hu (right_ne_zero_of_mul hne))
    refine this.congr (Filter.Eventually.of_forall (fun v => ?_))
    simp only [Pi.sub_apply]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint (σ v))]
    simp only [one_mul, neg_mul]
end Sol244419
namespace Sol244419
open Set

theorem asm_univ {ι : Type} : IsSemialg (Set.univ : Set (ι → ℝ)) := by
  have := IsSemialg.pos (ι := ι) 1
  simpa using this
theorem asm_inter {ι : Type} {S T : Set (ι → ℝ)} (hS : IsSemialg S) (hT : IsSemialg T) :
    IsSemialg (S ∩ T) := by
  have := IsSemialg.compl _ (IsSemialg.union _ _ (IsSemialg.compl _ hS) (IsSemialg.compl _ hT))
  simpa [Set.compl_union] using this
theorem asm_empty {ι : Type} : IsSemialg (∅ : Set (ι → ℝ)) := by
  simpa using IsSemialg.compl _ (asm_univ (ι := ι))
theorem asm_diff {ι : Type} {S T : Set (ι → ℝ)} (hS : IsSemialg S) (hT : IsSemialg T) :
    IsSemialg (S \ T) := asm_inter hS (IsSemialg.compl _ hT)
theorem asm_ne {ι : Type} (q : MvPolynomial ι ℝ) :
    IsSemialg {x | MvPolynomial.eval x q ≠ 0} := by
  have := IsSemialg.union _ _ (IsSemialg.pos q) (IsSemialg.pos (-q))
  convert this using 1
  ext x
  simp only [mem_setOf_eq, mem_union, map_neg]
  constructor
  · intro h; rcases lt_or_gt_of_ne h with h | h
    · right; linarith
    · left; exact h
  · rintro (h | h) h0 <;> rw [h0] at h <;> simp at h
theorem asm_sUnion {ι : Type} {𝒜 : Set (Set (ι → ℝ))} (hf : 𝒜.Finite)
    (h : ∀ A ∈ 𝒜, IsSemialg A) : IsSemialg (⋃₀ 𝒜) := by
  induction 𝒜, hf using Set.Finite.induction_on with
  | empty => simpa using asm_empty
  | @insert a s _ _ ih =>
    rw [sUnion_insert]
    exact IsSemialg.union _ _ (h _ (mem_insert _ _)) (ih fun A hA => h A (mem_insert_of_mem _ hA))
theorem asm_sign {ι : Type} (q : MvPolynomial ι ℝ) (x₀ : ι → ℝ) :
    IsSemialg {x | QE.rsign (MvPolynomial.eval x₀ q) = QE.rsign (MvPolynomial.eval x q)} := by
  rcases lt_trichotomy (MvPolynomial.eval x₀ q) 0 with h | h | h
  · convert IsSemialg.pos (-q) using 1
    ext x
    simp only [mem_setOf_eq, map_neg, QE.rsign_neg h]
    rw [eq_comm, QE.rsign_eq_neg_one_iff]
    constructor <;> intro h <;> linarith
  · convert IsSemialg.compl _ (asm_ne q) using 1
    ext x
    simp only [mem_setOf_eq, h, QE.rsign_zero, mem_compl_iff, not_not]
    rw [eq_comm, QE.rsign_eq_zero_iff]
  · convert IsSemialg.pos q using 1
    ext x
    simp only [mem_setOf_eq, QE.rsign_pos h]
    rw [eq_comm, QE.rsign_eq_one_iff]
theorem asm_cls {k : ℕ} (G : Finset (MvPolynomial (Fin k) ℝ)) (x : Fin k → ℝ) :
    IsSemialg (cls G x) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    convert asm_univ (ι := Fin k) using 1
    ext y; simp [cls, SgnEq]
  | insert g s _ ih =>
    convert asm_inter (asm_sign g x) ih using 1
    ext y; simp [cls, SgnEq]
theorem asm_cls_finite {k : ℕ} (G : Finset (MvPolynomial (Fin k) ℝ)) :
    (Set.range (cls G)).Finite := by
  have h1 : (Set.univ.pi fun _ : G => ({-1, 0, 1} : Set ℤ)).Finite :=
    Set.Finite.pi fun _ => by simp
  refine (h1.image fun v => {y | ∀ g : G, v g = QE.rsign (MvPolynomial.eval y g.1)}).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun g => QE.rsign (MvPolynomial.eval x g.1), ?_, ?_⟩
  · intro g _
    dsimp only
    unfold QE.rsign
    split_ifs <;> simp
  · ext y; simp [cls, SgnEq]
theorem cls_self {k : ℕ} (G : Finset (MvPolynomial (Fin k) ℝ)) (x : Fin k → ℝ) : x ∈ cls G x :=
  fun _ _ => rfl
theorem cls_eq {k : ℕ} {G : Finset (MvPolynomial (Fin k) ℝ)} {x y : Fin k → ℝ} (h : y ∈ cls G x) :
    cls G x = cls G y := by
  ext z
  exact ⟨fun hz g hg => (h g hg).symm.trans (hz g hg), fun hz g hg => (h g hg).trans (hz g hg)⟩
theorem asm_of_semialg {k : ℕ} {P : (Fin k → ℝ) → Prop} (h : QE.Semialg k P) :
    IsSemialg {x | P x} := by
  obtain ⟨G, hG⟩ := h
  have : {x | P x} = ⋃₀ {c ∈ Set.range (cls G) | c ⊆ {x | P x}} := by
    ext x
    constructor
    · intro hx
      exact ⟨cls G x, ⟨⟨x, rfl⟩, fun y hy => (hG x y hy).mp hx⟩, cls_self G x⟩
    · rintro ⟨c, ⟨_, hc⟩, hxc⟩; exact hc hxc
  rw [this]
  refine asm_sUnion ((asm_cls_finite G).subset (sep_subset _ _)) ?_
  rintro _ ⟨⟨x, rfl⟩, _⟩
  exact asm_cls G x
theorem asm_to_semialg {k : ℕ} {Z : Set (Fin k → ℝ)} (h : IsSemialg Z) :
    QE.Semialg k (fun x => x ∈ Z) := by
  induction h with
  | pos p => exact QE.semialg_pos p
  | compl S _ ih => exact QE.semialg_not ih
  | union S T _ _ h1 h2 =>
    refine QE.semialg_congr ?_ (QE.semialg_not (QE.semialg_and (QE.semialg_not h1) (QE.semialg_not h2)))
    intro x; simp only [mem_union]; tauto
theorem asm_comp {k k' : ℕ} (f : Fin k → Fin k') {P : (Fin k → ℝ) → Prop} (h : QE.Semialg k P) :
    QE.Semialg k' (fun z => P (z ∘ f)) := by
  classical
  obtain ⟨G, hG⟩ := h
  refine ⟨G.image (MvPolynomial.rename f), fun x y hxy => hG _ _ fun g hg => ?_⟩
  have := hxy _ (Finset.mem_image_of_mem _ hg)
  rwa [MvPolynomial.eval_rename, MvPolynomial.eval_rename] at this
theorem asm_closure {k : ℕ} {Z : Set (Fin k → ℝ)} (h : IsSemialg Z) : IsSemialg (closure Z) := by
  have hZ := asm_to_semialg h
  have h1 : QE.Semialg (1 + k) (fun w => ∃ z : Fin k → ℝ, z ∈ Z ∧
      ∀ i, 0 < (w (Fin.castAdd k 0)) ^ 2 - (w (Fin.natAdd 1 i) - z i) ^ 2) := by
    refine QE.semialg_exists_vec k (fun z w => z ∈ Z ∧
      ∀ i, 0 < (w (Fin.castAdd k 0)) ^ 2 - (w (Fin.natAdd 1 i) - z i) ^ 2) ?_
    refine QE.semialg_and (asm_comp (Fin.castAdd (1 + k)) hZ) (QE.semialg_forall_fin fun i => ?_)
    have := QE.semialg_pos (k := k + (1 + k)) (MvPolynomial.X (Fin.natAdd k (Fin.castAdd k 0)) ^ 2 -
      (MvPolynomial.X (Fin.natAdd k (Fin.natAdd 1 i)) - MvPolynomial.X (Fin.castAdd (1 + k) i)) ^ 2)
    simpa using this
  have h2 : QE.Semialg (1 + k) (fun w => 0 < w (Fin.castAdd k 0) → ∃ z : Fin k → ℝ, z ∈ Z ∧
      ∀ i, 0 < (w (Fin.castAdd k 0)) ^ 2 - (w (Fin.natAdd 1 i) - z i) ^ 2) := by
    refine QE.semialg_imp ?_ h1
    simpa using QE.semialg_pos (k := 1 + k) (MvPolynomial.X (Fin.castAdd k 0))
  have h3 := asm_of_semialg (QE.semialg_forall_vec 1 (fun (ε : Fin 1 → ℝ) (x : Fin k → ℝ) => 0 < ε 0 →
    ∃ z : Fin k → ℝ, z ∈ Z ∧ ∀ i, 0 < (ε 0) ^ 2 - (x i - z i) ^ 2) h2)
  convert h3 using 1
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro hx ε hε
    obtain ⟨z, hz, hd⟩ := hx (ε 0) hε
    refine ⟨z, hz, fun i => ?_⟩
    have := (dist_pi_lt_iff hε).mp hd i
    rw [Real.dist_eq] at this
    have := sq_lt_sq' (abs_lt.mp this).1 (abs_lt.mp this).2
    linarith
  · intro hx ε hε
    obtain ⟨z, hz, hd⟩ := hx (fun _ => ε) hε
    refine ⟨z, hz, (dist_pi_lt_iff hε).mpr fun i => ?_⟩
    have := hd i
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
theorem asm_common {k : ℕ} {𝒜 : Set (Set (Fin k → ℝ))} (hf : 𝒜.Finite)
    (h : ∀ A ∈ 𝒜, IsSemialg A) : ∃ G : Finset (MvPolynomial (Fin k) ℝ),
      ∀ A ∈ 𝒜, ∀ x y, SgnEq G x y → (x ∈ A ↔ y ∈ A) := by
  classical
  induction 𝒜, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨G, hG⟩ := ih fun A hA => h A (mem_insert_of_mem _ hA)
    obtain ⟨G', hG'⟩ := asm_to_semialg (h a (mem_insert _ _))
    refine ⟨G ∪ G', fun A hA x y hxy => ?_⟩
    rcases hA with rfl | hA
    · exact hG' x y fun g hg => hxy g (Finset.mem_union_right _ hg)
    · exact hG A hA x y fun g hg => hxy g (Finset.mem_union_left _ hg)
end Sol244419
namespace Sol244419
open Set

theorem asm_comp_facts {k : ℕ} {O : Set (Fin k → ℝ)} (hO : IsSemialg O) :
    (Set.range fun x : O => connectedComponentIn O x.1).Finite ∧
    (∀ x ∈ O, IsSemialg (connectedComponentIn O x)) := by
  obtain ⟨G₀, hG₀⟩ := asm_to_semialg hO
  obtain ⟨G, hGG, hG⟩ := cad k G₀
  have hsub : ∀ y ∈ O, cls G y ⊆ O := fun y hy z hz =>
    (hG₀ y z fun g hg => hz g (hGG hg)).mp hy
  have hconn : ∀ y, IsPreconnected (cls G y) := fun y => by
    obtain ⟨d, ι, Ω, σ, h⟩ := hG y
    exact h.conn.isPreconnected
  have key : ∀ x ∈ O, connectedComponentIn O x =
      ⋃₀ {c ∈ Set.range (cls G) | c ⊆ connectedComponentIn O x} := by
    intro x hx
    ext y
    constructor
    · intro hy
      refine ⟨cls G y, ⟨⟨y, rfl⟩, ?_⟩, cls_self G y⟩
      rw [connectedComponentIn_eq hy]
      exact (hconn y).subset_connectedComponentIn (cls_self G y)
        (hsub y (connectedComponentIn_subset _ _ hy))
    · rintro ⟨c, ⟨_, hc⟩, hyc⟩; exact hc hyc
  constructor
  · refine (((asm_cls_finite G).powerset).image sUnion).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, sep_subset _ _, (key x.1 x.2).symm⟩
  · intro x hx
    rw [key x hx]
    refine asm_sUnion ((asm_cls_finite G).subset (sep_subset _ _)) ?_
    rintro _ ⟨⟨y, rfl⟩, _⟩
    exact asm_cls G y

theorem asm_comp_closed {k : ℕ} {O : Set (Fin k → ℝ)} {x y : Fin k → ℝ} (hx : x ∈ O)
    (hy : y ∈ O) (h : y ∈ closure (connectedComponentIn O x)) : y ∈ connectedComponentIn O x := by
  have h1 : IsPreconnected (closure (connectedComponentIn O x) ∩ O) :=
    isPreconnected_connectedComponentIn.subset_closure
      (fun z hz => ⟨subset_closure hz, connectedComponentIn_subset _ _ hz⟩) inter_subset_left
  exact h1.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩
    inter_subset_right ⟨h, hy⟩

theorem asm_comp_open {k : ℕ} {O : Set (Fin k → ℝ)} (hO : IsSemialg O) {x : Fin k → ℝ}
    (hx : x ∈ O) : ∃ W, IsOpen W ∧ connectedComponentIn O x = O ∩ W := by
  let T := {A ∈ (Set.range fun x : O => connectedComponentIn O x.1) | A ≠ connectedComponentIn O x}
  have hT : T.Finite := (asm_comp_facts hO).1.subset (sep_subset _ _)
  refine ⟨(⋃ A ∈ T, closure A)ᶜ, (hT.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl, ?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro A ⟨⟨z, rfl⟩, hA⟩ hyA
    have := asm_comp_closed z.2 (connectedComponentIn_subset _ _ hy) hyA
    exact hA ((connectedComponentIn_eq this).trans (connectedComponentIn_eq hy).symm)
  · rintro ⟨hyO, hy⟩
    by_contra hne
    apply hy
    simp only [mem_iUnion]
    refine ⟨connectedComponentIn O y, ⟨⟨⟨y, hyO⟩, rfl⟩, fun h => hne ?_⟩,
      subset_closure (mem_connectedComponentIn hyO)⟩
    rw [← h]; exact mem_connectedComponentIn hyO

theorem asm_chart {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) {W : Set (Fin k → ℝ)} (hW : IsOpen W)
    (hconn : IsConnected (C ∩ W)) (hsa : IsSemialg (C ∩ W)) : Stratum (C ∩ W) d := by
  have hd : d ≤ k := by simpa using Fintype.card_le_of_injective ι hC.inj
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin d => Fin.castLE hd i) ι
    (Fin.castLE_injective hd) hC.inj
  let φ : (Fin k → ℝ) → Fin k → ℝ := fun y j =>
    if (j : ℕ) < d then y (e j) else y (e j) - σ (fun i => y (ι i)) (e j)
  let ψ : (Fin k → ℝ) → Fin k → ℝ := fun z i =>
    if ((e.symm i : Fin k) : ℕ) < d then z (e.symm i) else
      z (e.symm i) + σ (fun i => z (Fin.castLE hd i)) i
  have hφ1 : ∀ y, (fun i => φ y (Fin.castLE hd i)) = fun i => y (ι i) := by
    intro y; ext i; simp [φ, he]
  have hψ1 : ∀ z, (fun i => ψ z (ι i)) = fun i => z (Fin.castLE hd i) := by
    intro z; ext i
    have : e.symm (ι i) = Fin.castLE hd i := by rw [← he i]; simp
    simp [ψ, this]
  have hψφ : ∀ y, ψ (φ y) = y := by
    intro y; ext i
    show (if _ then _ else _) = _
    rw [hφ1]
    by_cases h : ((e.symm i : Fin k) : ℕ) < d <;> simp [φ, h]
  have hφψ : ∀ z, φ (ψ z) = z := by
    intro z; ext j
    show (if _ then _ else _) = _
    rw [hψ1]
    by_cases h : (j : ℕ) < d <;> simp [ψ, h]
  let U₀ : Set (Fin k → ℝ) := (fun y : Fin k → ℝ => fun i => y (ι i)) ⁻¹' Ω
  let V₀ : Set (Fin k → ℝ) := (fun y : Fin k → ℝ => fun i : Fin d => y (Fin.castLE hd i)) ⁻¹' Ω
  have hU₀ : IsOpen U₀ := hC.openΩ.preimage (by fun_prop)
  have hV₀ : IsOpen V₀ := hC.openΩ.preimage (by fun_prop)
  have hproj : ∀ (τ : Fin d → Fin k) (x : Fin k → ℝ),
      AnalyticAt ℝ (fun y : Fin k → ℝ => fun i => y (τ i)) x := by
    intro τ x
    exact AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (τ i)).analyticAt x
  have hcoord : ∀ (i : Fin k) (x : Fin k → ℝ), AnalyticAt ℝ (fun y : Fin k → ℝ => y i) x :=
    fun i x => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).analyticAt x
  have hσi : ∀ u ∈ Ω, ∀ i, AnalyticAt ℝ (fun u => σ u i) u := fun u hu i =>
    (analyticAt_pi_iff.1 (hC.an u hu)) i
  have hφa : AnalyticOnNhd ℝ φ U₀ := by
    intro y hy
    refine AnalyticAt.pi fun j => ?_
    by_cases h : (j : ℕ) < d
    · simp only [h, if_true]; exact hcoord _ _
    · simp only [h, if_false]
      exact (hcoord _ _).sub (AnalyticAt.comp' (g := fun u => σ u (e j)) (hσi _ hy _) (hproj ι y))
  have hψa : AnalyticOnNhd ℝ ψ V₀ := by
    intro z hz
    refine AnalyticAt.pi fun i => ?_
    by_cases h : ((e.symm i : Fin k) : ℕ) < d
    · simp only [h, if_true]; exact hcoord _ _
    · simp only [h, if_false]
      exact (hcoord _ _).add (AnalyticAt.comp' (g := fun u => σ u i) (hσi _ hz _) (hproj _ z))
  refine ⟨hd, hconn, hsa, fun x hx => ⟨U₀ ∩ W, V₀ ∩ ψ ⁻¹' W, φ, ψ, hU₀.inter hW,
    ⟨(hC.coord x hx.1).1, hx.2⟩, hψa.continuousOn.isOpen_inter_preimage hV₀ hW,
    hφa.mono inter_subset_left, hψa.mono inter_subset_left, ?_, ?_, ?_⟩⟩
  · rintro y ⟨hy, hyW⟩
    refine ⟨⟨?_, ?_⟩, hψφ y⟩
    · show (fun i => φ y (Fin.castLE hd i)) ∈ Ω
      rw [hφ1]; exact hy
    · show ψ (φ y) ∈ W
      rw [hψφ]; exact hyW
  · rintro z ⟨hz, hzW⟩
    refine ⟨⟨?_, hzW⟩, hφψ z⟩
    show (fun i => ψ z (ι i)) ∈ Ω
    rw [hψ1]; exact hz
  · rintro y ⟨hy, hyW⟩
    constructor
    · intro h j hj
      have := (hC.coord y h.1).2
      simp only [φ, not_lt.mpr hj, if_false, this, sub_self]
    · intro h
      refine ⟨?_, hyW⟩
      have : σ (fun i => y (ι i)) = y := by
        ext i
        obtain ⟨j, rfl⟩ := e.surjective i
        by_cases hj : (j : ℕ) < d
        · have h2 : e j = ι ⟨j, hj⟩ := by rw [← he ⟨j, hj⟩]; rfl
          rw [h2]; exact hC.sec _ hy _
        · have := h j (not_lt.mp hj)
          simp only [φ, hj, if_false] at this
          linarith
      rw [← this]; exact hC.maps _ hy

theorem asm_piece {k d : ℕ} {C : Set (Fin k → ℝ)} {ι : Fin d → Fin k} {Ω : Set (Fin d → ℝ)}
    {σ : (Fin d → ℝ) → Fin k → ℝ} (hC : IsCell C d ι Ω σ) (F : Space k → ℝ) {S : Set (Space k)}
    (hS : S ⊆ C) (h : ∀ x ∈ S, AnalyticAt ℝ (fun u => F (σ u)) (fun i => x (ι i))) :
    LogAnalyticPiece S F := by
  refine Algebra.subset_adjoin (Or.inl ?_)
  intro x
  have hproj : ∀ x : Fin k → ℝ, AnalyticAt ℝ (fun y : Fin k → ℝ => fun i => y (ι i)) x := fun x =>
    AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (ι i)).analyticAt x
  refine ⟨(fun y : Fin k → ℝ => fun i => y (ι i)) ⁻¹' {u | AnalyticAt ℝ (fun u => F (σ u)) u},
    fun y => F (σ fun i => y (ι i)), (isOpen_analyticAt ℝ _).preimage (by fun_prop), h x.1 x.2, ?_, ?_⟩
  · intro y hy
    exact AnalyticAt.comp' (g := fun u => F (σ u)) hy (hproj y)
  · intro y _
    simp only [(hC.coord y.1 (hS y.2)).2]
end Sol244419
namespace Sol244419
open Set

theorem asm_union {k d : ℕ} {A B : Set (Fin k → ℝ)} (hA : DimLT A d) (hB : DimLT B d) :
    DimLT (A ∪ B) d := by
  have : A ∪ B = ⋃ b : Bool, (if b then A else B) := by ext x; simp [or_comm]
  rw [this]
  exact dimLT_iUnion fun b => by cases b <;> simpa

/-- The function is analytic on cells off a small algebraic set. -/
def GenAn {k : ℕ} (F : Space k → ℝ) : Prop :=
  ∀ (d : ℕ) (C : Set (Fin k → ℝ)) (ι : Fin d → Fin k) (Ω : Set (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Fin k → ℝ), IsCell C d ι Ω σ →
    ∃ q : MvPolynomial (Fin k) ℝ, (∃ x ∈ C, MvPolynomial.eval x q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 → AnalyticAt ℝ (fun u' => F (σ u')) u

structure AsmState {k : ℕ} (F : Space k → ℝ) (e : ℕ) (Z : Set (Fin k → ℝ))
    (T : Set (Set (Fin k → ℝ) × ℕ)) : Prop where
  closed : IsClosed Z
  sa : IsSemialg Z
  dim : DimLT Z e
  fin : T.Finite
  strat : ∀ p ∈ T, Stratum p.1 p.2 ∧ LogAnalyticPiece p.1 F
  le : ∀ p ∈ T, e ≤ p.2
  disjZ : ∀ p ∈ T, Disjoint p.1 Z
  cover : ∀ x ∉ Z, ∃ p ∈ T, x ∈ p.1
  disj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint p.1 q.1
  front : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (p.1 ∩ closure q.1).Nonempty → p.1 ⊆ closure q.1 ∧ p.2 < q.2

theorem asm_step {k : ℕ} {F : Space k → ℝ} (hF : GenAn F) {e : ℕ} {Z : Set (Fin k → ℝ)}
    {T : Set (Set (Fin k → ℝ) × ℕ)} (h : AsmState F (e + 1) Z T) :
    ∃ Z' T', AsmState F e Z' T' := by
  classical
  obtain ⟨G₀, hG₀⟩ := asm_common (𝒜 := insert Z ((fun p : Set (Fin k → ℝ) × ℕ => closure p.1) '' T))
    ((h.fin.image _).insert _) (by
      rintro A (rfl | ⟨p, hp, rfl⟩)
      · exact h.sa
      · exact asm_closure (h.strat p hp).1.2.2.1)
  obtain ⟨G, hGG, hG⟩ := cad k G₀
  have hZ : ∀ x y, y ∈ cls G x → (x ∈ Z ↔ y ∈ Z) := fun x y hy =>
    hG₀ Z (mem_insert _ _) x y fun g hg => hy g (hGG hg)
  have hTc : ∀ p ∈ T, ∀ x y, y ∈ cls G x → (x ∈ closure p.1 ↔ y ∈ closure p.1) := fun p hp x y hy =>
    hG₀ _ (mem_insert_of_mem _ ⟨p, hp, rfl⟩) x y fun g hg => hy g (hGG hg)
  have hdata : ∀ x : Fin k → ℝ, ∃ (d : ℕ) (q : MvPolynomial (Fin k) ℝ), ∃ (ι : Fin d → Fin k)
      (Ω : Set (Fin d → ℝ)) (σ : (Fin d → ℝ) → Fin k → ℝ), IsCell (cls G x) d ι Ω σ ∧
      (∃ y ∈ cls G x, MvPolynomial.eval y q ≠ 0) ∧
      ∀ u ∈ Ω, MvPolynomial.eval (σ u) q ≠ 0 → AnalyticAt ℝ (fun u' => F (σ u')) u := by
    intro x
    obtain ⟨d, ι, Ω, σ, hC⟩ := hG x
    obtain ⟨q, h1, h2⟩ := hF d _ ι Ω σ hC
    exact ⟨d, q, ι, Ω, σ, hC, h1, h2⟩
  -- data indexed by classes
  let β := Set.range (cls G)
  haveI : Finite β := (asm_cls_finite G).to_subtype
  let rep : β → Fin k → ℝ := fun c => c.2.choose
  have hrep : ∀ c : β, cls G (rep c) = c.1 := fun c => c.2.choose_spec
  choose dd qq hcell using fun c : β => hdata (rep c)
  let mk : (Fin k → ℝ) → β := fun x => ⟨cls G x, x, rfl⟩
  have hmk : ∀ x, x ∈ (mk x).1 := cls_self G
  have huniq : ∀ (c : β) x, x ∈ c.1 → mk x = c := by
    rintro ⟨_, y, rfl⟩ x hx
    exact Subtype.ext (cls_eq hx).symm
  have hsaC : ∀ c : β, IsSemialg c.1 := by rintro ⟨_, y, rfl⟩; exact asm_cls G y
  have hcZ : ∀ c : β, ∀ x ∈ c.1, x ∈ Z → c.1 ⊆ Z := by
    rintro ⟨_, y, rfl⟩ x hx hxZ z hz
    exact (hZ y z hz).mp ((hZ y x hx).mpr hxZ)
  have hddim : ∀ c : β, c.1 ⊆ Z → dd c ≤ e := by
    intro c hc
    obtain ⟨ι, Ω, σ, hC, -⟩ := hcell c
    rw [hrep] at hC
    exact Nat.lt_succ_iff.mp (cell_lt_of_dimLT hC (dimLT_mono hc h.dim))
  let good : β → Prop := fun c => c.1 ⊆ Z ∧ dd c = e
  let W : β → Set (Fin k → ℝ) := fun c =>
    (closure (Z \ c.1))ᶜ ∩ {x | MvPolynomial.eval x (qq c) ≠ 0}
  have hWo : ∀ c, IsOpen (W c) := fun c => isClosed_closure.isOpen_compl.inter
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  let O : β → Set (Fin k → ℝ) := fun c => c.1 ∩ W c
  have hOsa : ∀ c, IsSemialg (O c) := fun c => asm_inter (hsaC c)
    (asm_inter (IsSemialg.compl _ (asm_closure (asm_diff h.sa (hsaC c)))) (asm_ne _))
  let Z' : Set (Fin k → ℝ) := Z \ ⋃₀ {A | ∃ c, good c ∧ A = O c}
  have hZ'Z : Z' ⊆ Z := diff_subset
  have hOZ' : ∀ c, good c → Disjoint (O c) Z' := fun c hc =>
    Set.disjoint_left.mpr fun x hx hx' => hx'.2 ⟨O c, ⟨c, hc, rfl⟩, hx⟩
  let T' : Set (Set (Fin k → ℝ) × ℕ) :=
    T ∪ {p | ∃ c, good c ∧ ∃ x ∈ O c, p = (connectedComponentIn (O c) x, e)}
  have hclosedC : ∀ c c' : β, c ≠ c' → c'.1 ⊆ Z → ∀ x ∈ O c, x ∉ closure c'.1 := by
    intro c c' hcc' hc' x hx hx'
    have hsub : c'.1 ⊆ Z \ c.1 := fun y hy =>
      ⟨hc' hy, fun hy' => hcc' ((huniq c y hy').symm.trans (huniq c' y hy))⟩
    exact hx.2.1 (closure_mono hsub hx')
  refine ⟨Z', T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- closed
    have : Z' = Z ∩ ⋂ c : {c : β // good c}, (W c.1)ᶜ := by
      ext x
      simp only [Z', mem_diff, mem_sUnion, mem_setOf_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hx, hn⟩
        refine ⟨hx, fun c hxW => ?_⟩
        by_cases hxc : x ∈ c.1.1
        · exact hn ⟨O c.1, ⟨c.1, c.2, rfl⟩, hxc, hxW⟩
        · exact hxW.1 (subset_closure ⟨hx, hxc⟩)
      · rintro ⟨hx, hn⟩
        refine ⟨hx, ?_⟩
        rintro ⟨_, ⟨c, hc, rfl⟩, hxO⟩
        exact hn ⟨c, hc⟩ hxO.2
    rw [this]
    exact h.closed.inter (isClosed_iInter fun c => (hWo c.1).isClosed_compl)
  · -- semialgebraic
    refine asm_diff h.sa (asm_sUnion ?_ ?_)
    · refine (Set.finite_range O).subset ?_
      rintro _ ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
    · rintro _ ⟨c, _, rfl⟩; exact hOsa c
  · -- dimension
    let B : β → Set (Fin k → ℝ) := fun c =>
      if c.1 ⊆ Z then (if dd c < e then c.1 else closure c.1 ∩ {x | MvPolynomial.eval x (qq c) = 0}) ∪
        (closure c.1 \ c.1) else ∅
    refine dimLT_mono (Z' := (⋃ c, B c)) ?_ (dimLT_iUnion fun c => ?_)
    · rintro x ⟨hxZ, hxO⟩
      have hcZ' : (mk x).1 ⊆ Z := hcZ (mk x) x (hmk x) hxZ
      by_cases hlt : dd (mk x) < e
      · refine mem_iUnion.mpr ⟨mk x, ?_⟩
        simp only [B, if_pos hcZ', if_pos hlt]
        exact Or.inl (hmk x)
      · have hg : good (mk x) := ⟨hcZ', le_antisymm (hddim _ hcZ') (not_lt.mp hlt)⟩
        have hnW : x ∉ W (mk x) := fun hw => hxO ⟨_, ⟨mk x, hg, rfl⟩, hmk x, hw⟩
        by_cases hq : MvPolynomial.eval x (qq (mk x)) = 0
        · refine mem_iUnion.mpr ⟨mk x, ?_⟩
          simp only [B, if_pos hcZ', if_neg hlt]
          exact Or.inl ⟨subset_closure (hmk x), hq⟩
        · have hx2 : x ∈ closure (Z \ (mk x).1) := by
            by_contra hc; exact hnW ⟨hc, hq⟩
          have hsub : Z \ (mk x).1 ⊆ ⋃ c : {c : β // c.1 ⊆ Z ∧ c ≠ mk x}, c.1.1 := by
            rintro y ⟨hyZ, hy⟩
            refine mem_iUnion.mpr ⟨⟨mk y, hcZ (mk y) y (hmk y) hyZ, fun h => hy ?_⟩, hmk y⟩
            rw [← h]; exact hmk y
          have hx3 := closure_mono hsub hx2
          rw [closure_iUnion_of_finite] at hx3
          obtain ⟨⟨c, hc1, hc2⟩, hxc⟩ := mem_iUnion.mp hx3
          refine mem_iUnion.mpr ⟨c, ?_⟩
          simp only [B, if_pos hc1]
          exact Or.inr ⟨hxc, fun hxc' => hc2 (huniq c x hxc').symm⟩
    · by_cases hc : c.1 ⊆ Z
      · obtain ⟨ι, Ω, σ, hC, hq, -⟩ := hcell c
        have hle := hddim c hc
        simp only [B, if_pos hc]
        refine asm_union ?_ ?_
        · by_cases hlt : dd c < e
          · rw [if_pos hlt]
            rw [hrep] at hC
            exact dimLT_le hlt hC.growth
          · rw [if_neg hlt]
            have := cell_zero hC (qq c) hq
            rw [hrep] at this
            exact dimLT_le hle this
        · have := cell_frontier hC
          rw [hrep] at this
          exact dimLT_le hle this
      · simp only [B, if_neg hc]
        refine ⟨0, fun K => ?_⟩
        have : Sol244419.hdim (∅ : Set (Fin k → ℝ)) K = 0 := by
          unfold Sol244419.hdim
          exact Module.finrank_zero_of_subsingleton
        simp [this]
  · -- finite
    refine h.fin.union ?_
    have : {p : Set (Fin k → ℝ) × ℕ | ∃ c, good c ∧ ∃ x ∈ O c, p = (connectedComponentIn (O c) x, e)} ⊆
        ⋃ c : β, (fun S => (S, e)) '' (Set.range fun x : O c => connectedComponentIn (O c) x.1) := by
      rintro _ ⟨c, _, x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨c, _, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    exact (Set.finite_iUnion fun c => ((asm_comp_facts (hOsa c)).1.image _)).subset this
  · -- strata
    rintro p (hp | ⟨c, ⟨hc, hce⟩, x, hx, rfl⟩)
    · exact h.strat p hp
    · obtain ⟨W', hW', hS⟩ := asm_comp_open (hOsa c) hx
      have hS' : connectedComponentIn (O c) x = c.1 ∩ (W c ∩ W') := by
        rw [hS, ← inter_assoc]
      obtain ⟨ι, Ω, σ, hC, hq, han⟩ := hcell c
      rw [hrep] at hC
      dsimp only
      constructor
      · rw [hS', ← hce]
        refine asm_chart hC ((hWo c).inter hW') ?_ ?_
        · rw [← hS']; exact isConnected_connectedComponentIn_iff.mpr hx
        · rw [← hS']; exact (asm_comp_facts (hOsa c)).2 x hx
      · refine asm_piece hC F ((connectedComponentIn_subset _ _).trans inter_subset_left) ?_
        intro y hy
        have hyO := connectedComponentIn_subset _ _ hy
        have h1 := hC.coord y hyO.1
        refine han _ h1.1 ?_
        rw [h1.2]; exact hyO.2.2
  · -- le
    rintro p (hp | ⟨c, _, x, hx, rfl⟩)
    · exact (Nat.le_succ e).trans (h.le p hp)
    · exact le_rfl
  · -- disjoint from Z'
    rintro p (hp | ⟨c, hc, x, hx, rfl⟩)
    · exact (h.disjZ p hp).mono_right hZ'Z
    · exact (hOZ' c hc).mono_left (connectedComponentIn_subset _ _)
  · -- cover
    intro x hx
    by_cases hxZ : x ∈ Z
    · have : x ∈ ⋃₀ {A | ∃ c, good c ∧ A = O c} := by
        by_contra hn; exact hx ⟨hxZ, hn⟩
      obtain ⟨_, ⟨c, hc, rfl⟩, hxO⟩ := this
      exact ⟨_, Or.inr ⟨c, hc, x, hxO, rfl⟩, mem_connectedComponentIn hxO⟩
    · obtain ⟨p, hp, hxp⟩ := h.cover x hxZ
      exact ⟨p, Or.inl hp, hxp⟩
  · -- pairwise disjoint
    rintro p (hp | ⟨c, hc, x, hx, rfl⟩) q (hq | ⟨c', hc', x', hx', rfl⟩) hpq
    · exact h.disj p hp q hq hpq
    · exact (h.disjZ p hp).mono_right (((connectedComponentIn_subset _ _).trans inter_subset_left).trans hc'.1)
    · exact ((h.disjZ q hq).mono_right
        (((connectedComponentIn_subset _ _).trans inter_subset_left).trans hc.1)).symm
    · refine Set.disjoint_left.mpr fun y hy hy' => hpq ?_
      have e1 : c = c' := (huniq c y (connectedComponentIn_subset _ _ hy).1).symm.trans
        (huniq c' y (connectedComponentIn_subset _ _ hy').1)
      subst e1
      rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy']
  · -- frontier
    rintro p (hp | ⟨c, hc, x, hx, rfl⟩) q (hq | ⟨c', hc', x', hx', rfl⟩) hpq ⟨y, hy, hy'⟩
    · exact h.front p hp q hq hpq ⟨y, hy, hy'⟩
    · exfalso
      have : closure (connectedComponentIn (O c') x') ⊆ Z :=
        h.closed.closure_subset_iff.mpr
          (((connectedComponentIn_subset _ _).trans inter_subset_left).trans hc'.1)
      exact Set.disjoint_left.mp (h.disjZ p hp) hy (this hy')
    · refine ⟨fun z hz => ?_, Nat.lt_of_succ_le (h.le q hq)⟩
      have hyc : y ∈ c.1 := (connectedComponentIn_subset _ _ hy).1
      have hzc : z ∈ c.1 := (connectedComponentIn_subset _ _ hz).1
      obtain ⟨_, w, rfl⟩ := c
      exact (hTc q hq w z hzc).mp ((hTc q hq w y hyc).mpr hy')
    · exfalso
      have hyO := connectedComponentIn_subset _ _ hy
      by_cases hcc : c = c'
      · subst hcc
        have := asm_comp_closed hx' hyO hy'
        apply hpq
        rw [connectedComponentIn_eq hy, connectedComponentIn_eq this]
      · exact hclosedC c c' hcc hc'.1 y hyO
          (closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hy')

theorem hasDecomposition_of_genAn {k : ℕ} {F : Space k → ℝ} (hF : GenAn F) : HasDecomposition F := by
  classical
  have h0 : AsmState F (k + 1) Set.univ ∅ := by
    refine ⟨isClosed_univ, asm_univ, ?_, finite_empty, by simp, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨G, -, hG⟩ := cad k ∅
    haveI : Finite (Set.range (cls G)) := (asm_cls_finite G).to_subtype
    refine dimLT_mono (Z' := ⋃ c : Set.range (cls G), c.1)
      (fun x _ => mem_iUnion.mpr ⟨⟨cls G x, x, rfl⟩, cls_self G x⟩) (dimLT_iUnion ?_)
    rintro ⟨_, x, rfl⟩
    obtain ⟨d, ι, Ω, σ, hC⟩ := hG x
    have hd : d ≤ k := by simpa using Fintype.card_le_of_injective ι hC.inj
    exact dimLT_le (Nat.succ_le_succ hd) hC.growth
  have h1 : ∀ j ≤ k + 1, ∃ Z T, AsmState F (k + 1 - j) Z T := by
    intro j
    induction j with
    | zero => intro _; exact ⟨_, _, h0⟩
    | succ j ih =>
      intro hj
      obtain ⟨Z, T, h⟩ := ih (by omega)
      have : k + 1 - j = (k + 1 - (j + 1)) + 1 := by omega
      rw [this] at h
      exact asm_step hF h
  obtain ⟨Z, T, h⟩ := h1 (k + 1) le_rfl
  rw [Nat.sub_self] at h
  have hZ : Z = ∅ := dimLT_zero h.dim
  haveI : Finite T := h.fin.to_subtype
  let e := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun i => (e i).1.1, fun i => (e i).1.2, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨p, hp, hx⟩ := h.cover x (by simp [hZ])
    refine ⟨e.symm ⟨p, hp⟩, by dsimp only; rw [Equiv.apply_symm_apply]; exact hx, fun i hi => ?_⟩
    rw [Equiv.eq_symm_apply]
    by_contra hne
    exact Set.disjoint_left.mp (h.disj _ (e i).2 p hp fun h => hne (Subtype.ext h)) hi hx
  · intro i; exact h.strat _ (e i).2
  · intro i j hij hne
    exact h.front _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h))) hne
end Sol244419

open OMA.S_mo_244419_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244419_c2.main) := by
  rintro ⟨m, n, f, hsa, hint, hnd⟩
  exact hnd (Sol244419.hasDecomposition_of_genAn fun d C ι Ω σ hC =>
    Sol244419.generic_int hC f hsa hint)
