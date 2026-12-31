import OMAStatements.S_mo_319724_c2

-- Problem: Singularities of rational quartic surfaces
-- Upstream: formal-conjectures statements/mo-319724-c2.lean:0 (declaration OMA.S_mo_319724_c2.main)
-- Credit: @huurou

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2
open scoped Classical
universe u
structure DerivCtx (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L] where
  D : Fin 2 → L → L
  D_add : ∀ r a b, D r (a + b) = D r a + D r b
  D_mul : ∀ r a b, D r (a * b) = D r a * b + a * D r b
  D_alg : ∀ r (c : K), D r (algebraMap K L c) = 0
def jac {K L : Type u} [Field K] [Field L] [Algebra K L] (ctx : DerivCtx K L) (a b : L) : L :=
  ctx.D 0 a * ctx.D 1 b - ctx.D 1 a * ctx.D 0 b
noncomputable def pd {K L : Type u} [Field K] [Field L] [Algebra K L]
    (G : MvPolynomial (Fin 3) K) (x : Fin 3 → L) (i : Fin 3) : L :=
  aeval x (pderiv i G)
def jPair {K L : Type u} [Field K] [Field L] [Algebra K L] (ctx : DerivCtx K L) (x : Fin 3 → L) : Fin 3 → L
  | 0 => jac ctx (x 1) (x 2)
  | 1 => jac ctx (x 2) (x 0)
  | 2 => jac ctx (x 0) (x 1)
noncomputable def omega {K L : Type u} [Field K] [Field L] [Algebra K L]
    (ctx : DerivCtx K L) (G : MvPolynomial (Fin 3) K) (x : Fin 3 → L) : L :=
  if pd G x 0 ≠ 0 then jPair ctx x 0 / pd G x 0
  else if pd G x 1 ≠ 0 then jPair ctx x 1 / pd G x 1
  else jPair ctx x 2 / pd G x 2
def det3 {R : Type*} [CommRing R] (J : Fin 3 → Fin 3 → R) : R :=
  J 0 0 * (J 1 1 * J 2 2 - J 1 2 * J 2 1) -
  J 0 1 * (J 1 0 * J 2 2 - J 1 2 * J 2 0) +
  J 0 2 * (J 1 0 * J 2 1 - J 1 1 * J 2 0)
structure ValCtx (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
    (Res : Type u) [Field Res] [Algebra K Res] extends DerivCtx K L where
  isInt : L → Prop
  v : L → WithTop ℤ
  isInt_iff : ∀ a, isInt a ↔ (0 : WithTop ℤ) ≤ v a
  v_zero : v 0 = ⊤
  v_eq_top : ∀ a, v a = ⊤ ↔ a = 0
  v_alg : ∀ (c : K), c ≠ 0 → v (algebraMap K L c) = 0
  v_neg : ∀ a, v (-a) = v a
  v_mul : ∀ a b, v (a * b) = v a + v b
  v_add_min : ∀ a b, min (v a) (v b) ≤ v (a + b)
  v_D : ∀ r a, isInt a → isInt (D r a)
  v_jac : ∀ a b, (1 : WithTop ℤ) ≤ v a → (1 : WithTop ℤ) ≤ v b → v a + v b ≤ v (jac toDerivCtx a b) + 1
  resEval : (x : Fin 3 → L) → (∀ k, isInt (x k)) → MvPolynomial (Fin 3) K →ₐ[K] Res
  resEval_eq_zero_iff : ∀ (x : Fin 3 → L) (hx : ∀ k, isInt (x k)) (P : MvPolynomial (Fin 3) K),
    resEval x hx P = 0 ↔ (1 : WithTop ℤ) ≤ v (aeval x P)
def SingSet {K : Type u} [Field K] (G : MvPolynomial (Fin 3) K) : Set (Fin 3 → K) :=
  {p | eval p G = 0 ∧ ∀ i : Fin 3, eval p (pderiv i G) = 0}
abbrev ChartChangeProp : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] (ctx : DerivCtx K L)
    (F : MvPolynomial (Fin 4) K), F.IsHomogeneous 4 →
    ∀ (j₁ j₂ : Fin 4) (y : Fin 4 → L), y j₁ ≠ 0 → y j₂ ≠ 0 →
      aeval y F = 0 → (∃ k : Fin 4, aeval y (pderiv k F) ≠ 0) →
      omega ctx (chart F j₁) (fun k => y (j₁.succAbove k) / y j₁) =
        omega ctx (chart F j₂) (fun k => y (j₂.succAbove k) / y j₂) ∨
      omega ctx (chart F j₁) (fun k => y (j₁.succAbove k) / y j₁) =
        -omega ctx (chart F j₂) (fun k => y (j₂.succAbove k) / y j₂)
abbrev LocalOmegaIsIntProp : Prop :=
  ∀ {K L Res : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Field Res] [Algebra K Res]
    (vc : ValCtx K L Res) (G : MvPolynomial (Fin 3) K),
    G.totalDegree ≤ 4 →
    ∀ (x : Fin 3 → L), (∀ k, vc.isInt (x k)) →
      aeval x G = 0 →
      (∃ i : Fin 3, pd G x i ≠ 0) →
      (∃ k : Fin 3, jPair vc.toDerivCtx x k ≠ 0) →
      (¬ ∃ p, multiplicityAt G p 4) →
      (¬ ∃ p, multiplicityAt G p 3) →
      (¬ Set.Infinite {p | orderAtLeast G p 2}) →
      (¬ ∃ p, multiplicityAt G p 2 ∧ ∃ i H, transform G p i H ∧ doubleLine H i) →
      (¬ ∃ p, multiplicityAt G p 2 ∧ ∃ i H, transform G p i H ∧
        ∃ q : Fin 3 → K, q i = 0 ∧ multiplicityAt H q 2 ∧
          ∃ k M, transform H q k M ∧ doubleLine M k) →
      vc.isInt (omega vc.toDerivCtx G x)
abbrev A1ConicProp : Prop :=
  ∀ {K L Res : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Field Res] [Algebra K Res]
    (vc : ValCtx K L Res) (G : MvPolynomial (Fin 3) K) (α c d : K),
    c ≠ 0 → orderAtLeast G 0 2 →
    G.homogeneousComponent 2 = X 0 ^ 2 + C α * X 0 * X 2 + C c * X 1 * X 2 + C d * X 2 ^ 2 →
    ∀ (x : Fin 3 → L), (∀ k, (1 : WithTop ℤ) ≤ vc.v (x k)) →
      aeval x G = 0 → (∃ i : Fin 3, pd G x i ≠ 0) → (∃ k : Fin 3, jPair vc.toDerivCtx x k ≠ 0) →
      vc.isInt (omega vc.toDerivCtx G x)
abbrev AnBinodeProp : Prop :=
  ∀ {K L Res : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Field Res] [Algebra K Res]
    (vc : ValCtx K L Res) (G : MvPolynomial (Fin 3) K),
    (SingSet G).Finite → orderAtLeast G 0 2 → G.homogeneousComponent 2 = X 0 * X 1 →
    ∀ (x : Fin 3 → L), (∀ k, (1 : WithTop ℤ) ≤ vc.v (x k)) →
      aeval x G = 0 → (∃ i : Fin 3, pd G x i ≠ 0) → (∃ k : Fin 3, jPair vc.toDerivCtx x k ≠ 0) →
      vc.isInt (omega vc.toDerivCtx G x)
abbrev DnProp : Prop :=
  ∀ {K L Res : Type u} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L] [Field Res] [Algebra K Res]
    (vc : ValCtx K L Res) (G : MvPolynomial (Fin 3) K)
    (b a : K) (q A0 A1 h3 h4 f g : MvPolynomial (Fin 3) K),
    b ≠ 0 → (SingSet G).Finite →
    G = X 0 ^ 2 * (1 + q) + X 0 * (A0 + X 1 * A1) +
        C b * X 2 * X 1 ^ 2 + X 1 ^ 2 * (C a * X 1 + X 2 * h3 + X 1 ^ 2 * h4) +
        X 1 * f + g →
    eval 0 q = 0 → eval 0 A1 = 0 → eval 0 h3 = 0 →
    (∀ m ∈ A0.support, m 0 = 0 ∧ m 1 = 0 ∧ 3 ≤ m 2) →
    (∀ m ∈ f.support, m 0 = 0 ∧ m 1 = 0 ∧ 4 ≤ m 2) →
    (∀ m ∈ g.support, m 0 = 0 ∧ m 1 = 0 ∧ 6 ≤ m 2) →
    (∀ m ∈ A1.support, m 0 = 0) →
    (∀ m ∈ h3.support, m 0 = 0) →
    (∀ m ∈ h4.support, m 0 = 0) →
    ∀ (x : Fin 3 → L), (∀ k, (1 : WithTop ℤ) ≤ vc.v (x k)) →
      aeval x G = 0 → (∃ i : Fin 3, pd G x i ≠ 0) → (∃ k : Fin 3, jPair vc.toDerivCtx x k ≠ 0) →
      vc.isInt (omega vc.toDerivCtx G x)
structure S4_Sec1Deps : Prop where
  nullstellensatz_localize :
    ∀ {K L Res : Type u} [Field K] [IsAlgClosed K]
      [Field L] [Algebra K L] [Field Res] [Algebra K Res]
      (vc : ValCtx K L Res) (S : Finset (MvPolynomial (Fin 3) K))
      (x : Fin 3 → L) (hx : ∀ k, vc.isInt (x k)),
      {p : Fin 3 → K | ∀ P ∈ S, eval p P = 0}.Finite →
      (∀ P ∈ S, vc.resEval x hx P = 0) →
      ∃ p : Fin 3 → K, (∀ P ∈ S, eval p P = 0) ∧
        ∀ k, (1 : WithTop ℤ) ≤ vc.v (x k - algebraMap K L (p k))
  quadric3_classify :
    ∀ {K : Type u} [Field K] [IsAlgClosed K] (Q : MvPolynomial (Fin 3) K),
      Q.IsHomogeneous 2 → Q ≠ 0 →
      (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧
        bind₁ (fun r => ∑ s : Fin 3, C (M r s) * X s) Q = X 0 ^ 2 + X 1 * X 2) ∨
      (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧
        bind₁ (fun r => ∑ s : Fin 3, C (M r s) * X s) Q = X 0 * X 1) ∨
      (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧
        bind₁ (fun r => ∑ s : Fin 3, C (M r s) * X s) Q = X 0 ^ 2)
  doubleLine_of_unode_dvd_cubic :
    ∀ {K : Type u} [Field K] [IsAlgClosed K]
      (G : MvPolynomial (Fin 3) K) (p : Fin 3 → K) (ℓ : MvPolynomial (Fin 3) K),
      ℓ.IsHomogeneous 1 → ℓ ≠ 0 →
      multiplicityAt G p 2 →
      (bind₁ (fun i => X i + C (p i)) G).homogeneousComponent 2 = ℓ ^ 2 →
      ℓ ∣ (bind₁ (fun i => X i + C (p i)) G).homogeneousComponent 3 →
      ∃ i H, transform G p i H ∧ doubleLine H i
end Mo319724Proof

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2
open scoped Classical
universe u
private abbrev P3 (K : Type u) [Field K] := MvPolynomial (Fin 3) K
private lemma S1_d0 {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) (r : Fin 2) : c.D r 0 = 0 := by simpa using c.D_alg r 0
private lemma S1_dd {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) (r : Fin 2) (a b : L) (hb : b ≠ 0) : c.D r (a / b) = (c.D r a * b - a * c.D r b) / b ^ 2 := by
  have h := c.D_mul r (a / b) b; rw [div_mul_cancel₀ a hb] at h; rw [eq_div_iff (pow_ne_zero 2 hb)]
  linear_combination b * h.symm - c.D r b * (mul_div_cancel₀ a hb)
private lemma S1_da {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) {n : ℕ} (r : Fin 2) (x : Fin n → L) (P : MvPolynomial (Fin n) K) :
    c.D r (aeval x P) = ∑ i : Fin n, aeval x (pderiv i P) * c.D r (x i) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [c.D_alg]
  | add p q hp hq => simp only [map_add, c.D_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hsp : ∑ i : Fin n, (aeval x p * aeval x (if i = j then (1 : MvPolynomial (Fin n) K) else 0) + x j * aeval x (pderiv i p)) * c.D r (x i) =
      (∑ i : Fin n, aeval x p * aeval x (if i = j then (1 : MvPolynomial (Fin n) K) else 0) * c.D r (x i)) + (∑ i : Fin n, x j * aeval x (pderiv i p) * c.D r (x i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsi : ∑ i : Fin n, (aeval x p * aeval x ((Pi.single i 1 : Fin n → MvPolynomial (Fin n) K) j) + x j * aeval x (pderiv i p)) * c.D r (x i) =
      ∑ i : Fin n, (aeval x p * aeval x (if i = j then (1 : MvPolynomial (Fin n) K) else 0) + x j * aeval x (pderiv i p)) * c.D r (x i) :=
      Finset.sum_congr rfl fun i _ => by rw [show (Pi.single i (1 : MvPolynomial (Fin n) K) : Fin n → MvPolynomial (Fin n) K) j = if i = j then 1 else 0 by by_cases h : i = j; subst h; simp; simp [h]]
    simp only [map_mul, aeval_X, c.D_mul, hp, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hsi, hsp, Finset.sum_mul, add_comm]; congr 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ j) h
    · exact Finset.sum_congr rfl fun _ _ => by ring
private lemma S1_jd {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) (a b d : L) (hd : d ≠ 0) :
    jac c (a / d) (b / d) = (d * jac c a b + a * jac c b d + b * jac c d a) / d ^ 3 := by
  simp only [jac, S1_dd _ _ _ _ hd]; field_simp [hd]; ring
private lemma S1_pmj {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) (G : P3 K) (x : Fin 3 → L) (hG : aeval x G = 0) (i k : Fin 3) :
    pd G x i * jPair c x k = pd G x k * jPair c x i := by
  have hd0 : pd G x 0 * c.D 0 (x 0) + pd G x 1 * c.D 0 (x 1) + pd G x 2 * c.D 0 (x 2) = 0 := by have := S1_da c 0 x G; rw [hG, S1_d0, Fin.sum_univ_three] at this; exact this.symm
  have hd1 : pd G x 0 * c.D 1 (x 0) + pd G x 1 * c.D 1 (x 1) + pd G x 2 * c.D 1 (x 2) = 0 := by have := S1_da c 1 x G; rw [hG, S1_d0, Fin.sum_univ_three] at this; exact this.symm
  fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jPair, jac]
  · linear_combination -c.D 1 (x 2) * hd0 + c.D 0 (x 2) * hd1
  · linear_combination c.D 1 (x 1) * hd0 - c.D 0 (x 1) * hd1
  · linear_combination c.D 1 (x 2) * hd0 - c.D 0 (x 2) * hd1
  · linear_combination -c.D 1 (x 0) * hd0 + c.D 0 (x 0) * hd1
  · linear_combination -c.D 1 (x 1) * hd0 + c.D 0 (x 1) * hd1
  · linear_combination c.D 1 (x 0) * hd0 - c.D 0 (x 0) * hd1
private lemma S1_oeq {K L : Type u} [Field K] [Field L] [Algebra K L] (c : DerivCtx K L) (G : P3 K) (x : Fin 3 → L) (hG : aeval x G = 0) (i : Fin 3) (hi : pd G x i ≠ 0) :
    omega c G x = jPair c x i / pd G x i := by
  unfold omega; split_ifs with h0 h1
  · rw [div_eq_div_iff h0 hi, mul_comm (jPair c x 0), mul_comm (jPair c x i)]; exact S1_pmj c G x hG i 0
  · rw [div_eq_div_iff h1 hi, mul_comm (jPair c x 1), mul_comm (jPair c x i)]; exact S1_pmj c G x hG i 1
  · have : i = 2 := by fin_cases i <;> simp_all
    subst this; rfl
private lemma S1_sm {n : ℕ} {K L : Type u} [Field K] [CommRing L] [Algebra K L] {F : MvPolynomial (Fin n) K} {d : ℕ} (hF : F.IsHomogeneous d) (t : L) (y : Fin n → L) :
    aeval (fun k => t * y k) F = t ^ d * aeval y F := by
  conv_lhs => rw [as_sum F]
  conv_rhs => rw [as_sum F]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ k : Fin n, m k = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF (mem_support_iff.mp hm)
  have hp : ∀ f : Fin n → L, (m.prod fun k e => f k ^ e) = ∏ k : Fin n, f k ^ m k := fun f => Finsupp.prod_fintype m (fun k e => f k ^ e) (fun _ => pow_zero _)
  simp only [aeval_monomial]; rw [hp (fun k => t * y k), hp y]; simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]; rw [mul_left_comm]
private lemma S1_eu {K : Type u} [Field K] {F : MvPolynomial (Fin 4) K} {d : ℕ} (hF : F.IsHomogeneous d) : ∑ i : Fin 4, X i * pderiv i F = C (d : K) * F := by
  ext m; simp only [coeff_sum, coeff_C_mul]
  have ht : ∀ i : Fin 4, coeff m (X i * pderiv i F) = (m i : K) * coeff m F := fun i => by
    by_cases hi : m i = 0
    · simp only [hi, Nat.cast_zero, zero_mul]; rw [coeff_X_mul', if_neg (by rw [Finsupp.mem_support_iff]; exact not_not.mpr hi)]
    · have hle : (Finsupp.single i 1 : Fin 4 →₀ ℕ) ≤ m := fun j => by by_cases hj : j = i; subst hj; simpa using Nat.one_le_iff_ne_zero.mpr hi; rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
      rw [coeff_X_mul', if_pos (Finsupp.mem_support_iff.mpr hi), coeff_pderiv]
      have hs : (m - (Finsupp.single i 1 : Fin 4 →₀ ℕ)) + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
      have hm : (m - (Finsupp.single i 1 : Fin 4 →₀ ℕ)) i + 1 = m i := by simpa using congr_arg (fun f : Fin 4 →₀ ℕ => f i) hs
      rw [hs, mul_comm, show ((m - (Finsupp.single i 1 : Fin 4 →₀ ℕ)) i : K) + 1 = (m i : K) by simpa using congr_arg (Nat.cast (R := K)) hm]
  simp only [ht, ← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hm : coeff m F = 0; simp [hm]
  rw [show ∑ i : Fin 4, m i = d by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hF hm]
private lemma S1_pc {K L : Type u} [Field K] [Field L] [Algebra K L] (F : MvPolynomial (Fin 4) K) (j : Fin 4) (y : Fin 4 → L) (hyj : y j ≠ 0) (i : Fin 3) :
    pd (chart F j) (fun k => y (j.succAbove k) / y j) i = aeval (fun k => y k / y j) (pderiv (j.succAbove i) F) := by
  have hpc : pderiv i (chart F j) = bind₁ (Fin.insertNth (α := fun _ => P3 K) j 1 X) (pderiv (j.succAbove i) F) := by
    unfold chart; induction F using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X _ k hp =>
      simp only [map_mul, bind₁_X_right, Derivation.leibniz, smul_eq_mul, hp, pderiv_X]
      by_cases hk : k = j
      · subst hk; simp [Fin.insertNth_apply_same]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk; simp only [Fin.insertNth_apply_succAbove, pderiv_X]
        by_cases hl : l = i; subst hl; simp [Pi.single_eq_same]
        simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (fun h => hl (Fin.succAbove_right_injective h))]
  simp only [pd, hpc, aeval_bind₁]; congr 1; ext k
  by_cases hk : k = j; subst hk; simp [Fin.insertNth_apply_same, div_self hyj]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]
private lemma S1_cz {K L : Type u} [Field K] [Field L] [Algebra K L] (F : MvPolynomial (Fin 4) K) (d : ℕ) (hF : F.IsHomogeneous d) (j : Fin 4) (y : Fin 4 → L) (hyj : y j ≠ 0) (hFy : aeval y F = 0) :
    aeval (fun k => y (j.succAbove k) / y j) (chart F j) = 0 := by
  rw [show aeval (fun k => y (j.succAbove k) / y j) (chart F j) = aeval (fun k => y k / y j) F by
    unfold chart; rw [aeval_bind₁]; congr 1; ext k
    by_cases hk : k = j; subst hk; simp [Fin.insertNth_apply_same, div_self hyj]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]]
  rw [show (fun k => y k / y j) = fun k => (y j)⁻¹ * y k by ext k; simp [div_eq_inv_mul], S1_sm hF (y j)⁻¹ y, hFy, mul_zero]
theorem omega_chart_change : ChartChangeProp := by
  intro K L _ _ _ ctx F hF j₁ j₂ y h1 h2 hFy hpdF
  have hps : ∀ (j k : Fin 4), y j ≠ 0 → aeval (fun l => y l / y j) (pderiv k F) = aeval y (pderiv k F) / y j ^ 3 := fun j k hj => by
    rw [show (fun l => y l / y j) = fun l => (y j)⁻¹ * y l by ext l; simp [div_eq_inv_mul], S1_sm (by simpa using hF.pderiv) (y j)⁻¹ y]; simp [div_eq_inv_mul, inv_pow]
  set Fp : Fin 4 → L := fun k => aeval y (pderiv k F)
  have heu : ∑ k : Fin 4, y k * Fp k = 0 := by simpa [Fp, hFy] using congr_arg (aeval y) (S1_eu hF)
  have hcn : ∀ j : Fin 4, y j ≠ 0 → ∃ i : Fin 3, pd (chart F j) (fun k => y (j.succAbove k) / y j) i ≠ 0 := fun j hj => by
    by_contra ha; push Not at ha
    have hz : ∀ k ≠ j, Fp k = 0 := fun k hk => by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      have := ha i; rw [S1_pc F j y hj i, hps j _ hj] at this; exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hj)
    have hzj : Fp j = 0 := (mul_eq_zero.mp (by
      have := heu; rw [Finset.sum_eq_single j] at this; exact this; intro k _ hk; rw [hz k hk, mul_zero]; intro h; exact absurd (Finset.mem_univ j) h)).resolve_left hj
    obtain ⟨k, hk⟩ := hpdF; by_cases hkj : k = j; exact hk (hkj ▸ hzj); exact hk (hz k hkj)
  set C3 : Fin 4 → Fin 4 → Fin 4 → L := fun a b c => y a * jac ctx (y b) (y c) + y b * jac ctx (y c) (y a) + y c * jac ctx (y a) (y b)
  have hd0 : ∑ k : Fin 4, Fp k * ctx.D 0 (y k) = 0 := by have := S1_da ctx 0 y F; rw [hFy, S1_d0] at this; exact this.symm
  have hd1 : ∑ k : Fin 4, Fp k * ctx.D 1 (y k) = 0 := by have := S1_da ctx 1 y F; rw [hFy, S1_d0] at this; exact this.symm
  simp only [Fin.sum_univ_four] at heu hd0 hd1
  have h01 : Fp 1 * C3 1 2 3 = -Fp 0 * C3 0 2 3 := by simp only [C3, jac]; linear_combination (ctx.D 0 (y 2) * ctx.D 1 (y 3) - ctx.D 1 (y 2) * ctx.D 0 (y 3)) * heu - (y 2 * ctx.D 1 (y 3) - y 3 * ctx.D 1 (y 2)) * hd0 + (y 2 * ctx.D 0 (y 3) - y 3 * ctx.D 0 (y 2)) * hd1
  have h12 : Fp 2 * C3 0 2 3 = -Fp 1 * C3 0 1 3 := by simp only [C3, jac]; linear_combination -(ctx.D 0 (y 0) * ctx.D 1 (y 3) - ctx.D 1 (y 0) * ctx.D 0 (y 3)) * heu + (y 0 * ctx.D 1 (y 3) - y 3 * ctx.D 1 (y 0)) * hd0 - (y 0 * ctx.D 0 (y 3) - y 3 * ctx.D 0 (y 0)) * hd1
  have h23 : Fp 3 * C3 0 1 3 = -Fp 2 * C3 0 1 2 := by simp only [C3, jac]; linear_combination (ctx.D 0 (y 0) * ctx.D 1 (y 1) - ctx.D 1 (y 0) * ctx.D 0 (y 1)) * heu - (y 0 * ctx.D 1 (y 1) - y 1 * ctx.D 1 (y 0)) * hd0 + (y 0 * ctx.D 0 (y 1) - y 1 * ctx.D 0 (y 0)) * hd1
  have h02 : Fp 2 * C3 1 2 3 = Fp 0 * C3 0 1 3 := by simp only [C3, jac]; linear_combination -(ctx.D 0 (y 1) * ctx.D 1 (y 3) - ctx.D 1 (y 1) * ctx.D 0 (y 3)) * heu + (y 1 * ctx.D 1 (y 3) - y 3 * ctx.D 1 (y 1)) * hd0 - (y 1 * ctx.D 0 (y 3) - y 3 * ctx.D 0 (y 1)) * hd1
  have h03 : Fp 3 * C3 1 2 3 = -Fp 0 * C3 0 1 2 := by simp only [C3, jac]; linear_combination (ctx.D 0 (y 1) * ctx.D 1 (y 2) - ctx.D 1 (y 1) * ctx.D 0 (y 2)) * heu - (y 1 * ctx.D 1 (y 2) - y 2 * ctx.D 1 (y 1)) * hd0 + (y 1 * ctx.D 0 (y 2) - y 2 * ctx.D 0 (y 1)) * hd1
  have h13 : Fp 3 * C3 0 2 3 = Fp 1 * C3 0 1 2 := by simp only [C3, jac]; linear_combination (ctx.D 0 (y 0) * ctx.D 1 (y 2) - ctx.D 1 (y 0) * ctx.D 0 (y 2)) * heu - (y 0 * ctx.D 1 (y 2) - y 2 * ctx.D 1 (y 0)) * hd0 + (y 0 * ctx.D 0 (y 2) - y 2 * ctx.D 0 (y 0)) * hd1
  set W : L := if Fp 0 ≠ 0 then C3 1 2 3 / Fp 0 else if Fp 1 ≠ 0 then -C3 0 2 3 / Fp 1 else if Fp 2 ≠ 0 then C3 0 1 3 / Fp 2 else -C3 0 1 2 / Fp 3
  have hWe : ∀ k : Fin 4, Fp k ≠ 0 → W = match k with | 0 => C3 1 2 3 / Fp 0 | 1 => -C3 0 2 3 / Fp 1 | 2 => C3 0 1 3 / Fp 2 | 3 => -C3 0 1 2 / Fp 3 := fun k hk => by
    simp only [W]; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;> split_ifs with a b c <;> try rfl
    · rw [div_eq_div_iff a hk]; linear_combination h01
    · rw [div_eq_div_iff a hk]; linear_combination h02
    · rw [div_eq_div_iff b hk]; linear_combination -h12
    · rw [div_eq_div_iff a hk]; linear_combination h03
    · rw [div_eq_div_iff b hk]; linear_combination -h13
    · rw [div_eq_div_iff c hk]; linear_combination h23
  have hs : ∀ (a b d : Fin 4) (f : L), y d ≠ 0 → jac ctx (y a / y d) (y b / y d) / (f / y d ^ 3) = C3 d a b / f := fun a b d f hd => by
    rw [S1_jd ctx _ _ _ hd, div_div_div_cancel_right₀ (pow_ne_zero 3 hd)]
  have hW : ∀ j : Fin 4, y j ≠ 0 → omega ctx (chart F j) (fun k => y (j.succAbove k) / y j) = W ∨ omega ctx (chart F j) (fun k => y (j.succAbove k) / y j) = -W := fun j hj => by
    obtain ⟨i, hi⟩ := hcn j hj
    have hFi : Fp (j.succAbove i) ≠ 0 := by rw [S1_pc F j y hj i, hps j _ hj] at hi; exact fun h0 => hi (by simp [Fp, h0])
    rw [S1_oeq ctx (chart F j) _ (S1_cz F 4 hF j y hj hFy) i hi, S1_pc F j y hj i, hps j _ hj, hWe (j.succAbove i) hFi]
    fin_cases j <;> fin_cases i
    · right; change jac ctx (y 2 / y 0) (y 3 / y 0) / (Fp 1 / y 0 ^ 3) = -(-C3 0 2 3 / Fp 1); rw [hs 2 3 0 _ hj, neg_div, neg_neg]
    · right; change jac ctx (y 3 / y 0) (y 1 / y 0) / (Fp 2 / y 0 ^ 3) = -(C3 0 1 3 / Fp 2); rw [hs 3 1 0 _ hj, ← neg_div]; congr 1; simp only [C3, jac]; ring
    · right; change jac ctx (y 1 / y 0) (y 2 / y 0) / (Fp 3 / y 0 ^ 3) = -(-C3 0 1 2 / Fp 3); rw [hs 1 2 0 _ hj, neg_div, neg_neg]
    · left; change jac ctx (y 2 / y 1) (y 3 / y 1) / (Fp 0 / y 1 ^ 3) = C3 1 2 3 / Fp 0; rw [hs 2 3 1 _ hj]
    · left; change jac ctx (y 3 / y 1) (y 0 / y 1) / (Fp 2 / y 1 ^ 3) = C3 0 1 3 / Fp 2; rw [hs 3 0 1 _ hj]; congr 1; simp only [C3, jac]; ring
    · left; change jac ctx (y 0 / y 1) (y 2 / y 1) / (Fp 3 / y 1 ^ 3) = -C3 0 1 2 / Fp 3; rw [hs 0 2 1 _ hj]; congr 1; simp only [C3, jac]; ring
    · right; change jac ctx (y 1 / y 2) (y 3 / y 2) / (Fp 0 / y 2 ^ 3) = -(C3 1 2 3 / Fp 0); rw [hs 1 3 2 _ hj, ← neg_div]; congr 1; simp only [C3, jac]; ring
    · right; change jac ctx (y 3 / y 2) (y 0 / y 2) / (Fp 1 / y 2 ^ 3) = -(-C3 0 2 3 / Fp 1); rw [hs 3 0 2 _ hj, neg_div, neg_neg]; congr 1; simp only [C3, jac]; ring
    · right; change jac ctx (y 0 / y 2) (y 1 / y 2) / (Fp 3 / y 2 ^ 3) = -(-C3 0 1 2 / Fp 3); rw [hs 0 1 2 _ hj, neg_div, neg_neg]; congr 1; simp only [C3, jac]; ring
    · left; change jac ctx (y 1 / y 3) (y 2 / y 3) / (Fp 0 / y 3 ^ 3) = C3 1 2 3 / Fp 0; rw [hs 1 2 3 _ hj]; congr 1; simp only [C3, jac]; ring
    · left; change jac ctx (y 2 / y 3) (y 0 / y 3) / (Fp 1 / y 3 ^ 3) = -C3 0 2 3 / Fp 1; rw [hs 2 0 3 _ hj]; congr 1; simp only [C3, jac]; ring
    · left; change jac ctx (y 0 / y 3) (y 1 / y 3) / (Fp 2 / y 3 ^ 3) = C3 0 1 3 / Fp 2; rw [hs 0 1 3 _ hj]; congr 1; simp only [C3, jac]; ring
  rcases hW j₁ h1 with e1 | e1 <;> rcases hW j₂ h2 with e2 | e2
  · left; rw [e1, e2]
  · right; rw [e1, e2, neg_neg]
  · right; rw [e1, e2]
  · left; rw [e1, e2]
private lemma S1_nl {K L Res : Type u} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Field Res] [Algebra K Res]
    (vc : ValCtx K L Res) (S : Finset (P3 K)) (x : Fin 3 → L) (hx : ∀ k, vc.isInt (x k))
    (hZ : {p : Fin 3 → K | ∀ P ∈ S, eval p P = 0}.Finite) (hS : ∀ P ∈ S, vc.resEval x hx P = 0) :
    ∃ p : Fin 3 → K, (∀ P ∈ S, eval p P = 0) ∧ ∀ k, (1 : WithTop ℤ) ≤ vc.v (x k - algebraMap K L (p k)) := by
  set I : Ideal (P3 K) := Ideal.span (S : Set _)
  have hzl : MvPolynomial.zeroLocus K I = {p : Fin 3 → K | ∀ P ∈ S, eval p P = 0} := by
    ext p; simp only [MvPolynomial.mem_zeroLocus_iff, I, Set.mem_ofPred_eq]
    refine ⟨fun hp P hP => hp P (Ideal.subset_span hP), fun hp P hP => ?_⟩
    induction hP using Submodule.span_induction with
    | mem Q hQ => exact hp Q hQ
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
  have hri : ∀ P ∈ I, vc.resEval x hx P = 0 := fun P hP => by
    induction hP using Submodule.span_induction with
    | mem Q hQ => exact hS Q hQ
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
  set F : Finset (Fin 3 → K) := hZ.toFinset
  have hc : ∀ k : Fin 3, ∃ r : K, vc.resEval x hx (X k - C r) = 0 := fun k => by
    set Pk : P3 K := ∏ p ∈ F, (X k - C (p k))
    have hm : Pk ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K), MvPolynomial.mem_vanishingIdeal_iff, hzl]
      intro p hp; simp only [Pk, map_prod, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply]
      exact Finset.prod_eq_zero (hZ.mem_toFinset.mpr hp) (sub_self (p k))
    obtain ⟨m, hpm⟩ := hm
    have h0 : vc.resEval x hx Pk = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hri (Pk ^ m) hpm)
    rw [show Pk = ∏ p ∈ F, (X k - C (p k)) from rfl, map_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨p, _, hp0⟩ := h0; exact ⟨p k, hp0⟩
  choose p hp using hc
  have hre : ∀ P : P3 K, vc.resEval x hx P = algebraMap K Res (eval p P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | mul_X _ k h => simp [h, sub_eq_zero.mp (by simpa [map_sub, algHom_C] using hp k)]
  exact ⟨p, fun P hP => (map_eq_zero_iff _ (algebraMap K Res).injective).mp (by rw [← hre P]; exact hS P hP),
    fun k => by simpa using (vc.resEval_eq_zero_iff x hx (X k - C (p k))).mp (hp k)⟩
private noncomputable def S1_ls {K : Type u} [Field K] (M : Fin 3 → Fin 3 → K) : Fin 3 → P3 K := fun i => ∑ j : Fin 3, C (M i j) * X j
private def S1_m {K : Type u} (a b c d e f g h k : K) : Fin 3 → Fin 3 → K | 0, 0 => a | 0, 1 => b | 0, 2 => c | 1, 0 => d | 1, 1 => e | 1, 2 => f | 2, 0 => g | 2, 1 => h | 2, 2 => k
private noncomputable abbrev S1_Q {K : Type u} [Field K] (a₀ a₁ a₂ b₀₁ b₀₂ b₁₂ : K) : P3 K := C a₀ * X 0 ^ 2 + C a₁ * X 1 ^ 2 + C a₂ * X 2 ^ 2 + C b₀₁ * X 0 * X 1 + C b₀₂ * X 0 * X 2 + C b₁₂ * X 1 * X 2
private abbrev S1_nf {K : Type u} [Field K] (Q : P3 K) : Prop :=
  (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧ bind₁ (S1_ls M) Q = X 0 ^ 2 + X 1 * X 2) ∨
  (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧ bind₁ (S1_ls M) Q = X 0 * X 1) ∨
  (∃ M : Fin 3 → Fin 3 → K, det3 M ≠ 0 ∧ bind₁ (S1_ls M) Q = X 0 ^ 2)
private lemma S1_d3m {K : Type u} [Field K] (A B : Fin 3 → Fin 3 → K) : det3 (fun i j => ∑ k : Fin 3, A i k * B k j) = det3 A * det3 B := by simp only [det3, Fin.sum_univ_three]; ring
private lemma S1_bc {K : Type u} [Field K] (A B : Fin 3 → Fin 3 → K) (Q : P3 K) : bind₁ (S1_ls B) (bind₁ (S1_ls A) Q) = bind₁ (S1_ls (fun i j => ∑ k : Fin 3, A i k * B k j)) Q := by
  have h : (fun i => aeval (S1_ls B) (S1_ls A i)) = S1_ls (fun i j => ∑ k : Fin 3, A i k * B k j) := by
    funext i; simp only [S1_ls, map_sum, map_mul, aeval_C, aeval_X, Finset.mul_sum, algebraMap_eq]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
  change aeval (S1_ls B) (bind₁ (S1_ls A) Q) = aeval (S1_ls _) Q; rw [aeval_bind₁, h]
private lemma S1_qm {K : Type u} [Field K] {a₀ a₁ a₂ b₀₁ b₀₂ b₁₂ : K} (m : Fin 3 → Fin 3 → K) (hm : det3 m ≠ 0) (p₀ p₁ p₂ q₀₁ q₀₂ q₁₂ : K)
    (h0 : a₀*m 0 0^2+a₁*m 1 0^2+a₂*m 2 0^2+b₀₁*m 0 0*m 1 0+b₀₂*m 0 0*m 2 0+b₁₂*m 1 0*m 2 0 = p₀)
    (h1 : a₀*m 0 1^2+a₁*m 1 1^2+a₂*m 2 1^2+b₀₁*m 0 1*m 1 1+b₀₂*m 0 1*m 2 1+b₁₂*m 1 1*m 2 1 = p₁)
    (h2 : a₀*m 0 2^2+a₁*m 1 2^2+a₂*m 2 2^2+b₀₁*m 0 2*m 1 2+b₀₂*m 0 2*m 2 2+b₁₂*m 1 2*m 2 2 = p₂)
    (h3 : 2*a₀*m 0 0*m 0 1+2*a₁*m 1 0*m 1 1+2*a₂*m 2 0*m 2 1+b₀₁*(m 0 0*m 1 1+m 0 1*m 1 0)+b₀₂*(m 0 0*m 2 1+m 0 1*m 2 0)+b₁₂*(m 1 0*m 2 1+m 1 1*m 2 0) = q₀₁)
    (h4 : 2*a₀*m 0 0*m 0 2+2*a₁*m 1 0*m 1 2+2*a₂*m 2 0*m 2 2+b₀₁*(m 0 0*m 1 2+m 0 2*m 1 0)+b₀₂*(m 0 0*m 2 2+m 0 2*m 2 0)+b₁₂*(m 1 0*m 2 2+m 1 2*m 2 0) = q₀₂)
    (h5 : 2*a₀*m 0 1*m 0 2+2*a₁*m 1 1*m 1 2+2*a₂*m 2 1*m 2 2+b₀₁*(m 0 1*m 1 2+m 0 2*m 1 1)+b₀₂*(m 0 1*m 2 2+m 0 2*m 2 1)+b₁₂*(m 1 1*m 2 2+m 1 2*m 2 1) = q₁₂)
    (hq : S1_nf (S1_Q p₀ p₁ p₂ q₀₁ q₀₂ q₁₂)) : S1_nf (S1_Q a₀ a₁ a₂ b₀₁ b₀₂ b₁₂) := by
  have he : bind₁ (S1_ls m) (S1_Q a₀ a₁ a₂ b₀₁ b₀₂ b₁₂) = S1_Q p₀ p₁ p₂ q₀₁ q₀₂ q₁₂ := by
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]; simp only [S1_Q, S1_ls, Fin.sum_univ_three, map_add, map_mul, map_pow, map_ofNat, bind₁_C_right, bind₁_X_right]; ring
  rcases hq with ⟨N, hN, e⟩ | ⟨N, hN, e⟩ | ⟨N, hN, e⟩
  · exact Or.inl ⟨_, by rw [S1_d3m]; exact mul_ne_zero hm hN, by rwa [← S1_bc, he]⟩
  · exact Or.inr (Or.inl ⟨_, by rw [S1_d3m]; exact mul_ne_zero hm hN, by rwa [← S1_bc, he]⟩)
  · exact Or.inr (Or.inr ⟨_, by rw [S1_d3m]; exact mul_ne_zero hm hN, by rwa [← S1_bc, he]⟩)
private lemma S1_id {K : Type u} [Field K] (Q : P3 K) : bind₁ (S1_ls (S1_m 1 0 0 0 1 0 0 0 1)) Q = Q := by
  rw [show S1_ls (S1_m 1 0 0 0 1 0 0 0 1) = (X : Fin 3 → P3 K) by ext i; fin_cases i <;> simp [S1_ls, S1_m, Fin.sum_univ_three]]; exact AlgHom.congr_fun bind₁_X_left Q
private lemma S1_b1 {K : Type u} [Field K] : S1_nf (S1_Q (1 : K) 0 0 0 0 1) := Or.inl ⟨S1_m 1 0 0 0 1 0 0 0 1, by simp [S1_m, det3], by rw [S1_id]; simp [S1_Q]⟩
private lemma S1_b2 {K : Type u} [Field K] : S1_nf (S1_Q (0 : K) 0 0 1 0 0) := Or.inr (Or.inl ⟨S1_m 1 0 0 0 1 0 0 0 1, by simp [S1_m, det3], by rw [S1_id]; simp [S1_Q]⟩)
private lemma S1_b3 {K : Type u} [Field K] : S1_nf (S1_Q (1 : K) 0 0 0 0 0) := Or.inr (Or.inr ⟨S1_m 1 0 0 0 1 0 0 0 1, by simp [S1_m, det3], by rw [S1_id]; simp [S1_Q]⟩)
private lemma S1_sq {K : Type u} [Field K] [IsAlgClosed K] (a : K) : ∃ s : K, s ^ 2 = a := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C a : Polynomial K) (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by calc (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
      _ < (Polynomial.X ^ 2 : Polynomial K).degree := by simp), Polynomial.degree_X_pow]; norm_num)
  exact ⟨s, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hs)⟩
private lemma S1_r2 {K : Type u} [Field K] [IsAlgClosed K] (a b c : K) (ha : a ≠ 0) : ∃ r₁ r₂ : K, b = -a * (r₁ + r₂) ∧ c = a * r₁ * r₂ := by
  set p : Polynomial K := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have h2 : p.coeff 2 = a := by simp [p, Polynomial.coeff_X_pow]
  have hnd : p.natDegree = 2 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Nat.ne_of_gt hn, show 1 ≠ n by omega, show n ≠ 0 by omega]) (h2 ▸ ha)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root p (by rw [Polynomial.degree_eq_natDegree (fun h0 => ha (by rw [← h2, h0, Polynomial.coeff_zero])), hnd]; norm_num)
  have hev : a * r₁ ^ 2 + b * r₁ + c = 0 := by simpa [p, Polynomial.IsRoot] using hr₁
  exact ⟨r₁, -(b / a + r₁), by field_simp [ha]; ring, by field_simp [ha]; linear_combination hev⟩
private lemma S1_qf {K : Type u} [Field K] [IsAlgClosed K] (α β : K) : S1_nf (S1_Q 1 0 0 α β 1) := by
  have h : S1_nf (S1_Q (1 - α * β) 0 0 0 0 1) := by
    by_cases h0 : 1 - α * β = 0
    · rw [h0]; exact S1_qm (S1_m 0 0 1 0 1 0 1 0 0) (by simp [S1_m, det3]) 0 0 0 1 0 0 (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) S1_b2
    · obtain ⟨s, hs⟩ := S1_sq (1 - α * β); have hsn : s ≠ 0 := fun hz => h0 (by rw [← hs, hz]; ring)
      exact S1_qm (S1_m s⁻¹ 0 0 0 1 0 0 0 1) (by simp [S1_m, det3, hsn]) 1 0 0 0 0 1 (by simp [S1_m]; rw [← hs]; field_simp [hsn]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) S1_b1
  exact S1_qm (S1_m 1 0 0 (-β) 1 0 (-α) 0 1) (by simp [S1_m, det3]) (1 - α * β) 0 0 0 0 1 (by simp only [S1_m]; ring) (by simp [S1_m]) (by simp [S1_m]) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp [S1_m]) h
private lemma S1_qg {K : Type u} [Field K] [IsAlgClosed K] (α β : K) : S1_nf (S1_Q 1 1 0 α β 0) := by
  by_cases hβ : β ≠ 0
  · exact S1_qm (S1_m 0 1 0 1 0 0 (-α * β⁻¹) (-β⁻¹) β⁻¹) (by simp [S1_m, det3, hβ]) 1 0 0 0 0 1 (by simp [S1_m]) (by simp [S1_m]; field_simp [hβ]; ring) (by simp [S1_m]) (by simp [S1_m]; field_simp [hβ]; ring) (by simp [S1_m]) (by simp [S1_m]; field_simp [hβ]) S1_b1
  · push Not at hβ; subst hβ; obtain ⟨r₁, r₂, hα, h1⟩ := S1_r2 1 α 1 one_ne_zero
    by_cases heq : r₁ = r₂
    · subst heq; exact S1_qm (S1_m 1 r₁ 0 0 1 0 0 0 1) (by simp [S1_m, det3]) 1 0 0 0 0 0 (by simp [S1_m]) (by simp [S1_m, hα]; linear_combination h1) (by simp [S1_m]) (by simp [S1_m, hα]; ring) (by simp [S1_m]) (by simp [S1_m]) S1_b3
    · set δ := r₁ - r₂; have hδ : δ ≠ 0 := sub_ne_zero.mpr heq
      exact S1_qm (S1_m (-r₂ * δ⁻¹) (r₁ * δ⁻¹) 0 (-δ⁻¹) δ⁻¹ 0 0 0 1) (by rw [show det3 (S1_m (-r₂ * δ⁻¹) (r₁ * δ⁻¹) 0 (-δ⁻¹) δ⁻¹ 0 0 0 1) = δ⁻¹ by simp [S1_m, det3]; field_simp [hδ]; simp [δ]; ring]; exact inv_ne_zero hδ)
        0 0 0 1 0 0 (by simp [S1_m, hα]; field_simp [hδ]; linear_combination h1) (by simp [S1_m, hα]; field_simp [hδ]; linear_combination h1) (by simp [S1_m])
        (by simp [S1_m, hα]; field_simp [hδ]; simp [δ]; linear_combination -2 * h1) (by simp [S1_m]) (by simp [S1_m]) S1_b2
private lemma S1_qa {K : Type u} [Field K] [IsAlgClosed K] (α β u v w : K) : S1_nf (S1_Q 1 u w α β v) := by
  by_cases hu : u ≠ 0
  · obtain ⟨r₁, r₂, hv, hw⟩ := S1_r2 u v w hu
    by_cases heq : r₁ = r₂
    · subst heq; obtain ⟨s, hs⟩ := S1_sq u; have hsn : s ≠ 0 := fun hz => hu (by rw [← hs, hz]; ring)
      exact S1_qm (S1_m 1 0 0 0 s⁻¹ r₁ 0 0 1) (by simp [S1_m, det3, hsn]) 1 1 0 (α * s⁻¹) (α * r₁ + β) 0
        (by simp [S1_m]) (by simp [S1_m]; rw [← hs]; field_simp [hsn]) (by simp [S1_m, hv, hw]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp [S1_m, hv]; ring) (S1_qg _ _)
    · set δ := r₁ - r₂; have hδ : δ ≠ 0 := sub_ne_zero.mpr heq
      exact S1_qm (S1_m 1 0 0 0 (-r₂ * δ⁻¹) (r₁ * δ⁻¹ * u⁻¹) 0 (-δ⁻¹) (δ⁻¹ * u⁻¹)) (by rw [show det3 (S1_m 1 0 0 0 (-r₂ * δ⁻¹) (r₁ * δ⁻¹ * u⁻¹) 0 (-δ⁻¹) (δ⁻¹ * u⁻¹)) = δ⁻¹ * u⁻¹ by simp [S1_m, det3]; field_simp [hδ, hu]; simp [δ]; ring]; exact mul_ne_zero (inv_ne_zero hδ) (inv_ne_zero hu))
        1 0 0 (-α * r₂ * δ⁻¹ - β * δ⁻¹) ((α * r₁ + β) * δ⁻¹ * u⁻¹) 1
        (by simp [S1_m]) (by simp [S1_m, hv, hw]; field_simp [hδ]; ring) (by simp [S1_m, hv, hw]; field_simp [hδ, hu]; ring)
        (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp [S1_m, hv, hw]; field_simp [hδ, hu]; simp [δ]; ring) (S1_qf _ _)
  · push Not at hu; subst hu
    by_cases hv : v ≠ 0
    · exact S1_qm (S1_m 1 0 0 0 v⁻¹ (-w * v⁻¹) 0 0 1) (by simp [S1_m, det3, hv]) 1 0 0 (α * v⁻¹) (β - α * w * v⁻¹) 1
        (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]; field_simp [hv]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp [S1_m]; field_simp [hv]) (S1_qf _ _)
    · push Not at hv; subst hv
      by_cases hw : w ≠ 0
      · obtain ⟨s, hs⟩ := S1_sq w; have hsn : s ≠ 0 := fun hz => hw (by rw [← hs, hz]; ring)
        exact S1_qm (S1_m 1 0 0 0 0 1 0 s⁻¹ 0) (by simp [S1_m, det3, hsn]) 1 1 0 (β * s⁻¹) α 0
          (by simp [S1_m]) (by simp [S1_m]; rw [← hs]; field_simp [hsn]) (by simp [S1_m]) (by simp only [S1_m]; ring) (by simp [S1_m]) (by simp [S1_m]) (S1_qg _ _)
      · push Not at hw; subst hw
        by_cases hα : α ≠ 0
        · exact S1_qm (S1_m 1 0 0 (-α⁻¹) α⁻¹ (-β * α⁻¹) 0 0 1) (by simp [S1_m, det3, hα]) 0 0 0 1 0 0
            (by simp [S1_m]; field_simp [hα]; ring) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]; field_simp [hα]) (by simp [S1_m]; field_simp [hα]; ring) (by simp [S1_m]) S1_b2
        · push Not at hα; subst hα
          by_cases hβ : β ≠ 0
          · exact S1_qm (S1_m 1 0 0 0 0 1 (-β⁻¹) β⁻¹ 0) (by simp [S1_m, det3, hβ]) 0 0 0 1 0 0
              (by simp [S1_m]; field_simp [hβ]; ring) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]; field_simp [hβ]) (by simp [S1_m]) (by simp [S1_m]) S1_b2
          · push Not at hβ; subst hβ; exact S1_b3
private lemma S1_qsc {K : Type u} [Field K] [IsAlgClosed K] (a₀ a₁ a₂ b₀₁ b₀₂ b₁₂ : K) (hne : a₀ ≠ 0 ∨ a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ b₀₁ ≠ 0 ∨ b₀₂ ≠ 0 ∨ b₁₂ ≠ 0) :
    S1_nf (S1_Q a₀ a₁ a₂ b₀₁ b₀₂ b₁₂) := by
  have hs0 : ∀ p₀ p₁ p₂ q₀₁ q₀₂ q₁₂ : K, p₀ ≠ 0 → S1_nf (S1_Q p₀ p₁ p₂ q₀₁ q₀₂ q₁₂) := fun p₀ p₁ p₂ q₀₁ q₀₂ q₁₂ hp => by
    obtain ⟨s, hs⟩ := S1_sq p₀⁻¹; have hsn : s ≠ 0 := fun hz => inv_ne_zero hp (by rw [← hs, hz]; ring)
    exact S1_qm (S1_m s 0 0 0 s 0 0 0 s) (by simp [S1_m, det3, hsn]) 1 (p₁ * s ^ 2) (p₂ * s ^ 2) (q₀₁ * s ^ 2) (q₀₂ * s ^ 2) (q₁₂ * s ^ 2)
      (by simp [S1_m]; rw [hs, mul_inv_cancel₀ hp]) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (S1_qa _ _ _ _ _)
  have hd0 : ∀ d e f : K, d ≠ 0 → S1_nf (S1_Q 0 0 0 d e f) := fun d e f hd => by
    obtain ⟨s, hs⟩ := S1_sq d⁻¹; have hsn : s ≠ 0 := fun hz => inv_ne_zero hd (by rw [← hs, hz]; ring)
    set c := -(e * f * d⁻¹ * s ^ 2)
    have hc : S1_nf (S1_Q 0 0 c 1 0 0) := by
      by_cases h0 : c = 0
      · rw [h0]; exact S1_b2
      · obtain ⟨t, ht⟩ := S1_sq c; have htn : t ≠ 0 := fun hz => h0 (by rw [← ht, hz]; ring)
        exact S1_qm (S1_m 0 1 0 0 0 1 t⁻¹ 0 0) (by simp [S1_m, det3, htn]) 1 0 0 0 0 1
          (by simp [S1_m]; rw [← ht]; field_simp [htn]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) S1_b1
    exact S1_qm (S1_m s 0 (-f * d⁻¹ * s) 0 s (-e * d⁻¹ * s) 0 0 s) (by simp [S1_m, det3, hsn]) 0 0 c 1 0 0
      (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m, c]; field_simp [hd]; ring)
      (by simp [S1_m]; rw [← sq, hs, mul_inv_cancel₀ hd]) (by simp [S1_m]; field_simp [hd]; ring) (by simp [S1_m]; field_simp [hd]; ring) hc
  by_cases ha0 : a₀ ≠ 0; exact hs0 _ _ _ _ _ _ ha0
  by_cases ha1 : a₁ ≠ 0; exact S1_qm (S1_m 0 1 0 1 0 0 0 0 1) (by simp [S1_m, det3]) a₁ a₀ a₂ b₀₁ b₁₂ b₀₂ (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp only [S1_m]; ring) (by simp [S1_m]) (by simp [S1_m]) (hs0 _ _ _ _ _ _ ha1)
  by_cases ha2 : a₂ ≠ 0; exact S1_qm (S1_m 0 0 1 0 1 0 1 0 0) (by simp [S1_m, det3]) a₂ a₁ a₀ b₁₂ b₀₂ b₀₁ (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (hs0 _ _ _ _ _ _ ha2)
  push Not at ha0 ha1 ha2; subst ha0 ha1 ha2
  by_cases h01 : b₀₁ ≠ 0; exact hd0 _ _ _ h01
  by_cases h02 : b₀₂ ≠ 0; exact S1_qm (S1_m 1 0 0 0 0 1 0 1 0) (by simp [S1_m, det3]) 0 0 0 b₀₂ b₀₁ b₁₂ (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp only [S1_m]; ring) (hd0 _ _ _ h02)
  by_cases h12 : b₁₂ ≠ 0; exact S1_qm (S1_m 0 0 1 0 1 0 1 0 0) (by simp [S1_m, det3]) 0 0 0 b₁₂ b₀₂ b₀₁ (by simp [S1_m]) (by simp [S1_m]) (by simp [S1_m]) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (by simp only [S1_m]; ring) (hd0 _ _ _ h12)
  push Not at h01 h02 h12; simp [h01, h02, h12] at hne
private lemma S1_qe {K : Type u} [Field K] (Q : P3 K) (hQ : Q.IsHomogeneous 2) :
    Q = S1_Q (coeff (Finsupp.single 0 2) Q) (coeff (Finsupp.single 1 2) Q) (coeff (Finsupp.single 2 2) Q)
      (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) Q) (coeff (Finsupp.single 0 1 + Finsupp.single 2 1) Q) (coeff (Finsupp.single 1 1 + Finsupp.single 2 1) Q) := by
  ext m
  have hs : ∀ (i : Fin 3) (c : K), coeff m (C c * X i ^ 2) = if Finsupp.single i 2 = m then c else 0 := fun i c => by rw [X_pow_eq_monomial, coeff_C_mul, coeff_monomial]; simp
  have hc : ∀ (i j : Fin 3) (c : K), coeff m (C c * X i * X j) = if Finsupp.single i 1 + Finsupp.single j 1 = m then c else 0 := fun i j c => by rw [mul_assoc, X, X, monomial_mul, one_mul, coeff_C_mul, coeff_monomial]; simp
  simp only [S1_Q, coeff_add, hs, hc]
  by_cases hsum : m 0 + m 1 + m 2 = 2
  · have : (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) ∨
      (m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 0) ∨ (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) := by omega
    rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [show m = Finsupp.single 0 2 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 1 2 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 2 2 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 0 1 + Finsupp.single 1 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 0 1 + Finsupp.single 2 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 1 1 + Finsupp.single 2 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  · have h0 : coeff m Q = 0 := by by_contra hn; exact hsum (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hQ hn)
    have hn1 : ∀ i : Fin 3, Finsupp.single i 2 ≠ m := fun i h => hsum (h ▸ by fin_cases i <;> simp)
    have hn2 : ∀ i j : Fin 3, i ≠ j → Finsupp.single i 1 + Finsupp.single j 1 ≠ m := fun i j hij h => hsum (by rw [← h]; fin_cases i <;> fin_cases j <;> first | contradiction | simp [Finsupp.add_apply])
    rw [h0, if_neg (hn1 0), if_neg (hn1 1), if_neg (hn1 2), if_neg (hn2 0 1 (by decide)), if_neg (hn2 0 2 (by decide)), if_neg (hn2 1 2 (by decide))]; ring
private lemma S1_q3 {K : Type u} [Field K] [IsAlgClosed K] (Q : P3 K) (hQ : Q.IsHomogeneous 2) (hQn : Q ≠ 0) : S1_nf Q := by
  have he := S1_qe Q hQ
  have hne : coeff (Finsupp.single 0 2) Q ≠ 0 ∨ coeff (Finsupp.single 1 2) Q ≠ 0 ∨ coeff (Finsupp.single 2 2) Q ≠ 0 ∨
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1) Q ≠ 0 ∨ coeff (Finsupp.single 0 1 + Finsupp.single 2 1) Q ≠ 0 ∨
    coeff (Finsupp.single 1 1 + Finsupp.single 2 1) Q ≠ 0 := by
    by_contra h; push Not at h; exact hQn (by rw [he, S1_Q, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]; simp)
  rw [he]; exact S1_qsc _ _ _ _ _ _ hne
private lemma S1_le {K : Type u} [Field K] (ℓ : P3 K) (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = C (coeff (Finsupp.single 0 1) ℓ) * X 0 + C (coeff (Finsupp.single 1 1) ℓ) * X 1 + C (coeff (Finsupp.single 2 1) ℓ) * X 2 := by
  ext m; have hc : ∀ (i : Fin 3) (c : K), coeff m (C c * X i) = if Finsupp.single i 1 = m then c else 0 := fun i c => by simp [X, coeff_C_mul, coeff_monomial]
  rw [coeff_add, coeff_add, hc, hc, hc]
  by_cases hsum : m 0 + m 1 + m 2 = 1
  · have : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
    rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [show m = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
    · rw [show m = Finsupp.single 2 1 by ext i; fin_cases i <;> simp [a, b, c]]; simp [Finsupp.ext_iff, Fin.forall_fin_succ]
  · have h0 : coeff m ℓ = 0 := by by_contra hn; exact hsum (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hℓ hn)
    have hn : ∀ i : Fin 3, Finsupp.single i 1 ≠ m := fun i h => hsum (h ▸ by fin_cases i <;> simp)
    rw [h0]; simp [hn 0, hn 1, hn 2]
private lemma S1_bh {K : Type u} [Field K] (Q : P3 K) (k : Fin 3) (d : ℕ) (hQ : Q.IsHomogeneous d) :
    bind₁ (fun j => X k * (if j = k then 1 else X j)) Q = X k ^ d * bind₁ (fun j => if j = k then 1 else X j) Q := by
  conv_lhs => rw [as_sum Q]
  conv_rhs => rw [as_sum Q]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ j : Fin 3, m j = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hQ (mem_support_iff.mp hm)
  have hp : ∀ f : Fin 3 → P3 K, (m.prod fun j e => f j ^ e) = ∏ j : Fin 3, f j ^ m j := fun f => Finsupp.prod_fintype m (fun j e => f j ^ e) (fun _ => pow_zero _)
  change aeval (fun j => (X k : P3 K) * (if j = k then 1 else X j)) (monomial m (coeff m Q)) = X k ^ d * aeval (fun j => if j = k then (1 : P3 K) else X j) (monomial m (coeff m Q))
  simp only [aeval_monomial]; rw [hp (fun j => X k * (if j = k then 1 else X j)), hp (fun j => if j = k then 1 else X j)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]; rw [mul_left_comm]
private lemma S1_cx {K : Type u} [Field K] (i j : Fin 3) (R : P3 K) (m : Fin 3 →₀ ℕ) (hm : Finsupp.degree m < 2) : coeff m (X i * (X j * R)) = 0 := by
  rw [coeff_X_mul']; split_ifs with hi
  · rw [coeff_X_mul']; split_ifs with hj
    · exfalso; have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have h2 : 1 ≤ (m - (Finsupp.single i 1 : Fin 3 →₀ ℕ)) j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have hs : m 0 + m 1 + m 2 < 2 := by rw [Finsupp.degree_eq_weight_one] at hm; simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hm
      rw [show (m - (Finsupp.single i 1 : Fin 3 →₀ ℕ)) j = if j = i then m i - 1 else m j by by_cases hji : j = i; subst hji; simp; simp [hji]] at h2
      fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · rfl
  · rfl
private lemma S1_dl {K : Type u} [Field K] [IsAlgClosed K] (P : P3 K) (p : Fin 3 → K) (ℓ : P3 K)
    (hℓ : ℓ.IsHomogeneous 1) (hn : ℓ ≠ 0) (hm : multiplicityAt P p 2)
    (hQ2 : (bind₁ (fun i => X i + C (p i)) P).homogeneousComponent 2 = ℓ ^ 2)
    (hdvd : ℓ ∣ (bind₁ (fun i => X i + C (p i)) P).homogeneousComponent 3) :
    ∃ k L, transform P p k L ∧ doubleLine L k := by
  have ho := hm.1; set P0 : P3 K := bind₁ (fun i => X i + C (p i)) P
  have hc0 : P0.homogeneousComponent 0 = 0 := by ext m; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with h; exact ho m (by have : Finsupp.degree m = 0 := h; omega); rfl
  have hc1 : P0.homogeneousComponent 1 = 0 := by ext m; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with h; exact ho m (by have : Finsupp.degree m = 1 := h; omega); rfl
  set c : Fin 3 → K := fun i => coeff (Finsupp.single i 1) ℓ
  have hle := S1_le ℓ hℓ
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 3, c r0 ≠ 0 := by by_contra ha; push Not at ha; exact hn (by rw [hle]; have h' := ha; simp only [c] at h'; rw [h' 0, h' 1, h' 2]; simp)
  obtain ⟨k, r1, hkr0, hr1r0, hr1k⟩ : ∃ k r1 : Fin 3, k ≠ r0 ∧ r1 ≠ r0 ∧ r1 ≠ k := by fin_cases r0 <;> [exact ⟨1, 2, by decide, by decide, by decide⟩; exact ⟨0, 2, by decide, by decide, by decide⟩; exact ⟨0, 1, by decide, by decide, by decide⟩]
  set ψ : Fin 3 → P3 K := fun j => if j = k then 1 else X j
  set L : P3 K := ∑ d ∈ Finset.Icc 2 P0.totalDegree, X k ^ (d - 2) * bind₁ ψ (P0.homogeneousComponent d)
  have hT : transform P p k L := by
    unfold transform; rw [show bind₁ (fun j => C (p j) + X k * ψ j) P = bind₁ (fun j => X k * ψ j) P0 by
      change aeval (fun j => C (p j) + X k * ψ j) P = aeval (fun j => X k * ψ j) (bind₁ (fun i => X i + C (p i)) P); rw [aeval_bind₁]; congr 1; ext j; simp [add_comm]]
    conv_lhs => rw [← sum_homogeneousComponent P0]
    rw [map_sum, show L = _ from rfl, Finset.mul_sum, show ∑ d ∈ Finset.range (P0.totalDegree + 1), bind₁ (fun j => X k * ψ j) (P0.homogeneousComponent d) = ∑ d ∈ Finset.Icc 2 P0.totalDegree, bind₁ (fun j => X k * ψ j) (P0.homogeneousComponent d) by
      symm; refine Finset.sum_subset (fun d hd => by simp only [Finset.mem_Icc] at hd; simp [Finset.mem_range]; omega) fun d hd hnd => ?_
      simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc, not_and_or, not_le] at hnd
      have : d < 2 := by omega
      interval_cases d
      · simp [hc0]
      · simp [hc1]]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [S1_bh _ k d (homogeneousComponent_isHomogeneous d P0), ← mul_assoc, ← pow_add, show 2 + (d - 2) = d by have := (Finset.mem_Icc.mp hd).1; omega]
  obtain ⟨R, hR⟩ := hdvd; set lT := bind₁ ψ ℓ; set rT := bind₁ ψ R
  set S : P3 K := ∑ d ∈ Finset.Icc 4 P0.totalDegree, X k ^ (d - 4) * bind₁ ψ (P0.homogeneousComponent d)
  have hLeq : L = lT ^ 2 + X k * (lT * rT) + X k ^ 2 * S := by
    have hsp : ∀ (N : ℕ) (f : ℕ → P3 K), ∑ d ∈ Finset.Icc 2 N, f d = (if 2 ≤ N then f 2 else 0) + (if 3 ≤ N then f 3 else 0) + ∑ d ∈ Finset.Icc 4 N, f d := fun N f => by
      by_cases h2 : 2 ≤ N
      · by_cases h3 : 3 ≤ N
        · rw [if_pos h2, if_pos h3, show Finset.Icc 2 N = insert 2 (insert 3 (Finset.Icc 4 N)) by ext d; simp [Finset.mem_Icc]; omega, Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_insert (by simp [Finset.mem_Icc]), add_assoc]
        · have hN : N = 2 := by omega
          subst hN; simp
      · have h3 : ¬ 3 ≤ N := by omega
        simp [h2, h3, Finset.Icc_eq_empty (by omega : ¬ 2 ≤ N), Finset.Icc_eq_empty (by omega : ¬ 4 ≤ N)]
    have h2le : 2 ≤ P0.totalDegree := by by_contra h; have hz := homogeneousComponent_eq_zero 2 P0 (by omega); rw [hQ2] at hz; exact hn (eq_zero_of_pow_eq_zero hz)
    have ht3 : (if 3 ≤ P0.totalDegree then X k ^ (3 - 2) * bind₁ ψ (P0.homogeneousComponent 3) else 0) = X k * (lT * rT) := by
      by_cases h3 : 3 ≤ P0.totalDegree; rw [if_pos h3, hR, map_mul]; simp [lT, rT]
      rw [if_neg h3]; have hz := homogeneousComponent_eq_zero 3 P0 (by omega); rw [hR] at hz
      rw [show lT * rT = 0 by simpa [lT, rT, map_mul] using congr_arg (bind₁ ψ) hz, mul_zero]
    rw [show L = ∑ d ∈ Finset.Icc 2 P0.totalDegree, X k ^ (d - 2) * bind₁ ψ (P0.homogeneousComponent d) from rfl, hsp, if_pos h2le, ht3, show X k ^ (2 - 2) * bind₁ ψ (P0.homogeneousComponent 2) = lT ^ 2 by rw [hQ2]; simp [lT, map_pow]]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd => by rw [← mul_assoc, ← pow_add, show 2 + (d - 4) = d - 2 by have := (Finset.mem_Icc.mp hd).1; omega]
  set a : Fin 3 → K := fun j => if j = r0 then -(c k / c r0) else 0
  set v : Fin 3 → K := fun j => if j = r1 then 1 else if j = r0 then -(c r1 / c r0) else 0
  have hak : a k = 0 := by simp [a, hkr0]
  have hvk : v k = 0 := by simp [v, hkr0, hr1k.symm]
  have hlTe : lT = C (c k) + C (c r0) * X r0 + C (c r1) * X r1 := by
    rw [show lT = bind₁ ψ ℓ from rfl, show ℓ = C (c k) * X k + C (c r0) * X r0 + C (c r1) * X r1 by
      rw [show ℓ = C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2 from hle]
      fin_cases r0 <;> fin_cases k <;> fin_cases r1 <;> first | exact absurd rfl hkr0 | exact absurd rfl hr1r0 | exact absurd rfl hr1k | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring)]; simp [ψ, hkr0.symm, hr1k]
  have hlf : ∀ t : K, bind₁ (fun j => X j + C ((a + t • v) j)) lT = C (c r0) * X r0 + C (c r1) * X r1 := fun t => by
    rw [hlTe]; simp only [map_add, map_mul, bind₁_C_right, bind₁_X_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, v, if_true, if_neg hr1r0, if_neg hr1r0.symm]
    rw [show (C (-(c k / c r0)) + C t * C (-(c r1 / c r0)) : P3 K) = C (-(c k / c r0) - t * (c r1 / c r0)) by rw [← map_mul, ← map_add]; congr 1; ring]
    simp only [map_zero, map_one, mul_one, zero_add]
    have hc : (C (c k) : P3 K) + C (c r0) * C (-(c k / c r0) - t * (c r1 / c r0)) + C (c r1) * C t = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← map_add, show c k + c r0 * (-(c k / c r0) - t * (c r1 / c r0)) + c r1 * t = 0 by field_simp [hr0]; ring, map_zero]
    linear_combination hc
  refine ⟨k, L, hT, a, v, hak, hvk, fun h0 => by simpa [v] using congr_fun h0 r1, ?_⟩
  rw [show {t : K | multiplicityAt L (a + t • v) 2} = Set.univ from Set.eq_univ_of_forall fun t => by
    set τ : Fin 3 → P3 K := fun j => X j + C ((a + t • v) j)
    have hLτ : bind₁ τ L = (C (c r0) * X r0 + C (c r1) * X r1) ^ 2 + X k * (C (c r0) * X r0 + C (c r1) * X r1) * bind₁ τ rT + X k ^ 2 * bind₁ τ S := by
      rw [hLeq]; simp only [map_add, map_mul, map_pow, show bind₁ τ (X k) = X k by simp [τ, hak, hvk]]
      rw [show bind₁ τ lT = C (c r0) * X r0 + C (c r1) * X r1 from hlf t, mul_assoc]
    refine ⟨fun m hm => ?_, fun h3 => ?_⟩
    · change coeff m (bind₁ τ L) = 0; rw [hLτ, coeff_add, coeff_add,
        show (C (c r0) * X r0 + C (c r1) * X r1 : P3 K) ^ 2 = X r0 * (X r0 * C (c r0 ^ 2)) + X r0 * (X r1 * C (2 * c r0 * c r1)) + X r1 * (X r1 * C (c r1 ^ 2)) by simp only [map_pow, map_mul, map_ofNat]; ring,
        show X k * (C (c r0) * X r0 + C (c r1) * X r1) * bind₁ τ rT = X k * (X r0 * (C (c r0) * bind₁ τ rT)) + X k * (X r1 * (C (c r1) * bind₁ τ rT)) by ring,
        show X k ^ 2 * bind₁ τ S = X k * (X k * bind₁ τ S) by ring, coeff_add, coeff_add, coeff_add]; simp [S1_cx _ _ _ m hm]
    · have h0 := h3 (Finsupp.single r0 2) (by simp); change coeff (Finsupp.single r0 2) (bind₁ τ L) = 0 at h0
      rw [hLτ, coeff_add, coeff_add,
        show coeff (Finsupp.single r0 2) (X k * (C (c r0) * X r0 + C (c r1) * X r1) * bind₁ τ rT) = 0 by rw [mul_assoc, coeff_X_mul', if_neg]; rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hkr0]; simp,
        show coeff (Finsupp.single r0 2) (X k ^ 2 * bind₁ τ S) = 0 by rw [pow_two, mul_assoc, coeff_X_mul', if_neg]; rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hkr0]; simp] at h0
      rw [show coeff (Finsupp.single r0 2) ((C (c r0) * X r0 + C (c r1) * X r1) ^ 2) = c r0 ^ 2 by
        rw [show (C (c r0) * X r0 + C (c r1) * X r1 : P3 K) ^ 2 = C (c r0 ^ 2) * monomial (Finsupp.single r0 2) 1 + C (2 * c r0 * c r1) * monomial (Finsupp.single r0 1 + Finsupp.single r1 1) 1 + C (c r1 ^ 2) * monomial (Finsupp.single r1 2) 1 by
          rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, show monomial (Finsupp.single r0 1 + Finsupp.single r1 1) (1 : K) = X r0 * X r1 by rw [X, X, monomial_mul, one_mul]]; simp only [map_pow, map_mul, map_ofNat]; ring,
          coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_monomial, coeff_monomial, coeff_monomial]
        simp [show Finsupp.single r0 1 + Finsupp.single r1 1 ≠ Finsupp.single r0 2 from fun h => by simpa [Finsupp.single_eq_of_ne hr1r0] using congr_arg (fun f : Fin 3 →₀ ℕ => f r1) h,
          show Finsupp.single r1 2 ≠ Finsupp.single r0 2 from fun h => by simpa [Finsupp.single_eq_of_ne hr1r0] using congr_arg (fun f : Fin 3 →₀ ℕ => f r1) h],
        add_zero, add_zero] at h0; exact pow_ne_zero 2 hr0 h0]
  exact Set.infinite_univ
theorem sec1_s4_deps : S4_Sec1Deps.{u} := ⟨S1_nl, S1_q3, S1_dl⟩
end Mo319724Proof

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2 Finsupp Derivation Matrix Finset WithTop
open scoped Classical
noncomputable section
abbrev S3_P (R:Type*) [CommSemiring R]:=MvPolynomial (Fin 3) R
abbrev S3_W:=WithTop ℤ
lemma S3_h:(0:S3_W)<=1:=by decide
abbrev S3_m:=Fin 3 →₀ ℕ
abbrev S3_o:=@WithTop.coe_add
abbrev S3_d {α:Type*} [AddCommMonoid α]:=@Finsupp.degree (Fin 3) α _
abbrev S3_8:=@MvPolynomial.homogeneousComponent
abbrev S3_PX:=@Polynomial.X
abbrev S3_PC:=@Polynomial.C
abbrev S3_PA:=@Polynomial.aeval
abbrev S3_c:=@MvPolynomial.coeff_monomial
abbrev S3_t {α:Type*} [Preorder α] {a b c:α}:=@le_trans α _ a b c
abbrev S3_l {α:Type*} [Preorder α] {a b c:α}:=@lt_of_lt_of_le α _ a b c
abbrev S3_g {α β:Sort*} {a b:α} (f:α → β):=@congrArg α β a b f
abbrev S3_A:=@algebraMap
abbrev S3_s {α:Type*} [Zero α]:=@Finsupp.single (Fin 3) α _
abbrev S3_n:=@Finsupp.notMem_support_iff
abbrev S3_aS:=@MvPolynomial.notMem_support_iff
abbrev S3_e:=@Finset.exists_ne_zero_of_sum_ne_zero
abbrev S3_L {α:Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] {a b:α}:=@le_add_of_nonneg_left α _ _ _ a b
abbrev S3_R {α:Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] {a b:α}:=@le_add_of_nonneg_right α _ _ _ a b
abbrev S3_Q (R:Type*) [Semiring R]:=Polynomial R
abbrev S3_b:=@MvPolynomial.bind₁
abbrev S3_M:=@MvPolynomial.monomial
abbrev S3_D:=@MvPolynomial.pderiv
abbrev S3_u:=@Fin.sum_univ_three
abbrev S3_p:=@Fin.prod_univ_three
abbrev S3_O:=@OMA.S_mo_319724_c2.orderAtLeast
abbrev S3_I:Fin 3 →₀ ℕ:=Finsupp.single 0 1
abbrev S3_J:Fin 3 →₀ ℕ:=Finsupp.single 1 1
abbrev S3_Z (n:ℕ):Fin 3 →₀ ℕ:=Finsupp.single 2 n
abbrev S3_F {R σ:Type*} [CommSemiring R] {p:MvPolynomial σ R} {m:σ →₀ ℕ}:=(@MvPolynomial.mem_support_iff R σ _ p m).mp
abbrev S3_G {R σ:Type*} [CommSemiring R] {p:MvPolynomial σ R} {m:σ →₀ ℕ}:=(@MvPolynomial.mem_support_iff R σ _ p m).mpr
abbrev S3_H:=@MvPolynomial.coeff_homogeneousComponent
abbrev S3_K:=@WithTop.coe_lt_coe
abbrev S3_E:=@WithTop.coe_le_coe
abbrev S3_B:=@add_le_add
abbrev S3_N:=@MvPolynomial.monomial_mul
abbrev S3_S:=@MvPolynomial.monomial_pow
abbrev S3_X:=@smul_eq_mul
abbrev S3_Y:=@nsmul_nonneg
abbrev S3_T:=@WithTop.ne_top_iff_exists
abbrev S3_U:=@min_le_right
abbrev S3_V:=@two_nsmul
abbrev S3_C:=@MvPolynomial.coeff_add
abbrev S3_w:=@Finset.sum_eq_single
abbrev S3_q:=@map_mul
abbrev S3_r:=@map_add
abbrev S3_i:=@add_zero
abbrev S3_j:=@if_neg
abbrev S3_x:=@MvPolynomial.coeff_sum
abbrev S3_y:=@Nat.zero_le
abbrev S3_z:=@map_pow
abbrev S3_a:=@map_one
abbrev S3_f:=@map_zero
abbrev S3_v:=@mul_zero
abbrev S3_4:=@zero_mul
abbrev S3_5:=@zero_add
abbrev S3_6:=@one_mul
abbrev S3_7:=@mul_one
abbrev S3_9:=@zero_pow
abbrev S3_ab:=@MvPolynomial.pderiv_mul
abbrev S3_ac:=@Finsupp.smul_single
abbrev S3_ad:=@succ_nsmul
abbrev S3_ae:=@min_le_left
abbrev S3_af:=@one_ne_zero
abbrev S3_ag:=@pow_ne_zero
abbrev S3_aj:=@MvPolynomial.C_mul_monomial
abbrev S3_ak:=@MvPolynomial.aeval_bind₁
abbrev S3_al:=@MvPolynomial.bind₁_X_right
abbrev S3_am:=@MvPolynomial.bind₁_C_right
abbrev S3_an:=@_root_.map_ofNat
abbrev S3_aq:=@MvPolynomial.support_add
abbrev S3_as:=@Derivation.leibniz_pow
abbrev S3_at:=@Derivation.map_one_eq_zero
abbrev S3_au:=@Matrix.cons_val_zero
abbrev S3_av:=@Matrix.cons_val_one
abbrev S3_aw:=@Matrix.cons_val_two
abbrev S3_ax:=@Polynomial.X_pow_dvd_iff
abbrev S3_aB:=@Finset.sum_congr
abbrev S3_aC:=@Finset.sum_eq_zero
abbrev S3_aD:=@MvPolynomial.pderiv_X
abbrev S3_aF:=@Matrix.head_cons
abbrev S3_aG:=@Matrix.tail_cons
abbrev S3_aH:=@MvPolynomial.coeff_pderiv
abbrev S3_aJ:=@Finsupp.single_apply
abbrev S3_aK:=@Finsupp.tsub_apply
abbrev S3_aL:=@MvPolynomial.aeval_X
abbrev S3_aR:=@if_pos
abbrev S3_aE:=@Ideal.span
abbrev S3_aI:=@Ideal.subset_span
abbrev S3_aM:=@Fin.forall_fin_succ
abbrev S3_aN:=@Finsupp.add_apply
abbrev S3_aO:=@Finsupp.ext_iff
abbrev S3_aP:=@Polynomial.aeval_algHom_apply
abbrev S3_aT:=@Or.inr
abbrev S3_aU:=@Or.inl
abbrev S3_aW {K:Type*} [CommSemiring K] (u:S3_Q K) (M:ℕ):=S3_PA (X 2:S3_P K) u*X 2^M
abbrev S3_aX {K:Type*} [CommSemiring K] (G:S3_P K):=S3_aE ({G,S3_D 0 G,S3_D 1 G,S3_D 2 G}:Set (S3_P K))
abbrev S3_k:=@MvPolynomial.pderiv_X_of_ne
section S3_0
variable {K L:Type u}[Field K][Field L][Algebra K L]
lemma S3_bI (ctx:DerivCtx K L) (r:Fin 2):ctx.D r 0=0:=by have h:=ctx.D_alg r 0;rwa[S3_f] at h
lemma S3_bb (Φ:Fin 3->S3_P K) (G:S3_P K) (p:Fin 3->K): eval p (S3_b Φ G)=eval (λk=>eval p (Φ k)) G:=by rw[←aeval_eq_eval,S3_ak];simp[aeval_eq_eval]
lemma S3_cr (G:S3_P K):S3_b X G=G:=by
 have h:S3_b (X:Fin 3->S3_P K)=AlgHom.id K (S3_P K):=by ext k;simp
 exact congrFun (S3_g DFunLike.coe h) G
lemma S3_bO (ctx:DerivCtx K L) (G:S3_P K) (x:Fin 3->L) (r:Fin 2): ctx.D r (aeval x G)=∑ i:Fin 3,pd G x i*ctx.D r (x i):=by
 induction G using MvPolynomial.induction_on with
 | C c=>simp[pd,ctx.D_alg]
 | add p q hp hq=>simp only[S3_r,ctx.D_add,hp,hq,pd,add_mul,sum_add_distrib]
 | mul_X p j hp=>
  simp only[S3_q,S3_aL,ctx.D_mul,hp,pd,S3_ab,S3_aD,S3_r,S3_q,Finset.sum_mul];symm;simp_rw[add_mul,sum_add_distrib];congr 1
  ·refine S3_aB rfl λi _=>by ring
  ·rw[S3_w j]
   ·simp
   ·intro i _ A
    simp[Pi.single_eq_of_ne (Ne.symm A)]
   ·intro h;exact absurd (mem_univ j) h
lemma S3_bG (ctx:DerivCtx K L) (G:S3_P K) (x:Fin 3->L) (hG:aeval x G=0) {i:Fin 3} (hi:pd G x i≠0): ∀k:Fin 3,jPair ctx x k*pd G x i=jPair ctx x i*pd G x k:=by
 have A:∑ j:Fin 3,pd G x j*ctx.D 0 (x j)=0:=by rw[←S3_bO ctx G x 0,hG,S3_bI]
 have h:∑ j:Fin 3,pd G x j*ctx.D 1 (x j)=0:=by rw[←S3_bO ctx G x 1,hG,S3_bI]
 rw[S3_u] at A h;intro k;fin_cases i<;>fin_cases k<;> simp only[jPair,jac,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]
 ·linear_combination ctx.D 0 (x 2)*h - ctx.D 1 (x 2)*A
 ·linear_combination ctx.D 1 (x 1)*A - ctx.D 0 (x 1)*h
 ·linear_combination ctx.D 1 (x 2)*A - ctx.D 0 (x 2)*h
 ·linear_combination ctx.D 0 (x 0)*h - ctx.D 1 (x 0)*A
 ·linear_combination ctx.D 0 (x 1)*h - ctx.D 1 (x 1)*A
 ·linear_combination ctx.D 1 (x 0)*A - ctx.D 0 (x 0)*h
lemma S3_bl (ctx:DerivCtx K L) (G:S3_P K) (x:Fin 3->L) (hG:aeval x G=0) {i:Fin 3} (E:pd G x i≠0): omega ctx G x=jPair ctx x i / pd G x i:=by
 unfold omega;split_ifs with B A
 ·exact (div_eq_div_iff B E).2 (S3_bG ctx G x hG E 0)
 ·exact (div_eq_div_iff A E).2 (S3_bG ctx G x hG E 1)
 ·have h:i=2:=by fin_cases i<;>tauto
  subst h;rfl
lemma S3_bh (Φ:Fin 3->S3_P K) (G:S3_P K) (j:Fin 3): S3_D j (S3_b Φ G)= ∑ i:Fin 3,S3_b Φ (S3_D i G)*S3_D j (Φ i):=by
 induction G using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>simp only[S3_r,hp,hq,add_mul,sum_add_distrib]
 | mul_X p k hp=>
  simp only[S3_q,S3_al,S3_ab,S3_aD,S3_r,hp];symm;simp_rw[add_mul,sum_add_distrib];congr 1
  ·rw[Finset.sum_mul]
   refine S3_aB rfl λi _=>by ring
  ·rw[S3_w k]
   ·simp
   ·intro i _ A;simp[Pi.single_eq_of_ne (Ne.symm A)]
   ·intro h;exact absurd (mem_univ k) h
lemma S3_b3 (Φ:Fin 3->S3_P K) (G:S3_P K) (x:Fin 3->L) (j:Fin 3): pd (S3_b Φ G) x j= ∑ i:Fin 3,pd G (λk=>aeval x (Φ k)) i*aeval x (S3_D j (Φ i)):=by simp only[pd,S3_bh,map_sum,S3_q,S3_ak]
lemma S3_bH (Φ:Fin 3->S3_P K) (G:S3_P K) (p:Fin 3->K) (j:Fin 3): eval p (S3_D j (S3_b Φ G))= ∑ i:Fin 3,eval (λk=>eval p (Φ k)) (S3_D i G)*eval p (S3_D j (Φ i)):=by have :=S3_b3 (L:=K) Φ G p j;simpa[pd,aeval_eq_eval] using this
def S3_bq {R: Type*}[CommRing R] (J:Fin 3->Fin 3->R):Fin 3->Fin 3->R
 | 0,0=>J 1 1*J 2 2 - J 1 2*J 2 1
 | 0,1=>J 1 2*J 2 0 - J 1 0*J 2 2
 | 0,2=>J 1 0*J 2 1 - J 1 1*J 2 0
 | 1,0=>J 2 1*J 0 2 - J 2 2*J 0 1
 | 1,1=>J 2 2*J 0 0 - J 2 0*J 0 2
 | 1,2=>J 2 0*J 0 1 - J 2 1*J 0 0
 | 2,0=>J 0 1*J 1 2 - J 0 2*J 1 1
 | 2,1=>J 0 2*J 1 0 - J 0 0*J 1 2
 | 2,2=>J 0 0*J 1 1 - J 0 1*J 1 0
lemma S3_cC {R: Type*}[CommRing R] (J:Fin 3->Fin 3->R) (j k:Fin 3): ∑ i:Fin 3,J i j*S3_bq J i k=if j=k then det3 J else 0:=by fin_cases j<;>fin_cases k<;>simp[S3_u,S3_bq,det3]<;>ring
lemma S3_cm {R: Type*}[CommRing R] (J:Fin 3->Fin 3->R) (i l:Fin 3): ∑ j:Fin 3,S3_bq J i j*J l j=if i=l then det3 J else 0:=by fin_cases i<;>fin_cases l<;>simp[S3_u,S3_bq,det3]<;>ring
lemma S3_b5 (ctx:DerivCtx K L) (Φ:Fin 3->S3_P K) (x:Fin 3->L) (i:Fin 3): jPair ctx (λk=>aeval x (Φ k)) i= ∑ j:Fin 3,S3_bq (λa b=>aeval x (S3_D b (Φ a))) i j*jPair ctx x j:=by have h:∀(r:Fin 2) (a:Fin 3),ctx.D r (aeval x (Φ a))=∑ b:Fin 3,aeval x (S3_D b (Φ a))*ctx.D r (x b):=λr a=>S3_bO ctx (Φ a) x r;fin_cases i<;> simp only[jPair,jac,h,S3_u,S3_bq]<;> ring
lemma S3_bf (ctx:DerivCtx K L) (Φ:Fin 3->S3_P K) (G:S3_P K) (x:Fin 3->L) (hG:aeval (λk=>aeval x (Φ k)) G=0) (U:∃i:Fin 3,pd G (λk=>aeval x (Φ k)) i≠0) (V:∃k:Fin 3,jPair ctx (λk=>aeval x (Φ k)) k≠0) (T:det3 (λa b=>aeval x (S3_D b (Φ a)))≠0): (∃j:Fin 3,pd (S3_b Φ G) x j≠0)∧ (∃k:Fin 3,jPair ctx x k≠0)∧ omega ctx (S3_b Φ G) x= (det3 (λa b=>aeval x (S3_D b (Φ a))))⁻¹*omega ctx G (λk=>aeval x (Φ k)):=by
 set y:Fin 3->L:=λk=>aeval x (Φ k);set J:Fin 3->Fin 3->L:=λa b=>aeval x (S3_D b (Φ a));have h:aeval x (S3_b Φ G)=0:=by rwa[S3_ak]
 obtain ⟨i₀,hi₀⟩:=U
 have B:∃j:Fin 3,pd (S3_b Φ G) x j≠0:=by
  by_contra hall;push Not at hall
  have :det3 J*pd G y i₀=0:=by
   have F:∑ j:Fin 3,S3_bq J i₀ j*pd (S3_b Φ G) x j=det3 J*pd G y i₀:=by
    calc ∑ j:Fin 3,S3_bq J i₀ j*pd (S3_b Φ G) x j
       =∑ j:Fin 3,S3_bq J i₀ j*∑ l:Fin 3,pd G y l*J l j:=by congr 1;ext j;rw[S3_b3]
       _=∑ l:Fin 3,(∑ j:Fin 3,S3_bq J i₀ j*J l j)*pd G y l:=by simp_rw[Finset.mul_sum,Finset.sum_mul];rw[Finset.sum_comm];congr 1;ext l;congr 1;ext j;ring
       _=∑ l:Fin 3,(if i₀=l then det3 J else 0)*pd G y l:=by congr 1;ext l;rw[S3_cm]
       _=det3 J*pd G y i₀:=by simp
   rw[←F];simp[hall]
  exact (mul_ne_zero T hi₀) this
 have E:∃k:Fin 3,jPair ctx x k≠0:=by
  obtain ⟨k₀,hk₀⟩:=V;by_contra hall;push Not at hall;have :jPair ctx y k₀=0:=by rw[S3_b5];simp[hall]
  exact hk₀ this
 obtain ⟨j₀,hj₀⟩:=B;refine ⟨⟨j₀,hj₀⟩,E,?_⟩;rw[S3_bl ctx (S3_b Φ G) x h hj₀,S3_bl ctx G y hG hi₀]
 have A:det3 J*jPair ctx x j₀=(jPair ctx y i₀ / pd G y i₀)*pd (S3_b Φ G) x j₀:=by
  have I:∑ i:Fin 3,J i j₀*jPair ctx y i=det3 J*jPair ctx x j₀:=by
   calc ∑ i:Fin 3,J i j₀*jPair ctx y i
      =∑ i:Fin 3,J i j₀*∑ k:Fin 3,S3_bq J i k*jPair ctx x k:=by congr 1;ext i;rw[S3_b5]
      _=∑ k:Fin 3,(∑ i:Fin 3,J i j₀*S3_bq J i k)*jPair ctx x k:=by simp_rw[Finset.mul_sum,Finset.sum_mul];rw[Finset.sum_comm];congr 1;ext k;congr 1;ext i;ring
      _=∑ k:Fin 3,(if j₀=k then det3 J else 0)*jPair ctx x k:=by congr 1;ext k;rw[S3_cC]
      _=det3 J*jPair ctx x j₀:=by simp
  rw[←I,S3_b3];rw[Finset.mul_sum];congr 1;ext i;have O:=S3_bG ctx G y hG hi₀ i;field_simp[hi₀];linear_combination J i j₀*O
 field_simp[T,hj₀,hi₀] at A ⊢;linear_combination A
lemma S3_bA (ctx:DerivCtx K L) (G H:S3_P K) (p:Fin 3->K) (i:Fin 3) (Y:transform G p i H) (x:Fin 3->L) (U:x i≠0) (hG:aeval (λj=>S3_A K L (p j)+x i*(if j=i then 1 else x j)) G=0) (V:∃a:Fin 3,pd G (λj=>S3_A K L (p j)+x i*(if j=i then 1 else x j)) a≠0) (W:∃k:Fin 3,jPair ctx (λj=>S3_A K L (p j)+x i*(if j=i then 1 else x j)) k≠0): aeval x H=0∧ (∃j:Fin 3,pd H x j≠0)∧ (∃k:Fin 3,jPair ctx x k≠0)∧ omega ctx H x= omega ctx G (λj=>S3_A K L (p j)+x i*(if j=i then 1 else x j)):=by
 let Φ:Fin 3->S3_P K:=λj=>C (p j)+X i*(if j=i then 1 else X j);have hΦ:(λk=>aeval x (Φ k))=λj=>S3_A K L (p j)+x i*(if j=i then 1 else x j):=by ext k;simp only[Φ,S3_r,aeval_C,S3_q,S3_aL];split_ifs<;>simp
 have A:aeval x H=0:=by
  have J:x i^2*aeval x H=0:=by have h:=S3_g (aeval x) Y;simp only[S3_q,S3_z,S3_aL,S3_ak] at h;change aeval (λk=>aeval x (Φ k)) G=x i^2*aeval x H at h;rw[hΦ,hG] at h;exact h.symm
  exact (mul_eq_zero.mp J).resolve_left (S3_ag 2 U)
 have I:det3 (λa b=>aeval x (S3_D b (Φ a)))=x i^2:=by fin_cases i<;> simp[Φ,det3,S3_aD]<;> ring
 have E:det3 (λa b=>aeval x (S3_D b (Φ a)))≠0:=by rw[I];exact S3_ag 2 U
 have B:∀j:Fin 3,pd (S3_b Φ G) x j=x i^2*pd H x j:=by intro j;show aeval x (S3_D j (S3_b Φ G))=x i^2*aeval x (S3_D j H);rw[show S3_b Φ G=X i^2*H from Y,S3_ab,S3_r,S3_q,S3_q,A,S3_v,S3_5,S3_z,S3_aL]
 have O:=S3_bf ctx Φ G x (hΦ.symm ▸ hG) (hΦ.symm ▸ V) (hΦ.symm ▸ W) E;obtain ⟨⟨j₀,hj₀⟩,hjp_x,homega⟩:=O;have hHj₀:pd H x j₀≠0:=by intro T;apply hj₀;rw[B j₀,T,S3_v]
 refine ⟨A,⟨j₀,hHj₀⟩,hjp_x,?_⟩;have F:omega ctx (S3_b Φ G) x=(x i^2)⁻¹*omega ctx H x:=by rw[S3_bl ctx (S3_b Φ G) x (by rw[S3_ak,hΦ,hG]) hj₀,S3_bl ctx H x A hHj₀,B j₀];field_simp[U,hHj₀]
 rw[F,I,hΦ] at homega;exact mul_left_cancel₀ (inv_ne_zero (S3_ag 2 U)) homega
lemma S3_bS {α β: Type*} {s:Set α} {t:Set β} {f:α->β} (ht:t.Finite) (hinj:Set.InjOn f s) (hmap:Set.MapsTo f s t):s.Finite:=(ht.subset hmap.image_subset).of_finite_image hinj
lemma S3_b6 (G H:S3_P K) (p:Fin 3->K) (i:Fin 3) (hT:transform G p i H) (hG:(SingSet G).Finite) (hExc:(SingSet H ∩{q:Fin 3->K|q i=0}).Finite): (SingSet H).Finite:=by
 let Φ:Fin 3->S3_P K:=λj=>C (p j)+X i*(if j=i then 1 else X j);let φ:(Fin 3->K)->(Fin 3->K):=λq j=>p j+q i*(if j=i then 1 else q j);have hΦ_eval:∀q k,eval q (Φ k)=φ q k:=by intro q k;simp only[Φ,φ,S3_r,eval_C,S3_q,eval_X];split_ifs<;>simp
 have Y:(SingSet H ∩{q:Fin 3->K|q i≠0}).Finite:=by
  have U:Set.InjOn φ (SingSet H ∩{q|q i≠0}):=by
   intro q₁ hq₁ q₂ hq₂ V;have A:q₁ i=q₂ i:=by have h:=congrFun V i;simp only[φ,if_true,S3_7] at h;exact add_left_cancel h
   ext j
   by_cases hji:j=i
   ·exact hji ▸ A
   ·have h:=congrFun V j
    simp only[φ,S3_j hji] at h;rw[A] at h;exact mul_left_cancel₀ hq₂.2 (add_left_cancel h)
  have T:Set.MapsTo φ (SingSet H ∩{q|q i≠0}) (SingSet G):=by
   intro q hq;have ha:q i≠0:=hq.2;have B:(λk=>eval q (Φ k))=φ q:=funext (hΦ_eval q);have hc:eval (φ q) G=0:=by have h:=S3_g (eval q) hT;simp only[S3_q,S3_z,eval_X] at h;change eval q (S3_b Φ G)=q i^2*eval q H at h;rw[S3_bb,B] at h;rw[h,hq.1.1,S3_v]
   refine ⟨hc,λa=>?_⟩;let J:Fin 3->Fin 3->K:=λa b=>eval q (S3_D b (Φ a));have W:det3 J=q i^2:=by fin_cases i<;> simp[J,Φ,det3,S3_aD]<;> ring
   have I:∀j:Fin 3,eval q (S3_D j (S3_b Φ G))=0:=by intro j;rw[show S3_b Φ G=X i^2*H from hT,S3_ab,S3_r,S3_q,S3_q,hq.1.1,hq.1.2 j,S3_v,S3_v,S3_i]
   have O:det3 J*eval (φ q) (S3_D a G)=0:=by
    have F:∑ j:Fin 3,S3_bq J a j*eval q (S3_D j (S3_b Φ G))=det3 J*eval (φ q) (S3_D a G):=by
     calc ∑ j:Fin 3,S3_bq J a j*eval q (S3_D j (S3_b Φ G))
        =∑ j:Fin 3,S3_bq J a j*∑ l:Fin 3,eval (φ q) (S3_D l G)*J l j:=by congr 1;ext j;rw[S3_bH,B]
        _=∑ l:Fin 3,(∑ j:Fin 3,S3_bq J a j*J l j)*eval (φ q) (S3_D l G):=by simp_rw[Finset.mul_sum,Finset.sum_mul];rw[Finset.sum_comm];congr 1;ext l;congr 1;ext j;ring
        _=∑ l:Fin 3,(if a=l then det3 J else 0)*eval (φ q) (S3_D l G):=by congr 1;ext l;rw[S3_cm]
        _=det3 J*eval (φ q) (S3_D a G):=by simp
    rw[←F];simp[I]
   exact (mul_eq_zero.mp O).resolve_left (W ▸ S3_ag 2 ha)
  exact S3_bS hG U T
 have E:SingSet H=(SingSet H ∩{q|q i=0})∪(SingSet H ∩{q|q i≠0}):=by ext q;by_cases h:q i=0<;>simp[h]
 rw[E];exact hExc.union Y
lemma S3_bB (G:S3_P K) (Φ Ψ:Fin 3->S3_P K) (hΨΦ:∀k,S3_b Φ (Ψ k)=X k) (hΦΨ:∀k,S3_b Ψ (Φ k)=X k) (hG:(SingSet G).Finite): (SingSet (S3_b Φ G)).Finite:=by
 let φ:(Fin 3->K)->(Fin 3->K):=λp k=>eval p (Φ k);let ψ:(Fin 3->K)->(Fin 3->K):=λq k=>eval q (Ψ k);have A:∀p,ψ (φ p)=p:=by intro p;ext k;have :=S3_g (eval p) (hΨΦ k);rw[S3_bb,eval_X] at this;exact this
 have hinj:Function.Injective φ:=λp₁ p₂ h=>by rw[←A p₁,←A p₂,h]
 have F:Set.MapsTo φ (SingSet (S3_b Φ G)) (SingSet G):=by
  intro p J;have I:eval (φ p) G=0:=by have :=J.1;rwa[S3_bb] at this
  refine ⟨I,λa=>?_⟩;have B:S3_b Ψ (S3_b Φ G)=G:=by rw[bind₁_bind₁];convert S3_cr G using 1;have :(λi=>(S3_b Ψ) (Φ i))=X:=funext hΦΨ;rw[this]
  rw[←B,S3_bH];have E:(λk=>eval (φ p) (Ψ k))=p:=A p;rw[E];simp[J.2]
 exact S3_bS hG hinj.injOn F
lemma S3_bC[IsAlgClosed K] (G:S3_P K) (hfin:(SingSet G).Finite): ∃(M:ℕ) (u:S3_Q K),1<=M∧u.coeff 0≠0∧ S3_aW u M∈ S3_aX G:=by
 let I:Ideal (S3_P K):=S3_aE {G,S3_D 0 G,S3_D 1 G,S3_D 2 G}
 have V:MvPolynomial.zeroLocus K I=SingSet G:=by
  rw[MvPolynomial.zeroLocus_span];ext p;simp only[Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,SingSet,aeval_eq_eval];constructor
  ·intro h
   refine ⟨h G (S3_aU rfl),λi=>?_⟩;fin_cases i
   ·exact h _ (S3_aT (S3_aU rfl))
   ·exact h _ (S3_aT (S3_aT (S3_aU rfl)))
   ·exact h _ (S3_aT (S3_aT (S3_aT rfl)))
  ·rintro ⟨h0,hi⟩ q (rfl|rfl|rfl|rfl)
   ·exact h0
   ·exact hi 0
   ·exact hi 1
   ·exact hi 2
 let O:Finset K:=(hfin.image (λp:Fin 3->K=>p 2)).toFinset.erase 0;let u0:S3_Q K:=∏ a∈O,(S3_PX - S3_PC a);have B:u0.coeff 0≠0:=by rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod];exact Finset.prod_ne_zero_iff.mpr λa ha=>by simp only[Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,zero_sub,neg_ne_zero];exact (mem_erase.mp ha).1
 let P:S3_P K:=S3_PA (X 2) u0*X 2
 have A:P∈MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I):=by
  rw[V,MvPolynomial.mem_vanishingIdeal_iff];intro p T;simp only[P,S3_q,S3_aL,aeval_eq_eval]
  by_cases hz:p 2=0
  ·simp[hz]
  ·have E:p 2∈O:=by
    rw[mem_erase,Set.Finite.mem_toFinset];exact ⟨hz,⟨p,T,rfl⟩⟩
   have F:eval p (S3_PA (X 2:S3_P K) u0)=0:=by rw[←aeval_eq_eval,←S3_aP,S3_aL];change Polynomial.eval (p 2) u0=0;rw[Polynomial.eval_prod];exact prod_eq_zero E (by simp)
   simp[F]
 rw[MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at A;obtain ⟨m,U⟩:=A;let M:ℕ:=max m 1
 have J:P^M∈I:=by
  have :M=m+(M - m):=by omega
  rw[this,pow_add];exact I.mul_mem_right _ U
 refine ⟨M,u0^M,le_max_right m 1,?_,?_⟩
 ·rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,←Polynomial.coeff_zero_eq_eval_zero]
  exact S3_ag M B
 ·convert J using 1
  simp only[S3_aW,P,mul_pow,S3_z]
lemma S3_bi (G:S3_P K) (P Q:S3_P K) (hP:∀i:Fin 2,S3_D i.castSucc P=0) (hQ:∀i:Fin 2,S3_D i.castSucc Q=0) (M:ℕ) (u:S3_Q K) (za:S3_aW u M∈ S3_aX G):
  let Φ:Fin 3->S3_P K:=![X 0+P,X 1+Q,X 2];let G':=S3_b Φ G
  S3_aW u M∈
   S3_aX G':=by
 intro Φ G';let I':Ideal (S3_P K):=S3_aE {G',S3_D 0 G',S3_D 1 G',S3_D 2 G'};have A:S3_b Φ (S3_D 0 G)=S3_D 0 G':=by change _=S3_D 0 (S3_b Φ G);rw[S3_bh,S3_u];have V:S3_D 0 P=0:=hP 0;have T:S3_D 0 Q=0:=hQ 0;simp[Φ,V,T]
 have h:S3_b Φ (S3_D 1 G)=S3_D 1 G':=by change _=S3_D 1 (S3_b Φ G);rw[S3_bh,S3_u];have U:S3_D 1 P=0:=hP 1;have O:S3_D 1 Q=0:=hQ 1;simp[Φ,U,O]
 have B:S3_D 2 G'=S3_b Φ (S3_D 2 G)+S3_D 2 P*S3_b Φ (S3_D 0 G)+S3_D 2 Q*S3_b Φ (S3_D 1 G):=by change S3_D 2 (S3_b Φ G)=_;rw[S3_bh,S3_u];simp[Φ];ring
 have F:∀g∈({G,S3_D 0 G,S3_D 1 G,S3_D 2 G}: Set (S3_P K)),S3_b Φ g∈I':=by
  rintro g (rfl|rfl|rfl|rfl)
  ·exact S3_aI (S3_aU rfl)
  ·rw[A];exact S3_aI (S3_aT (S3_aU rfl))
  ·rw[h];exact S3_aI (S3_aT (S3_aT (S3_aU rfl)))
  ·have Y:S3_b Φ (S3_D 2 G)=S3_D 2 G' - S3_D 2 P*S3_D 0 G' - S3_D 2 Q*S3_D 1 G':=by
    rw[←A,←h];linear_combination -B
   rw[Y];exact I'.sub_mem (I'.sub_mem (S3_aI (S3_aT (S3_aT (S3_aT rfl)))) (I'.mul_mem_left _ (S3_aI (S3_aT (S3_aU rfl))))) (I'.mul_mem_left _ (S3_aI (S3_aT (S3_aT (S3_aU rfl)))))
 have E:S3_b Φ (S3_aW u M)∈I':=by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ za
  ·exact F
  ·simp
  ·intro x y _ _ J W;rw[S3_r];exact I'.add_mem J W
  ·intro a x _ J;rw[S3_X,S3_q];exact I'.mul_mem_left _ J
 have I:S3_b Φ (S3_aW u M)=S3_aW u M:=by rw[S3_q,S3_z,S3_al,←S3_aP];simp[Φ]
 rwa[I] at E
end S3_0
section S3_1
variable {K L Res:Type u}[Field K][Field L][Algebra K L][Field Res][Algebra K Res]
lemma S3_bY (vc:ValCtx K L Res):vc.v 1=0:=by have :=vc.v_alg 1 S3_af;rwa[S3_a] at this
lemma S3_bK (vc:ValCtx K L Res) (a b:L): min (vc.v a) (vc.v b)<=vc.v (a - b):=by rw[sub_eq_add_neg,←vc.v_neg b];exact vc.v_add_min a (-b)
lemma S3_bc (vc:ValCtx K L Res) {a b:L} (h:vc.v a < vc.v b): vc.v (a+b)=vc.v a:=by
 refine le_antisymm ?_ ?_
 ·by_contra hlt
  push Not at hlt;have B:vc.v a < min (vc.v (a+b)) (vc.v (-b)):=by rw[vc.v_neg];exact lt_min hlt h
  have A:min (vc.v (a+b)) (vc.v (-b))<=vc.v a:=by have :=vc.v_add_min (a+b) (-b);rwa[add_neg_cancel_right] at this
  exact lt_irrefl _ (S3_l B A)
 ·calc vc.v a=min (vc.v a) (vc.v b):=(min_eq_left h.le).symm
     _<=vc.v (a+b):=vc.v_add_min a b
lemma S3_cs (vc:ValCtx K L Res) {ι: Type*} (s:Finset ι) (f:ι->L) (e:S3_W) (he:e < ⊤) (h:∀i∈s,e < vc.v (f i)): e < vc.v (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa[vc.v_zero] using he
 | @insert x s hx ih=>rw[Finset.sum_insert hx];exact S3_l (lt_min (h x (Finset.mem_insert_self x s)) (ih λi hi=>h i (Finset.mem_insert_of_mem hi))) (vc.v_add_min _ _)
lemma S3_ct (vc:ValCtx K L Res) {ι: Type*} (s:Finset ι) (f:ι->L) (e:S3_W) (h:∀i∈s,e<=vc.v (f i)): e<=vc.v (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[vc.v_zero]
 | @insert x s hx ih=>rw[Finset.sum_insert hx];exact S3_t (le_min (h x (Finset.mem_insert_self x s)) (ih λi hi=>h i (Finset.mem_insert_of_mem hi))) (vc.v_add_min _ _)
lemma S3_aA (vc:ValCtx K L Res) (a:L) (n:ℕ): vc.v (a^n)=n•vc.v a:=by
 induction n with
 | zero=>simp[S3_bY]
 | succ n ih=>rw[pow_succ,vc.v_mul,ih,S3_ad]
lemma S3_cA (vc:ValCtx K L Res) {ι: Type*} (s:Finset ι) (f:ι->L): vc.v (∏ i∈s,f i)=∑ i∈s,vc.v (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[S3_bY]
 | @insert x s hx ih=>rw[Finset.prod_insert hx,vc.v_mul,ih,Finset.sum_insert hx]
lemma S3_a5 (vc:ValCtx K L Res) (c:K): (0:S3_W)<=vc.v (S3_A K L c):=by
 by_cases hc:c=0
 ·simp[hc,vc.v_zero]
 ·simp[vc.v_alg c hc]
lemma S3_aV (vc:ValCtx K L Res) {a b:L} (hb:b≠0) (h:vc.v b<=vc.v a):vc.isInt (a / b):=by
 rw[vc.isInt_iff];obtain ⟨E,B⟩:=S3_T.mp (mt (vc.v_eq_top b).mp hb);have A:vc.v (a / b)+vc.v b=vc.v a:=by rw[←vc.v_mul,div_mul_cancel₀ a hb]
 cases hab:vc.v (a / b) with
 | top=>simp
 | coe q=>rw[hab,←B] at A;rw[←B,←A] at h;have :(E:ℤ)<=q+E:=S3_E.mp (by simpa[←WithTop.coe_add] using h);exact S3_E.mpr (by omega)
lemma S3_cn (vc:ValCtx K L Res) {a b:L} (hb:b≠0): vc.v (a / b)+vc.v b=vc.v a:=by rw[←vc.v_mul,div_mul_cancel₀ a hb]
lemma S3_bT {a b:WithTop ℤ} {c:ℤ} (h:a+(c:WithTop ℤ)<=b+(c:WithTop ℤ)):a<=b:=by
 cases a with
 | top=>
  cases b with
  | top=>rfl
  | coe y=>
   have :(⊤ : WithTop ℤ)<=((y+c:ℤ):WithTop ℤ):=by simpa[←WithTop.coe_add] using h
   exact absurd this (by simp)
 | coe x=>
  cases b with
  | top=>exact le_top
  | coe y=>have :x+c<=y+c:=S3_E.mp (by simpa[←WithTop.coe_add] using h);exact S3_E.mpr (by omega)
lemma S3_bZ (vc:ValCtx K L Res) (x:Fin 3->L) (m:S3_m) (c:K) (e:S3_W) (he:e<=∑ k:Fin 3,m k•vc.v (x k)): e<=vc.v (aeval x (S3_M m c)):=by
 rw[aeval_monomial]
 have hf:vc.v (∏ k∈m.support,x k^m k)=∑ k:Fin 3,m k•vc.v (x k):=by
  rw[S3_cA]
  calc ∑ k∈m.support,vc.v (x k^m k)
     =∑ k∈m.support,m k•vc.v (x k):=by congr 1;ext k;exact S3_aA vc (x k) (m k)
     _=∑ k:Fin 3,m k•vc.v (x k):=by apply Finset.sum_subset (subset_univ _);intro k _ A;have :m k=0:=S3_n.mp A;simp[this]
 have h:(m.prod λk e=>x k^e)=∏ k∈m.support,x k^m k:=rfl;rw[vc.v_mul,h,hf];have B:(0:S3_W)<=vc.v (S3_A K L c):=S3_a5 vc c
 calc e=0+e:=(S3_5 e).symm
    _<=vc.v (S3_A K L c)+∑ k:Fin 3,m k•vc.v (x k):=S3_B B he
lemma S3_bu (vc:ValCtx K L Res) (x:Fin 3->L) (P:S3_P K) (e:S3_W) (h:∀m∈P.support,e<=∑ k:Fin 3,m k•vc.v (x k)): e<=vc.v (aeval x P):=by
 conv_rhs=>rw[P.as_sum,map_sum]
 exact S3_ct vc P.support _ e λm hm=>S3_bZ vc x m (coeff m P) e (h m hm)
lemma S3_co (vc:ValCtx K L Res) (x:Fin 3->L) (P:S3_P K) (e:S3_W) (he:e < ⊤) (h:∀m∈P.support,e < ∑ k:Fin 3,m k•vc.v (x k)): e < vc.v (aeval x P):=by
 conv_rhs=>rw[P.as_sum,map_sum]
 refine S3_cs vc P.support _ e he λm hm=>?_;rw[aeval_monomial]
 have hf:vc.v (m.prod λk e=>x k^e)=∑ k:Fin 3,m k•vc.v (x k):=by
  change vc.v (∏ k∈m.support,x k^m k)=_;rw[S3_cA]
  calc ∑ k∈m.support,vc.v (x k^m k)
     =∑ k∈m.support,m k•vc.v (x k):=by congr 1;ext k;exact S3_aA vc (x k) (m k)
     _=∑ k:Fin 3,m k•vc.v (x k):=by apply Finset.sum_subset (subset_univ _);intro k _ A;simp[S3_n.mp A]
 rw[vc.v_mul,hf];have B:(0:S3_W)<=vc.v (S3_A K L (coeff m P)):=S3_a5 vc _
 calc e=0+e:=(S3_5 e).symm
   _ < 0+∑ k:Fin 3,m k•vc.v (x k):=by simpa using h m hm
    _<=vc.v (S3_A K L (coeff m P))+∑ k:Fin 3,m k•vc.v (x k):=add_le_add_left B _
lemma S3_bP (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀k,vc.isInt (x k)) (P:S3_P K): vc.isInt (aeval x P):=by rw[vc.isInt_iff];apply S3_bu vc x P 0;intro m _;exact Finset.sum_nonneg λk _=>S3_Y ((vc.isInt_iff (x k)).mp (hx k)) (m k)
lemma S3_cD (vc:ValCtx K L Res) {a b:L} (F:vc.isInt a) (hb:vc.isInt b): vc.isInt (jac vc.1 a b):=by
 rw[vc.isInt_iff];have E:=(vc.isInt_iff _).mp (vc.v_D 0 a F);have A:=(vc.isInt_iff _).mp (vc.v_D 1 a F);have B:=(vc.isInt_iff _).mp (vc.v_D 0 b hb);have h:=(vc.isInt_iff _).mp (vc.v_D 1 b hb);unfold jac;refine S3_t (le_min ?_ ?_) (S3_bK vc _ _)
 ·rw[vc.v_mul];exact add_nonneg E h
 ·rw[vc.v_mul];exact add_nonneg A B
lemma S3_bn (vc:ValCtx K L Res) (G:S3_P K) (x:Fin 3->L) (T:∀k,vc.isInt (x k)) (hG:aeval x G=0) {i:Fin 3} (U:vc.resEval x T (S3_D i G)≠0): vc.isInt (omega vc.1 G x):=by
 have A:¬(1:S3_W)<=vc.v (pd G x i):=by intro h;exact U ((vc.resEval_eq_zero_iff x T (S3_D i G)).mpr h)
 have B:(0:S3_W)<=vc.v (pd G x i):=(vc.isInt_iff _).mp (S3_bP vc x T (S3_D i G))
 have E:vc.v (pd G x i)=0:=by
  cases hv:vc.v (pd G x i) with
  | top=>exfalso;exact A (hv ▸ le_top)
  | coe n=>
   rw[hv] at B A;have h0:(0:ℤ)<=n:=S3_E.mp B;have h1:¬(1:ℤ)<=n:=λh=>A (S3_E.mpr h);have O:n=0:=by omega
   simp[O]
 have F:pd G x i≠0:=by intro J;rw[J,vc.v_zero] at E;exact absurd E (by simp)
 rw[S3_bl vc.1 G x hG F];have I:vc.isInt (jPair vc.1 x i):=by fin_cases i<;>exact S3_cD vc (T _) (T _)
 exact S3_aV vc F (E ▸(vc.isInt_iff _).mp I)
lemma S3_bd (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀k,vc.isInt (x k)) {k:Fin 3} (h:(1:S3_W)<=vc.v (x k)): vc.resEval x hx (X k)=0:=(vc.resEval_eq_zero_iff x hx (X k)).mpr (by simpa[S3_aL] using h)
lemma S3_bU[IsAlgClosed K] (vc:ValCtx K L Res) (H:S3_P K) (hfin:(SingSet H).Finite) (y:Fin 3->L) (hy:∀k,vc.isInt (y k)) (hH:aeval y H=0) (hz:(1:S3_W)<=vc.v (y 2)): (∃i:Fin 3,vc.resEval y hy (S3_D i H)≠0)∨ (∃p∈SingSet H,p 2=0∧ ∀k:Fin 3,vc.resEval y hy (X k)=S3_A K Res (p k)):=by
 by_contra h;push Not at h;obtain ⟨O,V⟩:=h;let I:Ideal (S3_P K):=S3_aE {H,S3_D 0 H,S3_D 1 H,S3_D 2 H,X 2};let S0:Set (Fin 3->K):=SingSet H ∩{p|p 2=0};have hS0_fin:S0.Finite:=hfin.inter_of_left _
 have hZ:MvPolynomial.zeroLocus K I=S0:=by
  rw[MvPolynomial.zeroLocus_span];ext p;simp only[Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,S0,Set.mem_inter_iff,SingSet,aeval_eq_eval];constructor
  ·intro E
   refine ⟨⟨E H (S3_aU rfl),λi=>?_⟩,?_⟩
   ·fin_cases i
    ·exact E _ (S3_aT (S3_aU rfl))
    ·exact E _ (S3_aT (S3_aT (S3_aU rfl)))
    ·exact E _ (S3_aT (S3_aT (S3_aT (S3_aU rfl))))
   ·simpa using E (X 2) (S3_aT (S3_aT (S3_aT (S3_aT rfl))))
  ·rintro ⟨⟨h0,hi⟩,hz0⟩ q (rfl|rfl|rfl|rfl|rfl)
   ·exact h0
   ·exact hi 0
   ·exact hi 1
   ·exact hi 2
   ·simpa using hz0
 have J:∀p∈hS0_fin.toFinset,∃k:Fin 3,vc.resEval y hy (X k)≠S3_A K Res (p k):=by intro p E;have T:=hS0_fin.mem_toFinset.mp E;exact V p T.1 T.2
 choose kp hkp using λp:hS0_fin.toFinset=>J p.1 p.2
 let Q:S3_P K:=∏ p:hS0_fin.toFinset,(X (kp p)- C (p.1 (kp p)));have A:Q∈MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I):=by rw[hZ,MvPolynomial.mem_vanishingIdeal_iff];intro p E;simp only[Q,map_prod,map_sub,S3_aL,aeval_C];exact prod_eq_zero (mem_univ ⟨p,hS0_fin.mem_toFinset.mpr E⟩) (by simp)
 rw[MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at A;obtain ⟨m,Y⟩:=A
 have B:∀f∈I,vc.resEval y hy f=0:=by
  intro f hf;refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  ·rintro g (rfl|rfl|rfl|rfl|rfl)
   ·exact (vc.resEval_eq_zero_iff y hy g).mpr (by rw[hH,vc.v_zero];exact le_top)
   ·exact O 0
   ·exact O 1
   ·exact O 2
   ·exact S3_bd vc y hy hz
  ·exact S3_f _
  ·intro a b _ _ ha hb;simp[S3_r,ha,hb]
  ·intro a b _ hb;simp[S3_X,S3_q,hb]
 have F:vc.resEval y hy (Q^m)=0:=B _ Y;rw[S3_z] at F;have W:vc.resEval y hy Q=0:=eq_zero_of_pow_eq_zero F;have U:vc.resEval y hy Q≠0:=by simp only[Q,map_prod,map_sub];refine Finset.prod_ne_zero_iff.mpr λp _=>sub_ne_zero.mpr ?_;have hC:vc.resEval y hy (C (p.1 (kp p)))=S3_A K Res (p.1 (kp p)):=AlgHom.commutes _ _;rw[hC];exact hkp p
 exact U W
lemma S3_bQ (vc:ValCtx K L Res) (w:S3_Q K) (t:L) (hw:w.coeff 0≠0) (F:(1:S3_W)<=vc.v t): vc.v (S3_PA t w)=0:=by
 have h:w=S3_PC (w.coeff 0)+S3_PX*w.divX:=(Polynomial.X_mul_divX_add w).symm.trans (add_comm _ _);rw[h,S3_r,S3_q,Polynomial.aeval_C,Polynomial.aeval_X];have E:vc.v (S3_A K L (w.coeff 0))=0:=vc.v_alg _ hw
 have A:(0:S3_W)< vc.v (t*S3_PA t w.divX):=by
  rw[vc.v_mul];have B:(0:S3_W)<=vc.v (S3_PA t w.divX):=by rw[Polynomial.aeval_eq_sum_range];refine S3_ct vc _ _ 0 λi _=>?_;rw[Algebra.smul_def,vc.v_mul,S3_aA];exact add_nonneg (S3_a5 vc _) (S3_Y (S3_t S3_h F) i)
  calc (0:S3_W)< 1:=by decide
     _<=vc.v t+vc.v (S3_PA t w.divX):=S3_B F B
 rw[S3_bc vc (E ▸ A),E]
lemma S3_ao (G:S3_P K) (d:ℕ): S3_O G 0 d↔∀m∈G.support,d<=S3_d m:=by
 have B:S3_b (λi:Fin 3=>X i+C ((0:Fin 3->K) i)) G=G:=by convert S3_cr G using 1;ext i;simp
 change (∀m:S3_m,S3_d m < d->coeff m (S3_b (λi=>X i+C ((0:Fin 3->K) i)) G)=0)↔_;rw[B];constructor
 ·intro h m E
  by_contra A;push Not at A;exact (S3_F E) (h m A)
 ·intro h m A
  by_contra hne;exact not_le_of_gt A (h m (S3_G hne))
lemma S3_aa (m:S3_m): S3_d m=m 0+m 1+m 2:=by
 rw[S3_d,Finsupp.degree_eq_weight_one];change ∑ k∈m.support,m k*1=m 0+m 1+m 2
 calc ∑ k∈m.support,m k*1
    =∑ k∈m.support,m k:=by simp
    _=∑ k:Fin 3,m k:=by apply Finset.sum_subset (subset_univ _);intro k _ h;exact S3_n.mp h
    _=m 0+m 1+m 2:=by simp[S3_u]
lemma S3_a2 (Φ:Fin 3->S3_P K) (m:S3_m) (a:K): S3_b Φ (S3_M m a)=C a*∏ k:Fin 3,(Φ k)^m k:=by rw[monomial_eq,S3_q,S3_am];congr 1;change S3_b Φ (∏ k∈m.support,X k^m k)=_;rw[map_prod];simp only[S3_z,S3_al];apply prod_subset (subset_univ _);intro k _ h;simp[S3_n.mp h]
def S3_by (m:S3_m) (i:Fin 3) (d:ℕ):S3_m:=Finsupp.equivFunOnFinite.symm (Function.update m i d)
@[simp]
lemma S3_bL (m:S3_m) (i j:Fin 3) (d:ℕ): S3_by m i d j=if j=i then d else m j:=by simp[S3_by,Function.update_apply]
def S3_bj (G:S3_P K) (i:Fin 3):
  S3_P K:=∑ m∈G.support,S3_M (S3_by m i (S3_d m-2)) (coeff m G)
lemma S3_bV (i:Fin 3) (m:S3_m) (a:K): S3_b (λj:Fin 3=>C ((0:Fin 3->K) j)+X i*(if j=i then 1 else X j)) (S3_M m a)=S3_M (S3_by m i (S3_d m)) a:=by
 rw[S3_a2];have h:S3_M (S3_by m i (S3_d m)) a=C a*∏ k:Fin 3,(X k:S3_P K)^(S3_by m i (S3_d m) k):=by rw[monomial_eq];congr 1;change ∏ k∈(S3_by m i (S3_d m)).support,_=_;apply prod_subset (subset_univ _);intro k _ A;simp[S3_n.mp A]
 rw[h];congr 1;fin_cases i<;> simp[S3_p,S3_aa]<;> ring
lemma S3_a4 (i:Fin 3) (r:ℕ) (m:S3_m) (a:K): (X i:S3_P K)^r*S3_M m a=S3_M (m+S3_s i r) a:=by
 rw[show (X i:S3_P K)^r=S3_M (S3_s i r) 1 by
  rw[X,S3_S,one_pow,S3_ac,S3_X,S3_7],S3_N,S3_6,add_comm]
lemma S3_bs (G:S3_P K) (i:Fin 3) (h:S3_O G 0 2): transform G 0 i (S3_bj G i):=by
 rw[S3_ao] at h;let Φ:Fin 3->S3_P K:=λj=>C ((0:Fin 3->K) j)+X i*(if j=i then 1 else X j);show S3_b Φ G=X i^2*S3_bj G i
 conv_lhs=>rw[G.as_sum,map_sum]
 rw[S3_bj,Finset.mul_sum];refine S3_aB rfl λm hm=>?_;have hd:2<=S3_d m:=h m hm;rw[S3_bV,S3_a4];refine S3_g (λe=>S3_M e (coeff m G)) (Finsupp.ext λj=>?_);rw[S3_bL,S3_aN,S3_bL,S3_aJ]
 by_cases hji:j=i
 ·simp[hji];omega
 ·simp[hji,Ne.symm hji]
lemma S3_b7 (G:S3_P K) (F:S3_O G 0 2): G=S3_8 2 G+ ∑ m∈G.support.filter (λm=>3<=S3_d m),S3_M m (coeff m G):=by
 rw[S3_ao] at F;ext m;rw[S3_C,S3_H,S3_x]
 by_cases h2:S3_d m=2
 ·rw[S3_aR h2]
  have A:∑ x∈G.support.filter (λm=>3<=S3_d m),coeff m (S3_M x (coeff x G))=0:=by refine S3_aC λx hx=>?_;rw[S3_c,S3_j];intro h;subst h;have :=(mem_filter.mp hx).2;omega
  rw[A,S3_i]
 ·rw[S3_j h2,S3_5]
  by_cases hm:m∈G.support
  ·have h3:3<=S3_d m:=by have :=F m hm;omega
   rw[S3_w m]
   ·simp
   ·intro x _ h;simp[S3_c,h]
   ·intro B;exact absurd (mem_filter.mpr ⟨hm,h3⟩) B
  ·have E:coeff m G=0:=S3_aS.mp hm
   rw[E];symm;refine S3_aC λx hx=>?_;rw[S3_c,S3_j];intro h;subst h;exact hm (mem_filter.mp hx).1
lemma S3_ar (e:S3_W) (he:(0:S3_W)<=e) {a b:ℕ} (hab:a<=b): a•e<=b•e:=nsmul_le_nsmul_left he hab
lemma S3_b0 (vc:ValCtx K L Res) (x:Fin 3->L) (e:S3_W) (h:∀k,e<=vc.v (x k)) (m:S3_m): (S3_d m)•e<=∑ k:Fin 3,m k•vc.v (x k):=by rw[S3_aa,add_nsmul,add_nsmul,S3_u];exact S3_B (S3_B (nsmul_le_nsmul_right (h 0) _) (nsmul_le_nsmul_right (h 1) _)) (nsmul_le_nsmul_right (h 2) _)
lemma S3_ai {K:Type u}[Field K] (P:S3_P K): coeff 0 P=eval 0 P:=by
 rw[eval_eq,S3_w 0]
 ·simp
 ·intro m _ B
  have ⟨k,hk⟩:∃k:Fin 3,m k≠0:=by by_contra h;push Not at h;exact B (Finsupp.ext h)
  have A:(∏ x∈m.support,((0:Fin 3->K) x)^m x)=0:=prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (by simp[S3_9 hk]);rw[A,S3_v]
 ·intro E
  simp[S3_aS.mp E]
lemma S3_ay (i:Fin 3) (P:S3_P K) (hP:∀m∈P.support,m i=0):S3_D i P=0:=by
 ext m;rw[S3_aH];have :coeff (m+S3_s i 1) P=0:=by by_contra hc;have :=hP _ (S3_G hc);simp at this
 simp[this]
lemma S3_cg {u v:S3_W} (h:u<=v) (k:ℕ):k•u<=k•v:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[S3_ad,S3_ad];exact S3_B ih h
lemma S3_bz (vc:ValCtx K L Res) {u:S3_W} {a b:L} (ha:u < vc.v a) (hb:u < vc.v b):u < vc.v (a+b):=S3_l (lt_min ha hb) (vc.v_add_min a b)
lemma S3_cF (vc:ValCtx K L Res) {u:S3_W} {a b:L} (ha:u < vc.v a) (hb:(0:S3_W)<=vc.v b):u < vc.v (a*b):=by rw[vc.v_mul];exact S3_l ha (S3_R hb)
lemma S3_ba (i:Fin 3) (k:ℕ) (P:S3_P K) (m:S3_m): coeff (m+S3_s i k) (X i^k*P)=coeff m P:=by
 rw[show (X i:S3_P K)^k*P=∑ x∈P.support,S3_M (x+S3_s i k) (coeff x P) by
    conv_lhs=>rw[P.as_sum,Finset.mul_sum]
    exact S3_aB rfl λx _=>S3_a4 i k x _,S3_x]
 by_cases hm:m∈P.support
 ·rw[S3_w m]
  ·simp
  ·intro x _ A;rw[S3_c,S3_j];intro h;apply A
   ext j;have :=S3_g (λf:S3_m=>f j) h;simp at this;exact this
  ·intro h;exact absurd hm h
 ·rw[S3_aS.mp hm]
  refine S3_aC λx A=>?_;rw[S3_c,S3_j];intro h;have :x=m:=by ext j;have :=S3_g (λf:S3_m=>f j) h;simp at this;exact this
  exact hm (this ▸ A)
lemma S3_be (P:S3_P K) (d:ℕ) (hP:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2) (hc:coeff (S3_Z d) P=0): ∀m∈P.support,m 0=0∧m 1=0∧d+1<=m 2:=λm hm=>
 let ⟨m0,m1,m2⟩:=hP m hm
 ⟨m0,m1,by
  by_contra hlt;push Not at hlt
  exact S3_F hm ((by ext j;fin_cases j<;>simp[m0,m1]<;>omega:m=S3_Z d)▸ hc)⟩
lemma S3_b1[IsAlgClosed K] (b c d:K) (hb:b≠0): ∃r:K,b*r^2+c*r+d=0:=by
 let P:S3_Q K:=S3_PC b*S3_PX^2+S3_PC c*S3_PX+S3_PC d
 have A:(S3_PC b*S3_PX^2+S3_PC c*S3_PX).degree=2:=by
  rw[Polynomial.degree_add_eq_left_of_degree_lt]
  ·exact Polynomial.degree_C_mul_X_pow 2 hb
  ·rw[Polynomial.degree_C_mul_X_pow 2 hb]
   exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c) (by decide)
 have h:P.degree=2:=by
  rw[show P=_+S3_PC d from rfl,Polynomial.degree_add_eq_left_of_degree_lt]
  ·exact A
  ·rw[A];exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
 obtain ⟨r,B⟩:=IsAlgClosed.exists_root P (by rw[h];decide);exact ⟨r,by simpa[P,Polynomial.IsRoot] using B⟩
lemma S3_bE (d:ℕ) (P:S3_P K) (hx:∀m∈P.support,m 0=0) (hy:∀m∈P.support,m 1=0): ∀m∈(X 2^d*P).support,m 0=0∧m 1=0∧d<=m 2:=λm hm=>by
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_add.mp (support_mul _ _ hm);have h1u:u∈(C (1:K)*X 2^d:S3_P K).support:=by rwa[S3_a,S3_6]
 have A:=S3_F h1u
 rw[show (C (1:K)*X 2^d:S3_P K)=S3_M (S3_Z d) 1 by
  rw[X,S3_S,one_pow,S3_a,S3_6,S3_ac,S3_X,S3_7],S3_c] at A
 split_ifs at A with h
 ·subst h;exact ⟨by simp[hx v hv],by simp[hy v hv],by simp⟩
 ·exact absurd rfl A
end S3_1
section S3_2
theorem a1_conic_omega_isInt:A1ConicProp:=by
 intro K L Res _ _ _ _ _ _ vc G α c d hc hr hE x hh hG hI hD;have T:=S3_b7 G hr;set G3:S3_P K:=∑ m∈G.support.filter (λm=>3<=S3_d m),S3_M m (coeff m G)
 have hw:∀m∈G3.support,3<=S3_d m:=by
  intro m hm;have hJ:coeff m G3≠0:=S3_F hm;simp only[G3,S3_x] at hJ;obtain ⟨x',hM,hs⟩:=S3_e hJ;rw[S3_c] at hs;split_ifs at hs with hW
  ·subst hW;exact (mem_filter.mp hM).2
  ·exact absurd rfl hs
 have U:min (vc.v (x 1)) (vc.v (x 2))<=vc.v (x 0):=by
  by_contra hlt;push Not at hlt;have h01:vc.v (x 0)< vc.v (x 1):=S3_l hlt (S3_ae _ _);have h02:vc.v (x 0)< vc.v (x 2):=S3_l hlt (S3_U _ _);have hx:x 0≠0:=λhz=>by rw[hz,vc.v_zero] at h01;exact not_lt_of_ge le_top h01
  obtain ⟨e0,W⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hx);have hL:(1:ℤ)<=e0:=S3_E.mp (W ▸ hh 0)
  have hy:∀k:Fin 3,vc.v (x 0)<=vc.v (x k):=by
   intro k;fin_cases k
   ·exact le_rfl
   ·exact h01.le
   ·exact h02.le
  have F:(2•vc.v (x 0))< ⊤:=by rw[←W,S3_V,←S3_o];exact coe_lt_top _
  have hF:aeval x G=x 0^2+(S3_A K L α*x 0*x 2+S3_A K L c*x 1*x 2+S3_A K L d*x 2^2+aeval x G3):=by rw[T,hE];simp only[S3_r,S3_q,S3_z,S3_aL,aeval_C];ring
  have I:∀{p q':WithTop ℤ},vc.v (x 0)<=p->vc.v (x 0)< q'->2•vc.v (x 0)< p+q':=by
   intro p q' hp hR;rw[S3_V]
   cases hq:q' with
   | top=>
    cases hp':p with
    | top=>rw[←W,←S3_o];exact coe_lt_top _
    | coe ep=>rw[←W,←S3_o];exact coe_lt_top _
   | coe eq'=>
    cases hp':p with
    | top=>rw[←W,←S3_o];exact coe_lt_top _
    | coe ep=>have h1:=S3_E.mp (by rwa[←W,hp'] at hp);have h2:=S3_K.mp (by rwa[←W,hq] at hR);rw[←W,←S3_o,←S3_o];exact S3_K.mpr (by omega)
  have hH:2•vc.v (x 0)< vc.v (S3_A K L α*x 0*x 2+S3_A K L c*x 1*x 2+S3_A K L d*x 2^2+aeval x G3):=by
   have hQ:2•vc.v (x 0)< vc.v (S3_A K L α*x 0*x 2):=by rw[vc.v_mul,vc.v_mul,add_assoc];exact S3_l (I le_rfl h02) (S3_L (S3_a5 vc α))
   have hP:2•vc.v (x 0)< vc.v (S3_A K L c*x 1*x 2):=by rw[vc.v_mul,vc.v_mul,add_assoc];exact S3_l (I h01.le h02) (S3_L (S3_a5 vc c))
   have hO:2•vc.v (x 0)< vc.v (S3_A K L d*x 2^2):=by rw[vc.v_mul,S3_aA,S3_V (vc.v (x 2))];exact S3_l (I h02.le h02) (S3_L (S3_a5 vc d))
   have hN:2•vc.v (x 0)< vc.v (aeval x G3):=by
    refine S3_co vc x G3 (2•vc.v (x 0)) F λm hm=>?_;have h3:=hw m hm;have hV:3•vc.v (x 0)<=∑ k:Fin 3,m k•vc.v (x k):=S3_t (S3_ar _ (S3_t S3_h (hh 0)) h3) (S3_b0 vc x (vc.v (x 0)) hy m);refine S3_l ?_ hV
    rw[←W,show (2:ℕ)•(e0:S3_W)=((e0+e0:ℤ):S3_W) by
       rw[S3_V,S3_o],show (3:ℕ)•(e0:S3_W)=((e0+e0+e0:ℤ):S3_W) by
       simp[S3_ad,←WithTop.coe_add,add_assoc]]
    exact S3_K.mpr (by omega)
   exact S3_l (lt_min (lt_min (lt_min hQ hP) hO) hN) (S3_t (min_le_min_right _ (S3_t (min_le_min_right _ (vc.v_add_min _ _)) (vc.v_add_min _ _))) (vc.v_add_min _ _))
  have hv_eq:vc.v (aeval x G)=vc.v (x 0^2):=by rw[hF];exact S3_bc vc (by rwa[S3_aA])
  rw[hG,vc.v_zero,S3_aA] at hv_eq;exact absurd hv_eq.symm (ne_of_lt F)
 have B:min (vc.v (x 1)) (vc.v (x 2))< ⊤:=by by_contra htop;push Not at htop;have h0:x 0=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop U));have h1:x 1=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop (S3_ae _ _)));have h2:x 2=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop (S3_U _ _)));obtain ⟨k,hk⟩:=hD;apply hk;fin_cases k<;>simp[jPair,jac,h0,h1,h2,S3_bI]
 have J:∀i:Fin 3,let Φ:Fin 3->S3_P K:=λj=>C ((0:Fin 3->K) j)+X i*(if j=i then 1 else X j)
   S3_b Φ G3=X i^2*(X i*∑ m∈G.support.filter (λm=>3<=S3_d m),S3_M (S3_by m i (S3_d m-3)) (coeff m G)):=by
  intro i Φ;simp only[G3,map_sum,Finset.mul_sum];refine S3_aB rfl λm hm=>?_;have h3:3<=S3_d m:=(mem_filter.mp hm).2;rw[S3_bV,show X i^2*(X i*S3_M (S3_by m i (S3_d m-3)) (coeff m G))=X i^3*S3_M (S3_by m i (S3_d m-3)) (coeff m G) by ring,S3_a4];refine S3_g (λe=>S3_M e (coeff m G)) (Finsupp.ext λj=>?_);rw[S3_bL,S3_aN,S3_bL,S3_aJ]
  by_cases hji:j=i
  ·simp[hji];omega
  ·simp[hji,Ne.symm hji]
 by_cases h21:vc.v (x 2)<=vc.v (x 1)
 ·
  have O:x 2≠0:=λhz=>by rw[min_eq_right h21,hz,vc.v_zero] at B;exact lt_irrefl _ B
  have hj:vc.v (x 2)<=vc.v (x 0):=by rwa[min_eq_right h21] at U
  let H:=S3_bj G 2;have hT:transform G 0 2 H:=S3_bs G 2 hr;let y:Fin 3->L:=![x 0/x 2,x 1/x 2,x 2]
  have A:∀k,vc.isInt (y k):=by
   intro k;fin_cases k
   ·exact S3_aV vc O hj
   ·exact S3_aV vc O h21
   ·exact (vc.isInt_iff _).mpr (S3_t S3_h (hh 2))
  have hy_map:(λj=>S3_A K L ((0:Fin 3->K) j)+y 2*(if j=2 then 1 else y j))=x:=by ext j;fin_cases j<;>simp[y,mul_div_cancel₀ _ O]
  obtain ⟨hA,_,_,V⟩:=S3_bA vc.1 G H 0 2 hT y O (hy_map.symm ▸ hG) (hy_map.symm ▸ hI) (hy_map.symm ▸ hD);let R:=∑ m∈G.support.filter (λm=>3<=S3_d m),S3_M (S3_by m 2 (S3_d m-3)) (coeff m G)
  have ha:H=(X 0^2+C α*X 0+C c*X 1+C d)+X 2*R:=by
   apply mul_left_cancel₀ (S3_ag 2 (X_ne_zero (2:Fin 3) (R:=K)))
   have hu:X 2^2*H=S3_b (λj:Fin 3=>
     C ((0:Fin 3->K) j)+X 2*(if j=2 then 1 else X j)) G:=hT.symm
   rw[hu,T,hE,S3_r];have ht:=J 2;dsimp only at ht;rw[ht];have hq:S3_b (λj:Fin 3=>C ((0:Fin 3->K) j)+X 2*(if j=2 then 1 else X j)) (X 0^2+C α*X 0*X 2+C c*X 1*X 2+C d*X 2^2)=X 2^2*(X 0^2+C α*X 0+C c*X 1+C d):=by simp;ring
   rw[hq,mul_add];ring
  have hC:vc.resEval y A (S3_D 1 H)≠0:=by
   have hU:S3_D 1 H=C c+X 2*S3_D 1 R:=by rw[ha];simp[S3_aD,S3_as]
   rw[hU,S3_r,S3_q,S3_bd vc y A (by simpa[y] using hh 2),S3_4,S3_i];have hX:vc.resEval y A (C c)=S3_A K Res c:=AlgHom.commutes _ c;rw[hX];exact λh=>hc ((map_eq_zero (S3_A K Res)).mp h)
  have ho:=S3_bn vc H y A hA hC;rwa[V,hy_map] at ho
 ·
  push Not at h21;have E:x 1≠0:=λhz=>by rw[min_eq_left h21.le,hz,vc.v_zero] at B;exact lt_irrefl _ B
  have hl:vc.v (x 1)<=vc.v (x 0):=by rwa[min_eq_left h21.le] at U
  let H:=S3_bj G 1;have hT:transform G 0 1 H:=S3_bs G 1 hr;let y:Fin 3->L:=![x 0/x 1,x 1,x 2/x 1]
  have A:∀k,vc.isInt (y k):=by
   intro k;fin_cases k
   ·exact S3_aV vc E hl
   ·exact (vc.isInt_iff _).mpr (S3_t S3_h (hh 1))
   ·exact S3_aV vc E h21.le
  have hi:(1:S3_W)<=vc.v (y 2):=by
   have hB:=S3_cn vc (a:=x 2) E;obtain ⟨e1,hK⟩:=S3_T.mp (mt (vc.v_eq_top _).mp E);change (1:S3_W)<=vc.v (x 2/x 1)
   cases hv:vc.v (x 2/x 1) with
   | top=>exact le_top
   | coe q=>rw[hv,←hK] at hB;rw[←hK,←hB] at h21;have :e1 < q+e1:=S3_K.mp (by simpa[←WithTop.coe_add] using h21);exact S3_E.mpr (by omega)
  have hy_map:(λj=>S3_A K L ((0:Fin 3->K) j)+y 1*(if j=1 then 1 else y j))=x:=by ext j;fin_cases j<;>simp[y,mul_div_cancel₀ _ E]
  obtain ⟨hA,_,_,V⟩:=S3_bA vc.1 G H 0 1 hT y E (hy_map.symm ▸ hG) (hy_map.symm ▸ hI) (hy_map.symm ▸ hD);let R:=∑ m∈G.support.filter (λm=>3<=S3_d m),S3_M (S3_by m 1 (S3_d m-3)) (coeff m G)
  have ha:H=(X 0^2+C α*X 0*X 2+C c*X 2+C d*X 2^2)+X 1*R:=by
   apply mul_left_cancel₀ (S3_ag 2 (X_ne_zero (1:Fin 3) (R:=K)))
   have hu:X 1^2*H=S3_b (λj:Fin 3=>
     C ((0:Fin 3->K) j)+X 1*(if j=1 then 1 else X j)) G:=hT.symm
   rw[hu,T,hE,S3_r];have ht:=J 1;dsimp only at ht;rw[ht];have hq:S3_b (λj:Fin 3=>C ((0:Fin 3->K) j)+X 1*(if j=1 then 1 else X j)) (X 0^2+C α*X 0*X 2+C c*X 1*X 2+C d*X 2^2)=X 1^2*(X 0^2+C α*X 0*X 2+C c*X 2+C d*X 2^2):=by simp;ring
   rw[hq,mul_add];ring
  have he:vc.resEval y A (X 1)=0:=S3_bd vc y A (hh 1);have hd:vc.resEval y A (X 2)=0:=S3_bd vc y A hi;have hn:vc.resEval y A (X 0)=0:=by have Y:vc.resEval y A H=0:=(vc.resEval_eq_zero_iff y A H).mpr (by rw[hA,vc.v_zero];exact le_top);rw[ha] at Y;simp only[S3_r,S3_q,S3_z,he,hd,S3_v,S3_4,S3_i,S3_9 (by decide:2≠0)] at Y;exact eq_zero_of_pow_eq_zero Y
  have hC:vc.resEval y A (S3_D 2 H)≠0:=by
   have hS:S3_D 2 H=C α*X 0+C c+C (2*d)*X 2+X 1*S3_D 2 R:=by rw[ha];simp[S3_aD,S3_as,S3_q,S3_an];ring
   rw[hS];simp[hn,he,hd];exact hc
  have ho:=S3_bn vc H y A hA hC;rwa[V,hy_map] at ho
def S3_ap {K:Type u}[Field K]:
  S3_P K →ₐ[K] S3_Q K:=aeval ![0,0,S3_PX]
lemma S3_a7 {K:Type u}[Field K] (G:S3_P K) (s:ℕ): (S3_ap G).coeff s=coeff (S3_Z s) G:=by
 conv_lhs=>rw[G.as_sum,map_sum,Polynomial.finset_sum_coeff]
 have A:∀m:S3_m,(S3_ap (S3_M m (coeff m G))).coeff s=if m=S3_Z s then coeff m G else 0:=by
  intro m;simp only[S3_ap,aeval_monomial]
  have B:(m.prod λk e=>(![0,0,(S3_PX:S3_Q K)] k)^e)=if m 0=0∧m 1=0 then S3_PX^m 2 else 0:=by
   have E:(m.prod λk e=>(![0,0,(S3_PX:S3_Q K)] k)^e)=∏ k:Fin 3,(![0,0,(S3_PX:S3_Q K)] k)^m k:=by change ∏ k∈m.support,_=_;apply prod_subset (subset_univ _);intro k _ I;simp[S3_n.mp I]
   rw[E,S3_p];simp only[S3_au,S3_av,S3_aw,S3_aF,S3_aG]
   by_cases h0:m 0=0<;>by_cases h1:m 1=0<;>simp[h0,h1]
  rw[B]
  by_cases h01:m 0=0∧m 1=0
  ·rw[S3_aR h01,show S3_A K (S3_Q K) (coeff m G)=S3_PC (coeff m G) from rfl,Polynomial.coeff_C_mul_X_pow]
   have hm_eq:m=S3_Z s↔s=m 2:=by
    constructor
    ·intro h;subst h;simp
    ·intro h;ext k;fin_cases k<;>simp[h01.1,h01.2,h]
   by_cases hs:s=m 2
   ·rw[S3_aR hs,S3_aR (hm_eq.mpr hs)]
   ·rw[S3_j hs,S3_j (mt hm_eq.mp hs)]
  ·rw[S3_j h01,S3_v,Polynomial.coeff_zero,S3_j]
   intro h;apply h01;subst h;simp
 simp_rw[A]
 by_cases hm:S3_Z s∈G.support
 ·rw[S3_w (S3_Z s)]
  ·simp
  ·intro x _ F;simp[F]
  ·intro h;exact absurd hm h
 ·rw[S3_aS.mp hm]
  exact S3_aC λx F=>S3_j (λh=>hm (by rwa[←h]))
lemma S3_bM {K:Type u}[Field K] (G:S3_P K) (i:Fin 3) (hi:i=0∨i=1) (s:ℕ): (S3_ap (S3_D i G)).coeff s=coeff (S3_s i 1+S3_Z s) G:=by
 rw[S3_a7,S3_aH];have h:(S3_Z s:S3_m) i=0:=by rcases hi with rfl|rfl<;>simp
 simp[h,add_comm]
lemma S3_b2 {K:Type u}[Field K] (G:S3_P K): S3_ap (S3_D 2 G)=(S3_ap G).derivative:=by
 ext s;rw[S3_a7,Polynomial.coeff_derivative,S3_a7,S3_aH];have :S3_Z (s+1)=S3_Z s+S3_Z 1:=by ext k;fin_cases k<;>simp
 rw[this];simp[mul_comm]
lemma S3_cp {K:Type u}[Field K] (α β:K) (t:ℕ) (m:S3_m) (a:K) (E B:ℕ): C a*(X 0^E*(-C β*X 2^t)^(m 0 - E)*((m 0).choose E:S3_P K)* (X 1^B*(-C α*X 2^t)^(m 1 - B)*((m 1).choose B:S3_P K))* X 2^m 2)= S3_M (S3_s 0 E+S3_s 1 B+ S3_Z (m 2+t*((m 0 - E)+(m 1 - B)))) (a*((-β)^(m 0 - E)*(m 0).choose E*(-α)^(m 1 - B)*(m 1).choose B)):=by
 have h:S3_M (S3_s 0 E+S3_s 1 B+S3_Z (m 2+t*((m 0 - E)+(m 1 - B)))) (a*((-β)^(m 0 - E)*(m 0).choose E*(-α)^(m 1 - B)*(m 1).choose B))=C (a*((-β)^(m 0 - E)*(m 0).choose E*(-α)^(m 1 - B)*(m 1).choose B))*(X 0^E*X 1^B*X 2^(m 2+t*((m 0 - E)+(m 1 - B)))):=by
  let idx:S3_m:=S3_s 0 E+S3_s 1 B+S3_Z (m 2+t*((m 0 - E)+(m 1 - B)));show S3_M idx _=_;rw[monomial_eq];congr 1;change ∏ k∈idx.support,(X k:S3_P K)^idx k=_
  rw[show ∏ k∈idx.support,(X k:S3_P K)^idx k=∏ k:Fin 3,(X k:S3_P K)^idx k from by
   apply prod_subset (subset_univ _)
   intro k _ A;simp[S3_n.mp A]]
  rw[S3_p];simp[idx]
 rw[h,show m 2+t*((m 0 - E)+(m 1 - B))=t*(m 0 - E)+t*(m 1 - B)+m 2 by ring,pow_add,pow_add];simp only[mul_pow,←pow_mul,S3_q,S3_z,map_neg,_root_.map_natCast];ring
lemma S3_b4 {K:Type u}[Field K] (α β:K) (t:ℕ) (m:S3_m) (a:K): S3_b (![X 0 - C β*X 2^t,X 1 - C α*X 2^t,X 2]:Fin 3->S3_P K) (S3_M m a)= ∑ i0∈Finset.range (m 0+1),∑ i1∈Finset.range (m 1+1),S3_M (S3_s 0 i0+S3_s 1 i1+ S3_Z (m 2+t*((m 0 - i0)+(m 1 - i1)))) (a*((-β)^(m 0 - i0)*(m 0).choose i0*(-α)^(m 1 - i1)*(m 1).choose i1)):=by rw[S3_a2 (![X 0 - C β*X 2^t,X 1 - C α*X 2^t,X 2]:Fin 3->S3_P K),S3_p];simp only[S3_au,S3_av,S3_aw,S3_aF,S3_aG];rw[sub_eq_add_neg,add_pow,sub_eq_add_neg,add_pow];rw[Finset.sum_mul,Finset.sum_mul,Finset.mul_sum];refine S3_aB rfl λi0 _=>?_;rw[Finset.mul_sum,Finset.sum_mul,Finset.mul_sum];refine S3_aB rfl λi1 _=>?_;simp only[←neg_mul];exact S3_cp α β t m a i0 i1
lemma S3_ca {K L Res:Type u}[Field K][Field L][Algebra K L] [Field Res][Algebra K Res] (vc:ValCtx K L Res) (G:S3_P K) (t M:ℕ) (u:S3_Q K) (ht:2<=t) (zb:S3_O G 0 2) (zd:S3_8 2 G=X 0*X 1) (za:∀s < t,coeff (S3_I+S3_Z s) G=0∧ coeff (S3_J+S3_Z s) G=0) (zc:S3_aW u M∈ S3_aX G): ∃(G':S3_P K),S3_O G' 0 2∧ S3_8 2 G'=X 0*X 1∧ (∀s < t+1,coeff (S3_I+S3_Z s) G'=0∧ coeff (S3_J+S3_Z s) G'=0)∧ (S3_aW u M∈ S3_aX G')∧ (∀x:Fin 3->L,(∀k,(1:S3_W)<=vc.v (x k))-> aeval x G=0->(∃i,pd G x i≠0)->(∃k,jPair vc.1 x k≠0)-> ∃y:Fin 3->L,(∀k,(1:S3_W)<=vc.v (y k))∧ aeval y G'=0∧(∃i,pd G' y i≠0)∧(∃k,jPair vc.1 y k≠0)∧ omega vc.1 G' y=omega vc.1 G x):=by
 let α:K:=coeff (S3_I+S3_Z t) G;let β:K:=coeff (S3_J+S3_Z t) G;let Φ:Fin 3->S3_P K:=![X 0 - C β*X 2^t,X 1 - C α*X 2^t,X 2];let G':S3_P K:=S3_b Φ G;let B:S3_m:=S3_I+S3_J
 have E:∀m:S3_m,S3_d m=2->coeff m G=if m=B then 1 else 0:=by
  intro m hm;have h:=S3_g (coeff m) zd;rw[S3_H,S3_aR hm] at h
  rw[h,show (X 0*X 1:S3_P K)=S3_M B 1 by
   rw[X,X,S3_N,S3_6],S3_c]
  by_cases he:m=B<;>simp[he,eq_comm]
 have hl:∀m∈G.support,2<=S3_d m:=(S3_ao G 2).mp zb
 have W:∀m A:S3_m,(S3_d A<=2∨(A 0=1∧A 1=0∧A 2<=t)∨(A 0=0∧A 1=1∧A 2<=t))->m∈G.support->m≠B->coeff A (S3_b Φ (S3_M m (coeff m G)))=if m=A then coeff m G else 0:=by
  intro m A hr hm hE;have hP:=S3_b4 α β t m (coeff m G);change coeff A (S3_b (![X 0 - C β*X 2^t,X 1 - C α*X 2^t,X 2]:Fin 3->S3_P K) (S3_M m (coeff m G)))=_;rw[hP];simp only[S3_x,S3_c]
  have J:∀i0 ≤ m 0,∀i1 ≤ m 1,¬(i0=m 0∧i1=m 1)->S3_s 0 i0+S3_s 1 i1+S3_Z (m 2+t*((m 0 - i0)+(m 1 - i1)))≠A:=by
   intro i0 hO i1 hy h6 Y;have h0:A 0=i0:=by have :=S3_g (λf=>f 0) Y;simp at this;exact this.symm
   have h1:A 1=i1:=by have :=S3_g (λf=>f 1) Y;simp at this;exact this.symm
   have h2:A 2=m 2+t*((m 0 - i0)+(m 1 - i1)):=by have :=S3_g (λf=>f 2) Y;simp at this;exact this.symm
   have hH:1<=(m 0 - i0)+(m 1 - i1):=by omega
   have h8:2<=m 0+m 1+m 2:=by rw[←S3_aa];exact hl m hm
   have hV:2*((m 0 - i0)+(m 1 - i1))<=t*((m 0 - i0)+(m 1 - i1)):=Nat.mul_le_mul_right _ ht
   have T:A 0+A 1=1->A 2<=t->False:=λh01 ct=>by
    rw[h2] at ct
    by_cases hmz:1<=m 2
    ·have :=S3_t (Nat.mul_one t).symm.le (Nat.mul_le_mul_left t hH);omega
    ·have h7:3<=m 0+m 1:=by
      by_contra hc3;have hU:S3_d m=2:=by rw[S3_aa];omega
      have hR:=E m hU;rw[S3_j hE] at hR;exact S3_F hm hR
     have :2*t<=t*((m 0 - i0)+(m 1 - i1)):=by rw[mul_comm 2 t];exact Nat.mul_le_mul_left t (by omega)
     omega
   rcases hr with hu|⟨a1,b0,ct⟩|⟨a0,b1,ct⟩
   ·rw[S3_aa] at hu;rw[h0,h1,h2] at hu;omega
   ·exact T (by omega) ct
   ·exact T (by omega) ct
  rw[S3_w (m 0)]
  ·rw[S3_w (m 1)]
   ·have hF:S3_s 0 (m 0)+S3_s 1 (m 1)+S3_Z (m 2+t*((m 0 - m 0)+(m 1 - m 1)))=m:=by
     ext k;fin_cases k<;>simp
    rw[hF];simp
   ·intro i1 hy hL
    rw[S3_j (J (m 0) le_rfl i1 (Nat.lt_succ_iff.mp (mem_range.mp hy)) (λh=>hL h.2))]
   ·intro h;exact absurd (mem_range.mpr (Nat.lt_succ_self _)) h
  ·intro i0 hO hM
   refine S3_aC λi1 hy=>?_;rw[S3_j (J i0 (Nat.lt_succ_iff.mp (mem_range.mp hO)) i1 (Nat.lt_succ_iff.mp (mem_range.mp hy)) (λh=>hM h.1))]
  ·intro h;exact absurd (mem_range.mpr (Nat.lt_succ_self _)) h
 have F:∀A:S3_m,(S3_d A<=2∨(A 0=1∧A 1=0∧A 2<=t)∨(A 0=0∧A 1=1∧A 2<=t))->coeff A G'=coeff A (S3_b Φ (X 0*X 1))+if A=B then 0 else coeff A G:=by
  intro A hr
  have ha:coeff A G'=∑ m∈G.support,coeff A (S3_b Φ (S3_M m (coeff m G))):=by
   show coeff A (S3_b Φ G)=_
   conv_lhs=>rw[G.as_sum,map_sum,S3_x]
  rw[ha];have hn:B∈G.support:=by rw[MvPolynomial.mem_support_iff,E B (by rw[S3_aa];simp[B]),S3_aR rfl];exact S3_af
  rw[←Finset.add_sum_erase _ _ hn];have hz:S3_b Φ (S3_M B (coeff B G))=S3_b Φ (X 0*X 1):=by rw[E B (by rw[S3_aa];simp[B]),S3_aR rfl];congr 1;simp[B,X,S3_N]
  rw[hz];congr 1;have ho:∑ m∈G.support.erase B,coeff A (S3_b Φ (S3_M m (coeff m G)))=∑ m∈G.support.erase B,if m=A then coeff m G else 0:=by refine S3_aB rfl λm hm=>?_;have hq:=mem_erase.mp hm;exact W m A hr hq.2 hq.1
  rw[ho]
  by_cases Y:A=B
  ·rw[S3_aR Y]
   exact S3_aC λm hm=>S3_j (Y ▸(mem_erase.mp hm).1)
  ·rw[S3_j Y]
   by_cases hm'_mem:A∈G.support.erase B
   ·rw[S3_w A]
    ·simp
    ·intro m _ hm;simp[hm]
    ·intro h;exact absurd hm'_mem h
   ·have h0:coeff A G=0:=by
     by_contra hc;exact hm'_mem (mem_erase.mpr ⟨Y,S3_G hc⟩)
    rw[h0];exact S3_aC λm hm=>S3_j (λh=>hm'_mem (by rwa[←h]))
 have I:S3_b Φ (X 0*X 1)=X 0*X 1 - C α*(X 0*X 2^t)- C β*(X 1*X 2^t)+C (α*β)*X 2^(2*t):=by simp[Φ];ring
 have hk:(X 0*X 2^t:S3_P K)=S3_M (S3_I+S3_Z t) 1:=by simp[X,S3_S,S3_N,S3_ac]
 have hj:(X 1*X 2^t:S3_P K)=S3_M (S3_J+S3_Z t) 1:=by simp[X,S3_S,S3_N,S3_ac]
 have hh:(X 2^(2*t):S3_P K)=S3_M (S3_Z (2*t)) 1:=by rw[X,S3_S,one_pow,S3_ac,S3_X,S3_7]
 have hd:(X 0*X 1:S3_P K)=S3_M B 1:=by simp[B,X,S3_N]
 have hC:S3_O G' 0 2:=by
  rw[S3_ao];intro A hr;by_contra hlt;push Not at hlt;have V:=F A (S3_aU hlt.le);rw[I] at V;simp only[S3_C,coeff_sub,coeff_C_mul,hd,hk,hj,hh,S3_c] at V;have h1:B≠A:=λh=>by subst h;rw[S3_aa] at hlt;simp[B] at hlt
  have h2:S3_I+S3_Z t≠A:=λh=>by subst h;rw[S3_aa] at hlt;simp at hlt;omega
  have h3:S3_J+S3_Z t≠A:=λh=>by subst h;rw[S3_aa] at hlt;simp at hlt;omega
  have h4:S3_Z (2*t)≠A:=λh=>by subst h;rw[S3_aa] at hlt;simp at hlt;omega
  have hX:coeff A G=0:=by by_contra hc;exact not_le_of_gt hlt (hl A (S3_G hc))
  have hQ:coeff A G'=0:=by rw[V];simp only[S3_j h1,S3_j h2,S3_j h3,S3_j h4,S3_j (Ne.symm h1),hX,S3_v,sub_zero,S3_i]
  exact (S3_F hr) hQ
 have hT:S3_8 2 G'=X 0*X 1:=by
  ext A;rw[S3_H]
  by_cases h2:S3_d A=2
  ·rw[S3_aR h2,F A (S3_aU h2.le),I]
   simp only[S3_C,coeff_sub,coeff_C_mul,hd,hk,hj,hh,S3_c];have h5:S3_I+S3_Z t≠A:=λh=>by subst h;rw[S3_aa] at h2;simp at h2;omega
   have hZ:S3_J+S3_Z t≠A:=λh=>by subst h;rw[S3_aa] at h2;simp at h2;omega
   have hY:S3_Z (2*t)≠A:=λh=>by subst h;rw[S3_aa] at h2;simp at h2;omega
   simp only[S3_j h5,S3_j hZ,S3_j hY,S3_v,sub_zero,S3_i]
   by_cases hm:A=B
   ·simp[hm]
   ·simp[hm,Ne.symm hm,E A h2]
  ·rw[S3_j h2,eq_comm,hd,S3_c,S3_j]
   intro h;subst h;apply h2;rw[S3_aa];simp[B]
 have hB:∀s < t+1,coeff (S3_I+S3_Z s) G'=0∧coeff (S3_J+S3_Z s) G'=0:=λs hs=>by
  have U:s<=t:=Nat.lt_succ_iff.mp hs
  have hS:∀(i:Fin 3),(i=0∨i=1)->coeff (S3_s i 1+S3_Z s) G'=0:=by
   intro i hi;let A:S3_m:=S3_s i 1+S3_Z s;rcases hi with rfl|rfl
   ·rw[show S3_I+S3_Z s=A from rfl,F A (S3_aT (S3_aU ⟨by simp[A],by simp[A],by simp[A,U]⟩)),I]
    have O:A≠B:=λh=>by have :=S3_g (λf=>f 1) h;simp[A,B] at this
    have hJ:S3_J+S3_Z t≠A:=λh=>by have :=S3_g (λf=>f 1) h;simp[A] at this
    have hp:S3_Z (2*t)≠A:=λh=>by have :=S3_g (λf=>f 0) h;simp[A] at this
    simp only[S3_C,coeff_sub,coeff_C_mul,hd,hk,hj,hh,S3_c,S3_j O,S3_j (Ne.symm O),S3_j hJ,S3_j hp,S3_v,sub_zero,S3_i,zero_sub]
    by_cases hst:s=t
    ·simp[hst,α,A]
    ·rw[S3_j (λh=>hst (by have :=S3_g (λf=>f 2) h;simp[A] at this;exact this.symm)),S3_v,neg_zero,S3_5]
     exact (za s (lt_of_le_of_ne U hst)).1
   ·rw[show S3_J+S3_Z s=A from rfl,F A (S3_aT (S3_aT ⟨by simp[A],by simp[A],by simp[A,U]⟩)),I]
    have O:A≠B:=λh=>by have :=S3_g (λf=>f 0) h;simp[A,B] at this
    have hK:S3_I+S3_Z t≠A:=λh=>by have :=S3_g (λf=>f 0) h;simp[A] at this
    have hp:S3_Z (2*t)≠A:=λh=>by have :=S3_g (λf=>f 1) h;simp[A] at this
    simp only[S3_C,coeff_sub,coeff_C_mul,hd,hk,hj,hh,S3_c,S3_j O,S3_j (Ne.symm O),S3_j hK,S3_j hp,S3_v,sub_zero,S3_i,zero_sub]
    by_cases hst:s=t
    ·simp[hst,β,A]
    ·rw[S3_j (λh=>hst (by have :=S3_g (λf=>f 2) h;simp[A] at this;exact this.symm)),S3_v,neg_zero,S3_5]
     exact (za s (lt_of_le_of_ne U hst)).2
  exact ⟨hS 0 (S3_aU rfl),hS 1 (S3_aT rfl)⟩
 have hD:=S3_bi G (-C β*X 2^t) (-C α*X 2^t) (λi=>by fin_cases i<;>simp[S3_aD,S3_as]) (λi=>by fin_cases i<;>simp[S3_aD,S3_as])
  M u zc
 have hx:S3_aW u M∈
   S3_aX G':=by
  have hΦ_eq:(![X 0+-C β*X 2^t,X 1+-C α*X 2^t,X 2]: Fin 3->S3_P K)=Φ:=by ext k;fin_cases k<;>simp[Φ,sub_eq_add_neg]
  simpa only[hΦ_eq] using hD
 refine ⟨G',hC,hT,hB,hx,λx hx1 hG hpd hjp=>?_⟩;let y:Fin 3->L:=![x 0+S3_A K L β*x 2^t,x 1+S3_A K L α*x 2^t,x 2];have hy_map:(λk=>aeval y (Φ k))=x:=by ext k;fin_cases k<;>simp[Φ,y]
 have hv:∀(i:Fin 3) (c:K),(1:S3_W)<=vc.v (x i+S3_A K L c*x 2^t):=λi c=>S3_t (le_min (hx1 i) (by rw[vc.v_mul,S3_aA];exact S3_t (S3_t (hx1 2) (by simpa using S3_ar _ (S3_t S3_h (hx1 2)) (by omega:1<=t))) (S3_L (S3_a5 vc c)))) (vc.v_add_min _ _);have hW:∀k,(1:S3_W)<=vc.v (y k):=λk=>by fin_cases k;exact hv 0 β;exact hv 1 α;exact hx1 2
 have hA:det3 (λa b=>aeval y (S3_D b (Φ a)))=1:=by simp[Φ,det3,S3_aD,S3_as]
 obtain ⟨hI,hN,hw⟩:=S3_bf vc.1 Φ G y (hy_map.symm ▸ hG) (hy_map.symm ▸ hpd) (hy_map.symm ▸ hjp) (by rw[hA];exact S3_af);refine ⟨y,hW,by rw[S3_ak,hy_map,hG],hI,hN,?_⟩;rwa[hA,inv_one,S3_6,hy_map] at hw
lemma S3_cb {K L:Type u}[Field K][Field L][Algebra K L] (x:Fin 3->L) (G:S3_P K): aeval x (∑ m∈G.support.filter (λm=>m 0=0∧m 1=0),S3_M m (coeff m G))= S3_PA (x 2) (S3_ap G):=by
 change _=((S3_PA (x 2)).comp (aeval ![0,0,(S3_PX:S3_Q K)])) G
 conv_rhs=>rw[G.as_sum,map_sum]
 rw[map_sum,←Finset.sum_filter_add_sum_filter_not G.support (λm=>m 0=0∧m 1=0)]
 have h:∑ m∈G.support.filter (λm=>¬(m 0=0∧m 1=0)),((S3_PA (x 2)).comp (aeval ![0,0,S3_PX])) (S3_M m (coeff m G))=0:=by
  refine S3_aC λm hm=>?_;have B:=(mem_filter.mp hm).2;simp only[AlgHom.coe_comp,Function.comp_apply,aeval_monomial]
  have :(m.prod λk e=>(![0,0,(S3_PX:S3_Q K)] k)^e)=0:=by
   have F:(m.prod λk e=>(![0,0,(S3_PX:S3_Q K)] k)^e)=∏ k:Fin 3,(![0,0,(S3_PX:S3_Q K)] k)^m k:=by change ∏ k∈m.support,_=_;exact prod_subset (subset_univ _) λk _ hk=>by simp[S3_n.mp hk]
   rw[F,S3_p];simp only[S3_au,S3_av,S3_aw,S3_aF,S3_aG]
   by_cases E:m 0=0
   ·simp[E,S3_9 (λI=>B ⟨E,I⟩)]
   ·simp[E]
  simp[this]
 rw[h,S3_i];refine S3_aB rfl λm hm=>?_;obtain ⟨E,I⟩:=(mem_filter.mp hm).2;simp only[AlgHom.coe_comp,Function.comp_apply,aeval_monomial,S3_q];congr 1
 ·simp
 ·have A:∀(g:Fin 3->L),(m.prod λk e=>g k^e)=∏ k:Fin 3,g k^m k:=λg=>by
   change ∏ k∈m.support,_=_;exact prod_subset (subset_univ _) λk _ hk=>by simp[S3_n.mp hk]
  rw[map_finsuppProd,show (m.prod λi k=>S3_PA (x 2) ((![0,0,(S3_PX:S3_Q K)] i)^k))=(m.prod λi k=>S3_PA (x 2) (![0,0,(S3_PX:S3_Q K)] i)^k) from Finset.prod_congr rfl λ_ _=>S3_z _ _ _];rw[A x,A (λk=>S3_PA (x 2) (![0,0,S3_PX] k)),S3_p,S3_p];simp[E,I]
lemma S3_bv {K L Res:Type u}[Field K][Field L][Algebra K L] [Field Res][Algebra K Res] (vc:ValCtx K L Res) (G:S3_P K) (k0:ℕ) (w:S3_Q K) (hk0:3<=k0) (hw:w.coeff 0≠0) (zg:S3_O G 0 2) (zf:S3_8 2 G=X 0*X 1) (zb:∀s ≤ k0,coeff (S3_I+S3_Z s) G=0∧ coeff (S3_J+S3_Z s) G=0) (zd:S3_ap G=S3_PX^k0*w) (x:Fin 3->L) (za:∀k,(1:S3_W)<=vc.v (x k)) (zc:vc.v (x 0)<=vc.v (x 1)) (hG:aeval x G=0) (ze:∃k,jPair vc.1 x k≠0): vc.isInt (omega vc.1 G x):=by
 have E:∀m:S3_m,S3_d m=2->coeff m G=if m=S3_I+S3_J then 1 else 0:=by
  intro m hm;have h:=S3_g (coeff m) zf;rw[S3_H,S3_aR hm] at h;rw[h,show (X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1 by rw[X,X,S3_N,S3_6],S3_c]
  by_cases he:m=S3_I+S3_J<;>simp[he,eq_comm]
 let O:S3_m:=S3_I+S3_J;have A:∀k,(0:S3_W)<=vc.v (x k):=λk=>S3_t S3_h (za k)
 have hd:x 0≠0:=by
  intro hz;have h1:x 1=0:=(vc.v_eq_top _).mp (top_unique (by rwa[hz,vc.v_zero] at zc))
  have hC:aeval x G=S3_PA (x 2) (S3_ap G):=by
   have :(S3_PA (x 2)).comp (aeval ![0,0,(S3_PX:S3_Q K)])=aeval x:=by ext k;fin_cases k<;>simp[hz,h1]
   exact (congrFun (S3_g DFunLike.coe this) G).symm
  rw[hC,zd,S3_q,S3_z,Polynomial.aeval_X] at hG;have hh:vc.v (S3_PA (x 2) w)=0:=S3_bQ vc w (x 2) hw (za 2);have hF:S3_PA (x 2) w≠0:=λh=>by rw[h,vc.v_zero] at hh;exact absurd hh (by simp)
  have hy:x 2=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hG).resolve_right hF);obtain ⟨k,hk⟩:=ze;apply hk;fin_cases k<;>simp[jPair,jac,hz,h1,hy,S3_bI]
 obtain ⟨e0,Y⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hd);have hT:(1:ℤ)<=e0:=S3_E.mp (Y ▸ za 0)
 have hA:vc.v (x 0)< k0•vc.v (x 2):=by
  by_cases hy:x 2=0
  ·have hO:k0•(⊤ : S3_W)=⊤:=by
    obtain ⟨k',hX⟩:∃k',k0=k'+1:=⟨k0-1,by omega⟩;rw[hX,S3_ad];simp
   rw[hy,vc.v_zero,hO,←Y];exact coe_lt_top e0
  ·obtain ⟨e2,hx⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hy)
   have hS:(1:ℤ)<=e2:=S3_E.mp (by simpa[←hx] using za 2)
   have F:∀(n:ℕ) (e:ℤ),n•(e:S3_W)=(((n:ℤ)*e:ℤ):S3_W):=by
    intro n e;induction n with
    | zero=>simp
    | succ n ih=>rw[S3_ad,ih,←S3_o];congr 1;push_cast;ring
   by_contra hge;push Not at hge;have hR:(k0:ℤ)*e2<=e0:=by rw[←Y,←hx,F] at hge;exact S3_E.mp hge
   let G0:=∑ m∈G.support.filter (λm=>m 0=0∧m 1=0),S3_M m (coeff m G);let Gr:=∑ m∈G.support.filter (λm=>¬(m 0=0∧m 1=0)),S3_M m (coeff m G)
   have hn:G=G0+Gr:=by
    conv_lhs=>rw[G.as_sum]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
   have hD:aeval x G0=x 2^k0*S3_PA (x 2) w:=by rw[S3_cb x G,zd];simp
   have ho:vc.v (aeval x G0)=k0•vc.v (x 2):=by rw[hD,vc.v_mul,S3_aA,S3_bQ vc w (x 2) hw (za 2),S3_i]
   have V:k0•vc.v (x 2)< ⊤:=by rw[←hx,F];exact coe_lt_top _
   have hH:k0•vc.v (x 2)< vc.v (aeval x Gr):=by
    refine S3_co vc x Gr _ V λm hm=>?_;have hs:=S3_F hm;simp only[Gr,S3_x] at hs;obtain ⟨m',hP,hu⟩:=S3_e hs;rw[S3_c] at hu;split_ifs at hu with hY
    ·rw[hY] at hP
     obtain ⟨B,hZ⟩:=mem_filter.mp hP;rw[S3_u];have I:k0•vc.v (x 2)<=vc.v (x 1):=S3_t hge zc;have hv:∀a:ℕ,1<=a->k0•vc.v (x 2)<=a•vc.v (x 0):=λa ha=>S3_t hge (S3_t (one_nsmul _).symm.le (S3_ar _ (A 0) ha));have hl:∀a:ℕ,1<=a->k0•vc.v (x 2)<=a•vc.v (x 1):=λa ha=>S3_t I (S3_t (one_nsmul _).symm.le (S3_ar _ (A 1) ha))
     by_cases hsum2:2<=m 0+m 1
     ·have hN:k0•vc.v (x 2)+k0•vc.v (x 2)<=m 0•vc.v (x 0)+m 1•vc.v (x 1):=by
       by_cases h0:2<=m 0
       ·exact S3_t (S3_B hge hge) (S3_t (by rw[←S3_V];exact S3_ar _ (A 0) h0) (S3_R (S3_Y (A 1) _)))
       ·by_cases h1:2<=m 1
        ·exact S3_t (S3_B I I) (S3_t (by rw[←S3_V];exact S3_ar _ (A 1) h1) (S3_L (S3_Y (A 0) _)))
        ·exact S3_B (hv (m 0) (by omega)) (hl (m 1) (by omega))
      refine S3_l ?_ (S3_R (S3_Y (A 2) _));refine S3_l ?_ hN;rw[←hx];change (((k0:ℤ)*e2:ℤ):S3_W)<(((k0:ℤ)*e2+(k0:ℤ)*e2:ℤ):S3_W);exact S3_K.mpr (by nlinarith)
     ·have hW:(m 0=1∧m 1=0)∨(m 0=0∧m 1=1):=by omega
      have hm2:k0+1<=m 2:=by
       by_contra hc;push Not at hc;have hB:m 2<=k0:=by omega
       rcases hW with ⟨a,b⟩|⟨a,b⟩
       ·have J:m=S3_I+S3_Z (m 2):=by
         ext k;fin_cases k<;>simp[a,b]
        rw[J] at B;exact S3_F B (zb (m 2) hB).1
       ·have J:m=S3_J+S3_Z (m 2):=by
         ext k;fin_cases k<;>simp[a,b]
        rw[J] at B;exact S3_F B (zb (m 2) hB).2
      have hE:k0•vc.v (x 2)<=m 0•vc.v (x 0)+m 1•vc.v (x 1):=by
       rcases hW with ⟨a,b⟩|⟨a,b⟩
       ·simp[a,b,hge]
       ·simp[a,b,I]
      have hM:k0•vc.v (x 2)< k0•vc.v (x 2)+m 2•vc.v (x 2):=by rw[←hx];change (((k0:ℤ)*e2:ℤ):S3_W)<(((k0:ℤ)*e2+(m 2:ℤ)*e2:ℤ):S3_W);exact S3_K.mpr (by nlinarith)
      calc k0•vc.v (x 2)< k0•vc.v (x 2)+m 2•vc.v (x 2):=hM
         _<=(m 0•vc.v (x 0)+m 1•vc.v (x 1))+m 2•vc.v (x 2):=add_le_add_left hE _
    ·exact absurd rfl hu
   have htot:=S3_bc vc (ho ▸ hH);rw[←S3_r,←hn,hG,vc.v_zero,ho] at htot;exact absurd htot.symm (ne_of_lt V)
 have hpd1_val:vc.v (pd G x 1)=vc.v (x 0):=by
  have hj:O∈G.support:=by rw[MvPolynomial.mem_support_iff,E O (by rw[S3_aa];simp[O]),S3_aR rfl];exact S3_af
  have W:pd G x 1=x 0+∑ m∈G.support.erase O,aeval x (S3_D 1 (S3_M m (coeff m G))):=by
   show aeval x (S3_D 1 G)=_
   conv_lhs=>rw[G.as_sum,←Finset.add_sum_erase _ _ hj,S3_r,map_sum,S3_r,map_sum]
   congr 1;rw[E O (by rw[S3_aa];simp[O]),S3_aR rfl,show S3_M O (1:K)=X 0*X 1 by simp[O,X,S3_N]];simp[S3_aD]
  rw[W];apply S3_bc;refine S3_cs vc _ _ (vc.v (x 0)) (Y ▸ coe_lt_top e0) λm hm=>?_;obtain ⟨ht,B⟩:=mem_erase.mp hm;rw[pderiv_monomial]
  by_cases hm1:m 1=0
  ·simp[hm1,vc.v_zero,←Y]
  ·refine S3_l ?_ (S3_bZ vc x (m - S3_J) (coeff m G*m 1) _ le_rfl)
   rw[S3_u];have hK:((m - S3_J:S3_m)) 0=m 0:=by rw[S3_aK,S3_aJ];simp
   have hJ:((m - S3_J:S3_m)) 1=m 1-1:=by rw[S3_aK,S3_aJ];simp
   have hI:((m - S3_J:S3_m)) 2=m 2:=by rw[S3_aK,S3_aJ];simp
   rw[hK,hJ,hI]
   by_cases hm0:m 0>=1
   ·have hL:1<=(m 0-1)+(m 1-1)+m 2:=by
     by_contra hc;push Not at hc;apply ht;ext k;fin_cases k<;>simp[O]<;>omega
    have hr:(1:S3_W)<=(m 0-1)•vc.v (x 0)+(m 1-1)•vc.v (x 1)+m 2•vc.v (x 2):=by
     rcases (show 1<=m 0-1∨1<=m 1-1∨1<=m 2 by omega) with ha|hb|hc
     ·rw[add_assoc]
      calc (1:S3_W)<=1•vc.v (x 0):=by simpa using za 0
         _<=(m 0-1)•vc.v (x 0):=S3_ar _ (A 0) ha
         _<=_:=S3_R (add_nonneg (S3_Y (A 1) _) (S3_Y (A 2) _))
     ·calc (1:S3_W)<=1•vc.v (x 1):=by simpa using za 1
         _<=(m 1-1)•vc.v (x 1):=S3_ar _ (A 1) hb
         _<=_:=S3_t (S3_L (S3_Y (A 0) _)) (S3_R (S3_Y (A 2) _))
     ·calc (1:S3_W)<=1•vc.v (x 2):=by simpa using za 2
         _<=m 2•vc.v (x 2):=S3_ar _ (A 2) hc
         _<=_:=S3_L (add_nonneg (S3_Y (A 0) _) (S3_Y (A 1) _))
    have hq:m 0•vc.v (x 0)=vc.v (x 0)+(m 0-1)•vc.v (x 0):=by conv_lhs=>rw[show m 0=1+(m 0-1) by omega,add_nsmul,one_nsmul]
    rw[hq];exact S3_l (show vc.v (x 0)< vc.v (x 0)+1 by rw[←Y,show (1:S3_W)=((1:ℤ):S3_W) from rfl,←S3_o];exact S3_K.mpr (by omega)) (by rw[show vc.v (x 0)+(m 0-1)•vc.v (x 0)+(m 1-1)•vc.v (x 1)+m 2•vc.v (x 2)=vc.v (x 0)+((m 0-1)•vc.v (x 0)+(m 1-1)•vc.v (x 1)+m 2•vc.v (x 2)) by ac_rfl];exact add_le_add_right hr _)
   ·have T:m 0=0:=by omega
    by_cases hm1_2:2<=m 1
    ·have hL:1<=(m 1-2)+m 2:=by
      by_contra hc;push Not at hc;have hV:S3_d m=2:=by rw[S3_aa];omega
      have hU:=E m hV;rw[S3_j ht] at hU;exact S3_F B hU
     have hp:m 1-1=1+(m 1-2):=by omega
     rw[hp,add_nsmul,one_nsmul,T,zero_nsmul,S3_5]
     have hr:(1:S3_W)<=(m 1-2)•vc.v (x 1)+m 2•vc.v (x 2):=by
      rcases (show 1<=m 1-2∨1<=m 2 by omega) with ha|hb
      ·calc (1:S3_W)<=1•vc.v (x 1):=by simpa using za 1
          _<=(m 1-2)•vc.v (x 1):=S3_ar _ (A 1) ha
          _<=_:=S3_R (S3_Y (A 2) _)
      ·calc (1:S3_W)<=1•vc.v (x 2):=by simpa using za 2
          _<=m 2•vc.v (x 2):=S3_ar _ (A 2) hb
          _<=_:=S3_L (S3_Y (A 1) _)
     exact S3_l (show vc.v (x 0)< vc.v (x 0)+1 by rw[←Y,show (1:S3_W)=((1:ℤ):S3_W) from rfl,←S3_o];exact S3_K.mpr (by omega)) (by rw[show vc.v (x 1)+(m 1-2)•vc.v (x 1)+m 2•vc.v (x 2)=vc.v (x 1)+((m 1-2)•vc.v (x 1)+m 2•vc.v (x 2)) by ac_rfl];exact S3_B zc hr)
    ·have hi:m 1=1:=by omega
     have hm2:k0 < m 2:=by
      by_contra hc;push Not at hc;have J:m=S3_J+S3_Z (m 2):=by ext k;fin_cases k<;>simp[T,hi]
      rw[J] at B;exact S3_F B (zb (m 2) hc).2
     rw[T,hi];simp only[Nat.sub_self,zero_nsmul,S3_5];exact S3_l hA (S3_ar _ (A 2) hm2.le)
 have U:pd G x 1≠0:=by intro hz;rw[hz,vc.v_zero] at hpd1_val;exact absurd hpd1_val.symm (mt (vc.v_eq_top _).mp hd)
 rw[S3_bl vc.1 G x hG U];apply S3_aV vc U;rw[hpd1_val];have hQ:=vc.v_jac (x 2) (x 0) (za 2) (za 0);have h1:vc.v (x 0)+1<=vc.v (x 2)+vc.v (x 0):=by rw[add_comm (vc.v (x 0)) 1];exact S3_B (za 2) le_rfl
 have hB:vc.v (x 0)+1<=vc.v (jPair vc.1 x 1)+1:=S3_t h1 hQ;exact by simpa[jPair] using hB
theorem an_binode_omega_isInt:AnBinodeProp:=by
 intro K L Res _ _ _ _ _ _ vc G h8 hw je x jg hG ji jj;obtain ⟨M,u,_,jh,hZ⟩:=S3_bC G h8
 have hN:∀k:ℕ,∃(G':S3_P K) (y:Fin 3->L),S3_O G' 0 2∧S3_8 2 G'=X 0*X 1∧(∀s < 2+k,coeff (S3_I+S3_Z s) G'=0∧coeff (S3_J+S3_Z s) G'=0)∧(S3_aW u M∈ S3_aX G')∧(∀j,(1:S3_W)<=vc.v (y j))∧aeval y G'=0∧(∃i,pd G' y i≠0)∧(∃j,jPair vc.1 y j≠0)∧omega vc.1 G' y=omega vc.1 G x:=by
  intro k
  induction k with
  | zero=>
   refine ⟨G,x,hw,je,λs hs=>?_,hZ,jg,hG,ji,jj,rfl⟩;have jl:S3_d (S3_I+S3_Z s)<=2:=by rw[S3_aa];simp;omega
   have jk:S3_d (S3_J+S3_Z s)<=2:=by rw[S3_aa];simp;omega
   have ja:∀i:Fin 3,(i=0∨i=1)->coeff (S3_s i 1+S3_Z s) G=0:=λi hi=>by
    have hd:S3_d (S3_s i 1+S3_Z s)<=2:=by rcases hi with rfl|rfl<;>assumption
    by_cases hlt:S3_d (S3_s i 1+S3_Z s)< 2
    ·by_contra hc;exact not_le_of_gt hlt ((S3_ao G 2).mp hw _ (S3_G hc))
    ·have h:=S3_g (coeff (S3_s i 1+S3_Z s)) je
     rw[S3_H,S3_aR (le_antisymm hd (Nat.le_of_not_lt hlt)),show (X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1 by simp[X,S3_N],S3_c,S3_j] at h
     ·exact h
     ·rcases hi with rfl|rfl
      ·intro hj;have :=S3_g (λf=>f 1) hj;simp at this
      ·intro hj;have :=S3_g (λf=>f 0) hj;simp at this
   exact ⟨ja 0 (S3_aU rfl),ja 1 (S3_aT rfl)⟩
  | succ k ih=>obtain ⟨G1,y1,hJ,jd,hD,hL,ht,jn,hU,h5,hW⟩:=ih;obtain ⟨G2,hI,jc,hC,hK,hF⟩:=S3_ca vc G1 (2+k) M u (by omega) hJ jd hD hL;obtain ⟨y2,jf,jm,hT,h1,hom2⟩:=hF y1 ht jn hU h5;exact ⟨G2,y2,hI,jc,λs hs=>hC s (by omega),hK,jf,jm,hT,h1,hom2.trans hW⟩
 obtain ⟨G',y,V,hr,F,hM,ht,hP,hV,hz,hX⟩:=hN M
 have I:∃k < M+2,(S3_ap G').coeff k≠0:=by
  by_contra hall;push Not at hall;have Y:S3_PX^(M+2)∣ S3_ap G':=S3_ax.mpr hall;have ho:S3_PX^(M+2)∣ S3_ap (S3_D 0 G'):=S3_ax.mpr λs hs=>by rw[S3_bM G' 0 (S3_aU rfl) s];exact (F s (by omega)).1
  have hn:S3_PX^(M+2)∣ S3_ap (S3_D 1 G'):=S3_ax.mpr λs hs=>by rw[S3_bM G' 1 (S3_aT rfl) s];exact (F s (by omega)).2
  have hl:S3_PX^(M+1)∣ S3_ap (S3_D 2 G'):=by rw[S3_b2];obtain ⟨q,hq⟩:=Y;rw[hq,Polynomial.derivative_mul,Polynomial.derivative_X_pow];exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:M+1<=M+2-1)) _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  have E:S3_PX^(M+1)∣
    S3_ap (S3_aW u M):=by
   refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
   ·rintro g (rfl|rfl|rfl|rfl)
    ·exact dvd_trans (pow_dvd_pow _ (by omega)) Y
    ·exact dvd_trans (pow_dvd_pow _ (by omega)) ho
    ·exact dvd_trans (pow_dvd_pow _ (by omega)) hn
    ·exact hl
   ·simp
   ·intro a b _ _ ha hb;rw[S3_r];exact dvd_add ha hb
   ·intro a b _ hb;rw[S3_X,S3_q];exact dvd_mul_of_dvd_right hb _
  have hO:S3_ap (S3_aW u M)=u*S3_PX^M:=by rw[S3_q,S3_z,←S3_aP];simp[S3_ap]
  rw[hO] at E;obtain ⟨q,hq⟩:=E;have hh:S3_PX ∣ u:=⟨q,mul_right_cancel₀ (S3_ag M Polynomial.X_ne_zero) (by rw[hq];ring)⟩;exact jh (Polynomial.X_dvd_iff.mp hh)
 let W:=Nat.find I;have A:(S3_ap G').coeff W≠0:=(Nat.find_spec I).2;have hu:W < M+2:=(Nat.find_spec I).1
 have O:3<=W:=by
  by_contra hlt;push Not at hlt;rw[S3_a7] at A
  by_cases h2:W=2
  ·have h:=S3_g (coeff (S3_Z 2)) hr
   rw[S3_H,S3_aR (by rw[S3_aa];simp),show (X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1 by simp[X,S3_N],S3_c,S3_j (by intro hj;have :=S3_g (λf=>f 0) hj;simp at this)] at h;exact A (by rwa[h2])
  ·have hp:S3_d (S3_Z W)< 2:=by
    rw[S3_aa];simp;omega
   exact not_le_of_gt hp ((S3_ao G' 2).mp V _ (S3_G A))
 have hk:S3_PX^W ∣ S3_ap G':=S3_ax.mpr λs hs=>by by_contra hne;exact Nat.find_min I hs ⟨lt_trans hs hu,hne⟩
 obtain ⟨w,U⟩:=hk
 have hS:w.coeff 0≠0:=by
  have :=S3_g (λp:S3_Q K=>p.coeff W) U;have T:(S3_PX^W*w).coeff W=w.coeff 0:=by simpa using Polynomial.coeff_X_pow_mul w W 0
  rw[T] at this;rwa[←this]
 rw[←hX]
 by_cases h01:vc.v (y 0)<=vc.v (y 1)
 ·exact S3_bv vc G' W w O hS V hr (λs hs=>F s (by omega)) U y ht h01 hP hz
 ·push Not at h01
  let σ:Fin 3->S3_P K:=![X 1,X 0,X 2];let Gs:=S3_b σ G';let ys:Fin 3->L:=![y 1,y 0,y 2];have hσ_map:(λk=>aeval ys (σ k))=y:=by ext k;fin_cases k<;>simp[σ,ys]
  have hA:det3 (λa b=>aeval ys (S3_D b (σ a)))=-1:=by simp[σ,det3,S3_aD]
  obtain ⟨_,h0,hy⟩:=S3_bf vc.1 σ G' ys (hσ_map.symm ▸ hP) (hσ_map.symm ▸ hV) (hσ_map.symm ▸ hz) (by rw[hA];exact neg_ne_zero.mpr S3_af)
  have hσ_coeff:∀m:S3_m,coeff m Gs=coeff (S3_s 0 (m 1)+S3_s 1 (m 0)+S3_Z (m 2)) G':=by
   intro m;show coeff m (S3_b σ G')=_
   conv_lhs=>rw[G'.as_sum,map_sum,S3_x]
   have hE:∀B:S3_m,coeff m (S3_b σ (S3_M B (coeff B G')))=if S3_s 0 (B 1)+S3_s 1 (B 0)+S3_Z (B 2)=m
     then coeff B G' else 0:=by
    intro B;rw[S3_a2,S3_p];simp only[σ,S3_au,S3_av,S3_aw,S3_aF,S3_aG];have hY:(C (coeff B G'):S3_P K)*(X 1^B 0*X 0^B 1*X 2^B 2)=S3_M (S3_s 0 (B 1)+S3_s 1 (B 0)+S3_Z (B 2)) (coeff B G'):=by rw[mul_comm (X 1^B 0) (X 0^B 1)];simp only[X,S3_S,one_pow,S3_N,S3_ac,S3_X,S3_7,S3_aj,S3_7]
    exact (S3_g (coeff m) hY).trans (S3_c _ _ _)
   simp_rw[hE];let J:=S3_s (0:Fin 3) (m 1)+S3_s 1 (m 0)+S3_Z (m 2)
   have h6:∀B:S3_m,S3_s 0 (B 1)+S3_s 1 (B 0)+S3_Z (B 2)=m↔B=J:=by
    intro B;constructor
    ·intro h;ext k;fin_cases k
     ·have :=S3_g (λf=>f 1) h;simp[J] at this ⊢;exact this
     ·have :=S3_g (λf=>f 0) h;simp[J] at this ⊢;exact this
     ·have :=S3_g (λf=>f 2) h;simp[J] at this ⊢;exact this
    ·intro h;subst h;ext k;fin_cases k<;>simp[J]
   simp_rw[h6]
   by_cases hm:J∈G'.support
   ·rw[S3_w J]
    ·simp[J]
    ·intro x _ hx;simp[hx]
    ·intro h;exact absurd hm h
   ·rw[S3_aS.mp hm]
    exact S3_aC λx hx=>S3_j (λh=>hm (by rwa[←h]))
  have hH:S3_O Gs 0 2:=by rw[S3_ao];intro m hm;have hc:=S3_F hm;rw[hσ_coeff] at hc;have :=(S3_ao G' 2).mp V _ (S3_G hc);rw[S3_aa] at this ⊢;simp at this;omega
  have jb:S3_8 2 Gs=X 0*X 1:=by
   ext m;rw[S3_H]
   by_cases h2:S3_d m=2
   ·rw[S3_aR h2,hσ_coeff]
    have hp:S3_d (S3_s (0:Fin 3) (m 1)+S3_s 1 (m 0)+S3_Z (m 2))=2:=by rw[S3_aa] at h2 ⊢;simp;omega
    have h:=S3_g (coeff (S3_s (0:Fin 3) (m 1)+S3_s 1 (m 0)+S3_Z (m 2))) hr;rw[S3_H,S3_aR hp] at h;rw[h];have hR:(X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1:=by simp[X,S3_N]
    rw[hR,S3_c,S3_c];have h7:S3_I+S3_J=S3_s 0 (m 1)+S3_s 1 (m 0)+S3_Z (m 2)↔S3_I+S3_J=m:=⟨λhe=>by ext k;fin_cases k;(exact by have :=S3_g (λf=>f 1) he;simpa using this);(exact by have :=S3_g (λf=>f 0) he;simpa using this);(exact by have :=S3_g (λf=>f 2) he;simpa using this),λhe=>by subst he;ext k;fin_cases k<;>simp⟩;simp[h7]
   ·rw[S3_j h2,eq_comm,show (X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1 by simp[X,S3_N],S3_c,S3_j]
    intro h;subst h;apply h2;rw[S3_aa];simp
  have hB:∀s ≤ W,coeff (S3_I+S3_Z s) Gs=0∧coeff (S3_J+S3_Z s) Gs=0:=by
   intro s hs;have h:=F s (by omega);constructor
   ·rw[hσ_coeff];convert h.2 using 2;ext k;fin_cases k<;>simp
   ·rw[hσ_coeff];convert h.1 using 2;ext k;fin_cases k<;>simp
  have h9:S3_ap Gs=S3_PX^W*w:=by rw[←U];ext s;rw[S3_a7,hσ_coeff,S3_a7];congr 1;ext k;fin_cases k<;>simp
  have hQ:∀k,(1:S3_W)<=vc.v (ys k):=by intro k;fin_cases k<;>exact ht _
  have hv:=S3_bv vc Gs W w O hS hH jb hB h9
   ys hQ h01.le (by rw[S3_ak,hσ_map,hP]) h0
  rw[hA,inv_neg,inv_one,neg_one_mul,hσ_map] at hy;rw[hy] at hv;rwa[vc.isInt_iff,vc.v_neg,←vc.isInt_iff] at hv
end S3_2
section S3_3
variable {K L Res:Type u}[Field K][Field L][Algebra K L][Field Res][Algebra K Res]
lemma S3_cE (k:ℕ) (e:ℤ):k•(e:S3_W)=(((k:ℤ)*e:ℤ):S3_W):=by
 induction k with|zero=>simp|succ k ih=>rw[S3_ad,ih,←WithTop.coe_add];congr 1;push_cast;ring
lemma S3_cc {P Q:S3_P K} {d:ℕ} (hP:∀m∈P.support,d<=S3_d m) (hQ:∀m∈Q.support,d<=S3_d m): ∀m∈(P+Q).support,d<=S3_d m:=λm hm=>by
 rcases mem_union.mp (S3_aq hm) with h|h
 ·exact hP m h
 ·exact hQ m h
lemma S3_bD {P Q:S3_P K} {d1 d2:ℕ} (hP:∀m∈P.support,d1<=S3_d m) (hQ:∀m∈Q.support,d2<=S3_d m): ∀m∈(P*Q).support,d1+d2<=S3_d m:=λm hm=>by obtain ⟨u,hu,v,hv,rfl⟩:=mem_add.mp (support_mul _ _ hm);have h0:(u+v) 0=u 0+v 0:=rfl;have h1:(u+v) 1=u 1+v 1:=rfl;have h2:(u+v) 2=u 2+v 2:=rfl;have hp:=hP u hu;have hq:=hQ v hv;rw[S3_aa] at hp hq ⊢;omega
lemma S3_bR (i:Fin 3):∀m∈(X i:S3_P K).support,1<=S3_d m:=by
 intro m B;have A:=S3_F B;rw[X,S3_c] at A;split_ifs at A with h
 ·subst h;rw[S3_aa];fin_cases i<;>simp
 ·exact absurd rfl A
lemma S3_cB (i:Fin 3):∀m∈(X i^2:S3_P K).support,2<=S3_d m:=by rw[sq];exact S3_bD (S3_bR i) (S3_bR i)
lemma S3_cd (P:S3_P K) (h0:eval 0 P=0): ∀m∈P.support,1<=S3_d m:=λm hm=>by
 by_contra hc;push Not at hc;have :m=0:=by rw[S3_aa] at hc;ext k;fin_cases k<;>simp<;>omega
 rw[this] at hm;exact S3_F hm (by rwa[S3_ai])
lemma S3_cx {P:S3_P K} (hP:∀m∈P.support,1<=S3_d m) (k:ℕ): ∀m∈(P^k).support,k<=S3_d m:=by
 induction k with
 | zero=>intro _ _;exact S3_y _
 | succ k ih=>rw[pow_succ];exact λm hm=>by have :=S3_bD ih hP m hm;omega
lemma S3_b8 {P Q:S3_P K} {h:S3_m} {d1 d2:ℕ} (A:S3_d h=2) (h3:3<=d1+d2) (hP:∀m∈P.support,d1<=S3_d m) (hQ:∀m∈Q.support,d2<=S3_d m): coeff h (P*Q)=0:=by by_contra hc;have :=S3_bD hP hQ h (S3_G hc);omega
lemma S3_a0 (i j:Fin 3) (k:ℕ) (R:S3_P K) (h:(i≠j∧1<=k)∨(i=j∧2<=k)): coeff (S3_s i 1) (X j^k*R)=0:=by
 rw[show (X j:S3_P K)^k*R=∑ m∈R.support,S3_M (m+S3_s j k) (coeff m R) by
  conv_lhs=>rw[R.as_sum,Finset.mul_sum]
  exact S3_aB rfl λm _=>S3_a4 j k m _,S3_x]
 refine S3_aC λm _=>?_;rw[S3_c,S3_j];intro A;have :=S3_g (λf:S3_m=>f j) A;rcases h with ⟨hne,B⟩|⟨rfl,B⟩
 ·simp[Finsupp.single_eq_of_ne hne.symm] at this;omega
 ·simp at this;omega
lemma S3_bo (c:K) (t s:ℕ): coeff (S3_Z s) (C c*X 2^t:S3_P K)=if s=t then c else 0:=by
 rw[show (C c*X 2^t:S3_P K)=S3_M (S3_Z t) c by
  rw[X,S3_S,one_pow,S3_aj,S3_7,S3_ac,S3_X,S3_7],S3_c]
 by_cases h:s=t
 ·simp[h]
 ·rw[S3_j (λhe=>h (by have :=S3_g (λf:S3_m=>f 2) he;simpa using this.symm)),S3_j h]
lemma S3_cy {P:S3_P K} {a:K} (hx:∀m∈P.support,m 0=0) (hy:∀m∈P.support,m 1=0): ∀m∈(P - C a).support,m 0=0∧m 1=0:=λm hm=>by
 rcases mem_union.mp (support_sub (σ:=Fin 3) (R:=K) P (C a) hm) with h1|h2
 ·exact ⟨hx m h1,hy m h1⟩
 ·have hc:=S3_F h2
  rw[show (C a:S3_P K)=S3_M 0 a from rfl,S3_c] at hc;split_ifs at hc with h
  ·subst h;simp
  ·exact absurd rfl hc
lemma S3_cu (x:Fin 3->L) (P:S3_P K) (hP:∀m∈P.support,m 0=0∧m 1=0): aeval x P=S3_PA (x 2) (S3_ap P):=by
 change aeval x P=((S3_PA (x 2)).comp (aeval ![0,0,S3_PX])) P
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum,map_sum]
 refine S3_aB rfl λm hm=>?_;obtain ⟨B,A⟩:=hP m hm;simp only[AlgHom.coe_comp,Function.comp_apply,aeval_monomial,S3_q];congr 1
 ·simp
 ·have h:∀(g:Fin 3->L),(m.prod λk e=>g k^e)=∏ k:Fin 3,g k^m k:=λg=>by
   change ∏ k∈m.support,_=_;exact prod_subset (subset_univ _) λk _ hk=>by simp[S3_n.mp hk]
  rw[map_finsuppProd,show (m.prod λi k=>S3_PA (x 2) ((![0,0,(S3_PX:S3_Q K)] i)^k))=(m.prod λi k=>S3_PA (x 2) (![0,0,(S3_PX:S3_Q K)] i)^k) from Finset.prod_congr rfl λ_ _=>S3_z _ _ _];rw[h x,h (λk=>S3_PA (x 2) (![0,0,S3_PX] k)),S3_p,S3_p];simp[B,A]
lemma S3_bF (vc:ValCtx K L Res) (G:S3_P K) (c:K) (t M:ℕ) (ht:1<=t) (u:S3_Q K) (U:Bool) (T:S3_aW u M∈ S3_aX G) (y:Fin 3->L) (O:∀j,(1:S3_W)<=vc.v (y j)) (hG:aeval y G=0) (V:∃i,pd G y i≠0) (W:∃j,jPair vc.1 y j≠0):
  let Φ:Fin 3->S3_P K:=if U then ![X 0,X 1+C c*X 2^t,X 2] else ![X 0+C c*X 2^t,X 1,X 2]
  let y':Fin 3->L:=if U then ![y 0,y 1 - S3_A K L c*y 2^t,y 2]
   else ![y 0 - S3_A K L c*y 2^t,y 1,y 2]
  (S3_aW u M∈ S3_aX (S3_b Φ G))∧(∀j,(1:S3_W)<=vc.v (y' j))∧aeval y' (S3_b Φ G)=0∧(∃i,pd (S3_b Φ G) y' i≠0)∧(∃j,jPair vc.1 y' j≠0)∧omega vc.1 (S3_b Φ G) y'=omega vc.1 G y:=by
 intro Φ y';have A:∀(a:L),(1:S3_W)<=vc.v a->(1:S3_W)<=vc.v (a - S3_A K L c*y 2^t):=λa ha=>by refine S3_t (le_min ha ?_) (S3_bK vc _ _);rw[vc.v_mul,S3_aA];exact S3_t (by simpa using O 2) (S3_t (S3_ar _ (S3_t S3_h (O 2)) ht) (S3_L (S3_a5 vc c)))
 cases U
 ·have J:=S3_bi G (C c*X 2^t) 0 (λi=>by fin_cases i<;>simp[S3_aD,S3_as]) (λ_=>by simp) M u T
  have I:(![X 0+C c*X 2^t,X 1+0,X 2]:Fin 3->S3_P K)=Φ:=by ext j;fin_cases j<;>simp[Φ]
  have hmap:(λj=>aeval y' (Φ j))=y:=by ext j;fin_cases j<;>simp[Φ,y']
  have h:det3 (λi j=>aeval y' (S3_D j (Φ i)))=1:=by simp[Φ,det3,S3_aD,S3_as]
  obtain ⟨E,F,B⟩:=S3_bf vc.1 Φ G y' (hmap.symm ▸ hG) (hmap.symm ▸ V) (hmap.symm ▸ W) (by rw[h];exact S3_af);rw[h,inv_one,S3_6,hmap] at B;exact ⟨by simpa only[I] using J,λj=>by fin_cases j;exact A _ (O 0);exact O 1;exact O 2,by rw[S3_ak,hmap,hG],E,F,B⟩
 ·have J:=S3_bi G 0 (C c*X 2^t) (λ_=>by simp) (λi=>by fin_cases i<;>simp[S3_aD,S3_as]) M u T
  have I:(![X 0+0,X 1+C c*X 2^t,X 2]:Fin 3->S3_P K)=Φ:=by ext j;fin_cases j<;>simp[Φ]
  have hmap:(λj=>aeval y' (Φ j))=y:=by ext j;fin_cases j<;>simp[Φ,y']
  have h:det3 (λi j=>aeval y' (S3_D j (Φ i)))=1:=by simp[Φ,det3,S3_aD,S3_as]
  obtain ⟨E,F,B⟩:=S3_bf vc.1 Φ G y' (hmap.symm ▸ hG) (hmap.symm ▸ V) (hmap.symm ▸ W) (by rw[h];exact S3_af);rw[h,inv_one,S3_6,hmap] at B;exact ⟨by simpa only[I] using J,λj=>by fin_cases j;exact O 0;exact A _ (O 1);exact O 2,by rw[S3_ak,hmap,hG],E,F,B⟩
lemma S3_bW (F:S3_P K): S3_8 2 F= C (coeff (S3_s 0 2) F)*X 0^2+ C (coeff (S3_I+S3_J) F)*(X 0*X 1)+ C (coeff (S3_s 1 2) F)*X 1^2+ C (coeff (S3_I+S3_Z 1) F)*(X 0*X 2)+ C (coeff (S3_J+S3_Z 1) F)*(X 1*X 2)+ C (coeff (S3_Z 2) F)*X 2^2:=by
 have T:∀(a b c:ℕ),(X 0:S3_P K)^a*X 1^b*X 2^c=S3_M (S3_s 0 a+S3_s 1 b+S3_Z c) 1:=by intro a b c;simp only[X,S3_S,one_pow,S3_N,S3_ac,S3_X,S3_7]
 have J:∀i:Fin 3,(X i:S3_P K)^2=S3_M (S3_s i 2) 1:=by intro i;simp only[X,S3_S,one_pow,S3_ac,S3_X,S3_7]
 have O:∀i j:Fin 3,(X i*X j:S3_P K)=S3_M (S3_s i 1+S3_s j 1) 1:=by intro i j;rw[X,X,S3_N,S3_6]
 ext m;rw[S3_H];simp only[S3_C,coeff_C_mul,J,O,S3_c];have U:∀(a b c:ℕ),(∀k:Fin 3,m k=(![a,b,c]:Fin 3->ℕ) k)->m=S3_s 0 a+S3_s 1 b+S3_Z c:=by intro a b c h;ext k;have :=h k;fin_cases k<;>simpa using this
 by_cases h2:S3_d m=2
 ·rw[S3_aR h2]
  rw[S3_aa] at h2;have I:m 0<=2:=by omega
  have E:m 1<=2:=by omega
  have B:m 2<=2:=by omega
  interval_cases h0:m 0<;>interval_cases h1:m 1<;>interval_cases h2':m 2<;> try omega
  ·have :m=S3_Z 2:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
  ·have :m=S3_J+S3_Z 1:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
  ·have :m=S3_s 1 2:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
  ·have :m=S3_I+S3_Z 1:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
  ·have :m=S3_I+S3_J:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
  ·have :m=S3_s 0 2:=by ext k;fin_cases k<;>simp[h0,h1,h2']
   subst this;simp[S3_aO,S3_aM]
 ·rw[S3_j h2]
  have A:∀s:S3_m,S3_d s=2->s≠m:=λs hs he=>h2 (he ▸ hs);simp[A (S3_s 0 2) (by rw[S3_aa];simp),A (S3_I+S3_J) (by rw[S3_aa];simp),A (S3_s 1 2) (by rw[S3_aa];simp),A (S3_I+S3_Z 1) (by rw[S3_aa];simp),A (S3_J+S3_Z 1) (by rw[S3_aa];simp),A (S3_Z 2) (by rw[S3_aa];simp)]
lemma S3_a8 (i:Fin 3) (P:S3_P K): ∃P0 P1:S3_P K,P=P0+X i*P1∧ (∀m∈P0.support,m i=0)∧ (∀j:Fin 3,j≠i->∀d:ℕ,(∀m∈P.support,d<=m j)-> (∀m∈P0.support,d<=m j)∧(∀m∈P1.support,d<=m j))∧ (∀j:Fin 3,j≠i-> (∀m∈P.support,m j=0)-> (∀m∈P0.support,m j=0)∧(∀m∈P1.support,m j=0))∧ (∀d:ℕ,(∀m∈P.support,d<=m i)->∀m∈P1.support,d-1<=m i)∧ eval 0 P0=eval 0 P:=by
 let P0:S3_P K:=∑ m∈P.support,if m i=0 then S3_M m (coeff m P) else 0;let P1:S3_P K:=∑ m∈P.support,if m i=0 then 0 else S3_M (m - S3_s i 1) (coeff m P)
 have B:∀J∈P0.support,J∈P.support∧J i=0:=by
  intro J F;have h:coeff J P0≠0:=S3_F F;simp only[P0,S3_x] at h;obtain ⟨m,I,E⟩:=S3_e h
  by_cases hi:m i=0
  ·simp only[S3_aR hi,S3_c] at E
   split_ifs at E with heq
   ·rw[←heq];exact ⟨I,hi⟩
   ·exact absurd rfl E
  ·simp[S3_j hi] at E
 have A:∀J∈P1.support,∃m∈P.support,m i≠0∧J=m - S3_s i 1:=by
  intro J F;have h:coeff J P1≠0:=S3_F F;simp only[P1,S3_x] at h;obtain ⟨m,I,E⟩:=S3_e h
  by_cases hi:m i=0
  ·simp[S3_aR hi] at E
  ·simp only[S3_j hi,S3_c] at E
   split_ifs at E with heq
   ·exact ⟨m,I,hi,heq.symm⟩
   ·exact absurd rfl E
 have T:P=P0+X i*P1:=by
  conv_lhs=>rw[P.as_sum]
  simp only[P0,P1,Finset.mul_sum,←sum_add_distrib];refine S3_aB rfl λm _=>?_
  by_cases hi:m i=0
  ·simp[S3_aR hi]
  ·simp only[S3_j hi,S3_5]
   rw[show (X i:S3_P K)=(X i)^1 by simp,S3_a4];refine S3_g (λe=>S3_M e (coeff m P)) (Finsupp.ext λj=>?_);rw[S3_aN,S3_aK,S3_aJ]
   by_cases O:j=i
   ·simp[O];omega
   ·simp[Ne.symm O]
 refine ⟨P0,P1,T,λm I=>(B m I).2,?_,?_,?_,?_⟩
 ·intro j O d U
  refine ⟨λm I=>U m (B m I).1,λJ F=>?_⟩;obtain ⟨m,I,_,rfl⟩:=A J F;have :((m - S3_s i 1:S3_m)) j=m j:=by rw[S3_aK,S3_aJ];simp[Ne.symm O]
  rw[this];exact U m I
 ·intro j O V
  refine ⟨λm I=>V m (B m I).1,λJ F=>?_⟩;obtain ⟨m,I,_,rfl⟩:=A J F;have :((m - S3_s i 1:S3_m)) j=m j:=by rw[S3_aK,S3_aJ];simp[Ne.symm O]
  rw[this];exact V m I
 ·intro d U J F
  obtain ⟨m,I,_,rfl⟩:=A J F;have :((m - S3_s i 1:S3_m)) i=m i-1:=by rw[S3_aK,S3_aJ];simp
  rw[this];have :=U m I;omega
 ·conv_rhs=>rw[T]
  simp
lemma S3_bp (i:Fin 3) (k:ℕ) (P:S3_P K) (h:∀m∈P.support,k<=m i): ∃Q:S3_P K,P=X i^k*Q∧ (∀j:Fin 3,j≠i->(∀m∈P.support,m j=0)->∀m∈Q.support,m j=0)∧ (∀j:Fin 3,j≠i->∀d:ℕ,(∀m∈P.support,d<=m j)->∀m∈Q.support,d<=m j)∧ (∀d:ℕ,(∀m∈P.support,d<=m i)->∀m∈Q.support,d - k<=m i):=by
 let Q:S3_P K:=∑ m∈P.support,S3_M (m - S3_s i k) (coeff m P)
 have A:∀F∈Q.support,∃m∈P.support,F=m - S3_s i k:=by
  intro F B;have T:coeff F Q≠0:=S3_F B;simp only[Q,S3_x,S3_c] at T;obtain ⟨m,I,J⟩:=S3_e T;split_ifs at J with heq
  ·exact ⟨m,I,heq.symm⟩
  ·exact absurd rfl J
 refine ⟨Q,?_,?_,?_,?_⟩
 ·conv_lhs=>rw[P.as_sum]
  simp only[Q,Finset.mul_sum];refine S3_aB rfl λm I=>?_;rw[S3_a4];refine S3_g (λe=>S3_M e (coeff m P)) (Finsupp.ext λj=>?_);rw[S3_aN,S3_aK,S3_aJ]
  by_cases E:j=i
  ·have hk:=h m I;simp[E];omega
  ·simp[Ne.symm E]
 ·intro j E U F B
  obtain ⟨m,I,rfl⟩:=A F B
  rw[show (m - S3_s i k) j=m j by
   simp[S3_aK,Ne.symm E]]
  exact U m I
 ·intro j E d O F B
  obtain ⟨m,I,rfl⟩:=A F B
  rw[show (m - S3_s i k) j=m j by
   simp[S3_aK,Ne.symm E]]
  exact O m I
 ·intro d O F B
  obtain ⟨m,I,rfl⟩:=A F B;rw[show (m - S3_s i k) i=m i - k by simp[S3_aK]];have :=O m I;omega
lemma S3_bm (P:S3_P K) (h0:eval 0 P=0) (E:∀m∈P.support,m 0=0) (B:∀m∈P.support,m 1=0): ∀m∈P.support,1<=m 2:=by
 intro m h;by_contra hlt;push Not at hlt;have A:m=0:=by ext k;fin_cases k<;>simp[E m h,B m h]<;>omega
 rw[A] at h;exact S3_F h (by rwa[S3_ai])
lemma S3_br (Φ:Fin 3->S3_P K) (P:S3_P K) (F:∀k:Fin 3,(∀m∈P.support,m k=0)∨Φ k=X k): S3_b Φ P=P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine S3_aB rfl λm hm=>?_;rw[S3_a2];have h:S3_M m (coeff m P)=C (coeff m P)*∏ k:Fin 3,(X k:S3_P K)^m k:=by rw[monomial_eq];congr 1;change ∏ k∈m.support,_=_;apply prod_subset (subset_univ _);intro k _ B;simp[S3_n.mp B]
 rw[h];congr 1;refine Finset.prod_congr rfl λk _=>?_;rcases F k with A|E
 ·simp[A m hm]
 ·simp[E]
lemma S3_b9 (β:K) (t:ℕ) (P:S3_P K):
  let Φy:Fin 3->S3_P K:=![X 0,X 1+C β*X 2^t,X 2]
  ((∀m∈P.support,m 0=0)->∀m'∈(S3_b Φy P).support,m' 0=0)∧(∀d:ℕ,(∀m∈P.support,d<=m 2)->∀m'∈(S3_b Φy P).support,d<=m' 2):=by
 intro Φy
 have B:∀m∈P.support,∀m'∈(S3_b Φy (S3_M m (coeff m P))).support,m' 0=m 0∧m 2<=m' 2:=by
  intro m _ m' h;rw[S3_a2,S3_p] at h;simp only[Φy,S3_au,S3_av,S3_aw,S3_aF,S3_aG,add_pow] at h;rw[Finset.mul_sum,Finset.sum_mul,Finset.mul_sum] at h;have E:=S3_F h;rw[S3_x] at E;obtain ⟨i,_,A⟩:=S3_e E
  have F:C (coeff m P)*(X 0^m 0*(X 1^i*(C β*X 2^t)^(m 1 - i)*((m 1).choose i:S3_P K))*X 2^m 2)=S3_M (S3_s 0 (m 0)+S3_s 1 i+S3_Z (m 2+t*(m 1 - i))) (coeff m P*(β^(m 1 - i)*(m 1).choose i)):=by
   let idx:S3_m:=S3_s 0 (m 0)+S3_s 1 i+S3_Z (m 2+t*(m 1 - i))
   have U:S3_M idx (coeff m P*(β^(m 1 - i)*(m 1).choose i))=C (coeff m P*(β^(m 1 - i)*(m 1).choose i))*(X 0^m 0*X 1^i*X 2^(m 2+t*(m 1 - i))):=by
    rw[monomial_eq];congr 1;change ∏ k∈idx.support,_=_
    rw[show ∏ k∈idx.support,(X k:S3_P K)^idx k=∏ k:Fin 3,(X k:S3_P K)^idx k from by
     apply prod_subset (subset_univ _)
     intro k _ O;simp[S3_n.mp O]]
    rw[S3_p];simp[idx]
   change C (coeff m P)*_=S3_M idx _;rw[U,show m 2+t*(m 1 - i)=t*(m 1 - i)+m 2 by ring,pow_add];simp only[mul_pow,←pow_mul,S3_q,S3_z,_root_.map_natCast];ring
  rw[F,S3_c] at A;split_ifs at A with J
  ·subst J;simp
  ·exact absurd rfl A
 constructor
 ·intro V m' h
  have E:=S3_F h
  conv_lhs at E=>rw[P.as_sum,map_sum,S3_x]
  obtain ⟨m,I,A⟩:=S3_e E;rw[(B m I m' (S3_G A)).1,V m I]
 ·intro d T m' h
  have E:=S3_F h
  conv_lhs at E=>rw[P.as_sum,map_sum,S3_x]
  obtain ⟨m,I,A⟩:=S3_e E;exact S3_t (T m I) (B m I m' (S3_G A)).2
lemma S3_a3 (Φ:Fin 3->S3_P K) (P:S3_P K) (h0:eval 0 P=0) (hΦ0:∀k,eval 0 (Φ k)=0): eval 0 (S3_b Φ P)=0:=by rw[S3_bb];have :(λk=>eval 0 (Φ k))=0:=funext hΦ0;rwa[this]
lemma S3_cG (vc:ValCtx K L Res) (h2:(2:K)≠0):vc.v (2:L)=0:=by have h:=vc.v_alg 2 h2;rwa[S3_an] at h
lemma S3_cv (vc:ValCtx K L Res) (x:Fin 3->L) (U:∀k,(1:S3_W)<=vc.v (x k)) (q:S3_P K) (hq0:eval 0 q=0): vc.v (1+aeval x q)=0:=by
 have I:(1:S3_W)<=vc.v (aeval x q):=by
  apply S3_bu vc x q 1;intro m E;have B:m≠0:=by intro F;rw[F] at E;exact S3_F E (by rwa[S3_ai])
  have A:1<=m 0∨1<=m 1∨1<=m 2:=by by_contra hc;push Not at hc;apply B;ext k;fin_cases k<;>simp<;>omega
  have h:∀k:Fin 3,(0:S3_W)<=m k•vc.v (x k):=λk=>S3_Y (S3_t S3_h (U k)) _;rw[S3_u];rcases A with T|O|J
  ·exact S3_t (U 0) (S3_t (show vc.v (x 0)<=m 0•vc.v (x 0) by
    calc vc.v (x 0)=1•vc.v (x 0):=(one_nsmul _).symm
       _<=m 0•vc.v (x 0):=S3_ar _ (S3_t S3_h (U 0)) T) (by rw[add_assoc];exact S3_R (add_nonneg (h 1) (h 2))))
  ·exact S3_t (U 1) (S3_t (show vc.v (x 1)<=m 1•vc.v (x 1) by
    calc vc.v (x 1)=1•vc.v (x 1):=(one_nsmul _).symm
       _<=m 1•vc.v (x 1):=S3_ar _ (S3_t S3_h (U 1)) O) (S3_t (S3_L (h 0)) (S3_R (h 2))))
  ·exact S3_t (U 2) (S3_t (show vc.v (x 2)<=m 2•vc.v (x 2) by
    calc vc.v (x 2)=1•vc.v (x 2):=(one_nsmul _).symm
       _<=m 2•vc.v (x 2):=S3_ar _ (S3_t S3_h (U 2)) J) (S3_L (add_nonneg (h 0) (h 1))))
 rw[S3_bc vc (by rw[S3_bY];exact S3_l (by decide:(0:S3_W)< 1) I),S3_bY]
lemma S3_bw (vc:ValCtx K L Res) (x:Fin 3->L) (T:∀k,(1:S3_W)<=vc.v (x k)) (P:S3_P K) (h0:eval 0 P=0) (O:∀m∈P.support,m 0=0): min (vc.v (x 1)) (vc.v (x 2))<=vc.v (aeval x P):=by
 have h:∀k,(0:S3_W)<=vc.v (x k):=λk=>S3_t S3_h (T k);apply S3_bu vc x P;intro m A;have B:m≠0:=by intro F;rw[F] at A;exact S3_F A (by rwa[S3_ai])
 have E:1<=m 1∨1<=m 2:=by by_contra hc;push Not at hc;apply B;ext k;fin_cases k<;>simp[O m A]<;>omega
 rw[S3_u,O m A,zero_nsmul,S3_5];rcases E with J|I
 ·exact S3_t (S3_ae _ _) (S3_t (by simpa using S3_ar _ (h 1) J) (S3_R (S3_Y (h 2) _)))
 ·exact S3_t (S3_U _ _) (S3_t (by simpa using S3_ar _ (h 2) I) (S3_L (S3_Y (h 1) _)))
lemma S3_bk (vc:ValCtx K L Res) (x:Fin 3->L) (I:∀k,(1:S3_W)<=vc.v (x k)) (P:S3_P K) (d:ℕ) (hP:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2): d•vc.v (x 2)<=vc.v (aeval x P):=by have h:(0:S3_W)<=vc.v (x 2):=S3_t S3_h (I 2);apply S3_bu vc x P;intro m A;obtain ⟨F,E,B⟩:=hP m A;rw[S3_u,F,E,zero_nsmul,zero_nsmul,S3_5,S3_5];exact S3_ar _ h B
lemma S3_bx (vc:ValCtx K L Res) (x:Fin 3->L) (T:∀k,(1:S3_W)<=vc.v (x k)) (P:S3_P K) (d:ℕ) (hP:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2): (d-1)•vc.v (x 2)<=vc.v (aeval x (S3_D 2 P)):=by apply S3_bk vc x T (S3_D 2 P) (d-1);intro O B;have F:=S3_F B;rw[S3_aH] at F;have A:O+S3_Z 1∈P.support:=S3_G (λh=>F (by simp[h]));obtain ⟨J,I,E⟩:=hP _ A;simp only[S3_aN,S3_aJ] at J I E;refine ⟨by simpa using J,by simpa using I,by simp at E;omega⟩
structure S3_a1 {K:Type u}[Field K] (G:S3_P K)
  (b a:K) (r_ord m_ord g_ord:ℕ) where
 q:S3_P K
 A0:S3_P K
 A1:S3_P K
 h3:S3_P K
 h4:S3_P K
 f:S3_P K
 g:S3_P K
 hb:b≠0
 hG:G=X 0^2*(1+q)+X 0*(A0+X 1*A1)+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*h3+X 1^2*h4)+X 1*f+g
 hq0:eval 0 q=0
 hA10:eval 0 A1=0
 hh30:eval 0 h3=0
 hA0:∀m∈A0.support,m 0=0∧m 1=0∧r_ord<=m 2
 hf:∀m∈f.support,m 0=0∧m 1=0∧m_ord<=m 2
 hg:∀m∈g.support,m 0=0∧m 1=0∧g_ord<=m 2
 hA1_x:∀m∈A1.support,m 0=0
 hh3_x:∀m∈h3.support,m 0=0
 hh4_x:∀m∈h4.support,m 0=0
lemma S3_az {P Q:S3_P K} {d:ℕ} (hP:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2) (hQ:∀m∈Q.support,m 0=0∧m 1=0∧d<=m 2): ∀m∈(P+Q).support,m 0=0∧m 1=0∧d<=m 2:=λm hm=>by
 rcases mem_union.mp (S3_aq hm) with hp|hq
 ·exact hP m hp
 ·exact hQ m hq
lemma S3_aZ {P Q:S3_P K} {d1 d2:ℕ} (hP:∀m∈P.support,m 0=0∧m 1=0∧d1<=m 2) (hQ:∀m∈Q.support,m 0=0∧m 1=0∧d2<=m 2): ∀m∈(P*Q).support,m 0=0∧m 1=0∧d1+d2<=m 2:=λm hm=>by obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp (support_mul P Q hm);obtain ⟨a0,a1,a2⟩:=hP a ha;obtain ⟨b0,b1,b2⟩:=hQ b hb;exact ⟨by simp[a0,b0],by simp[a1,b1],by simp;omega⟩
lemma S3_ah (c:K) (d:ℕ): ∀m∈(C c*X 2^d:S3_P K).support,m 0=0∧m 1=0∧d<=m 2:=by
 intro m E;have h:(C c*X 2^d:S3_P K)=S3_M (S3_Z d) c:=by rw[X,S3_S,one_pow,S3_aj,S3_7,S3_ac,S3_X,S3_7]
 rw[h] at E;have B:=S3_F E;rw[S3_c] at B;split_ifs at B with A
 ·subst A;simp
 ·exact absurd rfl B
lemma S3_aY {P Q:S3_P K} (hP:∀m∈P.support,m 0=0) (hQ:∀m∈Q.support,m 0=0): ∀m∈(P+Q).support,m 0=0:=λm hm=>by
 rcases mem_union.mp (S3_aq hm) with hp|hq
 ·exact hP m hp
 ·exact hQ m hq
lemma S3_aQ {P Q:S3_P K} (hP:∀m∈P.support,m 0=0) (hQ:∀m∈Q.support,m 0=0): ∀m∈(P*Q).support,m 0=0:=λm hm=>by obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp (support_mul P Q hm);simp[hP a ha,hQ b hb]
lemma S3_a9 {P:S3_P K} {d d':ℕ} (h:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2) (hle:d'<=d): ∀m∈P.support,m 0=0∧m 1=0∧d'<=m 2:=λm hm=>let ⟨a0,a1,a2⟩:=h m hm;⟨a0,a1,S3_t hle a2⟩
lemma S3_a6 (c:K) (k s d:ℕ) (P:S3_P K) (hP:∀m∈P.support,m 0=0∧m 1=0∧d<=m 2) (hlt:s < k+d): coeff (S3_Z s) (C c*X 2^k*P)=0:=by by_contra hc;have :=(S3_aZ (S3_ah c k) hP _ (S3_G hc)).2.2;simp at this;omega
lemma S3_ch {G:S3_P K} {b a:K} {za zb zc:ℕ} (D:S3_a1 G b a za zb zc) (α:K) (t:ℕ) (ht:3<=t):
  let Φx:Fin 3->S3_P K:=![X 0+C α*X 2^t,X 1,X 2]
  ∃D':S3_a1 (S3_b Φx G) b a (min za t) (min zb (t+1)) (min zc (min (2*t) (t+za))),(D'.A0=D.A0+C (2*α)*X 2^t+(D.A0 - D.A0)+(D'.A0 - D.A0 - C (2*α)*X 2^t))∧((2:K)=0->∀m∈D'.A0.support,m 0=0∧m 1=0∧min za (2*t)<=m 2)∧(∀s ≤ t,coeff (S3_Z s) D'.A0=coeff (S3_Z s) D.A0+if s=t then 2*α else 0)∧(∀s ≤ 2*t,coeff (S3_Z s) D'.g=coeff (S3_Z s) D.g+(if s=2*t then α^2 else 0)+(if t < za then 0 else coeff (S3_Z s) (C α*X 2^t*D.A0))):=by
 intro Φx;let q':=S3_b Φx D.q;have hN:eval 0 q'=0:=S3_a3 Φx D.q D.hq0 (λk=>by fin_cases k<;>simp[Φx,show t≠0 by omega]);obtain ⟨qa,U,hH,hF,_,_,_,hM⟩:=S3_a8 0 q';rw[hN] at hM;obtain ⟨hT,hn,hx,hw,_,_,_,_⟩:=S3_a8 0 U;obtain ⟨q_xz,hl,hp,hu,_,hv,_,_⟩:=S3_a8 1 hT;have hc:=hv 0 (by decide) hw;have A:∀m∈q_xz.support,m 0=0∧m 1=0∧0<=m 2:=λm hm=>⟨hc.1 m hm,hu m hm,S3_y _⟩;have hd:U=q_xz+X 1*hl+X 0*hn:=by rw[hx,hp]
 obtain ⟨q_z,hU,hy,ho,_,hD,_,hqz0⟩:=S3_a8 1 qa;have I:=hD 0 (by decide) hF;have h:∀m∈q_z.support,m 0=0∧m 1=0∧1<=m 2:=λm hm=>⟨I.1 m hm,ho m hm,S3_bm q_z (hqz0.trans hM) I.1 ho m hm⟩;obtain ⟨q_y0,q_y2,hE,hr,_,ha,_,_⟩:=S3_a8 1 hU;have T:∀m∈q_y0.support,m 0=0∧m 1=0∧0<=m 2:=λm hm=>⟨(ha 0 (by decide) I.2).1 m hm,hr m hm,S3_y _⟩;have Y:∀m∈q_y2.support,m 0=0:=(ha 0 (by decide) I.2).2;obtain ⟨A1_z,V,hK,he,_,hA,_,hB⟩:=S3_a8 1 D.A1;rw[D.hA10] at hB;have F:=(hA 0 (by decide) D.hA1_x);have hi:∀m∈A1_z.support,m 0=0∧m 1=0∧1<=m 2:=λm hm=>⟨F.1 m hm,he m hm,S3_bm A1_z hB F.1 he m hm⟩;have hh:q'=q_z+X 1*q_y0+X 1^2*q_y2+X 0*U:=by rw[hH,hy,hE];ring
 let O:=q'+C (2*α)*X 2^t*U+C (α^2)*X 2^(2*t)*hn;let J:=D.A0+C (2*α)*X 2^t+C (2*α)*X 2^t*q_z+C (α^2)*X 2^(2*t)*q_xz;let E:=D.A1+C (2*α)*X 2^t*(q_y0+X 1*q_y2)+C (α^2)*X 2^(2*t)*hl;let B:=D.h3+C (α^2)*X 2^(2*t-1)*q_y2+C α*X 2^(t-1)*V;let hk:=D.f+C (α^2)*X 2^(2*t)*q_y0+C α*X 2^t*A1_z;let hj:=D.g+C (α^2)*X 2^(2*t)+C (α^2)*X 2^(2*t)*q_z+C α*X 2^t*D.A0
 have hJ:S3_b Φx G=X 0^2*(1+O)+X 0*(J+X 1*E)+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*B+X 1^2*D.h4)+X 1*hk+hj:=by
  rw[S3_g (S3_b Φx) D.hG];simp only[S3_r,S3_q,S3_z,S3_a,S3_am,S3_al];have hq:∀P:S3_P K,(∀m∈P.support,m 0=0)->S3_b Φx P=P:=λP hP=>S3_br Φx P (λk=>by fin_cases k;exact S3_aU hP;exact S3_aT rfl;exact S3_aT rfl);rw[hq D.A0 (λm hm=>(D.hA0 m hm).1),hq D.A1 D.hA1_x,hq D.h3 D.hh3_x,hq D.h4 D.hh4_x,hq D.f (λm hm=>(D.hf m hm).1),hq D.g (λm hm=>(D.hg m hm).1)];have hX:Φx 0=X 0+C α*X 2^t:=rfl;have hW:Φx 1=X 1:=rfl;have hV:Φx 2=X 2:=rfl;rw[hX,hW,hV];change (X 0+C α*X 2^t)^2*(1+q')+(X 0+C α*X 2^t)*(D.A0+X 1*D.A1)+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*D.h3+X 1^2*D.h4)+X 1*D.f+D.g=_;have h0:(X 2:S3_P K)^(2*t)=X 2*X 2^(2*t-1):=by conv_lhs=>rw[show 2*t=1+(2*t-1) by omega,pow_add,pow_one]
  have hY:(X 2:S3_P K)^t=X 2*X 2^(t-1):=by conv_lhs=>rw[show t=1+(t-1) by omega,pow_add,pow_one]
  have hQ:(X 2^t:S3_P K)^2=X 2^(2*t):=by rw[←pow_mul];ring_nf
  simp only[O,J,E,B,hk,hj,S3_q,S3_z,S3_an]
  have h1:(X 0+C α*X 2^t)^2*(1+q')=X 0^2*(1+q')+2*C α*X 2^t*X 0*(1+q_z+X 1*q_y0+X 1^2*q_y2+X 0*U)+C α^2*X 2^(2*t)*(1+q_z+X 1*q_y0+X 1^2*q_y2+X 0*U):=by
   calc _=X 0^2*(1+q')+2*C α*X 2^t*X 0*(1+q')+C α^2*(X 2^t)^2*(1+q'):=by ring
      _=_:=by rw[hQ,hh];ring
  have h2:(X 0+C α*X 2^t)*(D.A0+X 1*D.A1)=X 0*(D.A0+X 1*D.A1)+C α*X 2^t*D.A0+C α*X 2^t*X 1*(A1_z+X 1*V):=by rw[hK];ring
  rw[h1,h2];have hR:(C α:S3_P K)^2*X 2^(2*t)*(X 1^2*q_y2)=X 1^2*X 2*(C α^2*X 2^(2*t-1)*q_y2):=by rw[h0];ring
  have hS:(C α:S3_P K)*X 2^t*X 1*(X 1*V)=X 1^2*X 2*(C α*X 2^(t-1)*V):=by rw[hY];ring
  have hI:X 0^2*(1+q')+2*C α*X 2^t*X 0*(1+q_z+X 1*q_y0+X 1^2*q_y2+X 0*U)+C α^2*X 2^(2*t)*(1+q_z+X 1*q_y0+X 1^2*q_y2+X 0*U)+(X 0*(D.A0+X 1*D.A1)+C α*X 2^t*D.A0+C α*X 2^t*X 1*(A1_z+X 1*V))+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*D.h3+X 1^2*D.h4)+X 1*D.f+D.g=X 0^2*(1+(q'+2*C α*X 2^t*U+C α^2*X 2^(2*t)*hn))+X 0*(D.A0+2*C α*X 2^t+2*C α*X 2^t*q_z+C α^2*X 2^(2*t)*q_xz+X 1*(D.A1+2*C α*X 2^t*(q_y0+X 1*q_y2)+C α^2*X 2^(2*t)*hl))+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*D.h3+X 1^2*D.h4)+C α^2*X 2^(2*t)*(X 1^2*q_y2)+C α*X 2^t*X 1*(X 1*V)+X 1*(D.f+C α^2*X 2^(2*t)*q_y0+C α*X 2^t*A1_z)+(D.g+C α^2*X 2^(2*t)+C α^2*X 2^(2*t)*q_z+C α*X 2^t*D.A0):=by
   have hO:(C α:S3_P K)^2*X 2^(2*t)*(X 0*U)=X 0^2*(C α^2*X 2^(2*t)*hn)+X 0*(C α^2*X 2^(2*t)*q_xz+X 1*(C α^2*X 2^(2*t)*hl)):=by rw[hd];ring
   linear_combination hO
  rw[hI,hR,hS];ring
 let D':S3_a1 (S3_b Φx G) b a (min za t) (min zb (t+1)) (min zc (min (2*t) (t+za))):={
  q:=O,A0:=J,A1:=E,h3:=B,h4:=D.h4,f:=hk,g:=hj
  hb:=D.hb,hG:=hJ
  hq0:=by show eval 0 O=0;simp only[O,S3_r,S3_q,S3_z,S3_an,eval_C,eval_X,Pi.zero_apply,hN,S3_9 (by omega:t≠0),S3_9 (by omega:2*t≠0),S3_v,S3_4,S3_i]
  hA10:=by show eval 0 E=0;simp only[E,S3_r,S3_q,S3_z,S3_an,eval_C,eval_X,Pi.zero_apply,D.hA10,S3_9 (by omega:t≠0),S3_9 (by omega:2*t≠0),S3_v,S3_4,S3_i]
  hh30:=by show eval 0 B=0;simp only[B,S3_r,S3_q,S3_z,eval_C,eval_X,Pi.zero_apply,D.hh30,S3_9 (by omega:2*t-1≠0),S3_9 (by omega:t-1≠0),S3_v,S3_4,S3_i]
  hA0:=S3_az (S3_az (S3_az (S3_a9 D.hA0 (S3_ae _ _)) (S3_a9 (S3_ah (2*α) t) (S3_U _ _))) (S3_a9 (S3_aZ (S3_ah (2*α) t) h) (by omega))) (S3_a9 (S3_aZ (S3_ah (α^2) (2*t)) A) (by omega))
  hf:=S3_az (S3_az (S3_a9 D.hf (S3_ae _ _)) (S3_a9 (S3_aZ (S3_ah (α^2) (2*t)) T) (by omega))) (S3_a9 (S3_aZ (S3_ah α t) hi) (by omega))
  hg:=S3_az (S3_az (S3_az (S3_a9 D.hg (S3_ae _ _)) (S3_a9 (S3_ah (α^2) (2*t)) (by omega))) (S3_a9 (S3_aZ (S3_ah (α^2) (2*t)) h) (by omega))) (S3_a9 (S3_aZ (S3_ah α t) D.hA0) (by omega))
  hA1_x:=S3_aY (S3_aY D.hA1_x (S3_aQ (λm hm=>(S3_ah (2*α) t m hm).1) (S3_aY (λm hm=>(T m hm).1) (S3_aQ (λm hm=>by
       have :=S3_F hm;rw[X,S3_c] at this;split_ifs at this with hZ
       ·subst hZ;simp
       ·exact absurd rfl this) Y)))) (S3_aQ (λm hm=>(S3_ah (α^2) (2*t) m hm).1) hc.2)
  hh3_x:=S3_aY (S3_aY D.hh3_x (S3_aQ (λm hm=>(S3_ah (α^2) (2*t-1) m hm).1) Y)) (S3_aQ (λm hm=>(S3_ah α (t-1) m hm).1) F.2)
  hh4_x:=D.hh4_x
 }
 refine ⟨D',by ring,?_,?_,?_⟩
 ·intro h2
  have hL:D'.A0=D.A0+C (α^2)*X 2^(2*t)*q_xz:=by simp[D',J,show (2*α:K)=0 by rw[h2,S3_4]]
  rw[hL]
  exact S3_az (λm hm=>let ⟨a0,a1,a2⟩:=D.hA0 m hm;⟨a0,a1,S3_t (S3_ae _ _) a2⟩)
   (λm hm=>let ⟨a0,a1,a2⟩:=S3_aZ (S3_ah (α^2) (2*t)) A m hm;⟨a0,a1,S3_t (S3_U _ _) (by omega)⟩)
 ·intro s hs
  change coeff (S3_Z s) (D.A0+C (2*α)*X 2^t+C (2*α)*X 2^t*q_z+C (α^2)*X 2^(2*t)*q_xz)=_;simp only[S3_C];have W:=S3_a6 (2*α) t s 1 q_z h (by omega);have hC:=S3_a6 (α^2) (2*t) s 0 q_xz A (by omega);have hz:=S3_bo (2*α) t s;rw[W,hC,S3_i,S3_i,hz]
 ·intro s hs
  change coeff (S3_Z s) (D.g+C (α^2)*X 2^(2*t)+C (α^2)*X 2^(2*t)*q_z+C α*X 2^t*D.A0)=_;simp only[S3_C];have W:=S3_a6 (α^2) (2*t) s 1 q_z h (by omega);have hz:=S3_bo (α^2) (2*t) s;rw[W,S3_i,hz];congr 1;split_ifs with h5
  ·exact S3_a6 α t s za D.A0 D.hA0 (by omega)
  ·rfl
lemma S3_ci {G:S3_P K} {b a:K} {zb za zc:ℕ} (D:S3_a1 G b a zb za zc) (β:K) (t:ℕ) (ht:3<=t):
  let Φy:Fin 3->S3_P K:=![X 0,X 1+C β*X 2^t,X 2]
  ∃D':S3_a1 (S3_b Φy G) b a (min zb (t+1)) (min za (t+1)) (min zc (min (2*t+1) (t+za))),(∀s ≤ t+1,coeff (S3_Z s) D'.f=coeff (S3_Z s) D.f+if s=t+1 then 2*b*β else 0)∧(∀s ≤ 2*t+1,coeff (S3_Z s) D'.g=coeff (S3_Z s) D.g+(if s=2*t+1 then b*β^2 else 0)+(if s=2*t+1∧t+1<=za then β*coeff (S3_Z (t+1)) D.f
     else if t+1<=za then 0
     else coeff (S3_Z s) (C β*X 2^t*D.f))):=by
 intro Φy;have hx:=S3_b9 β t;let q':=S3_b Φy D.q;have h5:eval 0 q'=0:=S3_a3 Φy D.q D.hq0 (λk=>by fin_cases k<;>simp[Φy,show t≠0 by omega]);let A1':=S3_b Φy D.A1;have hQ:eval 0 A1'=0:=S3_a3 Φy D.A1 D.hA10 (λk=>by fin_cases k<;>simp[Φy,show t≠0 by omega]);have ho:∀m∈A1'.support,m 0=0:=(hx D.A1).1 D.hA1_x;obtain ⟨A1z,ja,hp,hn,_,hN,_,hO⟩:=S3_a8 1 A1';rw[hQ] at hO;have J:=hN 0 (by decide) ho;have hu:∀m∈A1z.support,m 0=0∧m 1=0∧1<=m 2:=λm A=>⟨J.1 m A,hn m A,S3_bm A1z hO J.1 hn m A⟩;let Q:S3_P K:=C a*X 1+X 2*D.h3+X 1^2*D.h4;let Q':S3_P K:=S3_b Φy Q
 have hD:∀m∈Q'.support,m 0=0:=(hx Q).1 (S3_aY (S3_aY (λm A=>by
    have hc:=S3_F A
    rw[show C a*(X 1:S3_P K)=S3_M (S3_J) a by
     rw[X,S3_aj,S3_7],S3_c] at hc
    split_ifs at hc with hK
    ·subst hK;simp
    ·exact absurd rfl hc) (S3_aQ (λm A=>(S3_ah (1:K) 1 m (by simpa using A)).1) D.hh3_x)) (S3_aQ (λm A=>by
   have hc:=S3_F A;rw[X,S3_S,one_pow,S3_c] at hc;split_ifs at hc with hK
   ·subst hK;simp
   ·exact absurd rfl hc) D.hh4_x))
 obtain ⟨Q0,jh,V,ha,_,hC,_,_⟩:=S3_a8 1 Q';obtain ⟨Q1,Q2,hy,hz,_,hA,_,_⟩:=S3_a8 1 jh;have hl:=(hC 0 (by decide) hD).1;have hh:=(hC 0 (by decide) hD).2;have T:=(hA 0 (by decide) hh).1;have O:=(hA 0 (by decide) hh).2;have I:Q'=C a*(X 1+C β*X 2^t)+X 2*S3_b Φy D.h3+(X 1+C β*X 2^t)^2*S3_b Φy D.h4:=by simp[Q',Q,Φy,S3_r,S3_q,S3_z]
 have hd:coeff 0 Q'=0:=by rw[S3_ai,I];simp[show t≠0 by omega]
 have W:coeff (S3_Z 1) Q'=0:=by
  rw[I,S3_C,S3_C]
  have h1:coeff (S3_Z 1) (C a*(X 1+C β*X 2^t):S3_P K)=0:=by
   rw[mul_add,S3_C]
   have jf:coeff (S3_Z 1) (C a*X 1:S3_P K)=0:=by
    rw[show C a*(X 1:S3_P K)=S3_M (S3_J) a by
     rw[X,S3_aj,S3_7],S3_c,S3_j]
    intro h;have :=S3_g (λf:S3_m=>f 1) h;simp at this
   have je:coeff (S3_Z 1) (C a*(C β*X 2^t):S3_P K)=0:=by rw[←mul_assoc,←S3_q];by_contra hc;have :=(S3_ah (a*β) t _ (S3_G hc)).2.2;simp at this;omega
   simp[jf,je]
  have h2:coeff (S3_Z 1) (X 2*S3_b Φy D.h3:S3_P K)=0:=by rw[show (X 2:S3_P K)*S3_b Φy D.h3=X 2^1*S3_b Φy D.h3 by simp,show S3_Z 1=0+S3_Z 1 by simp,S3_ba,S3_ai];exact S3_a3 Φy D.h3 D.hh30 (λk=>by fin_cases k<;>simp[Φy,show t≠0 by omega])
  have h3:coeff (S3_Z 1) ((X 1+C β*X 2^t)^2*S3_b Φy D.h4:S3_P K)=0:=by rw[add_sq,add_mul,add_mul,S3_C,S3_C,S3_a0 2 1 2 _ (S3_aU ⟨by decide,by omega⟩),show (2:S3_P K)*X 1*(C β*X 2^t)*S3_b Φy D.h4=X 2^t*(2*X 1*C β*S3_b Φy D.h4) by ring,S3_a0 2 2 t _ (S3_aT ⟨rfl,by omega⟩),show (C β*X 2^t:S3_P K)^2*S3_b Φy D.h4=X 2^(2*t)*(C (β^2)*S3_b Φy D.h4) by rw[mul_pow,←pow_mul,S3_z];ring,S3_a0 2 2 (2*t) _ (S3_aT ⟨rfl,by omega⟩)];simp
  simp[h1,h2,h3]
 have hH:∀m∈Q0.support,m 0=0∧m 1=0∧2<=m 2:=by
  intro m A;have h0:=hl m A;have h1:=ha m A;refine ⟨h0,h1,?_⟩;by_contra hlt;push Not at hlt;have hW:coeff m Q'=coeff m Q0:=by rw[V,S3_C,coeff_X_mul'];simp[h1]
  have hL:coeff m Q'≠0:=hW ▸ S3_F A;interval_cases h2:m 2
  ·have :m=0:=by ext k;fin_cases k<;>simp[h0,h1,h2]
   exact hL (this ▸ hd)
  ·have :m=S3_Z 1:=by ext k;fin_cases k<;>simp[h0,h1,h2]
   exact hL (this ▸ W)
 obtain ⟨Q0_r,hM,hB,jb,_⟩:=S3_bp 2 2 Q0 (λm A=>(hH m A).2.2);have hk:∀m∈Q0_r.support,m 0=0:=hB 0 (by decide) hl
 have hj:coeff 0 Q1=a:=by
  have h9:coeff (S3_J) Q'=coeff 0 Q1:=by
   rw[V,hy,S3_C,mul_add,S3_C];have h8:coeff (S3_J) Q0=0:=by by_contra hc;have :=ha _ (S3_G hc);simp at this
   have h7:coeff (S3_J) (X 1*Q1)=coeff 0 Q1:=by simpa using S3_ba 1 1 Q1 0
   have h6:coeff (S3_J) (X 1*(X 1*Q2))=0:=by rw[show X 1*(X 1*Q2)=X 1^2*Q2 by ring];exact S3_a0 1 1 2 Q2 (S3_aT ⟨rfl,by omega⟩)
   rw[h8,h7,h6];simp
  rw[←h9,I,S3_C,S3_C]
  have h1:coeff (S3_J) (C a*(X 1+C β*X 2^t):S3_P K)=a:=by
   rw[mul_add,S3_C,show C a*(X 1:S3_P K)=S3_M (S3_J) a by
      rw[X,S3_aj,S3_7],S3_c,S3_aR rfl,show C a*(C β*X 2^t:S3_P K)=C (a*β)*X 2^t by
      rw[←mul_assoc,←S3_q]]
   have h0:coeff (S3_J) (C (a*β)*X 2^t:S3_P K)=0:=by by_contra hc;have :=(S3_ah (a*β) t _ (S3_G hc)).2.1;simp at this
   rw[h0,S3_i]
  have h2:coeff (S3_J) (X 2*S3_b Φy D.h3:S3_P K)=0:=by simpa using S3_a0 1 2 1 (S3_b Φy D.h3) (S3_aU ⟨by decide,by omega⟩)
  have h3:coeff (S3_J) ((X 1+C β*X 2^t)^2*S3_b Φy D.h4:S3_P K)=0:=by rw[add_sq,add_mul,add_mul,S3_C,S3_C,S3_a0 1 1 2 _ (S3_aT ⟨rfl,by omega⟩),show (2:S3_P K)*X 1*(C β*X 2^t)*S3_b Φy D.h4=X 2^t*(2*X 1*C β*S3_b Φy D.h4) by ring,S3_a0 1 2 t _ (S3_aU ⟨by decide,by omega⟩),show (C β*X 2^t:S3_P K)^2*S3_b Φy D.h4=X 2^(2*t)*(C (β^2)*S3_b Φy D.h4) by rw[mul_pow,←pow_mul,S3_z];ring,S3_a0 1 2 (2*t) _ (S3_aU ⟨by decide,by omega⟩)];simp
  simp[h1,h2,h3]
 have U:∀m∈(Q1 - C a).support,m 0=0∧m 1=0∧1<=m 2:=λm A=>by have hR:=S3_cy (a:=a) T hz;exact ⟨(hR m A).1,(hR m A).2,S3_bm (Q1 - C a) (by rw[←S3_ai,coeff_sub,hj,show (C a:S3_P K)=S3_M 0 a from rfl,S3_c,S3_aR rfl,sub_self]) (λm' hm'=>(hR m' hm').1) (λm' hm'=>(hR m' hm').2) m A⟩
 obtain ⟨Q1_r,hi,_,_,_⟩:=S3_bp 2 1 (Q1 - C a) (λm A=>(U m A).2.2)
 have hQ1_eq:Q1=C a+X 2*Q1_r:=by
  have :Q1 - C a=X 2*Q1_r:=by simpa using hi
  linear_combination this
 have hr:∀m∈Q1_r.support,m 0=0∧m 1=0:=λm A=>by
  have hs:=U _ (S3_G (by
   rw[show Q1 - C a=X 2^1*Q1_r by simpa using hi,S3_ba]
   exact S3_F A))
  exact ⟨by simpa using hs.1,by simpa using hs.2.1⟩
 let he:=D.A0+C β*X 2^t*A1z;let F:=A1'+C β*X 2^t*ja;let E:=X 2*Q0_r+C (2*β)*X 2^(t-1)*Q1+C (β^2)*X 2^(2*t-1)*Q2+X 1*(Q1_r+C (2*β)*X 2^(t-1)*Q2);let hw:=D.f+C (2*b*β)*X 2^(t+1)+C (2*β)*X 2^(t+2)*Q0_r+C (β^2)*X 2^(2*t)*Q1;let hv:=D.g+C (b*β^2)*X 2^(2*t+1)+C β*X 2^t*D.f+C (β^2)*X 2^(2*t+2)*Q0_r;have B:∀m∈Q0_r.support,m 0=0∧m 1=0∧0<=m 2:=λm A=>⟨hk m A,hB 1 (by decide) ha m A,S3_y _⟩;have Y:∀m∈Q1.support,m 0=0∧m 1=0∧0<=m 2:=λm A=>⟨T m A,hz m A,S3_y _⟩
 have hT:S3_b Φy G=X 0^2*(1+q')+X 0*(he+X 1*F)+C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*E+X 1^2*Q2)+X 1*hw+hv:=by
  rw[S3_g (S3_b Φy) D.hG];simp only[S3_r,S3_q,S3_z,S3_a,S3_am,S3_al];have hV:∀P:S3_P K,(∀m∈P.support,m 1=0)->S3_b Φy P=P:=λP hP=>S3_br Φy P (λk=>by fin_cases k;exact S3_aT rfl;exact S3_aU hP;exact S3_aT rfl);rw[hV D.A0 (λm A=>(D.hA0 m A).2.1),hV D.f (λm A=>(D.hf m A).2.1),hV D.g (λm A=>(D.hg m A).2.1)];have hX:S3_b Φy (X 1^2*(C a*X 1+X 2*D.h3+X 1^2*D.h4))=(X 1+C β*X 2^t)^2*(Q0+X 1*Q1+X 1^2*Q2):=by have :S3_b Φy (C a*X 1+X 2*D.h3+X 1^2*D.h4)=Q':=rfl;rw[S3_q,S3_z,S3_al,this,V,hy];change (X 1+C β*X 2^t)^2*_=_;ring
  have hpow_t:(X 2:S3_P K)^t=X 2*X 2^(t-1):=by conv_lhs=>rw[show t=1+(t-1) by omega,pow_add,pow_one]
  have hpow_2t:(X 2:S3_P K)^(2*t)=X 2*X 2^(2*t-1):=by conv_lhs=>rw[show 2*t=1+(2*t-1) by omega,pow_add,pow_one]
  have hI:(X 2:S3_P K)^(t+2)=X 2^t*X 2^2:=by rw[←pow_add]
  have hE:(X 2:S3_P K)^(2*t+2)=X 2^(2*t)*X 2^2:=by rw[←pow_add]
  have hF:(X 2:S3_P K)^(2*t+1)=X 2*(X 2^t)^2:=by rw[←pow_mul,mul_comm t 2,pow_succ,mul_comm]
  have hJ:(X 2:S3_P K)^(t+1)=X 2*X 2^t:=by rw[pow_succ,mul_comm]
  have hS:(X 1+C β*X 2^t)^2*(Q0+X 1*Q1+X 1^2*Q2)=X 1^2*(C a*X 1+X 2*E+X 1^2*Q2)+X 1*(C (2*β)*X 2^(t+2)*Q0_r+C (β^2)*X 2^(2*t)*Q1)+C (β^2)*X 2^(2*t+2)*Q0_r:=by
   have jd:(X 2^t:S3_P K)^2=X 2^(2*t):=by rw[←pow_mul,mul_comm]
   have hZ:(X 2:S3_P K)*X 2^(t-1)=X 2^t:=hpow_t.symm;have hY:(X 2:S3_P K)*X 2^(2*t-1)=X 2^(2*t):=hpow_2t.symm;rw[hM];simp only[E,S3_q,S3_z,S3_an];rw[hI,hE];have hq:(X 2:S3_P K)*(X 2*Q0_r+2*C β*X 2^(t-1)*Q1+C β^2*X 2^(2*t-1)*Q2+X 1*(Q1_r+2*C β*X 2^(t-1)*Q2))=X 2^2*Q0_r+2*C β*X 2^t*Q1+C β^2*X 2^(2*t)*Q2+X 1*(X 2*Q1_r+2*C β*X 2^t*Q2):=by linear_combination (2*C β*Q1+2*C β*X 1*Q2)*hZ+C β^2*Q2*hY
   rw[hq]
   conv_lhs=>rw[hQ1_eq]
   linear_combination (C β^2*(X 2^2*Q0_r+X 1*(C a+X 2*Q1_r)+X 1^2*Q2))*jd+(2*C β*X 1^2*X 2^t+C β^2*X 1*X 2^(2*t))*hQ1_eq.symm
  have jg:(X 1+C β*X 2^t)^2*(C a*(X 1+C β*X 2^t)+X 2*S3_b Φy D.h3+(X 1+C β*X 2^t)^2*S3_b Φy D.h4)=(X 1+C β*X 2^t)^2*(Q0+X 1*Q1+X 1^2*Q2):=by rw[←hX];simp only[S3_r,S3_q,S3_z,S3_am,S3_al];rw[show Φy 1=X 1+C β*X 2^t from rfl,show Φy 2=X 2 from rfl]
  rw[show Φy 0=X 0 from rfl,show Φy 1=X 1+C β*X 2^t from rfl,show Φy 2=X 2 from rfl,jg,hS,show S3_b Φy D.A1=A1z+X 1*ja from hp];simp only[he,F,hw,hv,S3_q,S3_z,S3_an,hF,hJ,show 2*t=t*2 by ring,hp];ring
 let D':S3_a1 (S3_b Φy G) b a (min zb (t+1)) (min za (t+1)) (min zc (min (2*t+1) (t+za))):={
  q:=q',A0:=he,A1:=F,h3:=E,h4:=Q2,f:=hw,g:=hv
  hb:=D.hb,hG:=hT
  hq0:=h5
  hA10:=by show eval 0 F=0;simp only[F,S3_r,S3_q,S3_z,eval_C,eval_X,Pi.zero_apply,hQ,S3_9 (by omega:t≠0),S3_v,S3_4,S3_i]
  hh30:=by simp[E,show t-1≠0 by omega,show 2*t-1≠0 by omega]
  hA0:=S3_az (S3_a9 D.hA0 (S3_ae _ _)) (S3_a9 (S3_aZ (S3_ah β t) hu) (by omega))
  hf:=S3_az (S3_az (S3_az (S3_a9 D.hf (S3_ae _ _)) (S3_a9 (S3_ah (2*b*β) (t+1)) (S3_U _ _))) (S3_a9 (S3_aZ (S3_ah (2*β) (t+2)) B) (by omega))) (S3_a9 (S3_aZ (S3_ah (β^2) (2*t)) Y) (by omega))
  hg:=S3_az (S3_az (S3_az (S3_a9 D.hg (S3_ae _ _)) (S3_a9 (S3_ah (b*β^2) (2*t+1)) (by omega))) (S3_a9 (S3_aZ (S3_ah β t) D.hf) (by omega))) (S3_a9 (S3_aZ (S3_ah (β^2) (2*t+2)) B) (by omega))
  hA1_x:=S3_aY ho (S3_aQ (λm A=>(S3_ah β t m A).1) J.2)
  hh3_x:=S3_aY (S3_aY (S3_aY (S3_aQ (λm A=>(S3_ah (1:K) 1 m (by simpa using A)).1) hk) (S3_aQ (λm A=>(S3_ah (2*β) (t-1) m A).1) T)) (S3_aQ (λm A=>(S3_ah (β^2) (2*t-1) m A).1) O)) (S3_aQ (λm A=>by
    have hc:=S3_F A;rw[X,S3_c] at hc;split_ifs at hc with hK
    ·subst hK;simp
    ·exact absurd rfl hc) (S3_aY (λm A=>(hr m A).1) (S3_aQ (λm A=>(S3_ah (2*β) (t-1) m A).1) O)))
  hh4_x:=O
 }
 refine ⟨D',?_,?_⟩
 ·intro s hs
  change coeff (S3_Z s) (D.f+C (2*b*β)*X 2^(t+1)+C (2*β)*X 2^(t+2)*Q0_r+C (β^2)*X 2^(2*t)*Q1)=_;simp only[S3_C];have hU:=S3_a6 (2*β) (t+2) s 0 Q0_r B (by omega);have jc:=S3_a6 (β^2) (2*t) s 0 Q1 Y (by omega);have A:=S3_bo (2*b*β) (t+1) s;rw[hU,jc,S3_i,S3_i,A]
 ·intro s hs
  change coeff (S3_Z s) (D.g+C (b*β^2)*X 2^(2*t+1)+C β*X 2^t*D.f+C (β^2)*X 2^(2*t+2)*Q0_r)=_;simp only[S3_C];have hU:=S3_a6 (β^2) (2*t+2) s 0 Q0_r B (by omega);have A:=S3_bo (b*β^2) (2*t+1) s;rw[hU,S3_i,A];congr 1
  by_cases hle:t+1<=za
  ·by_cases hst:s=2*t+1
   ·simp only[hst,hle,and_self,if_true]
    rw[mul_assoc,coeff_C_mul,show S3_Z (2*t+1)=S3_Z (t+1)+S3_Z t by
       ext k;fin_cases k<;>simp<;>omega,S3_ba]
   ·rw[S3_j (λh=>hst h.1),S3_aR hle]
    exact S3_a6 β t s za D.f D.hf (by omega)
  ·simp[hle]
lemma S3_ck (vc:ValCtx K L Res) (h2:(2:K)≠0) (G:S3_P K) (b a:K) (n zb zc:ℕ) (w:S3_Q K) (D:S3_a1 G b a zb zc n) (hn:6<=n) (hr:n+1<=zb) (hm:n+2<=zc) (hw:w.coeff 0≠0) (zd:S3_ap D.g=S3_PX^n*w) (x:Fin 3->L) (za:∀k,(1:S3_W)<=vc.v (x k)) (hG:aeval x G=0) (ze:∃k,jPair vc.1 x k≠0): vc.isInt (omega vc.1 G x):=by
 have T:∀k,(0:S3_W)<=vc.v (x k):=λk=>S3_t S3_h (za k);have jd:vc.v (2:L)=0:=S3_cG vc h2;have jc:vc.v (S3_A K L b)=0:=vc.v_alg b D.hb;have hF:vc.v (1+aeval x D.q)=0:=S3_cv vc x za D.q D.hq0;have A:=S3_cE;have hK:pd G x 0=2*x 0*(1+aeval x D.q)+x 0^2*aeval x (S3_D 0 D.q)+aeval x D.A0+x 1*aeval x D.A1:=by show aeval x (S3_D 0 G)=_;rw[S3_g (S3_D 0) D.hG];simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(1:Fin 3)≠0),S3_k (by decide:(2:Fin 3)≠0),pderiv_C,S3_at,S3_as,smul_zero,nsmul_eq_mul,S3_ay 0 D.A0 (λm hm=>(D.hA0 m hm).1),S3_ay 0 D.A1 D.hA1_x,S3_ay 0 D.h3 D.hh3_x,S3_ay 0 D.h4 D.hh4_x,S3_ay 0 D.f (λm hm=>(D.hf m hm).1),S3_ay 0 D.g (λm hm=>(D.hg m hm).1)];simp[S3_aL];ring
 have hJ:pd G x 1=x 0^2*aeval x (S3_D 1 D.q)+x 0*(aeval x D.A1+x 1*aeval x (S3_D 1 D.A1))+2*S3_A K L b*x 2*x 1+3*S3_A K L a*x 1^2+2*x 2*x 1*aeval x D.h3+x 2*x 1^2*aeval x (S3_D 1 D.h3)+4*x 1^3*aeval x D.h4+x 1^4*aeval x (S3_D 1 D.h4)+aeval x D.f:=by show aeval x (S3_D 1 G)=_;rw[S3_g (S3_D 1) D.hG];simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(0:Fin 3)≠1),S3_k (by decide:(2:Fin 3)≠1),pderiv_C,S3_at,S3_as,smul_zero,nsmul_eq_mul,S3_ay 1 D.A0 (λm hm=>(D.hA0 m hm).2.1),S3_ay 1 D.f (λm hm=>(D.hf m hm).2.1),S3_ay 1 D.g (λm hm=>(D.hg m hm).2.1)];simp[S3_aL];ring
 have hI:pd G x 2=x 0^2*aeval x (S3_D 2 D.q)+x 0*aeval x (S3_D 2 D.A0)+x 0*x 1*aeval x (S3_D 2 D.A1)+S3_A K L b*x 1^2+x 1^2*aeval x D.h3+x 1^2*x 2*aeval x (S3_D 2 D.h3)+x 1^4*aeval x (S3_D 2 D.h4)+x 1*aeval x (S3_D 2 D.f)+aeval x (S3_D 2 D.g):=by show aeval x (S3_D 2 G)=_;rw[S3_g (S3_D 2) D.hG];simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(0:Fin 3)≠2),S3_k (by decide:(1:Fin 3)≠2),pderiv_C,S3_at,S3_as,smul_zero];simp only[S3_r,S3_q,S3_z,S3_a,S3_f,Nat.cast_ofNat,S3_aL,aeval_C];ring
 have O:∀P:S3_P K,(0:S3_W)<=vc.v (aeval x P):=λP=>(vc.isInt_iff _).mp (S3_bP vc x (λk=>(vc.isInt_iff _).mpr (T k)) P);have hi:=S3_bw vc x za D.A1 D.hA10 D.hA1_x;have hh:=S3_bw vc x za D.h3 D.hh30 D.hh3_x;have hj:=S3_bk vc x za D.A0 zb D.hA0;have hT:=S3_bk vc x za D.f zc D.hf;have hX:=S3_bx vc x za D.A0 zb D.hA0;have h7:=S3_bx vc x za D.f zc D.hf;have h6:=S3_bx vc x za D.g n D.hg;have F:=@S3_cg
 have hc:vc.v (x 0)< vc.v (x 1)+vc.v (x 2)->vc.v (x 0)< zb•vc.v (x 2)->vc.v (x 0)< vc.v (x 1)+min (vc.v (x 1)) (vc.v (x 2))->vc.isInt (omega vc.1 G x):=by
  intro hH jt jk;have hE:x 0≠0:=λhz=>by rw[hz,vc.v_zero] at hH;exact not_lt_of_ge le_top hH
  obtain ⟨e0,h8⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hE);have E:vc.v (2*x 0*(1+aeval x D.q))=vc.v (x 0):=by rw[vc.v_mul,vc.v_mul,jd,hF,S3_5,S3_i]
  have hN:vc.v (x 0)< vc.v (x 0^2*aeval x (S3_D 0 D.q)+aeval x D.A0+x 1*aeval x D.A1):=by
   have jp:vc.v (x 0)< vc.v (x 0^2*aeval x (S3_D 0 D.q)):=by rw[vc.v_mul,S3_aA,S3_V];refine S3_l ?_ (S3_R (O _));rw[←h8,←S3_o];have :(1:ℤ)<=e0:=S3_E.mp (by simpa[←h8] using za 0);exact S3_K.mpr (by omega)
   have jo:vc.v (x 0)< vc.v (aeval x D.A0):=S3_l jt hj;have jn:vc.v (x 0)< vc.v (x 1*aeval x D.A1):=by rw[vc.v_mul];exact S3_l jk (S3_B le_rfl hi)
   exact S3_l (lt_min (lt_min jp jo) jn) (S3_t (min_le_min_right _ (vc.v_add_min _ _)) (vc.v_add_min _ _))
  have hpd0_val:vc.v (pd G x 0)=vc.v (x 0):=by rw[hK,show 2*x 0*(1+aeval x D.q)+x 0^2*aeval x (S3_D 0 D.q)+aeval x D.A0+x 1*aeval x D.A1=2*x 0*(1+aeval x D.q)+(x 0^2*aeval x (S3_D 0 D.q)+aeval x D.A0+x 1*aeval x D.A1) by ring,S3_bc vc (E ▸ hN),E]
  have ht:pd G x 0≠0:=λhz=>by rw[hz,vc.v_zero] at hpd0_val;exact absurd hpd0_val.symm (mt (vc.v_eq_top _).mp hE)
  rw[S3_bl vc.1 G x hG ht];apply S3_aV vc ht;rw[hpd0_val]
  have hv:vc.v (x 0)+1<=vc.v (x 1)+vc.v (x 2):=by
   cases h1:vc.v (x 1) with
   | top=>simp
   | coe e1=>
    cases h2':vc.v (x 2) with
    | top=>simp
    | coe e2=>rw[←h8,h1,h2',←S3_o] at hH;rw[←h8,show (1:S3_W)=((1:ℤ):S3_W) from rfl,←S3_o,←S3_o];have :=S3_K.mp hH;exact S3_E.mpr (by omega)
  exact S3_bT (c:=(1:ℤ)) (by simpa[jPair] using S3_t hv (vc.v_jac (x 1) (x 2) (za 1) (za 2)))
 by_cases hyz:vc.v (x 1)<=vc.v (x 2)
 ·
  have hd:x 1≠0:=by
   intro jb;have hZ:x 2=0:=(vc.v_eq_top _).mp (top_unique (by rwa[jb,vc.v_zero] at hyz))
   have js:x 0^2*(1+aeval x D.q)=0:=by
    have ji:aeval x D.A0=0:=(vc.v_eq_top _).mp (top_unique (by
     have :zb•vc.v (x 2)=⊤:=by rw[hZ,vc.v_zero];obtain ⟨k,hk⟩:∃k,zb=k+1:=⟨zb-1,by omega⟩;rw[hk,S3_ad];simp
     rwa[this] at hj))
    rw[D.hG] at hG;simp only[S3_r,S3_q,S3_z,S3_a,S3_aL,aeval_C,jb,hZ,ji,S3_v,S3_4,S3_i,S3_9 (by decide:2≠0)] at hG
    have jr:aeval x D.g=0:=(vc.v_eq_top _).mp (top_unique (by
     have jq:=S3_bk vc x za D.g n D.hg;have :n•vc.v (x 2)=⊤:=by rw[hZ,vc.v_zero];obtain ⟨k,hk⟩:∃k,n=k+1:=⟨n-1,by omega⟩;rw[hk,S3_ad];simp
     rwa[this] at jq))
    rwa[jr,S3_i] at hG
   have h9:1+aeval x D.q≠0:=λh=>by rw[h,vc.v_zero] at hF;exact absurd hF (by simp)
   have jm:x 0=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp js).resolve_right h9);obtain ⟨k,hk⟩:=ze;apply hk;fin_cases k<;>simp[jPair,jac,jm,jb,hZ,S3_bI]
  obtain ⟨e1,J⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hd);have hU:(1:ℤ)<=e1:=S3_E.mp (by simpa[←J] using za 1)
  by_cases hx_lt:vc.v (x 0)< 2•vc.v (x 1)
  ·
   apply hc
   ·rw[S3_V] at hx_lt;exact S3_l hx_lt (S3_B le_rfl hyz)
   ·refine S3_l hx_lt (S3_t (S3_ar _ (T 1) (by omega:2<=zb)) (F hyz zb))
   ·rwa[min_eq_left hyz,←S3_V]
  ·
   push Not at hx_lt;have E:vc.v (S3_A K L b*x 1^2)=2•vc.v (x 1):=by rw[vc.v_mul,jc,S3_5,S3_aA]
   have hY:2•vc.v (x 1)< ⊤:=by rw[←J,A];exact coe_lt_top _
   have hR:∀k:ℕ,3<=k->2•vc.v (x 1)< k•vc.v (x 2):=λk hk=>by refine S3_l ?_ (F hyz k);rw[←J,A,A];exact S3_K.mpr (by push_cast;nlinarith)
   have U:∀a b':S3_W,2•vc.v (x 1)< a->(0:S3_W)<=b'->2•vc.v (x 1)< a+b':=λ_ _ ha hb'=>S3_l ha (S3_R hb')
   have V:∀a b':S3_W,2•vc.v (x 1)<=a->(1:S3_W)<=b'->2•vc.v (x 1)< a+b':=λa b' ha hb'=>
    S3_l (by
     rw[←J,A]
     exact S3_K.mpr (by push_cast;omega):2•vc.v (x 1)< 2•vc.v (x 1)+1) (S3_B ha hb')
   let hC:L:=x 0^2*aeval x (S3_D 2 D.q)+x 0*aeval x (S3_D 2 D.A0)+x 0*x 1*aeval x (S3_D 2 D.A1)+x 1^2*aeval x D.h3+x 1^2*x 2*aeval x (S3_D 2 D.h3)+x 1^4*aeval x (S3_D 2 D.h4)+x 1*aeval x (S3_D 2 D.f)+aeval x (S3_D 2 D.g)
   have he:2•vc.v (x 1)< vc.v hC:=by
    repeat' refine S3_bz vc ?_ ?_
    ·rw[vc.v_mul,S3_aA];exact U _ _ (S3_l (by rw[←J,A,A];exact S3_K.mpr (by push_cast;linarith):2•vc.v (x 1)< 4•vc.v (x 1)) (by rw[show (4:ℕ)•vc.v (x 1)=2•(2•vc.v (x 1)) by rw[←mul_nsmul]];exact F hx_lt 2)) (O _)
    ·rw[vc.v_mul];exact V _ _ hx_lt (S3_t (by simpa using za 2) (S3_t (S3_ar _ (T 2) (by omega:1<=zb-1)) hX))
    ·rw[vc.v_mul,vc.v_mul];exact U _ _ (V _ _ hx_lt (za 1)) (O _)
    ·rw[vc.v_mul,S3_aA];exact V _ _ le_rfl (S3_t (by rw[min_eq_left hyz];exact za 1) hh)
    ·rw[vc.v_mul,vc.v_mul,S3_aA];exact U _ _ (V _ _ le_rfl (za 2)) (O _)
    ·rw[vc.v_mul,S3_aA];exact U _ _ (by rw[←J,A,A];exact S3_K.mpr (by push_cast;linarith)) (O _)
    ·rw[vc.v_mul];exact S3_l (hR (zc-1) (by omega)) (S3_t h7 (S3_L (T 1)))
    ·exact S3_l (hR (n-1) (by omega)) h6
   have hpd2_val:vc.v (pd G x 2)=2•vc.v (x 1):=by
    have hV:pd G x 2=S3_A K L b*x 1^2+hC:=by rw[hI];dsimp only[hC];ring
    rw[hV,S3_bc vc (E ▸ he),E]
   have ho:pd G x 2≠0:=λhz=>by rw[hz,vc.v_zero] at hpd2_val;exact absurd hpd2_val.symm (ne_of_lt hY)
   rw[S3_bl vc.1 G x hG ho];apply S3_aV vc ho;rw[hpd2_val];have hv:2•vc.v (x 1)+1<=vc.v (x 0)+vc.v (x 1):=S3_B hx_lt (za 1);exact S3_bT (c:=(1:ℤ)) (by simpa[jPair] using S3_t hv (vc.v_jac (x 0) (x 1) (za 0) (za 1)))
 ·
  push Not at hyz;have h5:x 2≠0:=λhz=>by rw[hz,vc.v_zero] at hyz;exact not_lt_of_ge le_top hyz
  obtain ⟨e2,B⟩:=S3_T.mp (mt (vc.v_eq_top _).mp h5);have jh:(1:ℤ)<=e2:=S3_E.mp (by simpa[←B] using za 2)
  have hu:min (2•vc.v (x 0)) (2•vc.v (x 1)+vc.v (x 2))<=n•vc.v (x 2):=by
   by_contra hgt;push Not at hgt;have hl:n•vc.v (x 2)< 2•vc.v (x 0):=S3_l hgt (S3_ae _ _);have W:n•vc.v (x 2)< 2•vc.v (x 1)+vc.v (x 2):=S3_l hgt (S3_U _ _);have hx:aeval x D.g=x 2^n*S3_PA (x 2) w:=by rw[S3_cu x D.g (λm hm=>⟨(D.hg m hm).1,(D.hg m hm).2.1⟩),zd,S3_q,S3_z,Polynomial.aeval_X]
   have ja:vc.v (aeval x D.g)=n•vc.v (x 2):=by rw[hx,vc.v_mul,S3_aA,S3_bQ vc w (x 2) hw (za 2),S3_i]
   let hB:L:=x 0^2*(1+aeval x D.q)+x 0*(aeval x D.A0+x 1*aeval x D.A1)+S3_A K L b*x 2*x 1^2+x 1^2*(S3_A K L a*x 1+x 2*aeval x D.h3+x 1^2*aeval x D.h4)+x 1*aeval x D.f
   have he:n•vc.v (x 2)< vc.v hB:=by
    repeat' refine S3_bz vc ?_ ?_
    ·rw[vc.v_mul,S3_aA,hF,S3_i];exact hl
    ·rw[mul_add,←mul_assoc];refine S3_bz vc ?_ ?_
     ·rw[vc.v_mul];exact S3_l (S3_l (by rw[←B,A,A];exact S3_K.mpr (by push_cast;nlinarith):n•vc.v (x 2)< zb•vc.v (x 2)) (S3_L (T 0))) (S3_B le_rfl hj)
     ·rw[vc.v_mul,vc.v_mul]
      have hW:vc.v (x 2)<=vc.v (aeval x D.A1):=by rwa[min_eq_right hyz.le] at hi
      refine S3_l ?_ (S3_B le_rfl hW)
      cases h0:vc.v (x 0) with
      | top=>rw[←B,A];exact coe_lt_top _
      | coe e0=>cases h1':vc.v (x 1) with
       | top=>rw[←B,A];exact coe_lt_top _
       | coe e1=>rw[h0,←B,A,S3_V,←S3_o] at hl;rw[h1',←B,A,S3_V,←S3_o,←S3_o] at W;rw[←B,A,←S3_o];exact S3_K.mpr (by have :=S3_K.mp hl;have :=S3_K.mp W;nlinarith)
    ·rw[vc.v_mul,vc.v_mul,jc,S3_5,S3_aA,add_comm];exact W
    ·rw[vc.v_mul,S3_aA]
     have hP:vc.v (x 2)<=vc.v (S3_A K L a*x 1+x 2*aeval x D.h3+x 1^2*aeval x D.h4):=by
      refine S3_t (le_min (le_min ?_ ?_) ?_) (S3_t (min_le_min_right _ (vc.v_add_min _ _)) (vc.v_add_min _ _))
      ·rw[vc.v_mul];exact S3_t hyz.le (S3_L (S3_a5 vc a))
      ·rw[vc.v_mul];exact S3_R (S3_t (T 2) (by rwa[min_eq_right hyz.le] at hh))
      ·rw[vc.v_mul,S3_aA];exact S3_t hyz.le (S3_t (by rw[S3_V];exact S3_R (T 1)) (S3_R (O _)))
     exact S3_l W (S3_B le_rfl hP)
    ·rw[vc.v_mul];exact S3_l (S3_l (by rw[←B,A,A];exact S3_K.mpr (by push_cast;nlinarith):n•vc.v (x 2)< zc•vc.v (x 2)) (S3_L (T 1))) (S3_B le_rfl hT)
   have hL:aeval x G=aeval x D.g+hB:=by rw[S3_g (aeval x) D.hG];simp only[S3_r,S3_q,S3_z,S3_a,S3_aL,aeval_C,hB];ring
   have hv_tot:=S3_bc vc (ja ▸ he);rw[←hL,hG,vc.v_zero,ja] at hv_tot;have hQ:n•vc.v (x 2)< ⊤:=by rw[←B,A];exact coe_lt_top _
   exact absurd hv_tot.symm (ne_of_lt hQ)
  by_cases hx_lt:vc.v (x 0)< vc.v (x 1)+vc.v (x 2)
  ·
   have hM:vc.v (x 0)< n•vc.v (x 2):=by
    rcases min_le_iff.mp hu with hy|hD
    ·cases h0:vc.v (x 0) with
     | top=>rw[h0,S3_V] at hy;simp at hy;rw[←B,A] at hy;exact False.elim (coe_ne_top hy)
     | coe e0=>rw[h0,←B,A,A] at hy;rw[←B,A];have :=S3_E.mp hy;have jl:(1:ℤ)<=e0:=S3_E.mp (by simpa[←h0] using za 0);exact S3_K.mpr (by push_cast at this ⊢;linarith)
    ·cases h1':vc.v (x 1) with
     | top=>rw[h1',S3_V] at hD;simp at hD;rw[←B,A] at hD;exact False.elim (coe_ne_top hD)
     | coe e1=>
      have hS:vc.v (x 1)+vc.v (x 2)<=n•vc.v (x 2):=S3_t (S3_B (show vc.v (x 1)<=2•vc.v (x 1) by
        rw[S3_V];exact S3_R (T 1)) le_rfl) hD
      exact S3_l hx_lt hS
   apply hc hx_lt
   ·exact lt_trans hM (by rw[←B,A,A];exact S3_K.mpr (by nlinarith))
   ·rwa[min_eq_right hyz.le]
  ·
   push Not at hx_lt
   have I:2•vc.v (x 1)+vc.v (x 2)<=n•vc.v (x 2):=by
    rcases min_le_iff.mp hu with hy|hD
    ·refine S3_t ?_ hy
     have :2•vc.v (x 1)+vc.v (x 2)<=2•vc.v (x 1)+2•vc.v (x 2):=S3_B le_rfl (by rw[S3_V];exact S3_R (T 2));exact S3_t this (by rw[S3_V,S3_V,S3_V,←add_add_add_comm];exact S3_B hx_lt hx_lt)
    ·exact hD
   have hd:x 1≠0:=λhz=>by rw[hz,vc.v_zero,S3_V] at I;simp at I;rw[←B,A] at I;exact coe_ne_top I
   obtain ⟨e1,J⟩:=S3_T.mp (mt (vc.v_eq_top _).mp hd);have hU:(1:ℤ)<=e1:=S3_E.mp (by simpa[←J] using za 1);have jf:e2 < e1:=S3_K.mp (by rwa[←J,←B] at hyz);have jj:2*e1+e2<=(n:ℤ)*e2:=by rw[←J,←B,A,A,←S3_o] at I;exact S3_E.mp I
   have E:vc.v (2*S3_A K L b*x 2*x 1)=vc.v (x 1)+vc.v (x 2):=by rw[vc.v_mul,vc.v_mul,vc.v_mul,jd,jc,S3_5,S3_5,add_comm]
   have hO:vc.v (x 1)+vc.v (x 2)< ⊤:=by rw[←J,←B,←S3_o];exact coe_lt_top _
   have Y:∀{p q:S3_W},vc.v (x 1)+vc.v (x 2)< p->(0:S3_W)<=q->vc.v (x 1)+vc.v (x 2)< p+q:=λhp hq=>S3_l hp (S3_R hq);have hW:vc.v (x 2)<=vc.v (aeval x D.A1):=by rwa[min_eq_right hyz.le] at hi
   have jg:vc.v (x 2)<=vc.v (aeval x D.h3):=by rwa[min_eq_right hyz.le] at hh
   let hA:L:=x 0^2*aeval x (S3_D 1 D.q)+x 0*aeval x D.A1+x 0*x 1*aeval x (S3_D 1 D.A1)+3*S3_A K L a*x 1^2+2*x 2*x 1*aeval x D.h3+x 2*x 1^2*aeval x (S3_D 1 D.h3)+4*x 1^3*aeval x D.h4+x 1^4*aeval x (S3_D 1 D.h4)+aeval x D.f
   have je:vc.v (x 1)+vc.v (x 2)< vc.v hA:=by
    repeat' refine S3_bz vc ?_ ?_
    ·rw[vc.v_mul,S3_aA];refine Y (S3_l ?_ (F hx_lt 2)) (O _);rw[←J,←B,S3_V,←S3_o,←S3_o];exact S3_K.mpr (by omega)
    ·rw[vc.v_mul];refine S3_l ?_ (S3_B hx_lt hW);rw[←J,←B,←S3_o,←S3_o];exact S3_K.mpr (by omega)
    ·rw[vc.v_mul,vc.v_mul];refine Y (S3_l ?_ (S3_B hx_lt le_rfl)) (O _);rw[←J,←B,←S3_o,←S3_o];exact S3_K.mpr (by omega)
    ·rw[vc.v_mul,vc.v_mul,S3_aA];refine S3_l ?_ (S3_L (add_nonneg (by simpa[S3_an] using S3_a5 vc (3:K)) (S3_a5 vc a)));rw[←J,←B,S3_V,←S3_o,←S3_o];exact S3_K.mpr (by omega)
    ·rw[vc.v_mul,vc.v_mul,vc.v_mul,jd,S3_5];refine S3_l ?_ (S3_B le_rfl jg);rw[←J,←B,←S3_o,←S3_o];exact S3_K.mpr (by push_cast;linarith)
    ·rw[vc.v_mul,vc.v_mul,S3_aA];refine Y ?_ (O _);rw[←J,←B,S3_V,←S3_o,←S3_o,←S3_o];exact S3_K.mpr (by push_cast;linarith)
    ·rw[vc.v_mul,vc.v_mul,S3_aA];refine Y (S3_l ?_ (S3_L (by simpa[S3_an] using S3_a5 vc (4:K)))) (O _);rw[←J,←B,A,←S3_o];exact S3_K.mpr (by push_cast;linarith)
    ·rw[vc.v_mul,S3_aA];refine Y ?_ (O _);rw[←J,←B,A,←S3_o];exact S3_K.mpr (by push_cast;linarith)
    ·refine S3_l ?_ hT;rw[←J,←B,A,←S3_o];exact S3_K.mpr (by nlinarith)
   have hpd1_val:vc.v (pd G x 1)=vc.v (x 1)+vc.v (x 2):=by
    have hV:pd G x 1=2*S3_A K L b*x 2*x 1+hA:=by rw[hJ];dsimp only[hA];ring
    rw[hV,S3_bc vc (E ▸ je),E]
   have hs:pd G x 1≠0:=λhz=>by rw[hz,vc.v_zero] at hpd1_val;exact absurd hpd1_val.symm (ne_of_lt hO)
   rw[S3_bl vc.1 G x hG hs];apply S3_aV vc hs;rw[hpd1_val];have hv:vc.v (x 1)+vc.v (x 2)+1<=vc.v (x 2)+vc.v (x 0):=by rw[add_comm (vc.v (x 2)) (vc.v (x 0))];exact S3_B hx_lt (za 2)
   exact by simpa[jPair] using S3_t hv (vc.v_jac (x 2) (x 0) (za 2) (za 0))
lemma S3_bX {G:S3_P K} {b a:K} {za zb zc M:ℕ} (D:S3_a1 G b a za zb zc) (u:S3_Q K) (ze:u.coeff 0≠0) (zd:S3_aW u M∈ S3_aX G) (hr:M+1<=za) (hm:M+1<=zb): ∃k < M+2,(S3_ap D.g).coeff k≠0:=by
 by_contra hall;push Not at hall;have E:S3_ap G=S3_ap D.g:=by rw[S3_g S3_ap D.hG];simp[S3_ap]
 have U:S3_ap (S3_D 0 G)=S3_ap D.A0:=by
  rw[S3_g (S3_D 0) D.hG]
  have A:∀P:S3_P K,(∀m∈P.support,m 0=0)->S3_D 0 P=0:=by
   intro P Y;ext m;rw[S3_aH];have :coeff (m+S3_I) P=0:=by by_contra hc;have :=Y _ (S3_G hc);simp at this
   simp[this]
  simp[S3_ap,S3_aD,S3_as,A D.A0 (λm hm=>(D.hA0 m hm).1),A D.A1 D.hA1_x,A D.h3 D.hh3_x,A D.h4 D.hh4_x,A D.f (λm hm=>(D.hf m hm).1),A D.g (λm hm=>(D.hg m hm).1)]
 have T:S3_ap (S3_D 1 G)=S3_ap D.f:=by
  rw[S3_g (S3_D 1) D.hG]
  have O:∀P:S3_P K,(∀m∈P.support,m 1=0)->S3_D 1 P=0:=by
   intro P Y;ext m;rw[S3_aH];have :coeff (m+S3_J) P=0:=by by_contra hc;have :=Y _ (S3_G hc);simp at this
   simp[this]
  simp[S3_ap,S3_aD,S3_as,O D.A0 (λm hm=>(D.hA0 m hm).2.1),O D.f (λm hm=>(D.hf m hm).2.1),O D.g (λm hm=>(D.hg m hm).2.1)]
 have B:S3_PX^(M+2)∣ S3_ap D.g:=S3_ax.mpr hall;have J:S3_PX^(M+1)∣ S3_ap D.A0:=S3_ax.mpr λs hs=>by rw[S3_a7];by_contra hc;have :=(D.hA0 _ (S3_G hc)).2.2;simp at this;omega
 have I:S3_PX^(M+1)∣ S3_ap D.f:=S3_ax.mpr λs hs=>by rw[S3_a7];by_contra hc;have :=(D.hf _ (S3_G hc)).2.2;simp at this;omega
 have F:S3_PX^(M+1)∣ S3_ap (S3_D 2 G):=by rw[S3_b2,E];obtain ⟨q,W⟩:=B;rw[W,Polynomial.derivative_mul,Polynomial.derivative_X_pow];exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega:M+1<=M+2-1)) _) _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 have h:S3_PX^(M+1)∣
   S3_ap (S3_aW u M):=by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ zd
  ·rintro g (rfl|rfl|rfl|rfl)
   ·rw[E];exact dvd_trans (pow_dvd_pow _ (by omega)) B
   ·rw[U];exact J
   ·rw[T];exact I
   ·exact F
  ·simp
  ·intro a b _ _ ha hb;rw[S3_r];exact dvd_add ha hb
  ·intro a b _ hb;rw[S3_X,S3_q];exact dvd_mul_of_dvd_right hb _
 have V:S3_ap (S3_aW u M)=u*S3_PX^M:=by rw[S3_q,S3_z,←S3_aP];simp[S3_ap]
 rw[V] at h;obtain ⟨q,W⟩:=h;exact ze (Polynomial.X_dvd_iff.mp ⟨q,mul_right_cancel₀ (S3_ag M Polynomial.X_ne_zero) (by rw[W];ring)⟩)
lemma S3_cj (P:S3_P K): S3_b (0:Fin 3->S3_P K) P=C (eval 0 P):=by
 conv_lhs=>rw[P.as_sum,map_sum]
 rw[←S3_ai]
 have A:∀m:S3_m,S3_b (0:Fin 3->S3_P K) (S3_M m (coeff m P))=if m=0 then C (coeff 0 P) else 0:=by
  intro m;rw[S3_a2]
  by_cases hz:m=0
  ·subst hz;simp
  ·rw[S3_j hz]
   have ⟨k,hk⟩:∃k:Fin 3,m k≠0:=by by_contra h;push Not at h;exact hz (Finsupp.ext h)
   rw[prod_eq_zero (mem_univ k) (by simp[S3_9 hk]),S3_v]
 simp_rw[A]
 by_cases h0m:(0:S3_m)∈P.support
 ·rw[S3_w 0]
  ·simp
  ·intro x _ B;simp[B]
  ·intro h;exact absurd h0m h
 ·rw[S3_aS.mp h0m,S3_f]
  exact S3_aC λx B=>S3_j (λh=>h0m (by rwa[←h]))
lemma S3_bg (k d:ℕ) (P:S3_P K): coeff (S3_Z (k+d)) (X 2^k*P)=coeff (S3_Z d) P:=by
 conv_lhs=>rw[P.as_sum,Finset.mul_sum,S3_x]
 have A:∀m:S3_m,coeff (S3_Z (k+d)) (X 2^k*S3_M m (coeff m P))=if m=S3_Z d then coeff m P else 0:=by
  intro m;rw[S3_a4,S3_c]
  have hiff:m+S3_Z k=S3_Z (k+d)↔m=S3_Z d:=by
   constructor
   ·intro h;ext j;have :=S3_g (λf:S3_m=>f j) h
    fin_cases j<;>simp at this ⊢<;>omega
   ·intro h;subst h;ext j;fin_cases j<;>simp;omega
  by_cases hm:m=S3_Z d
  ·rw[S3_aR (hiff.mpr hm),S3_aR hm]
  ·rw[S3_j (λh=>hm (hiff.mp h)),S3_j hm]
 simp_rw[A]
 by_cases hm:S3_Z d∈P.support
 ·rw[S3_w (S3_Z d)]
  ·simp
  ·intro x _ B;simp[B]
  ·intro h;exact absurd hm h
 ·rw[S3_aS.mp hm]
  exact S3_aC λx B=>S3_j (λh=>hm (by rwa[←h]))
lemma S3_bJ (i:Fin 3) (hi:i≠2) (P:S3_P K) (hP:∀m∈P.support,m 0=0∧m 1=0) (U:S3_m) (V:S3_d U=2): coeff U (X i*P)= if U=S3_s i 1+S3_Z 1 then coeff (S3_Z 1) P else 0:=by
 conv_lhs=>rw[P.as_sum,Finset.mul_sum,S3_x]
 have B:∀m∈P.support,coeff U (X i*S3_M m (coeff m P))=if m=S3_Z 1∧U=S3_s i 1+S3_Z 1 then coeff m P else 0:=by
  intro m T;obtain ⟨O,J⟩:=hP m T;rw[show (X i:S3_P K)=X i^1 by simp,S3_a4,S3_c]
  by_cases heq:m+S3_s i 1=U
  ·have I:m 2=1:=by
    rw[←heq,S3_aa] at V;fin_cases i<;>simp[O,J] at V<;>omega
   have A:m=S3_Z 1:=by ext k;fin_cases k<;>simp[O,J,I]
   have E:U=S3_s i 1+S3_Z 1:=by rw[←heq,A,add_comm]
   rw[S3_aR heq,S3_aR ⟨A,E⟩]
  ·rw[S3_j heq,S3_j]
   rintro ⟨rfl,rfl⟩;exact heq (add_comm _ _)
 rw[S3_aB rfl B]
 by_cases hidx_eq:U=S3_s i 1+S3_Z 1
 ·rw[S3_aR hidx_eq]
  by_cases hmem:S3_Z 1∈P.support
  ·rw[S3_w (S3_Z 1)]
   ·simp[hidx_eq]
   ·intro x _ F;simp[F]
   ·intro h;exact absurd hmem h
  ·rw[S3_aS.mp hmem]
   exact S3_aC λx F=>S3_j (λh=>hmem (by rw[←h.1];exact F))
 ·rw[S3_j hidx_eq]
  exact S3_aC λx _=>S3_j (λh=>hidx_eq h.2)
lemma S3_cw (P:S3_P K) (I:S3_m) (J:I 2=0): coeff I (S3_b ![X 0,X 1,0] P)=coeff I P:=by
 conv_lhs=>rw[P.as_sum,map_sum,S3_x]
 have A:∀m:S3_m,coeff I (S3_b ![X 0,X 1,0] (S3_M m (coeff m P)))=if m=I then coeff m P else 0:=by
  intro m;rw[S3_a2,S3_p]
  by_cases h2m:m 2=0
  ·simp only[S3_au,S3_av,S3_aw,S3_aF,S3_aG,h2m,pow_zero,S3_7]
   have B:(C (coeff m P):S3_P K)*(X 0^m 0*X 1^m 1)=S3_M m (coeff m P):=by
    rw[monomial_eq];congr 1
    rw[show m.prod (λn e=>(X n:S3_P K)^e)=∏ k:Fin 3,(X k:S3_P K)^m k from by
     change ∏ k∈m.support,_=_;apply prod_subset (subset_univ _)
     intro k _ F;simp[S3_n.mp F]]
    rw[S3_p];simp[h2m]
   rw[B,S3_c]
  ·simp[h2m,show m≠I from λh=>h2m (h ▸ J)]
 simp_rw[A]
 by_cases hm:I∈P.support
 ·rw[S3_w I]
  ·simp
  ·intro x _ E;simp[E]
  ·intro h;exact absurd hm h
 ·rw[S3_aS.mp hm]
  exact S3_aC λx E=>S3_j (λh=>hm (by rwa[←h]))
lemma S3_bt (P:S3_P K) (p:Fin 3->K) (V:p 2=0) (hP:∀m∈P.support,m 0=0∧m 1=0∧1<=m 2): eval p (S3_D 2 P)=coeff (S3_Z 1) P:=by
 conv_lhs=>rw[P.as_sum,map_sum,map_sum]
 have B:∀m∈P.support,eval p (S3_D 2 (S3_M m (coeff m P)))=if m=S3_Z 1 then coeff (S3_Z 1) P else 0:=by
  intro m U;obtain ⟨T,O,md⟩:=hP m U;rw[pderiv_monomial,eval_monomial]
  by_cases h1m:m 2=1
  ·have A:m=S3_Z 1:=by ext k;fin_cases k<;>simp[T,O,h1m]
   rw[S3_aR A,A];simp
  ·rw[S3_j (λh=>h1m (by rw[h];simp))]
   have I:m 2-1≠0:=by omega
   let d:S3_m:=m - S3_Z 1;have F:(2:Fin 3)∈d.support:=by rw[Finsupp.mem_support_iff];simp only[d,S3_aK,single_eq_same];omega
   have E:(d.prod λk e=>p k^e)=0:=by
    change ∏ k∈d.support,p k^d k=0
    exact prod_eq_zero F (by
     simp only[d,S3_aK,single_eq_same,V,S3_9 I])
   change _*(d.prod λk e=>p k^e)=0;rw[E,S3_v]
 rw[S3_aB rfl B]
 by_cases hd:S3_Z 1∈P.support
 ·rw[S3_w (S3_Z 1)]
  ·simp
  ·intro x _ J;simp[J]
  ·intro h;exact absurd hd h
 ·rw[S3_aS.mp hd]
  exact S3_aC λx J=>S3_j (λh=>hd (by rwa[←h]))
lemma S3_cz (H q A0' A1 h3 h4 f' g':S3_P K) (b a c2 zh g4:K) (zd:H=X 0^2*(1+q)+X 0*(A0'+X 1*A1)+C b*X 2*X 1^2+ X 1^2*(C 0*X 1+X 2*(C a*X 1+h3)+X 1^2*(X 2^2*h4))+ X 1*f'+g') (hq0:eval 0 q=0) (hA10:eval 0 A1=0) (za:∀m∈A0'.support,m 0=0∧m 1=0∧1<=m 2) (zb:∀m∈f'.support,m 0=0∧m 1=0∧1<=m 2) (zc:∀m∈g'.support,m 0=0∧m 1=0∧2<=m 2) (zg:coeff (S3_Z 1) A0'=c2) (zf:coeff (S3_Z 1) f'=zh) (ze:coeff (S3_Z 2) g'=g4): S3_O H 0 2∧ S3_8 2 H= X 0^2+C c2*X 0*X 2+C zh*X 1*X 2+C g4*X 2^2:=by
 have I:=@S3_cc K _;have F:=@S3_bD K _;have T:=@S3_bR K _;have O:=@S3_cB K _;have V:=@S3_cd K _;have W:∀m∈A0'.support,1<=S3_d m:=λm J=>by have :=(za m J).2.2;rw[S3_aa];omega
 have hd:∀m∈f'.support,1<=S3_d m:=λm J=>by have :=(zb m J).2.2;rw[S3_aa];omega
 have ha:∀m∈g'.support,2<=S3_d m:=λm J=>by have :=(zc m J).2.2;rw[S3_aa];omega
 have Y:S3_O H 0 2:=by
  rw[S3_ao];intro m J;rw[zd] at J;refine I (I (I (I (I ?_ ?_) ?_) ?_) ?_) ?_ m J
  ·exact F (O 0) (λ_ _=>S3_y _)
  ·exact F (T 0) (I W (F (T 1) (λ_ _=>S3_y _)))
  ·intro m' hj
   have :=F (λm'' hm''=>by
    have :=S3_ah b 1 m'' (by simpa using hm'');rw[S3_aa];omega:
    ∀m''∈(C b*X 2:S3_P K).support,1<=S3_d m'') (O 1) m' hj
   omega
  ·exact F (O 1) (λ_ _=>S3_y _)
  ·exact F (T 1) hd
  ·exact ha
 refine ⟨Y,?_⟩;rw[S3_bW]
 have A:∀B:S3_m,S3_d B=2->coeff B H=(if B=S3_s 0 2 then 1 else 0)+(if B=S3_I+S3_Z 1 then c2 else 0)+(if B=S3_J+S3_Z 1 then zh else 0)+(if B=S3_Z 2 then g4 else 0):=by
  intro B U;rw[zd];have E:∀{P Q:S3_P K} {d1 d2:ℕ},3<=d1+d2->(∀m∈P.support,d1<=S3_d m)->(∀m∈Q.support,d2<=S3_d m)->coeff B (P*Q)=0:=λh3 hP hQ=>S3_b8 U h3 hP hQ;simp only[mul_add,S3_C,S3_7,S3_f,S3_4,S3_5]
  have h1:coeff B (X 0^2:S3_P K)=if B=S3_s 0 2 then 1 else 0:=by
   rw[show (X 0:S3_P K)^2=S3_M (S3_s 0 2) 1 by
    rw[X,S3_S,one_pow,S3_ac,S3_X,S3_7],S3_c]
   by_cases h:B=S3_s 0 2<;>simp[h,eq_comm]
  have hq:coeff B (X 0^2*q)=0:=E (d1:=2) (d2:=1) (by decide) (O 0) (V q hq0);have hi:coeff B (X 0*A0')=if B=S3_I+S3_Z 1 then c2 else 0:=by rw[S3_bJ 0 (by decide) A0' (λm J=>⟨(za m J).1,(za m J).2.1⟩) B U,zg]
  have hh:coeff B (X 0*(X 1*A1))=0:=E (d1:=1) (d2:=2) (by decide) (T 0) (F (T 1) (V A1 hA10))
  have hp:coeff B (C b*X 2*X 1^2)=0:=E (d1:=1) (d2:=2) (by decide) (λm J=>by
    have :=S3_ah b 1 m (by rwa[pow_one])
    rw[S3_aa];omega) (O 1)
  have ho:coeff B (X 1^2*(X 2*(C a*X 1)))=0:=E (d1:=2) (d2:=1) (by decide) (O 1) (λm J=>by
    have :=F (T 2) (λ_ _=>S3_y _) m J;omega)
  have hn:coeff B (X 1^2*(X 2*h3))=0:=E (d1:=2) (d2:=1) (by decide) (O 1) (λm J=>by
    have :=F (T 2) (λ_ _=>S3_y _) m J;omega)
  have he:coeff B (X 1^2*(X 1^2*(X 2^2*h4)))=0:=E (d1:=2) (d2:=2) (by decide) (O 1) (λm J=>by
    have :=F (O 1) (λ_ _=>S3_y _) m J;omega)
  have hl:coeff B (X 1*f')=if B=S3_J+S3_Z 1 then zh else 0:=by rw[S3_bJ 1 (by decide) f' (λm J=>⟨(zb m J).1,(zb m J).2.1⟩) B U,zf]
  have hk:coeff B g'=if B=S3_Z 2 then g4 else 0:=by
   by_cases h:B=S3_Z 2
   ·rw[S3_aR h,h,ze]
   ·rw[S3_j h];by_contra hc
    obtain ⟨m0,m1,_⟩:=zc B (S3_G hc);rw[S3_aa] at U;have hr:B 2=2:=by omega
    exact h (by ext k;fin_cases k<;>simp[m0,m1,hr])
  rw[h1,hq,hi,hh,hp,ho,hn,he,hl,hk];ring
 rw[A _ (by rw[S3_aa];simp),A _ (by rw[S3_aa];simp),A _ (by rw[S3_aa];simp),A _ (by rw[S3_aa];simp),A _ (by rw[S3_aa];simp),A _ (by rw[S3_aa];simp)];simp[S3_aO,S3_aM];ring
lemma S3_cl[IsAlgClosed K] (vc:ValCtx K L Res) (h2:(2:K)=0) (H:S3_P K) (c2 g4:K) (zc:c2≠0) (zd:(SingSet H).Finite) (zb:S3_O H 0 2) (ze:S3_8 2 H=X 0^2+C c2*X 0*X 2+C 0*X 1*X 2+C g4*X 2^2) (y:Fin 3->L) (za:∀k:Fin 3,(1:S3_W)<=vc.v (y k)) (zh:aeval y H=0) (zf:∃i,pd H y i≠0) (zg:∃k,jPair vc.1 y k≠0): vc.isInt (omega vc.1 H y):=by
 obtain ⟨F,hM⟩:=S3_b1 (1:K) c2 g4 S3_af;have hq:F^2+c2*F+g4=0:=by linear_combination hM
 let U:K:=c2+F;have hw:F≠U:=λh=>zc (by dsimp only[U] at h;linear_combination -h);have V:F - U≠0:=sub_ne_zero.mpr hw;let s:K:=(F - U)⁻¹;have hp:(F - U)*s=1:=mul_inv_cancel₀ V;let Φl:Fin 3->S3_P K:=![X 0+C (F*s)*(X 1 - X 0),X 2,C s*(X 1 - X 0)];let Ψl:Fin 3->S3_P K:=![X 0 - C F*X 2,X 0 - C U*X 2,X 1];have B:(C F*C s - C U*C s:S3_P K)=1:=by rw[←S3_q,←S3_q,←map_sub,←sub_mul,hp,S3_a]
 have hΨΦ:∀k:Fin 3,S3_b Φl (Ψl k)=X k:=by
  intro k;fin_cases k
  ·simp[Φl,Ψl];ring
  ·simp[Φl,Ψl]
   linear_combination (X 1 - X 0:S3_P K)*B
  ·simp[Φl,Ψl]
 have hΦΨ:∀k:Fin 3,S3_b Ψl (Φl k)=X k:=by
  intro k;fin_cases k
  ·simp[Φl,Ψl]
   linear_combination (C F*X 2:S3_P K)*B
  ·simp[Φl,Ψl]
  ·simp[Φl,Ψl]
   linear_combination (X 2:S3_P K)*B
 let Hl:=S3_b Φl H;let yl:Fin 3->L:=λk=>aeval y (Ψl k);have hyl_map:(λk=>aeval yl (Φl k))=y:=by ext k;have :=S3_g (aeval y) (hΦΨ k);simpa[S3_ak,yl] using this
 have hy:∀k:Fin 3,(1:S3_W)<=vc.v (yl k):=by
  intro k;fin_cases k
  ·show (1:S3_W)<=vc.v (aeval y (X 0 - C F*X 2))
   simp only[map_sub,S3_q,S3_aL,aeval_C];refine S3_t (le_min (za 0) ?_) (S3_bK vc _ _);rw[vc.v_mul];exact S3_t (za 2) (S3_L (S3_a5 vc F))
  ·show (1:S3_W)<=vc.v (aeval y (X 0 - C U*X 2))
   simp only[map_sub,S3_q,S3_aL,aeval_C];refine S3_t (le_min (za 0) ?_) (S3_bK vc _ _);rw[vc.v_mul];exact S3_t (za 2) (S3_L (S3_a5 vc U))
  ·show (1:S3_W)<=vc.v (aeval y (X 1))
   rw[S3_aL];exact za 1
 have hj:det3 (λi j=>aeval yl (S3_D j (Φl i)))=-S3_A K L s:=by simp[Φl,det3,S3_aD];ring
 have O:det3 (λi j=>aeval yl (S3_D j (Φl i)))≠0:=by rw[hj];exact neg_ne_zero.mpr (λh=>inv_ne_zero V ((map_eq_zero (S3_A K L)).mp h))
 obtain ⟨hz,hC,hA⟩:=S3_bf vc.1 Φl H yl (hyl_map.symm ▸ zh) (hyl_map.symm ▸ zf) (hyl_map.symm ▸ zg) O;have hk:(SingSet Hl).Finite:=S3_bB H Φl Ψl hΨΦ hΦΨ zd
 have Y:∀(i:Fin 3),∀E∈(X i:S3_P K).support,1<=S3_d E:=by
  intro i E A;have hc:=S3_F A;rw[X,S3_c] at hc;split_ifs at hc with hx
  ·subst hx;rw[S3_aa];fin_cases i<;>simp
  ·exact absurd rfl hc
 have W:∀(a':K),∀E∈(C a'*(X 1 - X 0):S3_P K).support,1<=S3_d E:=by
  intro a' E A;obtain ⟨_,_,v,hv,rfl⟩:=mem_add.mp (support_mul _ _ A);rcases mem_union.mp (support_sub (σ:=Fin 3) (R:=K) (X 1) (X 0) hv) with h|h
  ·have :=Y 1 v h;rw[S3_aa] at this ⊢;simp only[S3_aN];omega
  ·have :=Y 0 v h;rw[S3_aa] at this ⊢;simp only[S3_aN];omega
 have hi:∀k:Fin 3,∀E∈(Φl k).support,1<=S3_d E:=by
  intro k E A;fin_cases k
  ·have hO:E∈(X 0+C (F*s)*(X 1 - X 0):S3_P K).support:=A
   rcases mem_union.mp (S3_aq hO) with h|h
   ·exact Y 0 E h
   ·exact W (F*s) E h
  ·exact Y 2 E (by simpa[Φl] using A)
  ·exact W s E (by simpa[Φl] using A)
 have I:=@S3_cx K _
 have T:∀(Q:S3_P K) (d:ℕ),(∀m∈Q.support,d<=S3_d m)->∀m∈(S3_b Φl Q).support,d<=S3_d m:=λQ d hd m hm=>by
  have hc:=S3_F hm;conv_lhs at hc=>rw[Q.as_sum,map_sum,S3_x]
  obtain ⟨E,A,J⟩:=S3_e hc;rw[S3_a2,S3_p] at J;have hr:m∈(Φl 0^E 0*Φl 1^E 1*Φl 2^E 2).support:=by by_contra hn;apply J;rw[coeff_C_mul,S3_aS.mp hn,S3_v]
  obtain ⟨u,hu,v,hv,rfl⟩:=mem_add.mp (support_mul _ _ hr);obtain ⟨u1,hL,u2,hK,rfl⟩:=mem_add.mp (support_mul _ _ hu);have hU:(u1+u2+v) 0=u1 0+u2 0+v 0:=rfl;have hT:(u1+u2+v) 1=u1 1+u2 1+v 1:=rfl;have hS:(u1+u2+v) 2=u1 2+u2 2+v 2:=rfl;have hH:=I (hi 0) (E 0) u1 hL;have hF:=I (hi 1) (E 1) u2 hK;have hP:=I (hi 2) (E 2) v hv;have hN:=hd E A;rw[S3_aa] at hH hF hP hN ⊢;omega
 have ht:S3_O Hl 0 2:=(S3_ao Hl 2).mpr (T H 2 ((S3_ao H 2).mp zb))
 have hI:S3_8 2 Hl=X 0*X 1:=by
  have hE:=S3_b7 H zb;set H3:=∑ m∈H.support.filter (λm=>3<=S3_d m),S3_M m (coeff m H)
  have hl:∀m∈H3.support,3<=S3_d m:=λm hm=>by
   have hc:=S3_F hm;simp only[H3,S3_x,S3_c] at hc;obtain ⟨E,A,J⟩:=S3_e hc;split_ifs at J with hx
   ·subst hx;exact (mem_filter.mp A).2
   ·exact absurd rfl J
  have hs:Hl=X 0*X 1+S3_b Φl H3:=by
   show S3_b Φl H=_;rw[hE,ze,S3_r];congr 1
   have hD:(X 0:S3_P K)^2+C c2*X 0*X 2+C 0*X 1*X 2+C g4*X 2^2=(X 0 - C F*X 2)*(X 0 - C U*X 2):=by
    have ho:F+U=c2:=by dsimp only[U];linear_combination F*h2
    have hh:F*U=g4:=by dsimp only[U];linear_combination hq - g4*h2
    have hR:(2:S3_P K)=0:=by rw[←S3_an (C:K →+*S3_P K) 2,h2,S3_f]
    simp only[S3_f,S3_4,S3_i];rw[←ho,←hh,S3_r,S3_q];linear_combination (C F+C U)*X 0*X 2*hR
   rw[hD,S3_q];have h1:=hΨΦ 0;have hJ:=hΨΦ 1;simp only[Ψl,S3_au,S3_av] at h1 hJ;rw[h1,hJ]
  ext m;rw[S3_H]
  by_cases h2m:S3_d m=2
  ·rw[S3_aR h2m,hs,S3_C]
   have hQ:coeff m (S3_b Φl H3)=0:=by by_contra hc;have h:=T H3 3 hl m (S3_G hc);omega
   rw[hQ,S3_i]
  ·rw[S3_j h2m,eq_comm,show (X 0*X 1:S3_P K)=S3_M (S3_I+S3_J) 1 by
      rw[X,X,S3_N,S3_6],S3_c,S3_j]
   intro h;subst h;apply h2m;rw[S3_aa];simp
 have he:=an_binode_omega_isInt vc Hl hk ht hI yl hy (by rw[S3_ak,hyl_map,zh]) hz hC;have ha:vc.v (-S3_A K L s)=0:=by rw[vc.v_neg];exact vc.v_alg s (inv_ne_zero V)
 rw[hA,hj,hyl_map] at he
 rw[vc.isInt_iff,vc.v_mul,show vc.v (-S3_A K L s)⁻¹=0 by
  have hB:vc.v ((-S3_A K L s)⁻¹)+vc.v (-S3_A K L s)=0:=by rw[←vc.v_mul,inv_mul_cancel₀ (by rw[←hj];exact O),S3_bY]
  rwa[ha,S3_i] at hB,S3_5] at he
 exact (vc.isInt_iff _).mpr he
lemma S3_ce (P:S3_P K) (h0:eval 0 P=0): ∀m∈(S3_b (![X 1*X 0,X 1,X 1*X 2]:Fin 3->S3_P K) P).support,1<=m 1:=by
 intro m T;have O:=S3_F T
 conv_lhs at O=>rw[P.as_sum,map_sum,S3_x]
 obtain ⟨A,I,E⟩:=S3_e O;have F:A≠0:=λhz=>S3_F (hz ▸ I) (by rwa[S3_ai]);rw[S3_a2,S3_p] at E;simp only[S3_au,S3_av,S3_aw,S3_aF,S3_aG,mul_pow] at E;have hmon:(C (coeff A P):S3_P K)*(X 1^A 0*X 0^A 0*X 1^A 1*(X 1^A 2*X 2^A 2))=S3_M (S3_s 0 (A 0)+S3_s 1 (A 0+A 1+A 2)+S3_Z (A 2)) (coeff A P):=by rw[show (X 1:S3_P K)^A 0*X 0^A 0*X 1^A 1*(X 1^A 2*X 2^A 2)=X 0^A 0*X 1^(A 0+A 1+A 2)*X 2^A 2 by rw[pow_add,pow_add];ring];simp only[X,S3_S,one_pow,S3_N,S3_ac,S3_X,S3_7,S3_aj]
 have B:coeff m (S3_M (S3_s 0 (A 0)+S3_s 1 (A 0+A 1+A 2)+S3_Z (A 2)) (coeff A P))≠0:=by convert E using 1;exact S3_g (coeff m) hmon.symm
 rw[S3_c] at B;split_ifs at B with J
 ·subst J;simp;by_contra h;push Not at h;apply F;ext k;fin_cases k<;>simp<;>omega
 ·exact absurd rfl B
lemma S3_cq[IsAlgClosed K] (vc:ValCtx K L Res) (h2:(2:K)=0) (N:ℕ) (hN1:1<=N) (G:S3_P K) (b a:K) (D:S3_a1 G b a (N+1) (N+1) (2*(N+1))) (zc fr gr:S3_P K) (zb:D.A0=X 2^(N+1)*zc) (zg:D.f=X 2^(N+1)*fr) (zf:D.g=X 2^(2*(N+1))*gr) (zh:S3_O G 0 2) (x:Fin 3->L) (zd:∀k,(1:S3_W)<=vc.v (x k)) (hG:aeval x G=0) (zi:∃i,pd G x i≠0) (zj:∃k,jPair vc.1 x k≠0) (ze:min (vc.v (x 1)) (vc.v (x 2))<=vc.v (x 0)) (za:min (vc.v (x 1)) (vc.v (x 2))< ⊤) (h12:vc.v (x 1)< vc.v (x 2)): vc.isInt (omega vc.1 G x):=by
 have E:x 1≠0:=λhz=>by rw[min_eq_left h12.le,hz,vc.v_zero] at za;exact lt_irrefl _ za
 have hB:vc.v (x 1)<=vc.v (x 0):=by rwa[min_eq_left h12.le] at ze
 let H:=S3_bj G 1;have hT:transform G 0 1 H:=S3_bs G 1 zh;let y:Fin 3->L:=![x 0/x 1,x 1,x 2/x 1]
 have A:∀k,vc.isInt (y k):=by
  intro k;fin_cases k
  ·exact S3_aV vc E hB
  ·exact (vc.isInt_iff _).mpr (S3_t S3_h (zd 1))
  ·exact S3_aV vc E h12.le
 have W:(1:S3_W)<=vc.v (y 2):=by
  have hP:=S3_cn vc (a:=x 2) E;obtain ⟨e1,h9⟩:=S3_T.mp (mt (vc.v_eq_top _).mp E);change (1:S3_W)<=vc.v (x 2/x 1)
  cases hv:vc.v (x 2/x 1) with
  | top=>exact le_top
  | coe q=>rw[hv,←h9] at hP;rw[←h9,←hP] at h12;have :=S3_K.mp (by simpa[←WithTop.coe_add] using h12);exact S3_E.mpr (by omega)
 have hy_map:(λj=>S3_A K L ((0:Fin 3->K) j)+y 1*(if j=1 then 1 else y j))=x:=by ext j;fin_cases j<;>simp[y,mul_div_cancel₀ _ E]
 obtain ⟨hM,jc,jd,hw⟩:=S3_bA vc.1 G H 0 1 hT y E (hy_map.symm ▸ hG) (hy_map.symm ▸ zi) (hy_map.symm ▸ zj);let Φ1:Fin 3->S3_P K:=![X 1*X 0,X 1,X 1*X 2];obtain ⟨hI,hJ,hN,hD,_,hE,_,hF⟩:=S3_a8 1 D.A1;rw[D.hA10] at hF;have ho:=S3_bm hI hF (hE 0 (by decide) D.hA1_x).1 hD;obtain ⟨hp,hA,_,_,_⟩:=S3_bp 2 1 hI ho
 have hn:H=X 0^2*(1+S3_b Φ1 D.q)+X 0*(X 1^N*X 2^(N+1)*S3_b Φ1 zc+X 1*(S3_b Φ1 hJ+X 2*S3_b Φ1 hp))+C b*X 1*X 2+X 1*(C a+X 2*S3_b Φ1 D.h3+X 1*S3_b Φ1 D.h4)+X 1^N*X 2^(N+1)*S3_b Φ1 fr+X 1^(2*N)*X 2^(2*(N+1))*S3_b Φ1 gr:=by
  apply mul_left_cancel₀ (S3_ag 2 (X_ne_zero (1:Fin 3) (R:=K)));have jb:X 1^2*H=S3_b Φ1 G:=by rw[←hT];congr 1;ext j;fin_cases j<;>simp[Φ1]
  rw[jb,S3_g (S3_b Φ1) D.hG,zb,zg,zf,hN,show hI=X 2*hp by simpa using hA];simp only[S3_r,S3_q,S3_z,S3_a,S3_am,S3_al];have jg:Φ1 0=X 1*X 0:=rfl;have hZ:Φ1 1=X 1:=rfl;have jf:Φ1 2=X 1*X 2:=rfl;rw[jg,hZ,jf];have hW:(X 1:S3_P K)*X 0*(X 1*X 2)^(N+1)=X 1^2*(X 0*(X 1^N*X 2^(N+1))):=by rw[mul_pow,show N+1=1+N by omega,pow_add,pow_one];ring
  have h8:(X 1:S3_P K)*(X 1*X 2)^(N+1)=X 1^2*(X 1^N*X 2^(N+1)):=by rw[mul_pow,show N+1=1+N by omega,pow_add,pow_one];ring
  have h7:((X 1:S3_P K)*X 2)^(2*(N+1))=X 1^2*(X 1^(2*N)*X 2^(2*(N+1))):=by rw[mul_pow,show 2*(N+1)=2+2*N by omega,pow_add];ring
  rw[mul_add (X 1*X 0),show X 1*X 0*((X 1*X 2)^(N+1)*S3_b Φ1 zc)=(X 1*X 0*(X 1*X 2)^(N+1))*S3_b Φ1 zc by ring,hW,show X 1*((X 1*X 2)^(N+1)*S3_b Φ1 fr)=(X 1*(X 1*X 2)^(N+1))*S3_b Φ1 fr by ring,h8,show (X 1*X 2)^(2*(N+1))*S3_b Φ1 gr=((X 1*X 2)^(2*(N+1)))*S3_b Φ1 gr by rfl,h7];ring
 have hd:vc.resEval y A (X 1)=0:=S3_bd vc y A (zd 1);have Y:vc.resEval y A (X 2)=0:=S3_bd vc y A W
 have hh:vc.resEval y A (X 0)=0:=by
  have V:vc.resEval y A H=0:=(vc.resEval_eq_zero_iff y A H).mpr (by rw[hM,vc.v_zero];exact le_top);rw[hn] at V;have hK:vc.resEval y A (S3_b Φ1 D.q)=0:=by rw[vc.resEval_eq_zero_iff];exact S3_bu vc y (S3_b Φ1 D.q) 1 λm O=>by rw[S3_u];have h5:∀k:Fin 3,(0:S3_W)<=m k•vc.v (y k):=λk=>S3_Y ((vc.isInt_iff _).mp (A k)) _;exact S3_t (S3_t (by rw[one_nsmul];exact zd 1) (S3_ar _ ((vc.isInt_iff _).mp (A 1)) (S3_ce D.q D.hq0 m O))) (S3_t (S3_L (h5 0)) (S3_R (h5 2)))
  simp only[S3_r,S3_q,S3_z,S3_a,hd,Y,hK,S3_9 (by omega:N≠0),S3_9 (by omega:N+1≠0),S3_9 (by omega:2*N≠0),S3_9 (by omega:2*(N+1)≠0),S3_v,S3_4,S3_i,S3_7] at V;exact eq_zero_of_pow_eq_zero V
 have J:∀k:Fin 3,(1:S3_W)<=vc.v (y k):=by
  intro k;fin_cases k
  ·have :=(vc.resEval_eq_zero_iff y A (X 0)).mp hh;simpa[S3_aL] using this
  ·exact zd 1
  ·exact W
 by_cases ha:a≠0
 ·have jh:vc.resEval y A (S3_D 1 H)≠0:=by
   rw[hn];simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(0:Fin 3)≠1),S3_k (by decide:(2:Fin 3)≠1),pderiv_C,S3_at,S3_as,smul_zero,nsmul_eq_mul,S3_q,S3_z,S3_a,hh,hd,Y,S3_9 (by decide:2≠0),S3_9 (by omega:N≠0),S3_9 (by omega:N+1≠0),S3_9 (by omega:2*N≠0),S3_9 (by omega:2*N-1≠0),S3_9 (by omega:2*(N+1)≠0),S3_v,S3_4,S3_i,S3_5,S3_6,S3_7]
   exact λh=>ha ((map_eq_zero (S3_A K Res)).mp (by
    rw[show (C a:S3_P K)=S3_A K _ a from rfl,AlgHom.commutes] at h
    exact h))
  have ht:=S3_bn vc H y A hM jh;rwa[hw,hy_map] at ht
 ·push Not at ha
  let γ:K:=eval 0 (S3_b Φ1 hJ);let d:K:=eval 0 (S3_b Φ1 D.h4);let R3:S3_P K:=X 0^2*S3_b Φ1 D.q+X 0*X 1^N*X 2^(N+1)*S3_b Φ1 zc+X 0*X 1*(S3_b Φ1 hJ - C γ)+X 0*X 1*X 2*S3_b Φ1 hp+X 1*X 2*S3_b Φ1 D.h3+X 1^2*(S3_b Φ1 D.h4 - C d)+X 1^N*X 2^(N+1)*S3_b Φ1 fr+X 1^(2*N)*X 2^(2*(N+1))*S3_b Φ1 gr;have hy:H=(X 0^2+C γ*(X 0*X 1)+C b*(X 1*X 2)+C d*X 1^2)+R3:=by rw[hn,show (C a:S3_P K)=0 by rw[ha,S3_f]];simp only[S3_5,R3];ring
  have hV:∀m∈R3.support,3<=S3_d m:=by
   have T:=@S3_cc K _;have B:=@S3_bD K _;have hX:∀(i:Fin 3) (k:ℕ),∀m∈(X i^k:S3_P K).support,k<=S3_d m:=λi k=>S3_cx (S3_bR i) k;have hk:=@S3_bR K _;have I:=@S3_cd K _;have hΦ0:∀k:Fin 3,eval 0 (Φ1 k)=0:=λk=>by fin_cases k<;>simp[Φ1]
   refine T (T (T (T (T (T (T ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
   ·exact B (hX 0 2) (I _ (S3_a3 Φ1 D.q D.hq0 hΦ0))
   ·exact λm O=>S3_t (by omega:3<=(1+N)+(N+1)+0) (B (B (B (hk 0) (hX 1 N)) (hX 2 (N+1))) (λ_ _=>S3_y _) m O)
   ·exact λm O=>B (B (hk 0) (hk 1)) (I _ (by simp[γ])) m O
   ·exact λm O=>B (B (B (hk 0) (hk 1)) (hk 2)) (λ_ _=>S3_y _) m O
   ·exact λm O=>B (B (hk 1) (hk 2)) (I _ (S3_a3 Φ1 D.h3 D.hh30 hΦ0)) m O
   ·exact λm O=>B (hX 1 2) (I _ (by simp[d])) m O
   ·exact λm O=>S3_t (by omega:3<=N+(N+1)+0) (B (B (hX 1 N) (hX 2 (N+1))) (λ_ _=>S3_y _) m O)
   ·exact λm O=>S3_t (by omega:3<=2*N+2*(N+1)+0) (B (B (hX 1 (2*N)) (hX 2 (2*(N+1)))) (λ_ _=>S3_y _) m O)
  let σ:Fin 3->S3_P K:=![X 0,X 2,X 1];let Hs:=S3_b σ H;let ys:Fin 3->L:=![y 0,y 2,y 1];have hσ_map:(λk=>aeval ys (σ k))=y:=by ext k;fin_cases k<;>simp[σ,ys]
  have hQ:det3 (λi j=>aeval ys (S3_D j (σ i)))=-1:=by simp[σ,det3,S3_aD]
  obtain ⟨h0,h6,hO⟩:=S3_bf vc.1 σ H ys (hσ_map.symm ▸ hM) (hσ_map.symm ▸ jc) (hσ_map.symm ▸ jd) (by rw[hQ];exact neg_ne_zero.mpr S3_af);have hu:(X 0^2+C γ*X 0*X 2+C b*X 1*X 2+C d*X 2^2: S3_P K)=S3_M (S3_s 0 2) 1+S3_M (S3_I+S3_Z 1) γ+S3_M (S3_J+S3_Z 1) b+S3_M (S3_Z 2) d:=by simp only[X,S3_S,one_pow,S3_N,S3_aj,S3_ac,S3_X,S3_7]
  have hσ_deg:(∀m∈Hs.support,2<=S3_d m)∧(∀m:S3_m,S3_d m=2->coeff m Hs=coeff m (X 0^2+C γ*X 0*X 2+C b*X 1*X 2+C d*X 2^2)):=by
   have hx:Hs=(X 0^2+C γ*X 0*X 2+C b*X 1*X 2+C d*X 2^2)+S3_b σ R3:=by show S3_b σ H=_;rw[hy,S3_r];congr 1;simp[σ];ring
   have hl:∀m∈(S3_b σ R3).support,3<=S3_d m:=by
    intro m O;have hc:=S3_F O
    conv_lhs at hc=>rw[R3.as_sum,map_sum,S3_x]
    obtain ⟨U,hS,hj⟩:=S3_e hc;rw[S3_a2,S3_p] at hj;simp only[σ,S3_au,S3_av,S3_aw,S3_aF,S3_aG] at hj;have hmon:(C (coeff U R3):S3_P K)*(X 0^U 0*X 2^U 1*X 1^U 2)=S3_M (S3_s 0 (U 0)+S3_s 1 (U 2)+S3_Z (U 1)) (coeff U R3):=by rw[show (X 0:S3_P K)^U 0*X 2^U 1*X 1^U 2=X 0^U 0*X 1^U 2*X 2^U 1 by ring];simp only[X,S3_S,one_pow,S3_N,S3_ac,S3_X,S3_7,S3_aj]
    have hC:coeff m (S3_M (S3_s 0 (U 0)+S3_s 1 (U 2)+S3_Z (U 1)) (coeff U R3))≠0:=by convert hj using 1;exact S3_g (coeff m) hmon.symm
    rw[S3_c] at hC;split_ifs at hC with hU
    ·subst hU;have :=hV U hS;rw[S3_aa] at this ⊢;simp;omega
    ·exact absurd rfl hC
   have hL:∀m∈(X 0^2+C γ*X 0*X 2+C b*X 1*X 2+C d*X 2^2: S3_P K).support,2<=S3_d m:=by
    intro m O
    have F:∀(c:K) (idx:S3_m),S3_d idx=2->∀U∈(S3_M idx c).support,S3_d U=2:=λc idx hi U hS=>by
     have hc:=S3_F hS;rw[S3_c] at hc;split_ifs at hc with hU
     ·subst hU;exact hi
     ·exact absurd rfl hc
    rw[hu] at O;rcases mem_union.mp (S3_aq O) with je|h4
    ·rcases mem_union.mp (S3_aq je) with h12|h3
     ·rcases mem_union.mp (S3_aq h12) with h1|ji
      ·exact (F _ _ (by rw[S3_aa];simp) m h1).ge
      ·exact (F _ _ (by rw[S3_aa];simp) m ji).ge
     ·exact (F _ _ (by rw[S3_aa];simp) m h3).ge
    ·exact (F _ _ (by rw[S3_aa];simp) m h4).ge
   constructor
   ·intro m O
    rw[hx] at O;rcases mem_union.mp (S3_aq O) with hq|hr
    ·exact hL m hq
    ·exact S3_t (by decide:2<=3) (hl m hr)
   ·intro m hH
    rw[hx,S3_C];have :coeff m (S3_b σ R3)=0:=by by_contra hc;have :=hl m (S3_G hc);omega
    rw[this,S3_i]
  have hR:S3_O Hs 0 2:=(S3_ao Hs 2).mpr hσ_deg.1
  have ja:S3_8 2 Hs=X 0^2+C γ*X 0*X 2+C b*X 1*X 2+C d*X 2^2:=by
   ext m;rw[S3_H]
   by_cases hH:S3_d m=2
   ·rw[S3_aR hH];exact hσ_deg.2 m hH
   ·rw[S3_j hH];symm
    rw[hu];simp only[S3_C,S3_c];have hj:∀s:S3_m,S3_d s=2->s≠m:=λs hs he=>hH (he ▸ hs);simp[hj (S3_s 0 2) (by rw[S3_aa];simp),hj (S3_I+S3_Z 1) (by rw[S3_aa];simp),hj (S3_J+S3_Z 1) (by rw[S3_aa];simp),hj (S3_Z 2) (by rw[S3_aa];simp)]
  have hY:∀k,(1:S3_W)<=vc.v (ys k):=by
   intro k;fin_cases k
   ·exact J 0
   ·exact J 2
   ·exact J 1
  have ht:=a1_conic_omega_isInt vc Hs γ b d D.hb hR ja ys hY (by rw[S3_ak,hσ_map,hM]) h0 h6;rw[hQ,inv_neg,inv_one,neg_one_mul,hσ_map] at hO;rw[hO,vc.isInt_iff,vc.v_neg,←vc.isInt_iff,hw,hy_map] at ht;exact ht
lemma S3_cf[IsAlgClosed K] (vc:ValCtx K L Res) (h2:(2:K)=0) (N:ℕ) (hN1:1<=N) (H q zl A1 h3 h4 f' g':S3_P K) (Φ2:Fin 3->S3_P K) (hΦ2:Φ2=![X 2*X 0,X 2*X 1,X 2]) (b a d2 Y0:K) (hb:b≠0) (zq:Y0≠0) (ze:H=X 0^2*(1+S3_b Φ2 q)+ X 0*(zl+X 1*S3_b Φ2 A1)+ C b*X 2*X 1^2+ X 1^2*(C 0*X 1+X 2*(C a*X 1+S3_b Φ2 h3)+ X 1^2*(X 2^2*S3_b Φ2 h4))+ X 1*f'+g') (hq0:eval 0 q=0) (hA10:eval 0 A1=0) (hh30:eval 0 h3=0) (zf:∃A0r,zl=X 2^N*A0r) (zh:∃fr,f'=X 2^N*fr) (zg:∃gr,g'=X 2^(2*N)*gr) (zb:∀m∈f'.support,m 0=0∧m 1=0∧N<=m 2) (zd:∀m∈g'.support,m 0=0∧m 1=0∧2*N<=m 2) (hd2:d2=coeff (S3_Z 1) f') (zp:a*Y0^3+b*Y0^2+d2*Y0=0) (p:Fin 3->K) (hp:p∈SingSet H) (zk:p 0=0) (zi:p 2=0) (zj:p 1=Y0) (y:Fin 3->L) (za:∀k,vc.isInt (y k)) (zo:aeval y H=0) (zm:∃i,pd H y i≠0) (zn:∃k,jPair vc.1 y k≠0) (zc:∀k:Fin 3,vc.resEval y za (X k)=S3_A K Res (p k)): vc.isInt (omega vc.1 H y):=by
 obtain ⟨A0r,U⟩:=zf;obtain ⟨fr,hd⟩:=zh;obtain ⟨gr,ha⟩:=zg;let Φt:Fin 3->S3_P K:=![X 0,X 1+C Y0,X 2];let B:=S3_b Φt H;let W:Fin 3->L:=![y 0,y 1 - S3_A K L Y0,y 2];have hΦt_map:(λk=>aeval W (Φt k))=y:=by ext k;fin_cases k<;>simp[Φt,W]
 have hj:det3 (λa b=>aeval W (S3_D b (Φt a)))=1:=by simp[Φt,det3,S3_aD]
 obtain ⟨hD,hE,hi⟩:=S3_bf vc.1 Φt H W (hΦt_map.symm ▸ zo) (hΦt_map.symm ▸ zm) (hΦt_map.symm ▸ zn) (by rw[hj];exact S3_af)
 have hA:∀k:Fin 3,(1:S3_W)<=vc.v (W k):=by
  intro k;have h0:vc.resEval y za (X k - C (p k))=0:=by rw[map_sub,zc k,show (C (p k):S3_P K)=S3_A K _ (p k) from rfl,AlgHom.commutes,sub_self]
  have hv:=(vc.resEval_eq_zero_iff y za (X k - C (p k))).mp h0;fin_cases k
  ·simpa[W,zk,map_sub,S3_aL,aeval_C] using hv
  ·simpa[W,zj,map_sub,S3_aL,aeval_C] using hv
  ·simpa[W,zi,map_sub,S3_aL,aeval_C] using hv
 have hk:S3_O B 0 2:=by
  rw[S3_ao];intro m T;by_contra hlt;push Not at hlt;have hc:=S3_F T;rw[S3_aa] at hlt
  have E:∀i:Fin 3,eval 0 (S3_D i B)=0:=by
   intro i;have :=S3_bH Φt H 0 i;have hN:(λk=>eval 0 (Φt k))=p:=by ext k;fin_cases k<;>simp[Φt,zk,zi,zj]
   rw[hN] at this;simpa[hp.2] using this
  have hJ:eval 0 B=0:=by
   rw[S3_bb,show (λk=>eval 0 (Φt k))=p by
    ext k;fin_cases k<;>simp[Φt,zk,zi,zj]]
   exact hp.1
  have :m=0∨m=S3_I∨m=S3_J∨m=S3_Z 1:=by
   have hR:m 0<=1:=by omega
   have hQ:m 1<=1:=by omega
   have hO:m 2<=1:=by omega
   interval_cases h0:m 0<;>interval_cases h1:m 1<;>interval_cases h2':m 2<;>try omega
   ·left;ext k;fin_cases k<;>simp[h0,h1,h2']
   ·right;right;right;ext k;fin_cases k<;>simp[h0,h1,h2']
   ·right;right;left;ext k;fin_cases k<;>simp[h0,h1,h2']
   ·right;left;ext k;fin_cases k<;>simp[h0,h1,h2']
  rcases this with rfl|rfl|rfl|rfl
  ·exact hc (by rwa[S3_ai])
  ·exact hc (by have hh:=E 0;rw[←S3_ai,S3_aH] at hh;simpa using hh)
  ·exact hc (by have hh:=E 1;rw[←S3_ai,S3_aH] at hh;simpa using hh)
  ·exact hc (by have hh:=E 2;rw[←S3_ai,S3_aH] at hh;simpa using hh)
 let Φz0:Fin 3->S3_P K:=![X 0,X 1,0]
 have he:S3_b Φz0 B=X 0^2:=by
  show S3_b Φz0 (S3_b Φt H)=X 0^2;rw[ze,S3_r,S3_r,S3_r,S3_r,S3_r];have hΦtz:(λk=>S3_b Φz0 (Φt k))=![X 0,X 1+C Y0,0]:=by ext k;fin_cases k<;>simp[Φt,Φz0]
  have hC:S3_b Φz0 (S3_b Φt (S3_b Φ2 q))=0:=by
   rw[bind₁_bind₁,hΦtz,bind₁_bind₁,show (λk=>S3_b ![X 0,X 1+C Y0,0] (Φ2 k))=(0:Fin 3->S3_P K) by
      ext k;fin_cases k<;>simp[hΦ2]]
   exact (S3_cj q).trans (by rw[hq0,S3_f])
  have hw:S3_b Φz0 (S3_b Φt (S3_b Φ2 A1))=0:=by
   rw[bind₁_bind₁,hΦtz,bind₁_bind₁,show (λk=>S3_b ![X 0,X 1+C Y0,0] (Φ2 k))=(0:Fin 3->S3_P K) by
      ext k;fin_cases k<;>simp[hΦ2]]
   exact (S3_cj A1).trans (by rw[hA10,S3_f])
  have hx:S3_b Φz0 (S3_b Φt zl)=0:=by rw[U];simp[Φt,Φz0,S3_9 (by omega:N≠0)]
  have hH:S3_b Φz0 (S3_b Φt f')=0:=by rw[hd];simp[Φt,Φz0,S3_9 (by omega:N≠0)]
  have hF:S3_b Φz0 (S3_b Φt g')=0:=by rw[ha];simp[Φt,Φz0,S3_9 (by omega:2*N≠0)]
  simp only[S3_r,S3_q,S3_z,S3_a,S3_am,S3_al];rw[hC,hw,hx,hH,hF];simp[Φt,Φz0]
 have F:∀m:S3_m,m 2=0->coeff m B=if m=S3_s 0 2 then 1 else 0:=λm T=>by
  have :=S3_g (coeff m) he;rw[S3_cw B m T] at this
  rw[this,show (X 0:S3_P K)^2=S3_M (S3_s 0 2) 1 by
   rw[X,S3_S,one_pow,S3_ac,S3_X,S3_7],S3_c]
  by_cases h:m=S3_s 0 2<;>simp[h,eq_comm]
 have hs:coeff (S3_s 0 2) B=1:=by simpa using F (S3_s 0 2) (by simp)
 have ht:coeff (S3_I+S3_J) B=0:=by rw[F _ (by simp),S3_j (λh=>by have :=S3_g (λf=>f 1) h;simp at this)]
 have hu:coeff (S3_s 1 2) B=0:=by rw[F _ (by simp),S3_j (λh=>by have :=S3_g (λf=>f 1) h;simp at this)]
 let A:K:=coeff (S3_J+S3_Z 1) B
 have J:A=a*Y0^2+d2:=by
  have hM:A=eval 0 (S3_D 1 (S3_D 2 B)):=by rw[←S3_ai,S3_aH,S3_aH];simp[A,add_comm]
  have Y:S3_D 2 B=S3_b Φt (S3_D 2 H):=by change S3_D 2 (S3_b Φt H)=_;rw[S3_bh,S3_u];simp[Φt]
  have O:S3_D 1 (S3_D 2 B)=S3_b Φt (S3_D 1 (S3_D 2 H)):=by rw[Y,S3_bh,S3_u];simp[Φt]
  rw[hM,O,S3_bb,show (λk=>eval 0 (Φt k))=![0,Y0,0] by ext k;fin_cases k<;>simp[Φt]]
  have hy:eval (![0,Y0,0]:Fin 3->K) (S3_D 1 (S3_D 2 H))=3*a*Y0^2+2*b*Y0+d2:=by
   rw[ze];have hn:eval (![0,Y0,0]:Fin 3->K) (S3_b Φ2 h3)=0:=by rw[S3_bb,show (λk=>eval ![0,Y0,0] (Φ2 k))=0 by ext k;fin_cases k<;>simp[hΦ2]];exact hh30
   have hl:eval (![0,Y0,0]:Fin 3->K) (S3_D 1 (S3_b Φ2 h3))=0:=by rw[S3_bh,S3_u];simp[hΦ2]
   have V:∀P:S3_P K,(∀m∈P.support,m 1=0)->S3_D 1 (S3_D 2 P)=0:=λP hP=>S3_ay 1 (S3_D 2 P) λm T=>by have :=S3_F T;rw[S3_aH] at this;have h:=hP _ (S3_G (left_ne_zero_of_mul this));simpa using h
   have hq:=V f' (λm T=>(zb m T).2.1);have ho:=V g' (λm T=>(zd m T).2.1);have hr:eval (![0,Y0,0]:Fin 3->K) (S3_D 2 f')=d2:=(S3_bt f' ![0,Y0,0] rfl (λm T=>let ⟨m0,m1,md⟩:=zb m T;⟨m0,m1,by omega⟩)).trans hd2.symm;simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(0:Fin 3)≠2),S3_k (by decide:(1:Fin 3)≠2),S3_k (by decide:(0:Fin 3)≠1),S3_k (by decide:(2:Fin 3)≠1),pderiv_C,S3_at,S3_as,smul_zero,nsmul_eq_mul,S3_X,hq,ho,S3_f,S3_v,S3_4,S3_i,S3_5];simp only[S3_r,S3_q,S3_z,S3_an,Nat.cast_ofNat,eval_X,eval_C,S3_au,S3_av,S3_aw,S3_aF,S3_aG,hn,hl,hr,S3_9 (by decide:2≠0),S3_v,S3_4,S3_i,S3_5,S3_7,S3_6];ring
  rw[hy];have h3:(3:K)=1:=by linear_combination h2
  rw[h3,h2];ring
 have I:A≠0:=by
  intro hz;rw[J] at hz;have hL:a*Y0^3+b*Y0^2+d2*Y0=0:=by exact zp
  have hK:b*Y0^2=0:=by linear_combination hL - Y0*hz
  exact mul_ne_zero hb (S3_ag 2 zq) hK
 have hI:S3_8 2 B=X 0^2+C (coeff (S3_I+S3_Z 1) B)*X 0*X 2+C A*X 1*X 2+C (coeff (S3_Z 2) B)*X 2^2:=by rw[S3_bW,hs,ht,hu];simp only[S3_a,S3_f,S3_6,S3_4,S3_i,A,mul_assoc]
 have hB:=a1_conic_omega_isInt vc B _ A _ I hk hI W hA (by rw[S3_ak,hΦt_map,zo]) hD hE;rw[hj,inv_one,S3_6,hΦt_map] at hi;rwa[hi] at hB
lemma S3_bN[IsAlgClosed K] (vc:ValCtx K L Res) (h2:(2:K)=0): ∀(N:ℕ),2<=N-> ∀(G:S3_P K) (b a:K) (D:S3_a1 G b a N N (2*N)),(SingSet G).Finite-> (coeff (S3_Z N) D.A0≠0∨coeff (S3_Z N) D.f≠0)-> ∀(x:Fin 3->L),(∀k,(1:S3_W)<=vc.v (x k))-> aeval x G=0->(∃i,pd G x i≠0)->(∃k,jPair vc.1 x k≠0)-> vc.isInt (omega vc.1 G x):=by
 intro N
 induction N with
 | zero=>intro h;omega
 | succ N ih=>
  intro hN G b a D jC hne x hn hG jy ji;have jG:1<=N:=by omega
  have jF:2<=N+1:=hN;obtain ⟨Y,W,hK,jK,_⟩:=S3_bp 2 (N+1) D.A0 (λm J=>(D.hA0 m J).2.2);obtain ⟨fr,hd,h6,jP,_⟩:=S3_bp 2 (N+1) D.f (λm J=>(D.hf m J).2.2);obtain ⟨gr,ht,hZ,jO,_⟩:=S3_bp 2 (2*(N+1)) D.g (λm J=>(D.hg m J).2.2);have hC:=hK 0 (by decide) (λm J=>(D.hA0 m J).1);have hB:=hK 1 (by decide) (λm J=>(D.hA0 m J).2.1);have hH:=h6 0 (by decide) (λm J=>(D.hf m J).1);have hF:=h6 1 (by decide) (λm J=>(D.hf m J).2.1);have hE:=hZ 0 (by decide) (λm J=>(D.hg m J).1);have hD:=hZ 1 (by decide) (λm J=>(D.hg m J).2.1)
  have je:S3_O G 0 2:=by
   rw[S3_ao];intro m J;rw[D.hG] at J;have B:=@S3_bD K _;have E:=@S3_cc K _;have hu:=@S3_bR K _;have hM:=@S3_cd K _;have hj:=@S3_cB K _;refine E (E (E (E (E ?_ ?_) ?_) ?_) ?_) ?_ m J
   ·exact λF O=>by have :=B (hj 0) (λ_ _=>S3_y _:∀F∈(1+D.q).support,0<=S3_d F) F O;omega
   ·exact B (hu 0) (E (λF O=>by rw[S3_aa];have :=(D.hA0 F O).2.2;omega: ∀F∈D.A0.support,1<=S3_d F) (λF O=>by
      have :=B (hu 1) (hM D.A1 D.hA10) F O;omega))
   ·exact λF O=>by
     have :=B (λm'' hm''=>by
      have :=S3_ah b 1 m'' (by simpa using hm'');rw[S3_aa];omega:
      ∀m''∈(C b*X 2:S3_P K).support,1<=S3_d m'') (hj 1) F O
     omega
   ·exact λF O=>by have :=B (hj 1) (λ_ _=>S3_y _:∀F∈(C a*X 1+X 2*D.h3+X 1^2*D.h4).support,0<=S3_d F) F O;omega
   ·exact λF O=>by have :=B (hu 1) (λm'' hm''=>by rw[S3_aa];have :=(D.hf m'' hm'').2.2;omega: ∀m''∈D.f.support,1<=S3_d m'') F O;omega
   ·exact λF O=>by rw[S3_aa];have :=(D.hg F O).2.2;omega
  have hs:min (vc.v (x 1)) (vc.v (x 2))<=vc.v (x 0):=by
   by_contra hlt;push Not at hlt;have h01:vc.v (x 0)< vc.v (x 1):=S3_l hlt (S3_ae _ _);have h02:vc.v (x 0)< vc.v (x 2):=S3_l hlt (S3_U _ _);have h7:x 0≠0:=λhz=>by rw[hz,vc.v_zero] at h01;exact not_lt_of_ge le_top h01
   obtain ⟨e0,jq⟩:=S3_T.mp (mt (vc.v_eq_top _).mp h7);have jE:(1:ℤ)<=e0:=S3_E.mp (by simpa[←jq] using hn 0);have h8:∀k:Fin 3,vc.v (x 0)<=vc.v (x k):=by intro k;fin_cases k;exact le_rfl;exact h01.le;exact h02.le
   have hi:∀k,(0:S3_W)<=vc.v (x k):=λk=>S3_t S3_h (hn k);have jJ:2•vc.v (x 0)< ⊤:=by rw[←jq,S3_V,←S3_o];exact coe_lt_top _
   have hh:2•vc.v (x 0)< 3•vc.v (x 0):=by rw[←jq,show (2:ℕ)•(e0:S3_W)=((e0+e0:ℤ):S3_W) by rw[S3_V,S3_o],show (3:ℕ)•(e0:S3_W)=((e0+e0+e0:ℤ):S3_W) by simp[S3_ad,←WithTop.coe_add,add_assoc]];exact S3_K.mpr (by omega)
   have A:=@S3_cg;let tail:L:=x 0^2*aeval x D.q+x 0*(aeval x D.A0+x 1*aeval x D.A1)+S3_A K L b*x 2*x 1^2+x 1^2*(S3_A K L a*x 1+x 2*aeval x D.h3+x 1^2*aeval x D.h4)+x 1*aeval x D.f+aeval x D.g
   have hL:2•vc.v (x 0)< vc.v tail:=by
    repeat' refine S3_bz vc ?_ ?_
    ·rw[vc.v_mul,S3_aA];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=2•vc.v (x 0)+vc.v (x 0) by simp[S3_ad]];exact S3_B le_rfl (S3_bu vc x D.q (vc.v (x 0)) λm J=>S3_t (by simpa using S3_ar _ (hi 0) (show 1<=S3_d m by rw[S3_aa];by_contra h;push Not at h;exact S3_F ((by ext k;fin_cases k<;>simp<;>omega:m=0)▸ J) (by rw[S3_ai];exact D.hq0))) (S3_b0 vc x _ h8 m)))
    ·rw[mul_add,←mul_assoc];refine S3_bz vc ?_ ?_
     ·rw[vc.v_mul];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=vc.v (x 0)+2•vc.v (x 0) by simp[S3_ad,add_comm]];exact S3_B le_rfl (S3_t (S3_t (S3_ar _ (hi 0) jF) (A h02.le (N+1))) (S3_bk vc x hn D.A0 (N+1) D.hA0)))
     ·rw[vc.v_mul,vc.v_mul];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=vc.v (x 0)+vc.v (x 0)+vc.v (x 0) by simp[S3_ad,add_assoc]];exact S3_B (S3_B le_rfl h01.le) (S3_t (le_min h01.le h02.le) (S3_bw vc x hn D.A1 D.hA10 D.hA1_x)))
    ·rw[vc.v_mul,vc.v_mul,vc.v_alg b D.hb,S3_5,S3_aA];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=vc.v (x 0)+2•vc.v (x 0) by simp[S3_ad,add_comm]];exact S3_B h02.le (A h01.le 2))
    ·rw[vc.v_mul,S3_aA];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=2•vc.v (x 0)+vc.v (x 0) by simp[S3_ad]];exact S3_B (A h01.le 2) (S3_t (le_min (le_min (by rw[vc.v_mul];exact S3_t h01.le (S3_L (S3_a5 vc a))) (by rw[vc.v_mul];exact S3_t h02.le (S3_R (S3_t (hi 0) (S3_t (le_min h01.le h02.le) (S3_bw vc x hn D.h3 D.hh30 D.hh3_x)))))) (by rw[vc.v_mul,S3_aA];exact S3_t h01.le (S3_t (by rw[S3_V];exact S3_R (hi 1)) (S3_R ((vc.isInt_iff _).mp (S3_bP vc x (λk=>(vc.isInt_iff _).mpr (hi k)) D.h4)))))) (S3_t (min_le_min_right _ (vc.v_add_min _ _)) (vc.v_add_min _ _))))
    ·rw[vc.v_mul];exact S3_l hh (by rw[show (3:ℕ)•vc.v (x 0)=vc.v (x 0)+2•vc.v (x 0) by simp[S3_ad,add_comm]];exact S3_B h01.le (S3_t (S3_t (S3_ar _ (hi 0) jF) (A h02.le (N+1))) (S3_bk vc x hn D.f (N+1) D.hf)))
    ·exact S3_l hh (S3_t (S3_t (S3_ar _ (hi 0) (by omega:3<=2*(N+1))) (A h02.le (2*(N+1)))) (S3_bk vc x hn D.g (2*(N+1)) D.hg))
   have js:aeval x G=x 0^2+tail:=by rw[S3_g (aeval x) D.hG];simp only[S3_r,S3_q,S3_z,S3_a,S3_aL,aeval_C,tail];ring
   have hv_tot:=S3_bc vc (a:=x 0^2) (b:=tail) (by rw[S3_aA];exact hL);rw[←js,hG,vc.v_zero,S3_aA] at hv_tot;exact absurd hv_tot.symm (ne_of_lt jJ)
  have I:min (vc.v (x 1)) (vc.v (x 2))< ⊤:=by by_contra htop;push Not at htop;have h0:x 0=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop hs));have h1:x 1=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop (S3_ae _ _)));have jS:x 2=0:=(vc.v_eq_top _).mp (top_unique (S3_t htop (S3_U _ _)));obtain ⟨k,hk⟩:=ji;apply hk;fin_cases k<;>simp[jPair,jac,h0,h1,jS,S3_bI]
  by_cases h12:vc.v (x 1)< vc.v (x 2)
  ·exact S3_cq vc h2 N jG G b a D Y fr gr W hd ht je x hn hG jy ji hs I h12
  ·
   push Not at h12;have ha:x 2≠0:=λhz=>by rw[min_eq_right h12,hz,vc.v_zero] at I;exact lt_irrefl _ I
   have hS:vc.v (x 2)<=vc.v (x 0):=by rwa[min_eq_right h12] at hs
   let H:=S3_bj G 2;have hT:transform G 0 2 H:=S3_bs G 2 je;let y:Fin 3->L:=![x 0/x 2,x 1/x 2,x 2]
   have T:∀k,vc.isInt (y k):=by
    intro k;fin_cases k
    ·exact S3_aV vc ha hS
    ·exact S3_aV vc ha h12
    ·exact (vc.isInt_iff _).mpr (S3_t S3_h (hn 2))
   have hy_map:(λj=>S3_A K L ((0:Fin 3->K) j)+y 2*(if j=2 then 1 else y j))=x:=by ext j;fin_cases j<;>simp[y,mul_div_cancel₀ _ ha]
   obtain ⟨hO,hI,hJ,V⟩:=S3_bA vc.1 G H 0 2 hT y ha (hy_map.symm ▸ hG) (hy_map.symm ▸ jy) (hy_map.symm ▸ ji);let Φ2:Fin 3->S3_P K:=![X 2*X 0,X 2*X 1,X 2];let ho:=X 2^N*Y;let f':=X 2^N*fr;let g':=X 2^(2*N)*gr;have jm:∀P:S3_P K,(∀m∈P.support,m 0=0)->(∀m∈P.support,m 1=0)->S3_b Φ2 P=P:=λP hx hy=>S3_br Φ2 P (λk=>by fin_cases k;exact S3_aU hx;exact S3_aU hy;exact S3_aT rfl);have hQ:=jm Y hC hB;have h5:=jm fr hH hF;have hY:=jm gr hE hD
   have hΦ2_x0:∀P:S3_P K,(∀m∈P.support,m 0=0)->∀m∈(S3_b Φ2 P).support,m 0=0:=λP hP m J=>by
    have hc:=S3_F J;conv_lhs at hc=>rw[P.as_sum,map_sum,S3_x]
    obtain ⟨F,O,jh⟩:=S3_e hc;rw[S3_a2,S3_p] at jh;simp only[Φ2,S3_au,S3_av,S3_aw,S3_aF,S3_aG,hP F O,pow_zero,S3_6,mul_pow] at jh
    have hmon:(C (coeff F P):S3_P K)*(X 2^F 1*X 1^F 1*X 2^F 2)=S3_M (S3_s 1 (F 1)+S3_Z (F 1+F 2)) (coeff F P):=by
     simp only[X,S3_S,one_pow,S3_N,S3_ac,S3_X,S3_7,S3_aj];have jA:S3_Z (F 1)+S3_s (1:Fin 3) (F 1)+S3_Z (F 2)=S3_s (1:Fin 3) (F 1)+S3_Z (F 1+F 2):=by apply Finsupp.ext;intro k;fin_cases k<;>simp
     rw[jA]
    have hX:coeff m (S3_M (S3_s 1 (F 1)+S3_Z (F 1+F 2)) (coeff F P))≠0:=by convert jh using 1;exact S3_g (coeff m) hmon.symm
    rw[S3_c] at hX;split_ifs at hX with jp
    ·subst jp;simp
    ·exact absurd rfl hX
   have hl:H=X 0^2*(1+S3_b Φ2 D.q)+X 0*(ho+X 1*S3_b Φ2 D.A1)+C b*X 2*X 1^2+X 1^2*(C 0*X 1+X 2*(C a*X 1+S3_b Φ2 D.h3)+X 1^2*(X 2^2*S3_b Φ2 D.h4))+X 1*f'+g':=by
    apply mul_left_cancel₀ (S3_ag 2 (X_ne_zero (2:Fin 3) (R:=K)));have jH:X 2^2*H=S3_b Φ2 G:=by rw[←hT];congr 1;ext j;fin_cases j<;>simp[Φ2]
    rw[jH,S3_g (S3_b Φ2) D.hG,W,hd,ht];simp only[S3_r,S3_q,S3_z,S3_a,S3_am,S3_al,hQ,h5,hY,ho,f',g',S3_f,S3_4,S3_5];have jM:Φ2 0=X 2*X 0:=rfl;have jv:Φ2 1=X 2*X 1:=rfl;have jL:Φ2 2=X 2:=rfl;rw[jM,jv,jL];have jT:(X 2:S3_P K)^(N+1)=X 2*X 2^N:=by rw[pow_succ,mul_comm]
    have jR:(X 2:S3_P K)^(2*(N+1))=X 2^2*X 2^(2*N):=by rw[show 2*(N+1)=2+2*N by omega,pow_add]
    rw[jT,jR];ring
   let D':S3_a1 H b 0 N N (2*N):={
    q:=S3_b Φ2 D.q,A0:=ho,A1:=S3_b Φ2 D.A1
    h3:=C a*X 1+S3_b Φ2 D.h3,h4:=X 2^2*S3_b Φ2 D.h4
    f:=f',g:=g',hb:=D.hb,hG:=hl
    hq0:=S3_a3 Φ2 D.q D.hq0 (λk=>by fin_cases k<;>simp[Φ2])
    hA10:=S3_a3 Φ2 D.A1 D.hA10 (λk=>by fin_cases k<;>simp[Φ2])
    hh30:=by show eval 0 (C a*X 1+S3_b Φ2 D.h3)=0;have jk:=S3_a3 Φ2 D.h3 D.hh30 (λk=>by fin_cases k<;>simp[Φ2]);simp only[S3_r,S3_q,eval_C,eval_X,Pi.zero_apply,jk,S3_v,S3_i]
    hA0:=S3_bE N Y hC hB
    hf:=S3_bE N fr hH hF
    hg:=S3_bE (2*N) gr hE hD
    hA1_x:=hΦ2_x0 D.A1 D.hA1_x
    hh3_x:=S3_aY (λm J=>by
     have hc:=S3_F J
     rw[show C a*(X 1:S3_P K)=S3_M (S3_J) a by
      rw[X,S3_aj,S3_7],S3_c] at hc
     split_ifs at hc with jp
     ·subst jp;simp
     ·exact absurd rfl hc) (hΦ2_x0 D.h3 D.hh3_x)
    hh4_x:=S3_aQ (λm J=>(S3_ah (1:K) 2 m (by simpa using J)).1) (hΦ2_x0 D.h4 D.hh4_x)
   }
   let d2:K:=coeff (S3_Z 1) f';let P:S3_Q K:=S3_PC a*S3_PX^3+S3_PC b*S3_PX^2+S3_PC d2*S3_PX
   have jr:P≠0:=by
    intro hz;have h2c:P.coeff 2=b:=by simp[P]
    exact D.hb (h2c.symm.trans (by simp[hz]))
   have hq:∀p:Fin 3->K,p∈SingSet H->p 2=0->p 0=0∧Polynomial.eval (p 1) P=0:=by
    intro p hp hp2
    have hp0:p 0=0:=by
     have jo:=hp.1;rw[hl] at jo;have ju:eval p ho=0:=by simp[ho,hp2,S3_9 (by omega:N≠0)]
     have jD:eval p f'=0:=by simp[f',hp2,S3_9 (by omega:N≠0)]
     have jB:eval p g'=0:=by simp[g',hp2,S3_9 (by omega:2*N≠0)]
     have jx:eval p (S3_b Φ2 D.q)=0:=by rw[S3_bb,show (λk=>eval p (Φ2 k))=0 by ext k;fin_cases k<;>simp[Φ2,hp2]];exact D.hq0
     have jt:eval p (S3_b Φ2 D.A1)=0:=by rw[S3_bb,show (λk=>eval p (Φ2 k))=0 by ext k;fin_cases k<;>simp[Φ2,hp2]];exact D.hA10
     simp only[S3_r,S3_q,S3_z,S3_a,eval_X,eval_C,hp2,ju,jD,jB,jx,jt,S3_v,S3_4,S3_i,S3_7,S3_9 (by decide:2≠0)] at jo;exact eq_zero_of_pow_eq_zero jo
    refine ⟨hp0,?_⟩;have hU:=hp.2 2;rw[hl] at hU;have jj:eval p (S3_b Φ2 D.h3)=0:=by rw[S3_bb,show (λk=>eval p (Φ2 k))=0 by ext k;fin_cases k<;>simp[Φ2,hp2]];exact D.hh30
    have jn:eval p (S3_D 2 f')=d2:=S3_bt f' p hp2 (λm J=>let ⟨m0,m1,md⟩:=D'.hf m J;⟨m0,m1,by omega⟩);have jl:eval p (S3_D 2 g')=0:=by rw[S3_bt g' p hp2 (λm J=>let ⟨m0,m1,md⟩:=D'.hg m J;⟨m0,m1,by omega⟩)];by_contra hc;have :=(D'.hg _ (S3_G hc)).2.2;simp at this;omega
    simp only[S3_r,S3_ab,pderiv_X_self,S3_k (by decide:(0:Fin 3)≠2),S3_k (by decide:(1:Fin 3)≠2),pderiv_C,S3_at,S3_as,smul_zero,nsmul_eq_mul,S3_X,S3_q,S3_z,S3_f,S3_an,Nat.cast_ofNat,S3_a,eval_X,eval_C,hp0,hp2,jj,jn,jl,S3_9 (by decide:2≠0),S3_v,S3_4,S3_i,S3_5,S3_7,S3_6] at hU;simp only[P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X];linear_combination hU
   have jI:(SingSet H ∩{p:Fin 3->K|p 2=0}).Finite:=by
    have jw:SingSet H ∩{p:Fin 3->K|p 2=0}⊆ (λy0:K=>![0,y0,0])'' (P.roots.toFinset:Set K):=by
     rintro p ⟨hp,hp2⟩;obtain ⟨hp0,jg⟩:=hq p hp hp2;refine ⟨p 1,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots jr).mpr jg),?_⟩;ext k;fin_cases k
     ·exact hp0.symm
     ·rfl
     ·exact hp2.symm
    exact ((P.roots.toFinset.finite_toSet).image _).subset jw
   have hv:(SingSet H).Finite:=S3_b6 G H 0 2 hT jC jI;rcases S3_bU vc H hv y T hO (hn 2) with ⟨i,jN⟩|⟨p,hp,hp2,hw⟩
   ·have U:=S3_bn vc H y T hO jN
    rwa[V,hy_map] at U
   ·obtain ⟨hp0,jg⟩:=hq p hp hp2
    have jU:p=![0,p 1,0]:=by ext k;fin_cases k<;>simp[hp0,hp2]
    let Y0:K:=p 1
    by_cases hY0:Y0≠0
    ·have jQ:a*Y0^3+b*Y0^2+d2*Y0=0:=by simpa[P,Y0] using jg
     have U:=S3_cf vc h2 N jG H D.q ho D.A1 D.h3 D.h4 f' g' Φ2 rfl
      b a d2 Y0 D.hb hY0 hl D.hq0 D.hA10 D.hh30 ⟨Y,rfl⟩ ⟨fr,rfl⟩ ⟨gr,rfl⟩
      D'.hf D'.hg rfl jQ p hp hp0 hp2 rfl y T hO hI hJ hw
     rwa[V,hy_map] at U
    ·
     push Not at hY0;have hV:p=0:=by ext k;fin_cases k<;>simp[hp0,hp2,Y0,hY0]
     have he:∀k:Fin 3,(1:S3_W)<=vc.v (y k):=by
      intro k;have h0:vc.resEval y T (X k)=0:=by rw[hw k,hV];simp
      simpa[S3_aL] using (vc.resEval_eq_zero_iff y T (X k)).mp h0
     by_cases hN_eq:N=1
     ·
      subst hN_eq;let c2:K:=coeff (S3_Z 2) D.A0;let hR:K:=coeff (S3_Z 2) D.f;let g4:K:=coeff (S3_Z 4) D.g
      have jc:coeff (S3_Z 1) ho=c2:=by
       simp only[c2,ho,W,pow_one]
       rw[show coeff (S3_Z 1) (X 2*Y)=coeff (S3_Z 0) Y by
          simpa using S3_bg 1 0 Y,show coeff (S3_Z 2) (X 2^2*Y)=coeff (S3_Z 0) Y by
          simpa using S3_bg 2 0 Y]
      have ja:coeff (S3_Z 1) f'=hR:=by
       simp only[hR,f',hd,pow_one]
       rw[show coeff (S3_Z 1) (X 2*fr)=coeff (S3_Z 0) fr by
          simpa using S3_bg 1 0 fr,show coeff (S3_Z 2) (X 2^2*fr)=coeff (S3_Z 0) fr by
          simpa using S3_bg 2 0 fr]
      have h9:coeff (S3_Z 2) g'=g4:=by simp only[g4,g',ht];exact (S3_bg 2 0 gr).trans (S3_bg 4 0 gr).symm
      obtain ⟨hW,jf⟩:=S3_cz H (S3_b Φ2 D.q) ho (S3_b Φ2 D.A1) (S3_b Φ2 D.h3) (S3_b Φ2 D.h4) f' g' b a c2 hR g4 hl D'.hq0 D'.hA10 (λm J=>D'.hA0 m J) (λm J=>D'.hf m J) (λm J=>D'.hg m J)
       jc ja h9
      by_cases hd2_ne:hR≠0
      ·have U:=a1_conic_omega_isInt vc H c2 hR g4 hd2_ne hW jf y he hO hI hJ
       rwa[V,hy_map] at U
      ·push Not at hd2_ne
       have jb:c2≠0:=hne.resolve_right (by simpa[hR] using hd2_ne);have U:=S3_cl vc h2 H c2 g4 jb hv hW (by rwa[hd2_ne] at jf) y he hO hI hJ;rwa[V,hy_map] at U
     ·
      have jd:2<=N:=by omega
      have jz:coeff (S3_Z N) D'.A0≠0∨coeff (S3_Z N) D'.f≠0:=by
       have hr:∀(P Pr:S3_P K),P=X 2^(N+1)*Pr->coeff (S3_Z N) (X 2^N*Pr)=coeff (S3_Z (N+1)) P:=λP Pr hP=>by rw[hP,show S3_Z N=0+S3_Z N by simp,show S3_Z (N+1)=0+S3_Z (N+1) by simp,S3_ba,S3_ba]
       rcases hne with hA|hf
       ·left;simpa[D',ho,hr D.A0 Y W] using hA
       ·right;simpa[D',f',hr D.f fr hd] using hf
      have U:=ih jd H b 0 D' hv jz y he hO hI hJ;rwa[V,hy_map] at U
theorem dn_omega_isInt:DnProp:=by
 intro K L Res _ _ _ _ _ _ vc G b a q A0 A1 h3 h4 f g hb hy hG hq0 hA10 hh30 hA0 hf hg hX hU hT x hO hW hQ hS;let D0:S3_a1 G b a 3 4 6:=⟨q,A0,A1,h3,h4,f,g,hb,hG,hq0,hA10,hh30,hA0,hf,hg,hX,hU,hT⟩;obtain ⟨M,u,hM,hP,hx⟩:=S3_bC G hy
 by_cases h2:(2:K)≠0
 ·
  have hB:∀k:ℕ,∃(A:S3_P K) (E:Fin 3->L) (Dk:S3_a1 A b a (3+k) (4+k) 6),(S3_aW u M∈ S3_aX A)∧(∀j,(1:S3_W)<=vc.v (E j))∧aeval E A=0∧(∃i,pd A E i≠0)∧(∃j,jPair vc.1 E j≠0)∧omega vc.1 A E=omega vc.1 G x:=by
   intro k
   induction k with
   | zero=>exact ⟨G,x,D0,hx,hO,hW,hQ,hS,rfl⟩
   | succ k ih=>
    obtain ⟨A,E,Dk,B,F,Y,T,J,I⟩:=ih;let t:=3+k;let α:K:=-(coeff (S3_Z t) Dk.A0)/2;let Φx:Fin 3->S3_P K:=![X 0+C α*X 2^t,X 1,X 2];obtain ⟨D1,_,_,hL,_⟩:=S3_ch Dk α t (by omega)
    have hJ:=S3_be D1.A0 t (λm hm=>let ⟨a0,a1,a2⟩:=D1.hA0 m hm;⟨a0,a1,by omega⟩)
     (by have hc:=hL t le_rfl;rw[S3_aR rfl] at hc;rw[hc];simp only[α];field_simp[h2];ring)
    let D1':S3_a1 (S3_b Φx A) b a (t+1) (t+1) 6:={
     q:=D1.q,A0:=D1.A0,A1:=D1.A1,h3:=D1.h3,h4:=D1.h4,f:=D1.f,g:=D1.g
     hb:=D1.hb,hG:=D1.hG,hq0:=D1.hq0,hA10:=D1.hA10,hh30:=D1.hh30
     hA0:=hJ
     hf:=λm hm=>let ⟨a0,a1,a2⟩:=D1.hf m hm;⟨a0,a1,by omega⟩
     hg:=λm hm=>let ⟨a0,a1,a2⟩:=D1.hg m hm;⟨a0,a1,by omega⟩
     hA1_x:=D1.hA1_x,hh3_x:=D1.hh3_x,hh4_x:=D1.hh4_x
    }
    obtain ⟨V,hd,hh,hn,hr,hom1⟩:=S3_bF vc A α t M (by omega) u false B E F Y T J;let y1:Fin 3->L:=![E 0 - S3_A K L α*E 2^t,E 1,E 2];let β:K:=-(coeff (S3_Z (t+1)) D1'.f)/(2*b);let Φy:Fin 3->S3_P K:=![X 0,X 1+C β*X 2^t,X 2];obtain ⟨D2,hV,_⟩:=S3_ci D1' β t (by omega)
    have hH:=S3_be D2.f (t+1) (λm hm=>let ⟨a0,a1,a2⟩:=D2.hf m hm;⟨a0,a1,by omega⟩)
     (by have hc:=hV (t+1) le_rfl;rw[S3_aR rfl] at hc;rw[hc];simp only[β];field_simp[h2,hb];ring)
    let hN:S3_a1 (S3_b Φy (S3_b Φx A)) b a (3+(k+1)) (4+(k+1)) 6:={
     q:=D2.q,A0:=D2.A0,A1:=D2.A1,h3:=D2.h3,h4:=D2.h4,f:=D2.f,g:=D2.g
     hb:=D2.hb,hG:=D2.hG,hq0:=D2.hq0,hA10:=D2.hA10,hh30:=D2.hh30
     hA0:=λm hm=>let ⟨a0,a1,a2⟩:=D2.hA0 m hm;⟨a0,a1,by omega⟩
     hf:=λm hm=>let ⟨a0,a1,a2⟩:=hH m hm;⟨a0,a1,by omega⟩
     hg:=λm hm=>let ⟨a0,a1,a2⟩:=D2.hg m hm;⟨a0,a1,by omega⟩
     hA1_x:=D2.hA1_x,hh3_x:=D2.hh3_x,hh4_x:=D2.hh4_x
    }
    obtain ⟨U,ha,he,hl,hq,hom2⟩:=S3_bF vc (S3_b Φx A) β t M (by omega) u true V y1 hd hh hn hr;exact ⟨S3_b Φy (S3_b Φx A),_,hN,U,ha,he,hl,hq,hom2.trans (hom1.trans I)⟩
  obtain ⟨A,E,Dk,B,F,Y,_,J,I⟩:=hB M;have O:∃k < M+2,(S3_ap Dk.g).coeff k≠0:=S3_bX Dk u hP B (by omega) (by omega);let n:=Nat.find O;have W:(S3_ap Dk.g).coeff n≠0:=(Nat.find_spec O).2;have ho:n < M+2:=(Nat.find_spec O).1;have ht:6<=n:=by by_contra hlt;push Not at hlt;rw[S3_a7] at W;have :=(Dk.hg _ (S3_G W)).2.2;simp at this;omega
  have hv:S3_PX^n ∣ S3_ap Dk.g:=S3_ax.mpr λs hs=>by by_contra hne;exact Nat.find_min O hs ⟨lt_trans hs ho,hne⟩
  obtain ⟨w,hj⟩:=hv
  have h0:w.coeff 0≠0:=by
   have :=S3_g (λp:S3_Q K=>p.coeff n) hj;have h8:(S3_PX^n*w).coeff n=w.coeff 0:=by simpa using Polynomial.coeff_X_pow_mul w n 0
   rw[h8] at this;rwa[←this]
  let Dn:S3_a1 A b a (3+M) (4+M) n:={
   q:=Dk.q,A0:=Dk.A0,A1:=Dk.A1,h3:=Dk.h3,h4:=Dk.h4,f:=Dk.f,g:=Dk.g
   hb:=Dk.hb,hG:=Dk.hG,hq0:=Dk.hq0,hA10:=Dk.hA10,hh30:=Dk.hh30
   hA0:=Dk.hA0,hf:=Dk.hf
   hg:=λm hm=>by
    obtain ⟨m0,m1,_⟩:=Dk.hg m hm;refine ⟨m0,m1,?_⟩;by_contra hlt;push Not at hlt;have hc:=S3_F hm;have hR:m=S3_Z (m 2):=by ext j;fin_cases j<;>simp[m0,m1]
    rw[hR,←S3_a7] at hc;exact Nat.find_min O hlt ⟨lt_trans hlt ho,hc⟩
   hA1_x:=Dk.hA1_x,hh3_x:=Dk.hh3_x,hh4_x:=Dk.hh4_x
  }
  rw[←I]
  exact S3_ck vc h2 A b a n (3+M) (4+M) w Dn ht (by omega) (by omega)
   h0 hj E F Y J
 ·
  push Not at h2
  have hA:∀(hi k:ℕ),3<=k->M+1 - k<=hi->∀(A:S3_P K) (E:Fin 3->L) (Dk:S3_a1 A b a k k (2*k)),(SingSet A).Finite->(S3_aW u M∈ S3_aX A)->(∀j,(1:S3_W)<=vc.v (E j))->aeval E A=0->(∃i,pd A E i≠0)->(∃j,jPair vc.1 E j≠0)->omega vc.1 A E=omega vc.1 G x->vc.isInt (omega vc.1 G x):=by
   intro hi
   have hp:∀{k:ℕ} {A:S3_P K} (Dk:S3_a1 A b a k k (2*k)),coeff (S3_Z k) Dk.A0=0->coeff (S3_Z k) Dk.f=0->S3_a1 A b a (k+1) (k+1) (2*k):=λ{k A} Dk h1 h2'=>
    {q:=Dk.q,A0:=Dk.A0,A1:=Dk.A1,h3:=Dk.h3,h4:=Dk.h4,f:=Dk.f,g:=Dk.g
     hb:=Dk.hb,hG:=Dk.hG,hq0:=Dk.hq0,hA10:=Dk.hA10,hh30:=Dk.hh30
     hA0:=S3_be Dk.A0 k Dk.hA0 h1
     hf:=S3_be Dk.f k Dk.hf h2'
     hg:=Dk.hg,hA1_x:=Dk.hA1_x,hh3_x:=Dk.hh3_x,hh4_x:=Dk.hh4_x}
   induction hi with
   | zero=>
    intro k hk h6 A E Dk hu B F Y T J I;have h7:M+1<=k:=by omega
    by_cases hne:coeff (S3_Z k) Dk.A0≠0∨coeff (S3_Z k) Dk.f≠0
    ·rw[←I];exact S3_bN vc h2 k (by omega) A b a Dk hu hne E F Y T J
    ·push Not at hne;let Dk':=hp Dk hne.1 hne.2
     obtain ⟨s,h5,hz⟩:=S3_bX Dk' u hP B (by omega) (by omega);have :=(Dk'.hg _ (S3_G (by rwa[S3_a7] at hz))).2.2;simp at this;omega
   | succ hi ih=>
    intro k hk h6 A E Dk hu B F Y T J I
    by_cases hne:coeff (S3_Z k) Dk.A0≠0∨coeff (S3_Z k) Dk.f≠0
    ·rw[←I];exact S3_bN vc h2 k (by omega) A b a Dk hu hne E F Y T J
    ·push Not at hne
     let Dk':=hp Dk hne.1 hne.2;let hZ:K:=coeff (S3_Z (2*k)) Dk'.g;obtain ⟨α,hα⟩:=S3_b1 (1:K) 0 hZ S3_af;have hα2:α^2+hZ=0:=by linear_combination hα
     let Φx:Fin 3->S3_P K:=![X 0+C α*X 2^k,X 1,X 2];let Ψx:Fin 3->S3_P K:=![X 0 - C α*X 2^k,X 1,X 2];obtain ⟨D1,_,hw,_,hD⟩:=S3_ch Dk' α k hk
     have hK:=S3_be D1.g (2*k) (λm hm=>let ⟨a0,a1,a2⟩:=D1.hg m hm;⟨a0,a1,by omega⟩)
      (by have hc:=hD (2*k) le_rfl;rw[S3_aR rfl,S3_aR (by omega:k < k+1),S3_i] at hc;rw[hc];linear_combination hα2)
     let D1':S3_a1 (S3_b Φx A) b a (k+1) (k+1) (2*k+1):={
      q:=D1.q,A0:=D1.A0,A1:=D1.A1,h3:=D1.h3,h4:=D1.h4,f:=D1.f,g:=D1.g
      hb:=D1.hb,hG:=D1.hG,hq0:=D1.hq0,hA10:=D1.hA10,hh30:=D1.hh30
      hA0:=λm hm=>let ⟨a0,a1,a2⟩:=hw h2 m hm;⟨a0,a1,by omega⟩
      hf:=λm hm=>let ⟨a0,a1,a2⟩:=D1.hf m hm;⟨a0,a1,by omega⟩
      hg:=hK,hA1_x:=D1.hA1_x,hh3_x:=D1.hh3_x,hh4_x:=D1.hh4_x
     }
     have hF:(SingSet (S3_b Φx A)).Finite:=S3_bB A Φx Ψx (λj=>by fin_cases j<;>simp[Φx,Ψx]) (λj=>by fin_cases j<;>simp[Φx,Ψx]) hu;obtain ⟨V,hd,hh,hn,hr,hom1⟩:=S3_bF vc A α k M (by omega) u false B E F Y T J;let y1:Fin 3->L:=![E 0 - S3_A K L α*E 2^k,E 1,E 2];let h9:K:=coeff (S3_Z (k+1)) D1'.f;let hY:K:=coeff (S3_Z (2*k+1)) D1'.g;obtain ⟨β,hβ_eq⟩:=S3_b1 b h9 hY hb;let Φy:Fin 3->S3_P K:=![X 0,X 1+C β*X 2^k,X 2];let Ψy:Fin 3->S3_P K:=![X 0,X 1 - C β*X 2^k,X 2];obtain ⟨D2,_,hC⟩:=S3_ci D1' β k hk
     have hI:=S3_be D2.g (2*k+1) (λm hm=>let ⟨a0,a1,a2⟩:=D2.hg m hm;⟨a0,a1,by omega⟩)
      (by have hc:=hC (2*k+1) le_rfl;rw[S3_aR rfl,S3_aR ⟨rfl,le_rfl⟩] at hc;rw[hc];linear_combination hβ_eq)
     let hN:S3_a1 (S3_b Φy (S3_b Φx A)) b a (k+1) (k+1) (2*(k+1)):={
      q:=D2.q,A0:=D2.A0,A1:=D2.A1,h3:=D2.h3,h4:=D2.h4,f:=D2.f,g:=D2.g
      hb:=D2.hb,hG:=D2.hG,hq0:=D2.hq0,hA10:=D2.hA10,hh30:=D2.hh30
      hA0:=λm hm=>let ⟨a0,a1,a2⟩:=D2.hA0 m hm;⟨a0,a1,by omega⟩
      hf:=λm hm=>let ⟨a0,a1,a2⟩:=D2.hf m hm;⟨a0,a1,by omega⟩,hg:=hI
      hA1_x:=D2.hA1_x,hh3_x:=D2.hh3_x,hh4_x:=D2.hh4_x
     }
     have hE:(SingSet (S3_b Φy (S3_b Φx A))).Finite:=S3_bB _ Φy Ψy (λj=>by fin_cases j<;>simp[Φy,Ψy]) (λj=>by fin_cases j<;>simp[Φy,Ψy]) hF;obtain ⟨U,ha,he,hl,hq,hom2⟩:=S3_bF vc (S3_b Φx A) β k M (by omega) u true V y1 hd hh hn hr;exact ih (k+1) (by omega) (by omega) (S3_b Φy (S3_b Φx A)) _ hN hE U ha he hl hq (hom2.trans (hom1.trans I))
  let ja:S3_a1 G b a 3 3 6:={
   q:=D0.q,A0:=D0.A0,A1:=D0.A1,h3:=D0.h3,h4:=D0.h4,f:=D0.f,g:=D0.g
   hb:=D0.hb,hG:=D0.hG,hq0:=D0.hq0,hA10:=D0.hA10,hh30:=D0.hh30
   hA0:=D0.hA0
   hf:=λm hm=>let ⟨a0,a1,a2⟩:=D0.hf m hm;⟨a0,a1,by omega⟩
   hg:=D0.hg,hA1_x:=D0.hA1_x,hh3_x:=D0.hh3_x,hh4_x:=D0.hh4_x
  }
  exact hA (M+1) 3 le_rfl (by omega) G x ja hy hx hO hW hQ hS rfl
end S3_3
end
end Mo319724Proof

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2
open scoped Classical
universe u
abbrev S4_1 (K:Type u) [CommSemiring K]:=MvPolynomial (Fin 3) K
abbrev S4_5:=Fin 3→₀ ℕ
abbrev S4_7 (K:Type u):=Fin 3->K
abbrev S4_e (K:Type u):=Fin 3->Fin 3->K
abbrev S4_2:=WithTop ℤ
lemma S4_s {K:Type u} [Field K] {p q:S4_1 K} {n:S4_5} (h:n∈(p+q).support):n∈p.support\/n∈q.support:=Finset.mem_union.mp (support_add h)
lemma S4_j {K:Type u} [Field K] {p:S4_1 K} {n:S4_5} (h:n∈p.support):coeff n p≠0:=mem_support_iff.mp h
lemma S4_r {K:Type u} [Field K] {p:S4_1 K} {n:S4_5} (h:n∉p.support):coeff n p=0:=notMem_support_iff.mp h
lemma S4_8 {a b:S4_5} (i:Fin 3) (h:a=b):a i=b i:=congrArg (fun f:S4_5=>f i) h
section S4_Helpers
open Finset
variable {K L Res:Type u} [Field K] [Field L] [Algebra K L] [Field Res] [Algebra K Res]
noncomputable def S4_0 (a b c:ℕ):S4_5:=
 Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c
@[simp] private lemma S4_g (a b c:ℕ):S4_0 a b c 0=a:=by simp[S4_0]
@[simp] private lemma S4_i (a b c:ℕ):S4_0 a b c 1=b:=by simp[S4_0]
@[simp] private lemma S4_h (a b c:ℕ):S4_0 a b c 2=c:=by simp[S4_0]
lemma S4_c (m:S4_5): m=S4_0 (m 0) (m 1) (m 2):=by
 ext i;fin_cases i<;>simp[S4_0]
lemma S4_a (m:S4_5): Finsupp.degree m=m 0+m 1+m 2:=by
 change m.sum (fun _ k=>k)=m 0+m 1+m 2;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three]
lemma S4_3 (K:Type u) [Field K] (m:S4_5) (c:K):monomial m c=C c*X 0^(m 0)*X 1^(m 1)*X 2^(m 2):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_three];ring
lemma S4_0E (x:Fin 3->L) (m:S4_5) (c:K):aeval x (monomial m c)=algebraMap K L c*x 0^(m 0)*x 1^(m 1)*x 2^(m 2):=by
 rw[S4_3];simp[mul_assoc]
lemma S4_1a {ι:Type*} (s:Finset ι) (f:ι->S4_1 K):(∑ i∈s,f i).support⊆s.biUnion (fun i=>(f i).support):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih =>
  rw[Finset.sum_insert ha,Finset.biUnion_insert];intro x hx
  rcases S4_s (hx) with h1|h2
  {exact Finset.mem_union_left _ h1}
  {exact Finset.mem_union_right _ (ih h2)}
lemma S4_E {K:Type u} [Field K] {ι:Type*} {s:Finset ι} {f:ι->S4_1 K} {n:S4_5} (h:n∈(∑ m∈s,f m).support):∃ m∈s,n∈(f m).support:=Finset.mem_biUnion.mp (S4_1a s f h)
lemma S4_w {K:Type u} [Field K] {e n:S4_5} {c:K} (h:n∈(monomial e c).support):n=e:=Finset.mem_singleton.mp (support_monomial_subset h)
lemma S4_z (m n:S4_5) (c:K) (h:n∈(C c*X 0^(m 0)*X 1^(m 1)*X 2^(m 2):S4_1 K).support):n=m:=by
 rw[← S4_3] at h;exact S4_w (h)
lemma S4_A {K E:Type u} [Field K] [Field E] [Algebra K E] {c:K} (hc:c≠0): algebraMap K E c≠0:=by
 rw[← map_zero (algebraMap K E)];exact (RingHom.injective (algebraMap K E)).ne hc
lemma S4_0F (vc:ValCtx K L Res): vc.v 1=0:=by
 simpa using vc.v_alg 1 one_ne_zero
lemma S4_0m (vc:ValCtx K L Res) (a b:L):min (vc.v a) (vc.v b)<=vc.v (a-b):=by
 rw[sub_eq_add_neg];simpa[vc.v_neg] using vc.v_add_min a (-b)
lemma S4_1b (vc:ValCtx K L Res) {a:L} (ha:a≠0):vc.v a⁻¹=-vc.v a:=by
 have h1:vc.v a+vc.v a⁻¹=0:=by rw[← vc.v_mul,mul_inv_cancel₀ ha,S4_0F vc]
 cases hv:vc.v a with
 | top=>exact absurd ((vc.v_eq_top a).mp hv) ha
 | coe z =>
  cases hvi:vc.v a⁻¹ with
  | top=>rw[hv,hvi] at h1;simp at h1
  | coe w =>
   rw[hv,hvi] at h1;change ((z+w:ℤ):S4_2)=(0:ℤ) at h1
   have:w=-z:=by have:=WithTop.coe_eq_coe.mp h1;omega
   simp[this]
lemma S4_0n (vc:ValCtx K L Res) (a:L) {b:L} (hb:b≠0):vc.v (a/b)=vc.v a-vc.v b:=by
 rw[div_eq_mul_inv,vc.v_mul,S4_1b vc hb,sub_eq_add_neg]
lemma S4_B (vc:ValCtx K L Res) {a b:L} (hb:b≠0) (c:vc.v b<=vc.v a): (0:S4_2)<=vc.v (a/b):=by
 rw[S4_0n vc a hb]
 cases hvb:vc.v b with
 | top=>exact absurd ((vc.v_eq_top b).mp hvb) hb
 | coe zb =>
  cases hva:vc.v a with
  | top=>simp
  | coe za =>
   rw[hvb,hva] at c;exact WithTop.coe_le_coe.mpr (by have:=WithTop.coe_le_coe.mp c;omega)
lemma S4_0G (vc:ValCtx K L Res) {a b:L} (hb:b≠0) (c:vc.v b<vc.v a): (1:S4_2)<=vc.v (a/b):=by
 rw[S4_0n vc a hb]
 cases hvb:vc.v b with
 | top=>exact absurd ((vc.v_eq_top b).mp hvb) hb
 | coe zb =>
  cases hva:vc.v a with
  | top=>simp
  | coe za =>
   rw[hvb,hva] at c;exact WithTop.coe_le_coe.mpr (by have:=WithTop.coe_lt_coe.mp c;omega)
lemma S4_0o (vc:ValCtx K L Res) (a:L) (n:ℕ):vc.v (a^n)=(n:S4_2)*vc.v a:=by
 induction n with
 | zero=>simp[S4_0F vc]
 | succ n ih =>
  rw[pow_succ,vc.v_mul,ih]
  cases hv:vc.v a with
  | top =>
   by_cases hn:n=0
   {subst hn;simp}
   {have c:(n:S4_2)≠0:=by exact_mod_cast hn
    have b:((n+1:ℕ):S4_2)≠0:=by exact_mod_cast Nat.succ_ne_zero n
    rw[WithTop.mul_top c,WithTop.mul_top b];exact WithTop.top_add _}
  | coe z =>
   have:((n:ℤ)*z+z:ℤ)=((n+1:ℕ): ℤ)*z:=by push_cast;ring
   change (((n:ℤ)*z:ℤ):S4_2)+(z:S4_2) =
    ((((n+1:ℕ): ℤ):S4_2)*(z:S4_2))
   norm_cast
lemma S4_0H {ι:Type*} (vc:ValCtx K L Res) (s:Finset ι) (f:ι->L) (t:S4_2) (ht:∀ i∈s,t<=vc.v (f i)):t<=vc.v (∑ i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[vc.v_zero]
 | @insert a s ha ih =>
  rw[Finset.sum_insert ha];refine le_trans ?_ (vc.v_add_min _ _)
  exact le_min (ht a (Finset.mem_insert_self a s))
   (ih (fun i hi=>ht i (Finset.mem_insert_of_mem hi)))
lemma S4_0I (vc:ValCtx K L Res) (x:Fin 3->L) (m:S4_5) (c:K) (w:Fin 3->ℤ) (hw:∀ k,(w k:S4_2)<=vc.v (x k)) (t:ℤ) (ht:t<=(m 0:ℤ)*w 0+(m 1:ℤ)*w 1+(m 2:ℤ)*w 2):(t:S4_2)<=vc.v (aeval x (monomial m c)):=by
 by_cases hc:c=0
 {subst hc;simp[vc.v_zero]}
 {rw[S4_0E,vc.v_mul,vc.v_mul,vc.v_mul,vc.v_alg c hc,zero_add,
   S4_0o,S4_0o,S4_0o]
  have a:∀ (n:ℕ) (k:Fin 3),((n:ℤ)*w k:S4_2)<=(n:S4_2)*vc.v (x k):=by
   intro n k;have hk:=hw k
   cases hv:vc.v (x k) with
   | top =>
    by_cases hn:n=0
    {subst hn;simp}
    {have d:(n:S4_2)≠0:=by exact_mod_cast hn
     simp[WithTop.mul_top d]}
   | coe z =>
    rw[hv] at hk;have e:w k<=z:=WithTop.coe_le_coe.mp hk;change (((n:ℤ)*w k:ℤ):S4_2)<=(((n:ℤ)*z:ℤ):S4_2)
    exact WithTop.coe_le_coe.mpr (by nlinarith)
  have b:(((m 0:ℤ)*w 0+(m 1:ℤ)*w 1+(m 2:ℤ)*w 2:ℤ):S4_2) <=
   (m 0:S4_2)*vc.v (x 0)+(m 1:S4_2)*vc.v (x 1) +
   (m 2:S4_2)*vc.v (x 2):=by
   push_cast
   exact add_le_add (add_le_add (a (m 0) 0) (a (m 1) 1)) (a (m 2) 2)
  exact le_trans (WithTop.coe_le_coe.mpr ht) b}
lemma S4_0J (vc:ValCtx K L Res) (P:S4_1 K) (x:Fin 3->L) (w:Fin 3->ℤ) (hw:∀ k,(w k:S4_2)<=vc.v (x k)) (t:ℤ) (ht:∀ m∈P.support,t<=(m 0:ℤ)*w 0+(m 1:ℤ)*w 1+(m 2:ℤ)*w 2):(t:S4_2)<=vc.v (aeval x P):=by
 conv_rhs=>rw[as_sum P]
 rw[map_sum];exact S4_0H vc P.support (fun m=>aeval x (monomial m (coeff m P))) (t:S4_2)
  (fun m hm=>S4_0I vc x m (coeff m P) w hw t (ht m hm))
lemma S4_0p (vc:ValCtx K L Res) (P:S4_1 K) (x:Fin 3->L) (w0 w1 w2 t:ℕ) (h0:(w0:S4_2)<=vc.v (x 0)) (h1:(w1:S4_2)<=vc.v (x 1)) (h2:(w2:S4_2)<=vc.v (x 2)) (ht:∀ m∈P.support,t<=m 0*w0+m 1*w1+m 2*w2):(t:S4_2)<=vc.v (aeval x P):=by
 have hw:∀ k:Fin 3,((fun i:Fin 3=>if i=0 then (w0:ℤ) else if i=1 then w1 else w2) k:S4_2)<=vc.v (x k):=by
  intro k;fin_cases k
  {simpa using h0}
  {simpa using h1}
  {simpa using h2}
 have:=S4_0J vc P x (fun i=>if i=0 then w0 else if i=1 then w1 else w2) hw t
  (fun m hm=>by
   have a:=ht m hm;simp only[↓reduceIte,Fin.reduceEq]
   exact_mod_cast a)
 exact_mod_cast this
lemma S4_S (v:K) (b c:ℕ) (n:S4_5) (h:n∈(C v*X 1^b*X 2^c:S4_1 K).support):n 0=0/\n 1=b/\n 2=c:=by
 have h':n∈(C v*X 0^0*X 1^b*X 2^c:S4_1 K).support:=(by simpa only[pow_zero,mul_one] using h)
 have:=S4_z (S4_0 0 b c) n v (by simpa using h')
 subst this;simp
lemma S4_1c (vc:ValCtx K L Res) (P:S4_1 K) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)):vc.isInt (aeval x P):=by
 rw[vc.isInt_iff];exact S4_0J vc P x (fun _=>0)
  (fun k=>by simpa using (vc.isInt_iff (x k)).mp (hx k)) 0 (fun _ _=>by simp)
lemma S4_M (vc:ValCtx K L Res) {a:L} (ha:(1:S4_2)<=vc.v a): vc.isInt a:=
 (vc.isInt_iff a).mpr (le_trans (by decide:(0:S4_2)<=1) ha)
lemma S4_01 (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (k:Fin 3) (h:vc.resEval x hx (X k)=0): (1:S4_2)<=vc.v (x k):=by
 simpa using (vc.resEval_eq_zero_iff x hx (X k)).mp h
lemma S4_02 (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (k:Fin 3) (c:K) (h:vc.resEval x hx (X k)=algebraMap K Res c):(1:S4_2)<=vc.v (x k-algebraMap K L c):=by
 have hz:vc.resEval x hx (X k-C c)=0:=by
  rw[map_sub,show (C c:S4_1 K)=algebraMap K _ c from rfl,
   AlgHom.commutes,h,sub_self]
 simpa[map_sub] using (vc.resEval_eq_zero_iff x hx (X k-C c)).mp hz
lemma S4_T (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (P:S4_1 K) (h:(1:S4_2)<=vc.v (aeval x P)): vc.resEval x hx P=0:=
 (vc.resEval_eq_zero_iff x hx P).mpr h
lemma S4_0a (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (k:Fin 3) (h:(1:S4_2)<=vc.v (x k)): vc.resEval x hx (X k)=0:=
 S4_T vc x hx (X k) (by simpa using h)
lemma S4_x (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (c:K):vc.resEval x hx (C c)=algebraMap K Res c:=
 AlgHom.commutes (vc.resEval x hx) c
lemma S4_0K (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (G R:S4_1 K) (hG:G=X 0^2+R) (a:aeval x G=0) (hR:(1:S4_2)<=vc.v (aeval x R)):(1:S4_2)<=vc.v (x 0):=by
 have h0:vc.resEval x hx G=0:=
  S4_T vc x hx G (by simp[a,vc.v_zero])
 rw[hG,map_add,map_pow,S4_T vc x hx R hR,add_zero] at h0;exact S4_01 vc x hx 0 (eq_zero_of_pow_eq_zero h0)
lemma S4_1d (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (G R:S4_1 K) (hG:G=1+R) (a:aeval x G=0) (hR:(1:S4_2)<=vc.v (aeval x R)): False:=by
 have h0:vc.resEval x hx G=0:=
  S4_T vc x hx G (by simp[a,vc.v_zero])
 rw[hG,map_add,map_one,S4_T vc x hx R hR,add_zero] at h0;exact one_ne_zero h0
lemma S4_0L (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (k:Fin 3) (P:S4_1 K) (w:Fin 3->ℤ) (hw:∀ j,(w j:S4_2)<=vc.v (x j)) (ht:∀ m∈P.support,m k≠0 -> (1:ℤ)<=(m 0:ℤ)*w 0+(m 1:ℤ)*w 1+(m 2:ℤ)*w 2-w k):vc.resEval x hx (pderiv k P)=0:=by
 rw[as_sum P,map_sum,map_sum];refine sum_eq_zero (fun m hm=>?_)
 rw[pderiv_monomial]
 by_cases hmk:m k=0
 {simp[hmk]}
 {refine S4_T vc x hx _ ?_
  let m':S4_5:=m-Finsupp.single k 1;have b:=S4_0I vc x m' (coeff m P*(m k:K)) w hw 1 ?_
  {simpa[m'] using b}
  {have a:∀ j:Fin 3,(m' j:ℤ)=(m j:ℤ)-(if j=k then 1 else 0):=by
    intro j;change ((m j-(Finsupp.single k 1:S4_5) j:ℕ): ℤ)=_
    by_cases hjk:j=k
    {subst hjk;simp;omega}
    {simp[hjk]}
   rw[a 0,a 1,a 2];have h1:=ht m hm hmk
   fin_cases k<;>simp at h1 ⊢<;>linarith}}
lemma S4_1e (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (P:S4_1 K) (hx0:(1:S4_2)<=vc.v (x 0)) (hx2:(1:S4_2)<=vc.v (x 2)) (ht:∀ m∈P.support,1<=m 2/\(m 2=1->1<=m 0)):vc.resEval x hx (pderiv 2 P)=0:=
 S4_0L vc x hx 2 P (fun k=>if k=1 then 0 else 1)
  (fun k=>by
   fin_cases k
   {simpa using hx0}
   {simpa using (vc.isInt_iff _).mp (hx 1)}
   {simpa using hx2})
  (fun m hm _=>by
   have ⟨h1,h2⟩:=ht m hm;simp only[Fin.reduceEq,↓reduceIte,mul_one,mul_zero,add_zero]
   by_cases h21:m 2=1
   {have:=h2 h21;omega}
   {omega})
lemma S4_1f (vc:ValCtx K L Res) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (k:Fin 3) (P:S4_1 K) (hpos:∀ j,(1:S4_2)<=vc.v (x j)) (ht:∀ m∈P.support,2<=m 0+m 1+m 2):vc.resEval x hx (pderiv k P)=0:=
 S4_0L vc x hx k P (fun _=>1)
  (fun j=>by simpa using hpos j)
  (fun m hm _=>by have:=ht m hm;simp;omega)
lemma S4_0M (G:S4_1 K) (b:orderAtLeast G 0 2) (x:Fin 3->L) (hpd:∃ i,pd G x i≠0): ∃ i:Fin 3,x i≠0:=by
 by_contra a
 push Not at a;obtain ⟨i,hi⟩:=hpd;apply hi;have h0:bind₁ (fun j=>X j+C ((0:S4_7 K) j)) G=G:=by simp[bind₁_X_left]
 unfold pd;rw[as_sum G,map_sum,map_sum];refine sum_eq_zero (fun m hm=>?_)
 rw[pderiv_monomial]
 by_cases hmi:m i=0
 {simp[hmi]}
 {have hdeg:2<=m 0+m 1+m 2:=by
   rw[← S4_a]
   by_contra d;push Not at d
   have:=b m d;rw[h0] at this
   exact (S4_j hm) this
  let m':S4_5:=m-Finsupp.single i 1;change aeval x (monomial m' (coeff m G*(m i:K)))=0;rw[S4_0E];have f:m' 0+m' 1+m' 2>=1:=by
   have c:∀ j:Fin 3,m' j=m j-(Finsupp.single i 1:S4_5) j:=fun _=>rfl
   rw[c 0,c 1,c 2]
   fin_cases i<;>simp at hmi ⊢<;>omega
  by_cases ha0:m' 0≠0
  {rw[a 0,zero_pow ha0];ring}
  {by_cases ha1:m' 1≠0
   {rw[a 1,zero_pow ha1];ring}
   {have e:m' 2≠0:=by omega
    rw[a 2,zero_pow e];ring}}}
lemma S4_0N (vc:ValCtx K L Res) (x:Fin 3->L) (b:∃ i,x i≠0):∃ i:Fin 3,x i≠0/\∀ k:Fin 3,vc.v (x i)<=vc.v (x k):=by
 by_cases h01:vc.v (x 0)<=vc.v (x 1)
 {by_cases h02:vc.v (x 0)<=vc.v (x 2)
  {refine ⟨0,?_,fun k=>by fin_cases k<;>simp[h01,h02]⟩
   obtain ⟨i,hi⟩:=b;intro h0;have c:vc.v (x 0)=⊤:=by rw[h0,vc.v_zero]
   have a:vc.v (x 0)<=vc.v (x i):=by fin_cases i<;>simp[h01,h02]
   rw[c] at a;exact hi ((vc.v_eq_top _).mp (top_le_iff.mp a))}
  {push Not at h02;refine ⟨2,?_,fun k=>by fin_cases k<;>simp[le_of_lt h02,le_trans (le_of_lt h02) h01]⟩
   intro h2;rw[h2,vc.v_zero] at h02;exact not_lt_of_ge le_top h02}}
 {push Not at h01
  by_cases h12:vc.v (x 1)<=vc.v (x 2)
  {refine ⟨1,?_,fun k=>by fin_cases k<;>simp[le_of_lt h01,h12]⟩
   intro h1;rw[h1,vc.v_zero] at h01;exact not_lt_of_ge le_top h01}
  {push Not at h12;refine ⟨2,?_,fun k=>by fin_cases k<;>simp[le_of_lt h12,le_of_lt (lt_trans h12 h01)]⟩
   intro h2;rw[h2,vc.v_zero] at h12;exact not_lt_of_ge le_top h12}}
lemma S4_0O (vc:ValCtx K L Res) (x:Fin 3->L) (e:∃ i,x i≠0):(x 0≠0/\vc.v (x 0)<=vc.v (x 1)/\vc.v (x 0)<=vc.v (x 2)) \/ (x 1≠0/\vc.v (x 1)<vc.v (x 2)/\vc.v (x 1)<=vc.v (x 0)) \/ (x 2≠0/\vc.v (x 2)<=vc.v (x 1)/\vc.v (x 2)<=vc.v (x 0)):=by
 obtain ⟨d,b,a⟩:=S4_0N vc x e
 fin_cases d
 {exact Or.inl ⟨b,a 1,a 2⟩}
 {by_cases h12:vc.v (x 1)<vc.v (x 2)
  {exact Or.inr (Or.inl ⟨b,h12,a 0⟩)}
  {push Not at h12
   have c:x 2≠0:=fun h2=>by
    rw[h2,vc.v_zero] at h12;exact b ((vc.v_eq_top _).mp (top_le_iff.mp h12))
   exact Or.inr (Or.inr ⟨c,h12,le_trans h12 (a 0)⟩)}}
 {exact Or.inr (Or.inr ⟨b,a 1,a 0⟩)}
lemma S4_0q (a:DerivCtx K L) (r:Fin 2) (x:Fin 3->L) (P:S4_1 K):a.D r (aeval x P)=∑ k:Fin 3,pd P x k*a.D r (x k):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[pd,a.D_alg]
 | add p q hp hq=>simp only[map_add,a.D_add,pd,hp,hq,add_mul,Finset.sum_add_distrib]
 | mul_X p i hp =>
  rw[Fin.sum_univ_three]
  simp only[map_mul,aeval_X,a.D_mul,hp,pd,pderiv_mul,pderiv_X,map_add,
   Fin.sum_univ_three]
  fin_cases i<;>simp<;>ring
lemma S4_0b (a:DerivCtx K L) (G:S4_1 K) (x:Fin 3->L) (hG:aeval x G=0) (i j:Fin 3):jPair a x i*pd G x j=jPair a x j*pd G x i:=by
 have b:pd G x 0*a.D 0 (x 0)+pd G x 1*a.D 0 (x 1)+pd G x 2*a.D 0 (x 2)=0:=by
  have:=S4_0q a 0 x G
  rw[hG,show a.D 0 (0:L)=0 by simpa using a.D_alg 0 0,Fin.sum_univ_three] at this;exact this.symm
 have c:pd G x 0*a.D 1 (x 0)+pd G x 1*a.D 1 (x 1)+pd G x 2*a.D 1 (x 2)=0:=by
  have:=S4_0q a 1 x G
  rw[hG,show a.D 1 (0:L)=0 by simpa using a.D_alg 1 0,Fin.sum_univ_three] at this;exact this.symm
 fin_cases i<;>fin_cases j<;>dsimp only[jPair,jac,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>
  first
  | rfl
  | (linear_combination a.D 1 (x 2)*b-a.D 0 (x 2)*c)
  | (linear_combination -a.D 1 (x 2)*b+a.D 0 (x 2)*c)
  | (linear_combination a.D 1 (x 0)*b-a.D 0 (x 0)*c)
  | (linear_combination -a.D 1 (x 0)*b+a.D 0 (x 0)*c)
  | (linear_combination a.D 1 (x 1)*b-a.D 0 (x 1)*c)
  | (linear_combination -a.D 1 (x 1)*b+a.D 0 (x 1)*c)
lemma S4_0r (a:DerivCtx K L) (G:S4_1 K) (x:Fin 3->L) (hG:aeval x G=0) {i:Fin 3} (hi:pd G x i≠0):omega a G x=jPair a x i/pd G x i:=by
 unfold omega;split_ifs with h0 h1
 {exact (div_eq_div_iff h0 hi).mpr (S4_0b a G x hG 0 i)}
 {exact (div_eq_div_iff h1 hi).mpr (S4_0b a G x hG 1 i)}
 {have h2:pd G x 2≠0:=by
   fin_cases i
   {exact absurd hi h0}
   {exact absurd hi h1}
   {exact hi}
  exact (div_eq_div_iff h2 hi).mpr (S4_0b a G x hG 2 i)}
lemma S4_0c (vc:ValCtx K L Res) (G:S4_1 K) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k)) (hG:aeval x G=0) {i:Fin 3} (hi:vc.resEval x hx (pderiv i G)≠0):vc.isInt (omega vc.toDerivCtx G x):=by
 have e:vc.v (pd G x i)<(1:S4_2):=by
  by_contra h;push Not at h
  exact hi ((vc.resEval_eq_zero_iff x hx (pderiv i G)).mpr h)
 have d:pd G x i≠0:=fun h0=>by
  rw[h0,vc.v_zero] at e;exact not_lt_of_ge le_top e
 have g:(0:S4_2)<=vc.v (pd G x i):=
  (vc.isInt_iff _).mp (S4_1c vc (pderiv i G) x hx)
 have m:vc.v (pd G x i)=0:=by
  cases hv:vc.v (pd G x i) with
  | top=>exact absurd ((vc.v_eq_top _).mp hv) d
  | coe z =>
   rw[hv] at g e;have n:0<=z:=WithTop.coe_le_coe.mp g;have p:z<1:=WithTop.coe_lt_coe.mp e;exact congrArg WithTop.some (by omega)
 have j:vc.isInt (jPair vc.toDerivCtx x i):=by
  have c:∀ a b:L,vc.isInt a->vc.isInt b->vc.isInt (a*b):=fun a b ha hb=>by
   rw[vc.isInt_iff,vc.v_mul];exact add_nonneg ((vc.isInt_iff a).mp ha) ((vc.isInt_iff b).mp hb)
  have f:∀ a b:L,vc.isInt a->vc.isInt b->vc.isInt (jac vc.toDerivCtx a b):=
   fun a b ha hb=>by
    unfold jac;rw[vc.isInt_iff];refine le_trans ?_ (S4_0m vc _ _)
    exact le_min ((vc.isInt_iff _).mp (c _ _ (vc.v_D 0 a ha) (vc.v_D 1 b hb)))
     ((vc.isInt_iff _).mp (c _ _ (vc.v_D 1 a ha) (vc.v_D 0 b hb)))
  fin_cases i<;>exact f _ _ (hx _) (hx _)
 rw[S4_0r vc.toDerivCtx G x hG d,vc.isInt_iff,S4_0n vc _ d,m,
  sub_zero]
 exact (vc.isInt_iff _).mp j
lemma S4_U (Φ:Fin 3->S4_1 K) (G:S4_1 K) (s:Fin 3):pderiv s (bind₁ Φ G)=∑ r:Fin 3,bind₁ Φ (pderiv r G)*pderiv s (Φ r):=by
 induction G using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>simp only[map_add,hp,hq,add_mul,Finset.sum_add_distrib]
 | mul_X p i hp =>
  rw[Fin.sum_univ_three];simp only[map_mul,bind₁_X_right,pderiv_mul,hp,pderiv_X,map_add,Fin.sum_univ_three]
  fin_cases i<;>simp<;>ring
def S4_p {R:Type*} [CommRing R] (J:Fin 3->Fin 3->R): Fin 3->Fin 3->R
 | 0,0=>J 1 1*J 2 2-J 1 2*J 2 1
 | 0,1=>J 1 2*J 2 0-J 1 0*J 2 2
 | 0,2=>J 1 0*J 2 1-J 1 1*J 2 0
 | 1,0=>J 2 1*J 0 2-J 2 2*J 0 1
 | 1,1=>J 2 2*J 0 0-J 2 0*J 0 2
 | 1,2=>J 2 0*J 0 1-J 2 1*J 0 0
 | 2,0=>J 0 1*J 1 2-J 0 2*J 1 1
 | 2,1=>J 0 2*J 1 0-J 0 0*J 1 2
 | 2,2=>J 0 0*J 1 1-J 0 1*J 1 0
lemma S4_0d {R:Type*} [CommRing R] (J:Fin 3->Fin 3->R) (v:Fin 3->R) (i:Fin 3):∑ k:Fin 3,S4_p J i k*(∑ r:Fin 3,J r k*v r)=det3 J*v i:=by
 simp only[Fin.sum_univ_three]
 fin_cases i<;>dsimp only[S4_p,det3,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>ring
lemma S4_0s (a:DerivCtx K L) (Φ:Fin 3->S4_1 K) (y:Fin 3->L) (i:Fin 3):jPair a (fun r=>aeval y (Φ r)) i = ∑ k:Fin 3,S4_p (fun r s=>pd (Φ r) y s) i k*jPair a y k:=by
 have hD:∀ (t:Fin 2) (r:Fin 3),
  a.D t (aeval y (Φ r))=∑ s:Fin 3,pd (Φ r) y s*a.D t (y s):=
  fun t r=>S4_0q a t y (Φ r)
 fin_cases i<;>simp only[jPair,jac,hD,Fin.sum_univ_three,S4_p]<;>ring
lemma S4_0P (Φ:Fin 3->S4_1 K) (G:S4_1 K) (y:Fin 3->L) (s:Fin 3):pd (bind₁ Φ G) y s=∑ r:Fin 3,pd (Φ r) y s*pd G (fun t=>aeval y (Φ t)) r:=by
 unfold pd;rw[S4_U,map_sum];refine sum_congr rfl (fun r _=>?_)
 rw[map_mul,aeval_bind₁,mul_comm]
lemma S4_0e (a:DerivCtx K L) (Φ:Fin 3->S4_1 K) (G H:S4_1 K) (y:Fin 3->L) (s:L) (hs:s≠0) (w:∀ r:Fin 3,pd (bind₁ Φ G) y r=s*pd H y r) (n:det3 (fun r t=>pd (Φ r) y t)≠0) (c:aeval y H=0) (e:aeval (fun r=>aeval y (Φ r)) G=0) (h:∃ i,pd G (fun r=>aeval y (Φ r)) i≠0) (q:∃ k,jPair a (fun r=>aeval y (Φ r)) k≠0):(∃ i,pd H y i≠0) /\ (∃ k,jPair a y k≠0) /\ s*omega a G (fun r=>aeval y (Φ r)) = det3 (fun r t=>pd (Φ r) y t)*omega a H y:=by
 let x:=fun r=>aeval y (Φ r)
 let J:=fun r t=>pd (Φ r) y t
 have b:∀ t,s*pd H y t=∑ r:Fin 3,J r t*pd G x r:=fun t=>by
  rw[← w t,S4_0P]
 have g:∃ i,pd H y i≠0:=by
  obtain ⟨i,hi⟩:=h
  by_contra d;push Not at d
  have f:∑ k:Fin 3,S4_p J i k*(∑ r:Fin 3,J r k*pd G x r)=0:=
   sum_eq_zero (fun k _=>by rw[← b k,d k,mul_zero,mul_zero])
  rw[S4_0d J (pd G x) i] at f;exact (mul_ne_zero n hi) f
 have p:∃ k,jPair a y k≠0:=by
  obtain ⟨k,hk⟩:=q
  by_contra d;push Not at d
  apply hk;change jPair a x k=0;rw[S4_0s a Φ y k];exact sum_eq_zero (fun r _=>by rw[d r,mul_zero])
 have z:s*omega a G x=det3 J*omega a H y:=by
  obtain ⟨i,hi⟩:=h;obtain ⟨j,hj⟩:=g;rw[S4_0r a G x e hi,S4_0r a H y c hj];have m:jPair a x i=(jPair a y j/pd H y j)*(det3 J/s)*pd G x i:=by
   have v:∀ k:Fin 3,jPair a y k=(jPair a y j/pd H y j)*pd H y k:=fun k=>by
    rw[div_mul_eq_mul_div,eq_div_iff hj];exact S4_0b a H y c k j
   rw[S4_0s a Φ y i]
   calc
    ∑ k:Fin 3,S4_p J i k*jPair a y k
     = ∑ k:Fin 3,S4_p J i k*((jPair a y j/pd H y j)*pd H y k):=
      sum_congr rfl (fun k _=>by rw[v k])
    _ = ((jPair a y j/pd H y j)/s) *
     ∑ k:Fin 3,S4_p J i k*(s*pd H y k):=by
     rw[Finset.mul_sum];refine sum_congr rfl (fun k _=>?_);field_simp[hs]
    _ = ((jPair a y j/pd H y j)/s) *
     ∑ k:Fin 3,S4_p J i k*(∑ r:Fin 3,J r k*pd G x r):=by
     congr 1;exact sum_congr rfl (fun k _=>by rw[b k])
    _ = ((jPair a y j/pd H y j)/s)*(det3 J*pd G x i):=by
     rw[S4_0d]
    _ = (jPair a y j/pd H y j)*(det3 J/s)*pd G x i:=by field_simp[hs]
  rw[m];field_simp[hs,hj,hi];exact mul_div_cancel_right₀ _ hi
 exact ⟨g,p,z⟩
lemma S4_F (vc:ValCtx K L Res) (Φ:Fin 3->S4_1 K) (G H:S4_1 K) (c:K) (hc:c≠0) (f:bind₁ Φ G=H) (m:det3 (fun r s=>pderiv s (Φ r))=C c) (x y:Fin 3->L) (h:(fun r=>aeval y (Φ r))=x) (d:aeval x G=0) (j:∃ i,pd G x i≠0) (n:∃ k,jPair vc.toDerivCtx x k≠0) (g:aeval y H=0->(∃ i,pd H y i≠0) -> (∃ k,jPair vc.toDerivCtx y k≠0)->vc.isInt (omega vc.toDerivCtx H y)):vc.isInt (omega vc.toDerivCtx G x):=by
 have b:aeval y H=0:=by
  rw[← f,aeval_bind₁]
  show aeval (fun r=>aeval y (Φ r)) G=0
  rw[h];exact d
 have a:det3 (fun r s=>pd (Φ r) y s)=algebraMap K L c:=by
  have:=congrArg (aeval y) m
  simp only[det3,map_add,map_sub,map_mul,aeval_C,pd] at this ⊢;exact this
 have e:det3 (fun r s=>pd (Φ r) y s)≠0:=(by rw[a];exact S4_A hc)
 have ⟨hpdH,hjH,hom⟩:=S4_0e vc.toDerivCtx Φ G H y 1 one_ne_zero
  (fun r=>by simp[pd,f]) e b
  (by rw[h];exact d) (by rw[h];exact j) (by rw[h];exact n)
 rw[one_mul,a,h] at hom;rw[hom,vc.isInt_iff,vc.v_mul,vc.v_alg c hc,zero_add];exact (vc.isInt_iff _).mp (g b hpdH hjH)
lemma S4_V (vc:ValCtx K L Res) (G H:S4_1 K) (p:S4_7 K) (i:Fin 3) (n:transform G p i H) (x y:Fin 3->L) (h:y i≠0) (t:(fun j=>algebraMap K L (p j)+y i*if j=i then 1 else y j)=x) (c:aeval x G=0) (m:∃ r,pd G x r≠0) (q:∃ k,jPair vc.toDerivCtx x k≠0) (g:aeval y H=0->(∃ r,pd H y r≠0) -> (∃ k,jPair vc.toDerivCtx y k≠0)->vc.isInt (omega vc.toDerivCtx H y)):vc.isInt (omega vc.toDerivCtx G x):=by
 let Φ:Fin 3->S4_1 K:=
  fun j=>C (p j)+X i*if j=i then 1 else X j
 have d:(fun r=>aeval y (Φ r))=x:=(by rw[← t];ext j;by_cases hji:j=i<;>simp[Φ,hji])
 have b:aeval y H=0:=by
  have h1:y i^2*aeval y H=0:=by
   have:=congrArg (aeval y) n
   rw[aeval_bind₁] at this;change aeval (fun r=>aeval y (Φ r)) G=aeval y (X i^2*H) at this;rw[d,c] at this;simpa using this.symm
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 h)
 have a:det3 (fun r s=>pd (Φ r) y s)=y i^2:=by
  fin_cases i<;>simp[det3,Φ,pd,pderiv_X]<;>ring
 have e:∀ r:Fin 3,pd (bind₁ Φ G) y r=y i^2*pd H y r:=fun r=>by
  unfold pd;rw[show bind₁ Φ G=X i^2*H from n,pderiv_mul]
  by_cases hri:r=i
  {subst hri;simp[b]}
  {simp[pderiv_X,hri]}
 have f:det3 (fun r s=>pd (Φ r) y s)≠0:=(by rw[a];exact pow_ne_zero 2 h)
 have ⟨hpdH,hjH,hom⟩:=S4_0e vc.toDerivCtx Φ G H y (y i^2)
  (pow_ne_zero 2 h) e f b
  (by rw[d];exact c) (by rw[d];exact m) (by rw[d];exact q)
 rw[a,d] at hom;rw[mul_left_cancel₀ (pow_ne_zero 2 h) hom];exact g b hpdH hjH
lemma S4_0t (m:S4_5) (c:K) (hm:2<=m 0+m 1+m 2):bind₁ (fun j:Fin 3=>X 0*if j=0 then 1 else X j) (monomial m c) = X 0^2*monomial (S4_0 (m 0+m 1+m 2-2) (m 1) (m 2)) c:=by
 rw[S4_3,S4_3,S4_g,S4_i,S4_h]
 simp only[map_mul,map_pow,bind₁_C_right,bind₁_X_right,Fin.reduceEq,↓reduceIte,
  mul_one,mul_pow]
 have h0:(X (0:Fin 3):S4_1 K)^(m 0)*X 0^(m 1)*X 0^(m 2) =
  X 0^2*X 0^(m 0+m 1+m 2-2):=by
  rw[← pow_add,← pow_add,← pow_add];congr 1;omega
 calc
  (C c:S4_1 K)*X 0^(m 0)*(X 0^(m 1)*X 1^(m 1))*(X 0^(m 2)*X 2^(m 2))
   = C c*(X 0^(m 0)*X 0^(m 1)*X 0^(m 2))*X 1^(m 1)*X 2^(m 2):=by ring
  _ = X 0^2*(C c*X 0^(m 0+m 1+m 2-2)*X 1^(m 1)*X 2^(m 2)):=by
   rw[h0];ring
lemma S4_0u (m:S4_5) (c:K) (hm:2<=m 0+m 1+m 2):bind₁ (fun j:Fin 3=>X 1*if j=1 then 1 else X j) (monomial m c) = X 1^2*monomial (S4_0 (m 0) (m 0+m 1+m 2-2) (m 2)) c:=by
 rw[S4_3,S4_3,S4_g,S4_i,S4_h]
 simp only[map_mul,map_pow,bind₁_C_right,bind₁_X_right,Fin.reduceEq,↓reduceIte,
  mul_one,mul_pow]
 have h1:(X (1:Fin 3):S4_1 K)^(m 0)*X 1^(m 1)*X 1^(m 2) =
  X 1^2*X 1^(m 0+m 1+m 2-2):=by
  rw[← pow_add,← pow_add,← pow_add];congr 1;omega
 calc
  (C c:S4_1 K)*(X 1^(m 0)*X 0^(m 0))*X 1^(m 1)*(X 1^(m 2)*X 2^(m 2))
   = C c*X 0^(m 0)*(X 1^(m 0)*X 1^(m 1)*X 1^(m 2))*X 2^(m 2):=by ring
  _ = X 1^2*(C c*X 0^(m 0)*X 1^(m 0+m 1+m 2-2)*X 2^(m 2)):=by
   rw[h1];ring
lemma S4_0f (m:S4_5) (c:K) (hm:2<=m 0+m 1+m 2):bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) (monomial m c) = X 2^2*monomial (S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)) c:=by
 rw[S4_3,S4_3,S4_g,S4_i,S4_h]
 simp only[map_mul,map_pow,bind₁_C_right,bind₁_X_right,Fin.reduceEq,↓reduceIte,
  mul_one,mul_pow]
 have h2:(X (2:Fin 3):S4_1 K)^(m 0)*X 2^(m 1)*X 2^(m 2) =
  X 2^2*X 2^(m 0+m 1+m 2-2):=by
  rw[← pow_add,← pow_add,← pow_add];congr 1;omega
 calc
  (C c:S4_1 K)*(X 2^(m 0)*X 0^(m 0))*(X 2^(m 1)*X 1^(m 1))*X 2^(m 2)
   = C c*X 0^(m 0)*X 1^(m 1)*(X 2^(m 0)*X 2^(m 1)*X 2^(m 2)):=by ring
  _ = X 2^2*(C c*X 0^(m 0)*X 1^(m 1)*X 2^(m 0+m 1+m 2-2)):=by
   rw[h2];ring
lemma S4_W (G:S4_1 K) (p:S4_7 K) (i:Fin 3) (b:orderAtLeast G p 2):∃ H:S4_1 K,transform G p i H:=by
 let Gp:=bind₁ (fun j=>X j+C (p j)) G;let ψ:Fin 3->S4_1 K:=fun j=>X i*if j=i then 1 else X j
 have a:bind₁ (fun j=>C (p j)+X i*if j=i then 1 else X j) G=bind₁ ψ Gp:=(by rw[bind₁_bind₁];congr 1;ext j;simp[ψ,add_comm])
 have hdeg:∀ m∈Gp.support,2<=m 0+m 1+m 2:=fun m hm=>by
  rw[← S4_a];by_contra c;push Not at c;exact (S4_j hm) (b m c)
 fin_cases i
 {refine ⟨∑ m∈Gp.support,monomial (S4_0 (m 0+m 1+m 2-2) (m 1) (m 2)) (coeff m Gp),?_⟩
  unfold transform;rw[a]
  conv_lhs=>rw[as_sum Gp]
  rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0t m (coeff m Gp) (hdeg m hm))}
 {refine ⟨∑ m∈Gp.support,monomial (S4_0 (m 0) (m 0+m 1+m 2-2) (m 2)) (coeff m Gp),?_⟩
  unfold transform;rw[a]
  conv_lhs=>rw[as_sum Gp]
  rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0u m (coeff m Gp) (hdeg m hm))}
 {refine ⟨∑ m∈Gp.support,monomial (S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)) (coeff m Gp),?_⟩
  unfold transform;rw[a]
  conv_lhs=>rw[as_sum Gp]
  rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0f m (coeff m Gp) (hdeg m hm))}
noncomputable def S4_b (f:(S4_5)->(S4_5)) (P:S4_1 K):S4_1 K:=
 ∑ m∈P.support,monomial (f m) (coeff m P)
lemma S4_03 (f:(S4_5)->(S4_5)) (P:S4_1 K) {n:S4_5} (hn:n∈(S4_b f P).support):∃ m∈P.support,n=f m:=by
 unfold S4_b at hn;obtain ⟨m,hm,a⟩:=S4_E (hn);exact ⟨m,hm,S4_w (a)⟩
lemma S4_04 (P:S4_1 K):S4_b id P=P:=by
 unfold S4_b;exact (as_sum P).symm
lemma S4_0Q (f g:(S4_5)->(S4_5)) (R:S4_1 K) (h:∀ m∈R.support,f m=g m):S4_b f R=S4_b g R:=
 sum_congr rfl (fun m hm=>by rw[h m hm])
lemma S4_0R (f:(S4_5)->(S4_5)) (R:S4_1 K) (hf:∀ m∈R.support,2<=f m 0+f m 1+f m 2):bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) (S4_b f R) = X 2^2*S4_b (fun m=>S4_0 (f m 0) (f m 1) (f m 0+f m 1+f m 2-2)) R:=by
 unfold S4_b;rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0f (f m) (coeff m R) (hf m hm))
lemma S4_1g (f:(S4_5)->(S4_5)) (R:S4_1 K) (hf:∀ m∈R.support,2<=f m 0+f m 1+f m 2):bind₁ (fun j:Fin 3=>X 1*if j=1 then 1 else X j) (S4_b f R) = X 1^2*S4_b (fun m=>S4_0 (f m 0) (f m 0+f m 1+f m 2-2) (f m 2)) R:=by
 unfold S4_b;rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0u (f m) (coeff m R) (hf m hm))
lemma S4_q (G:S4_1 K) (d:ℕ):orderAtLeast G 0 d<->∀ m∈G.support,d<=m 0+m 1+m 2:=by
 have h0:bind₁ (fun i=>X i+C ((0:S4_7 K) i)) G=G:=by simp[bind₁_X_left]
 simp only[orderAtLeast,h0];constructor
 {intro h m hm;rw[← S4_a];by_contra a;push Not at a;exact (S4_j hm) (h m a)}
 {intro h m hm
  by_contra b
  have c:=h m (mem_support_iff.mpr b);rw[S4_a] at hm;omega}
lemma S4_0v (G H:S4_1 K) (a:orderAtLeast G 0 2) (c:transform G 0 2 H):H=S4_b (fun m=>S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)) G:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (2:Fin 3)));have b:bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) G=X 2^2*H:=by
  simpa[transform] using c
 rw[← b]
 have:=S4_0R id G (fun m hm=>(S4_q G 2).mp a m hm)
 simpa[S4_04] using this
lemma S4_0w {ι:Type*} (s:Finset ι) (f:ι->S4_1 K) (d:ℕ):(∑ i∈s,f i).homogeneousComponent d=∑ i∈s,(f i).homogeneousComponent d:=
 map_sum (homogeneousComponent d) f s
lemma S4_G (m:S4_5) (c:K) (d:ℕ):(monomial m c).homogeneousComponent d = if m 0+m 1+m 2=d then monomial m c else 0:=by
 ext n;rw[coeff_homogeneousComponent]
 by_cases hd:m 0+m 1+m 2=d
 {rw[if_pos hd,coeff_monomial]
  by_cases hnm:m=n
  {subst hnm;simp[S4_a,hd]}
  {simp[hnm]}}
 {rw[if_neg hd,coeff_zero,coeff_monomial];split_ifs with hdeg hnm
  {subst hnm;rw[S4_a] at hdeg;exact absurd hdeg hd}
  {rfl}
  {rfl}}
lemma S4_1h (R:S4_1 K) (hR:∀ m∈R.support,3<=m 0+m 1+m 2):R.homogeneousComponent 2=0:=by
 ext n;rw[coeff_homogeneousComponent,coeff_zero];split_ifs with hd
 {by_contra a;have:=hR n (mem_support_iff.mpr a);rw[S4_a] at hd;omega}
 {rfl}
lemma S4_N (G R:S4_1 K) (hG:G=X 0^2+R) (hR:∀ m∈R.support,2<=m 0+m 1+m 2): orderAtLeast G 0 2:=by
 rw[S4_q,hG];intro m hm
 rcases S4_s (hm) with h1|h2
 {have a:(X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1:=by
   rw[S4_3];simp
  rw[a] at h1
  have:=S4_w (h1);subst this;simp}
 {exact hR m h2}
lemma S4_0S (vc:ValCtx K L Res) (G R:S4_1 K) (hG:G=X 0^2+R) (hR:∀ m∈R.support,3<=m 0+m 1+m 2) (x:Fin 3->L) (q:(1:S4_2)<=vc.v (x 0)) (a:x 0≠0) (d:vc.v (x 0)<=vc.v (x 1)) (e:vc.v (x 0)<=vc.v (x 2)) (s:aeval x G=0): False:=by
 have p:=S4_N G R hG
  (fun m hm=>le_trans (by norm_num) (hR m hm))
 obtain ⟨Hx,r⟩:=S4_W G 0 0 p;let Rx:=S4_b (fun m=>S4_0 (m 0+m 1+m 2-2) (m 1) (m 2)) R;have w:Hx=1+Rx:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (0:Fin 3)));have h:bind₁ (fun j:Fin 3=>X 0*if j=0 then 1 else X j) G=X 0^2*Hx:=by
   simpa[transform] using r
  rw[← h,hG,map_add,map_pow,bind₁_X_right,if_pos rfl,mul_one,mul_add,mul_one];congr 1
  conv_lhs=>rw[as_sum R]
  rw[map_sum];dsimp only[Rx,S4_b];rw[Finset.mul_sum]
  exact sum_congr rfl (fun m hm =>
   S4_0t m (coeff m R) (le_trans (by norm_num) (hR m hm)))
 let y:Fin 3->L:=fun k=>if k=0 then x 0 else x k/x 0
 have b:∀ k,vc.isInt (y k):=fun k=>by
  rw[vc.isInt_iff]
  fin_cases k
  {exact le_trans (by decide:(0:S4_2)<=1) q}
  {exact S4_B vc a d}
  {exact S4_B vc a e}
 have f:aeval y Hx=0:=by
  have g:y 0^2*aeval y Hx=0:=by
   have:=congrArg (aeval y) r
   rw[aeval_bind₁] at this;have t:(fun j=>aeval y (C ((0:S4_7 K) j)+X 0*if j=0 then 1 else X j))=x:=by
    ext j;fin_cases j<;>simp[y,mul_div_cancel₀ _ a]
   rw[t,s] at this;simpa using this.symm
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero 2 a)
 have c:(1:S4_2)<=vc.v (aeval y Rx):=
  S4_0p vc Rx y 1 0 0 1
   (by simpa[y] using q)
   (by simpa using (vc.isInt_iff _).mp (b 1))
   (by simpa using (vc.isInt_iff _).mp (b 2))
   (fun n hn=>by
    obtain ⟨m,hm,rfl⟩:=S4_03 _ R hn
    simp only[S4_g,S4_i,S4_h];have:=hR m hm;omega)
 exact S4_1d vc y b Hx Rx w f c
lemma S4_1i [IsAlgClosed K] (vc:ValCtx K L Res) (G:S4_1 K) (x:Fin 3->L) (hG:aeval x G=0) (hpd:∃ i,pd G x i≠0) (hj:∃ k,jPair vc.toDerivCtx x k≠0) (hA1:A1ConicProp.{u}) (α c d:K) (hc:c≠0) (h:orderAtLeast G 0 2) (t:G.homogeneousComponent 2 = X 0^2+C α*X 0*X 1+C c*X 1*X 2+C d*X 1^2) (hx:∀ k,(1:S4_2)<=vc.v (x k)):vc.isInt (omega vc.toDerivCtx G x):=by
 let σ:Fin 3->S4_1 K:=fun i =>
  if i=0 then X 0 else if i=1 then X 2 else X 1
 let G':=bind₁ σ G;let y:Fin 3->L:=fun i=>if i=0 then x 0 else if i=1 then x 2 else x 1
 have w:(fun r=>aeval y (σ r))=x:=(by ext r;fin_cases r<;>simp[σ,y])
 have p:det3 (fun r s=>pderiv s (σ r))=C (-1):=(by simp[det3,σ,pderiv_X])
 refine S4_F vc σ G G' (-1) (by norm_num) rfl p x y w hG hpd hj ?_
 intro hG' hpd' hj';have j:∀ (m:S4_5) (a:K),bind₁ σ (monomial m a) =
  monomial (S4_0 (m 0) (m 2) (m 1)) a:=fun m a=>by
  rw[S4_3,S4_3,S4_g,S4_i,S4_h];simp[σ];ring
 have g:orderAtLeast G' 0 2:=by
  rw[S4_q] at h ⊢;intro n hn;have b:G'=S4_b (fun m=>S4_0 (m 0) (m 2) (m 1)) G:=by
   change bind₁ σ G=S4_b _ G
   conv_lhs=>rw[as_sum G]
   rw[map_sum];dsimp only[S4_b];exact sum_congr rfl (fun m _=>j m (coeff m G))
  rw[b] at hn;obtain ⟨m,hm,rfl⟩:=S4_03 _ G hn;simp only[S4_g,S4_i,S4_h]
  have:=h m hm;omega
 have q:G'.homogeneousComponent 2 =
  X 0^2+C α*X 0*X 2+C c*X 1*X 2+C d*X 2^2:=by
  have f:(bind₁ σ G).homogeneousComponent 2=bind₁ σ (G.homogeneousComponent 2):=by
   conv_lhs=>rw[as_sum G]
   conv_rhs=>rw[as_sum G]
   rw[map_sum,S4_0w,S4_0w,map_sum];refine sum_congr rfl (fun m _=>?_)
   rw[S4_G,j m (coeff m G),S4_G,
    S4_g,S4_i,S4_h]
   by_cases h1:m 0+m 1+m 2=2
   {have h2:m 0+m 2+m 1=2:=by omega
    simp[h1,h2,j m (coeff m G)]}
   {have h2:m 0+m 2+m 1≠2:=by omega
    simp[h1,h2]}
  rw[show G'=bind₁ σ G from rfl,f,t];simp[σ];ring
 have e:∀ k,(1:S4_2)<=vc.v (y k):=fun k=>by
  fin_cases k
  {exact hx 0}
  {exact hx 2}
  {exact hx 1}
 exact hA1 vc G' α c d hc g q y e hG' hpd' hj'
lemma S4_05 [IsAlgClosed K] (vc:ValCtx K L Res) (G R:S4_1 K) (β γ δ r:K) (hG:G=X 0^2+C β*X 1^2*X 2+C γ*X 1*X 2+C δ*X 2+R) (hR:∀ m∈R.support,1<=m 2/\(m 2=1->1<=m 0)) (v5:β*r^2+γ*r+δ=0) (v1:2*β*r+γ≠0) (hA1:A1ConicProp.{u}) (x:Fin 3->L) (vn:(1:S4_2)<=vc.v (x 0)) (vj:(1:S4_2)<=vc.v (x 1-algebraMap K L r)) (ve:(1:S4_2)<=vc.v (x 2)) (vm:aeval x G=0) (hpd:∃ i,pd G x i≠0) (hj:∃ k,jPair vc.toDerivCtx x k≠0):vc.isInt (omega vc.toDerivCtx G x):=by
 let Φ:Fin 3->S4_1 K:=fun i=>if i=1 then X 1+C r else X i
 let y:Fin 3->L:=fun i=>if i=1 then x 1-algebraMap K L r else x i
 have vg:(fun i=>aeval y (Φ i))=x:=(by ext i;fin_cases i<;>simp[Φ,y])
 have v8:det3 (fun i s=>pderiv s (Φ i))=C 1:=(by simp[det3,Φ,pderiv_X])
 refine S4_F vc Φ G (bind₁ Φ G) 1 one_ne_zero rfl v8 x y vg vm hpd hj ?_
 intro hG' hpd' hj';have t:∀ n∈(bind₁ Φ R).support,1<=n 2/\(n 2=1->1<=n 0):=by
  intro n hn;rw[as_sum R,map_sum] at hn;obtain ⟨m,hm,va⟩:=S4_E (hn);have c:∀ (p q:S4_1 K) (f:(S4_5)->ℕ) (a b:ℕ),
   (∀ u∈p.support,a<=f u)->(∀ v∈q.support,b<=f v) ->
   (∀ u v,f (u+v)=f u+f v) ->
   ∀ w∈(p*q).support,a+b<=f w:=by
   intro p q f a b hp hq hadd w hw;obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul p q hw);rw[hadd];exact add_le_add (hp u hu) (hq v hv)
  have z:∀ (k:Fin 3) (e:ℕ) (j:Fin 3),
   ∀ w∈(X k^e:S4_1 K).support,(if k=j then e else 0)<=w j:=by
   intro k e j w hw;have hx:(X k^e:S4_1 K)=monomial (Finsupp.single k e) 1:=by
    rw[S4_3];fin_cases k<;>simp
   rw[hx] at hw
   have:=S4_w (hw)
   subst this
   by_cases hkj:k=j
   {subst hkj;simp}
   {simp[hkj,Finsupp.single_eq_of_ne (Ne.symm hkj)]}
  have vi:bind₁ Φ (monomial m (coeff m R)) =
   (C (coeff m R)*(X 1+C r)^(m 1))*(X 0^(m 0))*(X 2^(m 2)):=by
   rw[S4_3];simp[Φ];ring
  rw[vi] at va;have v0:=hR m hm;have v4:m 0<=n 0:=by
   have:=c _ _ (fun u=>u 0) (0+m 0) 0
    (c _ _ (fun u=>u 0) 0 (m 0) (fun _ _=>Nat.zero_le _)
     (fun w hw=>by simpa using z 0 (m 0) 0 w hw) (fun _ _=>rfl))
    (fun w hw=>by simpa using z 2 (m 2) 0 w hw) (fun _ _=>rfl) n va
   omega
  have v6:m 2<=n 2:=by
   have:=c _ _ (fun u=>u 2) 0 (m 2)
    (fun _ _=>Nat.zero_le _)
    (fun w hw=>by simpa using z 2 (m 2) 2 w hw) (fun _ _=>rfl) n va
   omega
  exact ⟨le_trans v0.1 v6,fun hn2=>by
   have vk:m 2=1:=by omega
   exact le_trans (v0.2 vk) v4⟩
 have g:bind₁ Φ G =
  X 0^2+C β*X 1^2*X 2+C (2*β*r+γ)*X 1*X 2+bind₁ Φ R:=by
  rw[hG]
  simp only[map_add,map_mul,map_pow,bind₁_C_right,bind₁_X_right,Φ,
   ↓reduceIte,Fin.reduceEq]
  have vd:(C (β*r^2+γ*r+δ):S4_1 K)=0:=by rw[v5];simp
  simp only[map_add,map_mul,map_pow] at vd;rw[show (C 2:S4_1 K)=2 from map_ofNat C 2];linear_combination vd*X 2
 have v7:orderAtLeast (bind₁ Φ G) 0 2:=by
  rw[S4_q,g];intro n hn
  rcases S4_s (hn) with h1|h2
  {rcases S4_s (h1) with h11|h12
   {rcases S4_s (h11) with h111|h112
    {have vl:(X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1:=by
      rw[S4_3];simp
     rw[vl] at h111
     have:=S4_w (h111);subst this;simp}
    {have v2:C β*X 1^2*X 2=monomial (S4_0 0 2 1) β:=by
      rw[S4_3];simp
     rw[v2] at h112
     have:=S4_w (h112);subst this;simp}}
   {have v2:C (2*β*r+γ)*X 1*X 2=monomial (S4_0 0 1 1) (2*β*r+γ):=by
     rw[S4_3];simp
    rw[v2] at h12
    have:=S4_w (h12);subst this;simp}}
  {have:=t n h2
   by_cases h21:n 2=1
   {have:=this.2 h21;omega}
   {omega}}
 let α:K:=coeff (S4_0 1 0 1) (bind₁ Φ R);let d:K:=coeff (S4_0 0 0 2) (bind₁ Φ R);have vb:(bind₁ Φ G).homogeneousComponent 2 =
  X 0^2+C α*X 0*X 2+C (2*β*r+γ)*X 1*X 2+C d*X 2^2:=by
  rw[g,map_add,map_add,map_add];have hA:(X (0:Fin 3)^2:S4_1 K).homogeneousComponent 2=X 0^2:=by
   rw[show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
    rw[S4_3];simp,S4_G];simp
  have hB:(C β*X 1^2*X 2:S4_1 K).homogeneousComponent 2=0:=by
   rw[show (C β*X 1^2*X 2:S4_1 K)=monomial (S4_0 0 2 1) β by
    rw[S4_3];simp,S4_G];simp
  have hC:(C (2*β*r+γ)*X 1*X 2:S4_1 K).homogeneousComponent 2 =
   C (2*β*r+γ)*X 1*X 2:=by
   rw[show (C (2*β*r+γ)*X 1*X 2:S4_1 K) =
    monomial (S4_0 0 1 1) (2*β*r+γ) by rw[S4_3];simp,
    S4_G];simp
  have vf:(bind₁ Φ R).homogeneousComponent 2=C α*X 0*X 2+C d*X 2^2:=by
   ext n
   rw[coeff_homogeneousComponent,
    show (C α*X 0*X 2:S4_1 K)=monomial (S4_0 1 0 1) α by
     rw[S4_3];simp,
    show (C d*X 2^2:S4_1 K)=monomial (S4_0 0 0 2) d by
     rw[S4_3];simp,
    coeff_add,coeff_monomial,coeff_monomial]
   by_cases hd:Finsupp.degree n=2
   {rw[if_pos hd];rw[S4_a] at hd
    by_cases h1:S4_0 1 0 1=n
    {subst h1
     have v9:S4_0 0 0 2≠S4_0 1 0 1:=fun h=>by
      have:=S4_8 0 h;simp at this
     rw[if_pos rfl,if_neg v9,add_zero]}
    {by_cases h2:S4_0 0 0 2=n
     {subst h2;rw[if_neg h1,if_pos rfl,zero_add]}
     {rw[if_neg h1,if_neg h2,add_zero]
      by_contra vh
      have ⟨hn2,hn0⟩:=t n (mem_support_iff.mpr vh)
      by_cases h21:n 2=1
      {exact h1 (by rw[S4_c n,show n 0=1 by have:=hn0 h21;omega,
        show n 1=0 by omega,h21])}
      {exact h2 (by rw[S4_c n,show n 0=0 by omega,
        show n 1=0 by omega,show n 2=2 by omega])}}}}
   {rw[if_neg hd,if_neg (fun h=>hd (by rw[← h,S4_a];simp)),
     if_neg (fun h=>hd (by rw[← h,S4_a];simp)),add_zero]}
  rw[hA,hB,hC,vf];ring
 have v3:∀ k,(1:S4_2)<=vc.v (y k):=fun k=>by
  fin_cases k
  {exact vn}
  {exact vj}
  {exact ve}
 exact hA1 vc (bind₁ Φ G) α (2*β*r+γ) d v1 v7 vb y v3 hG' hpd' hj'
lemma S4_0T [IsAlgClosed K] (α d:K):∃ r₁ r₂:K,∀ (a b:S4_1 K),a^2+C α*a*b+C d*b^2=(a-C r₁*b)*(a-C r₂*b):=by
 let p:Polynomial K:=Polynomial.X^2+Polynomial.C α*Polynomial.X+Polynomial.C d;have e:p.degree=2:=by
  have h1:(Polynomial.X^2:Polynomial K).degree=2:=Polynomial.degree_X_pow 2;have h2:(Polynomial.C α*Polynomial.X+Polynomial.C d:Polynomial K).degree<2:=by
   refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
   {exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le α) (by decide)}
   {exact lt_of_le_of_lt (Polynomial.degree_C_le) (by decide)}
  rw[show p=Polynomial.X^2+(Polynomial.C α*Polynomial.X+Polynomial.C d) by ring,
   Polynomial.degree_add_eq_left_of_degree_lt (by rw[h1];exact h2),h1]
 have hdeg:p.degree≠0:=by rw[e];decide
 obtain ⟨r₁,f⟩:=IsAlgClosed.exists_root p hdeg;have c:r₁^2+α*r₁+d=0:=by simpa[p,Polynomial.IsRoot] using f
 refine ⟨r₁,-α - r₁,fun a b=>?_⟩
 have g:(C α:S4_1 K)=-C r₁ - C (-α - r₁):=(by rw[← map_neg,← map_sub];congr 1;ring)
 have hd:(C d:S4_1 K)=C r₁*C (-α - r₁):=(by rw[← map_mul];congr 1;linear_combination c)
 rw[g,hd];ring
lemma S4_1j [IsAlgClosed K] (b a μ:K) (hb:b≠0):∃ r₁ r₂:K,(b*r₁^2+a*r₁+μ=0)/\(b*r₂^2+a*r₂+μ=0) /\ (a=-b*(r₁+r₂))/\(μ=b*r₁*r₂) /\ ∀ t:S4_1 K,C b*t^2+C a*t+C μ=C b*(t-C r₁)*(t-C r₂):=by
 obtain ⟨r₁,r₂,h⟩:=S4_0T (a/b) (μ / b);have c:∀ t:S4_1 K,
  C b*t^2+C a*t+C μ=C b*(t-C r₁)*(t-C r₂):=fun t=>by
  have h1:=h t 1;simp only[mul_one,one_pow] at h1
  calc
   C b*t^2+C a*t+C μ
    = C b*(t^2+C (a/b)*t+C (μ / b)):=by
     simp only[mul_add,← mul_assoc,← map_mul,mul_div_cancel₀ _ hb]
   _ = C b*((t-C r₁)*(t-C r₂)):=by rw[h1]
   _ = C b*(t-C r₁)*(t-C r₂):=by ring
 have e:∀ u:K,b*u^2+a*u+μ=b*(u-r₁)*(u-r₂):=fun u=>by
  have:=congrArg (eval (fun _:Fin 3=>u)) (c (X 0))
  simpa using this
 have f:μ=b*r₁*r₂:=by simpa using e 0
 have d:a=-b*(r₁+r₂):=(by have h1:=e 1;linear_combination h1-f)
 exact ⟨r₁,r₂,by simp[e r₁],by simp[e r₂],d,f,c⟩
lemma S4_1k [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (G R:S4_1 K) (a c':K) (p q:ℕ) (h:3<=p+q) (ha:a≠0) (hG:G=X 0^2+C a*X 1*X 2+C c'*X 1^p*X 2^q+R) (hR:∀ n∈R.support,3<=n 0+n 1+n 2) (w:Fin 3->L) (hw:∀ k,(1:S4_2)<=vc.v (w k)) (c:aeval w G=0) (b:∃ r,pd G w r≠0) (d:∃ k,jPair vc.toDerivCtx w k≠0):vc.isInt (omega vc.toDerivCtx G w):=by
 have e:=S4_N G (C a*X 1*X 2+C c'*X 1^p*X 2^q+R)
  (by rw[hG];ring) (fun n hn=>by
  rcases S4_s (hn) with h1|h2
  {rcases S4_s (h1) with h11|h12
   {have ⟨h0',h1',h2'⟩:=S4_S a 1 1 n (by simpa only[pow_one] using h11);omega}
   {have ⟨h0',h1',h2'⟩:=S4_S c' p q n h12;omega}}
  {exact le_trans (by norm_num) (hR n h2)})
 have f:G.homogeneousComponent 2 =
  X 0^2+C 0*X 0*X 1+C a*X 1*X 2+C 0*X 1^2:=by
  rw[hG,map_add,map_add,map_add,S4_1h R hR,
   show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
    rw[S4_3];simp,
   show (C a*X 1*X 2:S4_1 K)=monomial (S4_0 0 1 1) a by
    rw[S4_3];simp,
   show (C c'*X 1^p*X 2^q:S4_1 K)=monomial (S4_0 0 p q) c' by
    rw[S4_3];simp,
   S4_G,S4_G,S4_G]
  have g:0+p+q≠2:=by omega
  simp only[S4_g,S4_i,S4_h,show 2+0+0=2 by omega,
   g,↓reduceIte,add_zero,map_zero,zero_mul]
 exact S4_1i vc G w c b d hA1 0 a 0 ha e f hw
lemma S4_d {P Q:S4_1 K} {p:(S4_5)->Prop} (hP:∀ n∈P.support,p n) (hQ:∀ n∈Q.support,p n):∀ n∈(P+Q).support,p n:=
 fun n hn=>(S4_s (hn)).elim (hP n) (hQ n)
lemma S4_y {p:(S4_5)->Prop} (v:K) (b c:ℕ) (h:p (S4_0 0 b c)):∀ n∈(C v*X 1^b*X 2^c:S4_1 K).support,p n:=by
 intro n hn;have ⟨h0,h1,h2⟩:=S4_S v b c n hn;rwa[S4_c n,h0,h1,h2]
lemma S4_0g {p:(S4_5)->Prop} (v:K) (h:p (S4_0 0 1 1)):∀ n∈(C v*X 1*X 2:S4_1 K).support,p n:=by
 simpa only[pow_one] using S4_y v 1 1 h
lemma S4_C {p:(S4_5)->Prop} (v:K) (c:ℕ) (h:p (S4_0 0 1 c)):∀ n∈(C v*X 1*X 2^c:S4_1 K).support,p n:=by
 simpa only[pow_one] using S4_y v 1 c h
lemma S4_t {p:(S4_5)->Prop} (v:K) (b:ℕ) (h:p (S4_0 0 b 1)):∀ n∈(C v*X 1^b*X 2:S4_1 K).support,p n:=by
 simpa only[pow_one] using S4_y v b 1 h
lemma S4_0x {p:(S4_5)->Prop} (v:K) (b:ℕ) (h:p (S4_0 0 b 0)):∀ n∈(C v*X 1^b:S4_1 K).support,p n:=by
 simpa only[pow_zero,mul_one] using S4_y v b 0 h
lemma S4_O {p:(S4_5)->Prop} (v:K) (c:ℕ) (h:p (S4_0 0 0 c)):∀ n∈(C v*X 2^c:S4_1 K).support,p n:=by
 simpa only[pow_zero,mul_one] using S4_y v 0 c h
lemma S4_m {p:(S4_5)->Prop} (f:(S4_5)->(S4_5)) (R:S4_1 K) (h:∀ m∈R.support,p (f m)): ∀ n∈(S4_b f R).support,p n:=by
 intro n hn;obtain ⟨m,hm,rfl⟩:=S4_03 f R hn;exact h m hm
lemma S4_0y :(X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1:=by
 rw[S4_3];simp
lemma S4_P (vc:ValCtx K L Res) (G R:S4_1 K) (u:Fin 3->L) (hu0:vc.isInt (u 0)) (hu1:vc.isInt (u 1)) (hu2:(1:S4_2)<=vc.v (u 2)) (hG:G=X 0^2+R) (hR:∀ n∈R.support,1<=n 2) (hae:aeval u G=0):(1:S4_2)<=vc.v (u 0):=
 S4_0K vc u
  (fun k=>by fin_cases k;exact hu0;exact hu1;exact S4_M vc hu2)
  G R hG hae
  (S4_0p vc R u 0 0 1 1
   (by simpa using (vc.isInt_iff _).mp hu0)
   (by simpa using (vc.isInt_iff _).mp hu1)
   (by simpa using hu2) (fun n hn=>by have:=hR n hn;omega))
lemma S4_0h (vc:ValCtx K L Res) (G R:S4_1 K) (u:Fin 3->L) (hu0:vc.isInt (u 0)) (hu1:(1:S4_2)<=vc.v (u 1)) (hu2:(1:S4_2)<=vc.v (u 2)) (hG:G=X 0^2+R) (hR:∀ n∈R.support,1<=n 1+n 2) (hae:aeval u G=0):(1:S4_2)<=vc.v (u 0):=
 S4_0K vc u
  (fun k=>by fin_cases k;exact hu0;exact S4_M vc hu1;exact S4_M vc hu2)
  G R hG hae
  (S4_0p vc R u 0 1 1 1
   (by simpa using (vc.isInt_iff _).mp hu0)
   (by simpa using hu1) (by simpa using hu2) (fun n hn=>by have:=hR n hn;omega))
lemma S4_H (G H Q Q' R:S4_1 K) (f g:(S4_5)->(S4_5)) (hG:G=X 0^2+Q+S4_b f R) (a:transform G 0 1 H) (hQ:bind₁ (fun j:Fin 3=>X 1*if j=1 then 1 else X j) Q=X 1^2*Q') (hf:∀ m∈R.support,2<=f m 0+f m 1+f m 2) (hg:∀ m∈R.support,S4_0 (f m 0) (f m 0+f m 1+f m 2-2) (f m 2)=g m):H=X 0^2+Q'+S4_b g R:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (1:Fin 3)));have ht:bind₁ (fun j:Fin 3=>X 1*if j=1 then 1 else X j) G=X 1^2*H:=by
  simpa[transform] using a
 rw[← ht,hG,map_add,map_add,hQ,S4_1g f R hf,
  S4_0Q _ g R hg]
 simp[map_pow,bind₁_X_right];ring
lemma S4_I (G H Q Q' R:S4_1 K) (f g:(S4_5)->(S4_5)) (hG:G=X 0^2+Q+S4_b f R) (a:transform G 0 2 H) (hQ:bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) Q=X 2^2*Q') (hf:∀ m∈R.support,2<=f m 0+f m 1+f m 2) (hg:∀ m∈R.support,S4_0 (f m 0) (f m 1) (f m 0+f m 1+f m 2-2)=g m):H=X 0^2+Q'+S4_b g R:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (2:Fin 3)));have ht:bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) G=X 2^2*H:=by
  simpa[transform] using a
 rw[← ht,hG,map_add,map_add,hQ,S4_0R f R hf,
  S4_0Q _ g R hg]
 simp[map_pow,bind₁_X_right];ring
lemma S4_Q (vc:ValCtx K L Res) (G R:S4_1 K) (hG:G=X 0^2+R) (hR:∀ n∈R.support,3<=n 0+n 1+n 2) (x:Fin 3->L) (hx:∀ k,(1:S4_2)<=vc.v (x k)) (g:∃ k,x k≠0) (c:aeval x G=0) (hpd:∃ r,pd G x r≠0) (hj:∃ k,jPair vc.toDerivCtx x k≠0) (hY:∀ (H:S4_1 K) (_:transform G 0 1 H) (w:Fin 3->L),vc.isInt (w 0)->(1:S4_2)<=vc.v (w 1)->(1:S4_2)<=vc.v (w 2) -> w 1≠0->(∀ k,vc.isInt (w k)) -> aeval w H=0->(∃ r,pd H w r≠0)->(∃ k,jPair vc.toDerivCtx w k≠0) -> vc.isInt (omega vc.toDerivCtx H w)) (hZ:∀ (H:S4_1 K) (_:transform G 0 2 H) (w:Fin 3->L),vc.isInt (w 0)->vc.isInt (w 1)->(1:S4_2)<=vc.v (w 2) -> w 2≠0->(∀ k,vc.isInt (w k)) -> aeval w H=0->(∃ r,pd H w r≠0)->(∃ k,jPair vc.toDerivCtx w k≠0) -> vc.isInt (omega vc.toDerivCtx H w)):vc.isInt (omega vc.toDerivCtx G x):=by
 have ho:=S4_N G R hG (fun n hn=>le_trans (by norm_num) (hR n hn))
 rcases S4_0O vc x g with
  ⟨h0n,h01,h02⟩|⟨h1n,h12,h10⟩|⟨h2n,h21,h20⟩
 {exact False.elim (S4_0S vc G R hG hR x (hx 0) h0n h01 h02 c)}
 {obtain ⟨H,b⟩:=S4_W G 0 1 ho;let w:Fin 3->L:=fun k=>if k=1 then x 1 else x k/x 1
  have a:=(vc.isInt_iff _).mpr (S4_B vc h1n h10);have f:(1:S4_2)<=vc.v (w 2):=S4_0G vc h1n h12;have d:∀ k,vc.isInt (w k):=fun k=>by
   fin_cases k;exact a;exact S4_M vc (hx 1);exact S4_M vc f
  exact S4_V vc G H 0 1 b x w h1n
   (by ext j;fin_cases j<;>simp[w,mul_div_cancel₀ _ h1n]) c hpd hj
   (hY H b w a (hx 1) f h1n d)}
 {obtain ⟨H,b⟩:=S4_W G 0 2 ho;let w:Fin 3->L:=fun k=>if k=2 then x 2 else x k/x 2
  have a:=(vc.isInt_iff _).mpr (S4_B vc h2n h20);have e:=(vc.isInt_iff _).mpr (S4_B vc h2n h21);have d:∀ k,vc.isInt (w k):=fun k=>by
   fin_cases k;exact a;exact e;exact S4_M vc (hx 2)
  exact S4_V vc G H 0 2 b x w h2n
   (by ext j;fin_cases j<;>simp[w,mul_div_cancel₀ _ h2n]) c hpd hj
   (hZ H b w a e (hx 2) h2n d)}
lemma S4_0i [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (P R:S4_1 K) (a c:K) (p q:ℕ) (d:3<=p+q) (ha:a≠0) (hP:P=X 0^2+C a*X 1*X 2+C c*X 1^p*X 2^q+R) (hR:∀ n∈R.support,1<=n 1+n 2/\3<=n 0+n 1+n 2) (w:Fin 3->L) (e:vc.isInt (w 0)) (g:(1:S4_2)<=vc.v (w 1)) (f:(1:S4_2)<=vc.v (w 2)) (b:aeval w P=0) (hpd:∃ r,pd P w r≠0) (hj:∃ k,jPair vc.toDerivCtx w k≠0):vc.isInt (omega vc.toDerivCtx P w):=by
 have h0:=S4_0h vc P _ w e g f (by rw[hP];ring)
  (S4_d (S4_d (S4_0g a (by simp))
   (S4_y c p q (by simp;omega))) (fun n hn=>(hR n hn).1)) b
 exact S4_1k vc hA1 P R a c p q d ha hP (fun n hn=>(hR n hn).2) w
  (fun k=>by fin_cases k<;>assumption) b hpd hj
lemma S4_0U (vc:ValCtx K L Res) (P Q R:S4_1 K) (a:K) (ha:a≠0) (hP:P=X 0^2+C a*X 1+Q+R) (hQ:∀ n∈Q.support,1<=n 1+n 2/\2<=n 0+n 1+n 2) (hR:∀ n∈R.support,1<=n 1+n 2/\2<=n 0+n 1+n 2) (w:Fin 3->L) (d:vc.isInt (w 0)) (f:(1:S4_2)<=vc.v (w 1)) (e:(1:S4_2)<=vc.v (w 2)) (c:∀ k,vc.isInt (w k)) (b:aeval w P=0): vc.isInt (omega vc.toDerivCtx P w):=by
 have h0:=S4_0h vc P (C a*X 1+Q+R) w d f e (by rw[hP];ring)
  (S4_d (S4_d (by simpa only[pow_one] using S4_0x (p:=fun n=>1<=n 1+n 2) a 1 (by simp)) (fun n hn=>(hQ n hn).1))
   (fun n hn=>(hR n hn).1)) b
 refine S4_0c vc P w c b (i:=1) ?_
 have hpd:pderiv 1 P=C a+pderiv 1 (Q+R):=by rw[hP,add_assoc];simp[pderiv_X]
 rw[hpd,map_add,S4_x,
  S4_1f vc w c 1 (Q+R) (fun k=>by fin_cases k<;>assumption)
   (S4_d (fun n hn=>(hQ n hn).2) (fun n hn=>(hR n hn).2)),add_zero]
 exact S4_A ha
lemma S4_R (vc:ValCtx K L Res) (P Q Q' R:S4_1 K) (hP:P=X 0^2+Q+R) (a:pderiv 2 Q=Q') (hQ:∀ n∈Q.support,1<=n 2) (hR:∀ n∈R.support,1<=n 2/\(n 2=1->1<=n 0)) (w:Fin 3->L) (e:vc.isInt (w 0)) (f:vc.isInt (w 1)) (c:(1:S4_2)<=vc.v (w 2)) (b:∀ k,vc.isInt (w k)) (d:aeval w P=0) (g:vc.resEval w b Q'≠0):vc.isInt (omega vc.toDerivCtx P w):=by
 have h0:=S4_P vc P _ w e f c (by rw[hP];ring)
  (S4_d hQ (fun n hn=>(hR n hn).1)) d
 refine S4_0c vc P w b d (i:=2) ?_
 have hpd:pderiv 2 P=Q'+pderiv 2 R:=by rw[hP];simp[pderiv_X,a]
 rw[hpd,map_add,S4_1e vc w b R h0 c hR,add_zero];exact g
lemma S4_0V [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (P R:S4_1 K) (a c:K) (ha:a≠0) (hc:c≠0) (hP:P=X 0^2+(C a*X 1^2*X 2+C c*X 1*X 2)+R) (hR:∀ n∈R.support,1<=n 2/\(n 2=1->1<=n 0)) (w:Fin 3->L) (f:vc.isInt (w 0)) (h:vc.isInt (w 1)) (d:(1:S4_2)<=vc.v (w 2)) (b:∀ k,vc.isInt (w k)) (e:aeval w P=0) (hpd:∃ r,pd P w r≠0) (hj:∃ k,jPair vc.toDerivCtx w k≠0):vc.isInt (omega vc.toDerivCtx P w):=by
 have hQ:∀ n∈(C a*X 1^2*X 2+C c*X 1*X 2:S4_1 K).support,1<=n 2:=
  S4_d (S4_t a 2 (by simp)) (S4_0g c (by simp))
 have h0:=S4_P vc P _ w f h d (by rw[hP];ring) (S4_d hQ (fun n hn=>(hR n hn).1)) e;have g:P=X 0^2+C a*X 1^2*X 2+C c*X 1*X 2+C 0*X 2+R:=by rw[hP];simp;ring
 by_cases h1:vc.resEval w b (X 1)=0
 {exact S4_05 vc P R a c 0 0 g hR (by simp) (by simpa using hc)
   hA1 w h0 (by simpa using S4_01 vc w b 1 h1) d e hpd hj}
 {by_cases h2:algebraMap K Res a*vc.resEval w b (X 1)+algebraMap K Res c=0
  {let r:K:=-c/a
   have j:vc.resEval w b (X 1)=algebraMap K Res r:=by
    apply mul_left_cancel₀ (S4_A ha);rw[← map_mul,show a*r=-c by simp[r,mul_div_cancel₀ _ ha],map_neg];linear_combination h2
   exact S4_05 vc P R a c 0 r g hR
    (by dsimp only[r];field_simp[ha];ring)
    (by rw[show 2*a*r+c=-c by dsimp only[r];field_simp[ha];ring];exact neg_ne_zero.mpr hc)
    hA1 w h0 (S4_02 vc w b 1 r j) d e hpd hj}
  {refine S4_R vc P _ (C a*X 1^2+C c*X 1) R hP (by simp[pderiv_X]) hQ hR w f h d b e ?_
   rw[map_add,map_mul,map_pow,map_mul,S4_x,S4_x,
    show algebraMap K Res a*vc.resEval w b (X 1)^2+algebraMap K Res c*vc.resEval w b (X 1) =
     vc.resEval w b (X 1)*(algebraMap K Res a*vc.resEval w b (X 1)+algebraMap K Res c) by ring]
   exact mul_ne_zero h1 h2}}
lemma S4_1l [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (P R:S4_1 K) (c μ:K) (hc:c≠0) (hP:P=X 0^2+(C c*X 1*X 2+C μ*X 2)+R) (hR:∀ n∈R.support,1<=n 2/\(n 2=1->1<=n 0)) (w:Fin 3->L) (e:vc.isInt (w 0)) (f:vc.isInt (w 1)) (b:(1:S4_2)<=vc.v (w 2)) (a:∀ k,vc.isInt (w k)) (d:aeval w P=0) (hpd:∃ r,pd P w r≠0) (hj:∃ k,jPair vc.toDerivCtx w k≠0):vc.isInt (omega vc.toDerivCtx P w):=by
 have hQ:∀ n∈(C c*X 1*X 2+C μ*X 2:S4_1 K).support,1<=n 2:=
  S4_d (S4_0g c (by simp)) (by simpa only[pow_one] using S4_O μ 1 (by simp))
 have h0:=S4_P vc P _ w e f b (by rw[hP];ring) (S4_d hQ (fun n hn=>(hR n hn).1)) d
 by_cases hr:algebraMap K Res c*vc.resEval w a (X 1)+algebraMap K Res μ=0
 {let r:K:=-μ / c
  have g:vc.resEval w a (X 1)=algebraMap K Res r:=by
   apply mul_left_cancel₀ (S4_A hc);rw[← map_mul,show c*r=-μ by simp[r,mul_div_cancel₀ _ hc],map_neg];linear_combination hr
  exact S4_05 vc P R 0 c μ r (by rw[hP];simp;ring) hR
   (by simp[r,mul_div_cancel₀ _ hc]) (by simp[hc])
   hA1 w h0 (S4_02 vc w a 1 r g) b d hpd hj}
 {exact S4_R vc P _ (C c*X 1+C μ) R hP (by simp[pderiv_X]) hQ hR w e f b a d
   (by simpa[S4_x] using hr)}
noncomputable def S4_X (m:S4_5):=S4_0 (m 0) (m 0+m 1+m 2-2) (m 2)
noncomputable def S4_f (m:S4_5):=S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)
noncomputable def S4_k (m:S4_5):=S4_0 (m 0) (2*m 0+2*m 1+m 2-4) (m 0+m 1+m 2-2)
noncomputable def S4_o (m:S4_5):=S4_0 (m 0) (m 1) (2*m 0+2*m 1+m 2-4)
noncomputable def S4_J (m:S4_5):=S4_0 (m 0) (4*m 0+3*m 1+2*m 2-8) (m 0+m 1+m 2-2)
noncomputable def S4_n (m:S4_5):=S4_0 (m 0) (2*m 0+2*m 1+m 2-4) (4*m 0+3*m 1+2*m 2-8)
theorem S4_1m [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (G:S4_1 K) (a b:K) (R:S4_1 K) (ha:a≠0) (d:b≠0) (hG:G=X 0^2+C a*X 1^3+C b*X 1*X 2^3+R) (hR:∀ m∈R.support,19<=9*m 0+6*m 1+4*m 2) (x:Fin 3->L) (hx:∀ k,(1:S4_2)<=vc.v (x k)) (v7:aeval x G=0) (hpd:∃ i:Fin 3,pd G x i≠0) (hj:∃ k:Fin 3,jPair vc.toDerivCtx x k≠0):vc.isInt (omega vc.toDerivCtx G x):=by
 have p:∀ m∈R.support,3<=m 0+m 1+m 2:=fun m hm=>by have:=hR m hm;omega
 have c:∀ m∈(C a*X 1^3+C b*X 1*X 2^3+R).support,3<=m 0+m 1+m 2:=
  S4_d (S4_d (S4_0x a 3 (by simp)) (S4_C b 3 (by simp))) p
 have v6:=S4_N G _ (by rw[hG];ring) (fun m hm=>le_trans (by norm_num) (c m hm));refine S4_Q vc G _ (by rw[hG];ring) c x hx (S4_0M G v6 x hpd) v7 hpd hj ?_ ?_
 {intro HY htr y hy0 hy1 hy2 _ hyi hyae _ _
  have v8:=S4_H G HY (C a*X 1^3+C b*X 1*X 2^3) (C a*X 1+C b*X 1^2*X 2^3) R id S4_X
   (by rw[S4_04,hG];ring) htr (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>le_trans (by norm_num) (p m hm)) (fun _ _=>rfl)
  exact S4_0U vc HY _ _ a ha (by rw[v8];ring)
   (S4_y b 2 3 (by simp))
   (S4_m S4_X R (fun m hm=>by simp[S4_X];have:=hR m hm;omega)) y hy0 hy1 hy2 hyi hyae}
 {intro H htr y hy0 hy1 hy2 hy2n hyi hyae hypd hyj
  have hH:=S4_I G H (C a*X 1^3+C b*X 1*X 2^3) (C a*X 1^3*X 2+C b*X 1*X 2^2) R id S4_f
   (by rw[S4_04,hG];ring) htr (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>le_trans (by norm_num) (p m hm)) (fun _ _=>rfl)
  have hQ:∀ n∈(C a*X 1^3*X 2+C b*X 1*X 2^2:S4_1 K).support,1<=n 2:=
   S4_d (S4_t a 3 (by simp)) (S4_C b 2 (by simp))
  have t:∀ n∈(S4_b S4_f R).support,1<=n 2/\(n 2=1->1<=n 0):=
   S4_m S4_f R (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
  by_cases hy10:vc.resEval y hyi (X 1)=0
  {have v3:=S4_P vc H _ y hy0 hy1 hy2 (by rw[hH];ring) (S4_d hQ (fun n hn=>(t n hn).1)) hyae
   have v1:=S4_01 vc y hyi 1 hy10;have v5:∀ n∈(C a*X 1^3*X 2+C b*X 1*X 2^2+S4_b S4_f R).support,3<=n 0+n 1+n 2:=
    S4_d (S4_d (S4_t a 3 (by simp)) (S4_C b 2 (by simp)))
     (S4_m S4_f R (fun m hm=>by simp[S4_f];have:=hR m hm;omega))
   refine S4_Q vc H _ (by rw[hH];ring) v5 y (fun k=>by
   fin_cases k<;>assumption) ⟨2,hy2n⟩ hyae hypd hyj ?_ ?_
   {intro LY htrLY u hu0 hu1 hu2 hu1n hui huae hupd huj
    have j:=S4_H H LY _ (C a*X 1^2*X 2+C b*X 1*X 2^2) R S4_f S4_k
     hH htrLY (by simp[map_mul,map_pow,bind₁_X_right];ring)
     (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
     (fun m hm=>by ext i;fin_cases i<;>simp[S4_f,S4_k]<;>have:=hR m hm<;>omega)
    have f:∀ n∈(C a*X 1^2*X 2+C b*X 1*X 2^2:S4_1 K).support,
     1<=n 1+n 2/\3<=n 0+n 1+n 2:=
     S4_d (S4_t a 2 (by simp)) (S4_C b 2 (by simp))
    have g:∀ n∈(S4_b S4_k R).support,1<=n 1+n 2/\3<=n 0+n 1+n 2:=
     S4_m S4_k R (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
    have v0:=S4_0h vc LY _ u hu0 hu1 hu2 (by rw[j];ring)
     (S4_d (fun n hn=>(f n hn).1) (fun n hn=>(g n hn).1)) huae
    refine S4_Q vc LY _ (by rw[j];ring)
     (S4_d (fun n hn=>(f n hn).2) (fun n hn=>(g n hn).2))
     u (fun k=>by
    fin_cases k<;>assumption) ⟨1,hu1n⟩ huae hupd huj ?_ ?_
    {intro MY htrMY w hw0 hw1 hw2 _ _ hwae hwpd hwj
     have v2:=S4_H LY MY _ (C a*X 1*X 2+C b*X 1*X 2^2) R S4_k S4_J
      j htrMY (by simp[map_mul,map_pow,bind₁_X_right];ring)
      (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
      (fun m hm=>by ext i;fin_cases i<;>simp[S4_k,S4_J]<;>have:=hR m hm<;>omega)
     exact S4_0i vc hA1 MY _ a b 1 2 (by omega) ha (by rw[v2];ring)
      (S4_m S4_J R (fun m hm=>by simp[S4_J];have:=hR m hm;omega))
      w hw0 hw1 hw2 hwae hwpd hwj}
    {intro Mz htrMz w hw0 hw1 hw2 _ hwi hwae hwpd hwj
     have v4:=S4_I LY Mz _ (C a*X 1^2*X 2+C b*X 1*X 2) R S4_k S4_n
      j htrMz (by simp[map_mul,map_pow,bind₁_X_right];ring)
      (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
      (fun m hm=>by ext i;fin_cases i<;>simp[S4_k,S4_n]<;>have:=hR m hm<;>omega)
     exact S4_0V vc hA1 Mz _ a b ha d v4
      (S4_m S4_n R (fun m hm=>by simp[S4_n];have:=hR m hm;omega))
      w hw0 hw1 hw2 hwi hwae hwpd hwj}}
   {intro L_ htrL u hu0 hu1 hu2 _ hui huae hupd huj
    have hL:=S4_I H L_ _ (C a*X 1^3*X 2^2+C b*X 1*X 2) R S4_f S4_o
     hH htrL (by simp[map_mul,map_pow,bind₁_X_right];ring)
     (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
     (fun m hm=>by ext i;fin_cases i<;>simp[S4_f,S4_o]<;>have:=hR m hm<;>omega)
    let RL:=S4_b S4_o R;let μ:=coeff (S4_0 0 0 5) R;have r:coeff (S4_0 0 0 1) RL=μ:=by
     dsimp only[RL,S4_b,μ];rw[coeff_sum,sum_eq_single (S4_0 0 0 5)]
     {rw[coeff_monomial,if_pos (by ext i;fin_cases i<;>simp[S4_o])]}
     {intro m hm hne;rw[coeff_monomial,if_neg];intro he;apply hne;have h0:=S4_8 0 he;have h1:=S4_8 1 he;have h2:=S4_8 2 he;simp[S4_o] at h0 h1 h2;have:=hR m hm;rw[S4_c m];simp[h0,h1,show m 2=5 by omega]}
     {intro hn;rw[S4_r hn];simp}
    have q:∀ n∈(RL-C μ*X 2).support,1<=n 2/\(n 2=1->1<=n 0):=by
     intro n hn;have h:=S4_j hn;have z:(C μ*X 2:S4_1 K)=monomial (S4_0 0 0 1) μ:=by
      rw[S4_3];simp
     have e:n≠S4_0 0 0 1:=fun he=>by
      subst he;apply h;rw[coeff_sub,r,z,coeff_monomial,if_pos rfl,sub_self]
     have s:n∈RL.support:=(by rw[mem_support_iff];intro hz;apply h;rw[coeff_sub,hz,z,coeff_monomial,if_neg (Ne.symm e),sub_self])
     obtain ⟨m,hm,rfl⟩:=S4_03 S4_o R s;simp only[S4_o,S4_g,S4_i,S4_h] at e ⊢
     have:=hR m hm
     refine ⟨by omega,fun h21=>?_⟩
     by_contra h0;push Not at h0
     have v9:m 0=0:=by omega
     exact e (by ext i;fin_cases i<;>simp<;>omega)
    exact S4_1l vc hA1 L_ (C a*X 1^3*X 2^2+(RL-C μ*X 2)) b μ d
     (by rw[hL];ring)
     (S4_d (S4_y a 3 2 (by simp)) q) u hu0 hu1 hu2 hui huae hupd huj}}
  {refine S4_R vc H _ (C a*X 1^3+C b*X 1*(2*X 2)) _ hH (by simp[pderiv_X]) hQ t y hy0 hy1 hy2 hyi hyae ?_
   simp only[map_add,map_mul,map_pow,map_ofNat,S4_x,
    S4_0a vc y hyi 2 hy2]
   simpa using mul_ne_zero (S4_A ha) (pow_ne_zero 3 hy10)}}
theorem S4_1n [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (G:S4_1 K) (a μ:K) (R:S4_1 K) (ha:a≠0) (p:μ≠0) (hG:G=X 0^2+C a*X 1^3+C μ*X 2^5+R) (hR:∀ m∈R.support,31<=15*m 0+10*m 1+6*m 2) (x:Fin 3->L) (hx:∀ k,(1:S4_2)<=vc.v (x k)) (v3:aeval x G=0) (hpd:∃ i:Fin 3,pd G x i≠0) (hj:∃ k:Fin 3,jPair vc.toDerivCtx x k≠0):vc.isInt (omega vc.toDerivCtx G x):=by
 have f:∀ m∈R.support,3<=m 0+m 1+m 2:=fun m hm=>by have:=hR m hm;omega
 have b:∀ m∈(C a*X 1^3+C μ*X 2^5+R).support,3<=m 0+m 1+m 2:=
  S4_d (S4_d (S4_0x a 3 (by simp)) (S4_O μ 5 (by simp))) f
 have v2:=S4_N G _ (by rw[hG];ring) (fun m hm=>le_trans (by norm_num) (b m hm));refine S4_Q vc G _ (by rw[hG];ring) b x hx (S4_0M G v2 x hpd) v3 hpd hj ?_ ?_
 {intro HY htr y hy0 hy1 hy2 _ hyi hyae _ _
  have v6:=S4_H G HY (C a*X 1^3+C μ*X 2^5) (C a*X 1+C μ*X 1^3*X 2^5) R id S4_X
   (by rw[S4_04,hG];ring) htr (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>le_trans (by norm_num) (f m hm)) (fun _ _=>rfl)
  exact S4_0U vc HY _ _ a ha (by rw[v6];ring)
   (S4_y μ 3 5 (by simp))
   (S4_m S4_X R (fun m hm=>by simp[S4_X];have:=hR m hm;omega)) y hy0 hy1 hy2 hyi hyae}
 {intro H htr y hy0 hy1 hy2 hy2n hyi hyae hypd hyj
  have hH:=S4_I G H (C a*X 1^3+C μ*X 2^5) (C a*X 1^3*X 2+C μ*X 2^3) R id S4_f
   (by rw[S4_04,hG];ring) htr (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>le_trans (by norm_num) (f m hm)) (fun _ _=>rfl)
  have hQ:∀ n∈(C a*X 1^3*X 2+C μ*X 2^3:S4_1 K).support,1<=n 2:=
   S4_d (S4_t a 3 (by simp)) (S4_O μ 3 (by simp))
  have j:∀ n∈(S4_b S4_f R).support,1<=n 2/\(n 2=1->1<=n 0):=
   S4_m S4_f R (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
  by_cases hy10:vc.resEval y hyi (X 1)=0
  {have v0:=S4_P vc H _ y hy0 hy1 hy2 (by rw[hH];ring) (S4_d hQ (fun n hn=>(j n hn).1)) hyae
   have r:=S4_01 vc y hyi 1 hy10;have v1:∀ n∈(C a*X 1^3*X 2+C μ*X 2^3+S4_b S4_f R).support,3<=n 0+n 1+n 2:=
    S4_d (S4_d (S4_t a 3 (by simp)) (S4_O μ 3 (by simp)))
     (S4_m S4_f R (fun m hm=>by simp[S4_f];have:=hR m hm;omega))
   refine S4_Q vc H _ (by rw[hH];ring) v1 y (fun k=>by
   fin_cases k<;>assumption) ⟨2,hy2n⟩ hyae hypd hyj ?_ ?_
   {intro LY htrLY u hu0 hu1 hu2 hu1n hui huae hupd huj
    have e:=S4_H H LY _ (C a*X 1^2*X 2+C μ*X 1*X 2^3) R S4_f S4_k
     hH htrLY (by simp[map_mul,map_pow,bind₁_X_right];ring)
     (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
     (fun m hm=>by ext i;fin_cases i<;>simp[S4_f,S4_k]<;>have:=hR m hm<;>omega)
    have c:∀ n∈(C a*X 1^2*X 2+C μ*X 1*X 2^3:S4_1 K).support,
     1<=n 1+n 2/\3<=n 0+n 1+n 2:=
     S4_d (S4_t a 2 (by simp)) (S4_C μ 3 (by simp))
    have d:∀ n∈(S4_b S4_k R).support,1<=n 1+n 2/\3<=n 0+n 1+n 2:=
     S4_m S4_k R (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
    have q:=S4_0h vc LY _ u hu0 hu1 hu2 (by rw[e];ring)
     (S4_d (fun n hn=>(c n hn).1) (fun n hn=>(d n hn).1)) huae
    refine S4_Q vc LY _ (by rw[e];ring)
     (S4_d (fun n hn=>(c n hn).2) (fun n hn=>(d n hn).2))
     u (fun k=>by
    fin_cases k<;>assumption) ⟨1,hu1n⟩ huae hupd huj ?_ ?_
    {intro MY htrMY w hw0 hw1 hw2 _ _ hwae hwpd hwj
     have t:=S4_H LY MY _ (C a*X 1*X 2+C μ*X 1^2*X 2^3) R S4_k S4_J
      e htrMY (by simp[map_mul,map_pow,bind₁_X_right];ring)
      (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
      (fun m hm=>by ext i;fin_cases i<;>simp[S4_k,S4_J]<;>have:=hR m hm<;>omega)
     exact S4_0i vc hA1 MY _ a μ 2 3 (by omega) ha (by rw[t];ring)
      (S4_m S4_J R (fun m hm=>by simp[S4_J];have:=hR m hm;omega))
      w hw0 hw1 hw2 hwae hwpd hwj}
    {intro M_ htrM w hw0 hw1 hw2 hw2n hwi hwae hwpd hwj
     have hM:=S4_I LY M_ _ (C a*X 1^2*X 2+C μ*X 1*X 2^2) R S4_k S4_n
      e htrM (by simp[map_mul,map_pow,bind₁_X_right];ring)
      (fun m hm=>by simp[S4_k];have:=hR m hm;omega)
      (fun m hm=>by ext i;fin_cases i<;>simp[S4_k,S4_n]<;>have:=hR m hm<;>omega)
     have g:∀ n∈(C a*X 1^2*X 2+C μ*X 1*X 2^2:S4_1 K).support,1<=n 2:=
      S4_d (S4_t a 2 (by simp)) (S4_C μ 2 (by simp))
     have h:∀ n∈(S4_b S4_n R).support,1<=n 2/\(n 2=1->1<=n 0):=
      S4_m S4_n R (fun m hm=>by simp[S4_n];have:=hR m hm;omega)
     by_cases hw10:vc.resEval w hwi (X 1)=0
     {have s:=S4_P vc M_ _ w hw0 hw1 hw2 (by rw[hM];ring) (S4_d g (fun n hn=>(h n hn).1)) hwae
      have v4:=S4_01 vc w hwi 1 hw10;have v5:∀ n∈(C a*X 1^2*X 2+C μ*X 1*X 2^2+S4_b S4_n R).support,3<=n 0+n 1+n 2:=
       S4_d (S4_d (S4_t a 2 (by simp)) (S4_C μ 2 (by simp)))
        (S4_m S4_n R (fun m hm=>by simp[S4_n];have:=hR m hm;omega))
      refine S4_Q vc M_ _ (by rw[hM];ring) v5 w (fun k=>by
      fin_cases k<;>assumption) ⟨2,hw2n⟩ hwae hwpd hwj ?_ ?_
      {intro NY htrNY z hz0 hz1 hz2 _ _ hzae hzpd hzj
       have v7:=S4_H M_ NY _ (C a*X 1*X 2+C μ*X 1*X 2^2) R S4_n
        (fun m=>S4_0 (m 0) (7*m 0+5*m 1+3*m 2-14) (4*m 0+3*m 1+2*m 2-8))
        hM htrNY (by simp[map_mul,map_pow,bind₁_X_right];ring)
        (fun m hm=>by simp[S4_n];have:=hR m hm;omega)
        (fun m hm=>by ext i;fin_cases i<;>simp[S4_n]<;>have:=hR m hm<;>omega)
       exact S4_0i vc hA1 NY _ a μ 1 2 (by omega) ha (by rw[v7];ring)
        (S4_m _ R (fun m hm=>by simp;have:=hR m hm;omega))
        z hz0 hz1 hz2 hzae hzpd hzj}
      {intro N_ htrN z hz0 hz1 hz2 _ hzi hzae hzpd hzj
       have hN:=S4_I M_ N_ _ (C a*X 1^2*X 2+C μ*X 1*X 2) R S4_n
        (fun m=>S4_0 (m 0) (2*m 0+2*m 1+m 2-4) (7*m 0+5*m 1+3*m 2-14))
        hM htrN (by simp[map_mul,map_pow,bind₁_X_right];ring)
        (fun m hm=>by simp[S4_n];have:=hR m hm;omega)
        (fun m hm=>by ext i;fin_cases i<;>simp[S4_n]<;>have:=hR m hm<;>omega)
       exact S4_0V vc hA1 N_ _ a μ ha p hN
        (S4_m _ R (fun m hm=>by simp;have:=hR m hm;omega))
        z hz0 hz1 hz2 hzi hzae hzpd hzj}}
     {refine S4_R vc M_ _ (C a*X 1^2+C μ*X 1*(2*X 2)) _ hM (by simp[pderiv_X]) g h w hw0 hw1 hw2 hwi hwae ?_
      simp only[map_add,map_mul,map_pow,map_ofNat,S4_x,
       S4_0a vc w hwi 2 hw2]
      simpa using mul_ne_zero (S4_A ha) (pow_ne_zero 2 hw10)}}}
   {intro L_ htrL u hu0 hu1 hu2 _ hui huae _ _
    have hL:=S4_I H L_ _ (C a*X 1^3*X 2^2+C μ*X 2) R S4_f S4_o
     hH htrL (by simp[map_mul,map_pow,bind₁_X_right];ring)
     (fun m hm=>by simp[S4_f];have:=hR m hm;omega)
     (fun m hm=>by ext i;fin_cases i<;>simp[S4_f,S4_o]<;>have:=hR m hm<;>omega)
    refine S4_R vc L_ _ (C a*X 1^3*(2*X 2)+C μ) _ hL (by simp[pderiv_X])
     (S4_d (S4_y a 3 2 (by simp)) (by simpa only[pow_one] using S4_O μ 1 (by simp)))
     (S4_m S4_o R (fun m hm=>by simp[S4_o];have:=hR m hm;omega))
     u hu0 hu1 hu2 hui huae ?_
    simp only[map_add,map_mul,map_pow,map_ofNat,S4_x,
     S4_0a vc u hui 2 hu2]
    simpa using S4_A (E:=Res) p}}
  {refine S4_R vc H _ (C a*X 1^3+C μ*(3*X 2^2)) _ hH (by simp[pderiv_X]) hQ j y hy0 hy1 hy2 hyi hyae ?_
   simp only[map_add,map_mul,map_pow,map_ofNat,S4_x,
    S4_0a vc y hyi 2 hy2]
   simpa using mul_ne_zero (S4_A ha) (pow_ne_zero 3 hy10)}}
def S4_l {R:Type*} [CommRing R] (A B:Fin 3->Fin 3->R): Fin 3->Fin 3->R:=
 fun r s=>∑ t:Fin 3,A r t*B t s
noncomputable def S4_6 (M:S4_e K):S4_e K:=
 fun r s=>(det3 M)⁻¹*S4_p M s r
lemma S4_1o {R:Type*} [CommRing R] (A B:Fin 3->Fin 3->R):det3 (S4_l A B)=det3 A*det3 B:=by
 simp only[det3,S4_l,Fin.sum_univ_three];ring
lemma S4_Y (M:S4_e K) (hM:det3 M≠0) (r s:Fin 3):S4_l M (S4_6 M) r s=if r=s then 1 else 0:=by
 simp only[S4_l,S4_6,Fin.sum_univ_three]
 fin_cases r<;>fin_cases s<;>
  simp only[S4_p,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
   ↓reduceIte,Fin.reduceEq]
 {calc
   M 0 0*((det3 M)⁻¹*(M 1 1*M 2 2-M 1 2*M 2 1)) +
    M 0 1*((det3 M)⁻¹*(M 1 2*M 2 0-M 1 0*M 2 2)) +
    M 0 2*((det3 M)⁻¹*(M 1 0*M 2 1-M 1 1*M 2 0))
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
 {ring}
 {ring}
 {ring}
 {calc
   M 1 0*((det3 M)⁻¹*(M 2 1*M 0 2-M 2 2*M 0 1)) +
    M 1 1*((det3 M)⁻¹*(M 2 2*M 0 0-M 2 0*M 0 2)) +
    M 1 2*((det3 M)⁻¹*(M 2 0*M 0 1-M 2 1*M 0 0))
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
 {ring}
 {ring}
 {ring}
 {calc
   M 2 0*((det3 M)⁻¹*(M 0 1*M 1 2-M 0 2*M 1 1)) +
    M 2 1*((det3 M)⁻¹*(M 0 2*M 1 0-M 0 0*M 1 2)) +
    M 2 2*((det3 M)⁻¹*(M 0 0*M 1 1-M 0 1*M 1 0))
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
lemma S4_0W (M:S4_e K) (hM:det3 M≠0) (r s:Fin 3):S4_l (S4_6 M) M r s=if r=s then 1 else 0:=by
 simp only[S4_l,S4_6,Fin.sum_univ_three]
 fin_cases r<;>fin_cases s<;>
  simp only[S4_p,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
   ↓reduceIte,Fin.reduceEq]
 {calc
   (det3 M)⁻¹*(M 1 1*M 2 2-M 1 2*M 2 1)*M 0 0 +
    (det3 M)⁻¹*(M 2 1*M 0 2-M 2 2*M 0 1)*M 1 0 +
    (det3 M)⁻¹*(M 0 1*M 1 2-M 0 2*M 1 1)*M 2 0
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
 {ring}
 {ring}
 {ring}
 {calc
   (det3 M)⁻¹*(M 1 2*M 2 0-M 1 0*M 2 2)*M 0 1 +
    (det3 M)⁻¹*(M 2 2*M 0 0-M 2 0*M 0 2)*M 1 1 +
    (det3 M)⁻¹*(M 0 2*M 1 0-M 0 0*M 1 2)*M 2 1
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
 {ring}
 {ring}
 {ring}
 {calc
   (det3 M)⁻¹*(M 1 0*M 2 1-M 1 1*M 2 0)*M 0 2 +
    (det3 M)⁻¹*(M 2 0*M 0 1-M 2 1*M 0 0)*M 1 2 +
    (det3 M)⁻¹*(M 0 0*M 1 1-M 0 1*M 1 0)*M 2 2
    = (det3 M)⁻¹*det3 M:=by dsimp only[det3];ring
   _ = 1:=inv_mul_cancel₀ hM}
noncomputable def S4_4 (M:S4_e K):Fin 3->S4_1 K:=
 fun r=>∑ s:Fin 3,C (M r s)*X s
noncomputable def S4_9 (p:S4_7 K) (M:S4_e K): Fin 3->S4_1 K:=
 fun r=>C (p r)+S4_4 M r
lemma S4_0X (M:S4_e K) (r s:Fin 3):pderiv s (S4_4 M r)=C (M r s):=by
 simp only[S4_4,Fin.sum_univ_three,map_add,pderiv_C_mul,pderiv_X]
 fin_cases s<;>simp
lemma S4_1p (p:S4_7 K) (M:S4_e K) (r s:Fin 3):pderiv s (S4_9 p M r)=C (M r s):=by
 simp[S4_9,S4_0X]
lemma S4_1q (M:S4_e K):det3 (fun r s=>pderiv s (S4_4 M r))=C (det3 M):=by
 simp[det3,S4_0X]
lemma S4_06 (p:S4_7 K) (M:S4_e K):det3 (fun r s=>pderiv s (S4_9 p M r))=C (det3 M):=by
 simp[det3,S4_1p]
lemma S4_0Y (A B:S4_e K) (r:Fin 3):bind₁ (S4_4 B) (S4_4 A r)=S4_4 (S4_l A B) r:=by
 simp only[S4_4,S4_l,Fin.sum_univ_three,map_add,map_mul,
  bind₁_C_right,bind₁_X_right]
 ring
lemma S4_u (Φ:Fin 3->S4_1 K) (P:S4_1 K) (x:S4_7 K):eval x (bind₁ Φ P)=eval (fun r=>eval x (Φ r)) P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p r hp=>simp[hp]
lemma S4_0z (P:S4_1 K):coeff 0 P=eval 0 P:=by
 rw[← constantCoeff_eq]
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p r hp=>simp[hp]
lemma S4_0A (c:K) (P:S4_1 K):(C c*P).support⊆P.support:=by
 intro n hn;rw[mem_support_iff,coeff_C_mul] at hn;rw[mem_support_iff];intro h0;exact hn (by rw[h0,mul_zero])
lemma S4_K {P:S4_1 K} {d:ℕ} (hP:P.IsHomogeneous d) {m:S4_5} (hm:m∈P.support):m 0+m 1+m 2=d:=by
 have h:=hP (S4_j hm);change m.sum (fun _ e=>e • (1:ℕ))=d at h;rw[Finsupp.sum_fintype _ _ (fun _=>by simp),Fin.sum_univ_three] at h;simpa using h
lemma S4_1r {P:S4_1 K} {d:ℕ} (hP:P.IsHomogeneous d): P.homogeneousComponent d=P:=by
 ext n;rw[coeff_homogeneousComponent];split_ifs with hd
 {rfl}
 {by_contra a;apply hd;rw[S4_a];exact S4_K hP (mem_support_iff.mpr (Ne.symm a))}
lemma S4_0Z {P:S4_1 K} {k d:ℕ} (hP:P.IsHomogeneous k) (a:k≠d): P.homogeneousComponent d=0:=by
 ext n;rw[coeff_homogeneousComponent,coeff_zero];split_ifs with hd
 {by_contra hc;have hk:=S4_K hP (mem_support_iff.mpr hc);rw[S4_a] at hd;omega}
 {rfl}
lemma S4_10 (A B:S4_e K) (P:S4_1 K):bind₁ (S4_4 B) (bind₁ (S4_4 A) P)=bind₁ (S4_4 (S4_l A B)) P:=by
 rw[bind₁_bind₁,show (fun i=>bind₁ (S4_4 B) (S4_4 A i))=S4_4 (S4_l A B) from
  funext (S4_0Y A B)]
lemma S4_11 (P:S4_1 K):bind₁ (S4_4 (fun r s=>if r=s then (1:K) else 0)) P=P:=by
 have h:S4_4 (fun r s:Fin 3=>if r=s then (1:K) else 0)=X:=(by ext r;fin_cases r<;>simp[S4_4,Fin.sum_univ_three])
 rw[h,bind₁_X_left];rfl
lemma S4_L (M:S4_e K) (hM:det3 M≠0) (P:S4_1 K):bind₁ (S4_4 (S4_6 M)) (bind₁ (S4_4 M) P)=P:=by
 rw[S4_10];have a:S4_l M (S4_6 M)=fun r s=>if r=s then 1 else 0:=by
  ext r s;exact S4_Y M hM r s
 rw[a,S4_11]
lemma S4_12 (M:S4_e K) (hM:det3 M≠0) (P:S4_1 K):bind₁ (S4_4 M) (bind₁ (S4_4 (S4_6 M)) P)=P:=by
 rw[S4_10];have a:S4_l (S4_6 M) M=fun r s=>if r=s then 1 else 0:=by
  ext r s;exact S4_0W M hM r s
 rw[a,S4_11]
lemma S4_D (p:S4_7 K) (M:S4_e K) (P:S4_1 K):bind₁ (S4_9 p M) P=bind₁ (S4_4 M) (bind₁ (fun r=>X r+C (p r)) P):=by
 rw[bind₁_bind₁];congr 1;ext r;simp[S4_9,add_comm]
lemma S4_0j (p:S4_7 K) (M:S4_e K) (hM:det3 M≠0) (x:Fin 3->L):(fun r=>aeval (fun s=>∑ t:Fin 3,algebraMap K L (S4_6 M s t) * (x t-algebraMap K L (p t))) (S4_9 p M r))=x:=by
 ext r;simp only[S4_9,S4_4,map_add,aeval_C,map_sum,map_mul,aeval_X]
 calc
  algebraMap K L (p r) +
   ∑ s:Fin 3,algebraMap K L (M r s) *
    ∑ t:Fin 3,algebraMap K L (S4_6 M s t)*(x t-algebraMap K L (p t))
   = algebraMap K L (p r) +
    ∑ t:Fin 3,algebraMap K L (S4_l M (S4_6 M) r t) *
     (x t-algebraMap K L (p t)):=by
    congr 1;simp only[S4_l,Fin.sum_univ_three,map_add,map_mul];ring
  _ = algebraMap K L (p r)+(x r-algebraMap K L (p r)):=by
   congr 1;rw[sum_eq_single r]
   {rw[S4_Y M hM r r,if_pos rfl,map_one,one_mul]}
   {intro t _ hne;rw[S4_Y M hM r t,if_neg (Ne.symm hne),map_zero,zero_mul]}
   {intro h;exact absurd (Finset.mem_univ r) h}
  _ = x r:=by ring
lemma S4_0k (vc:ValCtx K L Res) (B:S4_e K) (d:Fin 3->L) (hd:∀ t,(1:S4_2)<=vc.v (d t)) (r:Fin 3):(1:S4_2)<=vc.v (∑ t:Fin 3,algebraMap K L (B r t)*d t):=by
 refine S4_0H vc _ _ 1 (fun t _=>?_)
 by_cases hc:B r t=0
 {rw[hc,map_zero,zero_mul,vc.v_zero];exact le_top}
 {rw[vc.v_mul,vc.v_alg _ hc,zero_add];exact hd t}
lemma S4_13 (Φ:Fin 3->S4_1 K) (a:∀ r,(Φ r).totalDegree<=1) (P:S4_1 K):(bind₁ Φ P).totalDegree<=P.totalDegree:=by
 conv_lhs=>rw[as_sum P]
 rw[map_sum];refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le (fun m hm=>?_))
 rw[S4_3];simp only[map_mul,map_pow,bind₁_C_right];have hC:(C (coeff m P):S4_1 K).totalDegree=0:=totalDegree_C _;have h0:(bind₁ Φ (X 0)^m 0).totalDegree<=m 0:=by
  rw[bind₁_X_right];exact le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left (m 0) (a 0))
 have h1:(bind₁ Φ (X 1)^m 1).totalDegree<=m 1:=(by rw[bind₁_X_right];exact le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left (m 1) (a 1)))
 have h2:(bind₁ Φ (X 2)^m 2).totalDegree<=m 2:=(by rw[bind₁_X_right];exact le_trans (totalDegree_pow _ _) (by simpa using Nat.mul_le_mul_left (m 2) (a 2)))
 calc
  (C (coeff m P)*bind₁ Φ (X 0)^m 0*bind₁ Φ (X 1)^m 1*bind₁ Φ (X 2)^m 2).totalDegree
   <= (C (coeff m P)*bind₁ Φ (X 0)^m 0*bind₁ Φ (X 1)^m 1).totalDegree +
    (bind₁ Φ (X 2)^m 2).totalDegree:=totalDegree_mul _ _
  _ <= ((C (coeff m P)*bind₁ Φ (X 0)^m 0).totalDegree+(bind₁ Φ (X 1)^m 1).totalDegree) +
   (bind₁ Φ (X 2)^m 2).totalDegree:=Nat.add_le_add_right (totalDegree_mul _ _) _
  _ <= ((C (coeff m P):S4_1 K).totalDegree+(bind₁ Φ (X 0)^m 0).totalDegree +
   (bind₁ Φ (X 1)^m 1).totalDegree)+(bind₁ Φ (X 2)^m 2).totalDegree:=
   Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _
  _ <= (0+m 0+m 1)+m 2:=by
   rw[hC];exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h0 0) h1) h2
  _ = m 0+m 1+m 2:=by omega
  _ <= P.totalDegree:=by rw[← S4_a];exact le_totalDegree hm
lemma S4_1s (p:S4_7 K) (M:S4_e K) (P:S4_1 K):(bind₁ (S4_9 p M) P).totalDegree<=P.totalDegree:=by
 refine S4_13 _ (fun r=>?_) P
 unfold S4_9 S4_4;refine le_trans (totalDegree_add _ _) (max_le (by simp) ?_)
 refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le (fun s _=>?_))
 refine le_trans (totalDegree_mul _ _) ?_
 simp[totalDegree_C,totalDegree_X]
lemma S4_07 (M:S4_e K) {P:S4_1 K} {d:ℕ} (hP:P.IsHomogeneous d): (bind₁ (S4_4 M) P).IsHomogeneous d:=by
 have a:∀ r,(S4_4 M r).IsHomogeneous 1:=fun r=>by
  unfold S4_4;refine IsHomogeneous.sum _ _ _ (fun s _=>?_)
  have h1:=(isHomogeneous_C (Fin 3) (M r s)).mul (isHomogeneous_X K s);simpa using h1
 conv_lhs=>rw[as_sum P]
 rw[map_sum];refine IsHomogeneous.sum _ _ _ (fun m hm=>?_)
 have hdeg:m 0+m 1+m 2=d:=S4_K hP hm;rw[S4_3];simp only[map_mul,map_pow,bind₁_C_right,bind₁_X_right]
 have b:=(((isHomogeneous_C (Fin 3) (coeff m P)).mul ((a 0).pow (m 0))).mul
  ((a 1).pow (m 1))).mul ((a 2).pow (m 2))
 convert b using 1;omega
lemma S4_v (M:S4_e K) (P:S4_1 K) (d:ℕ):(bind₁ (S4_4 M) P).homogeneousComponent d = bind₁ (S4_4 M) (P.homogeneousComponent d):=by
 conv_lhs=>rw[← sum_homogeneousComponent P]
 rw[map_sum,S4_0w]
 by_cases hd:d∈Finset.range (P.totalDegree+1)
 {rw[sum_eq_single d]
  {exact S4_1r (S4_07 M (homogeneousComponent_isHomogeneous d P))}
  {intro k _ hne;exact S4_0Z (S4_07 M (homogeneousComponent_isHomogeneous k P)) hne}
  {intro hnot;exact absurd hd hnot}}
 {have a:P.homogeneousComponent d=0:=by
   rw[Finset.mem_range] at hd;exact homogeneousComponent_eq_zero d P (by omega)
  rw[a,map_zero]
  exact sum_eq_zero (fun k hk =>
   S4_0Z (S4_07 M (homogeneousComponent_isHomogeneous k P))
    (fun h=>hd (h ▸ hk)))}
lemma S4_08 (G:S4_1 K) (d:ℕ):orderAtLeast G 0 d<->∀ k<d,G.homogeneousComponent k=0:=by
 rw[S4_q];constructor
 {intro h k hk;ext n;rw[coeff_homogeneousComponent,coeff_zero];split_ifs with hdeg
  {by_contra b
   have:=h n (mem_support_iff.mpr b);rw[S4_a] at hdeg;omega}
  {rfl}}
 {intro h m hm
  by_contra a;push Not at a
  have hz:=congrArg (coeff m) (h (Finsupp.degree m) (by rw[S4_a];exact a));rw[coeff_homogeneousComponent,if_pos rfl,coeff_zero] at hz;exact (S4_j hm) hz}
lemma S4_Z (G:S4_1 K) (p:S4_7 K) (M:S4_e K) (hM:det3 M≠0) (d:ℕ):orderAtLeast (bind₁ (S4_9 p M) G) 0 d<->orderAtLeast G p d:=by
 let Gp:=bind₁ (fun r=>X r+C (p r)) G;have b:orderAtLeast G p d<->orderAtLeast Gp 0 d:=by
  simp only[orderAtLeast,bind₁_X_left,Gp,show bind₁ (fun i=>X i+C ((0:S4_7 K) i)) Gp=Gp by
   simp[bind₁_X_left]]
 rw[b,S4_08,S4_08,S4_D];constructor
 {intro h k hk
  have:=h k hk;rw[S4_v] at this
  have a:=congrArg (bind₁ (S4_4 (S4_6 M))) this;rwa[S4_L M hM,map_zero] at a}
 {intro h k hk;rw[S4_v,h k hk,map_zero]}
lemma S4_09 (G:S4_1 K) (p:S4_7 K):p∈SingSet G<->orderAtLeast G p 2:=by
 let Gp:=bind₁ (fun i=>X i+C (p i)) G;have c:eval p G=coeff 0 Gp:=(by rw[S4_0z,S4_u];simp)
 have a:∀ i:Fin 3,eval p (pderiv i G)=coeff (Finsupp.single i 1) Gp:=fun i=>by
  have h1:pderiv i Gp=bind₁ (fun j=>X j+C (p j)) (pderiv i G):=by
   rw[S4_U,sum_eq_single i]
   {simp[pderiv_X]}
   {intro r _ hne;simp[pderiv_X,hne]}
   {intro h;exact absurd (Finset.mem_univ i) h}
  have h2:eval p (pderiv i G)=eval 0 (pderiv i Gp):=(by rw[h1,S4_u];simp)
  rw[h2,← S4_0z,coeff_pderiv];simp
 simp only[SingSet,Set.mem_setOf_eq,orderAtLeast];constructor
 {rintro ⟨hg,hpd⟩ m hm
  rw[S4_a] at hm;have b:m=0\/m=Finsupp.single 0 1\/m=Finsupp.single 1 1 \/
   m=Finsupp.single 2 1:=by
   by_cases h0:m 0=0
   {by_cases h1:m 1=0
    {by_cases h2:m 2=0
     {left;rw[S4_c m];simp[S4_0,h0,h1,h2]}
     {right;right;right;rw[S4_c m];simp[S4_0,h0,h1,show m 2=1 by omega]}}
    {right;right;left;rw[S4_c m];simp[S4_0,h0,show m 1=1 by omega,show m 2=0 by omega]}}
   {right;left;rw[S4_c m];simp[S4_0,show m 0=1 by omega,show m 1=0 by omega,show m 2=0 by omega]}
  rcases b with rfl|rfl|rfl|rfl
  {exact c.symm.trans hg}
  {exact (a 0).symm.trans (hpd 0)}
  {exact (a 1).symm.trans (hpd 1)}
  {exact (a 2).symm.trans (hpd 2)}}
 {intro h;refine ⟨c.trans (h 0 (by simp[S4_a])),fun i=>(a i).trans (h _ ?_)⟩
  fin_cases i<;>simp[S4_a]}
lemma S4_0B (Φ Ψ:Fin 3->S4_1 K) (c:K) (hc:c≠0) (G H:S4_1 K) (a:bind₁ Φ G=H) (n:det3 (fun r s=>pderiv s (Φ r))=C c) (f:∀ r,bind₁ Φ (Ψ r)=X r) (g:(SingSet G).Finite): (SingSet H).Finite:=by
 let φ:(S4_7 K)->(S4_7 K):=fun q r=>eval q (Φ r)
 have d:Set.MapsTo φ (SingSet H) (SingSet G):=fun q hq=>by
  have t:eval (φ q) G=0:=(by rw[← hq.1,← a,S4_u])
  refine ⟨t,fun i=>?_⟩
  let J:S4_e K:=fun r s=>eval q (pderiv s (Φ r))
  have e:det3 J=c:=by
   have:=congrArg (eval q) n
   simp only[det3,map_add,map_sub,map_mul,eval_C] at this ⊢;exact this
  have j:∀ s:Fin 3,∑ r:Fin 3,J r s*eval (φ q) (pderiv r G)=0:=fun s=>by
   have h0:=hq.2 s;rw[← a,S4_U,map_sum] at h0
   convert h0 using 1
   refine sum_congr rfl (fun r _=>?_)
   rw[map_mul,S4_u,mul_comm]
  have b:∑ k:Fin 3,S4_p J i k*(∑ r:Fin 3,J r k*eval (φ q) (pderiv r G))=0:=
   sum_eq_zero (fun k _=>by rw[j k,mul_zero])
  rw[S4_0d J _ i,e] at b;exact (mul_eq_zero.mp b).resolve_left hc
 have m:Function.Injective φ:=fun q₁ q₂ h=>by
  ext r;have h1:=congrArg (eval · (Ψ r)) h;have p:∀ q,eval (φ q) (Ψ r)=q r:=fun q=>by
   have:=congrArg (eval q) (f r)
   rwa[S4_u,eval_X] at this
  rwa[p,p] at h1
 exact (g.preimage m.injOn).subset (fun q hq=>d hq)
lemma S4_0l (G:S4_1 K) (p:S4_7 K) (M:S4_e K) (hM:det3 M≠0) (b:(SingSet G).Finite):(SingSet (bind₁ (S4_9 p M) G)).Finite:=by
 let Ψ:Fin 3->S4_1 K:=fun r =>
  ∑ s:Fin 3,C (S4_6 M r s)*(X s-C (p s))
 refine S4_0B (S4_9 p M) Ψ (det3 M) hM G _ rfl
  (S4_06 p M) (fun r=>?_) b
 simp only[Ψ,S4_9,S4_4,Fin.sum_univ_three,map_add,map_sub,map_mul,map_sum,
  bind₁_C_right,bind₁_X_right]
 have a:∀ t:Fin 3,
  S4_l (S4_6 M) M r t=if r=t then 1 else 0:=
  S4_0W M hM r
 have h0:=a 0;have h1:=a 1;have h2:=a 2;simp only[S4_l,Fin.sum_univ_three] at h0 h1 h2
 have d:(C (S4_6 M r 0)*C (M 0 0)+C (S4_6 M r 1)*C (M 1 0) +
  C (S4_6 M r 2)*C (M 2 0):S4_1 K)=C (if r=0 then 1 else 0):=by
  rw[← map_mul,← map_mul,← map_mul,← map_add,← map_add,h0]
 have e:(C (S4_6 M r 0)*C (M 0 1)+C (S4_6 M r 1)*C (M 1 1) +
  C (S4_6 M r 2)*C (M 2 1):S4_1 K)=C (if r=1 then 1 else 0):=by
  rw[← map_mul,← map_mul,← map_mul,← map_add,← map_add,h1]
 have c:(C (S4_6 M r 0)*C (M 0 2)+C (S4_6 M r 1)*C (M 1 2) +
  C (S4_6 M r 2)*C (M 2 2):S4_1 K)=C (if r=2 then 1 else 0):=by
  rw[← map_mul,← map_mul,← map_mul,← map_add,← map_add,h2]
 calc
  _ = (C (S4_6 M r 0)*C (M 0 0)+C (S4_6 M r 1)*C (M 1 0)+C (S4_6 M r 2)*C (M 2 0))*X 0 +
   (C (S4_6 M r 0)*C (M 0 1)+C (S4_6 M r 1)*C (M 1 1)+C (S4_6 M r 2)*C (M 2 1))*X 1 +
   (C (S4_6 M r 0)*C (M 0 2)+C (S4_6 M r 1)*C (M 1 2)+C (S4_6 M r 2)*C (M 2 2))*X 2:=by
   simp only[add_sub_cancel_left];ring
  _ = X r:=by rw[d,e,c];fin_cases r<;>simp
lemma S4_1t (G:S4_1 K) (p:S4_7 K) (i:Fin 3) (H:S4_1 K) (x:transform G p i H) (d:(SingSet G).Finite) (e:{q∈SingSet H|q i=0}.Finite):(SingSet H).Finite:=by
 let b:={q∈SingSet H|q i≠0};have w:SingSet H⊆{q∈SingSet H|q i=0}∪b:=fun q hq=>by
  by_cases h0:q i=0
  {exact Or.inl ⟨hq,h0⟩}
  {exact Or.inr ⟨hq,h0⟩}
 have a:b.Finite:=by
  let Φ:Fin 3->S4_1 K:=
   fun j=>C (p j)+X i*if j=i then 1 else X j
  let φ:(S4_7 K)->(S4_7 K):=fun q j=>eval q (Φ j)
  have f:Set.MapsTo φ b (SingSet G):=fun q ⟨hq,hqi⟩=>by
   have y:eval (φ q) G=0:=by
    have:=congrArg (eval q) x
    rw[S4_u] at this;change eval (φ q) G=eval q (X i^2*H) at this;rw[this];simp[hq.1]
   refine ⟨y,fun r=>?_⟩
   let J:S4_e K:=fun t s=>eval q (pderiv s (Φ t))
   have g:det3 J=q i^2:=by
    fin_cases i<;>simp[J,Φ,det3,pderiv_X]<;>ring
   have n:∀ s:Fin 3,∑ t:Fin 3,J t s*eval (φ q) (pderiv t G)=0:=fun s=>by
    have h0:=congrArg (eval q) (congrArg (pderiv s) x);have m:eval q (pderiv s (X i^2*H))=0:=by
     rw[pderiv_mul]
     by_cases hsi:s=i
     {subst hsi;simp[hq.1,hq.2 s]}
     {simp[pderiv_X,hsi,hq.2 s]}
    rw[S4_U,map_sum,m] at h0
    convert h0 using 1
    refine sum_congr rfl (fun t _=>?_)
    rw[map_mul,S4_u,mul_comm]
   have c:∑ k:Fin 3,S4_p J r k*(∑ t:Fin 3,J t k*eval (φ q) (pderiv t G))=0:=
    sum_eq_zero (fun k _=>by rw[n k,mul_zero])
   rw[S4_0d J _ r,g] at c;exact (mul_eq_zero.mp c).resolve_left (pow_ne_zero 2 hqi)
  have v:Set.InjOn φ b:=fun q₁ ⟨_,hq1⟩ q₂ ⟨_,hq2⟩ h=>by
   have hi:q₁ i=q₂ i:=by
    have:=congrFun h i
    simp[φ,Φ] at this;exact this
   ext j
   by_cases hji:j=i
   {rw[hji,hi]}
   {have:=congrFun h j;simp[φ,Φ,hji,hi,hq2] at this;exact this}
  exact Set.Finite.of_finite_image (d.subset (Set.image_subset_iff.mpr f)) v
 exact (e.union a).subset w
lemma S4_0C (P:S4_1 K) (h:∀ m∈P.support,1<=m 0):X 0∣P:=by
 refine ⟨S4_b (fun m=>S4_0 (m 0-1) (m 1) (m 2)) P,?_⟩
 conv_lhs=>rw[as_sum P]
 dsimp only[S4_b];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
 rw[S4_3,S4_3,S4_g,S4_i,S4_h];have a:=h m hm;have hp:(X (0:Fin 3):S4_1 K)^(m 0)=X 0*X 0^(m 0-1):=by
  rw[← pow_succ'];congr 1;omega
 rw[hp];ring
lemma S4_1u (G:S4_1 K) (hdeg:G.totalDegree<=4) (c:G≠0) (p:S4_7 K) (hp:p∈SingSet G) (h4:¬∃ q,multiplicityAt G q 4) (h3:¬∃ q,multiplicityAt G q 3):multiplicityAt G p 2:=by
 have e:orderAtLeast G p 2:=(S4_09 G p).mp hp;have d:¬orderAtLeast G p 5:=fun h5=>by
  let Gp:=bind₁ (fun i=>X i+C (p i)) G
  have b:Gp≠0:=fun h0=>c (by
   have:=congrArg (bind₁ (fun i=>X i-C (p i))) h0
   rw[map_zero,bind₁_bind₁] at this
   simpa[bind₁_X_left] using this)
  have a:Gp.totalDegree<=4:=by
   refine le_trans (S4_13 _ (fun r=>?_) G) hdeg
   exact le_trans (totalDegree_add _ _) (max_le (by simp[totalDegree_X]) (by simp[totalDegree_C]))
  obtain ⟨m,hm⟩:=Finset.nonempty_iff_ne_empty.mpr (by
   intro h;exact b (support_eq_empty.mp h))
  have f:Finsupp.degree m<=4:=(by rw[S4_a];exact le_trans (by rw[← S4_a];exact le_totalDegree hm) a)
  exact (S4_j hm) (h5 m (by omega))
 by_cases hord4:orderAtLeast G p 4
 {exact absurd ⟨p,hord4,d⟩ h4}
 {by_cases hord3:orderAtLeast G p 3
  {exact absurd ⟨p,hord3,hord4⟩ h3}
  {exact ⟨e,hord3⟩}}
lemma S4_0D (b:S4_1 K) (e:b.IsHomogeneous 1):b=∑ r:Fin 3,C (coeff (Finsupp.single r 1) b)*X r:=by
 ext n
 rw[Fin.sum_univ_three,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  coeff_X',coeff_X',coeff_X']
 by_cases hdeg:Finsupp.degree n=1
 {rw[S4_a] at hdeg
  by_cases h0:n 0=1
  {have hn:n=Finsupp.single 0 1:=by
    rw[S4_c n];simp[S4_0,h0,show n 1=0 by omega,show n 2=0 by omega]
   subst hn
   simp[show Finsupp.single (1:Fin 3) 1≠Finsupp.single 0 1 by intro h;have:=S4_8 0 h;simp at this,
    show Finsupp.single (2:Fin 3) 1≠Finsupp.single 0 1 by intro h;have:=S4_8 0 h;simp at this]}
  {by_cases h1:n 1=1
   {have hn:n=Finsupp.single 1 1:=by
     rw[S4_c n];simp[S4_0,show n 0=0 by omega,h1,show n 2=0 by omega]
    subst hn
    simp[show Finsupp.single (0:Fin 3) 1≠Finsupp.single 1 1 by intro h;have:=S4_8 0 h;simp at this,
     show Finsupp.single (2:Fin 3) 1≠Finsupp.single 1 1 by intro h;have:=S4_8 1 h;simp at this]}
   {have hn:n=Finsupp.single 2 1:=by
     rw[S4_c n];simp[S4_0,show n 0=0 by omega,show n 1=0 by omega,show n 2=1 by omega]
    subst hn
    simp[show Finsupp.single (0:Fin 3) 1≠Finsupp.single 2 1 by intro h;have:=S4_8 0 h;simp at this,
     show Finsupp.single (1:Fin 3) 1≠Finsupp.single 2 1 by intro h;have:=S4_8 1 h;simp at this]}}}
 {have a:coeff n b=0:=by
   by_contra g;exact hdeg (by rw[S4_a];exact S4_K e (mem_support_iff.mpr g))
  rw[a];have f:Finsupp.single (0:Fin 3) 1≠n:=fun h=>hdeg (by rw[← h,S4_a];simp)
  have d:Finsupp.single (1:Fin 3) 1≠n:=fun h=>hdeg (by rw[← h,S4_a];simp)
  have c:Finsupp.single (2:Fin 3) 1≠n:=fun h=>hdeg (by rw[← h,S4_a];simp)
  simp[f,d,c]}
lemma S4_14 (i:Fin 3) (u v0:S4_7 K) (e:∃ r,u r≠0) (b:v0 i=1) (a:∑ r:Fin 3,u r*v0 r=0):∃ M:S4_e K,det3 M≠0 /\ (∀ s:Fin 3,M i s=if s=2 then 1 else 0) /\ (∀ r:Fin 3,M r 2=v0 r) /\ bind₁ (S4_4 M) (∑ r:Fin 3,C (u r)*X r)=X 0:=by
 have c:∀ M:S4_e K,
  bind₁ (S4_4 M) (∑ r:Fin 3,C (u r)*X r) =
   C (∑ r:Fin 3,u r*M r 0)*X 0 +
   C (∑ r:Fin 3,u r*M r 1)*X 1 +
   C (∑ r:Fin 3,u r*M r 2)*X 2:=fun M=>by
  simp only[S4_4,Fin.sum_univ_three,map_add,map_mul,bind₁_C_right,bind₁_X_right];ring
 fin_cases i
 {change v0 0=1 at b
  have f:u 1≠0\/u 2≠0:=by
   by_contra h;push Not at h
   obtain ⟨r,hr⟩:=e;fin_cases r
   {rw[Fin.sum_univ_three,h.1,h.2,b] at a;exact hr (by simpa using a)}
   {exact hr h.1}
   {exact hr h.2}
  let w1:K:=if u 1≠0 then (u 1)⁻¹ else 0
  let w2:K:=if u 1≠0 then 0 else (u 2)⁻¹
  have d:u 1*w1+u 2*w2=1:=by
   by_cases h1:u 1=0
   {have h2:u 2≠0:=f.resolve_left (by simp[h1]);simp[w1,w2,h1,h2]}
   {simp[w1,w2,h1]}
  let M:S4_e K
   | 0,0=>0|0,1=>0|0,2=>v0 0
   | 1,0=>w1|1,1=>u 2|1,2=>v0 1
   | 2,0=>w2|2,1=>-u 1|2,2=>v0 2
  refine ⟨M,?_,?_,?_,?_⟩
  {have:det3 M=-1:=by
    simp only[det3,M,b];linear_combination -d
   rw[this];norm_num}
  {intro s;fin_cases s<;>dsimp only[M]<;>simp[b]}
  {intro r;fin_cases r<;>rfl}
  {rw[c];have h0:∑ r:Fin 3,u r*M r 0=1:=by simp[Fin.sum_univ_three,M];exact d
   have h1:∑ r:Fin 3,u r*M r 1=0:=by simp[Fin.sum_univ_three,M];ring
   have h2:∑ r:Fin 3,u r*M r 2=0:=by simpa[Fin.sum_univ_three,M] using a
   rw[h0,h1,h2];simp}}
 {change v0 1=1 at b
  have f:u 0≠0\/u 2≠0:=by
   by_contra h;push Not at h
   obtain ⟨r,hr⟩:=e;fin_cases r
   {exact hr h.1}
   {rw[Fin.sum_univ_three,h.1,h.2,b] at a;exact hr (by simpa using a)}
   {exact hr h.2}
  let w0:K:=if u 0≠0 then (u 0)⁻¹ else 0
  let w2:K:=if u 0≠0 then 0 else (u 2)⁻¹
  have d:u 0*w0+u 2*w2=1:=by
   by_cases h1:u 0=0
   {have h2:u 2≠0:=f.resolve_left (by simp[h1]);simp[w0,w2,h1,h2]}
   {simp[w0,w2,h1]}
  let M:S4_e K
   | 0,0=>w0|0,1=>u 2|0,2=>v0 0
   | 1,0=>0|1,1=>0|1,2=>v0 1
   | 2,0=>w2|2,1=>-u 0|2,2=>v0 2
  refine ⟨M,?_,?_,?_,?_⟩
  {have:det3 M=1:=by
    simp only[det3,M,b];linear_combination d
   rw[this];norm_num}
  {intro s;fin_cases s<;>dsimp only[M]<;>simp[b]}
  {intro r;fin_cases r<;>rfl}
  {rw[c];have h0:∑ r:Fin 3,u r*M r 0=1:=by simp[Fin.sum_univ_three,M];exact d
   have h1:∑ r:Fin 3,u r*M r 1=0:=by simp[Fin.sum_univ_three,M];ring
   have h2:∑ r:Fin 3,u r*M r 2=0:=by simpa[Fin.sum_univ_three,M] using a
   rw[h0,h1,h2];simp}}
 {change v0 2=1 at b
  have f:u 0≠0\/u 1≠0:=by
   by_contra h;push Not at h
   obtain ⟨r,hr⟩:=e;fin_cases r
   {exact hr h.1}
   {exact hr h.2}
   {rw[Fin.sum_univ_three,h.1,h.2,b] at a;exact hr (by simpa using a)}
  let w0:K:=if u 0≠0 then (u 0)⁻¹ else 0
  let w1:K:=if u 0≠0 then 0 else (u 1)⁻¹
  have d:u 0*w0+u 1*w1=1:=by
   by_cases h1:u 0=0
   {have h2:u 1≠0:=f.resolve_left (by simp[h1]);simp[w0,w1,h1,h2]}
   {simp[w0,w1,h1]}
  let M:S4_e K
   | 0,0=>w0|0,1=>u 1|0,2=>v0 0
   | 1,0=>w1|1,1=>-u 0|1,2=>v0 1
   | 2,0=>0|2,1=>0|2,2=>v0 2
  refine ⟨M,?_,?_,?_,?_⟩
  {have:det3 M=-1:=by
    simp only[det3,M,b];linear_combination -d
   rw[this];norm_num}
  {intro s;fin_cases s<;>dsimp only[M]<;>simp[b]}
  {intro r;fin_cases r<;>rfl}
  {rw[c];have h0:∑ r:Fin 3,u r*M r 0=1:=by simp[Fin.sum_univ_three,M];exact d
   have h1:∑ r:Fin 3,u r*M r 1=0:=by simp[Fin.sum_univ_three,M];ring
   have h2:∑ r:Fin 3,u r*M r 2=0:=by simpa[Fin.sum_univ_three,M] using a
   rw[h0,h1,h2];simp}}
lemma S4_15 (G:S4_1 K) (p q:S4_7 K) (i:Fin 3) (e:q i=0)
 (b:S4_1 K) (g:transform G p i b)
 (M:S4_e K)
 (a:∀ s:Fin 3,M i s=if s=2 then 1 else 0)
 (c:∀ r:Fin 3,M r 2=if r=i then 1 else q r):
 let A:S4_e K:=fun r s=>if s=2 then (if r=i then 1 else 0) else M r s
 det3 A=det3 M/\transform (bind₁ (S4_9 p M) G) 0 2 (bind₁ (S4_9 q A) b):=by
 intro A;constructor
 {fin_cases i
  {have r0:M 0 0=0:=by simpa using a 0
   have r1:M 0 1=0:=by simpa using a 1
   have r2:M 0 2=1:=by simpa using a 2
   simp only[det3,A,r0,r1,r2,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    ↓reduceIte,Fin.reduceEq];ring}
  {have r0:M 1 0=0:=by simpa using a 0
   have r1:M 1 1=0:=by simpa using a 1
   have r2:M 1 2=1:=by simpa using a 2
   simp only[det3,A,r0,r1,r2,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    ↓reduceIte,Fin.reduceEq];ring}
  {have r0:M 2 0=0:=by simpa using a 0
   have r1:M 2 1=0:=by simpa using a 1
   have r2:M 2 2=1:=by simpa using a 2
   simp only[det3,A,r0,r1,r2,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    ↓reduceIte,Fin.reduceEq];ring}}
 {unfold transform
  have d:bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j)
   (bind₁ (S4_9 p M) G) =
   bind₁ (S4_9 q A) (bind₁ (fun r=>C (p r)+X i*if r=i then 1 else X r) G):=by
   rw[bind₁_bind₁,bind₁_bind₁,show
    (fun r=>bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j) (S4_9 p M r)) =
    (fun r=>bind₁ (S4_9 q A) (C (p r)+X i*if r=i then 1 else X r)) from funext (fun r=>by
     by_cases hri:r=i
     {subst hri
      simp only[S4_9,S4_4,Fin.sum_univ_three,map_add,map_mul,
       bind₁_C_right,bind₁_X_right,a,↓reduceIte,Fin.reduceEq,A,
       Pi.zero_apply,map_zero,zero_add,mul_one,mul_zero,add_zero,zero_mul,e]}
     {simp only[S4_9,S4_4,Fin.sum_univ_three,map_add,map_mul,
       bind₁_C_right,bind₁_X_right,hri,↓reduceIte,Fin.reduceEq,A,
       Pi.zero_apply,map_zero,zero_add,mul_one,mul_zero,add_zero,zero_mul]
      rw[c r,if_neg hri]
      fin_cases i
      {have r0:M 0 0=0:=by simpa using a 0
       have r1:M 0 1=0:=by simpa using a 1
       have r2:M 0 2=1:=by simpa using a 2
       have f:q 0=0:=e
       simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,r0,r1,r2,f,↓reduceIte,
        Fin.reduceEq,map_zero,map_one,zero_add,mul_one,mul_zero,add_zero,zero_mul];ring}
      {have r0:M 1 0=0:=by simpa using a 0
       have r1:M 1 1=0:=by simpa using a 1
       have r2:M 1 2=1:=by simpa using a 2
       have h:q 1=0:=e
       simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,r0,r1,r2,h,↓reduceIte,
        Fin.reduceEq,map_zero,map_one,zero_add,mul_one,mul_zero,add_zero,zero_mul];ring}
      {have r0:M 2 0=0:=by simpa using a 0
       have r1:M 2 1=0:=by simpa using a 1
       have r2:M 2 2=1:=by simpa using a 2
       have k:q 2=0:=e
       simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,r0,r1,r2,k,↓reduceIte,
        Fin.reduceEq,map_zero,map_one,zero_add,mul_one,mul_zero,add_zero,zero_mul];ring}})]
  rw[d,g,map_mul,map_pow,bind₁_X_right];congr 2;simp[S4_9,S4_4,A,Fin.sum_univ_three,a,e]}
lemma S4_16 (G:S4_1 K) (p:S4_7 K) (i:Fin 3) (c:S4_1 K) (g:c.IsHomogeneous 1) (H:S4_1 K) (v:orderAtLeast G p 2) (y:(bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 2=c^2) (v0:transform G p i H):∀ q:S4_7 K,q i=0->eval q H=(eval (fun r=>if r=i then 1 else q r) c)^2:=by
 intro q hqi;let Gp:=bind₁ (fun r=>X r+C (p r)) G;have a:Gp=c^2+∑ m∈Gp.support.filter (fun m=>3<=m 0+m 1+m 2),
  monomial m (coeff m Gp):=by
  have h2:Gp.homogeneousComponent 2 =
   ∑ m∈Gp.support.filter (fun m=>m 0+m 1+m 2=2),monomial m (coeff m Gp):=by
   ext n;rw[coeff_homogeneousComponent,coeff_sum]
   by_cases hd:Finsupp.degree n=2
   {rw[if_pos hd];rw[S4_a] at hd
    by_cases hn:n∈Gp.support
    {rw[sum_eq_single n]
     {simp}
     {intro m _ hne;simp[coeff_monomial,hne]}
     {intro hnot;exact absurd (mem_filter.mpr ⟨hn,hd⟩) hnot}}
    {rw[S4_r hn];symm
     exact sum_eq_zero (fun m hm=>by
      rw[coeff_monomial,if_neg];intro hmn;subst hmn;exact hn (mem_filter.mp hm).1)}}
   {rw[if_neg hd];symm
    exact sum_eq_zero (fun m hm=>by
     rw[coeff_monomial,if_neg];intro hmn;subst hmn
     exact hd (by rw[S4_a];exact (mem_filter.mp hm).2))}
  rw[← y,h2]
  conv_lhs=>rw[as_sum Gp]
  rw[← Finset.sum_filter_add_sum_filter_not Gp.support (fun m=>m 0+m 1+m 2=2)];congr 1;refine sum_congr ?_ (fun _ _=>rfl)
  ext m;simp only[mem_filter];constructor
  {rintro ⟨hm,hne⟩;have z:2<=m 0+m 1+m 2:=(by rw[← S4_a];by_contra w;push Not at w;exact (S4_j hm) (v m w))
   exact ⟨hm,by omega⟩}
  {rintro ⟨hm,z⟩;exact ⟨hm,by omega⟩}
 have x:bind₁ (fun r=>C (p r)+X i*if r=i then 1 else X r) G =
  bind₁ (fun r=>X i*if r=i then 1 else X r) Gp:=by
  rw[bind₁_bind₁,show (fun r=>bind₁ (fun s=>X i*if s=i then 1 else X s) (X r+C (p r))) =
   (fun r=>C (p r)+X i*if r=i then 1 else X r) from funext (fun r=>by simp[add_comm])]
 have b:bind₁ (fun r=>X i*if r=i then 1 else X r) (c^2) =
  X i^2*(bind₁ (fun r=>if r=i then 1 else X r) c)^2:=by
  have h1:bind₁ (fun r=>X i*if r=i then 1 else X r) c =
   X i*bind₁ (fun r=>if r=i then 1 else X r) c:=by
   have f:=S4_0D c g
   conv_lhs=>rw[f]
   conv_rhs=>rw[f]
   fin_cases i<;>simp[Fin.sum_univ_three]<;>ring
  rw[map_pow,h1];ring
 let S3:=Gp.support.filter (fun m=>3<=m 0+m 1+m 2);have d:∀ m∈S3,∃ P:S4_1 K,
  bind₁ (fun r=>X i*if r=i then 1 else X r) (monomial m (coeff m Gp)) =
   X i^3*P:=fun m hm=>by
  have v1:3<=m 0+m 1+m 2:=(mem_filter.mp hm).2
  fin_cases i
  {refine ⟨monomial (S4_0 (m 0+m 1+m 2-3) (m 1) (m 2)) (coeff m Gp),?_⟩
   change bind₁ (fun j=>X 0*if j=0 then 1 else X j) (monomial m (coeff m Gp)) =
    X 0^3*monomial (S4_0 (m 0+m 1+m 2-3) (m 1) (m 2)) (coeff m Gp)
   rw[S4_0t m (coeff m Gp) (by omega),S4_3,S4_3];simp only[S4_g,S4_i,S4_h];have hp:(X (0:Fin 3):S4_1 K)^(m 0+m 1+m 2-2) =
    X 0*X 0^(m 0+m 1+m 2-3):=by rw[← pow_succ'];congr 1;omega
   rw[hp];ring}
  {refine ⟨monomial (S4_0 (m 0) (m 0+m 1+m 2-3) (m 2)) (coeff m Gp),?_⟩
   change bind₁ (fun j=>X 1*if j=1 then 1 else X j) (monomial m (coeff m Gp)) =
    X 1^3*monomial (S4_0 (m 0) (m 0+m 1+m 2-3) (m 2)) (coeff m Gp)
   rw[S4_0u m (coeff m Gp) (by omega),S4_3,S4_3];simp only[S4_g,S4_i,S4_h];have hp:(X (1:Fin 3):S4_1 K)^(m 0+m 1+m 2-2) =
    X 1*X 1^(m 0+m 1+m 2-3):=by rw[← pow_succ'];congr 1;omega
   rw[hp];ring}
  {refine ⟨monomial (S4_0 (m 0) (m 1) (m 0+m 1+m 2-3)) (coeff m Gp),?_⟩
   change bind₁ (fun j=>X 2*if j=2 then 1 else X j) (monomial m (coeff m Gp)) =
    X 2^3*monomial (S4_0 (m 0) (m 1) (m 0+m 1+m 2-3)) (coeff m Gp)
   rw[S4_0f m (coeff m Gp) (by omega),S4_3,S4_3];simp only[S4_g,S4_i,S4_h];have hp:(X (2:Fin 3):S4_1 K)^(m 0+m 1+m 2-2) =
    X 2*X 2^(m 0+m 1+m 2-3):=by rw[← pow_succ'];congr 1;omega
   rw[hp];ring}
 have k:X i^3∣bind₁ (fun r=>X i*if r=i then 1 else X r)
  (∑ m∈S3,monomial m (coeff m Gp)):=by
  rw[map_sum];refine Finset.dvd_sum (fun m hm=>?_)
  obtain ⟨P,hP⟩:=d m hm;exact ⟨P,hP⟩
 obtain ⟨R,hR⟩:=k;have e:H=(bind₁ (fun r=>if r=i then 1 else X r) c)^2+X i*R:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero i));have h:bind₁ (fun r=>X i*if r=i then 1 else X r) Gp=X i^2*H:=by
   rw[← x];exact v0
  rw[← h,a,map_add,b,hR];ring
 rw[e,map_add,map_mul,eval_X,hqi,zero_mul,add_zero,map_pow,S4_u];have t:(fun r=>eval q (if r=i then 1 else X r))=fun r=>if r=i then 1 else q r:=
  funext (fun r=>by by_cases hri:r=i<;>simp[hri])
 rw[t]
lemma S4_1v [IsAlgClosed K] (G:S4_1 K) (p:S4_7 K) (i:Fin 3) (vk:S4_1 K) (vn:vk.IsHomogeneous 1) (vh:vk≠0) (H:S4_1 K) (vA:orderAtLeast G p 2) (vN:(bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 2=vk^2) (vB:¬vk∣(bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 3) (vM:transform G p i H):{q∈SingSet H|q i=0}.Finite:=by
 let u:S4_7 K:=fun r=>coeff (Finsupp.single r 1) vk
 have z:vk=∑ r:Fin 3,C (u r)*X r:=S4_0D vk vn;have vm:∃ r:Fin 3,u r≠0:=by
  by_contra vE;push Not at vE
  apply vh;rw[z];simp[vE]
 have g:∀ q∈SingSet H,q i=0 ->
  ∑ r:Fin 3,u r*(if r=i then 1 else q r)=0:=fun q hq hqi=>by
  have h0:=S4_16 G p i vk vn H vA vN vM q hqi;rw[hq.1] at h0;have vL:=eq_zero_of_pow_eq_zero h0.symm;rw[z] at vL;simpa[Fin.sum_univ_three] using vL
 by_cases hother:∃ j:Fin 3,j≠i/\u j≠0
 {obtain ⟨vq,vo,vy⟩:=hother
  let w:S4_7 K:=fun r =>
   if r=i then 1 else if r=vq then -u i*(u vq)⁻¹ else 0
  have v0:w i=1:=by simp[w]
  have v2:∑ r:Fin 3,u r*w r=0:=by
   fin_cases i<;>fin_cases vq<;>(try exact absurd rfl vo)<;>
    (simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] at vy;
     simp only[w,Fin.sum_univ_three,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add];field_simp[vy];ring)
  obtain ⟨a,e,y,v8,v5⟩:=
   S4_14 i u w vm v0 v2
  let q0:S4_7 K:=fun r=>if r=i then 0 else w r
  have vl:q0 i=0:=by simp[q0]
  have v:∀ r:Fin 3,a r 2=if r=i then 1 else q0 r:=fun r=>by
   rw[v8 r];by_cases hri:r=i<;>simp[q0,hri,v0]
  let b:=bind₁ (S4_9 p a) G;let d:S4_e K:=fun r s=>if s=2 then (if r=i then 1 else 0) else a r s
  let vd:=bind₁ (S4_9 q0 d) H;obtain ⟨v3,vH⟩:=S4_15 G p q0 i vl H vM a y v;have x:det3 d≠0:=by rw[v3];exact e
  have v6:orderAtLeast b 0 2:=(S4_Z G p a e 2).mpr vA;let v1:=b.homogeneousComponent 3;have ve:v1=bind₁ (S4_4 a) ((bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 3):=(by dsimp only[v1,b];rw[S4_D,S4_v])
  let f:Polynomial K:=
   eval₂ Polynomial.C (fun r:Fin 3=>if r=0 then 0 else if r=1 then Polynomial.X else 1) v1
  have vb:∀ k:ℕ,k<=3->f.coeff k=coeff (S4_0 0 k (3-k)) v1:=fun k hk=>by
   let vJ:=eval₂Hom Polynomial.C (fun r:Fin 3=>if r=0 then (0:Polynomial K) else if r=1 then Polynomial.X else 1);change (vJ v1).coeff k=_
   conv_lhs=>rw[as_sum v1]
   rw[map_sum,Polynomial.finsetSum_coeff];have vv:∀ m∈v1.support,
    (vJ (monomial m (coeff m v1))).coeff k =
     if m=S4_0 0 k (3-k) then coeff m v1 else 0:=fun m hm=>by
    have hdeg:m 0+m 1+m 2=3:=
     S4_K (homogeneousComponent_isHomogeneous 3 b) hm
    rw[S4_3];simp only[vJ,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',↓reduceIte,Fin.reduceEq,one_pow,mul_one]
    by_cases h0:m 0=0
    {simp only[h0,pow_zero,mul_one,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
     by_cases h1:k=m 1
     {rw[if_pos h1,if_pos (by ext r;fin_cases r<;>simp[S4_0,h0,h1]<;>omega)];ring}
     {rw[if_neg h1,if_neg (fun heq=>h1 (by have:=S4_8 1 heq;simp at this;exact this.symm))];ring}}
    {simp only[zero_pow h0,mul_zero,zero_mul,Polynomial.coeff_zero];rw[if_neg (fun heq=>h0 (by have:=S4_8 0 heq;simp at this;exact this))]}
   rw[sum_congr rfl vv]
   by_cases hmem:S4_0 0 k (3-k)∈v1.support
   {rw[sum_eq_single (S4_0 0 k (3-k))]
    {simp}
    {intro m _ hne;simp[hne]}
    {intro hnot;exact absurd hmem hnot}}
   {rw[S4_r hmem];exact sum_eq_zero (fun m hm=>if_neg (fun heq=>hmem (by rw[← heq];exact hm)))}
  have vz:f≠0:=fun h0=>by
   have vj:X 0∣v1:=S4_0C v1 (fun m hm=>by
    by_contra vQ;push Not at vQ
    have vP:m 0=0:=by omega
    have hdeg:m 0+m 1+m 2=3:=
     S4_K (homogeneousComponent_isHomogeneous 3 b) hm
    have hc:=vb (m 1) (by omega);rw[h0,Polynomial.coeff_zero] at hc;have vC:m=S4_0 0 (m 1) (3-m 1):=(by rw[S4_c m];simp[vP,show m 2=3-m 1 by omega])
    exact (S4_j hm) (vC ▸ hc.symm))
   obtain ⟨Q,hQ⟩:=vj;apply vB;refine ⟨bind₁ (S4_4 (S4_6 a)) Q,?_⟩
   have vx:=congrArg (bind₁ (S4_4 (S4_6 a))) hQ;rw[ve,S4_L a e,map_mul] at vx;have v7:bind₁ (S4_4 (S4_6 a)) (X 0)=vk:=(by rw[z,← v5,S4_L a e])
   rwa[v7] at vx
  let φ:K->S4_7 K:=fun t r=>q0 r+d r 1*t
  have vr:{q∈SingSet H|q i=0}⊆φ '' (f.roots.toFinset:Set K):=by
   rintro q ⟨hq,hqi⟩
   let q':S4_7 K:=fun r=>∑ s:Fin 3,S4_6 d r s*(q s-q0 s)
   have vi:∀ r:Fin 3,q0 r+∑ s:Fin 3,d r s*q' s=q r:=fun r=>by
    have h0:=S4_Y d x r 0;have h1:=S4_Y d x r 1;have h2:=S4_Y d x r 2;simp only[S4_l,Fin.sum_univ_three] at h0 h1 h2;simp only[q',Fin.sum_univ_three]
    fin_cases r<;>
     (simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,↓reduceIte,Fin.reduceEq] at h0 h1 h2 ⊢;
      linear_combination (q 0-q0 0)*h0+(q 1-q0 1)*h1+(q 2-q0 2)*h2)
   have vg:q' 2=0:=by
    have:=vi i
    have vs:∀ s:Fin 3,d i s=if s=2 then 1 else 0:=fun s=>by
     fin_cases s<;>simp[d,y]
    simp only[vs,vl,hqi,Fin.sum_univ_three,↓reduceIte,Fin.reduceEq,
     zero_mul,one_mul,zero_add] at this
    exact this
   have vD:q' 0=0:=by
    have va:=g q hq hqi;have vc:∑ r:Fin 3,u r*(if r=i then 1 else q r) =
     ∑ s:Fin 3,(∑ r:Fin 3,u r*a r s)*(if s=2 then 1 else q' s):=by
     have hv:∀ r:Fin 3,(if r=i then (1:K) else q r) =
      ∑ s:Fin 3,a r s*(if s=2 then 1 else q' s):=fun r=>by
      by_cases hri:r=i
      {subst hri;simp[Fin.sum_univ_three,y]}
      {rw[if_neg hri,← vi r];have vI:q0 r=a r 2:=by rw[v r,if_neg hri]
       rw[vI,Fin.sum_univ_three,Fin.sum_univ_three];simp only[d,Fin.reduceEq,↓reduceIte,mul_one,vg,mul_zero,add_zero];ring}
     simp only[hv,Fin.sum_univ_three];ring
    have v4:∀ s:Fin 3,∑ r:Fin 3,u r*a r s=if s=0 then 1 else 0:=fun s=>by
     have:=congrArg (coeff (Finsupp.single s 1)) v5
     have vK:bind₁ (S4_4 a) (∑ r:Fin 3,C (u r)*X r) =
      ∑ t:Fin 3,C (∑ r:Fin 3,u r*a r t)*X t:=by
      simp only[S4_4,Fin.sum_univ_three,map_add,map_mul,bind₁_C_right,bind₁_X_right];ring
     rw[vK,Fin.sum_univ_three,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X,coeff_X,coeff_X] at this
     fin_cases s<;>simpa[Finsupp.single_left_inj (one_ne_zero:(1:ℕ)≠0)] using this
    rw[vc,Fin.sum_univ_three,v4 0,v4 1,v4 2] at va;simpa using va
   have vw:q=φ (q' 1):=(by ext r;rw[← vi r,Fin.sum_univ_three,vD,vg];simp[φ])
   have vF:eval q' (pderiv 2 vd)=0:=by
    have hpd:=congrArg (eval q') (S4_U (S4_9 q0 d) H 2);rw[map_sum] at hpd;change eval q' (pderiv 2 vd)=_ at hpd;rw[hpd];refine sum_eq_zero (fun r _=>?_)
    rw[map_mul,S4_u]
    have:(fun s=>eval q' (S4_9 q0 d s))=q:=by
     ext s;simp only[S4_9,S4_4,map_add,eval_C,map_sum,map_mul,eval_X];exact vi s
    rw[this,hq.2 r,zero_mul]
   have vp:=S4_0v b vd v6 vH;have vf:eval q' (pderiv 2 vd)=f.eval (q' 1):=by
    have vt:f.eval (q' 1) =
     eval (fun r:Fin 3=>if r=0 then 0 else if r=1 then q' 1 else 1) v1:=by
     dsimp only[f]
     rw[show (f.eval (q' 1))=Polynomial.evalRingHom (q' 1)
      (eval₂ Polynomial.C (fun r:Fin 3=>if r=0 then 0 else if r=1 then Polynomial.X else 1) v1) from rfl]
     induction v1 using MvPolynomial.induction_on with
     | C c=>simp
     | add p₁ p₂ hp₁ hp₂ =>
      rw[eval₂_add,map_add,eval_add,hp₁,hp₂]
     | mul_X p₁ r hp₁ =>
      rw[eval₂_mul,map_mul,eval_mul,hp₁,eval₂_X,eval_X]
      fin_cases r<;>simp[Polynomial.coe_evalRingHom]
    rw[vt,vp];dsimp only[S4_b];rw[map_sum,map_sum];have v9:v1 =
     ∑ m∈b.support.filter (fun m=>m 0+m 1+m 2=3),monomial m (coeff m b):=by
     ext n;rw[coeff_homogeneousComponent,coeff_sum]
     by_cases hd:Finsupp.degree n=3
     {rw[if_pos hd];rw[S4_a] at hd
      by_cases hn:n∈b.support
      {rw[sum_eq_single n]
       {simp}
       {intro m _ hne;simp[coeff_monomial,hne]}
       {intro hnot;exact absurd (mem_filter.mpr ⟨hn,hd⟩) hnot}}
      {rw[S4_r hn];symm
       exact sum_eq_zero (fun m hm=>by
        rw[coeff_monomial,if_neg];intro hmn;subst hmn
        exact hn (mem_filter.mp hm).1)}}
     {rw[if_neg hd];symm
      exact sum_eq_zero (fun m hm=>by
       rw[coeff_monomial,if_neg];intro hmn;subst hmn
       exact hd (by rw[S4_a];exact (mem_filter.mp hm).2))}
    rw[v9];simp_rw[map_sum];have vu:∀ m∈b.support,
     eval q' (pderiv 2 (monomial (S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)) (coeff m b))) =
      if m 0+m 1+m 2=3 then
       eval (fun r:Fin 3=>if r=0 then 0 else if r=1 then q' 1 else 1)
        (monomial m (coeff m b))
      else 0:=fun m hm=>by
     have vR:2<=m 0+m 1+m 2:=(S4_q b 2).mp v6 m hm;rw[S4_3,S4_g,S4_i,S4_h]
     by_cases hd3:m 0+m 1+m 2=3
     {rw[if_pos hd3,S4_3,show m 0+m 1+m 2-2=1 by omega];simp[pderiv_X,vD,vg]}
     {rw[if_neg hd3]
      by_cases hd2:m 0+m 1+m 2=2
      {simp[show m 0+m 1+m 2-2=0 by omega,pderiv_X]}
      {have vS:2<=m 0+m 1+m 2-2:=by omega
       rw[show (pderiv 2 (C (coeff m b)*X 0^(m 0)*X 1^(m 1)*X 2^(m 0+m 1+m 2-2)):
        S4_1 K) =
        C (coeff m b)*X 0^(m 0)*X 1^(m 1) *
         ((m 0+m 1+m 2-2:ℕ) • X 2^(m 0+m 1+m 2-2-1)) by
         simp[pderiv_X,pderiv_pow]]
       simp[vg,zero_pow (show m 0+m 1+m 2-2-1≠0 by omega)]}}
    rw[sum_congr rfl vu,Finset.sum_filter]
   refine ⟨q' 1,?_,vw.symm⟩
   simp only[Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots vz,
    Polynomial.IsRoot.def]
   rwa[← vf]
  exact ((f.roots.toFinset.finite_toSet).image φ).subset vr}
 {push Not at hother
  have vr:{q∈SingSet H|q i=0}=∅:=by
   ext q;simp only[Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_and];intro hq hqi;have va:=g q hq hqi;have vO:u i≠0:=by
    obtain ⟨r,hr⟩:=vm
    by_cases hri:r=i
    {rwa[← hri]}
    {exact absurd (hother r hri) hr}
   have vG:∑ r:Fin 3,u r*(if r=i then 1 else q r)=u i:=by
    rw[sum_eq_single i]
    {simp}
    {intro r _ hne;simp[hother r hne]}
    {intro h;exact absurd (Finset.mem_univ i) h}
   rw[vG] at va;exact vO va
  rw[vr];exact Set.finite_empty}
lemma S4_17 (a b:S4_1 K) (k:ℕ) {n:S4_5} (hn:n∈((a+b)^k).support):∃ t ≤ k,n∈(a^t*b^(k-t)).support:=by
 rw[add_pow] at hn;obtain ⟨t,ht,c⟩:=S4_E (hn);rw[Finset.mem_range] at ht;refine ⟨t,Nat.le_of_lt_succ ht,?_⟩
 have d:a^t*b^(k-t)*(k.choose t:S4_1 K) =
  C ((k.choose t:ℕ): K)*(a^t*b^(k-t)):=by simp[mul_comm]
 rw[d] at c;exact S4_0A _ _ c
lemma S4_00 (p q:S4_1 K) {n:S4_5} (hn:n∈(p*q).support):∃ u∈p.support,∃ v∈q.support,u+v=n:=by
 by_contra h;push Not at h
 apply S4_j hn;rw[coeff_mul]
 exact sum_eq_zero (fun x hx=>by
  by_cases hu:x.1∈p.support
  {have hv:x.2∉q.support:=fun hv=>h x.1 hu x.2 hv (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
   rw[S4_r hv,mul_zero]}
  {rw[S4_r hu,zero_mul]})
lemma S4_18 (e:K) (c:K) (m n:S4_5) (hn:n∈(C c*(X 0+C e*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2):S4_1 K).support):∃ t ≤ m 0,n=S4_0 t (m 1) (m 2+2*(m 0-t)):=by
 have h1:n∈((X 0+C e*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2):
  S4_1 K).support:=by
  rw[show (C c*(X 0+C e*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2):
   S4_1 K) =
   C c*((X 0+C e*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2)) by ring] at hn
  exact S4_0A _ _ hn
 obtain ⟨u,hu,v,hv,y⟩:=S4_00 _ _ h1;obtain ⟨w,q,j,p,rfl⟩:=S4_00 _ _ hu;obtain ⟨t,ht,s⟩:=S4_17 (X 0) (C e*X 2^2) (m 0) q;obtain ⟨g,x,f,k,rfl⟩:=S4_00 _ _ s;have a:g=S4_0 t 0 0:=
  S4_z (S4_0 t 0 0) g (1:K) (by simpa using x)
 have d:f=S4_0 0 0 (2*(m 0-t)):=by
  rw[mul_pow,← pow_mul,← map_pow] at k;exact S4_z (S4_0 0 0 (2*(m 0-t))) f (e^(m 0-t))
   (by simpa using k)
 have b:j=S4_0 0 (m 1) 0:=
  S4_z (S4_0 0 (m 1) 0) j (1:K) (by simpa using p)
 have h:v=S4_0 0 0 (m 2):=
  S4_z (S4_0 0 0 (m 2)) v (1:K) (by simpa using hv)
 refine ⟨t,ht,?_⟩
 rw[← y,a,d,b,h];ext r;fin_cases r<;>simp[S4_0]<;>ring
lemma S4_1w (s:K) (c:K) (m n:S4_5) (hn:n∈(C c*X 0^(m 0)*(X 1+C s*X 2^2)^(m 1)*X 2^(m 2):S4_1 K).support):∃ t ≤ m 1,n=S4_0 (m 0) t (m 2+2*(m 1-t)):=by
 have h1:n∈(X 0^(m 0)*(X 1+C s*X 2^2)^(m 1)*X 2^(m 2):
  S4_1 K).support:=by
  rw[show (C c*X 0^(m 0)*(X 1+C s*X 2^2)^(m 1)*X 2^(m 2):
   S4_1 K) =
   C c*(X 0^(m 0)*(X 1+C s*X 2^2)^(m 1)*X 2^(m 2)) by ring] at hn
  exact S4_0A _ _ hn
 obtain ⟨u,hu,v,hv,y⟩:=S4_00 _ _ h1;obtain ⟨e,p,x,k,rfl⟩:=S4_00 _ _ hu;obtain ⟨t,ht,q⟩:=S4_17 (X 1) (C s*X 2^2) (m 1) k;obtain ⟨g,w,f,j,rfl⟩:=S4_00 _ _ q;have b:e=S4_0 (m 0) 0 0:=
  S4_z (S4_0 (m 0) 0 0) e (1:K) (by simpa using p)
 have a:g=S4_0 0 t 0:=
  S4_z (S4_0 0 t 0) g (1:K) (by simpa using w)
 have d:f=S4_0 0 0 (2*(m 1-t)):=by
  rw[mul_pow,← pow_mul,← map_pow] at j;exact S4_z (S4_0 0 0 (2*(m 1-t))) f (s^(m 1-t))
   (by simpa using j)
 have h:v=S4_0 0 0 (m 2):=
  S4_z (S4_0 0 0 (m 2)) v (1:K) (by simpa using hv)
 refine ⟨t,ht,?_⟩
 rw[← y,b,a,d,h];ext r;fin_cases r<;>simp[S4_0]<;>ring
lemma S4_19 (P:S4_1 K) (T:Finset (S4_5)):P=(∑ m∈T,monomial m (coeff m P)) + (∑ m∈P.support \ T,monomial m (coeff m P)):=by
 have h1:∑ m∈T,monomial m (coeff m P) =
  ∑ m∈P.support ∩ T,monomial m (coeff m P):=by
  symm;refine Finset.sum_subset Finset.inter_subset_right (fun m hm hnot=>?_)
  have a:m∉P.support:=fun h=>hnot (Finset.mem_inter.mpr ⟨h,hm⟩)
  rw[S4_r a,monomial_zero]
 rw[h1,add_comm,← Finset.sum_union (Finset.disjoint_sdiff_inter P.support T),
  Finset.sdiff_union_inter]
 exact as_sum P
lemma S4_1x (Gt:S4_1 K) (p:K)
 (hdeg:Gt.totalDegree<=4) (vd:orderAtLeast Gt 0 2)
 (ve:Gt.homogeneousComponent 2=X 0^2)
 (v4:coeff (S4_0 0 0 3) Gt=0)
 (v6:coeff (S4_0 0 1 2) Gt=0)
 (v0:coeff (S4_0 1 0 2) Gt=-2*p)
 (y:coeff (S4_0 0 0 4) Gt=p^2):
 let S:Fin 3->S4_1 K:=
  fun r=>if r=0 then X 0+C p*X 2^2 else X r
 let G':=bind₁ S Gt;let R':=G'-X 0^2
 G'=X 0^2+R' /\
 coeff (S4_0 0 3 0) G'=coeff (S4_0 0 3 0) Gt /\
 coeff (S4_0 0 2 1) G'=coeff (S4_0 0 2 1) Gt /\
 (∀ n∈R'.support,
  3<=n 0+n 1+n 2 /\
  (n 0=0/\n 1=0->5<=n 2) /\
  (n 0=0/\n 1=1->3<=n 2) /\
  (n 0=1/\n 1=0->3<=n 2) /\
  (n 0=1/\n 1=1->1<=n 2)):=by
 intro S G' R';let T:Finset (S4_5):={S4_0 2 0 0,S4_0 1 0 2,S4_0 0 0 4};let c:=∑ m∈Gt.support \ T,monomial m (coeff m Gt);have v1:coeff (S4_0 2 0 0) Gt=1:=by
  have:=congrArg (coeff (S4_0 2 0 0)) ve
  rw[coeff_homogeneousComponent,if_pos (by simp[S4_a]),
   show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
    rw[S4_3];simp,coeff_monomial,if_pos rfl] at this
  exact this
 have w:Gt=X 0^2+C (-2*p)*X 0*X 2^2+C (p^2)*X 2^4+c:=by
  rw[S4_19 Gt T];have hT:∑ m∈T,monomial m (coeff m Gt) =
   X 0^2+C (-2*p)*X 0*X 2^2+C (p^2)*X 2^4:=by
   have vc:S4_0 2 0 0≠S4_0 1 0 2:=fun h=>by
    have:=S4_8 0 h;simp at this
   have v3:S4_0 2 0 0≠S4_0 0 0 4:=fun h=>by
    have:=S4_8 0 h;simp at this
   have vb:S4_0 1 0 2≠S4_0 0 0 4:=fun h=>by
    have:=S4_8 0 h;simp at this
   dsimp only[T]
   rw[Finset.sum_insert (by simp[vc,v3]),Finset.sum_insert (by simp[vb]),
    Finset.sum_singleton,v1,v0,y,
    S4_3,S4_3,S4_3]
   simp;ring
  rw[hT]
 have s:R'=bind₁ S c:=by
  dsimp only[R',G'];have v7:bind₁ S (X 0^2+C (-2*p)*X 0*X 2^2+C (p^2)*X 2^4) =
   X 0^2:=by
   simp only[S,map_add,map_mul,map_pow,bind₁_C_right,bind₁_X_right,
    ↓reduceIte,Fin.reduceEq,map_neg,map_ofNat]
   ring
  rw[w,map_add,v7];ring
 have g:∀ m∈Gt.support \ T,
  3<=m 0+m 1+m 2/\m 0+m 1+m 2<=4 /\
  m≠S4_0 0 0 3/\m≠S4_0 0 1 2 /\
  m≠S4_0 1 0 2/\m≠S4_0 0 0 4:=fun m hm=>by
  have ⟨hms,hmT⟩:=mem_sdiff.mp hm;have vf:2<=m 0+m 1+m 2:=(S4_q Gt 2).mp vd m hms;have z:m 0+m 1+m 2<=4:=
   le_trans (by rw[← S4_a];exact le_totalDegree hms) hdeg
  have v3:m 0+m 1+m 2≠2:=fun h2=>by
   have:=congrArg (coeff m) ve
   rw[coeff_homogeneousComponent,if_pos (by rw[S4_a];exact h2),
    show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
     rw[S4_3];simp,coeff_monomial] at this
   split_ifs at this with heq
   {subst heq;exact hmT (by simp[T])}
   {exact (S4_j hms) this}
  refine ⟨by omega,z,?_,?_,?_,?_⟩
  {intro h;subst h;exact (S4_j hms) v4}
  {intro h;subst h;exact (S4_j hms) v6}
  {intro h;exact hmT (by simp[T,h])}
  {intro h;exact hmT (by simp[T,h])}
 have q:∀ n∈R'.support,
  3<=n 0+n 1+n 2 /\
  (n 0=0/\n 1=0->5<=n 2) /\
  (n 0=0/\n 1=1->3<=n 2) /\
  (n 0=1/\n 1=0->3<=n 2) /\
  (n 0=1/\n 1=1->1<=n 2):=fun n hn=>by
  rw[s] at hn;dsimp only[c] at hn;rw[map_sum] at hn;obtain ⟨m,hm,e⟩:=S4_E (hn);have v:bind₁ S (monomial m (coeff m Gt)) =
   C (coeff m Gt)*(X 0+C p*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2):=by
   rw[S4_3];simp[S]
  rw[v] at e;obtain ⟨t,ht,rfl⟩:=S4_18 p (coeff m Gt) m n e;have ⟨hge3,z,h003,h012,h102,h004⟩:=g m hm;simp only[S4_g,S4_i,S4_h];refine ⟨by omega,?_,?_,?_,?_⟩
  {rintro ⟨ht0,hm10⟩
   by_contra v5;push Not at v5
   have:(m 0=0/\m 2=3)\/(m 0=0/\m 2=4)\/(m 0=1/\m 2=2):=by omega
   rcases this with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
   {exact h003 (by rw[S4_c m];simp[a,hm10,b])}
   {exact h004 (by rw[S4_c m];simp[a,hm10,b])}
   {exact h102 (by rw[S4_c m];simp[a,hm10,b])}}
  {rintro ⟨ht0,hm11⟩
   by_contra v5;push Not at v5
   have:m 0=0/\m 2=2:=by omega
   exact h012 (by rw[S4_c m];simp[this.1,hm11,this.2])}
  {rintro ⟨ht1,hm10⟩
   by_contra v5;push Not at v5
   have:m 0=1/\m 2=2:=by omega
   exact h102 (by rw[S4_c m];simp[this.1,hm10,this.2])}
  {rintro ⟨ht1,hm11⟩;omega}
 have d:∀ (j k:ℕ),k<=1 ->
  coeff (S4_0 0 j k) G'=coeff (S4_0 0 j k) Gt:=fun j k hk=>by
  have f:G'=X 0^2+bind₁ S c:=by rw[← s];dsimp only[R'];ring
  rw[f,coeff_add,
   show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
    rw[S4_3];simp,coeff_monomial,
   if_neg (fun h=>by have:=S4_8 0 h;simp at this),
   zero_add]
  dsimp only[c];rw[map_sum,coeff_sum];have x:∀ m∈Gt.support \ T,
   coeff (S4_0 0 j k) (bind₁ S (monomial m (coeff m Gt))) =
    if m=S4_0 0 j k then coeff m Gt else 0:=fun m _=>by
   by_cases heq:m=S4_0 0 j k
   {subst heq;rw[if_pos rfl,S4_3]
    simp only[S,map_mul,map_pow,bind₁_C_right,bind₁_X_right,S4_g,S4_i,
     S4_h,pow_zero,mul_one,Fin.reduceEq,↓reduceIte]
    rw[show C (coeff (S4_0 0 j k) Gt)*X 1^j*X 2^k =
     monomial (S4_0 0 j k) (coeff (S4_0 0 j k) Gt) by rw[S4_3];simp,
     coeff_monomial,if_pos rfl]}
   {rw[if_neg heq];by_contra va
    have e:=mem_support_iff.mpr va;have v:bind₁ S (monomial m (coeff m Gt)) =
     C (coeff m Gt)*(X 0+C p*X 2^2)^(m 0)*X 1^(m 1)*X 2^(m 2):=by
     rw[S4_3];simp[S]
    rw[v] at e;obtain ⟨t,ht,v9⟩:=S4_18 p (coeff m Gt) m (S4_0 0 j k) e;have h0:=S4_8 0 v9;have h1:=S4_8 1 v9;have h2:=S4_8 2 v9;simp at h0 h1 h2;apply heq;rw[S4_c m];simp[show m 0=0 by omega,h1.symm,show m 2=k by omega]}
  rw[sum_congr rfl x]
  by_cases e:S4_0 0 j k∈Gt.support \ T
  {rw[sum_eq_single (S4_0 0 j k)]
   {simp}
   {intro m _ va;simp[va]}
   {intro hnot;exact absurd e hnot}}
  {have v8:S4_0 0 j k∉T:=by
    simp only[T,Finset.mem_insert,Finset.mem_singleton,not_or];refine ⟨?_,?_,?_⟩
    {intro h;have:=S4_8 0 h;simp at this}
    {intro h;have:=S4_8 0 h;simp at this}
    {intro h;have:=S4_8 2 h;simp at this;omega}
   have v2:S4_0 0 j k∉Gt.support:=fun hs =>
    e (mem_sdiff.mpr ⟨hs,v8⟩)
   rw[S4_r v2]
   exact sum_eq_zero (fun m hm=>by
    rw[if_neg];intro h;exact e (by rwa[← h]))}
 exact ⟨by dsimp only[R'];ring,d 3 0 (by omega),d 2 1 (by omega),q⟩
lemma S4_1y (v3:S4_1 K) (b a:K) (va:v3=X 0^2+C b*X 2*X 1^2+C a*X 1^3+(v3-X 0^2-C b*X 2*X 1^2-C a*X 1^3)) (j:∀ n∈(v3-X 0^2-C b*X 2*X 1^2-C a*X 1^3).support,3<=n 0+n 1+n 2 /\ (n 0=0/\n 1=0->6<=n 2) /\ (n 0=0/\n 1=1->4<=n 2) /\ (n 0=0/\n 1=2->2<=n 2) /\ (n 0=0/\n 1=3->1<=n 2) /\ (n 0=1/\n 1=0->3<=n 2) /\ (n 0=1/\n 1=1->1<=n 2)):∃ (q A0 A1 h3 h4 f g:S4_1 K),v3=X 0^2*(1+q)+X 0*(A0+X 1*A1) + C b*X 2*X 1^2+X 1^2*(C a*X 1+X 2*h3+X 1^2*h4) + X 1*f+g /\ eval 0 q=0/\eval 0 A1=0/\eval 0 h3=0 /\ (∀ m∈A0.support,m 0=0/\m 1=0/\3<=m 2) /\ (∀ m∈f.support,m 0=0/\m 1=0/\4<=m 2) /\ (∀ m∈g.support,m 0=0/\m 1=0/\6<=m 2) /\ (∀ m∈A1.support,m 0=0) /\ (∀ m∈h3.support,m 0=0) /\ (∀ m∈h4.support,m 0=0):=by
 let R:=v3-X 0^2-C b*X 2*X 1^2-C a*X 1^3;let v8:=R.support.filter (fun m=>2<=m 0);let w:=R.support.filter (fun m=>m 0=1/\m 1=0);let v:=R.support.filter (fun m=>m 0=1/\1<=m 1);let x:=R.support.filter (fun m=>m 0=0/\(m 1=2\/m 1=3));let t:=R.support.filter (fun m=>m 0=0/\4<=m 1);let v7:=R.support.filter (fun m=>m 0=0/\m 1=1);let v9:=R.support.filter (fun m=>m 0=0/\m 1=0);let q:=∑ m∈v8,monomial (S4_0 (m 0-2) (m 1) (m 2)) (coeff m R);let A0:=∑ m∈w,monomial (S4_0 0 0 (m 2)) (coeff m R);let A1:=∑ m∈v,monomial (S4_0 0 (m 1-1) (m 2)) (coeff m R);let h3:=∑ m∈x,monomial (S4_0 0 (m 1-2) (m 2-1)) (coeff m R);let h4:=∑ m∈t,monomial (S4_0 0 (m 1-4) (m 2)) (coeff m R);let f:=∑ m∈v7,monomial (S4_0 0 0 (m 2)) (coeff m R);let g:=∑ m∈v9,monomial (S4_0 0 0 (m 2)) (coeff m R);have p:∀ (P:S4_1 K),
  (∀ m∈P.support,1<=m 0+m 1+m 2)->eval 0 P=0:=fun P hP=>by
  rw[← S4_0z];by_contra vd
  have:=hP 0 (mem_support_iff.mpr vd);simp at this
 have c:∀ {s:Finset (S4_5)} {φ:(S4_5)->(S4_5)} {n},
  n∈(∑ m∈s,monomial (φ m) (coeff m R)).support->∃ m∈s,n=φ m:=by
  intro s φ n hn;obtain ⟨m,hm,vc⟩:=S4_E (hn);exact ⟨m,hm,S4_w (vc)⟩
 have r:∀ (i:Fin 3) (k e:ℕ),e<=k ->
  (X i:S4_1 K)^k=X i^e*X i^(k-e):=fun i k e h=>by
  rw[← pow_add];congr 1;omega
 have z:R=X 0^2*q+X 0*A0+X 0*X 1*A1 +
  X 1^2*X 2*h3+X 1^4*h4+X 1*f+g:=by
  have v4:X 0^2*q=∑ m∈v8,monomial m (coeff m R):=by
   dsimp only[q];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have d:=(mem_filter.mp hm).2
   rw[S4_3,S4_3,S4_g,S4_i,S4_h,
    r 0 (m 0) 2 d];ring
  have v2:X 0*A0=∑ m∈w,monomial m (coeff m R):=by
   dsimp only[A0];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have ⟨d,hm1⟩:=(mem_filter.mp hm).2;rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,hm1];simp;ring
  have v1:X 0*X 1*A1=∑ m∈v,monomial m (coeff m R):=by
   dsimp only[A1];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have ⟨d,hm1⟩:=(mem_filter.mp hm).2
   rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,
    r 1 (m 1) 1 hm1];simp;ring
  have v0:X 1^2*X 2*h3=∑ m∈x,monomial m (coeff m R):=by
   dsimp only[h3];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;have ⟨_,_,_,h22,h23,_,_⟩:=j m hmR;have ve:1<=m 2:=by rcases hm1 with h|h<;>[exact le_trans (by norm_num) (h22 ⟨d,h⟩);exact h23 ⟨d,h⟩]
   rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,
    r 1 (m 1) 2 (by omega),r 2 (m 2) 1 ve];simp;ring
  have y:X 1^4*h4=∑ m∈t,monomial m (coeff m R):=by
   dsimp only[h4];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have ⟨d,hm1⟩:=(mem_filter.mp hm).2
   rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,
    r 1 (m 1) 4 hm1];simp;ring
  have v6:X 1*f=∑ m∈v7,monomial m (coeff m R):=by
   dsimp only[f];rw[Finset.mul_sum];refine sum_congr rfl (fun m hm=>?_)
   have ⟨d,hm1⟩:=(mem_filter.mp hm).2;rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,hm1];simp;ring
  have v5:g=∑ m∈v9,monomial m (coeff m R):=by
   dsimp only[g];refine sum_congr rfl (fun m hm=>?_)
   have ⟨d,hm1⟩:=(mem_filter.mp hm).2;rw[S4_3,S4_3,S4_g,S4_i,S4_h,d,hm1]
  rw[v4,v2,v1,v0,y,v6,v5];have hU:v8∪w∪v∪x∪t∪v7∪v9=R.support:=by
   ext m;simp only[Finset.mem_union,mem_filter,v8,w,v,x,t,v7,v9];constructor
   {intro h;rcases h with (((((h|h)|h)|h)|h)|h)|h<;>exact h.1}
   {intro hm
    by_cases h0:2<=m 0
    {left;left;left;left;left;left;exact ⟨hm,h0⟩}
    {by_cases h01:m 0=1
     {by_cases h10:m 1=0
      {left;left;left;left;left;right;exact ⟨hm,h01,h10⟩}
      {left;left;left;left;right;exact ⟨hm,h01,by omega⟩}}
     {have d:m 0=0:=by omega
      by_cases h10:m 1=0
      {right;exact ⟨hm,d,h10⟩}
      {by_cases vb:m 1=1
       {left;right;exact ⟨hm,d,vb⟩}
       {by_cases h123:m 1=2\/m 1=3
        {left;left;left;right;exact ⟨hm,d,h123⟩}
        {left;left;right;exact ⟨hm,d,by omega⟩}}}}}}
  conv_lhs=>rw[as_sum R,← hU]
  rw[Finset.sum_union,Finset.sum_union,Finset.sum_union,Finset.sum_union,
   Finset.sum_union,Finset.sum_union]
  all_goals
   refine Finset.disjoint_left.mpr (fun m h1 h2=>?_)
   simp only[Finset.mem_union,mem_filter,v8,w,v,x,t,v7,v9] at h1 h2;omega
 refine ⟨q,A0,A1,h3,h4,f,g,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 {change v3=_ at va;rw[va];change _+R=_;rw[z];ring}
 {refine p q (fun n hn=>?_)
  obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d⟩:=mem_filter.mp hm
  have:=(j m hmR).1;simp only[S4_g,S4_i,S4_h];omega}
 {refine p A1 (fun n hn=>?_)
  obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;have vb:=(j m hmR).2.2.2.2.2.2;simp only[S4_g,S4_i,S4_h]
  by_cases h1:m 1=1
  {have:=vb ⟨d,h1⟩;omega}
  {omega}}
 {refine p h3 (fun n hn=>?_)
  obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;have ⟨_,_,_,h22,h23,_,_⟩:=j m hmR;simp only[S4_g,S4_i,S4_h]
  rcases hm1 with h|h
  {have:=h22 ⟨d,h⟩;omega}
  {omega}}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;simp only[S4_g,S4_i,S4_h,true_and];exact (j m hmR).2.2.2.2.2.1 ⟨d,hm1⟩}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;simp only[S4_g,S4_i,S4_h,true_and];exact (j m hmR).2.2.1 ⟨d,hm1⟩}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;have ⟨hmR,d,hm1⟩:=mem_filter.mp hm;simp only[S4_g,S4_i,S4_h,true_and];exact (j m hmR).2.1 ⟨d,hm1⟩}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;simp}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;simp}
 {intro n hn;obtain ⟨m,hm,rfl⟩:=c hn;simp}
lemma S4_1z [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (hDn:DnProp.{u}) (G' H':S4_1 K) (b x μ:K) (hb:b≠0) (vE:(SingSet G').Finite) (vr:G'=X 0^2+(G'-X 0^2)) (vz:∀ m∈(G'-X 0^2).support,3<=m 0+m 1+m 2/\(m 0=0/\m 1=0->5<=m 2) /\ (m 0=0/\m 1=1->3<=m 2)/\(m 0=1/\m 1=0->3<=m 2) /\ (m 0=1/\m 1=1->1<=m 2)) (v0a:coeff (S4_0 0 2 1) G'=b) (v03:coeff (S4_0 0 1 3) G'=x) (v01:coeff (S4_0 0 0 5) G'=μ) (vt:transform G' 0 2 H') (x' y:Fin 3->L) (vk:∀ k,(1:S4_2)<=vc.v (x' k)) (vD:(1:S4_2)<=vc.v (y 0)) (vC:(1:S4_2)<=vc.v (y 1)) (v7:(1:S4_2)<=vc.v (y 2)) (v1:y 2≠0) (hxy:(fun j=>algebraMap K L ((0:S4_7 K) j)+y 2*if j=2 then 1 else y j)=x') (ve:aeval x' G'=0) (vq:∃ r,pd G' x' r≠0) (vI:∃ k,jPair vc.toDerivCtx x' k≠0):vc.isInt (omega vc.toDerivCtx G' x'):=by
 let R':=G'-X 0^2;let T:Finset (S4_5):={S4_0 0 2 1,S4_0 0 1 3,S4_0 0 0 5};let a:=∑ m∈R'.support \ T,monomial m (coeff m R');have vY:∀ j k,coeff (S4_0 0 j k) R'=coeff (S4_0 0 j k) G':=fun j k=>by
  dsimp only[R'];rw[coeff_sub,S4_0y,coeff_monomial,
   if_neg (fun h=>by have:=S4_8 0 h;simp at this),sub_zero]
 have v6:R'=C b*X 1^2*X 2+C x*X 1*X 2^3+C μ*X 2^5+a:=by
  rw[S4_19 R' T];dsimp only[T]
  rw[Finset.sum_insert (by simp[show S4_0 0 2 1≠S4_0 0 1 3 by intro h;have:=S4_8 1 h;simp at this,
   show S4_0 0 2 1≠S4_0 0 0 5 by intro h;have:=S4_8 1 h;simp at this]),
   Finset.sum_insert (by intro h;have:=S4_8 1 (Finset.mem_singleton.mp h);simp at this),
   Finset.sum_singleton,vY,vY,vY,v0a,v03,v01,
   S4_3,S4_3,S4_3];simp;ring
 have p:∀ m∈R'.support \ T,
  3<=m 0+m 1+m 2/\(m 0=0/\m 1=0->6<=m 2) /\
  (m 0=0/\m 1=1->4<=m 2)/\(m 0=0/\m 1=2->2<=m 2) /\
  (m 0=1/\m 1=0->3<=m 2)/\(m 0=1/\m 1=1->1<=m 2) /\
  5<=2*m 0+2*m 1+m 2/\(2*m 0+2*m 1+m 2=5->1<=m 0):=fun m hm=>by
  have ⟨hms,hmT⟩:=mem_sdiff.mp hm;have ⟨h3,h00,h01,h10,h11⟩:=vz m hms;have hne:∀ e∈T,m≠e:=fun e he h=>hmT (h ▸ he)
  have vT:m 0=0/\m 1=0->6<=m 2:=fun h=>by
   have:=h00 h;by_contra hlt;exact hne (S4_0 0 0 5) (by simp[T]) (by rw[S4_c m];simp[h.1,h.2,show m 2=5 by omega])
  have vO:m 0=0/\m 1=1->4<=m 2:=fun h=>by
   have:=h01 h;by_contra hlt;exact hne (S4_0 0 1 3) (by simp[T]) (by rw[S4_c m];simp[h.1,h.2,show m 2=3 by omega])
  have vL:m 0=0/\m 1=2->2<=m 2:=fun h=>by
   by_contra hlt;exact hne (S4_0 0 2 1) (by simp[T]) (by rw[S4_c m];simp[h.1,h.2,show m 2=1 by omega])
  refine ⟨h3,vT,vO,vL,h10,h11,?_,?_⟩
  {by_cases v8:m 0=0
   {by_cases hm1:m 1=0;· have:=vT ⟨v8,hm1⟩;omega
    {by_cases hm11:m 1=1;· have:=vO ⟨v8,hm11⟩;omega
     {by_cases hm12:m 1=2;· have:=vL ⟨v8,hm12⟩;omega
      {omega}}}}
   {by_cases hm01:m 0=1
    {by_cases hm1:m 1=0;· have:=h10 ⟨hm01,hm1⟩;omega
     {omega}}
    {omega}}}
  {intro h5;by_contra h0;push Not at h0;have v8:m 0=0:=by omega
   by_cases hm1:m 1=0;· have:=vT ⟨v8,hm1⟩;omega
   {by_cases hm11:m 1=1;· have:=vO ⟨v8,hm11⟩;omega
    {by_cases hm12:m 1=2;· have:=vL ⟨v8,hm12⟩;omega
     {omega}}}}
 let vN:=∑ m∈R'.support \ T,monomial (S4_f m) (coeff m R');have vf:H'=X 0^2+C b*X 1^2*X 2+C x*X 1*X 2^2+C μ*X 2^3+vN:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (2:Fin 3)));have v08:bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) G'=X 2^2*H':=by
   simpa[transform] using vt
  rw[← v08,vr];change bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) (X 0^2+R')=_;rw[v6];have v05:bind₁ (fun j:Fin 3=>X 2*if j=2 then 1 else X j) a=X 2^2*vN:=by
   dsimp only[a,vN];rw[map_sum,Finset.mul_sum];exact sum_congr rfl (fun m hm=>S4_0f m (coeff m R') (le_trans (by norm_num) (p m hm).1))
  simp only[map_add];rw[v05];simp[map_mul,map_pow,bind₁_X_right];ring
 have vm:∀ n∈vN.support,3<=n 0+n 1+n 2/\1<=n 2:=fun n hn=>by
  obtain ⟨m,hm,v3⟩:=S4_E (hn);have v0c:=S4_w (v3);subst v0c;have hp:=p m hm;simp only[S4_f,S4_g,S4_i,S4_h];omega
 have z:∀ n∈(C b*X 1^2*X 2+C x*X 1*X 2^2+C μ*X 2^3+vN).support,
  3<=n 0+n 1+n 2:=
  S4_d (S4_d (S4_d (S4_t b 2 (by simp)) (S4_C x 2 (by simp)))
   (S4_O μ 3 (by simp))) (fun n hn=>(vm n hn).1)
 have vj:=S4_N H' _ (by rw[vf];ring) (fun n hn=>le_trans (by norm_num) (z n hn));let vb:Fin 3->S4_1 K:=fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j
 have v9:(fun r=>aeval y (vb r))=x':=by rw[← hxy];ext j;by_cases hj2:j=2<;>simp[vb,hj2]
 have v4:aeval y H'=0:=by
  have h1:y 2^2*aeval y H'=0:=by
   have:=congrArg (aeval y) vt;rw[aeval_bind₁] at this
   change aeval (fun r=>aeval y (vb r)) G'=aeval y (X 2^2*H') at this;rw[v9,ve] at this;simpa using this.symm
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 v1)
 have vx:det3 (fun r s=>pd (vb r) y s)=y 2^2:=by simp[det3,vb,pd,pderiv_X];ring
 have vo:∀ r:Fin 3,pd (bind₁ vb G') y r=y 2^2*pd H' y r:=fun r=>by
  unfold pd;rw[show bind₁ vb G'=X 2^2*H' from vt,pderiv_mul]
  by_cases hr2:r=2;· subst hr2;simp[v4]
  {simp[pderiv_X,hr2]}
 obtain ⟨vp,vS,v5⟩:=S4_0e vc.toDerivCtx vb G' H' y (y 2^2)
  (pow_ne_zero 2 v1) vo (by rw[vx];exact pow_ne_zero 2 v1)
  v4 (by rw[v9];exact ve) (by rw[v9];exact vq) (by rw[v9];exact vI)
 rw[vx,v9] at v5;have vg:omega vc.toDerivCtx G' x'=omega vc.toDerivCtx H' y:=
  mul_left_cancel₀ (pow_ne_zero 2 v1) v5
 have d:∀ m∈a.support,m∈R'.support \ T:=fun m hm=>by
  obtain ⟨m',hm',v3⟩:=S4_E (hm);rwa[S4_w (v3)]
 have vs:vN=S4_b S4_f a:=by
  have vU:∀ m∈R'.support \ T,coeff m a=coeff m R':=fun m hm=>by
   dsimp only[a];rw[coeff_sum,sum_eq_single m
    (fun _ _ hne=>by rw[coeff_monomial,if_neg hne]) (fun h=>absurd hm h),coeff_monomial,if_pos rfl]
  dsimp only[vN,S4_b];have v0g:=Finset.sum_subset (f:=fun m=>monomial (S4_f m) (coeff m a))
   (fun m hm=>d m hm) (fun m _ hn=>by rw[S4_r hn,map_zero])
  exact (sum_congr rfl (fun m hm=>by rw[vU m hm])).trans v0g.symm
 have vh:H'=X 0^2+(C b*X 1^2*X 2+C x*X 1*X 2^2+C μ*X 2^3)+S4_b S4_f a:=(by rw[vf,vs];ring)
 rcases S4_0O vc y ⟨2,v1⟩ with
  ⟨hy0_ne,hy01,hy02⟩|⟨hy1_ne,hL12,hL10⟩|⟨hy2_ne',hL21,hL20⟩
 {exact False.elim (S4_0S vc H' _ (by rw[vf];ring) z y vD hy0_ne hy01 hy02 v4)}
 {rw[vg]
  obtain ⟨LY,vJ⟩:=S4_W H' 0 1 vj;have vP:=S4_H H' LY _ (C b*X 1*X 2+C x*X 1*X 2^2+C μ*X 1*X 2^3) a S4_f S4_k
   vh vJ (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>by have:=p m (d m hm);simp[S4_f];omega)
   (fun m hm=>by ext r;fin_cases r<;>simp[S4_f,S4_k]<;>have:=p m (d m hm)<;>omega)
  let u:Fin 3->L:=fun k=>if k=1 then y 1 else y k/y 1
  have vZ:=(vc.isInt_iff _).mpr (S4_B vc hy1_ne hL10);have vR:(1:S4_2)<=vc.v (u 2):=S4_0G vc hy1_ne hL12;exact S4_V vc H' LY 0 1 vJ y u hy1_ne
   (by ext j;fin_cases j<;>simp[u,mul_div_cancel₀ _ hy1_ne]) v4 vp vS
   (fun huae hupd huj=>S4_0i vc hA1 LY (C μ*X 1*X 2^3+S4_b S4_k a) b x 1 2 (by omega) hb
    (by rw[vP];ring)
    (S4_d (S4_C μ 3 (by simp))
     (S4_m S4_k a (fun m hm=>by have:=p m (d m hm);simp[S4_k];omega)))
    u vZ vC vR huae hupd huj)}
 {obtain ⟨L_,vQ⟩:=S4_W H' 0 2 vj
  let RL:=S4_b S4_o a;have vu:=S4_I H' L_ _ (C b*X 1^2*X 2+C x*X 1*X 2+C μ*X 2) a S4_f S4_o
   vh vQ (by simp[map_mul,map_pow,bind₁_X_right];ring)
   (fun m hm=>by have:=p m (d m hm);simp[S4_f];omega)
   (fun m hm=>by ext r;fin_cases r<;>simp[S4_f,S4_o]<;>have:=p m (d m hm)<;>omega)
  have v0:∀ n∈RL.support,1<=n 2/\(n 2=1->1<=n 0):=
   S4_m S4_o a (fun m hm=>by
    have hp:=p m (d m hm);simp only[S4_o,S4_g,S4_h]
    exact ⟨by omega,fun h1=>hp.2.2.2.2.2.2.2 (by omega)⟩)
  let u:Fin 3->L:=fun k=>if k=2 then y 2 else y k/y 2
  have hyu:(fun j=>algebraMap K L ((0:S4_7 K) j)+u 2*if j=2 then 1 else u j)=y:=(by ext j;fin_cases j<;>simp[u,mul_div_cancel₀ _ hy2_ne'])
  have vZ:=(vc.isInt_iff _).mpr (S4_B vc hy2_ne' hL20);have hu1:=(vc.isInt_iff _).mpr (S4_B vc hy2_ne' hL21);have vR:(1:S4_2)<=vc.v (u 2):=v7;have vW:∀ k,vc.isInt (u k):=fun k=>by fin_cases k;exact vZ;exact hu1;exact S4_M vc vR
  have hLQ:∀ n∈(C b*X 1^2*X 2+C x*X 1*X 2+C μ*X 2:S4_1 K).support,1<=n 2:=
   S4_d (S4_d (S4_t b 2 (by simp)) (S4_0g x (by simp)))
    (by simpa only[pow_one] using S4_O μ 1 (by simp))
  let y1:Res:=vc.resEval u vW (X 1)
  by_cases hroot:algebraMap K Res b*y1^2+algebraMap K Res x*y1+algebraMap K Res μ=0
  {obtain ⟨c,v2,v0d,v0i,vy,v00,v0h⟩:=S4_1j b x μ hb;have vG:algebraMap K Res b*(y1-algebraMap K Res c)*(y1-algebraMap K Res v2)=0:=(by have h1:=congrArg (vc.resEval u vW) (v0h (X 1));simp only[map_add,map_sub,map_mul,map_pow,S4_x] at h1;rw[← h1];exact hroot)
   have vi:y1=algebraMap K Res c\/y1=algebraMap K Res v2:=by
    rcases mul_eq_zero.mp vG with h1|h2
    {left;exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (S4_A hb))}
    {right;exact sub_eq_zero.mp h2}
   by_cases hsep:c≠v2
   {rw[vg];refine S4_V vc H' L_ 0 2 vQ y u hy2_ne' hyu v4 vp vS ?_
    intro huae hupd huj;have vX:=S4_P vc L_ _ u vZ hu1 vR (by rw[vu];ring) (S4_d hLQ (fun n hn=>(v0 n hn).1)) huae;have vw:L_ = X 0^2+C b*X 1^2*X 2+C x*X 1*X 2+C μ*X 2+RL:=by rw[vu];ring
    rcases vi with h1|h2
    {exact S4_05 vc L_ RL b x μ c vw v0 v0d
      (by rw[vy,show 2*b*c+-b*(c+v2)=b*(c-v2) by ring];exact mul_ne_zero hb (sub_ne_zero.mpr hsep))
      hA1 u vX (S4_02 vc u vW 1 c h1) vR huae hupd huj}
    {exact S4_05 vc L_ RL b x μ v2 vw v0 v0i
      (by rw[vy,show 2*b*v2+-b*(c+v2)=b*(v2-c) by ring];exact mul_ne_zero hb (sub_ne_zero.mpr (Ne.symm hsep)))
      hA1 u vX (S4_02 vc u vW 1 v2 h2) vR huae hupd huj}}
   {push Not at hsep;subst hsep;have vV:y1=algebraMap K Res c:=by rcases vi with h|h<;>exact h
    have va:(1:S4_2)<=vc.v (u 1-algebraMap K L c):=S4_02 vc u vW 1 c vV;let Ψ:Fin 3->S4_1 K:=fun r=>if r=1 then X 1+C c*X 2^2 else X r
    let vH:Fin 3->S4_1 K:=fun r=>if r=1 then X 1-C c*X 2^2 else X r
    let vK:=bind₁ Ψ G';let w:Fin 3->L:=fun r=>if r=1 then x' 1-algebraMap K L c*x' 2^2 else x' r
    have vv:det3 (fun r s=>pderiv s (Ψ r))=C 1:=by simp[det3,Ψ,pderiv_X]
    have vA:(SingSet vK).Finite:=
     S4_0B Ψ vH 1 one_ne_zero G' vK rfl vv (fun r=>by fin_cases r<;>simp[Ψ,vH]) vE
    have vF:x' 1=y 2^2*u 1:=by
     have h1:x' 1=y 2*y 1:=by have:=congrFun hxy 1;simp at this;exact this.symm
     have h2:y 1=y 2*u 1:=by change y 1=y 2*(y 1/y 2);exact (mul_div_cancel₀ _ hy2_ne').symm
     rw[h1,h2];ring
    have vB:x' 2=y 2:=by have:=congrFun hxy 2;simpa using this.symm
    have vM:∀ k:Fin 3,(1:S4_2)<=vc.v (w k):=fun k=>by
     fin_cases k
     {exact vk 0}
     {change (1:S4_2)<=vc.v (x' 1-algebraMap K L c*x' 2^2)
      rw[vF,vB,show y 2^2*u 1-algebraMap K L c*y 2^2=y 2^2*(u 1-algebraMap K L c) by ring,
       vc.v_mul,pow_two,vc.v_mul]
      exact le_trans (by decide:(1:S4_2)<=1+1+1) (add_le_add (add_le_add v7 v7) va)}
     {exact vk 2}
    refine S4_F vc Ψ G' vK 1 one_ne_zero rfl vv x' w
     (by ext r;fin_cases r<;>simp[Ψ,w]) ve vq vI ?_
    intro hw_ae hw_pd hw_j;let a':K:=coeff (S4_0 0 3 0) G';have vl:vK=X 0^2+C b*X 2*X 1^2+bind₁ Ψ a:=by
     dsimp only[vK];rw[vr];change bind₁ Ψ (X 0^2+R')=_;rw[v6];simp only[Ψ,map_add,map_mul,map_pow,bind₁_C_right,bind₁_X_right,↓reduceIte,Fin.reduceEq]
     rw[show (C x:S4_1 K)=-2*C b*C c by rw[vy];simp;ring,
      show (C μ:S4_1 K)=C b*C c^2 by rw[v00];simp;ring];ring
    let R'':=vK-X 0^2-C b*X 2*X 1^2-C a'*X 1^3;have vd:R'' =
     ∑ m∈(R'.support \ T).erase (S4_0 0 3 0),bind₁ Ψ (monomial m (coeff m R')) +
     (C a'*(X 1+C c*X 2^2)^3-C a'*X 1^3):=by
     rw[show R''=bind₁ Ψ a-C a'*X 1^3 by dsimp only[R''];rw[vl];ring];dsimp only[a]
     by_cases v3:S4_0 0 3 0∈R'.support \ T
     {rw[← Finset.add_sum_erase _ _ v3,map_add,map_sum,vY 3 0,S4_3];simp[Ψ];ring}
     {have ha0:a'=0:=by
       have v02:S4_0 0 3 0∉T:=by
        simp only[T,Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨fun h=>by have:=S4_8 1 h;simp at this,
         fun h=>by have:=S4_8 1 h;simp at this,
         fun h=>by have:=S4_8 1 h;simp at this⟩
       have:=S4_r (fun hs=>v3 (mem_sdiff.mpr ⟨hs,v02⟩))
       rwa[vY 3 0] at this
      rw[Finset.erase_eq_of_notMem v3,ha0];simp[map_sum]}
    have vn:∀ n∈R''.support,
     3<=n 0+n 1+n 2/\(n 0=0/\n 1=0->6<=n 2) /\
     (n 0=0/\n 1=1->4<=n 2)/\(n 0=0/\n 1=2->2<=n 2) /\
     (n 0=0/\n 1=3->1<=n 2)/\(n 0=1/\n 1=0->3<=n 2) /\
     (n 0=1/\n 1=1->1<=n 2):=fun n hn=>by
     rw[vd] at hn
     rcases S4_s (hn) with h1|h2
     {obtain ⟨m,hm,v3⟩:=S4_E (h1);have ⟨hne030,hmS⟩:=mem_erase.mp hm
      rw[show bind₁ Ψ (monomial m (coeff m R')) =
       C (coeff m R')*X 0^(m 0)*(X 1+C c*X 2^2)^(m 1)*X 2^(m 2) by
       rw[S4_3];simp[Ψ]] at v3
      obtain ⟨t,ht,rfl⟩:=S4_1w c (coeff m R') m n v3;have hp:=p m hmS;have v0e:m 0=0/\m 1=3->1<=m 2:=fun h=>by
       by_contra hlt;exact hne030 (by rw[S4_c m];simp[h.1,h.2,show m 2=0 by omega])
      simp only[S4_g,S4_i,S4_h];refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
      {rintro ⟨v8,ht0⟩
       by_cases hm10:m 1=0;· have:=hp.2.1 ⟨v8,hm10⟩;omega
       {by_cases hm11:m 1=1;· have:=hp.2.2.1 ⟨v8,hm11⟩;omega
        {by_cases hm12:m 1=2;· have:=hp.2.2.2.1 ⟨v8,hm12⟩;omega
         {omega}}}}
      {rintro ⟨v8,ht1⟩
       by_cases hm11:m 1=1;· have:=hp.2.2.1 ⟨v8,hm11⟩;omega
       {by_cases hm12:m 1=2;· have:=hp.2.2.2.1 ⟨v8,hm12⟩;omega
        {omega}}}
      {rintro ⟨v8,ht2⟩
       by_cases hm12:m 1=2;· have:=hp.2.2.2.1 ⟨v8,hm12⟩;omega
       {omega}}
      {rintro ⟨v8,ht3⟩
       by_cases hm13:m 1=3;· have:=v0e ⟨v8,hm13⟩;omega
       {omega}}
      {rintro ⟨hm01,ht0⟩
       by_cases hm10:m 1=0;· have:=hp.2.2.2.2.1 ⟨hm01,hm10⟩;omega
       {by_cases hm11:m 1=1;· have:=hp.2.2.2.2.2.1 ⟨hm01,hm11⟩;omega
        {omega}}}
      {rintro ⟨hm01,ht1⟩
       by_cases hm11:m 1=1;· have:=hp.2.2.2.2.2.1 ⟨hm01,hm11⟩;omega
       {omega}}}
     {have h2':n∈(C (3*a'*c)*X 1^2*X 2^2+C (3*a'*c^2)*X 1*X 2^4 +
       C (a'*c^3)*X 2^6:S4_1 K).support:=by
       rw[show (C (3*a'*c)*X 1^2*X 2^2+C (3*a'*c^2)*X 1*X 2^4 +
        C (a'*c^3)*X 2^6:S4_1 K) =
        C a'*(X 1+C c*X 2^2)^3-C a'*X 1^3 by
        simp only[map_mul,map_pow,map_ofNat];ring]
       exact h2
      rcases S4_s (h2') with h21|h22
      {rcases S4_s (h21) with h211|h212
       {have ⟨h0,h1,h2''⟩:=S4_S (3*a'*c) 2 2 n h211;simp[h0,h1,h2'']}
       {have ⟨h0,h1,h2''⟩:=S4_S (3*a'*c^2) 1 4 n (by simpa only[pow_one] using h212);simp[h0,h1,h2'']}}
      {have ⟨h0,h1,h2''⟩:=S4_S (a'*c^3) 0 6 n (by simpa only[pow_zero,mul_one,one_mul] using h22);simp[h0,h1,h2'']}}
    obtain ⟨q,A0,A1,h3,h4,f,g,hde,hq0,v09,v0f,v04,hfs,hgs,v06,v07,v0b⟩:=
     S4_1y vK b a' (by ring) vn
    exact hDn vc vK b a' q A0 A1 h3 h4 f g hb vA hde hq0 v09 v0f
     v04 hfs hgs v06 v07 v0b w vM hw_ae hw_pd hw_j}}
  {rw[vg];refine S4_V vc H' L_ 0 2 vQ y u hy2_ne' hyu v4 vp vS ?_
   intro huae _ _;refine S4_R vc L_ _ (C b*X 1^2+C x*X 1+C μ) RL vu (by simp[pderiv_X]) hLQ v0 u vZ hu1 vR vW huae ?_
   simp only[map_add,map_mul,map_pow,S4_x];exact hroot}}
lemma S4_1A (x y z:ℕ) (h:3<=x+y+z) (b:x=0/\y=0->5<=z) (c:x=0/\y=1->3<=z) (f:x=1/\y=0->3<=z) (d:x=1/\y=1->1<=z) (a:x=0->y=1->z≠3) (e:x=0->y=2->z≠1) (g:x=0->y=3->z≠0):19<=9*x+6*y+4*z:=by
 by_cases hx0:x=0
 {by_cases hy0:y=0
  {have:=b ⟨hx0,hy0⟩;omega}
  {by_cases hy1:y=1
   {have:=c ⟨hx0,hy1⟩;have:=a hx0 hy1;omega}
   {by_cases hy2:y=2
    {have:=e hx0 hy2;omega}
    {by_cases hy3:y=3
     {have:=g hx0 hy3;omega}
     {omega}}}}}
 {by_cases hx1:x=1
  {by_cases hy0:y=0
   {have:=f ⟨hx1,hy0⟩;omega}
   {by_cases hy1:y=1
    {have:=d ⟨hx1,hy1⟩;omega}
    {omega}}}
  {omega}}
lemma S4_1B (x y z:ℕ) (j:3<=x+y+z) (b:x=0/\y=0->5<=z) (c:x=0/\y=1->3<=z) (f:x=1/\y=0->3<=z) (d:x=1/\y=1->1<=z) (g:x=0->y=0->z≠5) (a:x=0->y=1->z≠3) (e:x=0->y=2->z≠1) (h:x=0->y=3->z≠0):31<=15*x+10*y+6*z:=by
 by_cases hx0:x=0
 {by_cases hy0:y=0
  {have:=b ⟨hx0,hy0⟩;have:=g hx0 hy0;omega}
  {by_cases hy1:y=1
   {have:=c ⟨hx0,hy1⟩;have:=a hx0 hy1;omega}
   {by_cases hy2:y=2
    {have:=e hx0 hy2;omega}
    {by_cases hy3:y=3
     {have:=h hx0 hy3;omega}
     {omega}}}}}
 {by_cases hx1:x=1
  {by_cases hy0:y=0
   {have:=f ⟨hx1,hy0⟩;omega}
   {by_cases hy1:y=1
    {have:=d ⟨hx1,hy1⟩;omega}
    {omega}}}
  {omega}}
lemma S4_1C [IsAlgClosed K] (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (G':S4_1 K) (w:∀ n∈(G'-X 0^2).support,3<=n 0+n 1+n 2 /\ (n 0=0/\n 1=0->5<=n 2) /\ (n 0=0/\n 1=1->3<=n 2) /\ (n 0=1/\n 1=0->3<=n 2) /\ (n 0=1/\n 1=1->1<=n 2)) (ve:coeff (S4_0 0 2 1) G'=0) (vf:coeff (S4_0 0 3 0) G'≠0) (vb:¬(coeff (S4_0 0 1 3) G'=0/\coeff (S4_0 0 0 5) G'=0)) (x':Fin 3->L) (v1:∀ k,(1:S4_2)<=vc.v (x' k)) (h1:aeval x' G'=0) (h2:∃ r,pd G' x' r≠0) (h3:∃ k,jPair vc.toDerivCtx x' k≠0):vc.isInt (omega vc.toDerivCtx G' x'):=by
 let a':K:=coeff (S4_0 0 3 0) G';let p:K:=coeff (S4_0 0 1 3) G';let v6:K:=coeff (S4_0 0 0 5) G';have x:(X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1:=(by rw[S4_3];simp)
 have g:∀ (e1 e2:S4_5) (c1 c2:K) (m:S4_5),
  e1≠S4_0 2 0 0->e2≠S4_0 2 0 0->e1≠e2 ->
  coeff m (G'-X 0^2-monomial e1 c1-monomial e2 c2) =
   (if m=e1 then coeff e1 G'-c1
    else if m=e2 then coeff e2 G'-c2
    else coeff m (G'-X 0^2)):=fun e1 e2 c1 c2 m he1 he2 he12=>by
  rw[coeff_sub,coeff_sub,coeff_monomial,coeff_monomial]
  by_cases hm1:m=e1
  {subst hm1;rw[if_pos rfl,if_pos rfl,if_neg he12.symm,sub_zero,coeff_sub,x,
    coeff_monomial,if_neg he1.symm,sub_zero]}
  {rw[if_neg hm1]
   by_cases hm2:m=e2
   {subst hm2;rw[if_pos rfl,if_neg he12,if_pos rfl,sub_zero,coeff_sub,x,
     coeff_monomial,if_neg he2.symm,sub_zero]}
   {rw[if_neg hm2,if_neg (Ne.symm hm1),if_neg (Ne.symm hm2),sub_zero,sub_zero]}}
 have f:∀ j k:ℕ,coeff (S4_0 0 j k) (G'-X 0^2)=coeff (S4_0 0 j k) G':=
  fun j k=>by
   rw[coeff_sub,x,coeff_monomial,
    if_neg (fun e=>by have:=S4_8 0 e;simp at this),sub_zero]
 by_cases hc1':p≠0
 {let z:=G'-X 0^2-C a'*X 1^3-C p*X 1*X 2^3
  have v3:z=G'-X 0^2-monomial (S4_0 0 3 0) a' -
   monomial (S4_0 0 1 3) p:=by
   dsimp only[z];rw[S4_3,S4_3];simp only[S4_g,S4_i,S4_h,pow_zero,pow_one,mul_one]
  have t:∀ m,coeff m z =
   if m=S4_0 0 3 0 then coeff (S4_0 0 3 0) G'-a'
   else if m=S4_0 0 1 3 then coeff (S4_0 0 1 3) G'-p
   else coeff m (G'-X 0^2):=fun m=>by
   rw[v3];exact g _ _ _ _ m
    (fun h=>by have:=S4_8 0 h;simp at this)
    (fun h=>by have:=S4_8 0 h;simp at this)
    (fun h=>by have:=S4_8 1 h;simp at this)
  have v9:∀ m∈z.support,19<=9*m 0+6*m 1+4*m 2:=fun m hm=>by
   have d:m≠S4_0 0 3 0:=fun h =>
    (S4_j hm) (by rw[t,if_pos h];exact sub_self _)
   have s:m≠S4_0 0 1 3:=fun h =>
    (S4_j hm) (by rw[t,if_neg d,if_pos h];exact sub_self _)
   have v7:m∈(G'-X 0^2).support:=(by have v8:=S4_j hm;rw[t,if_neg d,if_neg s] at v8;exact mem_support_iff.mpr v8)
   have y:m≠S4_0 0 2 1:=fun h =>
    (S4_j v7) (by rw[h,f];exact ve)
   have ⟨hd3,h00,h01,h10,h11⟩:=w m v7;exact S4_1A (m 0) (m 1) (m 2) hd3 h00 h01 h10 h11
    (fun a b c=>s (by rw[S4_c m,a,b,c]))
    (fun a b c=>y (by rw[S4_c m,a,b,c]))
    (fun a b c=>d (by rw[S4_c m,a,b,c]))
  have v5:G'=X 0^2+C a'*X 1^3+C p*X 1*X 2^3+z:=(by dsimp only[z];ring)
  exact S4_1m vc hA1 G' a' p z vf hc1' v5 v9 x' v1 h1 h2 h3}
 {push Not at hc1';have vd:v6≠0:=fun hμ0=>vb ⟨hc1',hμ0⟩
  let v0:=G'-X 0^2-C a'*X 1^3-C v6*X 2^5;have v4:v0=G'-X 0^2-monomial (S4_0 0 3 0) a' -
   monomial (S4_0 0 0 5) v6:=by
   dsimp only[v0];rw[S4_3,S4_3];simp only[S4_g,S4_i,S4_h,pow_zero,pow_one,mul_one]
  have q:∀ m,coeff m v0 =
   if m=S4_0 0 3 0 then coeff (S4_0 0 3 0) G'-a'
   else if m=S4_0 0 0 5 then coeff (S4_0 0 0 5) G'-v6
   else coeff m (G'-X 0^2):=fun m=>by
   rw[v4];exact g _ _ _ _ m
    (fun h=>by have:=S4_8 0 h;simp at this)
    (fun h=>by have:=S4_8 0 h;simp at this)
    (fun h=>by have:=S4_8 1 h;simp at this)
  have va:∀ m∈v0.support,31<=15*m 0+10*m 1+6*m 2:=fun m hm=>by
   have d:m≠S4_0 0 3 0:=fun h =>
    (S4_j hm) (by rw[q,if_pos h];exact sub_self _)
   have v2:m≠S4_0 0 0 5:=fun h =>
    (S4_j hm) (by rw[q,if_neg d,if_pos h];exact sub_self _)
   have v7:m∈(G'-X 0^2).support:=(by have v8:=S4_j hm;rw[q,if_neg d,if_neg v2] at v8;exact mem_support_iff.mpr v8)
   have s:m≠S4_0 0 1 3:=fun h =>
    (S4_j v7) (by rw[h,f];exact hc1')
   have y:m≠S4_0 0 2 1:=fun h =>
    (S4_j v7) (by rw[h,f];exact ve)
   have ⟨hd3,h00,h01,h10,h11⟩:=w m v7;exact S4_1B (m 0) (m 1) (m 2) hd3 h00 h01 h10 h11
    (fun a b c=>v2 (by rw[S4_c m,a,b,c]))
    (fun a b c=>s (by rw[S4_c m,a,b,c]))
    (fun a b c=>y (by rw[S4_c m,a,b,c]))
    (fun a b c=>d (by rw[S4_c m,a,b,c]))
  have v5:G'=X 0^2+C a'*X 1^3+C v6*X 2^5+v0:=(by dsimp only[v0];ring)
  exact S4_1n vc hA1 G' a' v6 v0 vf vd v5 va x' v1 h1 h2 h3}
lemma S4_1D (q:S4_7 K) (A B:S4_e K) (P:S4_1 K): bind₁ (S4_4 B) (bind₁ (S4_9 q A) P)=bind₁ (S4_9 q (S4_l A B)) P:=by
 rw[bind₁_bind₁];exact congrArg (fun φ=>bind₁ φ P) (funext fun r=>by simp only[S4_9,map_add,bind₁_C_right];rw[S4_0Y A B r])
lemma S4_1E (q:S4_7 K) (B:S4_e K) (hB:det3 B≠0) (a H':S4_1 K) (b:H'=bind₁ (S4_9 q B) a) (d:H'.homogeneousComponent 2=X 0^2) (c:X 0∣H'.homogeneousComponent 3): ∃ ℓ:S4_1 K,ℓ.IsHomogeneous 1/\ℓ≠0/\(bind₁ (fun r=>X r+C (q r)) a).homogeneousComponent 2=ℓ^2/\ℓ∣(bind₁ (fun r=>X r+C (q r)) a).homogeneousComponent 3:=by
 let ℓ:=bind₁ (S4_4 (S4_6 B)) (X 0);refine ⟨ℓ,S4_07 _ (isHomogeneous_X K 0),fun h0=>?_,?_,?_⟩
 {have:=congrArg (bind₁ (S4_4 B)) h0;rw[S4_12 B hB,map_zero] at this;exact X_ne_zero (0:Fin 3) this}
 {have:=congrArg (bind₁ (S4_4 (S4_6 B))) d;rwa[b,S4_D,S4_v,S4_L B hB,map_pow] at this}
 {obtain ⟨Q,hQ⟩:=c;refine ⟨bind₁ (S4_4 (S4_6 B)) Q,?_⟩
  have:=congrArg (bind₁ (S4_4 (S4_6 B))) hQ;rwa[b,S4_D,S4_v,S4_L B hB,map_mul] at this}
lemma S4_1F (P:S4_1 K) (d:¬X 0∣P.homogeneousComponent 3) (a:coeff (S4_0 0 0 3) P=0) (c:coeff (S4_0 0 1 2) P=0) (b:coeff (S4_0 0 2 1) P=0): coeff (S4_0 0 3 0) P≠0:=fun ha0=>d (S4_0C _ fun m hm=>by
 have hd:m 0+m 1+m 2=3:=S4_K (homogeneousComponent_isHomogeneous 3 P) hm;rw[mem_support_iff,coeff_homogeneousComponent,if_pos (by rw[S4_a];exact hd)] at hm
 by_contra h0;push Not at h0
 have hm0:m 0=0:=by omega
 by_cases h10:m 1=0
 {exact hm (by rw[S4_c m,hm0,h10,show m 2=3 by omega];exact a)}
 {by_cases h11:m 1=1
  {exact hm (by rw[S4_c m,hm0,h11,show m 2=2 by omega];exact c)}
  {by_cases h12:m 1=2
   {exact hm (by rw[S4_c m,hm0,h12,show m 2=1 by omega];exact b)}
   {exact hm (by rw[S4_c m,hm0,show m 1=3 by omega,show m 2=0 by omega];exact ha0)}}})
lemma S4_1G [IsAlgClosed K] (deps:S4_Sec1Deps.{u}) (vc:ValCtx K L Res) (hA1:A1ConicProp.{u}) (hAn:AnBinodeProp.{u}) (hDn:DnProp.{u}) (G w:S4_1 K) (p q:S4_7 K) (i:Fin 3) (v5:S4_1 K) (v08:v5.IsHomogeneous 1) (vX:v5≠0) (hdeg:G.totalDegree<=4) (vB:multiplicityAt G p 2) (hQ2:(bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 2=v5^2) (v0y:¬v5∣(bind₁ (fun r=>X r+C (p r)) G).homogeneousComponent 3) (v09:(SingSet G).Finite) (v0g:(SingSet w).Finite) (vo:transform G p i w) (va:q∈SingSet w) (v0o:q i=0) (vC:¬(multiplicityAt w q 2/\∃ k M,transform w q k M/\doubleLine M k)) (x z:Fin 3->L) (v0e:z i≠0) (v15:(fun j=>algebraMap K L (p j)+z i*if j=i then 1 else z j)=x) (vu:∀ k,(1:S4_2)<=vc.v (z k-algebraMap K L (q k))) (v0u:aeval z w=0) (v0q:∃ r,pd w z r≠0) (v18:∃ k,jPair vc.toDerivCtx z k≠0):vc.isInt (omega vc.toDerivCtx w z):=by
 let u:S4_7 K:=fun r=>coeff (Finsupp.single r 1) v5
 have vd:v5=∑ r:Fin 3,C (u r)*X r:=S4_0D v5 v08;have v0r:∃ r:Fin 3,u r≠0:=by
  by_contra vp;push Not at vp;apply vX;rw[vd];simp[vp]
 let v0:S4_7 K:=fun r=>if r=i then 1 else q r
 have v04:∑ r:Fin 3,u r*v0 r=0:=(by have h0:=S4_16 G p i v5 v08 w vB.1 hQ2 vo q v0o;rw[va.1] at h0;have hsq:=eq_zero_of_pow_eq_zero h0.symm;rw[vd] at hsq;simpa[v0,Fin.sum_univ_three] using hsq)
 obtain ⟨M,vg,vM,vW,vO⟩:=
  S4_14 i u v0 v0r (by simp[v0]) v04
 let f:=bind₁ (S4_9 p M) G;let A:S4_e K:=fun r s=>if s=2 then (if r=i then 1 else 0) else M r s
 let g:=bind₁ (S4_9 q A) w;obtain ⟨vG,vh⟩:=
  S4_15 G p q i v0o w vo M vM vW
 have vf:det3 A≠0:=by rw[vG];exact vg
 have vv:f.totalDegree<=4:=le_trans (S4_1s p M G) hdeg;have v1:orderAtLeast f 0 2:=(S4_Z G p M vg 2).mpr vB.1;have v01:(SingSet f).Finite:=S4_0l G p M vg v09;have v02:(SingSet g).Finite:=S4_0l w q A vf v0g;have vt:f.homogeneousComponent 2=X 0^2:=(by dsimp only[f];rw[S4_D,S4_v,hQ2,map_pow,vd,vO])
 have vS:¬X 0∣f.homogeneousComponent 3:=fun ⟨Q,hQ⟩=>by
  apply v0y;refine ⟨bind₁ (S4_4 (S4_6 M)) Q,?_⟩
  have vm:=congrArg (bind₁ (S4_4 (S4_6 M))) hQ;dsimp only[f] at vm;rw[S4_D,S4_v,S4_L M vg,map_mul] at vm;have v11:bind₁ (S4_4 (S4_6 M)) (X 0)=v5:=(by rw[vd,← vO,S4_L M vg])
  rwa[v11] at vm
 have ve:(0:S4_7 K)∈SingSet g:=by
  have v0x:∀ r,eval 0 (S4_9 q A r)=q r:=fun r=>by simp[S4_9,S4_4]
  refine ⟨by dsimp only[g];rw[S4_u,show (fun r=>eval 0 (S4_9 q A r))=q from funext v0x];exact va.1,
   fun s=>by
    dsimp only[g];rw[S4_U,map_sum]
    exact sum_eq_zero (fun r _=>by
     rw[map_mul,S4_u,show (fun t=>eval 0 (S4_9 q A t))=q from funext v0x,
      va.2 r,zero_mul])⟩
 have vx:orderAtLeast g 0 2:=(S4_09 g 0).mp ve;have vq:=S4_0v f g v1 vh;have v0s:∀ m:S4_5,m 0+m 1+m 2=2->m≠S4_0 2 0 0 ->
  coeff m f=0:=fun m h2 vK=>by
  have:=congrArg (coeff m) vt
  rw[coeff_homogeneousComponent,if_pos (by rw[S4_a];exact h2),
   show (X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1 by
    rw[S4_3];simp,coeff_monomial,if_neg (Ne.symm vK)] at this
  exact this
 have vQ:coeff (S4_0 0 0 3) f=0:=by
  have h1:=(S4_09 g 0).mp ve (S4_0 0 0 1)
   (by simp[S4_a])
  simp only[bind₁_X_left,show bind₁ (fun i=>X i+C ((0:S4_7 K) i)) g=g by
   simp[bind₁_X_left]] at h1
  rw[vq] at h1;dsimp only[S4_b] at h1;rw[coeff_sum] at h1;rw[sum_eq_single (S4_0 0 0 3)] at h1
  {rwa[coeff_monomial,if_pos (by ext r;fin_cases r<;>simp[S4_0])] at h1}
  {intro m hm vK;rw[coeff_monomial,if_neg];intro heq;apply vK;have h0:=S4_8 0 heq;have vY:=S4_8 1 heq;have h2:=S4_8 2 heq;simp at h0 vY h2;have v1a:2<=m 0+m 1+m 2:=(S4_q f 2).mp v1 m hm;rw[S4_c m];simp[h0,vY,show m 2=3 by omega]}
  {intro hnot;rw[S4_r hnot];simp}
 let α:K:=coeff (S4_0 1 0 2) f;let c:K:=coeff (S4_0 0 1 2) f;let d:K:=coeff (S4_0 0 0 4) f;have v8:g.homogeneousComponent 2 =
  X 0^2+C α*X 0*X 2+C c*X 1*X 2+C d*X 2^2:=by
  have vy:∀ i₀ j₀ k₀ i₁ j₁ k₁,
   (∀ m∈f.support,S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)=S4_0 i₀ j₀ k₀<->m=S4_0 i₁ j₁ k₁) ->
   coeff (S4_0 i₀ j₀ k₀) g=coeff (S4_0 i₁ j₁ k₁) f:=fun i₀ j₀ k₀ i₁ j₁ k₁ hiff=>by
   rw[vq];dsimp only[S4_b];rw[coeff_sum]
   by_cases hm:S4_0 i₁ j₁ k₁∈f.support
   {rw[sum_eq_single _ (fun m hms vK=>by rw[coeff_monomial,if_neg (fun h=>vK ((hiff m hms).mp h))])
     (fun h=>absurd hm h),coeff_monomial,if_pos ((hiff _ hm).mpr rfl)]}
   {rw[S4_r hm];exact sum_eq_zero (fun m hms=>by rw[coeff_monomial,if_neg (fun h=>hm (((hiff m hms).mp h) ▸ hms))])}
  have vm:∀ i₀ j₀ k₀ m,2<=m 0+m 1+m 2->i₀+j₀=2-k₀ ->
   (S4_0 (m 0) (m 1) (m 0+m 1+m 2-2)=S4_0 i₀ j₀ k₀<->m=S4_0 i₀ j₀ (k₀+2-i₀ - j₀)):=fun i₀ j₀ k₀ m hge _=>by
   constructor
   {intro h;have h0:=S4_8 0 h;have h1:=S4_8 1 h;have h2:=S4_8 2 h;simp at h0 h1 h2;rw[S4_c m];simp[h0,h1,show m 2=k₀+2-i₀ - j₀ by omega]}
   {intro h;subst h;ext r;fin_cases r<;>simp[S4_0]<;>omega}
  ext n;rw[coeff_homogeneousComponent,
   S4_0y,
   show (C α*X 0*X 2:S4_1 K)=monomial (S4_0 1 0 1) α by rw[S4_3];simp,
   show (C c*X 1*X 2:S4_1 K)=monomial (S4_0 0 1 1) c by rw[S4_3];simp,
   show (C d*X 2^2:S4_1 K)=monomial (S4_0 0 0 2) d by rw[S4_3];simp,
   coeff_add,coeff_add,coeff_add,coeff_monomial,coeff_monomial,coeff_monomial,coeff_monomial]
  have vK:∀ a₁ b₁ c₁ a₂ b₂ c₂,(a₁≠a₂\/b₁≠b₂\/c₁≠c₂)->S4_0 a₁ b₁ c₁≠S4_0 a₂ b₂ c₂:=by
   intro a₁ b₁ c₁ a₂ b₂ c₂ h he;rcases h with h|h|h
   {exact h (by simpa using S4_8 0 he)}
   {exact h (by simpa using S4_8 1 he)}
   {exact h (by simpa using S4_8 2 he)}
  by_cases hd:Finsupp.degree n=2
  {rw[if_pos hd];rw[S4_a] at hd
   by_cases h1:n=S4_0 2 0 0
   {subst h1;simp only[if_pos rfl,if_neg (vK 1 0 1 2 0 0 (Or.inl (by omega))),
     if_neg (vK 0 1 1 2 0 0 (Or.inl (by omega))),if_neg (vK 0 0 2 2 0 0 (Or.inl (by omega))),add_zero]
    rw[vy 2 0 0 2 0 0 (fun m hm=>vm 2 0 0 m ((S4_q f 2).mp v1 m hm) (by omega))]
    have:=congrArg (coeff (S4_0 2 0 0)) vt
    rwa[coeff_homogeneousComponent,if_pos (by simp[S4_a]),S4_0y,coeff_monomial,if_pos rfl] at this}
   {by_cases h2:n=S4_0 1 0 1
    {subst h2;simp only[if_neg (Ne.symm h1),if_pos rfl,if_neg (vK 0 1 1 1 0 1 (Or.inl (by omega))),
      if_neg (vK 0 0 2 1 0 1 (Or.inl (by omega))),zero_add,add_zero]
     exact vy 1 0 1 1 0 2 (fun m hm=>vm 1 0 1 m ((S4_q f 2).mp v1 m hm) (by omega))}
    {by_cases h3:n=S4_0 0 1 1
     {subst h3;simp only[if_neg (Ne.symm h1),if_neg (Ne.symm h2),if_pos rfl,
       if_neg (vK 0 0 2 0 1 1 (Or.inr (Or.inl (by omega)))),zero_add,add_zero]
      exact vy 0 1 1 0 1 2 (fun m hm=>vm 0 1 1 m ((S4_q f 2).mp v1 m hm) (by omega))}
     {by_cases h4:n=S4_0 0 0 2
      {subst h4;simp only[if_neg (Ne.symm h1),if_neg (Ne.symm h2),if_neg (Ne.symm h3),if_pos rfl,zero_add];exact vy 0 0 2 0 0 4 (fun m hm=>vm 0 0 2 m ((S4_q f 2).mp v1 m hm) (by omega))}
      {simp only[if_neg (Ne.symm h1),if_neg (Ne.symm h2),if_neg (Ne.symm h3),if_neg (Ne.symm h4),add_zero];rw[vq];dsimp only[S4_b];rw[coeff_sum]
       refine sum_eq_zero (fun m hm=>by
        rw[coeff_monomial,if_neg];intro he;have h0:=S4_8 0 he;have vY:=S4_8 1 he;have h2':=S4_8 2 he;simp at h0 vY h2';have hge:=(S4_q f 2).mp v1 m hm;have hle:m 0+m 1+m 2<=4:=le_trans (by rw[← S4_a];exact le_totalDegree hm) vv
        by_cases hd2:m 0+m 1+m 2=2
        {exact (S4_j hm) (v0s m hd2 (fun hm2=>h1 (by rw[hm2] at h0 vY h2';rw[S4_c n];simp[← h0,← vY,← h2'])))}
        {by_cases h003:m 0=0/\m 1=0/\m 2=3
         {exact (S4_j hm) (by rw[S4_c m];simp[h003.1,h003.2.1,h003.2.2,vQ])}
         {have hc:(m 0=1/\m 1=0/\m 2=2)\/(m 0=0/\m 1=1/\m 2=2)\/(m 0=0/\m 1=0/\m 2=4):=by omega
          rcases hc with ⟨a,b,e⟩|⟨a,b,e⟩|⟨a,b,e⟩
          {exact h2 (by rw[S4_c n];simp[← h0,← vY,← h2',a,b,e])}
          {exact h3 (by rw[S4_c n];simp[← h0,← vY,← h2',a,b,e])}
          {exact h4 (by rw[S4_c n];simp[← h0,← vY,← h2',a,b,e])}}})}}}}}
  {rw[if_neg hd,if_neg (fun h=>hd (by rw[← h,S4_a];simp)),
    if_neg (fun h=>hd (by rw[← h,S4_a];simp)),
    if_neg (fun h=>hd (by rw[← h,S4_a];simp)),
    if_neg (fun h=>hd (by rw[← h,S4_a];simp))];simp}
 let yt:Fin 3->L:=fun r=>∑ s:Fin 3,algebraMap K L (S4_6 A r s)*(z s-algebraMap K L (q s))
 have y:∀ k:Fin 3,(1:S4_2)<=vc.v (yt k):=
  S4_0k vc (S4_6 A) _ vu
 have vT:(fun r=>aeval yt (S4_9 q A r))=z:=
  S4_0j q A vf z
 refine S4_F vc (S4_9 q A) w g (det3 A) vf rfl
  (S4_06 q A) z yt vT v0u v0q v18 ?_
 intro hyt_ae hyt_pd hyt_j
 by_cases hc:c≠0
 {exact hA1 vc g α c d hc vx v8 yt y hyt_ae hyt_pd hyt_j}
 {push Not at hc
  rw[hc,map_zero,zero_mul,zero_mul,add_zero] at v8;obtain ⟨v7,v9,v19⟩:=S4_0T α d;have vb:g.homogeneousComponent 2=(X 0-C v7*X 2)*(X 0-C v9*X 2):=by
   rw[v8,v19]
  by_cases hsep:v7≠v9
  ·
   let δ:K:=v7-v9;have hδ:δ≠0:=sub_ne_zero.mpr hsep;let B:S4_e K:=fun r s =>
    if r=0 then (if s=0 then -v9*δ⁻¹ else if s=1 then v7*δ⁻¹ else 0)
    else if r=1 then (if s=2 then 1 else 0)
    else (if s=0 then -δ⁻¹ else if s=1 then δ⁻¹ else 0)
   have vr:det3 B=-δ⁻¹:=(by simp[det3,B];field_simp[hδ];ring)
   have v4:det3 B≠0:=by rw[vr];exact neg_ne_zero.mpr (inv_ne_zero hδ)
   let vF:=bind₁ (S4_9 0 B) g;have vJ:(SingSet vF).Finite:=S4_0l g 0 B v4 v02;have vH:orderAtLeast vF 0 2:=(S4_Z g 0 B v4 2).mpr vx;have vR:vF.homogeneousComponent 2=X 0*X 1:=by
    dsimp only[vF];rw[S4_D,show bind₁ (fun r=>X r+C ((0:S4_7 K) r)) g=g by
     simp[bind₁_X_left],S4_v,vb,map_mul]
    have v0w:bind₁ (S4_4 B) (X 0-C v7*X 2)=X 0:=by
     simp only[S4_4,B,Fin.sum_univ_three,map_sub,map_mul,bind₁_C_right,bind₁_X_right,
      ↓reduceIte,Fin.reduceEq,map_zero,zero_mul,add_zero,map_neg]
     have h1:(v7-v9)*δ⁻¹=1:=mul_inv_cancel₀ hδ
     calc
      (-(C v9)*C δ⁻¹*X 0+C v7*C δ⁻¹*X 1 -
       C v7*(-(C δ⁻¹)*X 0+C δ⁻¹*X 1):S4_1 K)
       = C ((v7-v9)*δ⁻¹)*X 0:=by simp only[map_sub,map_mul];ring
      _ = X 0:=by rw[h1];simp
    have v0z:bind₁ (S4_4 B) (X 0-C v9*X 2)=X 1:=by
     simp only[S4_4,B,Fin.sum_univ_three,map_sub,map_mul,bind₁_C_right,bind₁_X_right,
      ↓reduceIte,Fin.reduceEq,map_zero,zero_mul,add_zero,map_neg]
     have h1:(v7-v9)*δ⁻¹=1:=mul_inv_cancel₀ hδ
     calc
      (-(C v9)*C δ⁻¹*X 0+C v7*C δ⁻¹*X 1 -
       C v9*(-(C δ⁻¹)*X 0+C δ⁻¹*X 1):S4_1 K)
       = C ((v7-v9)*δ⁻¹)*X 1:=by simp only[map_sub,map_mul];ring
      _ = X 1:=by rw[h1];simp
    rw[v0w,v0z]
   let yb:Fin 3->L:=fun r=>∑ s:Fin 3,algebraMap K L (S4_6 B r s)*yt s
   have v0c:(fun r=>aeval yb (S4_9 0 B r))=yt:=(by simpa using S4_0j 0 B v4 yt)
   have v03:∀ k,(1:S4_2)<=vc.v (yb k):=S4_0k vc (S4_6 B) yt y;refine S4_F vc (S4_9 0 B) g vF (det3 B) v4 rfl
    (S4_06 0 B) yt yb v0c hyt_ae hyt_pd hyt_j ?_
   exact hAn vc vF vJ vH vR yb v03
  ·
   push Not at hsep;subst hsep;let vw:K:=v7;have hqm:(X (0:Fin 3)^2+C α*X 0*X 2+C d*X 2^2:S4_1 K) =
    monomial (S4_0 2 0 0) 1+monomial (S4_0 1 0 1) α+monomial (S4_0 0 0 2) d:=by
    rw[S4_3,S4_3,S4_3];simp
   have hfm:((X 0-C vw*X 2)*(X 0-C vw*X 2):S4_1 K) =
    monomial (S4_0 2 0 0) 1+monomial (S4_0 1 0 1) (-2*vw)+monomial (S4_0 0 0 2) (vw^2):=by
    rw[S4_3,S4_3,S4_3];simp only[S4_g,S4_i,
     S4_h,pow_zero,mul_one,one_mul,pow_one,map_one,map_mul,map_neg,map_ofNat,map_pow];ring
   have vE:∀ a₁ c₁ a₂ c₂,a₁≠a₂->S4_0 a₁ 0 c₁≠S4_0 a₂ 0 c₂:=
    fun _ _ _ _ h he=>h (by simpa using S4_8 0 he)
   have v0f:α=-2*vw:=by
    have:=congrArg (coeff (S4_0 1 0 1)) vb;rw[v8,hqm,hfm] at this
    simpa[coeff_monomial,vE 2 0 1 1 (by omega),vE 0 2 1 1 (by omega)] using this
   have v0v:d=vw^2:=by
    have:=congrArg (coeff (S4_0 0 0 2)) vb;rw[v8,hqm,hfm] at this
    simpa[coeff_monomial,vE 2 0 0 2 (by omega),vE 1 1 0 2 (by omega)] using this
   have vz:multiplicityAt w q 2:=by
    refine ⟨(S4_09 w q).mp va,fun h3=>?_⟩
    have h1:=congrArg (coeff (S4_0 2 0 0)) ((S4_08 g 3).mp
     ((S4_Z w q A vf 3).mpr h3) 2 (by norm_num))
    rw[v8,hqm] at h1;simp[coeff_monomial,vE 1 1 2 0 (by omega),vE 0 2 2 0 (by omega)] at h1
   let S0:Fin 3->S4_1 K:=
    fun r=>if r=0 then X 0+C vw*X 2^2 else X r
   let v05:Fin 3->S4_1 K:=
    fun r=>if r=0 then X 0-C vw*X 2^2 else X r
   let v3:S4_e K:=fun r s =>
    if r=s then 1 else if r=0/\s=2 then vw else 0
   let G':=bind₁ S0 f;let H':=bind₁ (S4_4 v3) g;have vI:det3 v3=1:=by simp[det3,v3]
   have vn:det3 v3≠0:=by rw[vI];exact one_ne_zero
   have vV:det3 (fun r s=>pderiv s (S0 r))=C 1:=by simp[det3,S0,pderiv_X]
   have vk:transform G' 0 2 H':=by
    unfold transform;have v13:bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j) G' =
     bind₁ (S4_4 v3) (bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j) f):=by
     change bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j) (bind₁ S0 f)=_
     conv_lhs=>rw[bind₁_bind₁]
     conv_rhs=>rw[bind₁_bind₁]
     rw[show (fun r=>bind₁ (fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j) (S0 r)) =
      (fun r=>bind₁ (S4_4 v3) (C ((0:S4_7 K) r)+X 2*if r=2 then 1 else X r)) from
      funext (fun r=>by fin_cases r<;>simp[S0,S4_4,v3,Fin.sum_univ_three]<;>ring)]
    rw[v13,vh,map_mul,map_pow,bind₁_X_right];congr 2;simp[S4_4,v3,Fin.sum_univ_three]
   have vZ:(SingSet G').Finite:=
    S4_0B S0 v05 1 one_ne_zero f G' rfl vV
     (fun r=>by fin_cases r<;>simp[S0,v05]) v01
   obtain ⟨vP,v12,v16,v6⟩:=
    S4_1x f vw vv v1 vt vQ hc v0f v0v
   let a':K:=coeff (S4_0 0 3 0) G';let b':K:=coeff (S4_0 0 2 1) G';let v07:K:=coeff (S4_0 0 1 3) G';let μ':K:=coeff (S4_0 0 0 5) G';let y':Fin 3->L:=fun r=>if r=0 then yt 0-algebraMap K L vw*yt 2 else yt r
   let x':Fin 3->L:=fun r=>(0:Fin 3->L) r+y' 2*if r=2 then 1 else y' r
   have v0p:(fun r=>aeval y' (S4_4 v3 r))=yt:=by
    funext r;fin_cases r<;>
     (simp only[S4_4,v3,y',Fin.sum_univ_three,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      map_add,map_mul,aeval_C,aeval_X,↓reduceIte,Fin.reduceEq,and_self,and_false,
      false_and,map_zero,map_one,zero_mul,one_mul,add_zero,zero_add];try ring)
   have vA:∀ k:Fin 3,(1:S4_2)<=vc.v (x' k):=fun k=>by
    fin_cases k
    {change (1:S4_2)<=vc.v (0+y' 2*y' 0)
     rw[zero_add,vc.v_mul];have h0:(1:S4_2)<=vc.v (y' 0):=by
      refine le_trans (le_min (y 0) ?_) (S4_0m vc _ _)
      by_cases hl:vw=0
      {simp[hl,vc.v_zero]}
      {rw[vc.v_mul,vc.v_alg _ hl,zero_add];exact y 2}
     exact le_trans (by decide:(1:S4_2)<=1+1) (add_le_add (y 2) h0)}
    {change (1:S4_2)<=vc.v (0+y' 2*y' 1);rw[zero_add,vc.v_mul];exact le_trans (by decide:(1:S4_2)<=1+1) (add_le_add (y 2) (y 1))}
    {change (1:S4_2)<=vc.v (0+y' 2*1);rw[zero_add,mul_one];exact y 2}
   have v2:yt 2≠0:=by
    have h1:=congrFun vT i;have v0m:∀ s:Fin 3,A i s=if s=2 then 1 else 0:=fun s=>by
     fin_cases s<;>simp[A,vM]
    simp only[S4_9,S4_4,aeval_X,v0m,v0o,
     Fin.sum_univ_three,↓reduceIte,Fin.reduceEq,map_zero,map_one,zero_add,mul_one,
     mul_zero,one_mul,zero_mul,add_zero] at h1
    intro h0;rw[h0] at h1;exact v0e h1.symm
   have vl:(aeval x' G'=0->(∃ r,pd G' x' r≠0) ->
    (∃ k,jPair vc.toDerivCtx x' k≠0)->vc.isInt (omega vc.toDerivCtx G' x')) ->
    vc.isInt (omega vc.toDerivCtx g yt):=fun hG'int=>by
    refine S4_F vc (S4_4 v3) g H' (det3 v3) vn rfl
     (S4_1q v3) yt y' v0p hyt_ae hyt_pd hyt_j ?_
    intro hy'_ae hy'_pd hy'_j;let Φ:Fin 3->S4_1 K:=
     fun j=>C ((0:S4_7 K) j)+X 2*if j=2 then 1 else X j
    have vs:(fun r=>aeval y' (Φ r))=x':=by ext r;fin_cases r<;>simp[Φ,x']
    have vN:aeval x' G'=0:=by
     have:=congrArg (aeval y') vk
     rw[aeval_bind₁] at this;change aeval (fun r=>aeval y' (Φ r)) G'=aeval y' (X 2^2*H') at this;rw[vs] at this;rw[this];simp[hy'_ae]
    have vL:∃ r,pd G' x' r≠0:=by
     obtain ⟨s,hs⟩:=hy'_pd
     by_contra vp;push Not at vp
     apply hs;have h0:pd (bind₁ Φ G') y' s=0:=by
      rw[S4_0P Φ G' y' s];exact sum_eq_zero (fun r _=>by rw[vs,vp r,mul_zero])
     rw[show bind₁ Φ G'=X 2^2*H' from vk,pd,pderiv_mul] at h0
     by_cases hs2:s=2
     {subst hs2;simp[hy'_ae] at h0;exact h0.resolve_left v2}
     {simp[pderiv_X,hs2] at h0;exact h0.resolve_left v2}
    have v06:∃ k,jPair vc.toDerivCtx x' k≠0:=by
     obtain ⟨k,hk⟩:=hy'_j
     by_contra vp;push Not at vp
     let J:=fun r s=>pd (Φ r) y' s
     have v10:det3 J=y' 2^2:=by simp[J,Φ,det3,pd,pderiv_X];ring
     have v0t:∑ r:Fin 3,J r k*jPair vc.toDerivCtx x' r=0:=
      sum_eq_zero (fun r _=>by rw[vp r,mul_zero])
     have v0b:∀ t:Fin 3,∑ r:Fin 3,J r t*jPair vc.toDerivCtx x' r =
      det3 J*jPair vc.toDerivCtx y' t:=fun t=>by
      simp only[← vs,S4_0s vc.toDerivCtx Φ y',Fin.sum_univ_three]
      fin_cases t<;>simp only[S4_p,det3,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk]<;>ring
     have h0:=v0b k;rw[v0t,v10] at h0;exact (mul_ne_zero (pow_ne_zero 2 v2) hk) h0.symm
    have vi:det3 (fun r s=>pd (Φ r) y' s)=y' 2^2:=(by simp[Φ,det3,pd,pderiv_X];ring)
    have v00:∀ r:Fin 3,pd (bind₁ Φ G') y' r=y' 2^2*pd H' y' r:=fun r=>by
     unfold pd;rw[show bind₁ Φ G'=X 2^2*H' from vk,pderiv_mul]
     by_cases hr2:r=2
     {subst hr2;simp[hy'_ae]}
     {simp[pderiv_X,hr2]}
    have ⟨_,_,hom⟩:=S4_0e vc.toDerivCtx Φ G' H' y' (y' 2^2)
     (pow_ne_zero 2 v2) v00 (by rw[vi];exact pow_ne_zero 2 v2)
     hy'_ae (by rw[vs];exact vN) (by rw[vs];exact vL) (by rw[vs];exact v06)
    rw[vi,vs] at hom;rw[← mul_left_cancel₀ (pow_ne_zero 2 v2) hom];exact hG'int vN vL v06
   by_cases hb':b'≠0
   {exact vl (fun h1 h2 h3 =>
     S4_1z vc hA1 hDn G' H' b' v07 μ' hb' vZ vP v6 rfl rfl rfl
      vk x' y' vA
      (by
       refine le_trans (le_min (y 0) ?_) (S4_0m vc _ _)
       by_cases hl:vw=0
       {simp[hl,vc.v_zero]}
       {rw[vc.v_mul,vc.v_alg _ hl,zero_add];exact y 2})
      (y 1) (y 2) v2 (by ext r;simp[x']) h1 h2 h3)}
   {push Not at hb'
    by_cases hall0:v07=0/\μ'=0
    ·
     exfalso;have v0l:H'.homogeneousComponent 2=X 0^2:=by
      dsimp only[H'];rw[S4_v,vb,map_mul];have v17:bind₁ (S4_4 v3) (X 0-C vw*X 2)=X 0:=by
       simp[S4_4,v3,Fin.sum_univ_three]
      rw[v17,pow_two]
     have v0h:=S4_0v G' H'
      (S4_N G' _ vP (fun m hm=>le_trans (by norm_num) (v6 m hm).1))
      vk
     have vj:X 0∣H'.homogeneousComponent 3:=
      S4_0C (H'.homogeneousComponent 3) (fun n hn=>by
       have hd:n 0+n 1+n 2=3:=
        S4_K (homogeneousComponent_isHomogeneous 3 H') hn
       rw[mem_support_iff,coeff_homogeneousComponent,if_pos (by rw[S4_a];exact hd)] at hn;have hns:n∈H'.support:=mem_support_iff.mpr hn;rw[v0h] at hns;obtain ⟨m,hm,rfl⟩:=S4_03 _ G' hns;simp only[S4_g,S4_i,S4_h] at hd ⊢
       by_contra h0;push Not at h0
       have hm0:m 0=0:=by omega
       have v0d:(X (0:Fin 3)^2:S4_1 K)=monomial (S4_0 2 0 0) 1:=(by rw[S4_3];simp)
       have v0a:m≠S4_0 2 0 0:=fun h=>by
        have:=S4_8 0 h;simp[hm0] at this
       have hmR:m∈(G'-X 0^2).support:=(by rw[mem_support_iff,coeff_sub,v0d,coeff_monomial,if_neg v0a.symm,sub_zero];exact S4_j hm)
       have ⟨h3,h00,h01,_,_⟩:=v6 m hmR;have v0j:m=S4_0 0 2 1\/m=S4_0 0 1 3\/m=S4_0 0 0 5:=by
        have v0k:∀ a b c:ℕ,3<=a+b+c->a+b+(a+b+c-2)=3->a=0 ->
         (b=0->5<=c->c=5) /\
         (b=1->3<=c->c=3) /\
         (b≠0->b≠1->b=2/\c=1):=by
         intro a b c h1 h2 h0;subst h0;omega
        have hA:=v0k (m 0) (m 1) (m 2) h3 hd hm0
        by_cases hm10:m 1=0
        {have hm2:m 2=5:=hA.1 hm10 (h00 ⟨hm0,hm10⟩);right;right;rw[S4_c m,hm0,hm10,hm2]}
        {by_cases hm11:m 1=1
         {have hm2:m 2=3:=hA.2.1 hm11 (h01 ⟨hm0,hm11⟩);right;left;rw[S4_c m,hm0,hm11,hm2]}
         {obtain ⟨hm1,hm2⟩:=hA.2.2 hm10 hm11;left;rw[S4_c m,hm0,hm1,hm2]}}
       rcases v0j with rfl|rfl|rfl
       {exact (S4_j hm) hb'}
       {exact (S4_j hm) hall0.1}
       {exact (S4_j hm) hall0.2})
     let B:=S4_l A v3;have vr:det3 B≠0:=by rw[S4_1o];exact mul_ne_zero vf vn
     obtain ⟨v14,v0n,vU,v0i,vD⟩:=S4_1E q B vr w H' (S4_1D q A v3 w) v0l vj;exact vC ⟨vz,deps.doubleLine_of_unode_dvd_cubic w q v14 v0n vU vz v0i vD⟩
    {have ha':a'≠0:=by change coeff (S4_0 0 3 0) (bind₁ S0 f)≠0;dsimp only[S0];rw[v12];exact S4_1F f vS vQ hc (by rw[← v16];exact hb')
     exact vl (fun h1 h2 h3 =>
      S4_1C vc hA1 G' v6 hb' ha' hall0 x' vA h1 h2 h3)}}}
end S4_Helpers
theorem local_omega_isInt
 (deps:S4_Sec1Deps.{u})
 (hA1:A1ConicProp.{u}) (hAn:AnBinodeProp.{u}) (hDn:DnProp.{u}):
 LocalOmegaIsIntProp.{u}:=by
 intro K L Res _ _ _ _ _ _ vc G hdeg x hx hG_ae hpd hj hnot4 hnot3 hnotInf hnot_d hnot_e
 by_cases hsm:∃ i:Fin 3,vc.resEval x hx (pderiv i G)≠0
 {obtain ⟨i,hi⟩:=hsm;exact S4_0c vc G x hx hG_ae hi}
 {push Not at hsm;have t:(SingSet G).Finite:=(by rw[Set.not_infinite] at hnotInf;refine hnotInf.subset (fun p hp=>(S4_09 G p).mp hp))
  let S:Finset (S4_1 K):={G,pderiv 0 G,pderiv 1 G,pderiv 2 G};have vo:{p:S4_7 K|∀ P∈S,eval p P=0}.Finite:=by
   refine t.subset (fun p hp=>⟨hp G (by simp[S]),fun i=>?_⟩)
   fin_cases i<;>exact hp _ (by simp[S])
  have vj:∀ P∈S,vc.resEval x hx P=0:=fun P hP=>by
   simp only[S,Finset.mem_insert,Finset.mem_singleton] at hP
   rcases hP with h|h|h|h
   {rw[h];exact (vc.resEval_eq_zero_iff x hx G).mpr (by rw[hG_ae,vc.v_zero];exact le_top)}
   {rw[h];exact hsm 0}
   {rw[h];exact hsm 1}
   {rw[h];exact hsm 2}
  obtain ⟨p,vs,g⟩:=deps.nullstellensatz_localize vc S x hx vo vj;have v5:p∈SingSet G:=⟨vs G (by simp[S]),fun i=>by fin_cases i<;>exact vs _ (by simp[S])⟩
  have vr:G≠0:=fun h0=>by
   obtain ⟨i,hi⟩:=hpd;apply hi;simp[pd,h0]
  have c:multiplicityAt G p 2:=
   S4_1u G hdeg vr p v5 hnot4 hnot3
  let Gp:=bind₁ (fun r=>X r+C (p r)) G;let v2:=Gp.homogeneousComponent 2;have vf:v2.IsHomogeneous 2:=homogeneousComponent_isHomogeneous 2 Gp;have vq:v2≠0:=fun h0 =>
   c.2 (by
    rw[show orderAtLeast G p 3<->orderAtLeast Gp 0 3 by
     simp[orderAtLeast,Gp,bind₁_X_left],S4_08]
    intro k hk
    by_cases hk2:k=2
    {subst hk2;exact h0}
    {exact (S4_08 Gp 2).mp
      (by simpa[orderAtLeast,Gp,bind₁_X_left] using c.1) k (by omega)})
  rcases deps.quadric3_classify v2 vf vq with
   ⟨M,hM,hconic⟩|⟨M,hM,hbin⟩|⟨M,hM,hunode⟩
  ·
   let f:=bind₁ (S4_9 p M) G;let y:Fin 3->L:=fun r=>∑ s:Fin 3,algebraMap K L (S4_6 M r s) *
    (x s-algebraMap K L (p s))
   have vv:(fun r=>aeval y (S4_9 p M r))=x:=S4_0j p M hM x;have v4:∀ k,(1:S4_2)<=vc.v (y k):=S4_0k vc (S4_6 M) _ g;have z:orderAtLeast f 0 2:=(S4_Z G p M hM 2).mpr c.1;have v3:f.homogeneousComponent 2 =
    X 0^2+C 0*X 0*X 2+C 1*X 1*X 2+C 0*X 2^2:=by
    dsimp only[f];rw[S4_D,S4_v];change bind₁ (S4_4 M) v2=_;unfold S4_4;rw[hconic];simp
   exact S4_F vc (S4_9 p M) G f (det3 M) hM rfl
    (S4_06 p M) x y vv hG_ae hpd hj
    (hA1 vc f 0 1 0 one_ne_zero z v3 y v4)
  ·
   let f:=bind₁ (S4_9 p M) G;let y:Fin 3->L:=fun r=>∑ s:Fin 3,algebraMap K L (S4_6 M r s) *
    (x s-algebraMap K L (p s))
   have vv:(fun r=>aeval y (S4_9 p M r))=x:=S4_0j p M hM x;have v4:∀ k,(1:S4_2)<=vc.v (y k):=S4_0k vc (S4_6 M) _ g;have ve:(SingSet f).Finite:=S4_0l G p M hM t;have z:orderAtLeast f 0 2:=(S4_Z G p M hM 2).mpr c.1;have v3:f.homogeneousComponent 2=X 0*X 1:=(by dsimp only[f];rw[S4_D,S4_v];change bind₁ (S4_4 M) v2=_;unfold S4_4;exact hbin)
   exact S4_F vc (S4_9 p M) G f (det3 M) hM rfl
    (S4_06 p M) x y vv hG_ae hpd hj
    (hAn vc f ve z v3 y v4)
  ·
   let n:=bind₁ (S4_4 (S4_6 M)) (X 0);have v9:n.IsHomogeneous 1:=S4_07 _ (isHomogeneous_X K 0);have w:n≠0:=fun h0=>by
    have:=congrArg (bind₁ (S4_4 M)) h0
    rw[S4_12 M hM,map_zero] at this;exact X_ne_zero (0:Fin 3) this
   have v1:v2=n^2:=by
    have:=congrArg (bind₁ (S4_4 (S4_6 M))) hunode
    change bind₁ (S4_4 (S4_6 M)) (bind₁ (S4_4 M) v2)=_ at this;rwa[S4_L M hM,map_pow] at this
   have vl:¬n∣Gp.homogeneousComponent 3:=fun hdvd =>
    hnot_d ⟨p,c,deps.doubleLine_of_unode_dvd_cubic G p n v9 w c v1 hdvd⟩
   let dx:Fin 3->L:=fun k=>x k-algebraMap K L (p k)
   have vn:∃ k:Fin 3,dx k≠0:=by
    by_contra vu;push Not at vu
    have vw:x=fun k=>algebraMap K L (p k):=(by ext k;exact sub_eq_zero.mp (vu k))
    obtain ⟨i,hi⟩:=hpd;apply hi;rw[pd,vw];change aeval (algebraMap K L∘p) (pderiv i G)=0;rw[aeval_algebraMap_apply,aeval_eq_eval,v5.2 i,map_zero]
   obtain ⟨i,v8,vp⟩:=S4_0N vc dx vn;obtain ⟨a,d⟩:=S4_W G p i c.1;let b:Fin 3->L:=fun k=>if k=i then dx i else dx k/dx i
   have v0:(fun j=>algebraMap K L (p j)+b i*if j=i then 1 else b j)=x:=by
    ext j;by_cases hji:j=i
    {subst hji;simp[b,dx]}
    {simp[b,hji,mul_div_cancel₀ _ v8,dx]}
   have e:∀ k:Fin 3,vc.isInt (b k):=fun k=>by
    rw[vc.isInt_iff];by_cases hki:k=i
    {subst hki;simp[b];exact le_trans (by decide:(0:S4_2)<=1) (g k)}
    {simp[b,hki];exact S4_B vc v8 (vp k)}
   have vd:b i≠0:=by simpa[b] using v8
   have vg:(1:S4_2)<=vc.v (b i):=by simpa[b] using g i
   refine S4_V vc G a p i d x b vd v0 hG_ae hpd hj ?_
   intro hy_ae hy_pd hy_j
   by_cases hsmH:∃ m:Fin 3,vc.resEval b e (pderiv m a)≠0
   {obtain ⟨m,hm⟩:=hsmH;exact S4_0c vc a b e hy_ae hm}
   {push Not at hsmH
    have va:{q∈SingSet a|q i=0}.Finite:=
     S4_1v G p i n v9 w a c.1 v1 vl d
    let SH:Finset (S4_1 K):=
     {X i,a,pderiv 0 a,pderiv 1 a,pderiv 2 a}
    have vk:{q:S4_7 K|∀ P∈SH,eval q P=0}.Finite:=by
     refine va.subset (fun q hq=>⟨⟨hq a (by simp[SH]),fun m=>?_⟩,?_⟩)
     {fin_cases m<;>exact hq _ (by simp[SH])}
     {simpa using hq (X i) (by simp[SH])}
    have v7:∀ P∈SH,vc.resEval b e P=0:=fun P hP=>by
     simp only[SH,Finset.mem_insert,Finset.mem_singleton] at hP
     rcases hP with h|h|h|h|h
     {rw[h];exact (vc.resEval_eq_zero_iff b e (X i)).mpr (by simpa using vg)}
     {rw[h];exact (vc.resEval_eq_zero_iff b e a).mpr (by rw[hy_ae,vc.v_zero];exact le_top)}
     {rw[h];exact hsmH 0}
     {rw[h];exact hsmH 1}
     {rw[h];exact hsmH 2}
    obtain ⟨q,vb,vh⟩:=deps.nullstellensatz_localize vc SH b e vk v7;have vt:q i=0:=by simpa using vb (X i) (by simp[SH])
    have vi:q∈SingSet a:=
     ⟨vb a (by simp[SH]),fun m=>by fin_cases m<;>exact vb _ (by simp[SH])⟩
    have vm:(SingSet a).Finite:=
     S4_1t G p i a d t va
    have v6:¬(multiplicityAt a q 2 /\
     ∃ k M,transform a q k M/\doubleLine M k):=
     fun h=>hnot_e ⟨p,c,i,a,d,q,vt,h⟩
    exact S4_1G deps vc hA1 hAn hDn G a p q i n v9 w hdeg c
     v1 vl t vm d vi vt v6 x b vd
     v0 vh hy_ae hy_pd hy_j}}
end Mo319724Proof

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2 Finset
open Finsupp (single sum_fintype prod_fintype add_apply)
open scoped Classical
universe u
noncomputable section
section
variable {K:Type u} [Field K]
private lemma S2_w {n:ℕ} {p:MvPolynomial (Fin n) K} (hp:Irreducible p):Prime p:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
private lemma S2_l {n:ℕ} (m:Fin n →₀ ℕ) :
 Finsupp.weight (1:Fin n->ℕ) m=∑ i:Fin n,m i:=by
 rw[Finsupp.weight_apply,sum_fintype _ _ (fun _=>by simp)]
 simp
private lemma S2_ap {n:ℕ} (m:Fin n →₀ ℕ) :
 Finsupp.degree m=∑ i:Fin n,m i:=by
 change (∑ i ∈ m.support,m i)=∑ i:Fin n,m i
 rw[<- sum_fintype m (fun _ e=>e) (fun _=>rfl)]
 rfl
private lemma S2_x {n:ℕ}
 {p:MvPolynomial (Fin n) K} {m:Fin n →₀ ℕ} (hm:m ∈ p.support) :
 m.sum (fun _ e=>e)<=p.totalDegree:=
 le_sup (f:=fun s:Fin n →₀ ℕ=>s.sum fun _ e=>e) hm
private lemma S2_C {n m:ℕ}
 (f:Fin m->MvPolynomial (Fin n) K) (x:Fin n->K) (P:MvPolynomial (Fin m) K) :
 eval x (bind₁ f P)=eval (applyForms f x) P:=
 aeval_bind₁ x f P
private lemma S2_Q {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (r:Fin 2):ctx.D r 0=0:=by
 have h:=ctx.D_alg r 0
 rwa [map_zero] at h
private lemma S2_7 {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (r:Fin 2):ctx.D r 1=0:=by
 have h:=ctx.D_alg r 1
 rwa [map_one] at h
private lemma S2_aq {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (r:Fin 2) (a:L) (n:ℕ) :
 ctx.D r (a^n)=(n:L)*a^(n - 1)*ctx.D r a:=by
 induction n with
 |zero=>simp[S2_7]
 |succ n ih=>
  rw[pow_succ,ctx.D_mul,ih]
  cases n with
  |zero=>simp
  |succ m=>
   push_cast
   ring
private lemma S2_D {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (r:Fin 2) (a b:L) (hb:b ≠ 0) :
 ctx.D r (a / b)=(ctx.D r a*b - a*ctx.D r b) / b^2:=by
 have h:=ctx.D_mul r (a / b) b
 rw[div_mul_cancel₀ a hb] at h
 have h1:ctx.D r (a / b)*b=ctx.D r a - (a / b)*ctx.D r b:=eq_sub_of_add_eq h.symm
 field_simp[hb] at h1 ⊢
 linear_combination h1
private lemma S2_8 {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (r:Fin 2) (b:L) (hb:b ≠ 0) :
 ctx.D r b⁻¹=-ctx.D r b / b^2:=by
 rw[<- one_div,S2_D ctx r 1 b hb,S2_7]
 ring
private lemma S2_R {L:Type u} [Field L] [Algebra K L] {n:ℕ}
 (ctx:DerivCtx K L) (r:Fin 2) (x:Fin n->L) (P:MvPolynomial (Fin n) K) :
 ctx.D r (aeval x P)=∑ i:Fin n,aeval x (pderiv i P)*ctx.D r (x i):=by
 induction P using induction_on with
 |C c=>
  simp[ctx.D_alg]
 |add p q hp hq=>
  simp only[map_add,ctx.D_add,hp,hq,<- sum_add_distrib,add_mul]
 |mul_X p j ih=>
  simp only[map_mul,aeval_X,ctx.D_mul,ih,pderiv_mul,pderiv_X,map_add]
  have hsum:∑ i:Fin n,aeval x (pderiv i p*X j+p*Pi.single (M:=fun _=>MvPolynomial (Fin n) K) j 1 i)*ctx.D r (x i) =
   (∑ i:Fin n,aeval x (pderiv i p)*ctx.D r (x i))*x j +
   aeval x p*ctx.D r (x j):=by
   simp only[map_add,map_mul,aeval_X,add_mul,sum_add_distrib]
   congr 1
   · rw[sum_mul]
     apply sum_congr rfl
     intro i _
     ring
   · rw[sum_eq_single j]
     · simp
     · intro i _ hij
       simp[Pi.single_eq_of_ne hij]
     · intro h
       exact (h (mem_univ j)).elim
  exact hsum.symm.trans (sum_congr rfl fun i _=>by
   by_cases hji:j=i
   · subst hji;simp[map_add,map_mul,aeval_X]
   · have hij:i ≠ j:=Ne.symm hji
     simp[map_mul,aeval_X,Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hji])
private lemma S2_S {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (a:L):jac ctx a a=0:=by
 unfold jac;ring
private lemma S2_T {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (a b:L):jac ctx b a=-jac ctx a b:=by
 unfold jac;ring
private lemma S2_ar {L:Type u} [Field L] [Algebra K L] {n:ℕ}
 (ctx:DerivCtx K L) (x:Fin n->L) (c0 c1:Fin n->L) (u0 u1:L)
 (h0:∀ r,ctx.D r u0=∑ i:Fin n,c0 i*ctx.D r (x i))
 (h1:∀ r,ctx.D r u1=∑ j:Fin n,c1 j*ctx.D r (x j)) :
 jac ctx u0 u1=∑ i:Fin n,∑ j:Fin n,c0 i*c1 j*jac ctx (x i) (x j):=by
 unfold jac
 rw[h0 0,h1 1,h0 1,h1 0]
 rw[sum_mul,sum_mul]
 simp_rw[mul_sum]
 rw[<- sum_sub_distrib]
 apply sum_congr rfl
 intro i _
 rw[<- sum_sub_distrib]
 apply sum_congr rfl
 intro j _
 ring
private lemma S2_as {L:Type u} [Field L] [Algebra K L]
 (ctx:DerivCtx K L) (G:MvPolynomial (Fin 3) K) (x:Fin 3->L)
 (hG:aeval x G=0) (hpd:∃ i,pd G x i ≠ 0) (hj:∃ k,jPair ctx x k ≠ 0) :
 omega ctx G x ≠ 0:=by
 have hr:∀ r,pd G x 0*ctx.D r (x 0)+pd G x 1*ctx.D r (x 1)+pd G x 2*ctx.D r (x 2)=0:=fun r=>by
  have h:=S2_R ctx r x G;rw[hG,S2_Q,Fin.sum_univ_three] at h;simpa[pd] using h.symm
 have r0:=hr 0;have r1:=hr 1
 have h01:pd G x 0*jPair ctx x 1=pd G x 1*jPair ctx x 0:=by
  simp only[jPair,jac];linear_combination ctx.D 0 (x 2)*r1 - ctx.D 1 (x 2)*r0
 have h02:pd G x 0*jPair ctx x 2=pd G x 2*jPair ctx x 0:=by
  simp only[jPair,jac];linear_combination ctx.D 1 (x 1)*r0 - ctx.D 0 (x 1)*r1
 have h12:pd G x 1*jPair ctx x 2=pd G x 2*jPair ctx x 1:=by
  simp only[jPair,jac];linear_combination ctx.D 0 (x 0)*r1 - ctx.D 1 (x 0)*r0
 have hp:∀ i k:Fin 3,pd G x i*jPair ctx x k=pd G x k*jPair ctx x i:=fun i k=>by
  fin_cases i <;> fin_cases k
  · exact rfl
  · exact h01
  · exact h02
  · exact h01.symm
  · exact rfl
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact rfl
 rcases hj with ⟨k,hk⟩
 have hne:∀ i,pd G x i ≠ 0->jPair ctx x i ≠ 0:=fun i hi hz=>
  mul_ne_zero hi hk (by rw[hp i k,hz,mul_zero])
 unfold omega;split_ifs with h0 h1
 · exact div_ne_zero (hne 0 h0) h0
 · exact div_ne_zero (hne 1 h1) h1
 · have h2:pd G x 2 ≠ 0:=by rcases hpd with ⟨i,hi⟩;fin_cases i <;> first|exact (h0 hi).elim|exact (h1 hi).elim|exact hi
   exact div_ne_zero (hne 2 h2) h2
private lemma S2_U {n:ℕ} {c:K} (hc:c ≠ 0) :
 IsUnit (C c:MvPolynomial (Fin n) K):=
 ⟨⟨C c,C c⁻¹,by rw[<- map_mul,mul_inv_cancel₀ hc,map_one],
  by rw[<- map_mul,inv_mul_cancel₀ hc,map_one]⟩,rfl⟩
private lemma S2_at {n:ℕ}
 {p:MvPolynomial (Fin n) K} (hp:IsUnit p):p.totalDegree=0:=by
 rcases hp with ⟨u,hpu⟩
 have h1:(p*↑u⁻¹).totalDegree=0:=by
  rw[<- hpu,Units.mul_inv,totalDegree_one]
 have hadd:p.totalDegree+(↑u⁻¹:MvPolynomial (Fin n) K).totalDegree=0:=by
  rw[<- totalDegree_mul_of_isDomain (by rw[<- hpu];exact u.ne_zero) u⁻¹.ne_zero,h1]
 omega
private lemma S2_V {n:ℕ}
 {p:MvPolynomial (Fin n) K} (hp0:p ≠ 0) (hnu:¬IsUnit p):1<=p.totalDegree:=by
 by_contra hlt
 have h0:p.totalDegree=0:=by omega
 have hC:p=C (coeff 0 p):=by
  ext m
  by_cases hm:m=0
  · subst hm;simp
  · rw[coeff_C,if_neg (Ne.symm hm)]
    by_contra hne
    have hle:m.sum (fun _ e=>e)<=p.totalDegree:=
     S2_x (mem_support_iff.mpr hne)
    rw[h0] at hle
    apply hm
    ext i
    have hsum:∑ j:Fin n,m j=0:=by
     rw[<- sum_fintype m (fun _ e=>e) (fun _=>rfl)]
     omega
    have:=sum_eq_zero_iff.mp hsum i (mem_univ i)
    exact this
 have hc0:coeff 0 p ≠ 0:=fun hc=>hp0 (by rw[hC,hc,map_zero])
 exact hnu (by rw[hC];exact S2_U hc0)
private abbrev S2_b (K:Type u) [Field K]:=MvPolynomial (Fin 2) K
private abbrev S2_c (K:Type u) [Field K]:=FractionRing (MvPolynomial (Fin 2) K)
private def S2_a:S2_b K →+* S2_c K:=
 algebraMap (S2_b K) (S2_c K)
private def S2_p:S2_b K →ₐ[K] S2_c K:=
 IsScalarTower.toAlgHom K (S2_b K) (S2_c K)
private lemma S2_9 :
 Function.Injective (S2_a (K:=K)):=
 IsFractionRing.injective (S2_b K) (S2_c K)
private lemma S2_W {p:S2_b K} :
 S2_a p=0↔p=0:=by
 constructor
 · intro h;exact S2_9 (by simpa using h)
 · intro h;simp[h]
private lemma S2_j {p:S2_b K} :
 S2_a p ≠ 0↔p ≠ 0:=
 not_congr S2_W
private lemma S2_i (a:S2_c K) :
 ∃ p q:S2_b K,q ≠ 0∧a=S2_a p / S2_a q:=by
 rcases IsLocalization.surj (nonZeroDivisors (S2_b K)) a with ⟨⟨p,q⟩,h⟩
 have hq:(q:S2_b K) ≠ 0:=nonZeroDivisors.ne_zero q.2
 refine ⟨p,q,hq,?_⟩
 have hq':S2_a (q:S2_b K) ≠ 0:=S2_j.mpr hq
 exact (eq_div_iff hq').mpr (by simpa[S2_a] using h)
private lemma S2_X {p1 q1 p2 q2:S2_b K}
 (hq1:q1 ≠ 0) (hq2:q2 ≠ 0) :
 S2_a p1 / S2_a q1=S2_a p2 / S2_a q2↔p1*q2=p2*q1:=by
 have h1:S2_a q1 ≠ 0:=S2_j.mpr hq1
 have h2:S2_a q2 ≠ 0:=S2_j.mpr hq2
 rw[div_eq_div_iff h1 h2,<- map_mul,<- map_mul]
 exact S2_9.eq_iff
private def S2_f (r:Fin 2)
 (a:S2_c K):S2_c K:=
 let p:=(S2_i a).choose
 let q:=(S2_i a).choose_spec.choose
 S2_a (pderiv r p*q - p*pderiv r q) / S2_a (q*q)
private lemma S2_r (r:Fin 2)
 (p q:S2_b K) (hq:q ≠ 0) :
 S2_f r (S2_a p / S2_a q) =
  S2_a (pderiv r p*q - p*pderiv r q) / S2_a (q*q):=by
 set a:=S2_a p / S2_a q
 set p0:=(S2_i a).choose
 set q0:=(S2_i a).choose_spec.choose
 have hq0:q0 ≠ 0:=(S2_i a).choose_spec.choose_spec.1
 have heq_a:a=S2_a p0 / S2_a q0:=(S2_i a).choose_spec.choose_spec.2
 have heq:p0*q=p*q0:=(S2_X hq0 hq).mp heq_a.symm
 have hd:=congrArg (pderiv r) heq
 simp only[pderiv_mul] at hd
 have hnum:(pderiv r p0*q0 - p0*pderiv r q0)*(q*q) =
  (pderiv r p*q - p*pderiv r q)*(q0*q0):=by
  linear_combination q0*q*hd - (q0*pderiv r q+q*pderiv r q0)*heq
 change S2_a (pderiv r p0*q0 - p0*pderiv r q0) / S2_a (q0*q0)=_
 exact (S2_X (mul_ne_zero hq0 hq0) (mul_ne_zero hq hq)).mpr hnum
private lemma S2_Y (r:Fin 2) (p:S2_b K) :
 S2_f r (S2_a p)=S2_a (pderiv r p):=by
 have h:=S2_r r p 1 one_ne_zero
 simpa[pderiv_one] using h
private def S2_m (K:Type u) [Field K] :
 DerivCtx K (S2_c K) where
 D:=S2_f
 D_add r a b:=by
  rcases S2_i a with ⟨p1,q1,hq1,rfl⟩
  rcases S2_i b with ⟨p2,q2,hq2,rfl⟩
  have h1:S2_a q1 ≠ 0:=S2_j.mpr hq1
  have h2:S2_a q2 ≠ 0:=S2_j.mpr hq2
  have hadd:S2_a p1 / S2_a q1+S2_a p2 / S2_a q2 =
   S2_a (p1*q2+p2*q1) / S2_a (q1*q2):=by
   simp only[map_add,map_mul];field_simp[h1,h2]
  rw[hadd,S2_r r _ _ (mul_ne_zero hq1 hq2),
   S2_r r p1 q1 hq1,S2_r r p2 q2 hq2]
  simp only[map_add,pderiv_mul,map_sub,map_mul]
  field_simp[h1,h2]
  ring
 D_mul r a b:=by
  rcases S2_i a with ⟨p1,q1,hq1,rfl⟩
  rcases S2_i b with ⟨p2,q2,hq2,rfl⟩
  have h1:S2_a q1 ≠ 0:=S2_j.mpr hq1
  have h2:S2_a q2 ≠ 0:=S2_j.mpr hq2
  have hmul:S2_a p1 / S2_a q1*(S2_a p2 / S2_a q2) =
   S2_a (p1*p2) / S2_a (q1*q2):=by
   simp only[map_mul];field_simp[h1,h2]
  rw[hmul,S2_r r _ _ (mul_ne_zero hq1 hq2),
   S2_r r p1 q1 hq1,S2_r r p2 q2 hq2]
  simp only[pderiv_mul,map_add,map_sub,map_mul]
  field_simp[h1,h2]
  ring
 D_alg r c:=by
  have h:algebraMap K (S2_c K) c=S2_a (C c):=by
   simp[S2_a,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]
  rw[h,S2_Y,pderiv_C,map_zero]
private lemma S2_au {h p:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0):∃ n:ℕ,¬h^n∣p:=by
 refine ⟨p.totalDegree+1,?_⟩
 rintro ⟨q,hq⟩
 have hq0:q ≠ 0:=right_ne_zero_of_mul (by rwa [<- hq])
 have hhd:1<=h.totalDegree:=S2_V hh.ne_zero hh.not_isUnit
 have hdeg:=totalDegree_mul_of_isDomain (pow_ne_zero (p.totalDegree+1) hh.ne_zero) hq0
 have hpow_deg:(h^(p.totalDegree+1)).totalDegree=(p.totalDegree+1)*h.totalDegree:=by
  induction (p.totalDegree+1) with
  |zero=>simp
  |succ k ih=>
   rw[pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero k hh.ne_zero) hh.ne_zero,ih]
   ring
 rw[<- hq,hpow_deg] at hdeg
 nlinarith
private def S2_d (h p:S2_b K):ℕ:=
 if hx:∃ n:ℕ,¬h^n∣p then Nat.find hx - 1 else 0
private lemma S2_Z {h p:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) :
 h^S2_d h p∣p∧¬h^(S2_d h p+1)∣p:=by
 have hx:=S2_au hh hp
 have hord:S2_d h p=Nat.find hx - 1:=dif_pos hx
 have hnot:=Nat.find_spec hx
 have hpos:1<=Nat.find hx:=by
  by_contra hlt
  have h0:Nat.find hx=0:=by omega
  rw[h0,pow_zero] at hnot
  exact hnot (one_dvd p)
 rw[hord,Nat.sub_add_cancel hpos]
 refine ⟨?_,hnot⟩
 by_contra hnd
 have:=Nat.find_min' hx hnd
 omega
private lemma S2_v {h p:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) (n:ℕ) :
 h^n∣p↔n<=S2_d h p:=by
 rcases S2_Z hh hp with ⟨hd,hnd⟩
 constructor
 · intro hn
   by_contra hgt
   have hle:S2_d h p+1<=n:=by omega
   exact hnd (dvd_trans (pow_dvd_pow h hle) hn)
 · intro hn
   exact dvd_trans (pow_dvd_pow h hn) hd
private lemma S2_J {h p:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) :
 h∣p↔1<=S2_d h p:=by
 simpa using S2_v hh hp 1
private lemma S2_E {h p:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) :
 S2_d h p=0↔¬h∣p:=by
 rw[S2_J hh hp];omega
private lemma S2_u {h p q:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) (hq:q ≠ 0) :
 S2_d h (p*q)=S2_d h p+S2_d h q:=by
 have hpr:Prime h:=S2_w hh
 set a:=S2_d h p
 set b:=S2_d h q
 rcases S2_Z hh hp with ⟨hdp,hndp⟩
 rcases S2_Z hh hq with ⟨hdq,hndq⟩
 rcases hdp with ⟨p',hp'⟩
 rcases hdq with ⟨q',hq'⟩
 change p=h^a*p' at hp'
 change q=h^b*q' at hq'
 change ¬h^(a+1)∣p at hndp
 change ¬h^(b+1)∣q at hndq
 have hndp':¬h∣p':=fun ⟨r,hr⟩=>hndp ⟨r,by rw[hp',hr,pow_succ];ring⟩
 have hndq':¬h∣q':=fun ⟨r,hr⟩=>hndq ⟨r,by rw[hq',hr,pow_succ];ring⟩
 have hle:a+b<=S2_d h (p*q):=
  (S2_v hh (mul_ne_zero hp hq) (a+b)).mp
   ⟨p'*q',by rw[hp',hq',pow_add];ring⟩
 have hnot:¬h^(a+b+1)∣p*q:=by
  rintro ⟨r,hr⟩
  have heq:h^(a+b)*(p'*q')=h^(a+b)*(h*r):=by
   calc h^(a+b)*(p'*q')
    = p*q:=by rw[hp',hq',pow_add];ring
    _=h^(a+b+1)*r:=hr
    _=h^(a+b)*(h*r):=by rw[pow_succ];ring
  have hcanc:=mul_left_cancel₀ (pow_ne_zero (a+b) hh.ne_zero) heq
  exact (hpr.dvd_or_dvd ⟨r,hcanc⟩).elim hndp' hndq'
 have hlt:¬a+b+1<=S2_d h (p*q):=
  mt (S2_v hh (mul_ne_zero hp hq) (a+b+1)).mpr hnot
 omega
private lemma S2_aa {h p:S2_b K}
 (hh:Irreducible h) (n:ℕ) (hp:p ≠ 0) :
 S2_d h (p^n)=n*S2_d h p:=by
 induction n with
 |zero=>
  rw[pow_zero,zero_mul,S2_E hh one_ne_zero]
  exact fun hd=>hh.not_isUnit (isUnit_of_dvd_one hd)
 |succ n ih=>
  rw[pow_succ,S2_u hh (pow_ne_zero n hp) hp,ih]
  ring
private lemma S2_0 {h:S2_b K} (hh:Irreducible h) :
 S2_d h h=1:=by
 have h1:1<=S2_d h h:=(S2_J hh hh.ne_zero).mp dvd_rfl
 have h2:¬2<=S2_d h h:=by
  intro hle
  rcases (S2_v hh hh.ne_zero 2).mpr hle with ⟨r,hr⟩
  have:1=h*r:=mul_left_cancel₀ hh.ne_zero (by simpa[pow_two,mul_assoc] using hr)
  exact hh.not_isUnit (isUnit_of_dvd_one ⟨r,this⟩)
 omega
private lemma S2_K {h u:S2_b K}
 (hh:Irreducible h) (hu:IsUnit u):S2_d h u=0:=by
 rw[S2_E hh hu.ne_zero]
 intro hd
 exact hh.not_isUnit (isUnit_of_dvd_unit hd hu)
private lemma S2_av {h p q:S2_b K}
 (hh:Irreducible h) (hp:p ≠ 0) (hq:q ≠ 0) (hpq:p+q ≠ 0) :
 min (S2_d h p) (S2_d h q)<=S2_d h (p+q):=by
 set n:=min (S2_d h p) (S2_d h q)
 have hdp:h^n∣p:=(S2_v hh hp n).mpr (min_le_left _ _)
 have hdq:h^n∣q:=(S2_v hh hq n).mpr (min_le_right _ _)
 exact (S2_v hh hpq n).mp (dvd_add hdp hdq)
private def S2_g (h:S2_b K)
 (a:S2_c K):WithTop ℤ:=
 let p:=(S2_i a).choose
 let q:=(S2_i a).choose_spec.choose
 if p=0 then (⊤:WithTop ℤ) else ((S2_d h p:ℤ) - (S2_d h q:ℤ))
private lemma S2_q {h:S2_b K} (hh:Irreducible h)
 {p q:S2_b K} (hp:p ≠ 0) (hq:q ≠ 0) :
 S2_g h (S2_a p / S2_a q)=((S2_d h p:ℤ) - (S2_d h q:ℤ)):=by
 set a:=S2_a p / S2_a q
 set p0:=(S2_i a).choose
 set q0:=(S2_i a).choose_spec.choose
 have hq0:q0 ≠ 0:=(S2_i a).choose_spec.choose_spec.1
 have heq_a:a=S2_a p0 / S2_a q0:=(S2_i a).choose_spec.choose_spec.2
 have hmul:p0*q=p*q0:=(S2_X hq0 hq).mp heq_a.symm
 have hp0:p0 ≠ 0:=by
  intro h0
  rw[h0,zero_mul] at hmul
  exact (mul_ne_zero hp hq0) hmul.symm
 change (if p0=0 then (⊤:WithTop ℤ) else ((S2_d h p0:ℤ) - (S2_d h q0:ℤ)))=_
 rw[if_neg hp0]
 have ho:=congrArg (S2_d h) hmul
 rw[S2_u hh hp0 hq,S2_u hh hp hq0] at ho
 exact_mod_cast (by omega:(S2_d h p0:ℤ) - S2_d h q0 =
  (S2_d h p:ℤ) - S2_d h q)
private lemma S2_F {h:S2_b K} (hh:Irreducible h)
 {p:S2_b K} (hp:p ≠ 0) :
 S2_g h (S2_a p)=(S2_d h p:ℤ):=by
 have h1:=S2_q hh hp one_ne_zero
 rw[map_one,div_one,S2_K hh isUnit_one] at h1
 simpa using h1
private lemma S2_s {h:S2_b K} :
 S2_g h (0:S2_c K)=⊤:=by
 set p0:=(S2_i (0:S2_c K)).choose
 set q0:=(S2_i (0:S2_c K)).choose_spec.choose
 have hq0:q0 ≠ 0:=(S2_i (0:S2_c K)).choose_spec.choose_spec.1
 have heq:(0:S2_c K)=S2_a p0 / S2_a q0:=
  (S2_i (0:S2_c K)).choose_spec.choose_spec.2
 have hp0:p0=0:=by
  have hqF:S2_a q0 ≠ 0:=S2_j.mpr hq0
  have:S2_a p0=0:=(div_eq_zero_iff.mp heq.symm).resolve_right hqF
  exact S2_W.mp this
 change (if p0=0 then (⊤:WithTop ℤ) else _)=⊤
 rw[if_pos hp0]
private lemma S2_M {h:S2_b K} (hh:Irreducible h)
 (a:S2_c K):S2_g h a=⊤↔a=0:=by
 constructor
 · intro hv
   rcases S2_i a with ⟨p,q,hq,rfl⟩
   by_cases hp:p=0
   · simp[hp]
   · rw[S2_q hh hp hq] at hv
     exact absurd hv WithTop.coe_ne_top
 · rintro rfl;exact S2_s
private def S2_k (h:S2_b K) (a:S2_c K):Prop:=
 ∃ p q:S2_b K,¬h∣q∧a=S2_a p / S2_a q
private lemma S2_L {h:S2_b K} (hh:Irreducible h)
 (a:S2_c K):S2_k h a↔(0:WithTop ℤ)<=S2_g h a:=by
 constructor
 · rintro ⟨p,q,hnq,rfl⟩
   have hq:q ≠ 0:=fun h0=>hnq (by simp[h0])
   by_cases hp:p=0
   · simp[hp,S2_s]
   · rw[S2_q hh hp hq,(S2_E hh hq).mpr hnq]
     have:(0:ℤ)<=(S2_d h p:ℤ) - (0:ℕ):=by omega
     exact_mod_cast this
 · intro hv
   rcases S2_i a with ⟨p,q,hq,rfl⟩
   by_cases hp:p=0
   · refine ⟨0,1,fun hd=>hh.not_isUnit (isUnit_of_dvd_one hd),?_⟩
     simp[hp]
   · rw[S2_q hh hp hq] at hv
     have hle:S2_d h q<=S2_d h p:=by
      have h':(0:ℤ)<=(S2_d h p:ℤ) - (S2_d h q:ℤ):=by exact_mod_cast hv
      omega
     set k:=S2_d h q
     rcases (S2_v hh hp k).mpr hle with ⟨p',hp'⟩
     rcases (S2_v hh hq k).mpr le_rfl with ⟨q',hq'⟩
     have hq'0:q' ≠ 0:=right_ne_zero_of_mul (by rwa [<- hq'])
     have hnq':¬h∣q':=by
      rw[<- S2_E hh hq'0]
      have ho:=congrArg (S2_d h) hq'
      rw[S2_u hh (pow_ne_zero k hh.ne_zero) hq'0,S2_aa hh k hh.ne_zero,
       S2_0 hh] at ho
      omega
     refine ⟨p',q',hnq',?_⟩
     rw[hp',hq',map_mul,map_mul]
     have hhk:S2_a (h^k) ≠ 0:=S2_j.mpr (pow_ne_zero k hh.ne_zero)
     rw[mul_div_mul_left _ _ hhk]
private lemma S2_ab (h p:S2_b K) (hh:Irreducible h) :
 S2_k h (S2_a p):=
 ⟨p,1,fun hd=>hh.not_isUnit (isUnit_of_dvd_one hd),by simp⟩
private lemma S2_1 {h:S2_b K} (hh:Irreducible h)
 {a b:S2_c K} (ha:S2_k h a) (hb:S2_k h b):S2_k h (a+b):=by
 have hp:Prime h:=S2_w hh
 rcases ha with ⟨p1,q1,hq1,rfl⟩
 rcases hb with ⟨p2,q2,hq2,rfl⟩
 have h1:S2_a q1 ≠ 0:=S2_j.mpr (fun h0=>hq1 (by simp[h0]))
 have h2:S2_a q2 ≠ 0:=S2_j.mpr (fun h0=>hq2 (by simp[h0]))
 refine ⟨p1*q2+p2*q1,q1*q2,fun hd=>(hp.dvd_or_dvd hd).elim hq1 hq2,?_⟩
 simp only[map_add,map_mul];field_simp[h1,h2]
private lemma S2_t {h:S2_b K} (hh:Irreducible h)
 {a b:S2_c K} (ha:S2_k h a) (hb:S2_k h b):S2_k h (a*b):=by
 have hp:Prime h:=S2_w hh
 rcases ha with ⟨p1,q1,hq1,rfl⟩
 rcases hb with ⟨p2,q2,hq2,rfl⟩
 refine ⟨p1*p2,q1*q2,fun hd=>(hp.dvd_or_dvd hd).elim hq1 hq2,?_⟩
 simp only[map_mul];ring
private lemma S2_2 {h:S2_b K} (hh:Irreducible h)
 {a b:S2_c K} (ha:S2_k h a) (hb:S2_k h b):S2_k h (a - b):=by
 rcases hb with ⟨p,q,hq,rfl⟩
 have hnb:S2_k h (-(S2_a p / S2_a q)):=⟨-p,q,hq,by simp[neg_div]⟩
 rw[sub_eq_add_neg]
 exact S2_1 hh ha hnb
private lemma S2_ac (h:S2_b K) (hh:Irreducible h) (n:ℕ) :
 S2_k h (n:S2_c K):=by
 have:(n:S2_c K)=S2_a (n:S2_b K):=by simp
 rw[this];exact S2_ab h (n:S2_b K) hh
private lemma S2_o {h:S2_b K} (hh:Irreducible h)
 (r:Fin 2) {a:S2_c K} (ha:S2_k h a) :
 S2_k h (S2_f r a):=by
 have hp:Prime h:=S2_w hh
 rcases ha with ⟨p,q,hq,rfl⟩
 have hq0:q ≠ 0:=fun h0=>hq (by simp[h0])
 rw[S2_r r p q hq0]
 exact ⟨pderiv r p*q - p*pderiv r q,q*q,fun hd=>(hp.dvd_or_dvd hd).elim hq hq,rfl⟩
private lemma S2_G {h:S2_b K} (hh:Irreducible h)
 (a b:S2_c K):S2_g h (a*b)=S2_g h a+S2_g h b:=by
 rcases S2_i a with ⟨p1,q1,hq1,rfl⟩
 rcases S2_i b with ⟨p2,q2,hq2,rfl⟩
 by_cases hp1:p1=0
 · simp[hp1,S2_s]
 by_cases hp2:p2=0
 · simp[hp2,S2_s]
 have hmul:S2_a p1 / S2_a q1*(S2_a p2 / S2_a q2) =
  S2_a (p1*p2) / S2_a (q1*q2):=by simp only[map_mul];ring
 rw[hmul,S2_q hh (mul_ne_zero hp1 hp2) (mul_ne_zero hq1 hq2),
  S2_q hh hp1 hq1,S2_q hh hp2 hq2,
  S2_u hh hp1 hp2,S2_u hh hq1 hq2]
 exact_mod_cast (by omega :
  ((S2_d h p1+S2_d h p2:ℕ):ℤ) - (S2_d h q1+S2_d h q2:ℕ) =
  ((S2_d h p1:ℤ) - S2_d h q1)+((S2_d h p2:ℤ) - S2_d h q2))
private lemma S2_ad {h:S2_b K} (hh:Irreducible h)
 {a:S2_c K} (ha:a ≠ 0) (n:ℕ) :
 S2_g h (a^n)=(n:ℤ)*S2_g h a:=by
 induction n with
 |zero=>
  have h1:S2_g h (1:S2_c K)=0:=by
   have ht:=S2_F hh (one_ne_zero (α:=S2_b K))
   rw[map_one,S2_K hh isUnit_one] at ht
   simpa using ht
  rw[pow_zero,h1];simp
 |succ n ih=>
  rw[pow_succ,S2_G hh,ih]
  cases hv:S2_g h a with
  |top=>
   exact absurd ((S2_M hh a).mp hv) ha
  |coe k=>
   have:((n:ℤ)*k)+k=((n+1:ℕ):ℤ)*k:=by push_cast;ring
   exact_mod_cast this
private lemma S2_aw {h:S2_b K} (hh:Irreducible h)
 (a b:S2_c K):min (S2_g h a) (S2_g h b)<=S2_g h (a+b):=by
 rcases S2_i a with ⟨p1,q1,hq1,rfl⟩
 rcases S2_i b with ⟨p2,q2,hq2,rfl⟩
 by_cases hp1:p1=0
 · simp[hp1,S2_s]
 by_cases hp2:p2=0
 · simp[hp2,S2_s]
 have h1:S2_a q1 ≠ 0:=S2_j.mpr hq1
 have h2:S2_a q2 ≠ 0:=S2_j.mpr hq2
 have hadd:S2_a p1 / S2_a q1+S2_a p2 / S2_a q2 =
  S2_a (p1*q2+p2*q1) / S2_a (q1*q2):=by
  simp only[map_add,map_mul];field_simp[h1,h2]
 by_cases hs:p1*q2+p2*q1=0
 · rw[hadd,hs,map_zero,zero_div,S2_s];exact le_top
 · rw[hadd,S2_q hh hs (mul_ne_zero hq1 hq2),
    S2_q hh hp1 hq1,S2_q hh hp2 hq2]
   have hmin:=S2_av hh (mul_ne_zero hp1 hq2) (mul_ne_zero hp2 hq1) hs
   rw[S2_u hh hp1 hq2,S2_u hh hp2 hq1] at hmin
   rw[S2_u hh hq1 hq2]
   have hz:min ((S2_d h p1:ℤ) - S2_d h q1) ((S2_d h p2:ℤ) - S2_d h q2) <=
    ((S2_d h (p1*q2+p2*q1):ℤ) - (S2_d h q1+S2_d h q2:ℕ)):=by
    omega
   exact_mod_cast hz
private lemma S2_ax {h:S2_b K} (hh:Irreducible h)
 (a b:S2_c K) (ha:(1:WithTop ℤ)<=S2_g h a) (hb:(1:WithTop ℤ)<=S2_g h b) :
 S2_g h a+S2_g h b<=S2_g h (jac (S2_m K) a b)+1:=by
 by_cases ha0:a=0
 · simp[ha0,jac,S2_Q,S2_s]
 by_cases hb0:b=0
 · simp[hb0,jac,S2_Q,S2_s]
 cases hva:S2_g h a with
 |top=>exact (ha0 ((S2_M hh a).mp hva)).elim
 |coe ma=>
 cases hvb:S2_g h b with
 |top=>exact (hb0 ((S2_M hh b).mp hvb)).elim
 |coe mb=>
  rw[hva] at ha;rw[hvb] at hb
  have hma:1<=ma:=by exact_mod_cast ha
  have hmb:1<=mb:=by exact_mod_cast hb
  set p:=ma.toNat;set q:=mb.toNat
  have hp1:1<=p:=by omega
  have hq1:1<=q:=by omega
  have hvh:S2_g h (S2_a h)=1:=by rw[S2_F hh hh.ne_zero,S2_0 hh];rfl
  have hhp:S2_a h ≠ 0:=S2_j.mpr hh.ne_zero
  have mkU:∀ (t:S2_c K) (m:ℤ) (n:ℕ),S2_g h t=m->(n:ℤ)=m ->
   S2_k h (t / (S2_a h)^n):=fun t m n hv hn=>by
   rw[S2_L hh]
   have hm:=S2_G hh ((S2_a h)^n) (t / (S2_a h)^n)
   rw[mul_div_cancel₀ _ (pow_ne_zero n hhp),hv,S2_ad hh hhp n,hvh] at hm
   cases hvu:S2_g h (t / (S2_a h)^n) with
   |top=>exact le_top
   |coe k=>
    rw[hvu] at hm
    have hm':m=(n:ℤ)*1+k:=by exact_mod_cast hm
    have:k=0:=by omega
    simp[this]
  set u:=a / (S2_a h)^p;set w:=b / (S2_a h)^q
  have hu:=mkU a ma p hva (Int.toNat_of_nonneg (by omega))
  have hw:=mkU b mb q hvb (Int.toNat_of_nonneg (by omega))
  have hau:a=(S2_a h)^p*u:=(mul_div_cancel₀ _ (pow_ne_zero p hhp)).symm
  have hbw:b=(S2_a h)^q*w:=(mul_div_cancel₀ _ (pow_ne_zero q hhp)).symm
  set ctx:=S2_m K
  set dh0:=ctx.D 0 (S2_a h);set dh1:=ctx.D 1 (S2_a h)
  set du0:=ctx.D 0 u;set du1:=ctx.D 1 u;set dw0:=ctx.D 0 w;set dw1:=ctx.D 1 w
  set c:=(p:S2_c K)*u*(dh0*dw1 - dh1*dw0) +
   (q:S2_c K)*w*(du0*dh1 - du1*dh0)+S2_a h*(du0*dw1 - du1*dw0)
  have hje:jac ctx a b=(S2_a h)^(p+q - 1)*c:=by
   unfold jac;rw[hau,hbw];simp only[ctx.D_mul,S2_aq]
   rw[show (S2_a h)^p=(S2_a h)^(p - 1)*S2_a h by rw[<- pow_succ,Nat.sub_add_cancel hp1],
    show (S2_a h)^q=(S2_a h)^(q - 1)*S2_a h by rw[<- pow_succ,Nat.sub_add_cancel hq1],
    show (S2_a h)^(p+q - 1)=(S2_a h)^(p - 1)*(S2_a h)^(q - 1)*S2_a h by
     rw[<- pow_add,<- pow_succ];congr 1;omega]
   dsimp[c,dh0,dh1,du0,du1,dw0,dw1];ring
  have hi:=S2_ab h h hh
  have hc:S2_k h c:=
   S2_1 hh (S2_1 hh
    (S2_t hh (S2_t hh (S2_ac h hh p) hu)
     (S2_2 hh (S2_t hh (S2_o hh 0 hi) (S2_o hh 1 hw))
      (S2_t hh (S2_o hh 1 hi) (S2_o hh 0 hw))))
    (S2_t hh (S2_t hh (S2_ac h hh q) hw)
     (S2_2 hh (S2_t hh (S2_o hh 0 hu) (S2_o hh 1 hi))
      (S2_t hh (S2_o hh 1 hu) (S2_o hh 0 hi)))))
    (S2_t hh hi
     (S2_2 hh (S2_t hh (S2_o hh 0 hu) (S2_o hh 1 hw))
      (S2_t hh (S2_o hh 1 hu) (S2_o hh 0 hw))))
  have hvc:(0:WithTop ℤ)<=S2_g h c:=(S2_L hh c).mp hc
  rw[hje,S2_G hh,S2_ad hh hhp (p+q - 1),hvh]
  have hmid:((p+q - 1:ℕ):WithTop ℤ)*1+0<=((p+q - 1:ℕ):WithTop ℤ)*1+S2_g h c:=by gcongr
  have hlhs:(ma:WithTop ℤ)+(mb:WithTop ℤ)=((p+q - 1:ℕ):WithTop ℤ)*1+0+1:=by
   have hp':(p:ℤ)=ma:=Int.toNat_of_nonneg (by omega)
   have hq':(q:ℤ)=mb:=Int.toNat_of_nonneg (by omega)
   rw[<- WithTop.coe_add]
   exact congrArg (fun z:ℤ=>(z:WithTop ℤ)) (by
    have h:ma+mb=((p+q - 1:ℕ):ℤ)+1:=by omega
    simpa[mul_one,add_zero] using h)
  rw[hlhs];simpa[add_comm] using add_le_add_right hmid 1
private abbrev S2_H (h:S2_b K):=
 S2_b K ⧸ Ideal.span ({h}:Set (S2_b K))
private abbrev S2_y (h:S2_b K):=
 FractionRing (S2_H h)
private lemma S2_3 {h:S2_b K} (hh:Irreducible h) :
 (Ideal.span ({h}:Set (S2_b K))).IsPrime:=by
 have hp:Prime h:=S2_w hh
 exact (Ideal.span_singleton_prime hh.ne_zero).mpr hp
private def S2_z {K:Type u} [Field K]
 (p q:Fin 3->S2_b K) (D:ℕ) (P:MvPolynomial (Fin 3) K):S2_b K:=
 ∑ m ∈ P.support,C (coeff m P)*∏ k:Fin 3,p k^(m k)*q k^(D - m k)
private lemma S2_ae {E:Type u} [Field E] [Algebra K E]
 (φ:S2_b K →ₐ[K] E) (p q:Fin 3->S2_b K) (P:MvPolynomial (Fin 3) K)
 (hq:∀ k:Fin 3,φ (q k) ≠ 0) :
 φ (S2_z p q P.totalDegree P) =
  (∏ k:Fin 3,φ (q k)^P.totalDegree)*aeval (fun k=>φ (p k) / φ (q k)) P:=by
 set D:=P.totalDegree
 unfold S2_z
 conv_rhs=>rw[P.as_sum]
 rw[map_sum,map_sum,mul_sum]
 apply sum_congr rfl
 intro m hm
 have hle:∀ k:Fin 3,m k<=D:=fun k=>by
  have hdeg:m.sum (fun _ e=>e)<=D:=S2_x hm
  by_cases h0:m k=0
  · simp[h0]
  · have hk:k ∈ m.support:=Finsupp.mem_support_iff.mpr h0
    exact le_trans (single_le_sum (fun _ _=>Nat.zero_le _) hk) hdeg
 rw[show monomial m (coeff m P)=C (coeff m P)*m.prod (fun k e=>X k^e) by
  rw[monomial_eq]]
 simp only[map_mul,map_prod,map_pow,map_finsuppProd,aeval_X,aeval_C]
 rw[show φ (C (coeff m P))=algebraMap K E (coeff m P) from φ.commutes (coeff m P),
  prod_fintype _ _ (fun _=>by simp),mul_left_comm]
 congr 1
 rw[<- prod_mul_distrib]
 apply prod_congr rfl
 intro k _
 rw[div_pow]
 have hqk:φ (q k) ≠ 0:=hq k
 have hpow:φ (q k)^D=φ (q k)^(m k)*φ (q k)^(D - m k):=by
  rw[<- pow_add,Nat.add_sub_of_le (hle k)]
 rw[hpow]
 field_simp[pow_ne_zero (m k) hqk]
private def S2_ay {K:Type u} [Field K]
 (h:S2_b K) (hh:Irreducible h) :
 haveI:(Ideal.span ({h}:Set (S2_b K))).IsPrime:=S2_3 hh
 ValCtx K (S2_c K) (S2_y h):=by
 haveI hprime:(Ideal.span ({h}:Set (S2_b K))).IsPrime:=S2_3 hh
 have hp:Prime h:=S2_w hh
 let mkQ:S2_b K →ₐ[K] S2_y h:=
  (IsScalarTower.toAlgHom K (S2_H h) (S2_y h)).comp
   (Ideal.Quotient.mkₐ K (Ideal.span ({h}:Set (S2_b K))))
 have mkQ_zero:∀ P:S2_b K,mkQ P=0↔h∣P:=fun P=>by
  have hinj:Function.Injective (algebraMap (S2_H h) (S2_y h)):=
   IsFractionRing.injective (S2_H h) (S2_y h)
  change algebraMap (S2_H h) (S2_y h) (Ideal.Quotient.mk _ P)=0↔h∣P
  rw[<- map_zero (algebraMap (S2_H h) (S2_y h)),hinj.eq_iff,
   Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 refine {
  toDerivCtx:=S2_m K
  isInt:=S2_k h
  v:=S2_g h
  isInt_iff:=S2_L hh
  v_zero:=S2_s
  v_eq_top:=S2_M hh
  v_alg:=fun c hc=>by
   have hC:algebraMap K (S2_c K) c=S2_a (C c):=by
    simp[S2_a,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]
   rw[hC,S2_F hh (by simpa using hc),S2_K hh (S2_U hc)]
   rfl
  v_neg:=fun a=>by
   have:-a=algebraMap K (S2_c K) (-1)*a:=by simp
   rw[this,S2_G hh]
   have hC:algebraMap K (S2_c K) (-1)=S2_a (C (-1)):=by
    simp[S2_a,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]
   rw[hC,S2_F hh (by simp),
    S2_K hh (S2_U (neg_ne_zero.mpr one_ne_zero))]
   simp
  v_mul:=S2_G hh
  v_add_min:=S2_aw hh
  v_D:=fun r a ha=>S2_o hh r ha
  v_jac:=S2_ax hh
  resEval:=fun x hx=>
   let p:Fin 3->S2_b K:=fun k=>(hx k).choose
   let q:Fin 3->S2_b K:=fun k=>(hx k).choose_spec.choose
   aeval (fun k=>mkQ (p k) / mkQ (q k))
  resEval_eq_zero_iff:=fun x hx P=>by
   let p:Fin 3->S2_b K:=fun k=>(hx k).choose
   let q:Fin 3->S2_b K:=fun k=>(hx k).choose_spec.choose
   have hnq:∀ k,¬h∣q k:=fun k=>(hx k).choose_spec.choose_spec.1
   have hxk:∀ k,x k=S2_a (p k) / S2_a (q k):=
    fun k=>(hx k).choose_spec.choose_spec.2
   have hqQ:∀ k,mkQ (q k) ≠ 0:=fun k hz=>hnq k ((mkQ_zero (q k)).mp hz)
   have hqF:∀ k,S2_p (q k) ≠ 0:=fun k hz=>
    hnq k (by have h0:q k=0:=S2_W.mp hz;simp[h0])
   have hQ:¬h∣∏ k:Fin 3,q k^P.totalDegree:=by
    intro hd
    rcases (hp.dvd_finsetProd_iff (fun k=>q k^P.totalDegree)).mp hd with ⟨k,_,hk⟩
    exact hnq k (hp.dvd_of_dvd_pow hk)
   have hprodQ:(∏ k:Fin 3,mkQ (q k)^P.totalDegree) ≠ 0:=by
    have:(∏ k:Fin 3,mkQ (q k)^P.totalDegree) =
     mkQ (∏ k:Fin 3,q k^P.totalDegree):=by simp
    rw[this]
    exact fun hz=>hQ ((mkQ_zero _).mp hz)
   have hprodF_ne:(∏ k:Fin 3,q k^P.totalDegree) ≠ 0:=
    fun hz=>hQ (by simp[hz])
   have hlhs:aeval (fun k=>mkQ (p k) / mkQ (q k)) P=0↔
    h∣S2_z p q P.totalDegree P:=by
    rw[<- mkQ_zero,S2_ae mkQ p q P hqQ]
    exact (mul_eq_zero_iff_left hprodQ).symm
   have hx_eq:x=fun k=>S2_p (p k) / S2_p (q k):=funext hxk
   have hclearF:=S2_ae S2_p p q P hqF
   have hval_prod:S2_g h (∏ k:Fin 3,S2_p (q k)^P.totalDegree)=0:=by
    have:(∏ k:Fin 3,S2_p (q k)^P.totalDegree) =
     S2_a (∏ k:Fin 3,q k^P.totalDegree):=by simp[S2_p,S2_a]
    rw[this,S2_F hh hprodF_ne,(S2_E hh hprodF_ne).mpr hQ]
    rfl
   have hrhs:(1:WithTop ℤ)<=S2_g h (aeval x P)↔
    h∣S2_z p q P.totalDegree P:=by
    rw[hx_eq]
    have hv:S2_g h (S2_p (S2_z p q P.totalDegree P)) =
     S2_g h (aeval (fun k=>S2_p (p k) / S2_p (q k)) P):=by
     rw[hclearF,S2_G hh,hval_prod,zero_add]
    rw[<- hv]
    change (1:WithTop ℤ)<=S2_g h (S2_a (S2_z p q P.totalDegree P))↔_
    by_cases hc:S2_z p q P.totalDegree P=0
    · simp[hc,S2_s]
    · rw[S2_F hh hc,S2_J hh hc]
      exact_mod_cast Iff.rfl
   exact hlhs.trans hrhs.symm }
private lemma S2_az {n:ℕ}
 {q:MvPolynomial (Fin n) K} (hq:q ≠ 0) (hnu:¬IsUnit q) :
 ∃ h:MvPolynomial (Fin n) K,Irreducible h∧h∣q:=by
 have aux:∀ d:ℕ,∀ p:MvPolynomial (Fin n) K,
  p.totalDegree<=d->p ≠ 0->¬IsUnit p ->
  ∃ h:MvPolynomial (Fin n) K,Irreducible h∧h∣p:=by
  intro d
  induction d using Nat.strongRecOn with
  |ind d ih=>
   intro p hpd hp0 hpnu
   by_cases hirr:Irreducible p
   · exact ⟨p,hirr,dvd_rfl⟩
   · have hnot:¬∀ a b,p=a*b->IsUnit a∨IsUnit b:=
      fun hall=>hirr ⟨hpnu,hall⟩
     push Not at hnot
     rcases hnot with ⟨a,b,hab,hanu,hbnu⟩
     have ha0:a ≠ 0:=left_ne_zero_of_mul (by rwa [<- hab])
     have hb0:b ≠ 0:=right_ne_zero_of_mul (by rwa [<- hab])
     have hbd:1<=b.totalDegree:=S2_V hb0 hbnu
     have hdeg:p.totalDegree=a.totalDegree+b.totalDegree:=by
      rw[hab,totalDegree_mul_of_isDomain ha0 hb0]
     rcases ih a.totalDegree (by omega) a le_rfl ha0 hanu with ⟨h,hh,hha⟩
     exact ⟨h,hh,dvd_trans hha ⟨b,hab⟩⟩
 exact aux q.totalDegree q le_rfl hq hnu
private lemma S2_aA (ω:S2_c K)
 (hω:∀ (h:S2_b K),Irreducible h->S2_k h ω) :
 ∃ P:S2_b K,ω=S2_a P:=by
 have aux:∀ (d:ℕ) (p q:S2_b K),q ≠ 0->q.totalDegree<=d ->
  (∀ (h:S2_b K),Irreducible h->S2_k h (S2_a p / S2_a q)) ->
  ∃ P:S2_b K,S2_a p / S2_a q=S2_a P:=by
  intro d
  induction d using Nat.strongRecOn with
  |ind d ih=>
   intro p q hq hqd hreg
   by_cases hu:IsUnit q
   · rcases hu with ⟨u,rfl⟩
     refine ⟨p*↑u⁻¹,?_⟩
     have huF:S2_a (u:S2_b K) ≠ 0:=S2_j.mpr hq
     rw[div_eq_iff huF,<- map_mul,mul_assoc,Units.inv_mul,mul_one]
   · by_cases hp:p=0
     · exact ⟨0,by simp[hp]⟩
     · rcases S2_az hq hu with ⟨h,hhi,hhq⟩
       have hval:(0:WithTop ℤ)<=S2_g h (S2_a p / S2_a q):=
        (S2_L hhi _).mp (hreg h hhi)
       rw[S2_q hhi hp hq] at hval
       have hle:S2_d h q<=S2_d h p:=by
        have:(0:ℤ)<=(S2_d h p:ℤ) - (S2_d h q:ℤ):=by exact_mod_cast hval
        omega
       have hqord:1<=S2_d h q:=(S2_J hhi hq).mp hhq
       have hhp:h∣p:=(S2_J hhi hp).mpr (le_trans hqord hle)
       rcases hhp with ⟨p',rfl⟩
       rcases hhq with ⟨q',rfl⟩
       have hq':q' ≠ 0:=right_ne_zero_of_mul hq
       have heq:S2_a (h*p') / S2_a (h*q')=S2_a p' / S2_a q':=by
        rw[map_mul,map_mul]
        exact mul_div_mul_left _ _ (S2_j.mpr hhi.ne_zero)
       have hhd:1<=h.totalDegree:=S2_V hhi.ne_zero hhi.not_isUnit
       have hdeg:(h*q').totalDegree=h.totalDegree+q'.totalDegree:=
        totalDegree_mul_of_isDomain hhi.ne_zero hq'
       rw[heq] at hreg ⊢
       exact ih q'.totalDegree (by omega) p' q' hq' le_rfl hreg
 rcases S2_i ω with ⟨p,q,hq,rfl⟩
 exact aux q.totalDegree p q hq le_rfl hω
private lemma S2_4 {K L:Type u} [Field K] [CommRing L] [Algebra K L] {n d:ℕ}
 {P:MvPolynomial (Fin n) K} (hP:P.IsHomogeneous d) (c:L) (x:Fin n->L) :
 aeval (c • x) P=c^d*aeval x P:=by
 conv_lhs=>rw[P.as_sum]
 conv_rhs=>rw[P.as_sum]
 rw[map_sum,map_sum,mul_sum]
 apply sum_congr rfl
 intro m hm
 have hdeg:∑ i:Fin n,m i=d:=by
  rw[<- S2_l];exact hP (mem_support_iff.mp hm)
 rw[show monomial m (coeff m P)=C (coeff m P)*m.prod (fun i e=>X i^e) by
  rw[monomial_eq]]
 simp only[map_mul,aeval_C,map_finsuppProd,map_pow,aeval_X,
  Pi.smul_apply,smul_eq_mul,mul_pow]
 rw[prod_fintype _ _ (fun _=>by simp),prod_fintype _ _ (fun _=>by simp),
  prod_mul_distrib]
 have hcp:∏ i:Fin n,c^m i=c^d:=by
  rw[prod_pow_eq_pow_sum,hdeg]
 rw[hcp];ring
private lemma S2_af {n d:ℕ}
 {P:MvPolynomial (Fin n) K} (hP:P.IsHomogeneous d) (c:K) (x:Fin n->K) :
 eval (c • x) P=c^d*eval x P:=by
 simpa using S2_4 hP c x
private lemma S2_ag {n d:ℕ}
 {P:MvPolynomial (Fin n) K} (hP:P.IsHomogeneous d) :
 ∑ i:Fin n,X i*pderiv i P=C (d:K)*P:=by
 have hmono:∀ (m:Fin n →₀ ℕ) (c:K),∑ i:Fin n,m i=d ->
  ∑ i:Fin n,X i*pderiv i (monomial m c)=C (d:K)*monomial m c:=by
  intro m c hm
  have hterm:∀ i:Fin n,
   X i*pderiv i (monomial m c)=C (m i:K)*monomial m c:=by
   intro i
   rw[pderiv_monomial]
   by_cases hi:m i=0
   · simp[hi]
   · ext t
     rw[coeff_C_mul,coeff_monomial,
      show (X i:MvPolynomial (Fin n) K)=monomial (single i 1) 1 from rfl,
      monomial_mul,one_mul,coeff_monomial]
     have hadd:(single i 1:Fin n →₀ ℕ)+(m - single i 1)=m:=by
      ext j
      by_cases hji:j=i
      · subst hji;simp;omega
      · simp[Finsupp.single_eq_of_ne hji]
     rw[hadd]
     by_cases hmt:m=t
     · simp[hmt,mul_comm]
     · simp[hmt]
  simp_rw[hterm,<- sum_mul,<- map_sum]
  have hcast:(∑ i:Fin n,(m i:K))=(d:K):=by
   rw[<- Nat.cast_sum,hm]
  rw[hcast]
 conv_lhs=>rw[P.as_sum]
 conv_rhs=>rw[P.as_sum]
 rw[mul_sum]
 simp_rw[map_sum,mul_sum]
 rw[sum_comm]
 apply sum_congr rfl
 intro m hm
 have hdeg:∑ i:Fin n,m i=d:=by
  rw[<- S2_l];exact hP (mem_support_iff.mp hm)
 exact hmono m (coeff m P) hdeg
private lemma S2_5 {n d:ℕ}
 {P:MvPolynomial (Fin n) K} (hP:P.IsHomogeneous d) (i:Fin n) :
 (pderiv i P).IsHomogeneous (d - 1):=by
 intro m hm
 rw[P.as_sum,map_sum,coeff_sum] at hm
 rcases exists_ne_zero_of_sum_ne_zero hm with ⟨s,hs,hcs⟩
 rw[pderiv_monomial,coeff_monomial] at hcs
 split_ifs at hcs with heq
 · have hdeg:∑ j:Fin n,s j=d:=by
    rw[<- S2_l];exact hP (mem_support_iff.mp hs)
   have hsi:s i ≠ 0:=by intro hz;simp[hz] at hcs
   rw[S2_l,<- heq]
   have hs1:(∑ j:Fin n,((s - single i 1:Fin n →₀ ℕ) j))+1 =
    ∑ j:Fin n,s j:=by
    have:∀ j:Fin n,
     (s - single i 1:Fin n →₀ ℕ) j+(single i 1:Fin n →₀ ℕ) j=s j:=by
     intro j
     by_cases hj:j=i
     · subst hj;simp;omega
     · simp[Finsupp.single_eq_of_ne hj]
    calc (∑ j:Fin n,(s - single i 1:Fin n →₀ ℕ) j)+1
     = (∑ j:Fin n,(s - single i 1:Fin n →₀ ℕ) j) +
      ∑ j:Fin n,(single i 1:Fin n →₀ ℕ) j:=by simp
     _=∑ j:Fin n,
      ((s - single i 1:Fin n →₀ ℕ) j+(single i 1:Fin n →₀ ℕ) j):=by
      rw[<- sum_add_distrib]
     _=∑ j:Fin n,s j:=sum_congr rfl (fun j _=>this j)
   omega
 · exact (hcs rfl).elim
private lemma S2_6 {n m d e:ℕ}
 {P:MvPolynomial (Fin m) K} (hP:P.IsHomogeneous d)
 {f:Fin m->MvPolynomial (Fin n) K} (hf:∀ i,(f i).IsHomogeneous e) :
 (bind₁ f P).IsHomogeneous (d*e):=by
 rw[P.as_sum,map_sum]
 apply IsHomogeneous.sum
 intro s hs
 rw[show monomial s (coeff s P)=C (coeff s P)*s.prod (fun i k=>X i^k) by
  rw[monomial_eq]]
 simp only[map_mul,bind₁_C_right,map_finsuppProd,map_pow,bind₁_X_right]
 have hs_deg:∑ i:Fin m,s i=d:=by
  rw[<- S2_l];exact hP (mem_support_iff.mp hs)
 have hp:∀ t:Finset (Fin m),
  (∏ i ∈ t,f i^s i).IsHomogeneous ((∑ i ∈ t,s i)*e):=by
  intro t
  induction t using Finset.induction_on with
  |empty=>simp[isHomogeneous_one]
  |insert a t ha ih=>
   rw[prod_insert ha,sum_insert ha,add_mul]
   have ha_h:(f a^s a).IsHomogeneous (s a*e):=by
    simpa[mul_comm] using (hf a).pow (s a)
   exact ha_h.mul ih
 have hprod:(s.prod fun i k=>f i^k).IsHomogeneous (d*e):=by
  rw[prod_fintype _ _ (fun _=>by simp)]
  simpa[hs_deg] using hp univ
 simpa using (isHomogeneous_C (Fin n) (coeff s P)).mul hprod
private lemma S2_aB [IsAlgClosed K]
 {F:MvPolynomial (Fin 4) K} (hF4:F.IsHomogeneous 4) (hFi:Irreducible F) :
 ∃ k:Fin 4,pderiv k F ≠ 0:=by
 by_contra hall
 push Not at hall
 by_cases h4:(4:K) ≠ 0
 · have he:=S2_ag hF4
   simp only[hall,mul_zero,sum_const_zero] at he
   have h0:F=0:=by
    have:=congrArg (fun p=>C ((4:K)⁻¹)*p) he.symm
    simpa[<- mul_assoc,<- map_mul,inv_mul_cancel₀ h4] using this
   exact hFi.ne_zero h0
 · push Not at h4
   have h2:(2:K)=0:=by
    have:(2:K)*2=0:=by
     calc (2:K)*2=(4:K):=by norm_num
      _=0:=h4
    exact mul_self_eq_zero.mp this
   have heven:∀ m ∈ F.support,∀ k:Fin 4,2∣m k:=by
    intro m hm k
    by_cases hmk:m k=0
    · simp[hmk]
    · have hpd:=hall k
      set m':Fin 4 →₀ ℕ:=m - single k 1
      have hcoef:coeff m' (pderiv k F)=(m k:K)*coeff m F:=by
       rw[coeff_pderiv]
       have hadd:m'+single k 1=m:=by
        ext j
        by_cases hj:j=k
        · subst hj;simp[m'];omega
        · simp[m',Finsupp.single_eq_of_ne hj]
       have hval:m' k+1=m k:=by simp[m'];omega
       rw[hadd,show ((m' k:K)+1)=(m k:K) by rw[<- Nat.cast_add_one,hval],mul_comm]
      rw[hpd,coeff_zero] at hcoef
      have hm0:(m k:K)=0:=
       (mul_eq_zero.mp hcoef.symm).resolve_right (mem_support_iff.mp hm)
      rcases Nat.mod_two_eq_zero_or_one (m k) with hev|hodd
      · exact Nat.dvd_of_mod_eq_zero hev
      · exfalso
        have hsplit:m k=2*(m k / 2)+1:=by omega
        have h1:(m k:K)=1:=by rw[hsplit];push_cast;rw[h2];simp
        rw[h1] at hm0
        exact one_ne_zero hm0
   have hsqrt:∀ c:K,∃ r:K,r^2=c:=fun c=>
    IsAlgClosed.exists_pow_nat_eq c (by norm_num)
   let halve (m:Fin 4 →₀ ℕ):Fin 4 →₀ ℕ:=m.mapRange (· / 2) (Nat.zero_div 2)
   let Q:MvPolynomial (Fin 4) K:=
    ∑ m ∈ F.support,monomial (halve m) (hsqrt (coeff m F)).choose
   have hsq_sum:∀ (s:Finset (Fin 4 →₀ ℕ)) (g:(Fin 4 →₀ ℕ)->MvPolynomial (Fin 4) K),
    (∑ i ∈ s,g i)^2=∑ i ∈ s,g i^2:=by
    intro s g
    induction s using Finset.induction_on with
    |empty=>simp
    |insert a s ha ih=>
     rw[sum_insert ha,add_sq,ih,sum_insert ha]
     have h2p:(2:MvPolynomial (Fin 4) K)=0:=by
      rw[<- map_ofNat C 2,h2,map_zero]
     rw[h2p,zero_mul,zero_mul,add_zero]
   have hF_eq:F=Q*Q:=by
    rw[<- sq]
    change F=(∑ m ∈ F.support,monomial (halve m) (hsqrt (coeff m F)).choose)^2
    rw[hsq_sum]
    conv_lhs=>rw[F.as_sum]
    apply sum_congr rfl
    intro m hm
    rw[sq,monomial_mul,<- sq,(hsqrt (coeff m F)).choose_spec]
    refine congrArg (fun d=>monomial d (coeff m F)) ?_
    ext k
    have hk:=heven m hm k
    change m k=halve m k+halve m k
    change m k=m k / 2+m k / 2
    omega
   have hQ_hom:Q.IsHomogeneous 2:=by
    apply IsHomogeneous.sum
    intro m hm
    apply isHomogeneous_monomial
    rw[S2_ap]
    have hdeg:∑ k:Fin 4,m k=4:=by
     rw[<- S2_l];exact hF4 (mem_support_iff.mp hm)
    have:∀ k:Fin 4,2*(halve m k)=m k:=fun k=>by
     have hk:=heven m hm k
     simp only[halve,Finsupp.mapRange_apply];omega
    have h2sum:2*∑ k:Fin 4,halve m k=4:=by
     rw[mul_sum];simpa[this] using hdeg
    omega
   have hQ_nu:¬IsUnit Q:=by
    intro hu
    have hQ0:Q.totalDegree=0:=S2_at hu
    have hF0:F.totalDegree=0:=by
     rw[hF_eq,totalDegree_mul_of_isDomain
      (fun h=>hFi.ne_zero (by simp[hF_eq,h]))
      (fun h=>hFi.ne_zero (by simp[hF_eq,h])),hQ0]
    rcases support_nonempty.mpr hFi.ne_zero with ⟨m,hm⟩
    have hmd:m.sum (fun _ e=>e)=4:=by
     rw[sum_fintype _ _ (fun _=>rfl),<- S2_l]
     exact hF4 (mem_support_iff.mp hm)
    have:4<=F.totalDegree:=le_trans (le_of_eq hmd.symm) (S2_x hm)
    omega
   rcases hFi.isUnit_or_isUnit hF_eq with hu|hu <;> exact hQ_nu hu
private lemma S2_A {n:ℕ} (a:Fin n) :
 Prime (X a:MvPolynomial (Fin n) K):=by
 let φ:MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K:=
  bind₁ (Function.update X a 0)
 have hdvd_iff:∀ P:MvPolynomial (Fin n) K,X a∣P↔φ P=0:=by
  intro P
  have hcoeff:∀ m:Fin n →₀ ℕ,coeff m (φ P)=if m a=0 then coeff m P else 0:=by
   intro m
   rw[P.as_sum,map_sum,coeff_sum,coeff_sum]
   have hterm:∀ s ∈ P.support,
    coeff m (φ (monomial s (coeff s P))) =
     if m a=0 then coeff m (monomial s (coeff s P)) else 0:=by
    intro s _
    have hstep:φ (monomial s (coeff s P)) =
     C (coeff s P)*s.prod (fun i k=>
      (Function.update (X:Fin n->MvPolynomial (Fin n) K) a 0 i)^k):=by
     rw[show monomial s (coeff s P)=C (coeff s P)*s.prod (fun i k=>X i^k) by
      rw[monomial_eq]]
     simp only[φ,map_mul,bind₁_C_right,map_finsuppProd,map_pow,bind₁_X_right]
    rw[hstep]
    by_cases hs:s a=0
    · have heq:s.prod (fun i k=>
       (Function.update (X:Fin n->MvPolynomial (Fin n) K) a 0 i)^k) =
       s.prod (fun i k=>X i^k):=by
       apply prod_congr rfl
       intro i hi
       have hia:i ≠ a:=fun h=>by subst h;exact (Finsupp.mem_support_iff.mp hi) hs
       simp[Function.update_of_ne hia]
      rw[heq,<- monomial_eq,coeff_monomial]
      by_cases hm:s=m
      · subst hm;simp[hs]
      · simp[hm]
    · have hzero:s.prod (fun i k=>
       (Function.update (X:Fin n->MvPolynomial (Fin n) K) a 0 i)^k)=0:=by
       apply prod_eq_zero (Finsupp.mem_support_iff.mpr hs)
       simp[zero_pow hs]
      rw[hzero,mul_zero,coeff_zero]
      split_ifs with hma
      · rw[coeff_monomial];split_ifs with hsm
        · subst hsm;exact (hs hma).elim
        · rfl
      · rfl
   rw[sum_congr rfl hterm]
   split_ifs <;> simp
  constructor
  · rintro ⟨Q,rfl⟩
    simp[φ,map_mul]
  · intro hz
    have hmem:∀ m ∈ P.support,1<=m a:=by
     intro m hm
     have hc:=hcoeff m
     rw[hz,coeff_zero] at hc
     by_contra hlt
     have h0:m a=0:=by omega
     simp[h0] at hc
     exact (mem_support_iff.mp hm) hc.symm
    refine ⟨∑ m ∈ P.support,monomial (m - single a 1:Fin n →₀ ℕ) (coeff m P),?_⟩
    rw[mul_sum]
    conv_lhs=>rw[P.as_sum]
    apply sum_congr rfl
    intro m hm
    rw[show (X a:MvPolynomial (Fin n) K)=monomial (single a 1:Fin n →₀ ℕ) 1 from rfl,
     monomial_mul,one_mul]
    refine congrArg (fun d=>monomial d (coeff m P)) ?_
    ext j
    change m j=(single a 1:Fin n →₀ ℕ) j+(m - single a 1:Fin n →₀ ℕ) j
    by_cases hj:j=a
    · subst hj;have:=hmem m hm;simp;omega
    · simp[Finsupp.single_eq_of_ne hj]
 refine ⟨?_,?_,?_⟩
 · intro hz
   have:=congrArg (eval (fun _=>(1:K))) hz
   simp at this
 · intro hu
   have h0:=(hdvd_iff 1).mp hu.dvd
   have:(1:MvPolynomial (Fin n) K)=0:=by simp[φ] at h0
   exact one_ne_zero this
 · intro p q h
   rw[hdvd_iff,map_mul] at h
   exact (mul_eq_zero.mp h).imp (hdvd_iff p).mpr (hdvd_iff q).mpr
private lemma S2_aC {n:ℕ} (a:Fin n) :
 Irreducible (X a:MvPolynomial (Fin n) K):=
 (S2_A a).irreducible
private lemma S2_aD {n:ℕ} {a b:Fin n} (hab:a ≠ b) :
 ¬(X a:MvPolynomial (Fin n) K)∣X b:=by
 rintro ⟨Q,hQ⟩
 have h:=congrArg (eval (Pi.single b (1:K))) hQ
 simp[Pi.single_eq_of_ne hab] at h
private lemma S2_N {n:ℕ} (a:Fin n) (k:ℕ) :
 (X a:MvPolynomial (Fin n) K)^k=monomial (single a k) 1:=by
 induction k with
 |zero=>simp[monomial_zero']
 |succ k ih=>
  rw[pow_succ,ih,show (X a:MvPolynomial (Fin n) K)=monomial (single a 1) 1 from rfl,
   monomial_mul,one_mul,<- Finsupp.single_add]
private lemma S2_ah {d:ℕ}
 {P:MvPolynomial (Fin 3) K} (hP:P.IsHomogeneous d) (hP0:P ≠ 0) :
 bind₁ (![X 0,X 1,(1:S2_b K)]:Fin 3->S2_b K) P ≠ 0:=by
 let ψ:Fin 3->S2_b K:=![X 0,X 1,1]
 rcases support_nonempty.mpr hP0 with ⟨m0,hm0⟩
 let proj (m:Fin 3 →₀ ℕ):Fin 2 →₀ ℕ:=
  single 0 (m 0)+single 1 (m 1)
 have hinj:∀ m ∈ P.support,proj m=proj m0->m=m0:=by
  intro m hm hp
  have h0:m 0=m0 0:=by
   have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) hp
   simpa[proj] using this
  have h1:m 1=m0 1:=by
   have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) hp
   simpa[proj] using this
  have dm:m 0+m 1+m 2=d:=by
   have:=hP (mem_support_iff.mp hm)
   rw[S2_l,Fin.sum_univ_three] at this
   exact this
  have dm0:m0 0+m0 1+m0 2=d:=by
   have:=hP (mem_support_iff.mp hm0)
   rw[S2_l,Fin.sum_univ_three] at this
   exact this
  ext i;fin_cases i
  · exact h0
  · exact h1
  · change m 2=m0 2;omega
 have hterm:∀ m:Fin 3 →₀ ℕ,
  bind₁ ψ (monomial m (coeff m P))=monomial (proj m) (coeff m P):=by
  intro m
  rw[show monomial m (coeff m P)=C (coeff m P)*m.prod (fun i k=>X i^k) by
   rw[monomial_eq]]
  simp only[map_mul,bind₁_C_right,map_finsuppProd,map_pow,bind₁_X_right]
  rw[prod_fintype _ _ (fun _=>by simp),Fin.prod_univ_three]
  change C (coeff m P)*((X 0:S2_b K)^m 0*(X 1:S2_b K)^m 1*1^m 2)=_
  rw[one_pow,mul_one,S2_N 0,S2_N 1,
   monomial_mul,one_mul,C_mul_monomial,mul_one]
 intro hz
 have hc:coeff (proj m0) (bind₁ ψ P)=coeff m0 P:=by
  conv_lhs=>rw[P.as_sum]
  rw[map_sum,coeff_sum]
  rw[sum_eq_single m0]
  · rw[hterm m0,coeff_monomial,if_pos rfl]
  · intro m hm hne
    rw[hterm m,coeff_monomial,if_neg (fun hp=>hne (hinj m hm hp))]
  · intro h;exact (h hm0).elim
 rw[hz,coeff_zero] at hc
 exact (mem_support_iff.mp hm0) hc.symm
private lemma S2_aE {n d:ℕ}
 {P Φ:MvPolynomial (Fin n) K} (a:Fin n)
 (hP:P.IsHomogeneous d) (heq:P=Φ*X a) :
 Φ.IsHomogeneous (d - 1):=by
 intro m hm
 set sa:Fin n →₀ ℕ:=single a 1
 have hmc:coeff (m+sa) P=coeff m Φ:=by
  conv_lhs=>rw[heq,Φ.as_sum]
  rw[sum_mul,coeff_sum]
  rw[sum_eq_single m]
  · rw[show (X a:MvPolynomial (Fin n) K)=monomial sa 1 from rfl,
     monomial_mul,mul_one,coeff_monomial,if_pos rfl]
  · intro s _ hne
    rw[show (X a:MvPolynomial (Fin n) K)=monomial sa 1 from rfl,
     monomial_mul,mul_one,coeff_monomial,if_neg]
    intro hadd
    exact hne (add_right_cancel hadd)
  · intro h;exact (h (mem_support_iff.mpr hm)).elim
 have hpne:coeff (m+sa) P ≠ 0:=by rwa [hmc]
 have hdeg:∑ i:Fin n,(m+sa) i=d:=by
  rw[<- S2_l];exact hP hpne
 rw[S2_l]
 have hsplit:∑ i:Fin n,(m+sa) i=(∑ i:Fin n,m i)+∑ i:Fin n,sa i:=by
  rw[<- sum_add_distrib];rfl
 have h1:∑ i:Fin n,sa i=1:=by simp[sa]
 omega
private lemma S2_ai [Infinite K] {n:ℕ}
 {P:MvPolynomial (Fin n) K} (h:∀ x:Fin n->K,eval x P=0):P=0:=
 MvPolynomial.funext fun x=>by simpa using h x
private lemma S2_I (Y:Fin 4->S2_c K) (j:Fin 4)
 {d:ℕ} (P:MvPolynomial (Fin 4) K) (hP:P.IsHomogeneous d) (hYj:Y j ≠ 0) :
 aeval Y P=(Y j)^d*aeval (fun i=>Y (j.succAbove i) / Y j) (chart P j):=by
 set xj:Fin 3->S2_c K:=fun i=>Y (j.succAbove i) / Y j
 have hy:Y=Y j • Fin.insertNth j 1 xj:=funext fun l=>by
  refine Fin.succAboveCases j ?_ ?_ l <;> simp[xj,mul_div_cancel₀ _ hYj]
 conv_lhs=>rw[hy]
 rw[S2_4 hP];congr 1;unfold chart;rw[aeval_bind₁]
 exact congrArg (fun g=>aeval g P) (funext fun l=>by refine Fin.succAboveCases j ?_ ?_ l <;> simp)
private lemma S2_aF [IsAlgClosed K]
 {F:MvPolynomial (Fin 4) K} (hF4:F.IsHomogeneous 4) (hFi:Irreducible F) (hrat:rationalQuartic F) :
 ∃ Y:Fin 4->S2_c K,aeval Y F=0∧(∃ k,aeval Y (pderiv k F) ≠ 0)∧
  (∀ j,Y j ≠ 0->∃ k,jPair (S2_m K) (fun i=>Y (j.succAbove i) / Y j) k ≠ 0)∧
  (∀ j,Y j ≠ 0->∃ i,pd (chart F j) (fun t=>Y (j.succAbove t) / Y j) i ≠ 0)∧
  (∃ j,Y j ≠ 0):=by
 rcases hrat with ⟨f,g,⟨df,hdf,hf⟩,⟨dg,hdg,hg⟩,hFe,hfg,hgf⟩
 rcases S2_aB hF4 hFi with ⟨k0,hk0⟩
 have hfF:bind₁ f F=0:=S2_ai fun x=>by rw[S2_C];exact hFe x
 have hfp:bind₁ f (pderiv k0 F) ≠ 0:=by
  intro hz;rcases hgf.1 with ⟨y0,⟨_,hy0F⟩,hfg0⟩
  obtain ⟨r0,hr0⟩:∃ r0,applyForms f (applyForms g y0) r0 ≠ 0:=by
   by_contra h;push Not at h;exact hfg0 (funext h)
  set Ψ:=bind₁ g (f r0)
  have hΨy:eval y0 Ψ ≠ 0:=by dsimp[Ψ];rw[S2_C];exact hr0
  have hpdh:(pderiv k0 F).IsHomogeneous 3:=by simpa using S2_5 hF4 k0
  have hv:Ψ*pderiv k0 F ∈ vanishingIdeal K (zeroLocus K (Ideal.span ({F}:Set _))):=by
   intro y hy
   have hyF:eval y F=0:=by simpa using hy F (Ideal.subset_span (Set.mem_singleton F))
   rw[map_mul]
   by_cases hy0:y=0
   · subst hy0
     have hΨ0:eval (0:Fin 4->K) Ψ=0:=by
      have:=S2_af (S2_6 (hf r0) hg) 0 (fun _=>1)
      simpa[zero_pow (Nat.mul_ne_zero hdf.ne' hdg.ne')] using this
     change eval (0:Fin 4->K) Ψ*eval (0:Fin 4->K) (pderiv k0 F)=0;rw[hΨ0,zero_mul]
   · rcases hgf.2 y ⟨hy0,hyF⟩ with ⟨c,hc⟩
     by_cases hc0:c=0
     · have:eval y Ψ=0:=by dsimp[Ψ];rw[S2_C];simpa[applyForms,hc0] using congrFun hc r0
       simp[this]
     · have he:=congrArg (eval (applyForms g y)) hz;rw[S2_C,map_zero] at he
       have:eval (c • y) (pderiv k0 F)=0:=by simpa[<- hc] using he
       rw[S2_af hpdh] at this
       simp[(mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hc0)]
  rw[vanishingIdeal_zeroLocus_eq_radical] at hv
  have hFp:(Ideal.span ({F}:Set (MvPolynomial (Fin 4) K))).IsPrime:=
   (Ideal.span_singleton_prime hFi.ne_zero).mpr (S2_w hFi)
  rw[hFp.radical,Ideal.mem_span_singleton] at hv
  rcases (S2_w hFi).dvd_or_dvd hv with ⟨Q,hQ⟩|⟨Q,hQ⟩
  · have:=congrArg (eval y0) hQ;rw[eval_mul,hy0F,zero_mul] at this;exact hΨy this
  · have hQ0:Q ≠ 0:=fun hzQ=>hk0 (by simp[hQ,hzQ])
    have hdF:F.totalDegree=4:=by
     rcases support_nonempty.mpr hFi.ne_zero with ⟨m,hm⟩
     have hm4:m.sum (fun _ e=>e)=4:=by rw[sum_fintype _ _ (fun _=>rfl),<- S2_l];exact hF4 (mem_support_iff.mp hm)
     exact le_antisymm (Finset.sup_le fun s hs=>by rw[sum_fintype _ _ (fun _=>rfl),<- S2_l];exact (hF4 (mem_support_iff.mp hs)).le) (le_trans (le_of_eq hm4.symm) (S2_x hm))
    have hdP:(pderiv k0 F).totalDegree<=3:=Finset.sup_le fun s hs=>by rw[sum_fintype _ _ (fun _=>rfl),<- S2_l];exact (hpdh (mem_support_iff.mp hs)).le
    have ha:=totalDegree_mul_of_isDomain hFi.ne_zero hQ0;rw[<- hQ,hdF] at ha;omega
 have hcr:∀ a b:Fin 3,bind₁ f (g a)*X b=bind₁ f (g b)*X a:=fun a b=>
  sub_eq_zero.mp (S2_ai fun x=>by
   simp only[eval_sub,eval_mul,S2_C,eval_X]
   by_cases hx:x=0
   · simp[hx]
   rcases hfg.2 x hx with ⟨c,hc⟩
   have ha:=congrFun hc a;have hb:=congrFun hc b
   simp only[applyForms,Pi.smul_apply,smul_eq_mul] at ha hb;rw[ha,hb];ring)
 have hdvd:∀ a:Fin 3,(X a:MvPolynomial (Fin 3) K)∣bind₁ f (g a):=fun a=>by
  obtain ⟨b,hab⟩:∃ b:Fin 3,a ≠ b:=by fin_cases a <;> first|exact ⟨1,by decide⟩|exact ⟨0,by decide⟩
  exact ((S2_A a).dvd_or_dvd ⟨bind₁ f (g b),by rw[hcr a b,mul_comm]⟩).resolve_right (S2_aD hab)
 let ΦO (a:Fin 3):=(hdvd a).choose
 have hΦO:∀ a,bind₁ f (g a)=X a*ΦO a:=fun a=>(hdvd a).choose_spec
 have hΦe:∀ a b,ΦO a=ΦO b:=fun a b=>
  mul_left_cancel₀ (mul_ne_zero (S2_A a).ne_zero (S2_A b).ne_zero)
   (by have:=hcr a b;rw[hΦO a,hΦO b] at this;linear_combination this)
 set Φ:=ΦO 2
 have hfgΦ:∀ a,bind₁ f (g a)=Φ*X a:=fun a=>by rw[hΦO a,hΦe a 2,mul_comm]
 have hΦ0:Φ ≠ 0:=fun hz=>by
  rcases hfg.1 with ⟨x0,_,hg0⟩;apply hg0;funext a
  have:=congrArg (eval x0) (hfgΦ a);rwa [S2_C,hz,zero_mul,map_zero] at this
 have hΦh:=S2_aE 2 (S2_6 (hg 2) hf) (hfgΦ 2)
 let ψ:Fin 3->S2_b K:=![X 0,X 1,1]
 let Y:Fin 4->S2_c K:=fun l=>S2_a (bind₁ ψ (f l))
 have haY:∀ P:MvPolynomial (Fin 4) K,aeval Y P=S2_a (bind₁ ψ (bind₁ f P)):=fun P=>by
  change aeval Y P=S2_p (bind₁ ψ (bind₁ f P))
  induction P using induction_on with
  |C c=>simp[S2_p,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]
  |add p q hp hq=>simp[hp,hq]
  |mul_X p l ih=>rw[map_mul,aeval_X,ih,map_mul,map_mul];simp only[bind₁_X_right,map_mul];rfl
 have hYF:aeval Y F=0:=by rw[haY,hfF,map_zero,map_zero]
 have hYp:aeval Y (pderiv k0 F) ≠ 0:=by
  rw[haY];exact S2_j.mpr (S2_ah (S2_6 (by simpa using S2_5 hF4 k0) hf) hfp)
 have hYΦ:S2_a (bind₁ ψ Φ) ≠ 0:=S2_j.mpr (S2_ah hΦh hΦ0)
 have hYg:∀ a,aeval Y (g a)=S2_a (bind₁ ψ Φ)*S2_a (ψ a):=fun a=>by rw[haY,hfgΦ a,map_mul,map_mul,bind₁_X_right]
 have hYg2:aeval Y (g 2) ≠ 0:=by rw[hYg 2];simpa[ψ] using hYΦ
 have hYne:∃ j,Y j ≠ 0:=by
  by_contra h;push Not at h
  have:=S2_4 (hg 2) (0:S2_c K) (fun _=>1)
  rw[zero_smul,zero_pow hdg.ne',zero_mul] at this
  exact hYg2 (by rwa [funext h])
 have hjn:∀ j,Y j ≠ 0->∃ k,jPair (S2_m K) (fun i=>Y (j.succAbove i) / Y j) k ≠ 0:=fun j hYj=>by
  set xj:Fin 3->S2_c K:=fun i=>Y (j.succAbove i) / Y j
  set ctx:=S2_m K
  set A:Fin 3->S2_c K:=fun a=>aeval xj (chart (g a) j)
  have hA2:A 2 ≠ 0:=fun hz=>hYg2 (by have h:=S2_I Y j (g 2) (hg 2) hYj;change aeval Y (g 2)=_*A 2 at h;rwa [hz,mul_zero] at h)
  have hdv:∀ a,A a / A 2=S2_a (ψ a):=fun a=>by
   have ha:=S2_I Y j (g a) (hg a) hYj;have h2:=S2_I Y j (g 2) (hg 2) hYj
   have hq:A a / A 2=aeval Y (g a) / aeval Y (g 2):=by
    change aeval xj (chart (g a) j) / aeval xj (chart (g 2) j)=_
    rw[ha,h2,mul_div_mul_left _ _ (pow_ne_zero dg hYj)]
   rw[hq,hYg a,hYg 2,show S2_a (ψ 2)=1 by simp[ψ],mul_one,mul_div_cancel_left₀ _ hYΦ]
  have hj1:jac ctx (A 0 / A 2) (A 1 / A 2)=1:=by
   rw[show A 0 / A 2=S2_a (X 0) by simpa[ψ] using hdv 0,show A 1 / A 2=S2_a (X 1) by simpa[ψ] using hdv 1]
   change S2_f 0 _*S2_f 1 _ - S2_f 1 _*S2_f 0 _=1
   simp only[S2_Y,pderiv_X];simp
  let cF (a i:Fin 3):=(pd (chart (g a) j) xj i*A 2 - A a*pd (chart (g 2) j) xj i) / A 2^2
  have hDd:∀ a r,ctx.D r (A a / A 2)=∑ i,cF a i*ctx.D r (xj i):=fun a r=>by
   rw[S2_D ctx r (A a) (A 2) hA2,S2_R ctx r xj (chart (g a) j),S2_R ctx r xj (chart (g 2) j),
    sum_mul,mul_sum,<- sum_sub_distrib,Finset.sum_div]
   exact sum_congr rfl fun i _=>by dsimp[cF,pd];ring
  by_contra hall;push Not at hall
  have hzz:∀ i t:Fin 3,jac ctx (xj i) (xj t)=0:=fun i t=>by
   fin_cases i <;> fin_cases t
   · exact S2_S ctx _
   · exact hall 2
   · rw[S2_T];simpa[jPair] using congrArg Neg.neg (hall 1)
   · rw[S2_T];simpa[jPair] using congrArg Neg.neg (hall 2)
   · exact S2_S ctx _
   · exact hall 0
   · exact hall 1
   · rw[S2_T];simpa[jPair] using congrArg Neg.neg (hall 0)
   · exact S2_S ctx _
  have hs:=S2_ar ctx xj (cF 0) (cF 1) (A 0 / A 2) (A 1 / A 2) (hDd 0) (hDd 1)
  simp only[hzz,mul_zero,sum_const_zero] at hs;rw[hj1] at hs;exact one_ne_zero hs
 have hpn:∀ j,Y j ≠ 0->∃ i,pd (chart F j) (fun t=>Y (j.succAbove t) / Y j) i ≠ 0:=fun j hYj=>by
  have hpc:∀ (i:Fin 3) (P:MvPolynomial (Fin 4) K),pderiv i (chart P j)=chart (pderiv (j.succAbove i) P) j:=fun i P=>by
   unfold chart
   induction P using induction_on with
   |C c=>simp
   |add p q hp hq=>simp[hp,hq]
   |mul_X p l ih=>
    simp only[map_mul,pderiv_mul,ih,map_add,bind₁_X_right];congr 1
    refine Fin.succAboveCases j ?_ ?_ l
    · simp[pderiv_X]
    · intro t;simp only[Fin.insertNth_apply_succAbove,pderiv_X]
      by_cases ht:t=i
      · subst ht;simp
      simp[Pi.single_eq_of_ne ht,Pi.single_eq_of_ne (fun he=>ht (Fin.succAbove_right_injective he))]
  by_contra hall;push Not at hall
  have hs0:∀ i:Fin 3,aeval Y (pderiv (j.succAbove i) F)=0:=fun i=>by
   have h:=S2_I Y j (pderiv (j.succAbove i) F) (by simpa using S2_5 hF4 (j.succAbove i)) hYj
   rw[<- hpc i F,show aeval (fun t=>Y (j.succAbove t) / Y j) (pderiv i (chart F j))=0 from hall i,mul_zero] at h;exact h
  have he:=congrArg (aeval Y) (S2_ag hF4)
  simp only[map_sum,map_mul,aeval_X,aeval_C,hYF,mul_zero] at he
  rw[Fin.sum_univ_succAbove _ j] at he
  simp only[hs0,mul_zero,sum_const_zero,add_zero] at he
  exact hYp (Fin.succAboveCases j ((mul_eq_zero.mp he).resolve_left hYj) hs0 k0)
 exact ⟨Y,hYF,⟨k0,hYp⟩,hjn,hpn,hYne⟩
private def S2_B (P:S2_b K):S2_b K:=
 ∑ m ∈ P.support,C (coeff m P)*X 0^(P.totalDegree - (m 0+m 1))*X 1^(m 1)
private def S2_h:S2_b K →+* S2_c K:=
 eval₂Hom (algebraMap K (S2_c K))
  ![(S2_a (X 0))⁻¹,S2_a (X 1) / S2_a (X 0)]
private lemma S2_aj (P:S2_b K) :
 S2_h P=S2_a (S2_B P) / S2_a (X 0^P.totalDegree):=by
 set D:=P.totalDegree
 have hX0:S2_a (X 0:S2_b K) ≠ 0:=S2_j.mpr (S2_A 0).ne_zero
 unfold S2_h S2_B
 have hlhs:eval₂Hom (algebraMap K (S2_c K))
  ![(S2_a (X 0))⁻¹,S2_a (X 1) / S2_a (X 0)] P =
  ∑ m ∈ P.support,eval₂Hom (algebraMap K (S2_c K))
   ![(S2_a (X 0))⁻¹,S2_a (X 1) / S2_a (X 0)] (monomial m (coeff m P)):=by
  conv_lhs=>rw[P.as_sum]
  rw[map_sum]
 rw[hlhs,map_sum,Finset.sum_div]
 apply sum_congr rfl
 intro m hm
 have hle:m 0+m 1<=D:=by
  have hdeg:=S2_x hm
  rw[sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at hdeg
  exact hdeg
 rw[show monomial m (coeff m P)=C (coeff m P)*m.prod (fun i e=>X i^e) by
  rw[monomial_eq]]
 simp only[map_mul,eval₂Hom_C,map_finsuppProd,map_pow,eval₂Hom_X']
 rw[prod_fintype _ _ (fun _=>by simp),Fin.prod_univ_two]
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one,
  show ∀ c:K,algebraMap K (S2_c K) c=S2_a (C c) by
   intro c;simp[S2_a,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]]
 have hsplit:(S2_a (X 0:S2_b K))^D =
  (S2_a (X 0:S2_b K))^(D - (m 0+m 1)) *
  (S2_a (X 0:S2_b K))^(m 0) *
  (S2_a (X 0:S2_b K))^(m 1):=by
  rw[<- pow_add,<- pow_add];congr 1;omega
 rw[show P.totalDegree=D from rfl,hsplit]
 set x0:S2_c K:=S2_a (X 0:S2_b K)
 set x1:S2_c K:=S2_a (X 1:S2_b K)
 set c:S2_c K:=S2_a (C (coeff m P))
 rw[inv_pow,div_pow]
 field_simp[pow_ne_zero (m 0) hX0,pow_ne_zero (m 1) hX0,
  pow_ne_zero (D - (m 0+m 1)) hX0]
private lemma S2_ak (P:S2_b K)
 {m0:Fin 2 →₀ ℕ} (hm0:m0 ∈ P.support) :
 coeff (single 0 (P.totalDegree - (m0 0+m0 1))+single 1 (m0 1))
  (S2_B P)=coeff m0 P:=by
 set D:=P.totalDegree
 let target (m:Fin 2 →₀ ℕ):Fin 2 →₀ ℕ:=
  single 0 (D - (m 0+m 1))+single 1 (m 1)
 have hmono:∀ m:Fin 2 →₀ ℕ,
  C (coeff m P)*(X 0:S2_b K)^(D - (m 0+m 1))*X 1^(m 1) =
   monomial (target m) (coeff m P):=by
  intro m
  rw[mul_assoc,S2_N 0,S2_N 1,
   monomial_mul,one_mul,C_mul_monomial,mul_one]
 change coeff (target m0) (S2_B P)=coeff m0 P
 unfold S2_B
 rw[coeff_sum,sum_eq_single m0]
 · rw[hmono,coeff_monomial,if_pos rfl]
 · intro m hm hne
   rw[hmono,coeff_monomial,if_neg]
   intro heq
   apply hne
   have h1:m 1=m0 1:=by
    have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) heq
    simpa[target] using this
   have h0sub:D - (m 0+m 1)=D - (m0 0+m0 1):=by
    have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) heq
    simpa[target] using this
   have hlem:m 0+m 1<=D:=by
    have hdeg:=S2_x hm
    rw[sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at hdeg
    exact hdeg
   have hlem0:m0 0+m0 1<=D:=by
    have hdeg:=S2_x hm0
    rw[sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at hdeg
    exact hdeg
   ext i;fin_cases i
   · change m 0=m0 0;omega
   · exact h1
 · intro h;exact (h hm0).elim
private lemma S2_O {P:S2_b K} (hP:P ≠ 0) :
 S2_h P ≠ 0:=by
 rcases support_nonempty.mpr hP with ⟨m0,hm0⟩
 have hnum_ne:S2_B P ≠ 0:=by
  intro hz
  have h:=S2_ak P hm0
  rw[hz,coeff_zero] at h
  exact (mem_support_iff.mp hm0) h.symm
 rw[S2_aj]
 exact div_ne_zero (S2_j.mpr hnum_ne)
  (S2_j.mpr (pow_ne_zero _ (S2_A 0).ne_zero))
private def S2_e :
 S2_c K →+* S2_c K:=
 IsLocalization.lift (M:=nonZeroDivisors (S2_b K)) (g:=S2_h)
  (fun y=>(S2_O (nonZeroDivisors.ne_zero y.2)).isUnit)
private lemma S2_n (P:S2_b K) :
 S2_e (S2_a P)=S2_h P:=
 IsLocalization.lift_eq _ P
private lemma S2_aG (c:K) :
 S2_e (algebraMap K (S2_c K) c)=algebraMap K (S2_c K) c:=by
 have hC:algebraMap K (S2_c K) c=S2_a (C c):=by
  simp[S2_a,IsScalarTower.algebraMap_apply K (S2_b K) (S2_c K)]
 rw[hC,S2_n]
 exact eval₂Hom_C _ _ c
private lemma S2_aH {a:S2_c K} :
 S2_e a=0↔a=0:=by
 constructor
 · intro hz
   rcases S2_i a with ⟨p,q,hq,rfl⟩
   rw[map_div₀,S2_n,S2_n] at hz
   have hsp:S2_h p=0:=
    (div_eq_zero_iff.mp hz).resolve_right (S2_O hq)
   have hp:p=0:=by
    by_contra hne
    exact S2_O hne hsp
   simp[hp]
 · rintro rfl;exact map_zero _
private lemma S2_al {a:S2_c K} :
 S2_e a ≠ 0↔a ≠ 0:=
 not_congr S2_aH
private lemma S2_am (P:S2_b K) :
 let u0:S2_c K:=(S2_a (X 0))⁻¹
 let u1:S2_c K:=S2_a (X 1) / S2_a (X 0)
 S2_f 0 (S2_h P)=-u0^2*S2_h (pderiv 0 P) - u1*u0*S2_h (pderiv 1 P)∧
 S2_f 1 (S2_h P)=u0*S2_h (pderiv 1 P):=by
 set u0:S2_c K:=(S2_a (X 0))⁻¹
 set u1:S2_c K:=S2_a (X 1) / S2_a (X 0)
 have hX0:S2_a (X 0:S2_b K) ≠ 0:=S2_j.mpr (S2_A 0).ne_zero
 set ctx:=S2_m K
 have hD:∀ (r i:Fin 2),ctx.D r (S2_a (X i))=if r=i then 1 else 0:=fun r i=>by
  change S2_f r _=_;rw[S2_Y];simp[pderiv_X,Pi.single_apply,eq_comm]
 have hd00:ctx.D 0 u0=-u0^2:=by dsimp[u0];rw[S2_8 ctx 0 _ hX0,hD 0 0];simp;field_simp[hX0]
 have hd01:ctx.D 1 u0=0:=by dsimp[u0];rw[S2_8 ctx 1 _ hX0,hD 1 0];simp
 have hd10:ctx.D 0 u1=-u1*u0:=by dsimp[u1,u0];rw[S2_D ctx 0 _ _ hX0,hD 0 1,hD 0 0];simp;field_simp[hX0]
 have hd11:ctx.D 1 u1=u0:=by dsimp[u1,u0];rw[S2_D ctx 1 _ _ hX0,hD 1 1,hD 1 0];simp;field_simp[hX0]
 have hX0s:S2_h (X 0:S2_b K)=u0:=by unfold S2_h;rw[eval₂Hom_X'];rfl
 have hX1s:S2_h (X 1:S2_b K)=u1:=by unfold S2_h;rw[eval₂Hom_X'];rfl
 have hp00:pderiv (0:Fin 2) (X 0:S2_b K)=1:=by simp[pderiv_X]
 have hp01:pderiv (0:Fin 2) (X 1:S2_b K)=0:=by simp[pderiv_X]
 have hp10:pderiv (1:Fin 2) (X 0:S2_b K)=0:=by simp[pderiv_X]
 have hp11:pderiv (1:Fin 2) (X 1:S2_b K)=1:=by simp[pderiv_X]
 induction P using induction_on with
 |C c=>
  have hc:S2_h (C c)=algebraMap K (S2_c K) c:=eval₂Hom_C _ _ c
  exact ⟨by simp only[hc,pderiv_C,map_zero,mul_zero,sub_self];exact ctx.D_alg 0 c,
   by simp only[hc,pderiv_C,map_zero,mul_zero];exact ctx.D_alg 1 c⟩
 |add p q hp hq=>
  exact ⟨by change ctx.D 0 _=_;rw[map_add,ctx.D_add];change S2_f 0 _+S2_f 0 _=_;rw[hp.1,hq.1];simp only[map_add];ring,
   by change ctx.D 1 _=_;rw[map_add,ctx.D_add];change S2_f 1 _+S2_f 1 _=_;rw[hp.2,hq.2];simp only[map_add];ring⟩
 |mul_X p i ih=>
  have hi:i=0∨i=1:=by fin_cases i <;> simp
  rcases hi with rfl|rfl
  · exact ⟨by change ctx.D 0 _=_;rw[map_mul,hX0s,ctx.D_mul];change S2_f 0 _*u0+_*ctx.D 0 u0=_;rw[ih.1,hd00,pderiv_mul,pderiv_mul,hp00,hp10];simp only[map_add,map_mul,map_one,map_zero,hX0s];ring,
     by change ctx.D 1 _=_;rw[map_mul,hX0s,ctx.D_mul];change S2_f 1 _*u0+_*ctx.D 1 u0=_;rw[ih.2,hd01,pderiv_mul,hp10];simp only[map_add,map_mul,map_zero,hX0s];ring⟩
  · exact ⟨by change ctx.D 0 _=_;rw[map_mul,hX1s,ctx.D_mul];change S2_f 0 _*u1+_*ctx.D 0 u1=_;rw[ih.1,hd10,pderiv_mul,pderiv_mul,hp01,hp11];simp only[map_add,map_mul,map_one,map_zero,hX1s];ring,
     by change ctx.D 1 _=_;rw[map_mul,hX1s,ctx.D_mul];change S2_f 1 _*u1+_*ctx.D 1 u1=_;rw[ih.2,hd11,pderiv_mul,hp11];simp only[map_add,map_mul,map_one,hX1s];ring⟩
private lemma S2_an (a:S2_c K) :
 let u0:S2_c K:=(S2_a (X 0))⁻¹
 let u1:S2_c K:=S2_a (X 1) / S2_a (X 0)
 S2_f 0 (S2_e a) =
  -u0^2*S2_e (S2_f 0 a) - u1*u0*S2_e (S2_f 1 a)∧
 S2_f 1 (S2_e a)=u0*S2_e (S2_f 1 a):=by
 set u0:S2_c K:=(S2_a (X 0))⁻¹
 set u1:S2_c K:=S2_a (X 1) / S2_a (X 0)
 set ctx:=S2_m K
 rcases S2_i a with ⟨p,q,hq,rfl⟩
 have hsq:S2_h q ≠ 0:=S2_O hq
 have hpD:=S2_am p
 have hqD:=S2_am q
 constructor
 · rw[map_div₀,S2_n,S2_n,S2_r 0 p q hq,
    map_div₀,S2_n,S2_n,S2_r 1 p q hq,
    map_div₀,S2_n,S2_n]
   change ctx.D 0 (S2_h p / S2_h q)=_
   rw[S2_D ctx 0 _ _ hsq]
   change (S2_f 0 (S2_h p)*S2_h q -
    S2_h p*S2_f 0 (S2_h q)) / S2_h q^2=_
   rw[hpD.1,hqD.1]
   simp only[map_sub,map_mul]
   field_simp[hsq];ring
 · rw[map_div₀,S2_n,S2_n,S2_r 1 p q hq,
    map_div₀,S2_n,S2_n]
   change ctx.D 1 (S2_h p / S2_h q)=_
   rw[S2_D ctx 1 _ _ hsq]
   change (S2_f 1 (S2_h p)*S2_h q -
    S2_h p*S2_f 1 (S2_h q)) / S2_h q^2=_
   rw[hpD.2,hqD.2]
   simp only[map_sub,map_mul]
   field_simp[hsq];ring
private lemma S2_ao (a b:S2_c K) :
 jac (S2_m K) (S2_e a) (S2_e b) =
  -((S2_a (X 0))⁻¹)^3*S2_e (jac (S2_m K) a b):=by
 have ha:=S2_an a
 have hb:=S2_an b
 unfold jac
 change S2_f 0 (S2_e a)*S2_f 1 (S2_e b) -
  S2_f 1 (S2_e a)*S2_f 0 (S2_e b)=_
 rw[ha.1,ha.2,hb.1,hb.2]
 simp only[map_sub,map_mul]
 change _=-((S2_a (X 0))⁻¹)^3 *
  (S2_e (S2_f 0 a)*S2_e (S2_f 1 b) -
   S2_e (S2_f 1 a)*S2_e (S2_f 0 b))
 ring
private lemma S2_P {n:ℕ}
 (x:Fin n->S2_c K) (P:MvPolynomial (Fin n) K) :
 aeval (fun i=>S2_e (x i)) P=S2_e (aeval x P):=by
 induction P using induction_on with
 |C c=>
  simp only[aeval_C]
  exact (S2_aG c).symm
 |add p q hp hq=>
  simp only[map_add,hp,hq]
 |mul_X p i ih=>
  simp only[map_mul,aeval_X,ih]
private lemma S2_aI {K:Type u} [Field K]
 (G:MvPolynomial (Fin 3) K) (x:Fin 3->S2_c K) :
 omega (S2_m K) G (fun i=>S2_e (x i)) =
  -((S2_a (X 0))⁻¹)^3*S2_e (omega (S2_m K) G x):=by
 have hpd:∀ i:Fin 3,pd G (fun t=>S2_e (x t)) i=S2_e (pd G x i):=
  fun i=>S2_P x (pderiv i G)
 have hjp:∀ i:Fin 3,
  jPair (S2_m K) (fun t=>S2_e (x t)) i =
   -((S2_a (X 0))⁻¹)^3*S2_e (jPair (S2_m K) x i):=by
  intro i;fin_cases i <;> exact S2_ao _ _
 have hne:∀ a:S2_c K,S2_e a ≠ 0↔a ≠ 0:=
  fun _=>S2_al
 unfold omega
 by_cases h0:pd G x 0 ≠ 0
 · rw[if_pos (by rw[hpd 0];exact (hne _).mpr h0),if_pos h0,hjp 0,hpd 0,map_div₀,mul_div_assoc]
 · rw[if_neg (by rw[hpd 0];exact mt (hne _).mp h0),if_neg h0]
   by_cases h1:pd G x 1 ≠ 0
   · rw[if_pos (by rw[hpd 1];exact (hne _).mpr h1),if_pos h1,hjp 1,hpd 1,map_div₀,mul_div_assoc]
   · rw[if_neg (by rw[hpd 1];exact mt (hne _).mp h1),if_neg h1,hjp 2,hpd 2,map_div₀,mul_div_assoc]
private lemma S2_aJ (h_local:LocalOmegaIsIntProp.{u})
 {L Res:Type u} [IsAlgClosed K] [Field L] [Algebra K L] [Field Res] [Algebra K Res]
 (vc:ValCtx K L Res) (G:MvPolynomial (Fin 3) K)
 (hdeg:G.totalDegree<=4) (x:Fin 3->L) (hx:∀ k,vc.isInt (x k))
 (hG:aeval x G=0) (hpd:∃ i,pd G x i ≠ 0) (hj:∃ k,jPair vc.toDerivCtx x k ≠ 0)
 (h4:¬∃ p,multiplicityAt G p 4)
 (h3:¬∃ p,multiplicityAt G p 3)
 (hinf:¬Set.Infinite {p|orderAtLeast G p 2})
 (hd1:¬∃ p,multiplicityAt G p 2∧∃ i H,transform G p i H∧doubleLine H i)
 (hd2:¬∃ p,multiplicityAt G p 2∧∃ i H,transform G p i H∧
  ∃ q:Fin 3->K,q i=0∧multiplicityAt H q 2∧
   ∃ k M,transform H q k M∧doubleLine M k) :
 vc.isInt (omega vc.toDerivCtx G x):=
 h_local vc G hdeg x hx hG hpd hj h4 h3 hinf hd1 hd2
end
theorem main_of_local (h_chart:ChartChangeProp.{u}) (h_local:LocalOmegaIsIntProp.{u}) :
 ∀ (K:Type u) [Field K] [IsAlgClosed K] (F:MvPolynomial (Fin 4) K),
  F.IsHomogeneous 4->Irreducible F->rationalQuartic F ->
  ∃ j:Fin 4,let G:=chart F j;
   (∃ p,multiplicityAt G p 4)∨
   (∃ p,multiplicityAt G p 3)∨
   Set.Infinite {p|orderAtLeast G p 2}∨
   (∃ p,multiplicityAt G p 2∧
    ∃ i H,transform G p i H∧
     (doubleLine H i∨
      ∃ q:Fin 3->K,q i=0∧multiplicityAt H q 2∧
       ∃ k L,transform H q k L∧doubleLine L k)):=by
 intro K _ _ F hF4 hFi hrat
 by_contra hn
 have hcd:∀ j:Fin 4,(chart F j).totalDegree<=4:=fun j=>by
  unfold chart;apply Finset.sup_le;intro s hs
  have hc:=mem_support_iff.mp hs;rw[F.as_sum,map_sum,coeff_sum] at hc
  rcases exists_ne_zero_of_sum_ne_zero hc with ⟨m,hm,hmc⟩
  have hm4:m.sum (fun _ e=>e)=4:=by rw[sum_fintype _ _ (fun _=>rfl),<- S2_l];exact hF4 (mem_support_iff.mp hm)
  refine le_trans (S2_x (mem_support_iff.mpr hmc)) ?_
  rw[show monomial m (coeff m F)=C (coeff m F)*m.prod (fun l e=>X l^e) by rw[monomial_eq]]
  simp only[map_mul,bind₁_C_right,map_finsuppProd,map_pow,bind₁_X_right]
  refine le_trans (totalDegree_mul _ _) ?_
  refine le_trans (add_le_add (by simp:(C (coeff m F)).totalDegree<=0) (totalDegree_finsetProd _ _)) ?_
  rw[zero_add]
  refine le_trans ?_ (le_of_eq hm4)
  refine sum_le_sum fun l _=>le_trans (totalDegree_pow _ _) ?_
  have h1:(Fin.insertNth (α:=fun _=>MvPolynomial (Fin 3) K) j 1 X l).totalDegree<=1:=by
   refine Fin.succAboveCases j ?_ ?_ l
   · simp
   intro t;simp[totalDegree_X]
  simpa using Nat.mul_le_mul_left (m l) h1
 rcases S2_aF hF4 hFi hrat with ⟨Y,hYF,⟨k0,hYp⟩,hj_ne,hpd_ne,⟨j0,hYj0⟩⟩
 set ctx:=S2_m K
 have hIA:∀ (h:S2_b K) (hh:Irreducible h) (Z:Fin 4->S2_c K),
  Z j0 ≠ 0->aeval Z F=0->(∃ k,aeval Z (pderiv k F) ≠ 0) ->
  (∀ j,Z j ≠ 0->∃ k,jPair ctx (fun i=>Z (j.succAbove i) / Z j) k ≠ 0) ->
  (∀ j,Z j ≠ 0->∃ i,pd (chart F j) (fun t=>Z (j.succAbove t) / Z j) i ≠ 0) ->
  S2_k h (omega ctx (chart F j0) (fun i=>Z (j0.succAbove i) / Z j0)):=by
  intro h hh Z hZj0 hZF hZp hZj hZpd
  let _:=S2_3 hh;let vc:=S2_ay h hh
  let S:=univ.filter (fun j:Fin 4=>Z j ≠ 0)
  rcases exists_min_image S (fun j=>vc.v (Z j)) ⟨j0,mem_filter.mpr ⟨mem_univ _,hZj0⟩⟩ with ⟨jm,hjm,hmin⟩
  have hZjm:Z jm ≠ 0:=(mem_filter.mp hjm).2
  let xjm:=fun i:Fin 3=>Z (jm.succAbove i) / Z jm
  have hxi:∀ i,vc.isInt (xjm i):=fun i=>by
   rw[vc.isInt_iff]
   by_cases hi:Z (jm.succAbove i)=0
   · simp[xjm,hi,vc.v_zero]
   have hle:=hmin (jm.succAbove i) (mem_filter.mpr ⟨mem_univ _,hi⟩)
   have hm:vc.v (Z (jm.succAbove i))=vc.v (Z jm)+vc.v (xjm i):=by rw[<- vc.v_mul,show Z jm*xjm i=_ from mul_div_cancel₀ _ hZjm]
   cases h1:vc.v (Z jm) with
   |top=>exact absurd ((vc.v_eq_top _).mp h1) hZjm
   |coe v1=>
   cases h2:vc.v (xjm i) with
   |top=>exact le_top
   |coe v2=>
    rw[h1,h2] at hm;rw[h1,hm] at hle
    have h0:(0:ℤ)<=v2:=by
     have:v1<=v1+v2:=by exact_mod_cast hle
     omega
    exact_mod_cast h0
  have hcZ:aeval xjm (chart F jm)=0:=
   (mul_eq_zero.mp (by rw[<- S2_I Z jm F hF4 hZjm,hZF])).resolve_left (pow_ne_zero 4 hZjm)
  have hrm:vc.isInt (omega ctx (chart F jm) xjm):=
   S2_aJ h_local vc (chart F jm) (hcd jm) xjm hxi hcZ (hZpd jm hZjm) (hZj jm hZjm)
    (fun h=>hn ⟨jm,Or.inl h⟩) (fun h=>hn ⟨jm,Or.inr (Or.inl h)⟩)
    (fun h=>hn ⟨jm,Or.inr (Or.inr (Or.inl h))⟩)
    (fun ⟨p,hp,i,H,ht,hd⟩=>hn ⟨jm,Or.inr (Or.inr (Or.inr ⟨p,hp,i,H,ht,Or.inl hd⟩))⟩)
    (fun ⟨p,hp,i,H,ht,q,hqi,hq,k,M,hm,hd⟩=>hn ⟨jm,Or.inr (Or.inr (Or.inr ⟨p,hp,i,H,ht,Or.inr ⟨q,hqi,hq,k,M,hm,hd⟩⟩))⟩)
  rcases h_chart ctx F hF4 j0 jm Z hZj0 hZjm hZF hZp with he|hne
  · rw[he];exact hrm
  · rw[hne];change vc.isInt (-omega ctx (chart F jm) xjm);rw[vc.isInt_iff,vc.v_neg,<- vc.isInt_iff];exact hrm
 set ω0:=omega ctx (chart F j0) (fun i=>Y (j0.succAbove i) / Y j0)
 rcases S2_aA ω0 (fun h hh=>hIA h hh Y hYj0 hYF ⟨k0,hYp⟩ hj_ne hpd_ne) with ⟨P,hPeq⟩
 have hω0:ω0 ≠ 0:=S2_as ctx (chart F j0) _
  ((mul_eq_zero.mp (by rw[<- S2_I Y j0 F hF4 hYj0,hYF])).resolve_left (pow_ne_zero 4 hYj0))
  (hpd_ne j0 hYj0) (hj_ne j0 hYj0)
 have hP0:P ≠ 0:=fun hz=>hω0 (by simp[hPeq,hz])
 let Y':Fin 4->S2_c K:=fun l=>S2_e (Y l)
 have hsn:∀ a:S2_c K,S2_e a ≠ 0↔a ≠ 0:=fun _=>S2_al
 have hYc:∀ j,(fun i=>Y' (j.succAbove i) / Y' j)=fun i=>S2_e (Y (j.succAbove i) / Y j):=fun j=>funext fun i=>by simp[Y',map_div₀]
 have hX0i:Irreducible (X 0:S2_b K):=S2_aC 0
 have hω':S2_k (X 0) (omega ctx (chart F j0) (fun i=>Y' (j0.succAbove i) / Y' j0)):=
  hIA (X 0) hX0i Y' ((hsn _).mpr hYj0)
   (by rw[show Y'=fun l=>S2_e (Y l) from rfl,S2_P,hYF,map_zero])
   ⟨k0,by rw[show Y'=fun l=>S2_e (Y l) from rfl,S2_P];exact (hsn _).mpr hYp⟩
   (fun j hYj=>by
    rcases hj_ne j ((hsn _).mp hYj) with ⟨k,hk⟩
    refine ⟨k,?_⟩;rw[hYc j,show jPair ctx (fun i=>S2_e (Y (j.succAbove i) / Y j)) k=-((S2_a (X 0))⁻¹)^3*S2_e (jPair ctx (fun i=>Y (j.succAbove i) / Y j) k) by fin_cases k <;> exact S2_ao _ _]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (inv_ne_zero (S2_j.mpr hX0i.ne_zero)))) ((hsn _).mpr hk))
   (fun j hYj=>by
    rcases hpd_ne j ((hsn _).mp hYj) with ⟨i,hi⟩
    exact ⟨i,by rw[hYc j];unfold pd;rw[S2_P];exact (hsn _).mpr hi⟩)
 rw[hYc j0,S2_aI] at hω'
 change S2_k (X 0) (-((S2_a (X 0))⁻¹)^3*S2_e ω0) at hω'
 rw[hPeq,S2_n,S2_aj] at hω'
 set D:=P.totalDegree;set R:=S2_B P
 have hXF:S2_a (X 0:S2_b K) ≠ 0:=S2_j.mpr hX0i.ne_zero
 rw[show -((S2_a (X 0))⁻¹)^3*(S2_a R / S2_a (X 0^D))=S2_a (-R) / S2_a (X 0^(D+3)) by
  simp only[map_neg,map_pow,pow_add,map_mul];field_simp[hXF]] at hω'
 rcases exists_mem_eq_sup P.support (support_nonempty.mpr hP0) (fun s=>s.sum fun _ e=>e) with ⟨mm,hmm,hme⟩
 have hmd:mm 0+mm 1=D:=by have:mm.sum (fun _ e=>e)=D:=hme.symm;rwa [sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at this
 have hcR:coeff (single 1 (mm 1)) R=coeff mm P:=by simpa[R,D,hmd] using S2_ak P hmm
 have hR0:R ≠ 0:=fun hz=>mem_support_iff.mp hmm (by rw[hz,coeff_zero] at hcR;exact hcR.symm)
 have hnd:¬(X 0:S2_b K)∣R:=fun ⟨Q,hQ⟩=>by
  have hc0:coeff (single 1 (mm 1)) (X 0*Q)=0:=by
   rw[show (X 0:S2_b K)=monomial (single 0 1) 1 from rfl,Q.as_sum,mul_sum,coeff_sum]
   exact sum_eq_zero fun s _=>by rw[monomial_mul,one_mul,coeff_monomial,if_neg fun he=>by simpa using congrArg (fun f:Fin 2 →₀ ℕ=>f 0) he]
  exact mem_support_iff.mp hmm (by rwa [<- hQ,hcR] at hc0)
 have hv:=(S2_L hX0i _).mp hω'
 rw[S2_q hX0i (neg_ne_zero.mpr hR0) (pow_ne_zero _ hX0i.ne_zero),
  show S2_d (X 0) (-R)=S2_d (X 0) R by
   have h:=S2_u hX0i (neg_ne_zero.mpr (one_ne_zero (α:=S2_b K))) hR0
   rwa [neg_one_mul,S2_K hX0i isUnit_one.neg,zero_add] at h,
  show S2_d (X 0) ((X 0:S2_b K)^(D+3))=D+3 by rw[S2_aa hX0i _ hX0i.ne_zero,S2_0 hX0i,mul_one],
  (S2_E hX0i hR0).mpr hnd] at hv
 have:(0:ℤ)<=(0:ℕ) - (D+3:ℕ):=by exact_mod_cast hv
 omega
end
end Mo319724Proof

namespace Mo319724Proof
open MvPolynomial OMA.S_mo_319724_c2
theorem main_proof :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (F : MvPolynomial (Fin 4) K),
      F.IsHomogeneous 4 → Irreducible F → rationalQuartic F →
      ∃ j : Fin 4, let G := chart F j;
        (∃ p, multiplicityAt G p 4) ∨
        (∃ p, multiplicityAt G p 3) ∨
        Set.Infinite {p | orderAtLeast G p 2} ∨
        (∃ p, multiplicityAt G p 2 ∧
          ∃ i H, transform G p i H ∧
            (doubleLine H i ∨
              ∃ q : Fin 3 → K, q i = 0 ∧ multiplicityAt H q 2 ∧
                ∃ k L, transform H q k L ∧ doubleLine L k)) :=
  main_of_local omega_chart_change
    (local_omega_isInt sec1_s4_deps a1_conic_omega_isInt an_binode_omega_isInt dn_omega_isInt)
end Mo319724Proof

theorem OMA.solution : type_of% @OMA.S_mo_319724_c2.main := Mo319724Proof.main_proof
