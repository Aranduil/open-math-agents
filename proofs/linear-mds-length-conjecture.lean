import OMAStatements.S_linear_mds_length_conjecture
import Mathlib

/-!
# The linear MDS length bound in characteristic three

This formalizes the Section 4 argument of arXiv:2612.43509v1.
The proof uses only the case of Proposition 4.1 needed for this bound.
The labels of the arc give an ordered basis for the exterior coordinates.

* `MDSAudit.main_of_separate` reduces the bound to Proposition 4.2.
* `MDSAudit.Koszul` proves the exactness, transfer and recovery lemmas.
* `MDSAudit.Koszul.separate_galois` supplies Proposition 4.2 over the requested fields.
-/

namespace MDSAudit
variable {K : Type*} [Field K] {r : ℕ}


section Recovery

open Polynomial

/-- The first scalar coefficient in the proof of Equation (4.12). -/
theorem recovery_coeff [CharP K 3] (h j : ℕ) (hj : j < 3 ^ h) :
    ((1 + Polynomial.X : K[X]) ^ (3 ^ h - 1)).coeff j = (-1 : K) ^ j := by
  let P : K[X] := (1 + Polynomial.X) ^ (3 ^ h - 1)
  have hm : 0 < 3 ^ h := by positivity
  have hp : P + Polynomial.X * P = (1 : K[X]) + Polynomial.X ^ (3 ^ h) := by
    calc
      P + Polynomial.X * P = (1 + Polynomial.X) * P := by rw [add_mul, one_mul]
      _ = (1 + Polynomial.X) ^ (3 ^ h) := by
        dsimp [P]
        rw [← pow_succ', Nat.sub_add_cancel hm]
      _ = _ := by rw [add_pow_char_pow _ _ 3 h, one_pow]
  change P.coeff j = _
  induction j with
  | zero =>
      have hc := congrArg (fun f : K[X] => f.coeff 0) hp
      simpa [Polynomial.coeff_X_pow, Nat.ne_of_lt hm] using hc
  | succ j ih =>
      have hc := congrArg (fun f : K[X] => f.coeff (j + 1)) hp
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_one,
        Nat.succ_ne_zero, if_false, Polynomial.coeff_X_pow, Nat.ne_of_lt hj, zero_add] at hc
      rw [eq_neg_of_add_eq_zero_left hc, ih (by omega), pow_succ]
      ring


/-- The other scalar coefficient in the proof of Equation (4.12) vanishes. -/
theorem recovery_cancel [CharP K 3] (h j : ℕ) (hj : j + 1 < 3 ^ h)
    (hnz : (↑(j + 1) : K) ≠ 0) :
    ((1 + Polynomial.C (1 + (↑(j + 1) : K)⁻¹) * Polynomial.X) *
      (1 + Polynomial.X) ^ (3 ^ h - 2)).coeff (j + 1) = 0 := by
  let P : K[X] := (1 + Polynomial.X) ^ (3 ^ h - 2)
  have hp : P + Polynomial.X * P = (1 + Polynomial.X) ^ (3 ^ h - 1) := by
    have he : P + Polynomial.X * P = (1 + Polynomial.X) * P := by rw [add_mul, one_mul]
    rw [he]
    dsimp [P]
    rw [← pow_succ', show 3 ^ h - 2 + 1 = 3 ^ h - 1 by omega]
  have hprev (i : ℕ) (hi : i < 3 ^ h) : P.coeff i = (-1 : K) ^ i * (↑i + 1) := by
    induction i with
    | zero =>
        have hc := congrArg (fun f : K[X] => f.coeff 0) hp
        simpa [recovery_coeff h 0 (by positivity)] using hc
    | succ i ih =>
        have hc := congrArg (fun f : K[X] => f.coeff (i + 1)) hp
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, recovery_coeff h (i + 1) hi,
          ih (by omega)] at hc
        rw [eq_sub_of_add_eq hc, Nat.cast_succ, pow_succ]
        ring
  change ((1 + Polynomial.C (1 + (↑(j + 1) : K)⁻¹) * Polynomial.X) * P).coeff (j + 1) = 0
  rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, hprev _ hj, hprev _ (by omega), pow_succ, Nat.cast_succ]
  rw [Nat.cast_succ] at hnz
  linear_combination (-1 : K) ^ j * mul_inv_cancel₀ hnz

end Recovery


end MDSAudit


/-! # Proposition 4.1 of arXiv:2612.43509v1 from Proposition 4.2, over `GaloisField 3 h`

`separateInjective K r s m` is Proposition 4.2 of the paper, stated with coefficient vectors.
`main_of_separate` derives the contest statement from it. This file proves the step
Proposition 4.2 implies Proposition 4.1, in the case `f(v) = (v_1^q, ..., v_d^q)`, which is the
only case the contest needs. -/

namespace MDSAudit

open MvPolynomial

section Defs

variable (K : Type*) [Field K]

/-- The linear form `∑ c_j v_j` with coefficient vector `c`. -/
noncomputable def lin {n : ℕ} : (Fin n → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun c := ∑ j, C (c j) * X j
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]

/-- The generators of `𝒰 = ∑ X_i V_i^3 K[x]_2 K[v^3]_{m-3}` in Proposition 4.2. -/
def UGen (r s m : ℕ) (Xc : Fin (r + s + 1) → Fin r → K) (Vc : Fin (r + s + 1) → Fin (s + 2) → K) :
    Set (MvPolynomial (Fin r ⊕ Fin (s + 2)) K) :=
  {p | ∃ (i : Fin (r + s + 1)) (a : MvPolynomial (Fin r) K) (c : MvPolynomial (Fin (s + 2)) K),
      a.IsHomogeneous 2 ∧ c.IsHomogeneous ((m - 3) / 3) ∧
      p = rename Sum.inl (lin K (Xc i)) * rename Sum.inr (lin K (Vc i)) ^ 3 *
        rename Sum.inl a * rename Sum.inr (expand 3 c)}

/-- Proposition 4.2 of arXiv:2612.43509v1. The labels are `Fin (r + s + 1)`; `Xc i` and `Vc i` are
the coefficient vectors of the linear forms `X_i(x)` (in `r` variables) and `V_i(v)` (in `s + 2`
variables); `τ` is the coefficient vector of the form cutting out the hyperplane `𝓗`.
* `X` is an arc of rank `r`, `V` an arc of rank `s + 2`;
* the restrictions `L_i` of the `V_i` to `𝓗 = ker τ` form an arc of rank `s + 1`: a combination of
  at most `s + 1` of the `V_i` that is a multiple of `τ` is trivial;
* `∑ X_i^3 L_i = 0` on `𝓗`: as `X_i^3 = ∑_k (X_i)_k^3 x_k^3` in characteristic three, this says that
  `∑_i (X_i)_k^3 V_i` is a multiple of `τ` for every `k`.
The conclusion: `P ↦ G P + 𝒰` is injective on `K[v]_{m-1}`, where `G = ∑ X_i^3 V_i`. -/
def separateInjective (r s m : ℕ) : Prop :=
  ∀ (Xc : Fin (r + s + 1) → Fin r → K) (Vc : Fin (r + s + 1) → Fin (s + 2) → K)
    (τ : Fin (s + 2) → K),
    (∀ T : Finset (Fin (r + s + 1)), T.card ≤ r → LinearIndepOn K Xc (T : Set _)) →
    (∀ T : Finset (Fin (r + s + 1)), T.card ≤ s + 2 → LinearIndepOn K Vc (T : Set _)) →
    (∀ T : Finset (Fin (r + s + 1)), T.card ≤ s + 1 → ∀ (c : Fin (r + s + 1) → K) (l : K),
        ∑ i ∈ T, c i • Vc i = l • τ → ∀ i ∈ T, c i = 0) →
    (∀ k, ∃ l : K, ∑ i, (Xc i k) ^ 3 • Vc i = l • τ) →
    ∀ P : MvPolynomial (Fin (s + 2)) K, P.IsHomogeneous (m - 1) →
      (∑ i, rename Sum.inl (lin K (Xc i)) ^ 3 * rename Sum.inr (lin K (Vc i))) *
          rename Sum.inr P ∈ Submodule.span K (UGen K r s m Xc Vc) →
      P = 0

end Defs

section Lemmas

variable {K : Type*} [Field K]

theorem lin_apply {n : ℕ} (c : Fin n → K) : lin K c = ∑ j, C (c j) * X j := rfl

theorem lin_isHomogeneous {n : ℕ} (c : Fin n → K) : (lin K c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun _ _ => isHomogeneous_C_mul_X _ _

theorem coeff_lin {n : ℕ} (c : Fin n → K) (j : Fin n) :
    coeff (Finsupp.single j 1) (lin K c) = c j := by
  classical
  rw [lin_apply, coeff_sum]
  simp only [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
    mul_zero]
  simp

theorem lin_ne_zero {n : ℕ} {c : Fin n → K} (hc : c ≠ 0) : lin K c ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  intro h
  apply hj
  rw [← coeff_lin c j, h, coeff_zero]
  rfl

theorem rename_lin {n : ℕ} {τ : Type*} (f : Fin n → τ) (c : Fin n → K) :
    rename f (lin K c) = ∑ j, C (c j) * X (f j) := by
  simp [lin_apply, map_sum, rename_X]

/-- `∑ a_j ℓ(w_j) = ℓ(∑ a_j w_j)` for the renamed linear forms. -/
theorem sum_C_mul_rename_lin {n N : ℕ} {τ : Type*} (f : Fin n → τ) (a : Fin N → K)
    (w : Fin N → Fin n → K) :
    ∑ j, C (a j) * rename f (lin K (w j)) = rename f (lin K (∑ j, a j • w j)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_C_mul]

end Lemmas

section Galois

variable (h : ℕ)

theorem galois_pow' (hh : h ≠ 0) (a : (GaloisField 3 h)) : a ^ (3 ^ h) = a := by
  classical
  let := Fintype.ofFinite (GaloisField 3 h)
  have hc : Fintype.card (GaloisField 3 h) = 3 ^ h := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 h hh
  simpa only [hc] using FiniteField.pow_card a

/-- Cube root in `GaloisField 3 h`. -/
noncomputable def cubeRoot (a : (GaloisField 3 h)) : (GaloisField 3 h) := a ^ (3 ^ (h - 1))

theorem cubeRoot_cube (hh : h ≠ 0) (a : (GaloisField 3 h)) : cubeRoot h a ^ 3 = a := by
  rw [cubeRoot, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hh),
    galois_pow' h hh]

end Galois

section Core

variable (h : ℕ)

/-- If `W` is an arc of rank `s + 2` with `r + s + 2 = q + 2` labels, the Gale dual relations
give a contradiction with Proposition 4.2. -/
theorem arc_contra (hh : 3 ≤ h) (r s : ℕ) (hrs : r + s = 3 ^ h)
    (hs3 : 3 ≤ 3 ^ (h - 1))
    (sep : separateInjective (GaloisField 3 h) r s (3 ^ (h - 1)))
    (W : Fin (r + s + 2) → Fin (s + 2) → (GaloisField 3 h))
    (hW : ∀ T : Finset (Fin (r + s + 2)), T.card ≤ s + 2 → LinearIndepOn (GaloisField 3 h) W (T : Set _)) :
    False := by
  classical
  have hh0 : h ≠ 0 := by omega
  set m := 3 ^ (h - 1) with hm
  have hq : 3 ^ h = m * 3 := by
    rw [hm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have h3m : 3 ∣ m := by
    rw [hm]
    exact dvd_pow_self 3 (by omega)
  -- the linear map `c ↦ ∑ c_i W_i` and its kernel, the relation space
  let lc : (Fin (r + s + 2) → (GaloisField 3 h)) →ₗ[(GaloisField 3 h)] (Fin (s + 2) → (GaloisField 3 h)) :=
    { toFun := fun c => ∑ i, c i • W i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have lc_apply (c : Fin (r + s + 2) → (GaloisField 3 h)) : lc c = ∑ i, c i • W i := rfl
  -- the first `s + 2` labels span, so `lc` is onto
  have hsurj : LinearMap.range lc = ⊤ := by
    let e : Fin (s + 2) → Fin (r + s + 2) := Fin.castLE (by omega)
    have he : Function.Injective e := Fin.castLE_injective _
    let T0 : Finset (Fin (r + s + 2)) := Finset.univ.map ⟨e, he⟩
    have hT0 : T0.card = s + 2 := by simp [T0]
    have hli0 : LinearIndependent (GaloisField 3 h) (fun j => W (e j)) := by
      have h1 := hW T0 hT0.le
      have h2 : LinearIndepOn (GaloisField 3 h) W (Set.range e) := by
        convert h1 using 1
        ext x
        simp [T0, Set.mem_range]
      exact (linearIndepOn_range_iff he W).mp h2
    have hspan := hli0.span_eq_top_of_card_eq_finrank' (by simp)
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single (e j) 1, ?_⟩
    rw [lc_apply]
    simp [Pi.single_apply]
  have hker : Module.finrank (GaloisField 3 h) (LinearMap.ker lc) = r := by
    have := LinearMap.finrank_range_add_finrank_ker lc
    rw [hsurj, finrank_top] at this
    simp only [Module.finrank_fin_fun] at this
    omega
  let b := Module.finBasisOfFinrankEq (GaloisField 3 h) (LinearMap.ker lc) hker
  let ρ : Fin r → Fin (r + s + 2) → (GaloisField 3 h) := fun k => (b k : Fin (r + s + 2) → (GaloisField 3 h))
  have hρ (k : Fin r) : ∑ i, ρ k i • W i = 0 := by
    have := (b k).2
    rwa [LinearMap.mem_ker, lc_apply] at this
  -- Gale duality: no nontrivial combination of the dual columns on at most `r` labels
  have hdual (A : Finset (Fin (r + s + 2))) (hA : A.card ≤ r) (g : Fin (r + s + 2) → (GaloisField 3 h))
      (hg : ∀ k, ∑ i ∈ A, g i * ρ k i = 0) : ∀ i ∈ A, g i = 0 := by
    obtain ⟨A', hAA', hA'⟩ := Finset.exists_superset_card_eq (s := A) (n := r) hA
      (by simp; omega)
    let g' : Fin (r + s + 2) → (GaloisField 3 h) := fun i => if i ∈ A then g i else 0
    have hg' (k : Fin r) : ∑ i ∈ A', g' i * ρ k i = 0 := by
      rw [← hg k, ← Finset.sum_subset hAA']
      · exact Finset.sum_congr rfl fun i hi => by simp [g', hi]
      · intro i _ hi
        simp [g', hi]
    -- restriction of relations to `A'` is injective, hence onto
    let res : LinearMap.ker lc →ₗ[(GaloisField 3 h)] (A' → (GaloisField 3 h)) :=
      { toFun := fun x i => (x : Fin (r + s + 2) → (GaloisField 3 h)) i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hres_inj : Function.Injective res := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx0 : ∀ i ∈ A', (x : Fin (r + s + 2) → (GaloisField 3 h)) i = 0 := fun i hi => congrFun hx ⟨i, hi⟩
      have hrel : ∑ i ∈ A'ᶜ, (x : Fin (r + s + 2) → (GaloisField 3 h)) i • W i = 0 := by
        have h0 := x.2
        rw [LinearMap.mem_ker, lc_apply] at h0
        rw [← Finset.sum_add_sum_compl A', Finset.sum_eq_zero fun i hi => by simp [hx0 i hi],
          zero_add] at h0
        exact h0
      have hcard : A'ᶜ.card ≤ s + 2 := by
        rw [Finset.card_compl, hA']
        simp only [Fintype.card_fin]
        omega
      have hli := hW _ hcard
      rw [linearIndepOn_iff'] at hli
      have hz := hli A'ᶜ (fun i => (x : Fin (r + s + 2) → (GaloisField 3 h)) i) (subset_refl _) hrel
      ext i
      by_cases hi : i ∈ A'
      · simp [hx0 i hi]
      · simpa using hz i (Finset.mem_compl.mpr hi)
    have hres_surj : Function.Surjective res := by
      rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
      · exact hres_inj
      · rw [hker, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hA']
    -- the functional `f ↦ ∑ g' f` vanishes on the image of every basis vector
    let φ : (A' → (GaloisField 3 h)) →ₗ[(GaloisField 3 h)] (GaloisField 3 h) :=
      { toFun := fun f => ∑ i : A', g' i * f i
        map_add' := fun a c => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [Finset.mul_sum, mul_left_comm] }
    have hφ : φ.comp res = 0 := by
      refine b.ext fun k => ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      change ∑ i : A', g' i * (b k : Fin (r + s + 2) → (GaloisField 3 h)) i = 0
      rw [Finset.sum_coe_sort A' (fun i => g' i * ρ k i)]
      exact hg' k
    intro i hi
    obtain ⟨x, hx⟩ := hres_surj (Pi.single ⟨i, hAA' hi⟩ 1)
    have h1 := LinearMap.congr_fun hφ x
    simp only [LinearMap.comp_apply, hx, LinearMap.zero_apply] at h1
    change ∑ j : A', g' j * (Pi.single (⟨i, hAA' hi⟩ : A') (1 : (GaloisField 3 h)) : A' → (GaloisField 3 h)) j = 0 at h1
    rw [Finset.sum_eq_single ⟨i, hAA' hi⟩ (fun j _ hj => by simp [hj])
      (by simp)] at h1
    simpa [g', hi] using h1
  -- the dual forms `X_i`: cube roots of the dual columns, on the labels `1, ..., q + 1`
  let Xall : Fin (r + s + 2) → Fin r → (GaloisField 3 h) := fun j k => cubeRoot h (ρ k j)
  have hXall (j : Fin (r + s + 2)) (k : Fin r) : Xall j k ^ 3 = ρ k j := cubeRoot_cube h hh0 _
  let Xc : Fin (r + s + 1) → Fin r → (GaloisField 3 h) := fun i => Xall i.succ
  let Vc : Fin (r + s + 1) → Fin (s + 2) → (GaloisField 3 h) := fun i => W i.succ
  let τ := W 0
  have hXc (T : Finset (Fin (r + s + 1))) (hT : T.card ≤ r) : LinearIndepOn (GaloisField 3 h) Xc (T : Set _) := by
    rw [linearIndepOn_iff']
    intro t g hts hsum i hi
    have htT : t.card ≤ r := (Finset.card_le_card (by exact_mod_cast hts)).trans hT
    let G : Fin (r + s + 2) → (GaloisField 3 h) := Fin.cases 0 fun i => g i ^ 3
    have hG := hdual (t.map (Fin.succEmb _)) (by simpa using htT) G (fun k => by
      rw [Finset.sum_map]
      have hk := congrFun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      have : ∑ x ∈ t, G ((Fin.succEmb _) x) * ρ k ((Fin.succEmb _) x) =
          (∑ x ∈ t, g x * Xc x k) ^ 3 := by
        rw [sum_pow_char]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [G, Xc, mul_pow, hXall]
      rw [this, hk]
      norm_num)
      i.succ (Finset.mem_map_of_mem _ hi)
    simpa [G] using hG
  have hsuccIndep (t : Finset (Fin (r + s + 1))) (g : Fin (r + s + 1) → (GaloisField 3 h)) (l : (GaloisField 3 h))
      (hcard : t.card ≤ s + 1) (hsum : ∑ i ∈ t, g i • Vc i = l • τ) : ∀ i ∈ t, g i = 0 := by
    let A : Finset (Fin (r + s + 2)) := insert 0 (t.map (Fin.succEmb _))
    have hA : A.card ≤ s + 2 := by
      calc A.card ≤ (t.map (Fin.succEmb _)).card + 1 := Finset.card_insert_le _ _
        _ ≤ s + 2 := by simpa using hcard
    have hli := hW A hA
    rw [linearIndepOn_iff'] at hli
    let G : Fin (r + s + 2) → (GaloisField 3 h) := Fin.cases (-l) g
    have h0 : (0 : Fin (r + s + 2)) ∉ t.map (Fin.succEmb _) := by simp
    have hsumA : ∑ j ∈ A, G j • W j = 0 := by
      rw [Finset.sum_insert h0, Finset.sum_map]
      simp only [G, Fin.cases_zero, Fin.coe_succEmb, Fin.cases_succ]
      rw [show ∑ x ∈ t, g x • W x.succ = l • τ from hsum]
      simp [τ]
    intro i hi
    simpa [G] using hli A G (subset_refl _) hsumA i.succ
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
  have hVc (T : Finset (Fin (r + s + 1))) (hT : T.card ≤ s + 2) :
      LinearIndepOn (GaloisField 3 h) Vc (T : Set _) := by
    rw [linearIndepOn_iff']
    intro t g hts hsum i hi
    have htT : t.card ≤ s + 2 := (Finset.card_le_card (by exact_mod_cast hts)).trans hT
    have hli := hW (t.map (Fin.succEmb _)) (by simpa using htT)
    rw [linearIndepOn_iff'] at hli
    let G : Fin (r + s + 2) → (GaloisField 3 h) := Fin.cases 0 g
    have hG := hli _ G (subset_refl _) (by rw [Finset.sum_map]; simpa [G] using hsum) i.succ
      (Finset.mem_map_of_mem _ hi)
    simpa [G] using hG
  have hRes (T : Finset (Fin (r + s + 1))) (hT : T.card ≤ s + 1) (c : Fin (r + s + 1) → (GaloisField 3 h))
      (l : (GaloisField 3 h)) (hc : ∑ i ∈ T, c i • Vc i = l • τ) : ∀ i ∈ T, c i = 0 :=
    hsuccIndep T c l hT hc
  have hCub (k : Fin r) : ∃ l : (GaloisField 3 h), ∑ i, (Xc i k) ^ 3 • Vc i = l • τ := by
    refine ⟨-ρ k 0, ?_⟩
    have := hρ k
    rw [Fin.sum_univ_succ] at this
    simp only [Xc, Vc, hXall, τ]
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right this
  -- the polynomial `P = τ(v)^(m-1)`
  have hτ : τ ≠ 0 := by
    exact (hW {0} (by simp)).ne_zero (i := 0) (by simp)
  let P : MvPolynomial (Fin (s + 2)) (GaloisField 3 h) := lin (GaloisField 3 h) τ ^ (m - 1)
  have hP : P.IsHomogeneous (m - 1) := by
    simpa using (lin_isHomogeneous τ).pow (m - 1)
  have hP0 : P ≠ 0 := pow_ne_zero _ (lin_ne_zero hτ)
  apply hP0
  refine sep Xc Vc τ hXc hVc hRes hCub P hP ?_
  -- the two identities (4.14): ∑ X_i^3 V_i = 0 and ∑ X_i V_i^m = 0 over all labels
  let xi : Fin (r + s + 2) → MvPolynomial (Fin r ⊕ Fin (s + 2)) (GaloisField 3 h) := fun j => rename Sum.inl (lin (GaloisField 3 h) (Xall j))
  let vj : Fin (r + s + 2) → MvPolynomial (Fin r ⊕ Fin (s + 2)) (GaloisField 3 h) := fun j => rename Sum.inr (lin (GaloisField 3 h) (W j))
  have hcube (j : Fin (r + s + 2)) : xi j ^ 3 = ∑ k, C (ρ k j) * X (Sum.inl k) ^ 3 := by
    simp only [xi, rename_lin]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, hXall]
  have hrel0 (k : Fin r) : ∑ j, C (ρ k j) * vj j = 0 := by
    have := sum_C_mul_rename_lin (Sum.inr : Fin (s + 2) → Fin r ⊕ Fin (s + 2)) (ρ k) W
    simp only [vj]
    rw [this, hρ k, map_zero, map_zero]
  have hI1 : ∑ j, xi j ^ 3 * vj j = 0 := by
    simp only [hcube, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    calc ∑ j, C (ρ k j) * X (Sum.inl k) ^ 3 * vj j
        = X (Sum.inl k) ^ 3 * ∑ j, C (ρ k j) * vj j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hrel0 k, mul_zero]
  have hI2 : ∑ j, xi j * vj j ^ m = 0 := by
    have hj (j : Fin (r + s + 2)) : (xi j * vj j ^ m) ^ 3 =
        ∑ k, X (Sum.inl k) ^ 3 * (C (ρ k j) * vj j ^ (3 ^ h)) := by
      rw [mul_pow, hcube, ← pow_mul, ← hq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hk (k : Fin r) : ∑ j, C (ρ k j) * vj j ^ (3 ^ h) = 0 := by
      have : ∑ j, C (ρ k j) * vj j ^ (3 ^ h) = (∑ j, C (ρ k j) * vj j) ^ (3 ^ h) := by
        rw [sum_pow_char_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, ← C_pow, galois_pow' h hh0]
      rw [this, hrel0 k, zero_pow (by positivity)]
    have hpow : (∑ j, xi j * vj j ^ m) ^ 3 = 0 := by
      rw [sum_pow_char]
      simp only [hj]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, hk k, mul_zero]
    exact pow_eq_zero_iff (by norm_num) |>.mp hpow
  have hG : ∑ i, rename Sum.inl (lin (GaloisField 3 h) (Xc i)) ^ 3 * rename Sum.inr (lin (GaloisField 3 h) (Vc i)) =
      -(xi 0 ^ 3 * vj 0) := by
    rw [Fin.sum_univ_succ] at hI1
    exact eq_neg_of_add_eq_zero_right hI1
  have hm1 : 1 ≤ m := by omega
  have hrenP : rename Sum.inr P = vj 0 ^ (m - 1) := by
    simp [P, vj, τ, map_pow]
  rw [hG, hrenP]
  have hkey : -(xi 0 ^ 3 * vj 0) * vj 0 ^ (m - 1) =
      ∑ i : Fin (r + s + 1), xi i.succ * vj i.succ ^ m * xi 0 ^ 2 := by
    rw [Fin.sum_univ_succ] at hI2
    have h2 : ∑ i : Fin (r + s + 1), xi i.succ * vj i.succ ^ m = -(xi 0 * vj 0 ^ m) :=
      eq_neg_of_add_eq_zero_right hI2
    rw [← Finset.sum_mul, h2]
    have : vj 0 * vj 0 ^ (m - 1) = vj 0 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    linear_combination (-(xi 0 ^ 3)) * this
  rw [hkey]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  refine ⟨i, lin (GaloisField 3 h) (Xall 0) ^ 2,
    map (frobenius (GaloisField 3 h) 3) (lin (GaloisField 3 h) (Vc i) ^ ((m - 3) / 3)), ?_, ?_, ?_⟩
  · simpa using (lin_isHomogeneous (Xall 0)).pow 2
  · simpa using ((lin_isHomogeneous (Vc i)).pow ((m - 3) / 3)).map (frobenius (GaloisField 3 h) 3)
  · have hexp : expand 3 (map (frobenius (GaloisField 3 h) 3) (lin (GaloisField 3 h) (Vc i) ^ ((m - 3) / 3))) =
        lin (GaloisField 3 h) (Vc i) ^ (m - 3) := by
      rw [← map_expand, map_frobenius_expand, ← pow_mul, Nat.div_mul_cancel]
      exact Nat.dvd_sub h3m (dvd_refl 3)
    rw [hexp, map_pow, map_pow]
    have hv : vj i.succ ^ m = vj i.succ ^ 3 * vj i.succ ^ (m - 3) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : 3 ≤ m)]
    change xi i.succ * vj i.succ ^ m * xi 0 ^ 2 =
      xi i.succ * vj i.succ ^ 3 * xi 0 ^ 2 * vj i.succ ^ (m - 3)
    rw [hv]
    ring

end Core

/-- The contest statement, from Proposition 4.2. -/
theorem main_of_separate
    (sep : ∀ h r s : ℕ, 3 ≤ h → r + s = 3 ^ h → 3 ^ (h - 1) + 1 ≤ r → 3 ^ (h - 1) + 1 ≤ s →
      separateInjective (GaloisField 3 h) r s (3 ^ (h - 1))) :
    ∀ h : ℕ, 3 ≤ h →
    ∀ r : ℕ, (3 ^ h + 8) / 3 < r → r + (3 ^ h + 8) / 3 < 3 ^ h + 2 →
    ∀ S : Finset (Fin r → GaloisField 3 h),
      r ≤ S.card →
      (∀ v ∈ S, v ≠ 0) →
      (∀ T ⊆ S, T.card = r →
        LinearIndepOn (GaloisField 3 h) id (T : Set (Fin r → GaloisField 3 h))) →
      S.card ≤ 3 ^ h + 1 := by
  intro h hh d hlo hhi S hdS _ hind
  classical
  have hq : 3 ^ h = 3 ^ (h - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hm9 : 9 ≤ 3 ^ (h - 1) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlow : 3 ^ (h - 1) + 3 ≤ d := by omega
  have hhigh : d ≤ 2 * 3 ^ (h - 1) + 1 := by omega
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 2 := ⟨d - 2, by omega⟩
  obtain ⟨r, hrs⟩ : ∃ r, r + s = 3 ^ h := ⟨3 ^ h - s, by omega⟩
  by_contra hbig
  rw [not_le] at hbig
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := r + s + 2) (by omega)
  let e : Fin (r + s + 2) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  let W : Fin (r + s + 2) → Fin (s + 2) → GaloisField 3 h := fun i => (e i : _)
  have hWinj : Function.Injective W := fun a b hab => e.injective (Subtype.ext hab)
  refine arc_contra h hh r s hrs (by omega)
    (sep h r s hh hrs (by omega) (by omega)) W (fun A hA => ?_)
  have hsub : A.image W ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hTS (e i).2
  obtain ⟨C, hBC, hCS, hC⟩ := Finset.exists_subsuperset_card_eq hsub
    ((Finset.card_image_le).trans hA) hdS
  have hli : LinearIndepOn (GaloisField 3 h) id ((A.image W : Finset _) : Set _) :=
    (hind C hCS hC).mono (by exact_mod_cast hBC)
  rw [Finset.coe_image] at hli
  exact (linearIndepOn_iff_image hWinj.injOn).mpr hli

end MDSAudit
-- Koszul portion

namespace MDSAudit
namespace Koszul

open Finset
variable {A E : Type*} [CommRing A]

noncomputable def gens (X : E → A) (I : Finset E) : Ideal A :=
  Ideal.span (X '' (I : Set E))

variable {X Y : E → A} {T H I J : Finset E} {u : E} {O Q : Ideal A} {R S : ℕ}

theorem gens_le : gens X I ≤ Q ↔ ∀ i ∈ I, X i ∈ Q := by
  rw [gens, Ideal.span_le]
  exact Set.image_subset_iff

theorem gen_mem (X : E → A) (h : u ∈ I) : X u ∈ gens X I :=
  gens_le.mp le_rfl u h

theorem gens_mono (X : E → A) (h : I ⊆ J) : gens X I ≤ gens X J :=
  gens_le.mpr fun _ hi => gen_mem X (h hi)

@[simp] theorem gens_empty (X : E → A) : gens X ∅ = ⊥ := by
  simp [gens]

variable [DecidableEq E]

theorem inL {f : A} (h : f ∈ O) : f ∈ O ⊔ Q := (show O ≤ O ⊔ Q from le_sup_left) h
theorem inR {f : A} (h : f ∈ Q) : f ∈ O ⊔ Q := (show Q ≤ O ⊔ Q from le_sup_right) h

theorem gens_insert (X : E → A) (i : E) (I : Finset E) :
    gens X (insert i I) = Ideal.span {X i} ⊔ gens X I := by
  simp only [gens, coe_insert, Set.image_insert_eq, Ideal.span_insert]

theorem split_single {x f : A} (h : f ∈ O ⊔ Ideal.span {x}) :
    ∃ a ∈ O, ∃ g, a + x * g = f := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨a, ha, g, e⟩

theorem mul_span {x f : A} {Z : Set A} (h : f ∈ Ideal.span Z)
    (hZ : ∀ z ∈ Z, x * z ∈ Q) : x * f ∈ Q := by
  induction h using Submodule.span_induction with
  | mem y hy => exact hZ y hy
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Q.add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul, mul_left_comm]; exact Q.mul_mem_left _ hb

noncomputable def products (X : E → A) (T : Finset E) (k : ℕ) : Ideal A :=
  Ideal.span {z | ∃ I ⊆ T, I.card = k ∧ ∏ i ∈ I, X i = z}

omit [DecidableEq E] in
theorem products_le {k : ℕ} :
    products X T k ≤ Q ↔ ∀ I ⊆ T, I.card = k → ∏ i ∈ I, X i ∈ Q := by
  rw [products, Ideal.span_le]
  exact ⟨fun h I hi hk => h ⟨I,hi,hk,rfl⟩, by
    rintro h _ ⟨I,hi,hk,rfl⟩
    exact h I hi hk⟩

theorem products_hit {k : ℕ} (hI : I ⊆ T) (h : T.card < I.card + k) :
    products X T k ≤ gens X I := by
  apply products_le.mpr
  intro J hJ hk
  have nd : ¬ Disjoint I J := by
    intro hd
    have hc := card_le_card (union_subset hI hJ)
    rw [card_union_of_disjoint hd, hk] at hc
    omega
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp nd
  exact Ideal.mem_of_dvd _ (dvd_prod_of_mem X hj) (gen_mem X hi)

def RegularOn (X : E → A) (T : Finset E) (O : Ideal A) (R : ℕ) : Prop :=
  ∀ I ⊆ T, I.card < R → ∀ i ∈ T, i ∉ I →
    ∀ g, X i * g ∈ O ⊔ gens X I → g ∈ O ⊔ gens X I

theorem regular_mod (hu : u ∉ H) (h : RegularOn X (insert u H) O (R+1)) :
    RegularOn X H (O ⊔ Ideal.span {X u}) R := by
  intro I hi hc i hit hn g
  have h' := h (insert u I) (insert_subset_insert u hi)
    (by rw [card_insert_of_notMem (mt (@hi u) hu)]; omega) i (mem_insert_of_mem hit)
    (by simp [hn, ne_of_mem_of_not_mem hit hu]) g
  rwa [gens_insert, ← sup_assoc] at h'

/-- (4.15), also modulo a base ideal. The case k = 0 allows an empty intersection. -/
theorem star {l k : ℕ} (reg : RegularOn X T O R) (hl : l < R)
    (hk : T.card + 1 = l + k) {f : A}
    (hf : ∀ I ⊆ T, I.card = l → f ∈ O ⊔ gens X I) : f ∈ O ⊔ products X T k := by
  induction T using Finset.induction_on generalizing O R l k f with
  | empty =>
    by_cases hz : l = 0
    · exact (show O ≤ O ⊔ products X ∅ k from le_sup_left)
        (by simpa using hf ∅ (by simp) hz.symm)
    · have h1 : (1 : A) ∈ products X ∅ k :=
        by simpa using (products_le (X := X) (T := ∅) (k := k)).mp le_rfl ∅ (empty_subset _) (by simp at hk ⊢; omega)
      simpa using (O ⊔ products X ∅ k).mul_mem_left f (inR h1)
  | @insert u H hu ih =>
    rw [card_insert_of_notMem hu] at hk
    rcases l with _|l
    · exact (show O ≤ O ⊔ products X (insert u H) k from le_sup_left)
        (by simpa using hf ∅ (by simp) rfl)
    rcases R with _|R
    · omega
    have hmod : f ∈ O ⊔ Ideal.span {X u} ⊔ products X H k := by
      apply ih (regular_mod hu reg) (by omega : l < R) (by omega)
      intro I hi hc
      simpa only [gens_insert, sup_assoc] using hf (insert u I) (insert_subset_insert u hi)
        (by rw [card_insert_of_notMem (mt (@hi u) hu), hc])
    rw [sup_right_comm] at hmod
    obtain ⟨a, ha, g, rfl⟩ := split_single hmod
    have sub : products X H k ≤ products X (insert u H) k :=
      products_le.mpr fun I hi hc => products_le.mp le_rfl I (hi.trans (subset_insert _ _)) hc
    apply Submodule.add_mem _ (sup_le_sup_left sub O ha)
    rcases k with _|k
    · have h1 := (products_le (X := X) (T := insert u H) (k := 0)).mp le_rfl ∅
        (empty_subset _) rfl
      rw [prod_empty] at h1
      simpa using (O ⊔ products X (insert u H) 0).mul_mem_left (X u * g) (inR h1)
    have hg : g ∈ O ⊔ products X H k := by
      apply ih (show RegularOn X H O (R+1) from fun I hi hc i hit => reg I (hi.trans (subset_insert _ _)) hc i (mem_insert_of_mem hit)) hl (by omega)
      intro I hi hc
      apply reg I (hi.trans (subset_insert _ _)) (hc ▸ hl) u (mem_insert_self _ _)
        (mt (@hi u) hu)
      have ha' : a ∈ O ⊔ gens X I :=
        sup_le_sup_left (products_hit hi (by omega)) O ha
      exact (Submodule.add_mem_iff_right _ ha').mp (hf I (hi.trans (subset_insert _ _)) hc)
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hg
    rw [mul_add]
    apply Submodule.add_mem _ (inL (O.mul_mem_left (X u) hb))
    apply inR
    apply mul_span hc
    rintro _ ⟨I,hi,he,rfl⟩
    have hn := mt (@hi u) hu
    rw [← prod_insert hn]
    exact products_le.mp le_rfl _ (insert_subset_insert u hi) (by rw [card_insert_of_notMem hn, he])

def Good (X Y : E → A) (T : Finset E) (O : Ideal A) (R : ℕ) : Prop :=
  (∀ J ⊆ T, RegularOn X T (O ⊔ gens Y J) R) ∧
  ∀ I ⊆ T, R ≤ I.card → ∀ i ∈ T, X i ∈ O ⊔ gens X I

def Pair (X Y : E → A) (T : Finset E) (O : Ideal A) (R S : ℕ) : Prop :=
  Good X Y T O R ∧ Good Y X T O S

omit [DecidableEq E] in
theorem Pair.swap (p : Pair X Y T O R S) : Pair Y X T O S R := And.symm p

theorem Pair.cut (p : Pair X Y (insert u H) O (R+1) S) (hu : u ∉ H) :
    Pair X Y H (O ⊔ Ideal.span {X u}) R S := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro J hj
    rw [sup_right_comm]
    exact regular_mod hu (p.1.1 J (hj.trans (subset_insert _ _)))
  · intro I hi hc i hit
    have h := p.1.2 (insert u I) (insert_subset_insert u hi)
      (by rw [card_insert_of_notMem (mt (@hi u) hu)]; omega) i (mem_insert_of_mem hit)
    rwa [gens_insert, ← sup_assoc] at h
  · intro I hi J hj hc i hit hn
    rw [sup_assoc O, ← gens_insert]
    exact p.2.1 (insert u I) (insert_subset_insert u hi) J (hj.trans (subset_insert _ _))
      hc i (mem_insert_of_mem hit) hn
  · intro J hj hc i hit
    exact sup_le_sup_right (show O ≤ O ⊔ Ideal.span {X u} from le_sup_left) _
      (p.2.2 J (hj.trans (subset_insert _ _)) hc i (mem_insert_of_mem hit))

theorem mix_le (_hi : I ⊆ T) :
    gens (X * Y) T ≤ gens X I ⊔ gens Y (T \ I) := by
  apply gens_le.mpr
  intro i hit
  rw [Pi.mul_apply]
  by_cases h : i ∈ I
  · exact inL (Ideal.mul_mem_right _ _ (gen_mem X h))
  · exact inR (Ideal.mul_mem_left _ _ (gen_mem Y (mem_sdiff.mpr ⟨hit,h⟩)))

theorem mul_products (p : Good X Y (insert u H) O R)
    {c : A} (hc : c ∈ products Y H R) : X u * c ∈ O ⊔ gens (X * Y) H := by
  apply mul_span hc
  rintro _ ⟨I,hi,he,rfl⟩
  have h := p.2 I (hi.trans (subset_insert _ _)) he.ge u (mem_insert_self _ _)
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
  rw [← e, add_mul]
  apply Submodule.add_mem _ (inL (Ideal.mul_mem_right _ _ ha))
  rw [mul_comm b]
  apply inR
  apply mul_span hb
  rintro _ ⟨i,hit,rfl⟩
  obtain ⟨d,hd⟩ := dvd_prod_of_mem Y (show i ∈ I from hit)
  rw [hd, show Y i * d * X i = d * (X * Y) i by rw [Pi.mul_apply]; ring]
  exact Ideal.mul_mem_left _ _ (gen_mem _ (hi hit))

/-- Lift G modulo all X's and Y u by (4.15). Choosing the lift in the product
ideal makes it vanish in every small-X prime, even without the X's. -/
theorem mix_lift (p : Pair X Y (insert u H) O R (S+1)) (hu : u ∉ H)
    (hn : H.card + 2 ≤ R + S) {g : A} (hrpos : 0 < R)
    (hg : ∀ I ⊆ H, I.card < R →
      g ∈ O ⊔ gens X I ⊔ gens Y (insert u (H \ I))) :
    ∃ c ∈ products Y H R, g - c ∈ O ⊔ gens X H ⊔ Ideal.span {Y u} := by
  by_cases hr : H.card < R
  · refine ⟨0,zero_mem _,?_⟩
    simpa [gens] using hg H (Subset.refl _) hr
  let W := O ⊔ gens X H ⊔ Ideal.span {Y u}
  have reg : RegularOn Y H W S :=
    regular_mod hu (p.2.1 H (subset_insert _ _))
  have h : g ∈ W ⊔ products Y H R := by
    apply star reg (show H.card + 1 - R < S by omega) (by omega)
    intro J hj he
    have h' := hg (H \ J) sdiff_subset (by rw [card_sdiff_of_subset hj]; omega)
    rw [Finset.sdiff_sdiff_eq_self hj, gens_insert, ← sup_assoc] at h'
    exact sup_le_sup_right (sup_le_sup_right (sup_le_sup_left
      (gens_mono X (sdiff_subset : H \ J ⊆ H)) O) _) _ h'
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨c,hc,by simpa using ha⟩

theorem mix {f : A} (p : Pair X Y T O R S) (hn : T.card + 2 ≤ R + S)
    (hf : ∀ I ⊆ T, f ∈ O ⊔ gens X I ⊔ gens Y (T \ I)) :
    f ∈ O ⊔ gens (X * Y) T := by
  induction T using Finset.induction_on generalizing O R S f with
  | empty => simpa using hf ∅ (empty_subset _)
  | @insert u H hu ih =>
    rw [card_insert_of_notMem hu] at hn
    cases R with
    | zero =>
      have h := hf (insert u H) (Subset.refl _)
      rw [Finset.sdiff_self, gens_empty, sup_bot_eq] at h
      have hsub : gens X (insert u H) ≤ O := by
        apply gens_le.mpr
        intro i hi
        simpa using p.1.2 ∅ (empty_subset _) le_rfl i hi
      exact inL ((sup_le le_rfl hsub : O ⊔ gens X (insert u H) ≤ O) h)
    | succ R =>
      cases S with
      | zero =>
        have h := hf ∅ (empty_subset _)
        rw [sdiff_empty, gens_empty, sup_bot_eq] at h
        have hsub : gens Y (insert u H) ≤ O := by
          apply gens_le.mpr
          intro i hi
          simpa using p.2.2 ∅ (empty_subset _) le_rfl i hi
        exact inL ((sup_le le_rfl hsub : O ⊔ gens Y (insert u H) ≤ O) h)
      | succ S =>
        have hmod : f ∈ O ⊔ Ideal.span {X u} ⊔ gens (X * Y) H := by
          apply ih (p.cut hu) (by omega)
          intro I hi
          have h := hf (insert u I) (insert_subset_insert u hi)
          rwa [gens_insert, ← sup_assoc, insert_sdiff_insert, sdiff_insert,
            erase_eq_of_notMem (fun hx => hu (mem_sdiff.mp hx).1)] at h
        rw [sup_right_comm] at hmod
        obtain ⟨a, ha, g, rfl⟩ := split_single hmod
        have sub : gens (X * Y) H ≤ gens (X * Y) (insert u H) := gens_mono _ (subset_insert _ _)
        have ha' := sup_le_sup_left sub O ha
        apply Submodule.add_mem _ ha'
        have hg : ∀ I ⊆ H, I.card < R+1 →
            g ∈ O ⊔ gens X I ⊔ gens Y (insert u (H \ I)) := by
          intro I hi hc
          have hi' := hi.trans (subset_insert u H)
          have hx := hf I hi'
          have hy := sup_le_sup_left (mix_le (X := X) (Y := Y) hi') O ha'
          rw [← sup_assoc] at hy
          rw [insert_sdiff_of_notMem H (mt (@hi u) hu)] at hx hy
          rw [sup_right_comm] at hx hy ⊢
          exact p.1.1 _ (insert_subset_insert u sdiff_subset) I hi' hc u
            (mem_insert_self _ _) (mt (@hi u) hu) g (by
              simpa using Submodule.sub_mem _ hx hy)
        obtain ⟨c,hc,hd⟩ := mix_lift p hu (by omega) (by omega) hg
        have hmod' : g - c ∈ O ⊔ Ideal.span {Y u} ⊔ gens (X * Y) H := by
          apply ih (p.swap.cut hu).swap (by omega)
          intro I hi
          rw [sup_right_comm O, sup_assoc (O ⊔ gens X I), ← gens_insert]
          by_cases h : I.card < R+1
          · apply Submodule.sub_mem _ (hg I hi h)
            exact inR (gens_mono Y (subset_insert _ _) (products_hit
              (sdiff_subset : H \ I ⊆ H) (by rw [card_sdiff_of_subset hi]; omega) hc))
          · rw [sup_right_comm O] at hd
            rw [gens_insert, ← sup_assoc, sup_right_comm O]
            apply inL
            refine (show O ⊔ Ideal.span {Y u} ⊔ gens X H ≤ O ⊔ Ideal.span {Y u} ⊔ gens X I from sup_le le_sup_left (gens_le.mpr ?_)) hd
            intro i hit
            rw [sup_right_comm O]
            exact inL (p.1.2 I (hi.trans (subset_insert _ _)) (le_of_not_gt h) i
              (mem_insert_of_mem hit))
        rw [sup_right_comm] at hmod'
        obtain ⟨b,hb,d,he⟩ := split_single hmod'
        rw [← sub_add_cancel g c, ← he, mul_add, mul_add, ← mul_assoc, ← Pi.mul_apply]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Ideal.mul_mem_left _ _ (sup_le_sup_left sub O hb)
        · exact inR (Ideal.mul_mem_right _ _ (gen_mem _ (mem_insert_self _ _)))
        · exact sup_le_sup_left sub O (mul_products p.1 hc)

omit [DecidableEq E] in
theorem Pair.mono (p : Pair X Y T O R S) (h : H ⊆ T) : Pair X Y H O R S := by
  have aux : ∀ {X Y : E → A} {R}, Good X Y T O R → Good X Y H O R :=
    fun q => ⟨fun I hi J hj hc i hit => q.1 I (hi.trans h) J (hj.trans h) hc i (h hit),
      fun I hi hc i hit => q.2 I (hi.trans h) hc i (h hit)⟩
  exact ⟨aux p.1,aux p.2⟩

def Pos (X : E → A) (T : Finset E) (R : ℕ) (f : A) : Prop :=
  ∀ I ⊆ T, R ≤ I.card → f ∈ gens X I

theorem mix_cancel (p : Pair X Y (insert u H) ⊥ R S) (hu : u ∉ H)
    (hn : H.card + 2 ≤ R + S) {f : A} (hx : Pos X H R f) (hy : Pos Y H S f)
    (hf : (X * Y) u * f ∈ gens (X * Y) H) : f ∈ gens (X * Y) H := by
  suffices f ∈ (⊥ : Ideal A) ⊔ gens (X * Y) H by simpa
  apply mix (p.mono (subset_insert _ _)) hn
  intro I hi
  have hj : H \ I ⊆ H := sdiff_subset
  by_cases ha : R ≤ I.card
  · exact inL (inR (hx I hi ha))
  by_cases hb : S ≤ (H \ I).card
  · exact inR (hy _ hj hb)
  have hi' := hi.trans (subset_insert u H)
  have hj' := hj.trans (subset_insert u H)
  apply p.2.1 _ hi' _ hj' (lt_of_not_ge hb) u (mem_insert_self _ _) (mt (@hj u) hu)
  rw [sup_right_comm]
  apply p.1.1 _ hj' _ hi' (lt_of_not_ge ha) u (mem_insert_self _ _) (mt (@hi u) hu)
  rw [← mul_assoc, ← Pi.mul_apply, sup_right_comm, sup_assoc]
  exact inR (mix_le hi hf)

end Koszul
namespace Koszul

open Finset
variable {A E : Type*} [CommRing A] [LinearOrder E]

abbrev Form (E A : Type*) := Finset E → A

def On (T : Finset E) (t : ℕ) (f : Form E A) : Prop :=
  ∀ I, f I ≠ 0 → I ⊆ T ∧ I.card = t

def sign (A : Type*) [CommRing A] (i : E) (I : Finset E) : A :=
  (-1 : A) ^ (I.filter (· < i)).card

noncomputable def del (i : E) : Module.End A (Form E A) where
  toFun f I := if i ∈ I then 0 else sign A i I * f (insert i I)
  map_add' f g := by ext I; simp [mul_add]; split <;> simp
  map_smul' c f := by ext I; simp [mul_left_comm]

noncomputable def put (i : E) : Module.End A (Form E A) where
  toFun f I := if i ∈ I then sign A i I * f (I.erase i) else 0
  map_add' f g := by ext I; simp [mul_add]; split <;> simp
  map_smul' c f := by ext I; simp [mul_left_comm]

variable {X Y Z : E → A} {T H I J : Finset E} {i j : E} {t R S : ℕ} {f g : Form E A}

theorem del_apply (i : E) (f : Form E A) (I : Finset E) :
    del i f I = if i ∈ I then 0 else sign A i I * f (insert i I) := rfl

theorem put_apply (i : E) (f : Form E A) (I : Finset E) :
    put i f I = if i ∈ I then sign A i I * f (I.erase i) else 0 := rfl

theorem sign_mul (i : E) (I : Finset E) (a : A) :
    sign A i I * (sign A i I * a) = a := by
  rw [← mul_assoc, sign, ← mul_pow]; simp

theorem sign_ins (i j : E) (h : j ∉ I) :
    sign A i (insert j I) = if j < i then -sign A i I else sign A i I := by
  unfold sign
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h' => h (mem_filter.mp h').1), pow_succ]; simp
  · rfl

theorem sign_erase (i j : E) (h : j ∈ I) :
    sign A i (I.erase j) = if j < i then -sign A i I else sign A i I := by
  have e := sign_ins (A := A) i j (notMem_erase j I)
  rw [insert_erase h] at e
  split <;> split at e <;> simp_all

theorem del_del (i : E) (f : Form E A) : del i (del i f) = 0 := by
  ext I
  simp [del_apply]

theorem del_anti (h : i ≠ j) (f : Form E A) : del i (del j f) = -del j (del i f) := by
  ext I
  by_cases hi : i ∈ I
  · simp [del_apply,hi]
  by_cases hj : j ∈ I
  · simp [del_apply,hj]
  simp only [del_apply, Pi.neg_apply, mem_insert, h, h.symm, hi, hj, or_self, if_false,
    sign_ins _ _ hi, sign_ins _ _ hj, insert_comm i j]
  rcases h.lt_or_gt with e|e <;> simp [e,not_lt.mpr e.le] <;> ring

theorem del_put (i : E) (f : Form E A) : del i (put i f) + put i (del i f) = f := by
  ext I
  by_cases h : i ∈ I
  · simp [del_apply,put_apply,h,sign_erase _ _ h,sign_mul]
  · simp [del_apply,put_apply,h,sign_ins _ _ h,sign_mul]

theorem del_put_anti (h : i ≠ j) (f : Form E A) : del i (put j f) = -put j (del i f) := by
  ext I
  by_cases hi : i ∈ I
  · simp [del_apply,put_apply,hi,h]
  by_cases hj : j ∈ I
  · simp only [del_apply, put_apply, Pi.neg_apply, mem_insert, mem_erase, h.symm,
      hi, hj, or_true, and_false, if_false, if_true, erase_insert_of_ne h,
      sign_ins _ _ hi, sign_erase _ _ hj]
    rcases h.lt_or_gt with e|e <;> simp [e,not_lt.mpr e.le] <;> ring
  · simp [del_apply,put_apply,h.symm,hj]

noncomputable def D (Z : E → A) (T : Finset E) : Module.End A (Form E A) :=
  ∑ i ∈ T, Z i • del i

theorem D_apply (Z : E → A) (T : Finset E) (f : Form E A) :
    D Z T f = ∑ i ∈ T, Z i • del i f := by simp [D,LinearMap.sum_apply]

theorem D_insert (Z : E → A) (h : i ∉ H) (f : Form E A) :
    D Z (insert i H) f = Z i • del i f + D Z H f := by
  rw [D_apply, sum_insert h, D_apply]

theorem D_del (Z : E → A) (T : Finset E) (i : E) (f : Form E A) :
    D Z T (del i f) = -del i (D Z T f) := by
  rw [D_apply,D_apply,map_sum,← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases h : j = i
  · subst j; simp [del_del]
  simp [del_anti h]

theorem D_put (Z : E → A) (h : i ∉ H) (f : Form E A) :
    D Z H (put i f) = -put i (D Z H f) := by
  rw [D_apply,D_apply,map_sum,← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro j hj
  simp [del_put_anti (ne_of_mem_of_not_mem hj h)]

theorem D_D (Z : E → A) (T : Finset E) (f : Form E A) :
    D Z T (D Z T f) = 0 := by
  induction T using Finset.induction_on with
  | empty => simp [D]
  | @insert i H hi ih =>
    rw [D_insert Z hi,D_insert Z hi,map_add,map_smul,del_del,map_add,map_smul,D_del,ih]
    simp

omit [LinearOrder E] in
theorem On.add (hf : On T t f) (hg : On T t g) : On T t (f + g) := by
  intro I hI
  by_cases h : f I = 0
  · exact hg I (by simpa [h] using hI)
  exact hf I h

omit [LinearOrder E] in
theorem On.sub (hf : On T t f) (hg : On T t g) : On T t (f - g) := by
  intro I hI
  by_cases h : f I = 0
  · exact hg I (by simpa [h] using hI)
  exact hf I h

omit [LinearOrder E] in
theorem On.mono (hf : On H t f) (h : H ⊆ T) : On T t f :=
  fun I hn => ⟨(hf I hn).1.trans h,(hf I hn).2⟩

theorem On.del_zero (hf : On H t f) (hi : i ∉ H) : del i f = 0 := by
  ext I
  have e : f (insert i I) = 0 := by
    by_contra hn
    exact hi ((hf _ hn).1 (mem_insert_self _ _))
  simp [del_apply,e]

theorem On.drop (hf : On (insert i H) t f) (hd : del i f = 0) : On H t f := by
  intro I hn
  have h : i ∉ I := by
    intro hi
    have e := congrFun (del_put i f) I
    simp [hd,del_apply,hi] at e
    exact hn e.symm
  exact ⟨(subset_insert_iff_of_notMem h).mp (hf _ hn).1,(hf _ hn).2⟩

theorem On.contract (hf : On (insert i H) (t+1) f) : On H t (del i f) := by
  intro I hn
  rw [del_apply] at hn
  split at hn
  · contradiction
  next h =>
    obtain ⟨hs,hc⟩ := hf _ (right_ne_zero_of_mul hn)
    rw [card_insert_of_notMem h] at hc
    exact ⟨(subset_insert_iff_of_notMem h).mp (insert_subset_iff.mp hs).2,by omega⟩

theorem On.wedge (hf : On H t f) (i : E) : On (insert i H) (t+1) (put i f) := by
  intro I hn
  rw [put_apply] at hn
  split at hn
  next h =>
    obtain ⟨hs,hc⟩ := hf _ (right_ne_zero_of_mul hn)
    exact ⟨subset_insert_iff.mpr hs,by rw [← card_erase_add_one h,hc]⟩
  · contradiction

theorem On.diff (hf : On T (t+1) f) (Z : E → A) : On T t (D Z T f) := by
  intro I hn
  rw [D_apply,Finset.sum_apply] at hn
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h' : On (insert i T) (t+1) f := hf.mono (subset_insert _ _)
  exact h'.contract I (right_ne_zero_of_mul (show Z i * del i f I ≠ 0 from h))

theorem On.zero_ext (hf : On T 0 f) (hg : On H 0 g) (e : f ∅ = g ∅) : f = g := by
  ext I
  by_cases h : I = ∅
  · rwa [h]
  have hf' : f I = 0 := Classical.byContradiction fun hn => h (card_eq_zero.mp (hf I hn).2)
  have hg' : g I = 0 := Classical.byContradiction fun hn => h (card_eq_zero.mp (hg I hn).2)
  rw [hf',hg']

theorem D_mem (Z : E → A) (T : Finset E) (f : Form E A) (I : Finset E) :
    D Z T f I ∈ gens Z T := by
  rw [D_apply,Finset.sum_apply]
  exact Submodule.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ (gen_mem Z hj)

theorem degree_zero (hf : On T 0 f) (hz : f ∅ ∈ gens Z T) :
    ∃ g, On T 1 g ∧ D Z T g = f := by
  suffices ∀ a ∈ gens Z T, ∃ g, On T 1 g ∧ D Z T g ∅ = a by
    obtain ⟨g,hg,e⟩ := this _ hz
    exact ⟨g,hg,(hg.diff Z).zero_ext hf e⟩
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    let g : Form E A := fun I => if I = {i} then 1 else 0
    refine ⟨g,?_,?_⟩
    · intro I h
      by_cases e : I = {i}
      · simp [e,show i ∈ T from hi]
      simp [g,e] at h
    · rw [D_apply,Finset.sum_apply,sum_eq_single_of_mem i hi]
      · simp [del_apply,sign,g]
      · intro j _ hj
        simp [del_apply,g,hj]
  | zero => exact ⟨0,by simp [On],by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨g,hg,eg⟩ := ha
    obtain ⟨k,hk,ek⟩ := hb
    exact ⟨g+k,hg.add hk,by simp [eg,ek]⟩
  | smul c a _ ha =>
    obtain ⟨g,hg,eg⟩ := ha
    exact ⟨c • g,fun I h => hg I (right_ne_zero_of_mul h),by simp [eg]⟩

def Positive (X Y : E → A) (T : Finset E) (R S : ℕ) (f : Form E A) : Prop :=
  ∀ I, Pos X T R (f I) ∧ Pos Y T S (f I)

theorem Positive.contract (hf : Positive X Y (insert i H) R S f) :
    Positive X Y H R S (del i f) := by
  intro I
  rw [del_apply]
  split
  · exact ⟨fun _ _ _ => zero_mem _,fun _ _ _ => zero_mem _⟩
  · exact ⟨fun J hj hc => Ideal.mul_mem_left _ _
      ((hf (insert i I)).1 J (hj.trans (subset_insert _ _)) hc),
      fun J hj hc => Ideal.mul_mem_left _ _
      ((hf (insert i I)).2 J (hj.trans (subset_insert _ _)) hc)⟩

theorem Positive.adjust (p : Pair X Y (insert i H) ⊥ R S)
    (hf : Positive X Y (insert i H) R S f) (g : Form E A) :
    Positive X Y H R S (f + D (X * Y) (insert i H) g) := by
  intro I
  have h := D_mem (X * Y) (insert i H) g I
  constructor
  · intro J hj hc
    apply Submodule.add_mem _ ((hf I).1 J (hj.trans (subset_insert _ _)) hc)
    refine (show gens (X * Y) (insert i H) ≤ gens X J from gens_le.mpr ?_) h
    intro j hit
    exact Ideal.mul_mem_right _ _ (by simpa using p.1.2 J (hj.trans (subset_insert _ _)) hc j hit)
  · intro J hj hc
    apply Submodule.add_mem _ ((hf I).2 J (hj.trans (subset_insert _ _)) hc)
    refine (show gens (X * Y) (insert i H) ≤ gens Y J from gens_le.mpr ?_) h
    intro j hit
    exact Ideal.mul_mem_left _ _ (by simpa using p.2.2 J (hj.trans (subset_insert _ _)) hc j hit)

theorem del_D_insert (Z : E → A) (hi : i ∉ H) (f : Form E A) :
    del i (D Z (insert i H) f) = -D Z H (del i f) := by
  rw [D_insert Z hi,map_add,map_smul,del_del,D_del]
  simp

/-- Lemma 4.3. Here t + 1 is the exterior degree. Only positivity in the two
families is needed, so the exactness statement works over a general ring. -/
theorem positive_exact (p : Pair X Y T ⊥ R S) (hn : T.card + 1 ≤ R + S + t)
    (hf : On T (t+1) f) (hp : Positive X Y T R S f) (hd : D (X * Y) T f = 0) :
    ∃ g, On T (t+2) g ∧ D (X * Y) T g = f := by
  induction T using Finset.induction_on generalizing t f with
  | empty =>
    refine ⟨0,by simp [On],?_⟩
    rw [map_zero]
    ext I
    by_contra h
    obtain ⟨hi,hc⟩ := hf I (Ne.symm h)
    have := card_le_card hi
    simp [hc] at this
  | @insert i H hi ih =>
    rw [card_insert_of_notMem hi] at hn
    have p' := p.mono (subset_insert i H)
    have eq : ∃ g, On H (t+1) g ∧ D (X * Y) H g = del i f := by
      cases t with
      | zero =>
        apply degree_zero hf.contract
        have hp' := hp.contract ∅
        apply mix_cancel p hi (by omega) hp'.1 hp'.2
        rw [D_insert _ hi] at hd
        have e := congrFun (eq_neg_of_add_eq_zero_left hd) ∅
        change (X * Y) i * del i f ∅ = -D (X * Y) H f ∅ at e
        rw [e]
        exact (gens (X * Y) H).neg_mem (D_mem _ _ f ∅)
      | succ t =>
        apply ih p' (by omega) hf.contract hp.contract
        have h := del_D_insert (X * Y) hi f
        simpa [hd] using h.symm
    obtain ⟨g,hg,eg⟩ := eq
    have ep : del i (put i g) = g := by simpa [hg.del_zero hi] using del_put i g
    let k := f + D (X * Y) (insert i H) (put i g)
    have ek : del i k = 0 := by
      unfold k
      rw [map_add,del_D_insert _ hi,ep,eg,add_neg_cancel]
    have hk : On H (t+1) k := (hf.add ((hg.wedge i).diff _)).drop ek
    have hdk : D (X * Y) H k = 0 := by
      have hz : D (X * Y) (insert i H) k = 0 := by simp only [k,map_add,hd,D_D,add_zero]
      rwa [D_insert _ hi,ek,smul_zero,zero_add] at hz
    obtain ⟨q,hq,eq⟩ := ih p' (by omega) hk (hp.adjust p _) hdk
    refine ⟨q - put i g,(hq.mono (subset_insert _ _)).sub (hg.wedge i),?_⟩
    rw [map_sub,D_insert _ hi,hq.del_zero hi,smul_zero,zero_add,eq]
    exact add_sub_cancel_right _ _

end Koszul

namespace Koszul

open Finset
variable {K A E : Type*} [Field K] [CommRing A] [Algebra K A] {R S : ℕ}
variable {L : (Fin R → K) →ₗ[K] A} {M : (Fin S → K) →ₗ[K] A}
variable {x : E → Fin R → K} {y : E → Fin S → K} {T I J : Finset E}

/-- Two disjoint blocks of polynomial variables, described by their linear forms. -/
structure Blocks (L : (Fin R → K) →ₗ[K] A) (M : (Fin S → K) →ₗ[K] A) : Prop where
  left : Function.Injective L
  right : Function.Injective M
  subst : ∀ (p : Module.End K (Fin R → K)) (q : Module.End K (Fin S → K)),
    ∃ e : A →ₐ[K] A, (∀ v, e (L v) = L (p v)) ∧ (∀ w, e (M w) = M (q w))
  ext : ∀ (O : Ideal A) (e : A →ₐ[K] A), (∀ v, L v - e (L v) ∈ O) →
    (∀ w, M w - e (M w) ∈ O) → ∀ z, z - e z ∈ O

theorem Blocks.swap (b : Blocks L M) : Blocks M L := by
  refine ⟨b.right,b.left,?_,fun O e h k => b.ext O e k h⟩
  intro p q
  obtain ⟨e,he,ke⟩ := b.subst q p
  exact ⟨e,ke,he⟩

def Arc (x : E → Fin R → K) (T : Finset E) : Prop :=
  ∀ I ⊆ T, I.card ≤ R → LinearIndepOn K x (I : Set E)

theorem span_gens {v : Fin R → K} (h : v ∈ Submodule.span K (x '' (I : Set E))) :
    L v ∈ gens (L ∘ x) I := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,rfl⟩ := hz
    exact gen_mem (L ∘ x) hi
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    rw [map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hb

theorem Arc.spans (h : Arc x T) (hi : I ⊆ T) (hc : R ≤ I.card) (v : Fin R → K) :
    L v ∈ gens (L ∘ x) I := by
  obtain ⟨J,hj,he⟩ := exists_subset_card_eq hc
  apply gens_mono _ hj
  apply span_gens
  have hli := (h J (hj.trans hi) he.le).linearIndependent
  have ht := hli.span_eq_top_of_card_eq_finrank' (by simp [he])
  rw [← Set.range_domRestrict]
  exact (show Submodule.span K (Set.range ((J : Set E).domRestrict x)) = ⊤ from ht).symm ▸
    (Submodule.mem_top : v ∈ (⊤ : Submodule K (Fin R → K)))

theorem Blocks.project (b : Blocks L M) (x : E → Fin R → K) (y : E → Fin S → K)
    (I J : Finset E) :
    ∃ e : A →ₐ[K] A, RingHom.ker e = gens (L ∘ x) I ⊔ gens (M ∘ y) J ∧
      ∀ v, e (L v) = 0 ↔ v ∈ Submodule.span K (x '' (I : Set E)) := by
  let P := Submodule.span K (x '' (I : Set E))
  let Q := Submodule.span K (y '' (J : Set E))
  obtain ⟨U,hu⟩ := P.exists_isCompl
  obtain ⟨V,hv⟩ := Q.exists_isCompl
  obtain ⟨e,hl,hm⟩ := b.subst (U.projection P hu.symm) (V.projection Q hv.symm)
  have kl : ∀ v, e (L v) = 0 ↔ v ∈ P := by
    intro v
    rw [hl, map_eq_zero_iff _ b.left, ← LinearMap.mem_ker, Submodule.ker_projection]
  have km : ∀ w, e (M w) = 0 ↔ w ∈ Q := by
    intro w
    rw [hm, map_eq_zero_iff _ b.right, ← LinearMap.mem_ker, Submodule.ker_projection]
  refine ⟨e,le_antisymm ?_ (sup_le (gens_le.mpr ?_) (gens_le.mpr ?_)),kl⟩
  · have h := b.ext (gens (L ∘ x) I ⊔ gens (M ∘ y) J) e
      (fun v => by rw [hl, ← map_sub]; exact inL (span_gens (Submodule.sub_projection_mem hu.symm v)))
      (fun w => by rw [hm, ← map_sub]; exact inR (span_gens (Submodule.sub_projection_mem hv.symm w)))
    intro z hz
    simpa [RingHom.mem_ker.mp hz] using h z
  · exact fun i hi => RingHom.mem_ker.mpr ((kl _).mpr (Submodule.subset_span ⟨i,hi,rfl⟩))
  · exact fun i hi => RingHom.mem_ker.mpr ((km _).mpr (Submodule.subset_span ⟨i,hi,rfl⟩))

variable [DecidableEq E] [IsDomain A]

theorem Blocks.good (b : Blocks L M) (h : Arc x T) (y : E → Fin S → K) :
    Good (L ∘ x) (M ∘ y) T ⊥ R := by
  refine ⟨?_,fun I hi hc i _ => inR (h.spans hi hc (x i))⟩
  intro J _ I hi hc i hit hn g
  obtain ⟨e,he,hv⟩ := b.project x y I J
  rw [bot_sup_eq,sup_comm,← he,RingHom.mem_ker,map_mul,RingHom.mem_ker]
  have hli := h (insert i I) (insert_subset_iff.mpr ⟨hit,hi⟩)
    (by rw [card_insert_of_notMem hn]; omega)
  rw [coe_insert] at hli
  exact fun hmul => (mul_eq_zero.mp hmul).resolve_left
    (fun hh => hli.notMem_span_of_insert hn ((hv _).mp hh))

theorem Blocks.pair (b : Blocks L M) (h : Arc x T) (k : Arc y T) :
    Pair (L ∘ x) (M ∘ y) T ⊥ R S :=
  ⟨b.good h y,b.swap.good k x⟩

end Koszul

namespace Koszul
open MvPolynomial Finset
variable {K E σ : Type*} [Field K] {R S : ℕ}

noncomputable def block (K : Type*) [Field K] (ι : Fin R → σ) :
    (Fin R → K) →ₗ[K] MvPolynomial σ K :=
  (rename ι).toLinearMap.comp (lin K)

theorem block_apply (ι : Fin R → σ) (v : Fin R → K) :
    block K ι v = ∑ j, C (v j) * X (ι j) := rename_lin ι v

theorem block_basis (ι : Fin R → σ) (j : Fin R) :
    block K ι (Pi.basisFun K _ j) = X (ι j) := by
  rw [block_apply,Pi.basisFun_apply,sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem block_inj (ι : Fin R → σ) (hi : Function.Injective ι) :
    Function.Injective (block K ι) := by
  intro a b h
  have e : lin K a = lin K b := rename_injective ι hi h
  ext i
  rw [← coeff_lin a i, ← coeff_lin b i,e]

theorem block_subst (ι : Fin R → σ) (p : Module.End K (Fin R → K))
    (e : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (h : ∀ j, e (X (ι j)) = block K ι (p (Pi.basisFun K _ j))) (v : Fin R → K) :
    e (block K ι v) = block K ι (p v) := by
  conv_lhs => rw [← (Pi.basisFun K _).sum_repr v]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr v]
  simp only [map_sum,map_smul,block_basis,h]

abbrev Poly (K : Type*) [Field K] (R S : ℕ) := MvPolynomial (Fin R ⊕ Fin S) K

theorem poly_blocks (K : Type*) [Field K] (R S : ℕ) :
    Blocks (block K (Sum.inl : Fin R → Fin R ⊕ Fin S)) (block K Sum.inr) := by
  refine ⟨block_inj _ Sum.inl_injective,block_inj _ Sum.inr_injective,?_,?_⟩
  · intro p q
    let a : Fin R ⊕ Fin S → Poly K R S := Sum.elim
      (fun i => block K Sum.inl (p (Pi.basisFun K _ i)))
      (fun i => block K Sum.inr (q (Pi.basisFun K _ i)))
    exact ⟨aeval a,block_subst _ _ _ (fun j => aeval_X a (Sum.inl j)),
      block_subst _ _ _ (fun j => aeval_X a (Sum.inr j))⟩
  · intro O e h k z
    let π := Ideal.Quotient.mkₐ K O
    have eq : π = π.comp e := by
      apply MvPolynomial.algHom_ext
      intro i
      apply Ideal.Quotient.eq.mpr
      change X i - e (X i) ∈ O
      cases i with
      | inl i => simpa only [block_basis] using h (Pi.basisFun K _ i)
      | inr i => simpa only [block_basis] using k (Pi.basisFun K _ i)
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq z)

section Grading
variable {M : Type*} [AddCancelCommMonoid M] {w : σ → M} {a b : M}
variable {p q : MvPolynomial σ K}

theorem weighted_mul [DecidableEq M] (hp : IsWeightedHomogeneous w p a)
    (q : MvPolynomial σ K) (b : M) :
    weightedHomogeneousComponent w (a+b) (p*q) =
      p * weightedHomogeneousComponent w b q := by
  rw [q.as_sum,mul_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  have h := isWeightedHomogeneous_monomial w d (coeff d q) rfl
  rw [weightedHomogeneousComponent_of_mem (hp.mul h),weightedHomogeneousComponent_of_mem h]
  simp [mul_ite]

theorem weighted_component [DecidableEq M] (q : MvPolynomial σ K) (w : σ → M) (b : M) :
    IsWeightedHomogeneous w (weightedHomogeneousComponent w b q) b := by
  intro d hd
  rw [coeff_weightedHomogeneousComponent] at hd
  split at hd
  · assumption
  · contradiction

theorem weighted_span {O : Ideal (MvPolynomial σ K)} (hp : IsWeightedHomogeneous w p a)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d = a → ∃ i ∈ d.support, X i ∈ O) : p ∈ O := by
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro d hd
  obtain ⟨i,hi,hO⟩ := h d (hp (mem_support_iff.mp hd))
  exact Ideal.mem_of_dvd _ (X_dvd_monomial.mpr (Or.inr (Finsupp.mem_support_iff.mp hi))) hO

def Gr (w : σ → M) (a : M) (f : Form E (MvPolynomial σ K)) : Prop :=
  ∀ I, IsWeightedHomogeneous w (f I) a

noncomputable def part (w : σ → M) (a : M) (f : Form E (MvPolynomial σ K)) :
    Form E (MvPolynomial σ K) := fun I => weightedHomogeneousComponent w a (f I)

variable {T : Finset E} {f : Form E (MvPolynomial σ K)} {t : ℕ}

theorem On.part (hf : On T t f) (w : σ → M) (a : M) : On T t (part w a f) := by
  intro I h
  exact hf I fun hz => h (by simp [Koszul.part,hz])

theorem gr_part [DecidableEq M] (w : σ → M) (a : M) (f : Form E (MvPolynomial σ K)) :
    Gr w a (part w a f) := fun _ => weighted_component _ _ _

theorem Gr.part_eq (hf : Gr w a f) : part w a f = f :=
  funext fun I => (hf I).weightedHomogeneousComponent_same

variable [LinearOrder E]

theorem sign_gr (K : Type*) [Field K] (w : σ → M) (i : E) (I : Finset E) :
    IsWeightedHomogeneous w (sign (MvPolynomial σ K) i I) 0 := by
  have h := (isWeightedHomogeneous_C w (1 : K)).neg.pow (I.filter (· < i)).card
  simpa [sign] using h

theorem part_D [DecidableEq M] {Z : E → MvPolynomial σ K}
    (hz : ∀ i ∈ T, IsWeightedHomogeneous w (Z i) a) (b : M)
    (f : Form E (MvPolynomial σ K)) :
    part w (a+b) (D Z T f) = D Z T (part w b f) := by
  ext I : 1
  simp only [part,D_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [weighted_mul (hz i hi),del_apply,del_apply]
  split
  · rw [map_zero]
  · rw [show b = 0 + b from (zero_add _).symm, weighted_mul (sign_gr K w i I)]
    simp [part]

theorem Gr.diff {Z : E → MvPolynomial σ K} (hf : Gr w b f)
    (hz : ∀ i ∈ T, IsWeightedHomogeneous w (Z i) a) : Gr w (a+b) (D Z T f) := by
  intro I
  rw [D_apply, Finset.sum_apply]
  apply IsWeightedHomogeneous.sum
  intro i hi
  rw [Pi.smul_apply,smul_eq_mul]
  apply (hz i hi).mul
  rw [del_apply]
  split
  · exact isWeightedHomogeneous_zero _ _ _
  · simpa using (sign_gr K w i I).mul (hf (insert i I))

end Grading

def bi (R S : ℕ) : Fin R ⊕ Fin S → ℤ × ℤ := Sum.elim (fun _ => (1,0)) (fun _ => (0,1))

theorem block_gr {M : Type*} [AddCommMonoid M] {w : σ → M} {a : M}
    {ι : Fin R → σ} (h : ∀ i, w (ι i) = a) (v : Fin R → K) :
    IsWeightedHomogeneous w (block K ι v) a := by
  rw [block_apply]
  apply IsWeightedHomogeneous.sum
  intro i _
  simpa [h] using (isWeightedHomogeneous_C w (v i)).mul (isWeightedHomogeneous_X K w (ι i))

variable {x : E → Fin R → K} {y : E → Fin S → K} {T : Finset E}
variable {f : Form E (Poly K R S)} {t : ℕ} {a b : ℤ}

noncomputable abbrev leftX (x : E → Fin R → K) (S : ℕ) : E → Poly K R S :=
  block K Sum.inl ∘ x
noncomputable abbrev rightY (R : ℕ) (y : E → Fin S → K) : E → Poly K R S :=
  block K Sum.inr ∘ y

theorem gr_pos (hx : Arc x T) (hy : Arc y T) (hf : Gr (bi R S) (a,b) f)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Positive (leftX x S) (rightY R y) T R S f := by
  intro I
  constructor
  · intro J hj hc
    apply weighted_span (hf I)
    intro d hd
    rw [Finsupp.weight_apply,Finsupp.sum] at hd
    have h := congrArg Prod.fst hd
    rw [Prod.fst_sum] at h
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne ha)
    refine ⟨i,hi,?_⟩
    cases i with
    | inl i =>
      rw [← block_basis (K := K) Sum.inl i]
      exact hx.spans hj hc _
    | inr i => simp [bi] at hn
  · intro J hj hc
    apply weighted_span (hf I)
    intro d hd
    rw [Finsupp.weight_apply,Finsupp.sum] at hd
    have h := congrArg Prod.snd hd
    rw [Prod.snd_sum] at h
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne hb)
    refine ⟨i,hi,?_⟩
    cases i with
    | inr i =>
      rw [← block_basis (K := K) Sum.inr i]
      exact hy.spans hj hc _
    | inl i => simp [bi] at hn

theorem xy_gr (x : E → Fin R → K) (y : E → Fin S → K) (i : E) :
    IsWeightedHomogeneous (bi R S) ((leftX x S * rightY R y) i) (1,1) := by
  have h := block_gr (K := K) (w := bi R S) (ι := Sum.inl) (a := (1,0)) (fun _ => rfl) (x i)
  have k := block_gr (K := K) (w := bi R S) (ι := Sum.inr) (a := (0,1)) (fun _ => rfl) (y i)
  exact h.mul k

variable [LinearOrder E]

/-- Lemma 4.3 with disjoint polynomial blocks and a bihomogeneous primitive. -/
theorem poly_positive (hx : Arc x T) (hy : Arc y T) (hn : T.card + 1 ≤ R + S + t)
    (hf : On T (t+1) f) (hgr : Gr (bi R S) (a,b) f) (ha : 0 < a) (hb : 0 < b)
    (hd : D (leftX x S * rightY R y) T f = 0) :
    ∃ g, On T (t+2) g ∧ Gr (bi R S) (a-1,b-1) g ∧ D (leftX x S * rightY R y) T g = f := by
  obtain ⟨g,hg,eg⟩ := positive_exact ((poly_blocks K R S).pair hx hy) hn hf
    (gr_pos hx hy hgr ha.ne' hb.ne') hd
  refine ⟨part _ _ g,hg.part _ _,gr_part _ _ _,?_⟩
  rw [← part_D (fun i _ => xy_gr x y i),eg,
    show ((1,1) : ℤ × ℤ) + (a-1,b-1) = (a,b) by ext <;> simp]
  exact hgr.part_eq

end Koszul

namespace Koszul
open Finset
variable {A E : Type*} [CommRing A] [LinearOrder E] {Z X : E → A}
variable {T I H : Finset E} {i j : E} {f g : Form E A} {t R : ℕ} {O : Ideal A}

theorem put_put (i : E) (f : Form E A) : put i (put i f) = 0 := by
  ext I
  simp [put_apply]

theorem put_anti (h : i ≠ j) (f : Form E A) : put i (put j f) = -put j (put i f) := by
  ext I
  by_cases hi : i ∈ I
  · by_cases hj : j ∈ I
    · simp only [put_apply,Pi.neg_apply,hi,hj,mem_erase,
        if_true,sign_erase _ _ hi,sign_erase _ _ hj,erase_right_comm]
      rcases h.lt_or_gt with e|e <;> simp [h,h.symm,e,not_lt.mpr e.le] <;> ring
    · simp [put_apply,hj]
  · simp [put_apply,hi]

noncomputable def W (Z : E → A) (T : Finset E) : Module.End A (Form E A) :=
  ∑ i ∈ T, Z i • put i

theorem W_apply (Z : E → A) (T : Finset E) (f : Form E A) :
    W Z T f = ∑ i ∈ T, Z i • put i f := by simp [W,LinearMap.sum_apply]

theorem W_insert (Z : E → A) (h : i ∉ H) (f : Form E A) :
    W Z (insert i H) f = Z i • put i f + W Z H f := by
  rw [W_apply, sum_insert h, W_apply]

theorem W_put (Z : E → A) (T : Finset E) (i : E) (f : Form E A) :
    W Z T (put i f) = -put i (W Z T f) := by
  rw [W_apply,W_apply,map_sum,← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro j _
  by_cases h : j = i
  · subst j; simp [put_put]
  simp [put_anti h]

theorem W_W (Z : E → A) (T : Finset E) (f : Form E A) :
    W Z T (W Z T f) = 0 := by
  induction T using Finset.induction_on with
  | empty => simp [W]
  | @insert i H hi ih =>
    rw [W_insert Z hi,W_insert Z hi,map_add,map_smul,put_put,map_add,map_smul,W_put,ih]
    simp

theorem del_W (Z : E → A) (hit : i ∈ T) (f : Form E A) :
    del i (W Z T f) + W Z T (del i f) = Z i • f := by
  rw [W_apply,W_apply,map_sum,← sum_add_distrib,sum_eq_single_of_mem i hit]
  · rw [map_smul,← smul_add,del_put]
  · intro j _ hj
    simp [del_put_anti hj.symm]

theorem D_W (X Z : E → A) (T : Finset E) (f : Form E A) :
    D X T (W Z T f) + W Z T (D X T f) = (∑ i ∈ T, X i * Z i) • f := by
  rw [D_apply,D_apply,map_sum,← sum_add_distrib,Finset.sum_smul]
  refine sum_congr rfl ?_
  intro i hi
  rw [map_smul,← smul_add,del_W _ hi,mul_smul]

theorem On.wmul (hf : On T t f) (Z : E → A) : On T (t+1) (W Z T f) := by
  intro I hn
  rw [W_apply,Finset.sum_apply] at hn
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hs := hf.wedge i
  rw [insert_eq_of_mem hi] at hs
  exact hs I (right_ne_zero_of_mul (show Z i * put i f I ≠ 0 from h))

def ModZero (O : Ideal A) (f : Form E A) : Prop := ∀ I, f I ∈ O

omit [LinearOrder E] in
theorem ModZero.add (hf : ModZero O f) (hg : ModZero O g) : ModZero O (f+g) :=
  fun I => O.add_mem (hf I) (hg I)

omit [LinearOrder E] in
theorem ModZero.sub (hf : ModZero O f) (hg : ModZero O g) : ModZero O (f-g) :=
  fun I => O.sub_mem (hf I) (hg I)

theorem ModZero.contract (hf : ModZero O f) (i : E) : ModZero O (del i f) := by
  intro I
  rw [del_apply]
  split
  · exact zero_mem _
  · exact O.mul_mem_left _ (hf _)

theorem ModZero.wmul (hf : ModZero O f) (Z : E → A) (T : Finset E) :
    ModZero O (W Z T f) := by
  intro I
  rw [W_apply,Finset.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,put_apply]
  apply O.mul_mem_left
  split
  · exact O.mul_mem_left _ (hf _)
  · exact zero_mem _

omit [LinearOrder E] in
theorem regular_square_aux {x y : A} (hx : ∀ z, x*z ∈ O → z ∈ O)
    (hy : ∀ z, y*z ∈ O ⊔ Ideal.span {x} → z ∈ O ⊔ Ideal.span {x})
    (z : A) (hz : y*z ∈ O ⊔ Ideal.span {x^2}) : z ∈ O ⊔ Ideal.span {x^2} := by
  have sub : Ideal.span {x^2} ≤ Ideal.span {x} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_pow_self x (by decide)))
  obtain ⟨a,ha,b,rfl⟩ := split_single (hy z (sup_le_sup_left sub O hz))
  obtain ⟨c,hc,d,he⟩ := split_single hz
  have e : x * (y*b - x*d) = c - y*a := by
    linear_combination -he
  have hb := hx _ (e.symm ▸ O.sub_mem hc (O.mul_mem_left y ha) :
    x * (y*b - x*d) ∈ O)
  have hb' : y*b ∈ O ⊔ Ideal.span {x} := by
    exact Submodule.mem_sup.mpr ⟨_,hb,x*d,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
      sub_add_cancel _ _⟩
  obtain ⟨k,hk,l,rfl⟩ := split_single (hy _ hb')
  rw [mul_add, ← add_assoc, ← mul_assoc, ← sq]
  exact Submodule.mem_sup.mpr ⟨_,O.add_mem ha (O.mul_mem_left x hk),_,
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),rfl⟩

theorem regular_square_mod (hi : i ∉ H) (h : RegularOn X (insert i H) O (R+1)) :
    RegularOn X H (O ⊔ Ideal.span {X i ^ 2}) R := by
  intro J hj hc j hit hn
  rw [sup_right_comm]
  have hy := regular_mod hi h J hj hc j hit hn
  rw [sup_right_comm] at hy
  exact regular_square_aux
    (h J (hj.trans (subset_insert _ _)) (by omega) i (mem_insert_self _ _) (mt (@hj i) hi)) hy

omit [LinearOrder E] in
theorem regular_square_cancel (h : RegularOn X T O (R+1)) (hi : i ∈ T)
    (f : Form E A) (hf : ModZero O (X i ^ 2 • f)) : ModZero O f := by
  have hx := h ∅ (empty_subset _) (by simp) i hi (notMem_empty _)
  rw [gens_empty,sup_bot_eq] at hx
  intro I
  apply hx
  apply hx
  rw [← mul_assoc,← sq]
  exact hf I

omit [LinearOrder E] in
theorem ModZero.split {z : A} (hf : ModZero (O ⊔ Ideal.span {z}) f) :
    ∃ g, ModZero O (f - z • g) := by
  have aux : ∀ I, ∃ a, f I - z*a ∈ O := by
    intro I
    obtain ⟨b,hb,a,ha⟩ := split_single (hf I)
    exact ⟨a,by rw [← ha,add_sub_cancel_right]; exact hb⟩
  choose g hg using aux
  exact ⟨g,hg⟩

theorem wedge_exact_mod (hr : RegularOn X T O R) (hn : R ≤ T.card)
    (ht : t < R) (hf : On T t f) (hd : ModZero O (W (X^2) T f)) :
    ∃ g, ModZero O (f - W (X^2) T g) := by
  induction t generalizing R T O f with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (ht.trans_le hn)
    have h : del i f = 0 := by
      ext I
      have h0 : f (insert i I) = 0 := by
        by_contra he
        exact (card_pos.mpr (insert_nonempty _ _)).ne' (hf _ he).2
      simp [del_apply,h0]
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero]
    cases R with
    | zero => omega
    | succ r =>
      apply regular_square_cancel hr hi
      have e := del_W (X^2) hi f
      rw [h,map_zero,add_zero,Pi.pow_apply] at e
      rw [← e]
      exact hd.contract i
  | succ t ih =>
    cases R with
    | zero => omega
    | succ r =>
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
      let H := T.erase i
      have hi' : i ∉ H := notMem_erase _ _
      have eq : insert i H = T := insert_erase hi
      have hreg := regular_square_mod hi' (show RegularOn X (insert i H) O (r+1) by rwa [eq])
      have hdel : On H t (del i f) :=
        On.contract (show On (insert i H) (t+1) f by rwa [eq])
      have hstep := del_W (X^2) hi f
      rw [Pi.pow_apply] at hstep
      have hI : ModZero (O ⊔ Ideal.span {X i ^ 2}) (W (X^2) H (del i f)) := by
        have e : W (X^2) H (del i f) =
            X i ^ 2 • (f - put i (del i f)) - del i (W (X^2) T f) := by
          have ee := W_insert (X^2) hi' (del i f)
          rw [eq, Pi.pow_apply] at ee
          rw [smul_sub,← hstep,ee]
          abel
        rw [e]
        intro I
        exact Submodule.sub_mem _ (inR (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
          (inL (hd.contract i I))
      obtain ⟨c,hc⟩ := ih hreg (by unfold H; rw [card_erase_of_mem hi]; omega)
        (by omega) hdel hI
      obtain ⟨g,hg⟩ := hc.split
      let d := g - put i c
      have he : ModZero O (del i f - W (X^2) T c - X i^2 • d) := by
        have e := W_insert (X^2) hi' c
        rw [eq,Pi.pow_apply] at e
        unfold d
        rw [e,smul_sub,show del i f - (X i^2 • put i c + W (X^2) H c) -
          (X i^2 • g - X i^2 • put i c) = del i f - W (X^2) H c - X i^2 • g by abel]
        exact hg
      refine ⟨d,regular_square_cancel hr hi _ ?_⟩
      have hz := (hd.contract i).add (he.wmul (X^2) T)
      rwa [map_sub,map_sub,W_W,sub_zero,map_smul,← add_sub_assoc,hstep,← smul_sub] at hz

def PredOn (T : Finset E) (t : ℕ) (g : Form E A) : Prop :=
  ∀ I, g I ≠ 0 → I ⊆ T ∧ I.card + 1 = t

theorem wedge_exact (hr : RegularOn X T ⊥ R) (hn : R ≤ T.card)
    (ht : t < R) (hf : On T t f) (hd : W (X^2) T f = 0) :
    ∃ g, PredOn T t g ∧ W (X^2) T g = f := by
  obtain ⟨g,hg⟩ := wedge_exact_mod hr hn ht hf (by simp [ModZero,hd])
  let k : Form E A := fun I => if I ⊆ T ∧ I.card+1 = t then g I else 0
  refine ⟨k,fun I h => by by_contra he; simp [k,he] at h,?_⟩
  ext I
  by_cases h : I ⊆ T ∧ I.card = t
  · have e : W (X^2) T g I = f I := by
      exact (sub_eq_zero.mp (show f I - W (X^2) T g I = 0 from (Submodule.mem_bot _).mp (hg I))).symm
    rw [← e, W_apply, W_apply, Finset.sum_apply, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · simp only [Pi.smul_apply,put_apply,k,if_pos hi,if_pos (And.intro ((erase_subset i I).trans h.1) ((card_erase_add_one hi).trans h.2))]
    simp [put_apply,hi]
  · have hz : f I = 0 := Classical.byContradiction fun he => h (hf _ he)
    rw [hz,W_apply,Finset.sum_apply]
    apply sum_eq_zero
    intro i hi
    by_cases hit : i ∈ I
    · have hk : ¬ (I.erase i ⊆ T ∧ (I.erase i).card + 1 = t) := by
        rwa [erase_subset_iff_of_mem hi,card_erase_add_one hit]
      simp only [Pi.smul_apply,put_apply,k,if_pos hit,if_neg hk,mul_zero,smul_zero]
    simp [put_apply,hit]

open MvPolynomial

theorem part_W {K σ M : Type*} [Field K] [AddCancelCommMonoid M] [DecidableEq M]
    {w : σ → M} {a : M} {Z : E → MvPolynomial σ K}
    (hz : ∀ i ∈ T, IsWeightedHomogeneous w (Z i) a) (b : M)
    (f : Form E (MvPolynomial σ K)) :
    part w (a+b) (W Z T f) = W Z T (part w b f) := by
  ext I : 1
  simp only [part,W_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [weighted_mul (hz i hi),put_apply,put_apply]
  split
  · rw [show b = 0 + b from (zero_add _).symm, weighted_mul (sign_gr K w i I)]
    simp [part]
  · rw [map_zero]

variable {K : Type*} [Field K] {S : ℕ} {x : E → Fin R → K} {y : E → Fin S → K}
variable {a b : ℤ}

omit [LinearOrder E] in
theorem sq_gr (x : E → Fin R → K) (S : ℕ) (i : E) :
    IsWeightedHomogeneous (bi R S) ((leftX x S ^ 2) i) (2,0) :=
  (block_gr (K := K) (w := bi R S) (ι := Sum.inl) (a := (1,0)) (fun _ => rfl) (x i)).pow 2

/-- Lemma 4.4(1), including zero exterior degree. -/
theorem poly_wedge (hx : Arc x T) (hn : R ≤ T.card) (ht : t < R)
    {f : Form E (Poly K R S)} (hf : On T t f) (hgr : Gr (bi R S) (a,b) f)
    (hd : W (leftX x S ^ 2) T f = 0) :
    ∃ g, PredOn T t g ∧ Gr (bi R S) (a-2,b) g ∧ W (leftX x S ^ 2) T g = f := by
  have hr := ((poly_blocks K R S).good hx 0).1 ∅ (empty_subset _)
  rw [gens_empty,sup_bot_eq] at hr
  obtain ⟨g,hg,e⟩ := wedge_exact hr hn ht hf hd
  refine ⟨part _ _ g,?_,gr_part _ _ _,?_⟩
  · intro I h
    exact hg I fun hz => h (by simp [part,hz])
  · rw [← part_W (fun i _ => sq_gr x S i), e,
      show ((2,0) : ℤ × ℤ) + (a-2,b) = (a,b) by ext <;> simp]
    exact hgr.part_eq

section Pure

omit [LinearOrder E] in
theorem bi_nonneg {d : (Fin R ⊕ Fin S) →₀ ℕ} (hd : Finsupp.weight (bi R S) d = (a,b)) :
    0 ≤ a ∧ 0 ≤ b := by
  rw [Finsupp.weight_apply,Finsupp.sum] at hd
  constructor
  · have h := congrArg Prod.fst hd
    rw [Prod.fst_sum] at h
    change _ = a at h
    rw [← h]
    apply sum_nonneg
    intro i _
    cases i <;> simp [bi]
  · have h := congrArg Prod.snd hd
    rw [Prod.snd_sum] at h
    change _ = b at h
    rw [← h]
    apply sum_nonneg
    intro i _
    cases i <;> simp [bi]

omit [LinearOrder E] in
theorem bi_zero {p : Poly K R S} (hp : IsWeightedHomogeneous (bi R S) p (a,b))
    (h : a < 0 ∨ b < 0) : p = 0 := by
  ext d
  rw [coeff_zero]
  exact hp.coeff_eq_zero d fun he => by have := bi_nonneg he; omega

omit [LinearOrder E] in
theorem span_part {P : Set (Poly K R S)} {p : Poly K R S}
    (h : p ∈ Ideal.span P) (a : ℤ × ℤ) {m : ℤ × ℤ}
    (hg : ∀ z ∈ P, IsWeightedHomogeneous (bi R S) z m) :
    weightedHomogeneousComponent (bi R S) a p ∈ Ideal.span P ∧
      ((a.1 < m.1 ∨ a.2 < m.2) → weightedHomogeneousComponent (bi R S) a p = 0) := by
  have aux : ∀ q : Poly K R S, weightedHomogeneousComponent (bi R S) a (q*p) ∈ Ideal.span P ∧
      ((a.1 < m.1 ∨ a.2 < m.2) → weightedHomogeneousComponent (bi R S) a (q*p) = 0) := by
    induction h using Submodule.span_induction with
    | mem z hz =>
      intro q
      rw [mul_comm q,show a = m + (a-m) by abel, weighted_mul (hg _ hz)]
      refine ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span hz),?_⟩
      intro hn
      have he : weightedHomogeneousComponent (bi R S) (a-m) q = 0 := by
        exact bi_zero (a := a.1-m.1) (b := a.2-m.2) (weighted_component _ _ _) (by simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hn; omega)
      rw [he,mul_zero]
    | zero => simp
    | add z w _ _ hz hw =>
      intro q
      rw [mul_add,map_add]
      exact ⟨Submodule.add_mem _ (hz q).1 (hw q).1,fun hn =>
        by rw [(hz q).2 hn,(hw q).2 hn,add_zero]⟩
    | smul c z _ hz =>
      intro q
      rw [smul_eq_mul,← mul_assoc]
      exact hz _
  simpa using aux 1

omit [LinearOrder E] in
theorem remove_right {p : Poly K R S} {J B : Finset E}
    (h : p ∈ gens (leftX x S) J ⊔ gens (rightY R y) B)
    (hp : IsWeightedHomogeneous (bi R S) p (a,0)) : p ∈ gens (leftX x S) J := by
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp h
  have h1 := span_part hu (a,0) (m := (1,0)) (by
    rintro _ ⟨i,_,rfl⟩
    exact block_gr (ι := Sum.inl) (fun _ => rfl) (x i))
  have h2 := span_part hv (a,0) (m := (0,1)) (by
    rintro _ ⟨i,_,rfl⟩
    exact block_gr (ι := Sum.inr) (fun _ => rfl) (y i))
  rw [← hp.weightedHomogeneousComponent_same,← e,map_add,h2.2 (Or.inr (by norm_num)),add_zero]
  exact h1.1

theorem closed_entry {Y : E → A} (p : Pair X Y T ⊥ R S)
    (hf : D (X * Y) T f = 0) (hi : i ∈ I) (hs : I ⊆ T)
    (J : Finset E) (hj : J ⊆ T \ I) (hc : J.card < R)
    (hb : ((T \ I) \ J).card < S) :
    f I ∈ gens X J ⊔ gens Y ((T \ I) \ J) := by
  let B := (T \ I) \ J
  let O := gens X J ⊔ gens Y B
  let F := fun j => ((X * Y) j • del j f) (I.erase i)
  have hz : ∑ j ∈ T, F j = 0 := by
    rw [D_apply] at hf
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun hf (I.erase i)
  have hrest : ∑ j ∈ T.erase i, F j ∈ O := by
    apply Submodule.sum_mem
    intro j h
    obtain ⟨hne,hit⟩ := mem_erase.mp h
    by_cases hji : j ∈ I
    · simp [F,del_apply,hne,hji]
    have hmem : X j * Y j ∈ O := by
      by_cases hjj : j ∈ J
      · exact inL (Ideal.mul_mem_right _ _ (gen_mem _ hjj))
      exact inR (Ideal.mul_mem_left _ _ (gen_mem Y
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hit,hji⟩,hjj⟩)))
    exact Ideal.mul_mem_right _ _ hmem
  have h0 : F i ∈ O := by
    rw [← add_sum_erase T F (hs hi)] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    exact O.neg_mem hrest
  have h1 : X i * Y i * f I ∈ O := by
    have h2 := O.mul_mem_left (sign A i (I.erase i)) h0
    simp only [F,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,del_apply,notMem_erase,if_false,
      insert_erase hi] at h2
    rwa [mul_left_comm _ (X i * Y i),sign_mul] at h2
  have hJ := hj.trans (sdiff_subset : T \ I ⊆ T)
  have hB : B ⊆ T := sdiff_subset.trans sdiff_subset
  have hy := p.2.1 J hJ B hB hb i (hs hi) (fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi)
  have hx := p.1.1 B hB J hJ hc i (hs hi) (fun h => (mem_sdiff.mp (hj h)).2 hi)
  rw [bot_sup_eq] at hy
  rw [bot_sup_eq,sup_comm] at hx
  exact hy _ (hx _ (by rwa [← mul_assoc]))
end Pure

theorem pure_entry {f : Form E (Poly K R S)}
    (hx : Arc x T) (hy : Arc y T) (hn : T.card = R + S)
    (ht : 2 ≤ t) (hr : t ≤ R) (hf : On T t f)
    (hgr : Gr (bi R S) (a,0) f) (hd : D (leftX x S * rightY R y) T f = 0)
    (I : Finset E) : f I ∈ products (leftX x S) (T \ I) S := by
  by_cases h0 : f I = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨hs,hc⟩ := hf I h0
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have p := (poly_blocks K R S).pair hx hy
  have reg := (p.mono (sdiff_subset : T \ I ⊆ T)).1.1 ∅ (empty_subset _)
  rw [gens_empty,sup_bot_eq] at reg
  have hn' := card_sdiff_of_subset hs
  rw [← bot_sup_eq (products _ _ _)]
  apply star reg (show R + 1 - t < R by omega) (by omega)
  intro J hj he
  apply inR
  exact remove_right (closed_entry p hd hi hs J hj (by omega)
    (by have := card_le_card hj; rw [card_sdiff_of_subset hj]; omega)) (hgr I)

omit [LinearOrder E] in
theorem product_gr (x : E → Fin R → K) (S : ℕ) (I : Finset E) :
    IsWeightedHomogeneous (bi R S) (∏ i ∈ I, leftX x S i) (I.card,0) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,Nat.cast_zero]; exact (show IsWeightedHomogeneous (bi R S) (1 : Poly K R S) 0 by simpa using isWeightedHomogeneous_C (bi R S) (1 : K))
  | @insert i I hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,
      show (((I.card+1 : ℕ) : ℤ), (0 : ℤ)) = (1,0) + ((I.card : ℤ),0) by
        ext <;> simp [add_comm]]
    exact (block_gr (ι := Sum.inl) (w := bi R S) (a := (1,0)) (fun _ => rfl) (x i)).mul ih

/-- Lemma 4.4(2). -/
theorem poly_pure {f : Form E (Poly K R S)}
    (hx : Arc x T) (hy : Arc y T) (hn : T.card = R + S)
    (ht : 2 ≤ t) (hr : t ≤ R) (hf : On T t f)
    (hgr : Gr (bi R S) (a,0) f) (ha : a < S)
    (hd : D (leftX x S * rightY R y) T f = 0) : f = 0 := by
  ext I : 1
  have h := pure_entry hx hy hn ht hr hf hgr hd I
  have h' := span_part h (a,0) (m := (S,0)) (by
    rintro _ ⟨J,_,hc,rfl⟩
    rw [← hc]
    exact product_gr _ _ _)
  rw [← (hgr I).weightedHomogeneousComponent_same]
  exact h'.2 (Or.inl ha)

section Edge
noncomputable def scale (X : E → A) (f : Form E A) : Form E A :=
  fun I => (∏ i ∈ I, X i) * f I

theorem scale_D (X Y : E → A) (T : Finset E) (f : Form E A) :
    D Y T (scale X f) = scale X (D (X * Y) T f) := by
  ext I
  simp only [scale,D_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Pi.mul_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ I
  · simp [del_apply,h]
  simp [del_apply,scale,h,prod_insert h]
  ring

theorem scale_W (X : E → A) (T : Finset E) (f : Form E A) :
    W (X^3) T (scale X f) = scale X (W (X^2) T f) := by
  ext I
  simp only [scale,W_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,Pi.pow_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ I
  · simp only [put_apply,scale,if_pos h,← prod_erase_mul I X h]
    ring
  simp [put_apply,h]

omit [LinearOrder E] in
theorem arc_nonzero (h : Arc x T) (hr : 0 < R) (hi : i ∈ T) : x i ≠ 0 := by
  have hl := h {i} (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
  exact hl.ne_zero (by simp)

omit [LinearOrder E] in
theorem left_ne (h : Arc x T) (hr : 0 < R) (hi : i ∈ T) (S : ℕ) :
    leftX x S i ≠ 0 :=
  fun hz => arc_nonzero h hr hi ((poly_blocks K R S).left (hz.trans (map_zero _).symm))

omit [LinearOrder E] in
theorem bi_constant {p : Poly K R S} (h : IsWeightedHomogeneous (bi R S) p (0,0)) :
    ∃ c : K, p = C c := by
  classical
  refine ⟨coeff 0 p,?_⟩
  ext d
  by_cases hd : d = 0
  · simp [hd]
  rw [coeff_C,if_neg (Ne.symm hd)]
  by_contra hn
  have he := h hn
  rw [Finsupp.weight_apply,Finsupp.sum] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  rw [Prod.fst_sum] at h1
  rw [Prod.snd_sum] at h2
  change _ = (0 : ℤ) at h1 h2
  have aux : ∑ i ∈ d.support, ((d i : ℤ)) = 0 := by
    rw [← show (0 : ℤ) + 0 = 0 by simp,← congrArg₂ (· + ·) h1 h2,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases i <;> simp [bi]
  apply hd
  ext i
  by_cases hi : i ∈ d.support
  · have := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ d.support) =>
      (show 0 ≤ (d j : ℤ) from Int.natCast_nonneg _))).mp aux i hi
    simpa using this
  simpa using hi

omit [LinearOrder E] in
theorem span_at_degree {P : Set (Poly K R S)} {p : Poly K R S}
    (h : p ∈ Ideal.span P) {m : ℤ × ℤ}
    (hg : ∀ z ∈ P, IsWeightedHomogeneous (bi R S) z m)
    (hp : IsWeightedHomogeneous (bi R S) p m) : p ∈ Submodule.span K P := by
  suffices ∀ q : Poly K R S,
      weightedHomogeneousComponent (bi R S) m (q*p) ∈ Submodule.span K P by
    simpa [hp.weightedHomogeneousComponent_same] using this 1
  clear hp
  induction h using Submodule.span_induction with
  | mem z hz =>
    intro q
    have e := weighted_mul (hg _ hz) q 0
    rw [add_zero] at e
    obtain ⟨c,hc⟩ := bi_constant (weighted_component q (bi R S) (0,0))
    change weightedHomogeneousComponent (bi R S) 0 q = C c at hc
    rw [mul_comm q,e,hc,mul_comm,← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
  | zero => simp
  | add z w _ _ hz hw =>
    intro q
    rw [mul_add,map_add]
    exact Submodule.add_mem _ (hz q) (hw q)
  | smul c z _ hz =>
    intro q
    rw [smul_eq_mul,← mul_assoc]
    exact hz _
end Edge

noncomputable def omitProd (X : E → A) (T : Finset E) (i : E) : A :=
  ∏ j ∈ T.erase i, X j

theorem edge_decomp {f : Form E (Poly K R S)}
    (hx : Arc x T) (hy : Arc y T) (hn : T.card = R + S) (hr : 3 ≤ R)
    (hf : On T (R-1) f) (hgr : Gr (bi R S) (S,0) f)
    (hd : D (leftX x S * rightY R y) T f = 0) :
    ∃ a : E → Form E (Poly K R S), (∀ c, On (T.erase c) (R-1) (a c)) ∧
      (∀ c, Gr (bi R S) (0,0) (a c)) ∧
      scale (leftX x S) f = ∑ c ∈ T, omitProd (leftX x S) T c • a c := by
  let X := leftX x S
  have aux : ∀ I, ∃ v : E → K,
      (∀ c, v c ≠ 0 → I ⊆ T.erase c ∧ I.card = R-1) ∧
      scale X f I = ∑ c ∈ T, omitProd X T c * C (v c) := by
    intro I
    by_cases hz : f I = 0
    · exact ⟨0,by simp,by simp [scale,hz]⟩
    obtain ⟨hs,hc⟩ := hf I hz
    have hp := pure_entry hx hy hn (by omega : 2 ≤ R-1) (by omega) hf hgr hd I
    have hspan := span_at_degree hp (m := (S,0)) (by
      rintro _ ⟨J,_,hj,rfl⟩
      simpa only [hj] using product_gr x S J) (hgr I)
    unfold scale
    clear hp hz
    generalize f I = p at *
    induction hspan using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨J,hj,he,rfl⟩ := hz
      have hdis : Disjoint I J := disjoint_left.mpr fun i hi hit => (mem_sdiff.mp (hj hit)).2 hi
      have hu := union_subset hs (hj.trans (sdiff_subset : T \ I ⊆ T))
      have hone : (T \ (I ∪ J)).card = 1 := by
        rw [card_sdiff_of_subset hu,card_union_of_disjoint hdis]
        omega
      obtain ⟨c,hc'⟩ := card_eq_one.mp hone
      have hcm : c ∈ T \ (I ∪ J) := by rw [hc']; simp
      obtain ⟨hit,hout⟩ := mem_sdiff.mp hcm
      have e : T.erase c = I ∪ J := by
        rw [← sdiff_singleton_eq_erase,← hc',Finset.sdiff_sdiff_eq_self hu]
      refine ⟨Pi.single c 1,?_,?_⟩
      · intro j h
        by_cases h' : j = c
        · subst j; rw [e]; exact ⟨subset_union_left,hc⟩
        simp [Pi.single_eq_of_ne h'] at h
      rw [sum_eq_single_of_mem c hit]
      · simp [omitProd,e,prod_union hdis,X]
      · intro j _ h
        simp [Pi.single_eq_of_ne h]
    | zero => exact ⟨0,by simp,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨v,hv,ev⟩ := ha
      obtain ⟨w,hw,ew⟩ := hb
      refine ⟨v+w,?_,?_⟩
      · intro c h
        by_cases h' : v c = 0
        · exact hw c (by simpa [h'] using h)
        exact hv c h'
      simp only [Pi.add_apply,map_add,mul_add,sum_add_distrib,ev,ew]
    | smul c a _ ha =>
      obtain ⟨v,hv,ev⟩ := ha
      refine ⟨c • v,fun j h => hv j (right_ne_zero_of_mul h),?_⟩
      rw [smul_eq_C_mul,mul_left_comm,ev,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm]
  choose v hv ev using aux
  refine ⟨fun c I => C (v I c),?_,?_,?_⟩
  · intro c I h
    exact hv I c (fun hz => h (by simp [hz]))
  · exact fun c I => isWeightedHomogeneous_C _ _
  · ext I : 1
    rw [Finset.sum_apply]
    exact ev I

theorem edge_closed {v : E → Form E (Poly K R S)} (hx : Arc x T) (hy : Arc y T)
    (hr : 2 ≤ R) (hv : ∀ c, Gr (bi R S) (0,0) (v c))
    (hd : ∑ c ∈ T, omitProd (leftX x S) T c • D (rightY R y) T (v c) = 0)
    (hi : i ∈ T) : D (rightY R y) T (v i) = 0 := by
  let X := leftX x S
  let Y := rightY R y
  let O := gens X {i}
  have reg := ((poly_blocks K R S).pair hx hy).1.1 ∅ (empty_subset _)
  rw [gens_empty,bot_sup_eq] at reg
  have cancel : ∀ J ⊆ T.erase i, ∀ z, (∏ j ∈ J, X j) * z ∈ O → z ∈ O := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j H hj ih =>
      intro hs z hz
      obtain ⟨hm,hH⟩ := insert_subset_iff.mp hs
      obtain ⟨hne,hjt⟩ := mem_erase.mp hm
      have h := reg {i} (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
        j hjt (by simpa using hne)
      rw [bot_sup_eq] at h
      rw [prod_insert hj,mul_assoc] at hz
      exact ih hH _ (h _ hz)
  have hgr := (hv i).diff (T := T) (Z := Y) (a := (0,1))
    (fun j _ => block_gr (ι := Sum.inr) (fun _ => rfl) (y j))
  ext I : 1
  have hz := congrFun hd I
  rw [Finset.sum_apply,← add_sum_erase T _ hi] at hz
  have hmem : D Y T (v i) I ∈ O := by
    apply cancel _ (Subset.refl _)
    change (omitProd X T i • D Y T (v i)) I ∈ O
    rw [eq_neg_of_add_eq_zero_left hz]
    apply O.neg_mem
    apply Submodule.sum_mem
    intro j hj
    exact O.mul_mem_right _ (Ideal.mem_of_dvd O
      (dvd_prod_of_mem X (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩)) (gen_mem X (mem_singleton_self _)))
  have h := span_part hmem (0,1) (m := (1,0)) (by
    rintro _ ⟨j,_,rfl⟩
    exact block_gr (ι := Sum.inl) (fun _ => rfl) (x j))
  have e : IsWeightedHomogeneous (bi R S) (D Y T (v i) I) (0,1) := by
    simpa using hgr I
  exact e.weightedHomogeneousComponent_same.symm.trans (h.2 (Or.inl (by norm_num)))

omit [LinearOrder E] in
theorem regular_power_aux {x y : A} (hx : ∀ z, x*z ∈ O → z ∈ O)
    (hy : ∀ z, y*z ∈ O ⊔ Ideal.span {x} → z ∈ O ⊔ Ideal.span {x})
    (n : ℕ) (z : A) (hz : y*z ∈ O ⊔ Ideal.span {x^n}) : z ∈ O ⊔ Ideal.span {x^n} := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have sub : Ideal.span {x^(n+1)} ≤ Ideal.span {x} :=
      (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_span_singleton.mpr (dvd_pow_self x (by omega)))
    obtain ⟨a,ha,b,rfl⟩ := split_single (hy z (sup_le_sup_left sub O hz))
    obtain ⟨c,hc,d,he⟩ := split_single hz
    rw [pow_succ'] at he
    have e : x * (y*b - x^n*d) = c - y*a := by linear_combination -he
    have hb := hx _ (e.symm ▸ O.sub_mem hc (O.mul_mem_left y ha) : x * (y*b - x^n*d) ∈ O)
    have hb' : y*b ∈ O ⊔ Ideal.span {x^n} :=
      Submodule.mem_sup.mpr ⟨_,hb,x^n*d,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        sub_add_cancel _ _⟩
    obtain ⟨k,hk,l,rfl⟩ := split_single (ih _ hb')
    rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_succ']
    exact Submodule.mem_sup.mpr ⟨_,O.add_mem ha (O.mul_mem_left x hk),_,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),rfl⟩

theorem top_entry {Y : E → A} (p : Pair X Y T ⊥ R S)
    (hn : T.card = R + S) (hr : 0 < R) (hi : i ∈ T)
    (hf : On T R f) (hd : D Y T f = 0)
    (he : ∀ J, i ∈ J → X i ^ 3 ∣ f J)
    (I : Finset E) : ∃ B : Finset E, f I ∈ gens Y B ⊔ Ideal.span {X i ^ 3} := by
  by_cases hz : f I = 0
  · exact ⟨∅, by simp [hz]⟩
  by_cases h : i ∈ I
  · exact ⟨∅,inR (Ideal.mem_span_singleton.mpr (he I h))⟩
  obtain ⟨hs,hc⟩ := hf I hz
  obtain ⟨j,hj⟩ := card_pos.mp (hc.symm ▸ hr : 0 < I.card)
  let B := (T \ I).erase i
  let O := gens Y B ⊔ Ideal.span {X i ^ 3}
  have hb : B ⊆ T := (erase_subset _ _).trans sdiff_subset
  have hB : B.card < S := by
    have e := card_erase_add_one (show i ∈ T \ I from mem_sdiff.mpr ⟨hi,h⟩)
    rw [card_sdiff_of_subset hs] at e
    unfold B
    omega
  have hx := p.1.1 B hb ∅ (empty_subset _) hr i hi (notMem_empty _)
  have hy := p.2.1 {i} (singleton_subset_iff.mpr hi) B hb hB j (hs hj)
    (fun hm => (mem_sdiff.mp (mem_erase.mp hm).2).2 hj)
  rw [bot_sup_eq,gens_empty,sup_bot_eq] at hx
  rw [bot_sup_eq,sup_comm,show gens X {i} = Ideal.span {X i} by simp [gens]] at hy
  refine ⟨B,regular_power_aux hx hy 3 _ ?_⟩
  have h0 := congrFun hd (I.erase j)
  rw [D_apply,Finset.sum_apply,← add_sum_erase T _ (hs hj)] at h0
  have hm : (Y j • del j f) (I.erase j) ∈ O := by
    rw [eq_neg_of_add_eq_zero_left h0]
    apply O.neg_mem
    apply Submodule.sum_mem
    intro k hk
    obtain ⟨hne,hit⟩ := mem_erase.mp hk
    by_cases hki : k ∈ I
    · simp [del_apply,hne,hki]
    by_cases hke : k = i
    · subst k
      apply O.mul_mem_left
      rw [del_apply]
      split
      · exact zero_mem _
      exact O.mul_mem_left _ (inR (Ideal.mem_span_singleton.mpr (he _ (mem_insert_self _ _))))
    exact inL (Ideal.mul_mem_right _ _ (gen_mem Y (show k ∈ B from
      mem_erase.mpr ⟨hke,mem_sdiff.mpr ⟨hit,hki⟩⟩)))
  have hh := O.mul_mem_left (sign A j (I.erase j)) hm
  simp only [Pi.smul_apply,smul_eq_mul,del_apply,notMem_erase,if_false,insert_erase hj] at hh
  rwa [mul_left_comm _ (Y j), sign_mul] at hh

theorem Gr.wmul {σ M : Type*} [AddCancelCommMonoid M]
    {w : σ → M} {a b : M} {Z : E → MvPolynomial σ K}
    {f : Form E (MvPolynomial σ K)} (hf : Gr w b f)
    (hz : ∀ i ∈ T, IsWeightedHomogeneous w (Z i) a) : Gr w (a+b) (W Z T f) := by
  intro I
  rw [W_apply, Finset.sum_apply]
  apply IsWeightedHomogeneous.sum
  intro i hi
  rw [Pi.smul_apply,smul_eq_mul]
  apply (hz i hi).mul
  rw [put_apply]
  split
  · simpa using (sign_gr K w i I).mul (hf (I.erase i))
  · exact isWeightedHomogeneous_zero _ _ _

theorem edge_cube {v : Form E (Poly K R S)} (hx : Arc x T) (hy : Arc y T)
    (hn : T.card = R + S) (hr : 3 ≤ R) (hi : i ∈ T)
    (hv : On (T.erase i) (R-1) v) (hg : Gr (bi R S) (0,0) v)
    (hd : D (rightY R y) T v = 0)
    (hxy : ∑ j ∈ T, rightY R y j * (leftX x S j)^3 = 0) (I : Finset E) :
    ∃ c : K, W (leftX x S ^ 3) T v I = (leftX x S i)^3 * C c := by
  let X := leftX x S
  let Y := rightY R y
  let z := W (X^3) T v
  have hg3 : ∀ j ∈ T, IsWeightedHomogeneous (bi R S) ((X^3) j) (3,0) :=
    fun j _ => (block_gr (w := bi R S) (a := (1,0)) (ι := Sum.inl)
      (fun _ => rfl) (x j)).pow 3
  have hon : On T R z := by
    have h := (hv.mono (erase_subset i T)).wmul (X^3)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ R)] at h
  have hz : D Y T z = 0 := by
    have h := D_W Y (X^3) T v
    have e : ∑ j ∈ T, Y j * (X^3) j = 0 := hxy
    rw [e,zero_smul,show D Y T v = 0 from hd,map_zero,add_zero] at h
    exact h
  have he : ∀ J, i ∈ J → X i ^ 3 ∣ z J := by
    intro J hij
    unfold z
    rw [W_apply,Finset.sum_apply,sum_eq_single_of_mem i hi]
    · exact dvd_mul_right _ _
    · intro j _ hne
      have h0 : v (J.erase j) = 0 := by
        by_contra hc
        exact notMem_erase i T ((hv _ hc).1 (mem_erase.mpr ⟨hne.symm,hij⟩))
      simp [put_apply,h0]
  obtain ⟨B,hB⟩ := top_entry ((poly_blocks K R S).pair hx hy) hn (by omega) hi hon hz he I
  obtain ⟨b,hb,d,ed⟩ := split_single hB
  have hb' := span_part hb (3,0) (m := (0,1)) (by
    rintro _ ⟨j,_,rfl⟩
    exact block_gr (ι := Sum.inr) (fun _ => rfl) (y j))
  have hgz : IsWeightedHomogeneous (bi R S) (z I) (3,0) := by simpa using hg.wmul hg3 I
  have hd' := weighted_mul (hg3 i hi) d (0,0)
  have ee : ((3,0) : ℤ × ℤ) + (0,0) = (3,0) := by decide
  rw [ee,Pi.pow_apply] at hd'
  obtain ⟨c,hc⟩ := bi_constant (weighted_component d (bi R S) (0,0))
  refine ⟨c,?_⟩
  change z I = X i ^ 3 * C c
  rw [← hgz.weightedHomogeneousComponent_same,← ed,map_add,hb'.2 (Or.inr (by norm_num)),
    zero_add,← hc]
  exact hd'

theorem avoid (hx : Arc x T) (hi : i ∈ T) (hI : I ⊆ T) (hn : i ∉ I) (hc : I.card < R) :
    ∃ p : Module.End K (Fin R → K), p (x i) ≠ 0 ∧ ∀ j ∈ I, p (x j) = 0 := by
  let U := Submodule.span K (x '' (I : Set E))
  obtain ⟨V,hv⟩ := U.exists_isCompl
  have hli := hx (insert i I) (insert_subset_iff.mpr ⟨hi,hI⟩)
    (by rw [card_insert_of_notMem hn]; omega)
  rw [coe_insert] at hli
  refine ⟨V.projection U hv.symm,?_,?_⟩
  · rw [Ne,← LinearMap.mem_ker,Submodule.ker_projection]
    exact hli.notMem_span_of_insert hn
  · intro j hj
    rw [← LinearMap.mem_ker,Submodule.ker_projection]
    exact Submodule.subset_span ⟨j,hj,rfl⟩

/-- The polarization argument in the coefficient ring, on an arbitrary set of labels. -/
theorem poly_squares (hx : Arc x T) (hn : T.card + 1 ≤ 2 * R) (h2 : (2 : K) ≠ 0)
    (v : E → K) (hz : ∑ j ∈ T, leftX x S j ^ 2 * C (v j) = 0) (hi : i ∈ T) :
    v i = 0 := by
  let L := block K (Sum.inl : Fin R → Fin R ⊕ Fin S)
  have h (p : Module.End K (Fin R → K)) : ∑ j ∈ T, L (p (x j)) ^ 2 * C (v j) = 0 := by
    obtain ⟨e,he,_⟩ := (poly_blocks K R S).subst p 0
    have h' := congrArg e hz
    simpa only [leftX,Function.comp_apply,map_sum,map_mul,map_pow,he,
      C_eq_algebraMap,AlgHom.commutes,map_zero] using h'
  have hcard := card_erase_add_one hi
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq (min_le_left (T.erase i).card (R-1))
  let J := T.erase i \ I
  obtain ⟨p,hp,ep⟩ := avoid hx hi (hI.trans (erase_subset _ _))
    (fun h => notMem_erase _ _ (hI h)) (by omega)
  obtain ⟨q,hq,eq⟩ := avoid hx hi (show J ⊆ T from sdiff_subset.trans (erase_subset _ _))
    (fun h => notMem_erase _ _ (mem_sdiff.mp h).1)
    (by unfold J; rw [card_sdiff_of_subset hI]; omega)
  have he : ∑ j ∈ T, (2 : Poly K R S) * L (p (x j)) * L (q (x j)) * C (v j) = 0 := by
    have e : ∀ a b c : Poly K R S, (a+b)^2*c = a^2*c + b^2*c + 2*a*b*c :=
      fun a b c => by ring
    have h' := h (p+q)
    simp only [LinearMap.add_apply,map_add,e,sum_add_distrib,h,zero_add] at h'
    exact h'
  rw [sum_eq_single_of_mem i hi] at he
  · have h2' : (2 : Poly K R S) ≠ 0 := by
      have hn' : (C (2 : K) : Poly K R S) ≠ 0 := by simpa using h2
      simpa only [map_ofNat] using hn'
    have hl : Function.Injective L := (poly_blocks K R S).left
    have hp' : L (p (x i)) ≠ 0 := fun e => hp (hl (e.trans (map_zero _).symm))
    have hq' : L (q (x i)) ≠ 0 := fun e => hq (hl (e.trans (map_zero _).symm))
    simpa [h2',hp',hq'] using he
  · intro j hj hne
    by_cases h' : j ∈ I
    · simp [ep j h']
    simp [eq j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hj⟩,h'⟩)]

theorem edge_sum {v : E → Form E (Poly K R S)} (hx : Arc x T) (hy : Arc y T)
    (hn : T.card = R+S) (hr : 3 ≤ R) (hs : S < R) (h2 : (2 : K) ≠ 0)
    (hv : ∀ c, On (T.erase c) (R-1) (v c)) (hg : ∀ c, Gr (bi R S) (0,0) (v c))
    (hd : ∀ c ∈ T, D (rightY R y) T (v c) = 0)
    (hxy : ∑ j ∈ T, rightY R y j * (leftX x S j)^3 = 0)
    (hw : ∑ c ∈ T, omitProd (leftX x S) T c • W (leftX x S ^ 3) T (v c) = 0)
    (hi : i ∈ T) : W (leftX x S ^ 3) T (v i) = 0 := by
  let X := leftX x S
  ext I : 1
  have h : ∀ j, ∃ c : K, j ∈ T → W (X^3) T (v j) I = X j ^ 3 * C c := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨c,hc⟩ := edge_cube hx hy hn hr hj (hv j) (hg j) (hd j hj) hxy I
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => False.elim (hj h)⟩
  choose c hc using h
  have he : ∑ j ∈ T, X j ^ 2 * C (c j) = 0 := by
    apply (mul_right_injective₀ (show (∏ j ∈ T, X j) ≠ 0 from
      prod_ne_zero_iff.mpr (fun j hj => left_ne hx (by omega) hj S)))
    dsimp only
    rw [mul_zero,mul_sum]
    have hz := congrFun hw I
    rw [Finset.sum_apply] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro j hj
    change _ = omitProd X T j * W (X^3) T (v j) I
    rw [hc j hj,← prod_erase_mul T X hj,omitProd]
    ring
  have hz := poly_squares hx (by omega) h2 c he hi
  change W (X^3) T (v i) I = 0
  rw [hc i hi,hz,map_zero,mul_zero]

/-- Lemma 4.5. -/
theorem poly_edge {f : Form E (Poly K R S)} (hx : Arc x T) (hy : Arc y T)
    (hn : T.card = R+S) (hr : 3 ≤ R) (hs : S < R) (h2 : (2 : K) ≠ 0)
    (hxy : ∑ j ∈ T, rightY R y j * (leftX x S j)^3 = 0)
    (hf : On T (R-1) f) (hg : Gr (bi R S) (S,0) f)
    (hd : D (leftX x S * rightY R y) T f = 0) (hw : W (leftX x S ^ 2) T f = 0) :
    f = 0 := by
  obtain ⟨v,hv,hvg,ev⟩ := edge_decomp hx hy hn hr hf hg hd
  have ed := scale_D (leftX x S) (rightY R y) T f
  have ew := scale_W (leftX x S) T f
  have h0 : scale (leftX x S) (0 : Form E (Poly K R S)) = 0 := by ext; simp [scale]
  rw [ev,hd,h0,map_sum] at ed
  rw [ev,hw,h0,map_sum] at ew
  simp only [map_smul] at ed ew
  have hz : scale (leftX x S) f = 0 := by
    rw [ev]
    apply sum_eq_zero
    intro i hi
    have he := edge_sum hx hy hn hr hs h2 hv hvg (fun _ h => edge_closed hx hy
      (by omega) hvg ed h) hxy ew hi
    have h := del_W (leftX x S ^ 3) hi (v i)
    rw [he,(hv i).del_zero (notMem_erase _ _),map_zero,map_zero,add_zero,Pi.pow_apply] at h
    have hi' : v i = 0 := by
      ext I : 1
      exact (mul_eq_zero.mp (congrFun h.symm I)).resolve_left
        (pow_ne_zero _ (left_ne hx (by omega) hi S))
    rw [hi',smul_zero]
  ext I : 1
  by_contra h
  have hc := (hf _ h).1
  exact (mul_ne_zero (prod_ne_zero_iff.mpr (fun j hj => left_ne hx (by omega) (hc hj) S)) h)
    (congrFun hz I)

theorem xy_anti (hxy : ∑ j ∈ T, rightY R y j * (leftX x S j)^3 = 0)
    (f : Form E (Poly K R S)) :
    D (leftX x S * rightY R y) T (W (leftX x S ^ 2) T f) =
      - W (leftX x S ^ 2) T (D (leftX x S * rightY R y) T f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [D_W,show (∑ j ∈ T, (leftX x S * rightY R y) j * (leftX x S ^ 2) j) = 0 by
    refine Eq.trans (sum_congr rfl ?_) hxy
    intro j _
    rw [Pi.mul_apply,Pi.pow_apply]
    ring,zero_smul]

/-- Lemma 4.6, with explicit degrees for both primitives. -/
theorem ordinary {f : Form E (Poly K R S)} (hx : Arc x T) (hy : Arc y T)
    (hn : T.card = R+S) (h2 : (2 : K) ≠ 0)
    (hxy : ∑ j ∈ T, rightY R y j * (leftX x S j)^3 = 0)
    (ht : 1 ≤ t) (hf : On T t f) {d : ℕ} (hg : Gr (bi R S) (a,d) f) (ha : 0 ≤ a)
    (hd : D (leftX x S * rightY R y) T (W (leftX x S ^ 2) T f) = 0)
    (hcase : (t + 2*d + 1 ≤ R ∧ a + d + 2 < S) ∨
      (t + 2*d + 2 = R ∧ a + d + 2 = S ∧ S < R)) :
    ∃ q k, On T (t+1) q ∧ Gr (bi R S) (a-1,(d:ℤ)-1) q ∧
      On T (t-1) k ∧ Gr (bi R S) (a-2,d) k ∧
      D (leftX x S * rightY R y) T q + W (leftX x S ^ 2) T k = f := by
  have aux : ∀ {t d : ℕ} {a : ℤ} {f : Form E (Poly K R S)}, 1 ≤ t → t < R →
      On T t f → Gr (bi R S) (a,d) f →
      (∃ q, On T (t+1) q ∧ Gr (bi R S) (a-1,(d:ℤ)-1) q ∧
        W (leftX x S ^ 2) T (f - D (leftX x S * rightY R y) T q) = 0) →
      ∃ q k, On T (t+1) q ∧ Gr (bi R S) (a-1,(d:ℤ)-1) q ∧
        On T (t-1) k ∧ Gr (bi R S) (a-2,d) k ∧
        D (leftX x S * rightY R y) T q + W (leftX x S ^ 2) T k = f := by
    rintro t d a f ht hr hf hg ⟨q,hq,hgq,he⟩
    have hdq := hgq.diff (T := T) (fun i _ => xy_gr x y i)
    have hgg : Gr (bi R S) (a,d) (f - D (leftX x S * rightY R y) T q) := by
      intro I
      apply (hg I).sub
      simpa using hdq I
    obtain ⟨k,hk,hkg,ek⟩ := poly_wedge hx (by omega) hr (hf.sub (hq.diff _)) hgg he
    refine ⟨q,k,hq,hgq,?_,hkg,?_⟩
    · intro I hi
      obtain ⟨hs,hc⟩ := hk I hi
      exact ⟨hs,by omega⟩
    rw [ek,add_sub_cancel]
  induction d generalizing t a f with
  | zero =>
    apply aux ht (by omega) hf hg
    refine ⟨0,by simp [On],fun I => isWeightedHomogeneous_zero _ _ _,?_⟩
    rw [map_zero,sub_zero]
    have hfg : Gr (bi R S) (a+2,0) (W (leftX x S ^ 2) T f) := by
      simpa [add_comm] using hg.wmul (T := T) (fun i _ => sq_gr x S i)
    rcases hcase with hc|hc
    · exact poly_pure hx hy hn (by omega) (by omega) (hf.wmul _) hfg (by omega) hd
    · have hfo := hf.wmul (leftX x S ^ 2)
      rw [show t+1 = R-1 by omega] at hfo
      rw [show a+2 = S by omega] at hfg
      exact poly_edge hx hy hn (by omega) hc.2.2 h2 hxy hfo hfg hd (W_W _ _ _)
  | succ d ih =>
    apply aux ht (by omega) hf hg
    have hfg : Gr (bi R S) (a+2,((d+1:ℕ):ℤ)) (W (leftX x S ^ 2) T f) := by
      simpa [add_comm] using hg.wmul (T := T) (fun i _ => sq_gr x S i)
    obtain ⟨g,hog,hgg,eg⟩ := poly_positive hx hy (by omega) (hf.wmul _) hfg
      (by omega) (by omega) hd
    have hgd : D (leftX x S * rightY R y) T (W (leftX x S ^ 2) T g) = 0 := by
      rw [xy_anti hxy,eg,W_W,neg_zero]
    rw [show a+2-1 = a+1 by omega,show ((d+1:ℕ):ℤ)-1 = d by omega] at hgg
    obtain ⟨q,k,_,_,hk,hkg,ek⟩ := ih (by omega) hog hgg (by omega) hgd (by omega)
    refine ⟨-k,fun I h => hk I (by simpa using h),?_,?_⟩
    · rw [show ((d+1:ℕ):ℤ)-1 = d by omega,show a-1 = a+1-2 by omega]
      exact fun I => (hkg I).neg
    rw [map_neg,sub_neg_eq_add,map_add,← eg,← ek,map_add,D_D,zero_add,xy_anti hxy,
      neg_add_cancel]

end Koszul
namespace Koszul
open Finset
variable {E A : Type*} [LinearOrder E] [CommRing A]
variable {X B C : E → A} {I J H T : Finset E} {i : E} {R S l : ℕ}

/-- Coefficient attached to the choice of the other block C on J. -/
noncomputable def factor (B C : E → A) (I J : Finset E) : A :=
  (∏ i ∈ J, C i) * ∏ i ∈ I \ J, B i

/-- Index l + 1 represents level l, and index zero represents the zero space. -/
noncomputable def layer (B C : E → A) (I : Finset E) (l : ℕ) : Ideal A :=
  Ideal.span {z | ∃ J ⊆ I, J.card < l ∧ factor B C I J = z}

theorem factor_mem (B C : E → A) (h : J ⊆ I) (hl : J.card < l) :
    factor B C I J ∈ layer B C I l := Ideal.subset_span ⟨J,h,hl,rfl⟩

theorem layer_mono (B C : E → A) (I : Finset E) {l' : ℕ} (h : l ≤ l') :
    layer B C I l ≤ layer B C I l' := by
  apply Ideal.span_le.mpr
  rintro _ ⟨J,hj,hc,rfl⟩
  exact factor_mem B C hj (hc.trans_le h)

theorem layer_zero (B C : E → A) (I : Finset E) : layer B C I 0 = ⊥ := by
  simp [layer]

theorem factor_vanish (B C : E → A) (h : J ⊆ I) (hn : ¬ J ⊆ H) :
    factor B C I H ∈ gens B J := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp hn
  exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _
    (dvd_prod_of_mem B (mem_sdiff.mpr ⟨h hi,hn⟩)) (gen_mem B hi))

theorem layer_vanish (B C : E → A) (h : J ⊆ I) (hl : l ≤ J.card) :
    layer B C I l ≤ gens B J := by
  apply Ideal.span_le.mpr
  rintro _ ⟨H,_,hc,rfl⟩
  exact factor_vanish B C h (fun hs => (hc.trans_le hl).not_ge (card_le_card hs))

theorem factor_lower (h : J ⊆ I) {z : A} (hz : z ∈ gens B J) :
    factor B C I J * z ∈ layer B C I J.card := by
  apply mul_span hz
  rintro _ ⟨i,hi,rfl⟩
  have hi' : i ∈ J := hi
  have he : I \ J.erase i = insert i (I \ J) := by
    ext k
    by_cases hk : k = i
    · simp [hk,h hi']
    simp [hk]
  have hm := factor_mem B C ((erase_subset i J).trans h) (card_erase_lt_of_mem hi')
  have eq : factor B C I J * B i = C i * factor B C I (J.erase i) := by
    rw [factor,factor,he,prod_insert (by simp [hi']),← prod_erase_mul J C hi']
    ring
  rw [eq]
  exact Ideal.mul_mem_left _ _ hm

theorem factor_cancel (p : Pair B C T ⊥ R S) (hs : I ⊆ T) (hj : J ⊆ I)
    (hr : J.card < R) (hs' : 0 < S) (z : A)
    (hz : factor B C I J * z ∈ gens B J) : z ∈ gens B J := by
  have ht := hj.trans hs
  have hb := p.1.1 ∅ (empty_subset _)
  rw [gens_empty,bot_sup_eq] at hb
  have hc := p.2.1 J ht ∅ (empty_subset _) hs'
  rw [gens_empty,sup_bot_eq,bot_sup_eq] at hc
  have aux : ∀ (Z : E → A) (U : Finset E),
      (∀ i ∈ U, ∀ v, Z i * v ∈ gens B J → v ∈ gens B J) →
      ∀ v, (∏ j ∈ U, Z j) * v ∈ gens B J → v ∈ gens B J := by
    intro Z U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j H hn ih =>
      intro he v hv
      rw [prod_insert hn,mul_assoc] at hv
      exact ih (fun k hk => he k (mem_insert_of_mem hk)) _ (he j (mem_insert_self _ _) _ hv)
  rw [factor,mul_assoc] at hz
  exact aux B (I \ J) (fun i hi =>
    by simpa using hb J ht hr i (hs (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2) z
    (aux C J (fun i hi => hc i (ht hi) (notMem_empty _)) _ hz)

theorem layer_decomp {z : A} (hz : z ∈ layer B C I (l+1)) :
    ∃ v : Finset E → A,
      z - ∑ J ∈ I.powersetCard l, factor B C I J * v J ∈ layer B C I l := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J,hj,hc,rfl⟩ := hz
    by_cases h : J.card = l
    · refine ⟨Pi.single J 1,?_⟩
      rw [sum_eq_single_of_mem J (mem_powersetCard.mpr ⟨hj,h⟩)]
      · simp
      intro H _ hn
      simp [Pi.single_eq_of_ne hn]
    · refine ⟨0,?_⟩
      simpa using factor_mem B C hj (by omega : J.card < l)
  | zero => exact ⟨0,by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨v,hv⟩ := hz
    obtain ⟨u,hu⟩ := hw
    refine ⟨v+u,?_⟩
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_sub_add_comm]
    exact Submodule.add_mem _ hv hu
  | smul r z _ hz =>
    obtain ⟨v,hv⟩ := hz
    refine ⟨r • v,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_left_comm r,← mul_sum,← mul_sub]
    exact Ideal.mul_mem_left _ _ hv

theorem layer_residue {z : A} {v : Finset E → A}
    (h : z - ∑ H ∈ I.powersetCard l, factor B C I H * v H ∈ layer B C I l)
    (hj : J ⊆ I) (hc : J.card = l) :
    z - factor B C I J * v J ∈ gens B J := by
  have hm := layer_vanish B C hj hc.ge h
  rw [← add_sum_erase _ _ (mem_powersetCard.mpr ⟨hj,hc⟩),← sub_sub] at hm
  have ht : ∑ H ∈ (I.powersetCard l).erase J, factor B C I H * v H ∈ gens B J := by
    apply Submodule.sum_mem
    intro H hh
    obtain ⟨hn,hh⟩ := mem_erase.mp hh
    have he := (mem_powersetCard.mp hh).2
    exact Ideal.mul_mem_right _ _ (factor_vanish B C hj
      (fun hs => hn (eq_of_subset_of_card_le hs (by omega)).symm))
  exact (Submodule.sub_mem_iff_left _ ht).mp hm

theorem layer_lower (p : Pair B C T ⊥ R S) (hs : I ⊆ T) (hr : l < R) (hc : 0 < S)
    {z : A} (hz : z ∈ layer B C I (l+1))
    (h : ∀ J ⊆ I, J.card = l → z ∈ gens B J) : z ∈ layer B C I l := by
  obtain ⟨v,hv⟩ := layer_decomp hz
  refine (Submodule.sub_mem_iff_left _ ?_).mp hv
  apply Submodule.sum_mem
  intro J hj
  obtain ⟨hj,he⟩ := mem_powersetCard.mp hj
  have hm := layer_residue hv hj he
  have h' := (Submodule.sub_mem_iff_right _ (h J hj he)).mp hm
  have h0 := factor_lower (C := C) hj (factor_cancel p hs hj (by omega) hc _ h')
  rwa [he] at h0

variable {f g : Form E A} {t : ℕ}

def Level (B C : E → A) (l : ℕ) (f : Form E A) : Prop :=
  ∀ I, f I ∈ layer B C I l

noncomputable def twist (A : Type*) [CommRing A] (J H : Finset E) : A :=
  ∏ j ∈ H, sign A j J

theorem twist_twice (J H : Finset E) (a : A) :
    twist A J H * (twist A J H * a) = a := by
  rw [← mul_assoc,twist,← prod_mul_distrib]
  have h : ∀ j ∈ H, sign A j J * sign A j J = 1 :=
    fun j _ => by simpa using sign_mul j J (1 : A)
  rw [prod_eq_one h,one_mul]

theorem sign_union (A : Type*) [CommRing A] (i : E) (h : Disjoint J H) :
    sign A i (J ∪ H) = sign A i J * sign A i H := by
  unfold sign
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _)),pow_add]

noncomputable def lift (B C : E → A) (J : Finset E) (g : Form E A) : Form E A :=
  fun I => if J ⊆ I then factor B C I J * (twist A J (I \ J) * g (I \ J)) else 0

theorem lift_at (B C : E → A) (g : Form E A) (hd : Disjoint J H) :
    lift B C J g (J ∪ H) =
      ((∏ j ∈ J, C j) * ∏ j ∈ H, B j) * (twist A J H * g H) := by
  have e : (J ∪ H) \ J = H := by
    ext i
    by_cases hi : i ∈ H
    · simp [hi,disjoint_right.mp hd hi]
    simp [hi]
  rw [lift,if_pos subset_union_left,factor,e]

theorem lift_level (B C : E → A) (J : Finset E) (g : Form E A) :
    Level B C (J.card+1) (lift B C J g) := by
  intro I
  unfold lift
  split
  next h => exact Ideal.mul_mem_right _ _ (factor_mem B C h (by omega))
  · exact zero_mem _

theorem lift_on (B C : E → A) (hj : J ⊆ T) (hg : On (T \ J) t g) :
    On T (t + J.card) (lift B C J g) := by
  intro I hn
  unfold lift at hn
  split at hn
  next h =>
    obtain ⟨hs,hc⟩ := hg _ (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    constructor
    · intro i hi
      by_cases hm : i ∈ J
      · exact hj hm
      exact (mem_sdiff.mp (hs (mem_sdiff.mpr ⟨hi,hm⟩))).1
    rw [card_sdiff_of_subset h] at hc
    have := card_le_card h
    omega
  · contradiction

def Rep (B C : E → A) (T J : Finset E) (f g : Form E A) : Prop :=
  ∀ H ⊆ T \ J, f (J ∪ H) - lift B C J g (J ∪ H) ∈ gens B J

theorem rep_lift (B C : E → A) (T J : Finset E) (g : Form E A) :
    Rep B C T J (lift B C J g) g := by simp [Rep]

theorem lift_other (B C : E → A) (g : Form E A) (h : J.card = H.card)
    (hn : J ≠ H) (hi : J ⊆ I) : lift B C H g I ∈ gens B J := by
  unfold lift
  split
  · exact Ideal.mul_mem_right _ _ (factor_vanish B C hi
      (fun hs => hn (eq_of_subset_of_card_le hs h.ge)))
  · exact zero_mem _

theorem rep_exists (hf : Level B C (J.card+1) f) (ht : On T t f) (_hj : J ⊆ T) :
    ∃ g, On (T \ J) (t-J.card) g ∧ Rep B C T J f g := by
  have h : ∀ H, ∃ a : A, (a ≠ 0 → H ⊆ T \ J ∧ H.card = t-J.card) ∧
      (H ⊆ T \ J → f (J ∪ H) - factor B C (J ∪ H) J * (twist A J H * a) ∈ gens B J) := by
    intro H
    by_cases hs : H ⊆ T \ J
    · by_cases hz : f (J ∪ H) = 0
      · exact ⟨0,by simp [hz]⟩
      have hd : Disjoint J H := disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp (hs hh)).2 hi
      have hc := (ht _ hz).2
      rw [card_union_of_disjoint hd] at hc
      obtain ⟨v,hv⟩ := layer_decomp (hf (J ∪ H))
      exact ⟨twist A J H * v J,fun _ => ⟨hs,by omega⟩,fun _ => by
        rw [twist_twice]
        exact layer_residue hv subset_union_left rfl⟩
    exact ⟨0,by simp [hs]⟩
  choose g hg using h
  refine ⟨g,fun H => (hg H).1,?_⟩
  intro H hs
  have he : (J ∪ H) \ J = H := by
    ext i
    by_cases hi : i ∈ H
    · simp [hi,(mem_sdiff.mp (hs hi)).2]
    simp [hi]
  rw [lift,if_pos subset_union_left,he]
  exact (hg H).2 hs

theorem rep_disjoint (hs : H ⊆ T \ J) : Disjoint J H :=
  disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp (hs hh)).2 hi

theorem Rep.diff (h : Rep B C T J f g) (X : E → A) :
    Rep B C T J (D X T f) (D (X * B) (T \ J) g) := by
  intro H hs
  rw [lift_at _ _ _ (rep_disjoint hs),D_apply,D_apply,Finset.sum_apply,Finset.sum_apply,
    mul_sum,mul_sum]
  have he : (∑ i ∈ T, (X i • del i f) (J ∪ H)) =
      ∑ i ∈ T \ J, (X i • del i f) (J ∪ H) := by
    symm
    apply sum_subset sdiff_subset
    intro i hi hj
    have hn : i ∈ J := by simpa [hi] using hj
    simp [del_apply,hn]
  rw [he,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have hn := (mem_sdiff.mp hi).2
  by_cases hit : i ∈ H
  · simp [del_apply,hit]
  have hi' : insert i H ⊆ T \ J := insert_subset_iff.mpr ⟨hi,hs⟩
  have hm := h _ hi'
  rw [lift_at _ _ _ (rep_disjoint hi'),prod_insert hit,twist,prod_insert hit] at hm
  have hm' := (gens B J).mul_mem_left (X i * sign A i J * sign A i H) hm
  simp only [Pi.smul_apply,smul_eq_mul,del_apply,mem_union,hn,hit,or_self,if_false,
    sign_union _ _ (rep_disjoint hs),Pi.mul_apply,twist]
  rw [show insert i (J ∪ H) = J ∪ insert i H by ext; simp]
  convert hm' using 1
  have e := sign_mul i J (1 : A)
  rw [mul_one] at e
  ring_nf
  simp only [← sq] at e
  simp [e]

theorem Rep.wmul (h : Rep B C T J f g) (X : E → A) (hj : J ⊆ T) :
    Rep B C T J (W (X * B) T f) (W X (T \ J) g) := by
  intro H hs
  rw [lift_at _ _ _ (rep_disjoint hs),W_apply,W_apply,Finset.sum_apply,Finset.sum_apply,
    mul_sum,mul_sum,← sum_sdiff hj,add_sub_right_comm,← sum_sub_distrib]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    by_cases hit : i ∈ H
    · have hs' := (erase_subset i H).trans hs
      have hm := h _ hs'
      rw [lift_at _ _ _ (rep_disjoint hs')] at hm
      have hm' := (gens B J).mul_mem_left (X i * B i * sign A i J * sign A i H) hm
      simp only [Pi.smul_apply,smul_eq_mul,put_apply,mem_union,hit,or_true,if_true,
        sign_union _ _ (rep_disjoint hs),Pi.mul_apply,twist,← prod_erase_mul H B hit,
        ← prod_erase_mul H (fun j => sign A j J) hit]
      rw [show (J ∪ H).erase i = J ∪ H.erase i by
        ext k
        by_cases he : k = i
        · simp [he,hn]
        simp [he]]
      unfold twist at hm'
      convert hm' using 1
      ring
    simp [put_apply,hit,hn]
  · apply Submodule.sum_mem
    intro i hi
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (gen_mem B hi))

theorem layer_drop (B C : E → A) (I : Finset E) (i : E) (l : ℕ) :
    layer B C (insert i I) l ≤ layer B C I l := by
  by_cases hi : i ∈ I
  · rw [insert_eq_of_mem hi]
  apply Ideal.span_le.mpr
  rintro _ ⟨J,hj,hc,rfl⟩
  by_cases hm : i ∈ J
  · have hs := subset_insert_iff.mp hj
    have e : insert i I \ J = I \ J.erase i := by
      ext k
      by_cases h : k = i
      · simp [h,hi,hm]
      simp [h]
    rw [factor,e,← mul_prod_erase J C hm,mul_assoc]
    exact Ideal.mul_mem_left _ _ (factor_mem B C hs ((card_erase_lt_of_mem hm).trans hc))
  have hs := (subset_insert_iff_of_notMem hm).mp hj
  rw [factor,insert_sdiff_of_notMem _ hm,prod_insert (by simp [hi]),mul_left_comm]
  exact Ideal.mul_mem_left _ _ (factor_mem B C hs hc)

theorem Level.diff (h : Level B C l f) (T : Finset E) (X : E → A) :
    Level B C l (D X T f) := by
  intro I
  rw [D_apply,Finset.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,del_apply]
  apply Ideal.mul_mem_left
  split
  · exact zero_mem _
  exact Ideal.mul_mem_left _ _ (layer_drop B C I i l (h _))

theorem layer_insert (hi : i ∉ I) {z : A} (hz : z ∈ layer B C I l) :
    B i * z ∈ layer B C (insert i I) l := by
  apply mul_span hz
  rintro _ ⟨J,hj,hc,rfl⟩
  have hm := mt (@hj i) hi
  have h := factor_mem B C (hj.trans (subset_insert i I)) hc
  rwa [factor,insert_sdiff_of_notMem _ hm,prod_insert (by simp [hi]),mul_left_comm] at h

theorem Level.wmul (h : Level B C l f) (T : Finset E) (X : E → A) :
    Level B C l (W (X * B) T f) := by
  intro I
  rw [W_apply,Finset.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,put_apply]
  split
  next hi =>
    have hm := layer_insert (notMem_erase i I) (h (I.erase i))
    rw [insert_erase hi] at hm
    rw [mul_assoc,mul_left_comm (B i)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hm)
  simp

theorem Level.sub (h : Level B C l f) (k : Level B C l g) :
    Level B C l (f-g) := fun I => Submodule.sub_mem _ (h I) (k I)

theorem Level.add (h : Level B C l f) (k : Level B C l g) :
    Level B C l (f+g) := fun I => Submodule.add_mem _ (h I) (k I)

theorem Rep.sub {f' g' : Form E A} (h : Rep B C T J f g) (k : Rep B C T J f' g') :
    Rep B C T J (f-f') (g-g') := by
  intro H hs
  have hm := (gens B J).sub_mem (h _ hs) (k _ hs)
  simp only [lift_at _ _ _ (rep_disjoint hs),Pi.sub_apply,mul_sub] at hm ⊢
  rwa [sub_sub_sub_comm]

theorem Rep.add {f' g' : Form E A} (h : Rep B C T J f g) (k : Rep B C T J f' g') :
    Rep B C T J (f+f') (g+g') := by
  intro H hs
  have hm := (gens B J).add_mem (h _ hs) (k _ hs)
  simp only [lift_at _ _ _ (rep_disjoint hs),Pi.add_apply,mul_add] at hm ⊢
  rwa [add_sub_add_comm]

theorem Rep.zero (h : Rep B C T J 0 g) (p : Pair B C T ⊥ R S)
    (hj : J ⊆ T) (hr : J.card < R) (hc : 0 < S) (hs : H ⊆ T \ J) :
    g H ∈ gens B J := by
  have hm := h H hs
  rw [Pi.zero_apply,zero_sub,Submodule.neg_mem_iff,lift,if_pos subset_union_left] at hm
  have he : (J ∪ H) \ J = H := by
    ext i
    by_cases hi : i ∈ H
    · simp [hi,(mem_sdiff.mp (hs hi)).2]
    simp [hi]
  rw [he] at hm
  have hh := factor_cancel p (union_subset hj (hs.trans sdiff_subset)) subset_union_left hr hc _ hm
  simpa only [twist_twice] using (gens B J).mul_mem_left (twist A J H) hh

theorem Rep.vanish (h : Rep B C T J f g) (hs : I ⊆ T) (hj : J ⊆ I)
    (hz : ∀ H ⊆ T \ J, g H ∈ gens B J) : f I ∈ gens B J := by
  have hs' := sdiff_subset_sdiff hs (Subset.refl J)
  have hm := h _ hs'
  rw [union_sdiff_self_eq_union,union_eq_right.mpr hj,lift,if_pos hj] at hm
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _
    (Ideal.mul_mem_left _ _ (hz _ hs')))).mp hm

noncomputable def lifts (B C : E → A) (T : Finset E) (l : ℕ)
    (g : Finset E → Form E A) : Form E A :=
  ∑ J ∈ T.powersetCard l, lift B C J (g J)

theorem rep_lifts (B C : E → A) (g : Finset E → Form E A)
    (hj : J ⊆ T) (hl : J.card = l) : Rep B C T J (lifts B C T l g) (g J) := by
  intro H _
  rw [lifts,Finset.sum_apply,← add_sum_erase _ _ (mem_powersetCard.mpr ⟨hj,hl⟩),
    add_sub_cancel_left]
  apply Submodule.sum_mem
  intro I hi
  obtain ⟨hne,hI⟩ := mem_erase.mp hi
  exact lift_other _ _ _ (hl.trans (mem_powersetCard.mp hI).2.symm) hne.symm subset_union_left

theorem lifts_level (B C : E → A) (T : Finset E) (l : ℕ) (g : Finset E → Form E A) :
    Level B C (l+1) (lifts B C T l g) := by
  intro I
  rw [lifts,Finset.sum_apply]
  apply Submodule.sum_mem
  intro J hj
  rw [← (mem_powersetCard.mp hj).2]
  exact lift_level _ _ _ _ I

theorem lifts_on (B C : E → A) (g : Finset E → Form E A)
    (h : ∀ J ⊆ T, J.card = l → On (T \ J) t (g J)) :
    On T (t+l) (lifts B C T l g) := by
  intro I hn
  rw [lifts,Finset.sum_apply] at hn
  obtain ⟨J,hj,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hj
  rw [← he]
  exact lift_on _ _ hs (h J hs he) I hne

theorem Level.lower (hf : Level B C (l+1) f) (ht : On T t f) (p : Pair B C T ⊥ R S)
    (hr : l < R) (hc : 0 < S)
    (h : ∀ J ⊆ T, J.card = l → ∃ g, Rep B C T J f g ∧
      ∀ H ⊆ T \ J, g H ∈ gens B J) : Level B C l f := by
  intro I
  by_cases hz : f I = 0
  · rw [hz]; exact zero_mem _
  have hs := (ht I hz).1
  apply layer_lower p hs hr hc (hf I)
  intro J hj he
  obtain ⟨g,hg,hg'⟩ := h J (hj.trans hs) he
  exact hg.vanish hs hj hg'

end Koszul
namespace Koszul
open Finset MvPolynomial
variable {K σ E : Type*} [Field K] [LinearOrder E]
variable {X B C' : E → MvPolynomial σ K} {I J T H : Finset E}
variable {M : Type*} [AddCommGroup M] [DecidableEq M] {w : σ → M}
variable {a b c : M} {f g : Form E (MvPolynomial σ K)} {t l : ℕ}

omit [LinearOrder E] in
theorem span_project {P : Set (MvPolynomial σ K)} (h : ∀ p ∈ P, ∃ m, IsWeightedHomogeneous w p m)
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span P) (m : M) :
    weightedHomogeneousComponent w m p ∈ Ideal.span P := by
  suffices ∀ q : MvPolynomial σ K, weightedHomogeneousComponent w m (q*p) ∈ Ideal.span P by
    simpa using this 1
  induction hp using Submodule.span_induction with
  | mem z hz =>
    intro q
    obtain ⟨n,hn⟩ := h z hz
    rw [mul_comm q,show m = n+(m-n) by abel,weighted_mul hn]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span hz)
  | zero => simp
  | add z u _ _ hz hu =>
    intro q
    rw [mul_add,map_add]
    exact Submodule.add_mem _ (hz q) (hu q)
  | smul r z _ hz =>
    intro q
    rw [smul_eq_mul,← mul_assoc]
    exact hz _

omit [LinearOrder E] [DecidableEq M] in
theorem gr_prod (hb : ∀ i ∈ I, IsWeightedHomogeneous w (B i) b) :
    IsWeightedHomogeneous w (∏ i ∈ I, B i) (I.card • b) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isWeightedHomogeneous_C w (1 : K)
  | @insert i I hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_smul,one_smul,add_comm]
    exact (hb i (mem_insert_self _ _)).mul (ih fun j hj => hb j (mem_insert_of_mem hj))

omit [DecidableEq M] in
theorem gr_twist (K : Type*) [Field K] (w : σ → M) (J H : Finset E) :
    IsWeightedHomogeneous w (twist (MvPolynomial σ K) J H) 0 := by
  simpa [twist] using gr_prod (I := H) (fun j _ => sign_gr K w j J)

omit [DecidableEq M] in
theorem gr_factor (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) (I J : Finset E) :
    IsWeightedHomogeneous w (factor B C' I J) (J.card • c + (I \ J).card • b) :=
  (gr_prod (fun j _ => hc j)).mul (gr_prod (fun i _ => hb i))

theorem Level.part (h : Level B C' l f) (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) (m : M) :
    Level B C' l (part w m f) := by
  intro I
  exact span_project (w := w) (by
    rintro _ ⟨J,_,_,rfl⟩
    exact ⟨_,gr_factor hb hc _ _⟩) (h I) m

omit [DecidableEq M] in
theorem gr_lift (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) (ho : On (T \ J) t g)
    (hg : Gr w a g) : Gr w (J.card • c + t • b + a) (lift B C' J g) := by
  intro I
  unfold lift
  split
  · by_cases h : g (I \ J) = 0
    · rw [h,mul_zero,mul_zero]
      exact isWeightedHomogeneous_zero _ _ _
    have e := (gr_factor hb hc I J).mul ((gr_twist K w J (I \ J)).mul (hg (I \ J)))
    rwa [(ho _ h).2,zero_add] at e
  exact isWeightedHomogeneous_zero _ _ _

theorem Rep.part (h : Rep B C' T J f g) (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) (ho : On (T \ J) t g)
    (a : M) : Rep B C' T J (part w (J.card • c + t • b + a) f) (part w a g) := by
  intro H hs
  have hm := span_project (w := w) (by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,hb i⟩) (h _ hs) (J.card • c + t • b + a)
  rw [map_sub,lift_at _ _ _ (rep_disjoint hs)] at hm
  rw [lift_at _ _ _ (rep_disjoint hs)]
  by_cases hz : g H = 0
  · simpa [Koszul.part,hz,gens] using hm
  have he := (ho H hz).2
  have hp := (gr_prod (I := J) (fun j _ => hc j)).mul (gr_prod (I := H) (fun j _ => hb j))
  rw [he] at hp
  rw [weighted_mul hp] at hm
  have htw := weighted_mul (gr_twist K w J H) (g H) a
  rw [zero_add] at htw
  rw [htw] at hm
  exact hm

theorem rep_graded (hf : Level B C' (J.card+1) f) (ht : On T t f) (hj : J ⊆ T)
    (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) (hg : Gr w a f) :
    ∃ g, On (T \ J) (t-J.card) g ∧
      Gr w (a - (J.card • c + (t-J.card) • b)) g ∧ Rep B C' T J f g := by
  obtain ⟨g,ho,hr⟩ := rep_exists hf ht hj
  refine ⟨part _ _ g,ho.part _ _,gr_part _ _ _,?_⟩
  have he := hr.part hb hc ho (a - (J.card • c + (t-J.card) • b))
  rwa [add_sub_cancel,hg.part_eq] at he

omit [DecidableEq M] in
theorem gr_lifts (hb : ∀ i, IsWeightedHomogeneous w (B i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (C' i) c) {v : Finset E → Form E (MvPolynomial σ K)}
    (h : ∀ J ⊆ T, J.card = l → On (T \ J) t (v J) ∧ Gr w a (v J)) :
    Gr w (l • c + t • b + a) (lifts B C' T l v) := by
  intro I
  rw [lifts,Finset.sum_apply]
  apply IsWeightedHomogeneous.sum
  intro J hj
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hj
  obtain ⟨ho,hg⟩ := h J hs he
  simpa only [he] using gr_lift hb hc ho hg I

end Koszul

namespace Koszul
open Finset
variable {A E : Type*} [CommRing A] [LinearOrder E] {B C : E → A} {T J : Finset E}
variable {R S l t : ℕ} {f g : Form E A}

def Van (B : E → A) (T J : Finset E) (f : Form E A) : Prop :=
  ∀ I ⊆ T, J ⊆ I → f I ∈ gens B J

theorem Rep.toVan (h : Rep B C T J f g) (hz : ∀ H ⊆ T \ J, g H ∈ gens B J) :
    Van B T J f := fun _ hs hj => h.vanish hs hj hz

theorem Van.rep (h : Van B T J f) (hj : J ⊆ T) (C : E → A) :
    Rep B C T J f 0 := by
  intro H hs
  simpa [lift] using h _ (union_subset hj (hs.trans sdiff_subset)) subset_union_left

theorem Van.diff (h : Van B T J f) (hj : J ⊆ T) (X : E → A) :
    Van B T J (D X T f) :=
  ((h.rep hj B).diff X).toVan (by simp)

theorem Van.wmul (h : Van B T J f) (hj : J ⊆ T) (X : E → A) :
    Van B T J (W (X * B) T f) :=
  ((h.rep hj B).wmul X hj).toVan (by simp)

omit [LinearOrder E] in
theorem Van.add (h : Van B T J f) (k : Van B T J g) : Van B T J (f+g) :=
  fun I hi hj => Submodule.add_mem _ (h I hi hj) (k I hi hj)

theorem van_lift (B C : E → A) (T : Finset E) {H : Finset E}
    (hne : J ≠ H) (hc : J.card = H.card) (g : Form E A) :
    Van B T J (lift B C H g) := fun _ _ hi => lift_other _ _ g hc hne hi

/-- Correct one value, leaving the others at this level unchanged. -/
def Patch (B C : E → A) (T J : Finset E) (f g : Form E A) : Prop :=
  Level B C (J.card+1) g ∧ Van B T J (f-g) ∧
    ∀ H ⊆ T, H.card = J.card → H ≠ J → Van B T H g

theorem descend (p : Pair B C T ⊥ R S) (hr : l ≤ R) (hc : 0 < S)
    (P Q : Form E A → Prop) (hq : Q 0) (ha : ∀ u v, Q u → Q v → Q (u+v))
    (hp : ∀ u, P u → On T t u) (hs : ∀ u v, P u → Q v → P (u-v))
    (step : ∀ k < l, ∀ u, P u → Level B C (k+1) u →
      ∀ J ⊆ T, J.card = k → ∃ v, Q v ∧ Patch B C T J u v)
    (hf : P f) (hl : Level B C l f) : Q f := by
  induction l generalizing f with
  | zero =>
    have e : f = 0 := by
      ext I
      simpa [layer_zero] using hl I
    rwa [e]
  | succ l ih =>
    have aux : ∀ J, ∃ v, J ∈ T.powersetCard l → Q v ∧ Patch B C T J f v := by
      intro J
      by_cases hj : J ∈ T.powersetCard l
      · obtain ⟨hs,he⟩ := mem_powersetCard.mp hj
        obtain ⟨v,hv⟩ := step l (by omega) f hf hl J hs he
        exact ⟨v,fun _ => hv⟩
      exact ⟨0,fun h => False.elim (hj h)⟩
    choose v hv using aux
    let u := ∑ J ∈ T.powersetCard l, v J
    have hu : Q u := by
      unfold u
      exact sum_induction _ _ ha hq (fun j hj => (hv j hj).1)
    have hu' : Level B C (l+1) u := by
      intro I
      unfold u
      rw [Finset.sum_apply]
      apply Submodule.sum_mem
      intro J hj
      rw [← (mem_powersetCard.mp hj).2]
      exact (hv J hj).2.1 I
    have hfu := hs _ _ hf hu
    have hlevel : Level B C l (f-u) := by
      apply (hl.sub hu').lower (hp _ hfu) p (by omega) hc
      intro J hj he
      have hj' := mem_powersetCard.mpr ⟨hj,he⟩
      refine ⟨0,Van.rep ?_ hj C,by simp⟩
      intro I hi hjI
      unfold u
      rw [Pi.sub_apply,Finset.sum_apply,← add_sum_erase _ _ hj',← sub_sub]
      refine Submodule.sub_mem _ ((hv J hj').2.2.1 I hi hjI) ?_
      apply Submodule.sum_mem
      intro H hh
      obtain ⟨hne,hm⟩ := mem_erase.mp hh
      exact (hv H hm).2.2.2 J hj (he.trans (mem_powersetCard.mp hm).2.symm)
        hne.symm I hi hjI
    have hq' := ih (by omega) (fun k hk => step k (by omega)) hfu hlevel
    simpa using ha _ _ hq' hu

theorem Level.mono {m : ℕ} (hf : Level B C l f) (hm : l ≤ m) : Level B C m f :=
  fun I => layer_mono _ _ _ hm (hf I)

theorem Level.cap (hf : Level B C l f) (ht : On T t f) : Level B C (t+1) f := by
  intro I
  by_cases he : f I = 0
  · rw [he]; exact zero_mem _
  have h : layer B C I l ≤ layer B C I (t+1) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨J,hj,_,rfl⟩
    exact factor_mem B C hj (by have := card_le_card hj; have := (ht I he).2; omega)
  exact h (hf I)

theorem Level.flip (hf : Level B C l f) (ht : On T t f) : Level C B (t+1) f := by
  intro I
  by_cases he : f I = 0
  · rw [he]; exact zero_mem _
  have h : layer B C I l ≤ layer C B I (t+1) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨J,hj,_,rfl⟩
    have h' := factor_mem C B (sdiff_subset : I \ J ⊆ I)
      (by rw [card_sdiff_of_subset hj,(ht I he).2]; omega : (I \ J).card < t+1)
    rwa [factor,Finset.sdiff_sdiff_eq_self hj,mul_comm] at h'
  exact h (hf I)

theorem layer_insert_other {i : E} (hi : i ∉ I) {z : A} (hz : z ∈ layer B C I l) :
    C i * z ∈ layer B C (insert i I) (l+1) := by
  apply mul_span hz
  rintro _ ⟨J,hj,hc,rfl⟩
  have hm := mt (@hj i) hi
  have h := factor_mem B C (insert_subset_insert i hj)
    (by rw [card_insert_of_notMem hm]; omega : (insert i J).card < l+1)
  rwa [factor,insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem
    (fun h => hi (mem_sdiff.mp h).1),prod_insert hm,mul_assoc] at h

theorem Level.wmul_other (h : Level B C l f) (T : Finset E) (X : E → A) :
    Level B C (l+1) (W (X * C) T f) := by
  intro I
  rw [W_apply,Finset.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,put_apply]
  split
  next hi =>
    have hm := layer_insert_other (notMem_erase i I) (h (I.erase i))
    rw [insert_erase hi] at hm
    rw [mul_assoc,mul_left_comm (C i)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hm)
  simp

open MvPolynomial
variable {K σ : Type*} [Field K] {M : Type*} [AddCommGroup M]
variable {w : σ → M} {a b c : M} {U V : E → MvPolynomial σ K}
variable {u v : Form E (MvPolynomial σ K)}

omit [LinearOrder E] in
theorem weight_nonneg (e : M →+ ℤ) (he : ∀ i, 0 ≤ e (w i))
    {q : MvPolynomial σ K} (hg : IsWeightedHomogeneous w q a) (hq : q ≠ 0) : 0 ≤ e a := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hq
  rw [← hg (mem_support_iff.mp hd),Finsupp.weight_apply,Finsupp.sum,map_sum]
  apply sum_nonneg
  intro i _
  rw [map_nsmul]
  exact nsmul_nonneg (he i) _

theorem Level.by_degree (h : Level U V l u) (hg : Gr w a u) (e : M →+ ℤ)
    (he : ∀ i, 0 ≤ e (w i)) (hb : ∀ i, IsWeightedHomogeneous w (U i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (V i) c) (h0 : e b = 0) (h1 : e c = 1)
    (ht : e a ≤ t) : Level U V (t+1) u := by
  classical
  intro I
  have aux : ∀ z ∈ layer U V I l, ∀ q : MvPolynomial σ K,
      weightedHomogeneousComponent w a (q*z) ∈ layer U V I (t+1) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rintro q
      obtain ⟨J,hj,_,rfl⟩ := hz
      let m := J.card • c + (I \ J).card • b
      rw [mul_comm q,show a = m+(a-m) by abel,weighted_mul (gr_factor hb hc _ _)]
      by_cases hjt : J.card < t+1
      · exact Ideal.mul_mem_right _ _ (factor_mem _ _ hj hjt)
      have hz : weightedHomogeneousComponent w (a-m) q = 0 := by
        by_contra hn
        have h' := weight_nonneg e he (weighted_component q w (a-m)) hn
        simp [m,h0,h1] at h'
        omega
      rw [hz,mul_zero]; exact zero_mem _
    | zero => simp
    | add z z' _ _ hz hz' =>
      intro q
      rw [mul_add,map_add]
      exact Submodule.add_mem _ (hz q) (hz' q)
    | smul r z _ hz =>
      intro q
      rw [smul_eq_mul,← mul_assoc]
      exact hz _
  simpa [(hg I).weightedHomogeneousComponent_same] using aux _ (h I) 1

def Slice (U V : E → MvPolynomial σ K) (T : Finset E) (t : ℕ)
    (w : σ → M) (a : M) (u : Form E (MvPolynomial σ K)) : Prop :=
  On T t u ∧ Gr w a u ∧ Level U V (t+1) u

theorem slice_zero (U V : E → MvPolynomial σ K) (T : Finset E) (t : ℕ) (w : σ → M)
    (a : M) : Slice U V T t w a 0 :=
  ⟨by simp [On],fun _ => isWeightedHomogeneous_zero _ _ _,fun _ => zero_mem _⟩

theorem Slice.add (h : Slice U V T t w a u) (k : Slice U V T t w a v) :
    Slice U V T t w a (u+v) :=
  ⟨h.1.add k.1,fun I => (h.2.1 I).add (k.2.1 I),h.2.2.add k.2.2⟩

theorem Slice.sub (h : Slice U V T t w a u) (k : Slice U V T t w a v) :
    Slice U V T t w a (u-v) :=
  ⟨h.1.sub k.1,fun I => (h.2.1 I).sub (k.2.1 I),h.2.2.sub k.2.2⟩

theorem Slice.flip (h : Slice U V T t w a u) : Slice V U T t w a u :=
  ⟨h.1,h.2.1,h.2.2.flip h.1⟩

variable {X Z : E → MvPolynomial σ K} {d z : M}

theorem Slice.diff (h : Slice U V T (t+1) w a u)
    (hx : ∀ i, IsWeightedHomogeneous w (X i) d) :
    Slice U V T t w (d+a) (D X T u) :=
  ⟨h.1.diff _,h.2.1.diff (fun i _ => hx i),(h.2.2.diff _ _).cap (h.1.diff _)⟩

theorem Slice.wmul (h : Slice U V T t w a u)
    (hz : ∀ i, IsWeightedHomogeneous w (Z i) z)
    (hb : ∀ i, IsWeightedHomogeneous w (U i) b) :
    Slice U V T (t+1) w (z+b+a) (W (Z*U) T u) :=
  ⟨h.1.wmul _,h.2.1.wmul (fun i _ => (hz i).mul (hb i)),(h.2.2.wmul _ _).mono (by omega)⟩

theorem lift_homogeneous (hb : ∀ i, IsWeightedHomogeneous w (U i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (V i) c) (hj : J ⊆ T)
    (ht : On (T \ J) t u) (hg : Gr w a u) :
    Slice U V T (t+J.card) w (J.card • c + t • b + a) (lift U V J u) :=
  ⟨lift_on _ _ hj ht,gr_lift hb hc ht hg,(lift_level _ _ _ _).mono (by omega)⟩

theorem lift_prev (hb : ∀ i, IsWeightedHomogeneous w (U i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (V i) c) (hj : J ⊆ T)
    (hj' : J.card ≤ t) (ht : PredOn (T \ J) (t-J.card) u)
    (hg : Gr w (a - (J.card • c + (t-J.card) • b) - z) u) :
    Slice U V T (t-1) w (a-(z+b)) (lift U V J u) := by
  by_cases h : J.card = t
  · have he : u = 0 := by
      ext I : 1
      by_contra hn
      have := (ht I hn).2
      omega
    rw [he,show lift U V J 0 = 0 by ext; simp [lift]]
    exact slice_zero U V T (t-1) w (a-(z+b))
  have ho : On (T \ J) (t-J.card-1) u := by
    intro I hi
    obtain ⟨hs,he⟩ := ht I hi
    exact ⟨hs,by omega⟩
  have hp := lift_homogeneous hb hc hj ho hg
  rw [show t - J.card - 1 + J.card = t-1 by omega] at hp
  have eq : (t-J.card) • b = (t-J.card-1) • b + b := by
    rw [← succ_nsmul,show t-J.card-1+1 = t-J.card by omega]
  rw [eq] at hp
  convert hp using 1
  abel

def Solved (U V X Z : E → MvPolynomial σ K) (T : Finset E) (t : ℕ)
    (w : σ → M) (a d z : M) (u : Form E (MvPolynomial σ K)) : Prop :=
  ∃ q k, Slice U V T (t+1) w (a-d) q ∧ Slice U V T (t-1) w (a-z) k ∧
    D X T q + W (Z*U) T k = u

theorem Solved.add (h : Solved U V X Z T t w a d z u)
    (h' : Solved U V X Z T t w a d z v) : Solved U V X Z T t w a d z (u+v) := by
  obtain ⟨q,k,hq,hk,rfl⟩ := h
  obtain ⟨q',k',hq',hk',rfl⟩ := h'
  exact ⟨q+q',k+k',hq.add hq',hk.add hk',by rw [map_add,map_add]; abel⟩

theorem Solved.slice (h : Solved U V X Z T t w a d (z+b) u)
    (hx : ∀ i, IsWeightedHomogeneous w (X i) d)
    (hz : ∀ i, IsWeightedHomogeneous w (Z i) z)
    (hb : ∀ i, IsWeightedHomogeneous w (U i) b) (ht : 1 ≤ t) :
    Slice U V T t w a u := by
  obtain ⟨q,k,hq,hk,rfl⟩ := h
  have h1 := hq.diff hx
  have h2 := hk.wmul hz hb
  rw [add_sub_cancel] at h1
  rw [Nat.sub_add_cancel ht,add_sub_cancel] at h2
  exact h1.add h2

theorem solve_patch (hb : ∀ i, IsWeightedHomogeneous w (U i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (V i) c) (hj : J ⊆ T) (hj' : J.card ≤ t)
    (h : Rep U V T J u v)
    {q k : Form E (MvPolynomial σ K)}
    (hq : On (T \ J) (t-J.card+1) q)
    (hgq : Gr w (a - (J.card • c + (t-J.card) • b) - (d+b)) q)
    (hk : PredOn (T \ J) (t-J.card) k)
    (hgk : Gr w (a - (J.card • c + (t-J.card) • b) - z) k)
    (he : ∀ H ⊆ T \ J, (v - (D (X*U) (T \ J) q + W Z (T \ J) k)) H ∈ gens U J) :
    ∃ r, Solved U V X Z T t w a d (z+b) r ∧ Patch U V T J u r := by
  have h1 := lift_homogeneous hb hc hj hq hgq
  rw [show t-J.card+1+J.card = t+1 by omega,succ_nsmul,
    show J.card • c + ((t-J.card) • b + b) +
      (a - (J.card • c + (t-J.card) • b) - (d+b)) = a-d by abel] at h1
  refine ⟨_,⟨_,_,h1,lift_prev hb hc hj hj' hk hgk,rfl⟩,?_,?_,?_⟩
  · exact ((lift_level _ _ _ _).diff _ _).add ((lift_level _ _ _ _).wmul _ _)
  · exact (h.sub (((rep_lift _ _ _ _ q).diff X).add
      ((rep_lift _ _ _ _ k).wmul Z hj))).toVan he
  · intro H hs he hn
    exact ((van_lift _ _ T hn he _).diff hs X).add ((van_lift _ _ T hn he _).wmul hs Z)

def LocalSolved (U X Z : E → MvPolynomial σ K) (T J : Finset E) (t : ℕ)
    (w : σ → M) (a d z : M) (v : Form E (MvPolynomial σ K)) : Prop :=
  ∃ q k, On (T \ J) (t+1) q ∧ Gr w (a-d) q ∧ PredOn (T \ J) t k ∧ Gr w (a-z) k ∧
    ∀ H ⊆ T \ J, (v - (D (X*U) (T \ J) q + W Z (T \ J) k)) H ∈ gens U J

theorem graded_descent [DecidableEq M] (p : Pair U V T ⊥ R S)
    (hr : l < R) (hs : 0 < S) (ht : 1 ≤ t) (hl : l ≤ t)
    (hb : ∀ i, IsWeightedHomogeneous w (U i) b)
    (hc : ∀ i, IsWeightedHomogeneous w (V i) c)
    (hx : ∀ i, IsWeightedHomogeneous w (X i) d)
    (hz : ∀ i, IsWeightedHomogeneous w (Z i) z)
    (P : Form E (MvPolynomial σ K) → Prop)
    (sub : ∀ f q k, P f → P (f - (D X T q + W (Z*U) T k)))
    (hsolve : ∀ J ⊆ T, J.card ≤ l → ∀ f v, P f → Rep U V T J f v →
      On (T \ J) (t-J.card) v → Gr w (a - (J.card • c + (t-J.card) • b)) v →
      LocalSolved U X Z T J (t-J.card) w (a - (J.card • c + (t-J.card) • b)) (d+b) z v)
    (hu : Slice U V T t w a u) (hp : P u) (hlev : Level U V (l+1) u) :
    Solved U V X Z T t w a d (z+b) u := by
  apply descend p hr hs (fun f => Slice U V T t w a f ∧ P f)
    (Solved U V X Z T t w a d (z+b)) ?_ (fun _ _ => Solved.add)
    (fun _ h => h.1.1) ?_ ?_ ⟨hu,hp⟩ hlev
  · exact ⟨0,0,slice_zero U V T _ w _,slice_zero U V T _ w _,by simp⟩
  · intro f g hf hg
    refine ⟨hf.1.sub (hg.slice hx hz hb ht),?_⟩
    obtain ⟨q,k,_,_,rfl⟩ := hg
    exact sub f q k hf.2
  · intro k hk f hf hL J hj he
    rw [← he] at hL
    obtain ⟨v,hv,hg,hrep⟩ := rep_graded hL hf.1.1 hj hb hc hf.1.2.1
    obtain ⟨q,r,hq,hgq,hk,hgk,eq⟩ := hsolve J hj (by omega) f v hf.2 hrep hv hg
    exact solve_patch hb hc hj (by omega) hrep hq hgq hk hgk eq



end Koszul
namespace Koszul
open Finset MvPolynomial

abbrev Deg := ℤ × ℤ × ℤ
def dx : Deg := (1,0,0)
def dy : Deg := (0,1,0)
def dv : Deg := (0,0,1)
def da : Deg := (2,1,0)
def pre (D j : ℕ) : Deg := (j,j,D)
def post (D u j : ℕ) : Deg := (j,(D:ℤ)-u+j,u)

variable {K E σ : Type*} [Field K] [LinearOrder E]
variable {X L V : E → MvPolynomial σ K} {T : Finset E} {w : σ → Deg}
variable {m u h r s : ℕ} {f : Form E (MvPolynomial σ K)}

def Window (r s m u h : ℕ) : Prop :=
  r+s = 3*m ∧ m+1 ≤ r ∧ m+1 ≤ s ∧ 3 ∣ m ∧ 0 < u ∧ u ≤ m-2 ∧
  h = u/2 + 1 ∧ 2*h ≤ m-1 ∧
  (u = 2*m-1-r ∨ (u = 2*m-r ∧ 3 ∣ 2*m-1-r))

theorem window_exists (hrs : r+s = 3*m) (hr : m+1 ≤ r) (hs : m+1 ≤ s)
    (hm : 3 ∣ m) (ho : Odd m) (hn : 3 ≤ m) :
    ∃ u h, Window r s m u h ∧ ¬ 3 ∣ u := by
  obtain ⟨k,hk⟩ := ho
  let u := if 3 ∣ 2*m-1-r then 2*m-r else 2*m-1-r
  refine ⟨u,u/2+1,?_⟩
  unfold Window u
  split <;> omega

theorem Window.top_cases (hwin : Window r s m u h) {l : ℕ} (hl : l ≤ u)
    {d : ℕ} (hd : (d:ℤ) = ((m-1:ℕ):ℤ)-u-h+l) :
    (2*h-l + 2*d + 1 ≤ r ∧ (h:ℤ) + d + 2 < ((s+1-l:ℕ):ℤ)) ∨
    (2*h-l + 2*d + 2 = r ∧ (h:ℤ) + d + 2 = ((s+1-l:ℕ):ℤ) ∧ s+1-l < r) := by
  unfold Window at hwin
  omega

theorem anticomm (hc : ∑ i ∈ T, X i * (X^2 * L) i = 0) (f : Form E (MvPolynomial σ K)) :
    D X T (W (X^2 * L) T f) = - W (X^2 * L) T (D X T f) := by
  apply eq_neg_of_add_eq_zero_left
  rw [D_W,hc,zero_smul]

structure TransferData (T : Finset E) (X L V : E → MvPolynomial σ K)
    (w : σ → Deg) (n u h : ℕ) (F : Form E (MvPolynomial σ K) →+ Form E (MvPolynomial σ K)) :
    Prop where
  hx : ∀ i, IsWeightedHomogeneous w (X i) dx
  hl : ∀ i, IsWeightedHomogeneous w (L i) dy
  hv : ∀ i, IsWeightedHomogeneous w (V i) dv
  cubic : ∑ i ∈ T, X i * (X^2 * L) i = 0
  image : ∀ j, 1 ≤ j → j ≤ h → ∀ f, Slice L V T (2*j) w (pre n j) f →
    Slice L V T (2*j) w (post n u j) (F f)
  diff : ∀ f, F (D X T f) = D X T (F f)
  wedge : ∀ f, F (W (X^2 * L) T f) = W (X^2 * L) T (F f)

variable {n : ℕ} {F : Form E (MvPolynomial σ K) →+ Form E (MvPolynomial σ K)}

theorem Slice.neg {a : Deg} {t : ℕ} (hf : Slice L V T t w a f) : Slice L V T t w a (-f) := by
  simpa using (slice_zero L V T t w a).sub hf

theorem TransferData.tower (tr : TransferData T X L V w n u h F)
    (up : ∀ j, 1 ≤ j → j < h → ∀ f, Slice L V T (2*j) w (pre n j) f →
      D X T (W (X^2 * L) T f) = 0 →
      ∃ g, Slice L V T (2*(j+1)) w (pre n (j+1)) g ∧ D X T g = W (X^2 * L) T f)
    (top : ∀ p, Slice L V T (2*h) w (post n u h) p → D X T (W (X^2 * L) T p) = 0 →
      Solved L V X (X^2) T (2*h) w (post n u h) dx da p)
    (down : ∀ j, 1 ≤ j → j < h → ∀ p, Slice L V T (2*j) w (post n u j) p →
      W (X^2 * L) T p = 0 →
      ∃ k, Slice L V T (2*j-1) w (post n u j-da) k ∧ W (X^2 * L) T k = p)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ h)
    (hf : Slice L V T (2*j) w (pre n j) f) (hd : D X T (W (X^2 * L) T f) = 0) :
    Solved L V X (X^2) T (2*j) w (post n u j) dx da (F f) := by
  induction hj' using Nat.decreasingInduction generalizing f with
  | self =>
    apply top _ (tr.image _ hj le_rfl _ hf)
    rw [← tr.wedge,← tr.diff,hd,map_zero]
  | of_succ j hj' ih =>
    obtain ⟨g,hg,eg⟩ := up j hj hj' f hf hd
    have hgd : D X T (W (X^2 * L) T g) = 0 := by
      rw [anticomm tr.cubic,eg,W_W,neg_zero]
    obtain ⟨q,k,_,hk,ek⟩ := ih (by omega) hg hgd
    have ek' : W (X^2 * L) T (F f + D X T k) = 0 := by
      rw [map_add,← tr.wedge,← eg,tr.diff,← ek,map_add,D_D,zero_add,anticomm tr.cubic,
        neg_add_cancel]
    rw [show 2*(j+1)-1 = 2*j+1 by omega,
      show post n u (j+1)-da = post n u j-dx by
        ext <;> simp [post,da,dx] <;> omega] at hk
    have hdk := hk.diff tr.hx
    rw [add_sub_cancel] at hdk
    obtain ⟨k',hk',ek''⟩ := down j hj hj' _ ((tr.image j hj (by omega) _ hf).add hdk) ek'
    exact ⟨-k,k',hk.neg,hk',by rw [map_neg,ek'']; abel⟩

theorem tower_start {p : Form E (MvPolynomial σ K)}
    (hw : ∀ i, 0 ≤ (w i).1)
    (hsol : Solved L V X (X^2) T 2 w (post n u 1) dx da p) :
    ∃ q, Slice L V T 3 w (post n u 1-dx) q ∧ D X T q = p := by
  obtain ⟨q,k,hq,hk,e⟩ := hsol
  have hz : k = 0 := by
    ext I : 1
    by_contra h
    have hn := weight_nonneg (AddMonoidHom.fst ℤ (ℤ × ℤ)) hw (hk.2.1 I) h
    norm_num [post,da] at hn
  rw [hz,map_zero,add_zero] at e
  exact ⟨q,hq,e⟩

def ClosedMod (U : E → MvPolynomial σ K) (T J : Finset E) (f : Form E (MvPolynomial σ K)) :
    Prop := ∀ H ⊆ T \ J, f H ∈ gens U J

def residual (a b c : Deg) (t l : ℕ) : Deg := a - (l • c + (t-l) • b)

/-- The three kinds of equations on the quotient values. -/
structure ResidueData (T : Finset E) (X L V : E → MvPolynomial σ K)
    (w : σ → Deg) (r s : ℕ) : Prop where
  pairs : Pair L V T ⊥ (s+1) (s+2)
  nonneg : ∀ i, 0 ≤ (w i).1 ∧ 0 ≤ (w i).2.1 ∧ 0 ≤ (w i).2.2
  positive : ∀ J ⊆ T, J.card < s+2 → ∀ t (a : Deg) f, 1 ≤ t → 0 < a.1 → 0 < a.2.2 →
    On (T \ J) t f → Gr w a f → ClosedMod V T J (D (X*V) (T \ J) f) →
    LocalSolved V X 0 T J t w a (dx+dv) 0 f
  pure : ∀ J ⊆ T, J.card < s+1 → ∀ t (a : Deg) f, t < r →
    On (T \ J) t f → Gr w a f → ClosedMod L T J (W (X^2) (T \ J) f) →
    LocalSolved L 0 (X^2) T J t w a (0+dy) (2,0,0) f
  ordinary : ∀ J ⊆ T, J.card < s+1 → ∀ t (a : Deg) f, 1 ≤ t → 0 ≤ a.1 →
    (∀ d : ℕ, (d:ℤ) = a.2.1 →
      (t+2*d+1 ≤ r ∧ a.1+d+2 < ((s+1-J.card:ℕ):ℤ)) ∨
      (t+2*d+2 = r ∧ a.1+d+2 = ((s+1-J.card:ℕ):ℤ) ∧ s+1-J.card < r)) →
    On (T \ J) t f → Gr w a f →
    ClosedMod L T J (D (X*L) (T \ J) (W (X^2) (T \ J) f)) →
    LocalSolved L X (X^2) T J t w a (dx+dy) (2,0,0) f

theorem TransferData.sq (tr : TransferData T X L V w n u h F) (i : E) :
    IsWeightedHomogeneous w ((X^2) i) (2,0,0) := (tr.hx i).pow 2

theorem transfer_up (tr : TransferData T X L V w (m-1) u h F)
    (hw : Window r s m u h) (e : ResidueData T X L V w r s)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j < h) (f : Form E (MvPolynomial σ K))
    (hf : Slice L V T (2*j) w (pre (m-1) j) f)
    (hd : D X T (W (X^2 * L) T f) = 0) :
    ∃ g, Slice L V T (2*(j+1)) w (pre (m-1) (j+1)) g ∧ D X T g = W (X^2 * L) T f := by
  unfold Window at hw
  have ht := (hf.wmul tr.sq tr.hl).flip
  have hlev := ht.2.2.by_degree ht.2.1
    ((AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ)))
    (fun i => (e.nonneg i).2.1) tr.hv tr.hl rfl rfl
    (show (((2,0,0) + dy + pre (m-1) j : Deg).2.1) ≤ ((j+1:ℕ):ℤ) by simp [dy,pre]; omega)
  have hs := graded_descent e.pairs.swap (by omega : j+1 < s+2) (by omega) (by omega : 1 ≤ 2*j+1)
    (by omega) tr.hv tr.hl tr.hx (fun _ => isWeightedHomogeneous_zero _ w 0)
    (fun v => D X T v = 0) (by
      intro a q k h
      simp [map_sub,h,D_D,W]) (by
      intro J hJ hc a v ha hv ho hg
      have rep := hv.diff X
      rw [ha] at rep
      apply e.positive J hJ (by omega) _ _ _ (by omega) _ _ ho hg
      · exact fun _ hH => rep.zero e.pairs.swap hJ (by omega) (by omega) hH
      · simp [pre,dy,dv]; omega
      · simp [pre,dy,dv]; omega) ht hd hlev
  obtain ⟨g,k,hg,_,eg⟩ := hs
  rw [show (fun _ => 0) * V = 0 by ext; simp,show W (0 : E → MvPolynomial σ K) T = 0 by simp [W],LinearMap.zero_apply,add_zero] at eg
  rw [show 2*j+1+1 = 2*(j+1) by omega,show ((2,0,0) : Deg) + dy + pre (m-1) j - dx =
    pre (m-1) (j+1) by ext <;> simp [pre,dy,dx] <;> omega] at hg
  exact ⟨g,hg.flip,eg⟩

theorem transfer_down (tr : TransferData T X L V w (m-1) u h F)
    (hw : Window r s m u h) (e : ResidueData T X L V w r s)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j < h) (f : Form E (MvPolynomial σ K))
    (hf : Slice L V T (2*j) w (post (m-1) u j) f)
    (hd : W (X^2 * L) T f = 0) :
    ∃ k, Slice L V T (2*j-1) w (post (m-1) u j-da) k ∧ W (X^2 * L) T k = f := by
  unfold Window at hw
  have hs := graded_descent e.pairs (by omega : 2*j < s+1) (by omega) (by omega : 1 ≤ 2*j)
    le_rfl tr.hl tr.hv (fun _ => isWeightedHomogeneous_zero _ w 0) tr.sq
    (fun v => W (X^2 * L) T v = 0) (by
      intro v q k h
      simp [D,map_sub,h,W_W]) (by
      intro J hJ hc a v ha hv ho hg
      have rep := hv.wmul (X^2) hJ
      rw [ha] at rep
      apply e.pure J hJ (by omega) _ _ _ (by omega) ho hg
      exact fun _ hH => rep.zero e.pairs hJ (by omega) (by omega) hH) hf hd hf.2.2
  obtain ⟨q,k,_,hk,ek⟩ := hs
  simp [D] at ek
  exact ⟨k,hk,ek⟩

theorem transfer_top (tr : TransferData T X L V w (m-1) u h F)
    (hw : Window r s m u h) (e : ResidueData T X L V w r s)
    (f : Form E (MvPolynomial σ K)) (hf : Slice L V T (2*h) w (post (m-1) u h) f)
    (hd : D X T (W (X^2 * L) T f) = 0) :
    Solved L V X (X^2) T (2*h) w (post (m-1) u h) dx da f := by
  have hw' := hw
  unfold Window at hw'
  have hlev := hf.2.2.by_degree hf.2.1
    ((AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ)))
    (fun i => (e.nonneg i).2.2) tr.hl tr.hv rfl rfl (le_refl (u:ℤ))
  refine graded_descent e.pairs (by omega : u < s+1) (by omega) (by omega : 1 ≤ 2*h)
    (by omega) tr.hl tr.hv tr.hx tr.sq (fun v => D X T (W (X^2 * L) T v) = 0)
    ?_ ?_ hf hd hlev
  · intro v q k h
    rw [map_sub,map_add,W_W,add_zero,map_sub,h,anticomm tr.cubic,D_D,map_zero,neg_zero,sub_zero]
  intro J hJ hc a v ha hv ho hg
  have rep := (hv.wmul (X^2) hJ).diff X
  rw [ha] at rep
  refine e.ordinary J hJ (by omega) _ _ _ (by omega) ?_ ?_ ho hg
    (fun _ hH => rep.zero e.pairs hJ (by omega) (by omega) hH)
  · simp [post,dy,dv]
  · intro d hd'
    simp [post,dy,dv] at hd' ⊢
    have hcase := hw.top_cases hc (d := d) (by omega)
    omega

/-- Lemma 4.8 after passing to the quotient values. -/
theorem transfer (tr : TransferData T X L V w (m-1) u h F)
    (hw : Window r s m u h) (e : ResidueData T X L V w r s)
    (hf : Slice L V T 2 w (pre (m-1) 1) f)
    (hd : D X T (W (X^2 * L) T f) = 0) :
    ∃ q, Slice L V T 3 w (post (m-1) u 1-dx) q ∧ D X T q = F f := by
  have hh : 1 ≤ h := by unfold Window at hw; omega
  exact tower_start (fun i => (e.nonneg i).1) (tr.tower (transfer_up tr hw e)
    (transfer_top tr hw e) (transfer_down tr hw e) le_rfl hh hf hd)


end Koszul
namespace Koszul
open Finset MvPolynomial

variable {K E σ τ A P : Type*} [Field K] [LinearOrder E] [CommRing A] [CommRing P]
variable {T J : Finset E} {O : Ideal A} {Z : E → A} {Y : E → P} {t : ℕ}

noncomputable def push (e : A →+ P) : Form E A →+ Form E P where
  toFun f I := e (f I)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

omit [LinearOrder E] in
theorem push_at (e : A →+ P) (f : Form E A) (I : Finset E) :
    push e f I = e (f I) := rfl

omit [LinearOrder E] in
theorem push_on (e : A →+ P) {f : Form E A} (hf : On T t f) : On T t (push e f) :=
  fun I h => hf I fun he => h (by simp [push_at,he])

omit [LinearOrder E] in
theorem push_pred (e : A →+ P) {f : Form E A} (hf : PredOn T t f) :
    PredOn T t (push e f) := fun I h => hf I fun he => h (by simp [push_at,he])

omit [LinearOrder E] in
theorem push_sign_aux (e : A →+ P) (n : ℕ) (z : A) :
    e ((-1)^n*z) = (-1)^n * e z := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ',ih]

theorem push_D (e : A →+ P) (h : ∀ i ∈ T, ∀ z, e (Z i * z) = Y i * e z)
    (f : Form E A) : push e (D Z T f) = D Y T (push e f) := by
  rw [D_apply,D_apply,map_sum]
  apply sum_congr rfl
  intro i hi
  ext I
  simp only [push_at,Pi.smul_apply,smul_eq_mul,h i hi,del_apply]
  split <;> simp [sign,push_sign_aux]

theorem push_W (e : A →+ P) (h : ∀ i ∈ T, ∀ z, e (Z i * z) = Y i * e z)
    (f : Form E A) : push e (W Z T f) = W Y T (push e f) := by
  rw [W_apply,W_apply,map_sum]
  apply sum_congr rfl
  intro i hi
  ext I
  simp only [push_at,Pi.smul_apply,smul_eq_mul,h i hi,put_apply]
  split <;> simp [sign,push_sign_aux]

omit [LinearOrder E] in
theorem push_closed (e : A →+ P) (he : ∀ z ∈ O, e z = 0) {f : Form E A}
    (hf : ∀ H ⊆ T, f H ∈ O) (hs : ∀ H, f H ≠ 0 → H ⊆ T) :
    push e f = 0 := by
  ext I
  by_cases h : f I = 0
  · simp [push_at,h]
  exact he _ (hf I (hs _ h))

variable {w : σ → Deg} {U X Z : E → MvPolynomial σ K} {a d z : Deg}
variable {f : Form E (MvPolynomial σ K)}

def RawSolved (U X Z : E → MvPolynomial σ K) (T J : Finset E) (t : ℕ)
    (f : Form E (MvPolynomial σ K)) : Prop :=
  ∃ q k, On (T \ J) (t+1) q ∧ PredOn (T \ J) t k ∧
    ClosedMod U T J (f - (D (X*U) (T \ J) q + W Z (T \ J) k))

theorem RawSolved.project (h : RawSolved U X Z T J t f)
    (hg : Gr w a f) (hu : ∀ i, ∃ b, IsWeightedHomogeneous w (U i) b)
    (hx : ∀ i, IsWeightedHomogeneous w ((X*U) i) d)
    (hz : ∀ i, IsWeightedHomogeneous w (Z i) z) : LocalSolved U X Z T J t w a d z f := by
  obtain ⟨q,k,hq,hk,he⟩ := h
  refine ⟨part w (a-d) q,part w (a-z) k,hq.part _ _,gr_part _ _ _,
    fun I hi => hk I (fun h => hi (by simp [part,h])),gr_part _ _ _,?_⟩
  intro H hs
  have hm := span_project (w := w) (by rintro _ ⟨i,_,rfl⟩; exact hu i) (he H hs) a
  have hd := part_D (T := T \ J) (fun i _ => hx i) (a-d) q
  have hw := part_W (T := T \ J) (fun i _ => hz i) (a-z) k
  rw [add_sub_cancel] at hd hw
  rw [← hd,← hw,Pi.sub_apply,Pi.add_apply]
  rw [Pi.sub_apply,Pi.add_apply,map_sub,map_add,(hg H).weightedHomogeneousComponent_same] at hm
  exact hm

theorem RawSolved.zero : RawSolved U X Z T J t 0 :=
  ⟨0,0,by simp [On],by simp [PredOn],by simp [ClosedMod]⟩

theorem RawSolved.add {g : Form E (MvPolynomial σ K)}
    (hf : RawSolved U X Z T J t f) (hg : RawSolved U X Z T J t g) :
    RawSolved U X Z T J t (f+g) := by
  obtain ⟨q,k,hq,hk,he⟩ := hf
  obtain ⟨q',k',hq',hk',he'⟩ := hg
  refine ⟨q+q',k+k',hq.add hq',?_,?_⟩
  · intro I h
    by_cases hi : k I = 0
    · exact hk' I (by simpa [hi] using h)
    exact hk I hi
  intro H hs
  rw [map_add,map_add,add_add_add_comm (D _ _ q),add_sub_add_comm]
  exact Submodule.add_mem _ (he _ hs) (he' _ hs)

theorem RawSolved.write {Y B : E → P} (e : P →+ MvPolynomial σ K)
    (he : ∀ i ∈ T \ J, ∀ v, e (Y i * v) - (X*U) i * e v ∈ gens U J)
    (he' : ∀ i ∈ T \ J, ∀ v, e (B i * v) - Z i * e v ∈ gens U J)
    {q k : Form E P} (hq : On (T \ J) (t+1) q) (hk : PredOn (T \ J) t k) :
    RawSolved U X Z T J t (push e (D Y (T \ J) q + W B (T \ J) k)) := by
  let π := Ideal.Quotient.mk (gens U J)
  let r := π.toAddMonoidHom
  have ed : push r (D (X*U) (T \ J) (push e q)) =
      push r (push e (D Y (T \ J) q)) := by
    rw [push_D r (Y := π ∘ (X*U)) (fun i _ v => map_mul π _ _)]
    exact (push_D (r.comp e) (Y := π ∘ (X*U)) (Z := Y) (T := T \ J)
      (fun i hi v => (Ideal.Quotient.eq.mpr (he i hi v)).trans (map_mul π _ _)) q).symm
  have ew : push r (W Z (T \ J) (push e k)) =
      push r (push e (W B (T \ J) k)) := by
    rw [push_W r (Y := π ∘ Z) (fun i _ v => map_mul π _ _)]
    exact (push_W (r.comp e) (Y := π ∘ Z) (Z := B) (T := T \ J)
      (fun i hi v => (Ideal.Quotient.eq.mpr (he' i hi v)).trans (map_mul π _ _)) k).symm
  refine ⟨_,_,push_on e hq,push_pred e hk,?_⟩
  intro H _
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change push r _ H = 0
  rw [map_sub,map_add,map_add,map_add,ed,ew,sub_self]
  rfl

section Charts
variable {Y B : E → P}

structure SplitMap (U : E → MvPolynomial σ K) (J : Finset E) (P τ : Type*) [CommRing P] where
  read : MvPolynomial σ K →+* MvPolynomial τ P
  write : P →+* MvPolynomial σ K
  extra : τ → MvPolynomial σ K
  kill : ∀ z ∈ gens U J, read z = 0
  recover : ∀ z, z - eval₂Hom write extra (read z) ∈ gens U J

variable (s : SplitMap U J P τ)

noncomputable def SplitMap.pick (m : τ →₀ ℕ) : MvPolynomial σ K →+ P :=
  (coeffAddMonoidHom m).comp s.read.toAddMonoidHom

noncomputable def SplitMap.send (m : τ →₀ ℕ) : P →+ MvPolynomial σ K where
  toFun a := s.write a * m.prod (fun i k => s.extra i ^ k)
  map_zero' := by simp
  map_add' a b := by simp [add_mul]

omit [LinearOrder E] in
theorem SplitMap.intertwine (m : τ →₀ ℕ) {z : MvPolynomial σ K} {p : P}
    (h : s.read z = C p) (u : MvPolynomial σ K) :
    s.pick m (z*u) = p * s.pick m u := by
  change coeff m (s.read (z*u)) = p * coeff m (s.read u)
  rw [map_mul,h,coeff_C_mul]

omit [LinearOrder E] in
theorem SplitMap.reverse (m : τ →₀ ℕ) {z : MvPolynomial σ K} {p : P}
    (h : s.read z = C p) (u : P) :
    s.send m (p*u) - z * s.send m u ∈ gens U J := by
  have he := s.recover z
  rw [h,eval₂Hom_C] at he
  have h' := (gens U J).mul_mem_right (s.write u * m.prod (fun i k => s.extra i ^ k))
    ((gens U J).neg_mem he)
  simp only [send,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul]
  rwa [neg_sub,sub_mul,← mul_assoc] at h'

omit [LinearOrder E] in
theorem SplitMap.sum_pick (z : MvPolynomial σ K) {I : Finset (τ →₀ ℕ)}
    (hI : (s.read z).support ⊆ I) :
    z - ∑ m ∈ I, s.send m (s.pick m z) ∈ gens U J := by
  rw [← sum_subset hI (by
    intro m _ hm
    have he : s.pick m z = 0 := notMem_support_iff.mp hm
    rw [he,map_zero])]
  have hr := s.recover z
  rw [(s.read z).as_sum,map_sum] at hr
  simp only [eval₂Hom_monomial] at hr
  exact hr

theorem SplitMap.assemble
    (hX : ∀ i ∈ T \ J, s.read ((X*U) i) = C (Y i))
    (hZ : ∀ i ∈ T \ J, s.read (Z i) = C (B i))
    (h : ∀ m, ∃ q k, On (T \ J) (t+1) q ∧ PredOn (T \ J) t k ∧
      D Y (T \ J) q + W B (T \ J) k = push (s.pick m) f) :
    RawSolved U X Z T J t f := by
  classical
  let I := (T \ J).powerset.biUnion fun H => (s.read (f H)).support
  let r := fun m => push (s.send m) (push (s.pick m) f)
  have hr : RawSolved U X Z T J t (∑ m ∈ I, r m) := by
    refine sum_induction r (RawSolved U X Z T J t) (fun _ _ => RawSolved.add) RawSolved.zero ?_
    intro m _
    obtain ⟨q,k,hq,hk,he⟩ := h m
    unfold r
    rw [← he]
    exact RawSolved.write (s.send m) (fun i hi => s.reverse m (hX i hi))
      (fun i hi => s.reverse m (hZ i hi)) hq hk
  obtain ⟨q,k,hq,hk,he⟩ := hr
  refine ⟨q,k,hq,hk,?_⟩
  intro H hs
  have h0 := s.sum_pick (f H) (I := I)
    (fun m hm => mem_biUnion.mpr ⟨H,mem_powerset.mpr hs,hm⟩)
  have h1 := he H hs
  rw [Pi.sub_apply,Finset.sum_apply] at h1
  rw [Pi.sub_apply,← sub_add_sub_cancel (f H) (∑ m ∈ I, r m H)]
  exact Submodule.add_mem _ h0 h1

end Charts


variable {r s : ℕ} {π : Deg →+ ℤ × ℤ}

structure Chart (U X : E → MvPolynomial σ K) (T J : Finset E) (w : σ → Deg)
    (π : Deg →+ ℤ × ℤ) (r s : ℕ) (τ : Type*) where
  x : E → Fin r → K
  y : E → Fin s → K
  hx : Arc x (T \ J)
  hy : Arc y (T \ J)
  split : SplitMap U J (Poly K r s) τ
  readX : ∀ i ∈ T \ J, split.read (X i) = C (leftX x s i)
  readY : ∀ i ∈ T \ J, split.read (U i) = C (rightY r y i)
  gr : ∀ (m : τ →₀ ℕ) (p : MvPolynomial σ K) (a : Deg), IsWeightedHomogeneous w p a →
    IsWeightedHomogeneous (bi r s) (split.pick m p) (π a)

variable (ch : Chart U X T J w π r s τ)

theorem Chart.readXY (i : E) (hi : i ∈ T \ J) :
    ch.split.read ((X*U) i) = C ((leftX ch.x s * rightY r ch.y) i) := by
  rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,ch.readX i hi,ch.readY i hi]

theorem Chart.readSq (i : E) (hi : i ∈ T \ J) :
    ch.split.read ((X^2) i) = C ((leftX ch.x s ^ 2) i) := by
  rw [Pi.pow_apply,Pi.pow_apply,map_pow,map_pow,ch.readX i hi]

include ch in
theorem Chart.push_zero (m : τ →₀ ℕ) (hf : ClosedMod U T J f)
    (hs : ∀ H, f H ≠ 0 → H ⊆ T \ J) : push (ch.split.pick m) f = 0 :=
  push_closed _ (O := gens U J) (fun z hz => by
    change coeff m (ch.split.read z) = 0
    rw [ch.split.kill _ hz,coeff_zero]) hf hs

theorem Chart.degree (m : τ →₀ ℕ) (hg : Gr w a f) :
    Gr (bi r s) (π a) (push (ch.split.pick m) f) :=
  fun I => ch.gr m _ _ (hg I)

theorem Chart.cubic (hj : J ⊆ T)
    (h : ∑ i ∈ T, X i * (X^2 * U) i = 0) :
    ∑ i ∈ T \ J, rightY r ch.y i * (leftX ch.x s i)^3 = 0 := by
  have he := congrArg ch.split.read h
  rw [map_zero,map_sum,← sum_sdiff hj] at he
  rw [sum_eq_zero (s := J) (by
    intro i hi
    rw [Pi.mul_apply,map_mul,map_mul,ch.split.kill (U i) (gen_mem U hi),mul_zero,mul_zero]),
    add_zero] at he
  refine Eq.trans ?_ (show (0 : Poly K r s) = 0 from rfl)
  apply (show Function.Injective (C : Poly K r s →+* MvPolynomial τ (Poly K r s))
    from C_injective _ _)
  rw [map_zero,map_sum]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i hi
  simp only [Pi.mul_apply,Pi.pow_apply,map_mul,map_pow,ch.readX _ hi,ch.readY _ hi]
  ring

include ch in
theorem Chart.positive (hn : (T \ J).card + 1 = r+s)
    (ht : 1 ≤ t) (ho : On (T \ J) t f) (hg : Gr w a f)
    (ha : 0 < (π a).1) (hb : 0 < (π a).2)
    (hd : ClosedMod U T J (D (X*U) (T \ J) f)) :
    RawSolved U X 0 T J t f := by
  cases t with
  | zero => omega
  | succ t =>
    apply ch.split.assemble (B := 0) ch.readXY (fun _ _ => by simp)
    intro m
    have he := ch.push_zero m hd (fun H h => ((ho.diff _) H h).1)
    rw [push_D _ (fun i hi => ch.split.intertwine m (ch.readXY i hi))] at he
    obtain ⟨g,hg,_,eg⟩ := poly_positive ch.hx ch.hy (by omega) (push_on _ ho)
      (ch.degree m hg) ha hb he
    exact ⟨g,0,hg,by simp [PredOn],by rw [eg,map_zero,add_zero]⟩

include ch in
theorem Chart.pure (hn : (T \ J).card = r+s)
    (ht : t < r) (ho : On (T \ J) t f) (hg : Gr w a f)
    (hd : ClosedMod U T J (W (X^2) (T \ J) f)) :
    RawSolved U 0 (X^2) T J t f := by
  apply ch.split.assemble (Y := 0) (fun _ _ => by simp) ch.readSq
  intro m
  have he := ch.push_zero m hd (fun H h => ((ho.wmul _) H h).1)
  rw [push_W _ (fun i hi => ch.split.intertwine m (ch.readSq i hi))] at he
  obtain ⟨g,hg,_,eg⟩ := poly_wedge ch.hx (by omega) ht (push_on _ ho)
    (ch.degree m hg) he
  exact ⟨0,g,by simp [On],hg,by rw [eg,map_zero,zero_add]⟩

include ch in
theorem Chart.both (hn : (T \ J).card = r+s) (hj : J ⊆ T) (h2 : (2 : K) ≠ 0)
    (hxy : ∑ i ∈ T, X i * (X^2 * U) i = 0)
    (ht : 1 ≤ t) (ho : On (T \ J) t f) (hg : Gr w a f)
    (ha : 0 ≤ (π a).1)
    (hc : ∀ d : ℕ, (d:ℤ) = (π a).2 →
      (t+2*d+1 ≤ r ∧ (π a).1+d+2 < s) ∨
      (t+2*d+2 = r ∧ (π a).1+d+2 = s ∧ s < r))
    (hd : ClosedMod U T J (D (X*U) (T \ J) (W (X^2) (T \ J) f))) :
    RawSolved U X (X^2) T J t f := by
  apply ch.split.assemble ch.readXY ch.readSq
  intro m
  have he := ch.push_zero m hd (fun H h => (((ho.wmul _).diff _) H h).1)
  rw [push_D _ (fun i hi => ch.split.intertwine m (ch.readXY i hi)),
    push_W _ (fun i hi => ch.split.intertwine m (ch.readSq i hi))] at he
  have hgr := ch.degree m hg
  by_cases hb : (π a).2 < 0
  · refine ⟨0,0,by simp [On],by simp [PredOn],?_⟩
    rw [map_zero,map_zero,zero_add]
    exact funext fun I => (bi_zero (a := (π a).1) (b := (π a).2) (hgr I) (Or.inr hb)).symm
  let d := (π a).2.toNat
  have hd' : (d:ℤ) = (π a).2 := Int.toNat_of_nonneg (le_of_not_gt hb)
  rw [show π a = ((π a).1,(d:ℤ)) by rw [hd']] at hgr
  obtain ⟨q,k,hq,_,hk,_,he⟩ := ordinary ch.hx ch.hy hn h2 (ch.cubic hj hxy)
    ht (push_on _ ho) hgr ha he (hc d hd')
  refine ⟨q,k,hq,?_,he⟩
  intro I hi
  obtain ⟨hs,hc⟩ := hk I hi
  exact ⟨hs,by omega⟩

def xy : Deg →+ ℤ × ℤ where
  toFun a := (a.1,a.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def xv : Deg →+ ℤ × ℤ where
  toFun a := (a.1,a.2.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem residues {L V : E → MvPolynomial σ K} {τ₁ τ₂ : Type*}
    (hn : T.card = r+s+1) (h2 : (2 : K) ≠ 0)
    (hp : Pair L V T ⊥ (s+1) (s+2))
    (hw : ∀ i, 0 ≤ (w i).1 ∧ 0 ≤ (w i).2.1 ∧ 0 ≤ (w i).2.2)
    (hx : ∀ i, IsWeightedHomogeneous w (X i) dx)
    (hl : ∀ i, IsWeightedHomogeneous w (L i) dy)
    (hv : ∀ i, IsWeightedHomogeneous w (V i) dv)
    (hc : ∑ i ∈ T, X i * (X^2 * L) i = 0)
    (cl : ∀ J ⊆ T, J.card < s+1 → Nonempty (Chart L X T J w xy r (s+1-J.card) τ₁))
    (cv : ∀ J ⊆ T, J.card < s+2 → Nonempty (Chart V X T J w xv r (s+2-J.card) τ₂)) :
    ResidueData T X L V w r s := by
  have hz : ∀ i, IsWeightedHomogeneous w ((X^2) i) (2,0,0) := fun i => (hx i).pow 2
  refine ⟨hp,hw,?_,?_,?_⟩
  · intro J hj hj' t a f ht ha hb ho hg hd
    obtain ⟨c⟩ := cv J hj hj'
    exact (c.positive (by rw [card_sdiff_of_subset hj]; omega) ht ho hg ha hb hd).project
      hg (fun i => ⟨_,hv i⟩) (fun i => (hx i).mul (hv i)) (fun i => isWeightedHomogeneous_zero _ w _)
  · intro J hj hj' t a f ht ho hg hd
    obtain ⟨c⟩ := cl J hj hj'
    exact (c.pure (by rw [card_sdiff_of_subset hj]; omega) ht ho hg hd).project
      hg (fun i => ⟨_,hl i⟩) (fun i => (isWeightedHomogeneous_zero _ w 0).mul (hl i)) hz
  · intro J hj hj' t a f ht ha he ho hg hd
    obtain ⟨c⟩ := cl J hj hj'
    exact (c.both (by rw [card_sdiff_of_subset hj]; omega) hj h2 hc ht ho hg ha he hd).project
      hg (fun i => ⟨_,hl i⟩) (fun i => (hx i).mul (hl i)) hz

end Koszul

namespace Koszul
open Finset MvPolynomial
variable {K E σ τ : Type*} [Field K] {r s d : ℕ}
variable {x : E → Fin r → K} {y : E → Fin s → K} {T J : Finset E}

theorem quotient_coords [LinearOrder E] (hy : Arc y T) (hj : J ⊆ T) (h : J.card ≤ s)
    (hd : d = s-J.card) :
    ∃ (p : (Fin s → K) →ₗ[K] (Fin d → K)) (q : (Fin d → K) →ₗ[K] (Fin s → K)),
      LinearMap.ker p = Submodule.span K (y '' (J : Set E)) ∧
      (∀ v, v - q (p v) ∈ Submodule.span K (y '' (J : Set E))) ∧
      Arc (p ∘ y) (T \ J) := by
  let N := Submodule.span K (y '' (J : Set E))
  have he : Module.finrank K N = J.card := by
    have hli := (hy J hj h).linearIndependent
    unfold N
    rw [← Set.range_domRestrict]
    exact (finrank_span_eq_card hli).trans (Fintype.card_coe J)
  have hf : Module.finrank K ((Fin s → K) ⧸ N) = Module.finrank K (Fin d → K) := by
    have h' := N.finrank_quotient_add_finrank
    rw [he] at h'
    simp at h' ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hf
  let p := e.toLinearMap.comp N.mkQ
  have ker : LinearMap.ker p = N := by
    unfold p
    rw [LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr e.injective),Submodule.ker_mkQ]
  obtain ⟨q,hq⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp N.mkQ_surjective))
  refine ⟨p,q,ker,?_,?_⟩
  · intro v
    change _ ∈ N
    rw [← ker,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hq,LinearMap.id_apply,sub_self]
  intro I hi hc
  have ht := hi.trans (sdiff_subset : T \ J ⊆ T)
  have hdis : Disjoint I J := disjoint_left.mpr fun _ hi' => (mem_sdiff.mp (hi hi')).2
  have hli := hy (I ∪ J) (union_subset ht hj) (by rw [card_union_of_disjoint hdis]; omega)
  rw [coe_union] at hli
  obtain ⟨ha,_,hb⟩ := (linearIndepOn_union_iff (disjoint_coe.mpr hdis)).mp hli
  apply ha.map_injOn p
  intro v hv u hu he
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hb _ (Submodule.sub_mem _ hv hu)
  change _ ∈ N
  rw [← ker,LinearMap.mem_ker,map_sub,he,sub_self]

def AllGr (a : ℤ × ℤ) (p : MvPolynomial τ (Poly K r d)) : Prop :=
  ∀ e, IsWeightedHomogeneous (bi r d) (coeff e p) a

variable {p q : MvPolynomial τ (Poly K r d)} {a b : ℤ × ℤ}

theorem AllGr.const {z : Poly K r d} (hz : IsWeightedHomogeneous (bi r d) z a) :
    AllGr a (C z : MvPolynomial τ (Poly K r d)) := by
  classical
  intro e
  rw [coeff_C]
  split
  · exact hz
  exact isWeightedHomogeneous_zero _ _ _

theorem AllGr.var (i : τ) : AllGr 0 (X i : MvPolynomial τ (Poly K r d)) := by
  classical
  intro e
  rw [coeff_X]
  split
  · exact isWeightedHomogeneous_one _ _
  exact isWeightedHomogeneous_zero _ _ _

theorem AllGr.mul (hp : AllGr a p) (hq : AllGr b q) : AllGr (a+b) (p*q) := by
  classical
  intro e
  rw [coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun _ _ => (hp _).mul (hq _)

theorem AllGr.pow (hp : AllGr a p) (n : ℕ) : AllGr (n • a) (p^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,← map_one C]
    exact AllGr.const (isWeightedHomogeneous_one _ _)
  | succ n ih =>
    rw [succ_nsmul,pow_succ]
    exact ih.mul hp

theorem allGr_aeval {w : σ → Deg} {π : Deg →+ ℤ × ℤ}
    (z : σ → MvPolynomial τ (Poly K r d)) (hz : ∀ i, AllGr (π (w i)) (z i))
    {f : MvPolynomial σ K} {m : Deg} (hf : IsWeightedHomogeneous w f m) :
    AllGr (π m) (eval₂Hom (C.comp C) z f) := by
  classical
  rw [f.as_sum,map_sum]
  intro n
  rw [coeff_sum]
  apply IsWeightedHomogeneous.sum
  intro e he
  rw [eval₂Hom_monomial, ← hf (mem_support_iff.mp he), Finsupp.weight_apply,
    Finsupp.sum,map_sum]
  have hp : ∀ I : Finset σ, AllGr (∑ i ∈ I, π (e i • w i)) (∏ i ∈ I, z i ^ e i) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [sum_empty,prod_empty,← map_one C]
      exact AllGr.const (isWeightedHomogeneous_one _ _)
    | @insert i I hi ih =>
      rw [sum_insert hi,prod_insert hi,map_nsmul]
      exact ((hz i).pow _).mul ih
  rw [RingHom.comp_apply,coeff_C_mul]
  simpa [Finsupp.prod] using (isWeightedHomogeneous_C (bi r d) (coeff e f)).mul (hp e.support n)

theorem eval_var {A D : Type*} [CommSemiring A] [CommSemiring D] (k : A →+* D)
    (z : σ → D) (i : σ) : eval₂Hom k z (X i) = z i := by
  change eval₂ k z (X i) = _
  rw [eval₂_X]

theorem eval_block {A : Type*} [CommRing A] [Algebra K A]
    (ι : Fin r → σ) (z : σ → A) (L : (Fin r → K) →ₗ[K] A)
    (h : ∀ j, z (ι j) = L (Pi.basisFun K _ j)) (v : Fin r → K) :
    eval₂Hom (algebraMap K A) z (block K ι v) = L v := by
  rw [block_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr v,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,eval₂Hom_C,eval_var,h,map_smul,Pi.basisFun_repr,Algebra.smul_def]

theorem eval_block_C (ι : Fin r → σ) (z : σ → MvPolynomial τ (Poly K s d))
    (L : (Fin r → K) →ₗ[K] Poly K s d)
    (h : ∀ j, z (ι j) = C (L (Pi.basisFun K _ j))) (v : Fin r → K) :
    eval₂Hom (C.comp C) z (block K ι v) = C (L v) := by
  rw [block_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr v,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,eval₂Hom_C,eval_var,h,map_smul,Pi.basisFun_repr,smul_eq_C_mul,map_mul]
  rfl

theorem retract_vars (e : MvPolynomial σ K →+* MvPolynomial σ K)
    (I : Ideal (MvPolynomial σ K)) (hc : ∀ k, e (C k) = C k)
    (hx : ∀ i, X i - e (X i) ∈ I) (f : MvPolynomial σ K) : f - e f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C k => simp [hc]
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,show p*X i - e p*e (X i) = (p-e p)*X i + e p*(X i-e (X i)) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hx i))

theorem make_chart [LinearOrder E] (axes : (Fin r ⊕ (Fin s ⊕ τ)) ≃ σ)
    (hx : Arc x T) (hy : Arc y T) (hj : J ⊆ T) (hc : J.card ≤ s)
    (w : σ → Deg) (π : Deg →+ ℤ × ℤ)
    (h1 : ∀ i, π (w (axes (.inl i))) = (1,0))
    (h2 : ∀ i, π (w (axes (.inr (.inl i)))) = (0,1))
    (h3 : ∀ i, π (w (axes (.inr (.inr i)))) = 0) :
    Nonempty (Chart (block K (fun j => axes (.inr (.inl j))) ∘ y)
      (block K (fun j => axes (.inl j)) ∘ x) T J w π r (s-J.card) τ) := by
  let d := s-J.card
  obtain ⟨p,q,hker,hq,hp⟩ := quotient_coords hy hj hc (show d = _ from rfl)
  let ι := fun i => axes (.inl i)
  let α := fun i => axes (.inr (.inl i))
  let β := fun i => axes (.inr (.inr i))
  let L : (Fin s → K) →ₗ[K] Poly K r d := (block K Sum.inr).comp p
  let z : σ → MvPolynomial τ (Poly K r d) := fun i =>
    Sum.elim (fun j => C (X (Sum.inl j))) (Sum.elim
      (fun j => C (L (Pi.basisFun K _ j))) X) (axes.symm i)
  have hι : ∀ j, z (ι j) = C (block K Sum.inl (Pi.basisFun K _ j)) := by
    intro j
    rw [block_basis]; simp [z,ι]
  have hα : ∀ j, z (α j) = C (L (Pi.basisFun K _ j)) := by
    intro j
    simp [z,α]
  have hβ : ∀ j, z (β j) = X j := by
    intro j
    simp [z,β]
  let ρ : MvPolynomial σ K →+* MvPolynomial τ (Poly K r d) := eval₂Hom (C.comp C) z
  have readX := eval_block_C ι z (block K Sum.inl) hι
  have readY := eval_block_C α z L hα
  let z' : Fin r ⊕ Fin d → MvPolynomial σ K := Sum.elim (fun j => X (ι j))
    (fun j => block K α (q (Pi.basisFun K _ j)))
  let η : Poly K r d →+* MvPolynomial σ K := eval₂Hom (algebraMap K _) z'
  have hη : ∀ v, η (block K Sum.inr v) = block K α (q v) :=
    eval_block Sum.inr z' ((block K α).comp q) (fun _ => rfl)
  let I := gens (block K α ∘ y) J
  have hk : ∀ a ∈ I, ρ a = 0 := by
    have hk' : I ≤ RingHom.ker ρ := by
      apply gens_le.mpr
      intro i hi
      rw [RingHom.mem_ker,Function.comp_apply]
      have hz : p (y i) = 0 := by
        rw [← LinearMap.mem_ker,hker]
        exact Submodule.subset_span ⟨i,hi,rfl⟩
      change eval₂Hom (C.comp C) z _ = 0
      rw [readY]
      simp [L,hz]
    exact fun _ h => RingHom.mem_ker.mp (hk' h)
  let ρ' := eval₂Hom η (fun j => X (β j))
  have hr : ∀ a, a - ρ' (ρ a) ∈ I := by
    refine retract_vars (ρ'.comp ρ) I ?_ ?_
    · intro k
      simp only [RingHom.comp_apply,ρ,ρ',η,eval₂Hom_C]
      rfl
    intro j
    obtain ⟨j,rfl⟩ := axes.surjective j
    rw [RingHom.comp_apply]
    change X (axes j) - ρ' (eval₂Hom (C.comp C) z _) ∈ I
    rw [eval_var]
    rcases j with j|j|j
    · change X (ι j) - ρ' (z (ι j)) ∈ I
      rw [hι,block_basis]
      simp [ρ',η,z']
    · change X (α j) - ρ' (z (α j)) ∈ I
      rw [hα,show ρ' (C (L (Pi.basisFun K _ j))) =
        block K α (q (p (Pi.basisFun K _ j))) by
          unfold ρ'; rw [eval₂Hom_C]; exact hη _]
      have he := span_gens (L := block K α) (hq (Pi.basisFun K _ j))
      rwa [map_sub,block_basis] at he
    · change X (β j) - ρ' (z (β j)) ∈ I
      simp [hβ,ρ']
  let sm : SplitMap (block K α ∘ y) J (Poly K r d) τ :=
    ⟨ρ,η,fun j => X (β j),hk,hr⟩
  refine ⟨⟨x,p ∘ y,(fun A ha => hx A (ha.trans sdiff_subset)),hp,sm,
    (fun i _ => readX (x i)),(fun i _ => readY (y i)),?_⟩⟩
  intro m f a hf
  refine allGr_aeval (π := π) z ?_ hf m
  intro i
  obtain ⟨i,rfl⟩ := axes.surjective i
  rcases i with i|i|i
  · rw [h1,show z (axes (.inl i)) = _ from hι i,block_basis]
    exact AllGr.const (isWeightedHomogeneous_X K (bi r d) (Sum.inl i))
  · rw [h2,show z (axes (.inr (.inl i))) = _ from hα i]
    exact AllGr.const (block_gr (ι := Sum.inr) (fun _ => rfl) _)
  · rw [h3,show z (axes (.inr (.inr i))) = _ from hβ i]
    exact AllGr.var _


theorem extra_good [LinearOrder E] (axes : (Fin r ⊕ (Fin s ⊕ τ)) ≃ σ)
    (hx : Arc x T) (y : E → Fin s → K) :
    Good (block K (fun i => axes (.inl i)) ∘ x)
      (block K (fun i => axes (.inr (.inl i))) ∘ y) T ⊥ r := by
  let ι := fun i => axes (.inl i)
  let α := fun i => axes (.inr (.inl i))
  let A := block K ι
  let B := block K α
  have ha : Function.Injective A := block_inj ι (axes.injective.comp Sum.inl_injective)
  refine ⟨?_,fun I hi hc i _ => inR (hx.spans hi hc (x i))⟩
  intro J _ I hi hc i hit hn f
  let P := Submodule.span K (x '' (I : Set E))
  let Q := Submodule.span K (y '' (J : Set E))
  obtain ⟨U,hu⟩ := P.exists_isCompl
  obtain ⟨V,hv⟩ := Q.exists_isCompl
  let p := U.projection P hu.symm
  let q := V.projection Q hv.symm
  let z : σ → MvPolynomial σ K := fun j => Sum.elim
    (fun k => A (p (Pi.basisFun K _ k))) (Sum.elim
      (fun k => B (q (Pi.basisFun K _ k))) (fun k => X (axes (.inr (.inr k))))) (axes.symm j)
  let e : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval z
  have he : ∀ v, e (A v) = A (p v) := block_subst ι p e (by
    intro j
    simp [e,z,A,ι])
  have he' : ∀ v, e (B v) = B (q v) := block_subst α q e (by
    intro j
    simp [e,z,B,α])
  have hI : gens (A ∘ x) I ≤ RingHom.ker e := by
    apply gens_le.mpr
    intro j hj
    rw [RingHom.mem_ker,Function.comp_apply,he]
    have h : p (x j) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_projection]
      exact Submodule.subset_span ⟨j,hj,rfl⟩
    rw [h,map_zero]
  have hJ : gens (B ∘ y) J ≤ RingHom.ker e := by
    apply gens_le.mpr
    intro j hj
    rw [RingHom.mem_ker,Function.comp_apply,he']
    have h : q (y j) = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_projection]
      exact Submodule.subset_span ⟨j,hj,rfl⟩
    rw [h,map_zero]
  rw [bot_sup_eq]
  intro hf
  have h' := RingHom.mem_ker.mp ((show gens (B ∘ y) J ⊔ gens (A ∘ x) I ≤ RingHom.ker e
    from sup_le hJ hI) hf)
  change e (A (x i) * f) = 0 at h'
  have hli := hx (insert i I) (insert_subset_iff.mpr ⟨hit,hi⟩)
    (by rw [card_insert_of_notMem hn]; omega)
  rw [coe_insert] at hli
  rw [map_mul,he] at h'
  have hne : A (p (x i)) ≠ 0 := by
    rw [Ne,map_eq_zero_iff _ ha,← LinearMap.mem_ker,Submodule.ker_projection]
    exact hli.notMem_span_of_insert hn
  have hz := (mul_eq_zero.mp h').resolve_left hne
  have hr : f - e f ∈ gens (B ∘ y) J ⊔ gens (A ∘ x) I := by
    refine retract_vars e.toRingHom _ (fun k => by simp [e]) ?_ f
    intro j
    obtain ⟨j,rfl⟩ := axes.surjective j
    rcases j with j|j|j
    · have h := span_gens (L := A) (Submodule.sub_projection_mem hu.symm (Pi.basisFun K _ j))
      rw [map_sub,← he] at h
      unfold A at h
      rw [block_basis] at h
      exact inR h
    · have h := span_gens (L := B) (Submodule.sub_projection_mem hv.symm (Pi.basisFun K _ j))
      rw [map_sub,← he'] at h
      unfold B at h
      rw [block_basis] at h
      exact inL h
    simp [e,z]
  rwa [hz,sub_zero] at hr

abbrev Tri (K : Type*) [Field K] (r s : ℕ) :=
  MvPolynomial (Fin r ⊕ Fin (s+1) ⊕ Fin (s+2)) K

def tri (r s : ℕ) : Fin r ⊕ Fin (s+1) ⊕ Fin (s+2) → Deg :=
  Sum.elim (fun _ => dx) (Sum.elim (fun _ => dy) (fun _ => dv))

noncomputable abbrev first (x : E → Fin r → K) (s : ℕ) : E → Tri K r s :=
  block K Sum.inl ∘ x

noncomputable abbrev middle (r : ℕ) (l : E → Fin (s+1) → K) : E → Tri K r s :=
  block K (fun j => Sum.inr (.inl j)) ∘ l

noncomputable abbrev last (r : ℕ) (v : E → Fin (s+2) → K) : E → Tri K r s :=
  block K (fun j => Sum.inr (.inr j)) ∘ v

theorem extra_pair [LinearOrder E] {l : E → Fin (s+1) → K} {v : E → Fin (s+2) → K}
    (hl : Arc l T) (hv : Arc v T) (r : ℕ) :
    Pair (middle r l) (last r v) T ⊥ (s+1) (s+2) := by
  let e := (Equiv.sumAssoc (Fin (s+1)) (Fin (s+2)) (Fin r)).symm.trans
    (Equiv.sumComm _ _)
  let e' := ((Equiv.sumAssoc (Fin (s+2)) (Fin (s+1)) (Fin r)).symm.trans
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))).trans (Equiv.sumComm _ _)
  exact ⟨extra_good e hl v,extra_good e' hv l⟩


variable [LinearOrder E] {l : E → Fin (s+1) → K} {v : E → Fin (s+2) → K}

omit [LinearOrder E] in
theorem first_gr (x : E → Fin r → K) (s : ℕ) (i : E) :
    IsWeightedHomogeneous (tri r s) (first x s i) dx :=
  block_gr (ι := Sum.inl) (fun _ => rfl) (x i)

omit [LinearOrder E] in
theorem middle_gr (r : ℕ) (l : E → Fin (s+1) → K) (i : E) :
    IsWeightedHomogeneous (tri r s) (middle r l i) dy :=
  block_gr (K := K) (w := tri r s) (R := s+1) (a := dy) (ι := fun j => Sum.inr (.inl j)) (fun _ => rfl) (l i)

omit [LinearOrder E] in
theorem last_gr (r : ℕ) (v : E → Fin (s+2) → K) (i : E) :
    IsWeightedHomogeneous (tri r s) (last r v i) dv :=
  block_gr (K := K) (w := tri r s) (R := s+2) (a := dv) (ι := fun j => Sum.inr (.inr j)) (fun _ => rfl) (v i)

theorem tri_residues (hx : Arc x T) (hl : Arc l T) (hv : Arc v T)
    (hn : T.card = r+s+1) (h2 : (2 : K) ≠ 0)
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r l) i = 0) :
    ResidueData T (first x s) (middle r l) (last r v) (tri r s) r s := by
  refine residues (τ₁ := Fin (s+2)) (τ₂ := Fin (s+1)) hn h2 (extra_pair hl hv r)
    ?_ (first_gr x s) (middle_gr r l) (last_gr r v) hc ?_ ?_
  · rintro (i|i|i) <;> simp [tri,dx,dy,dv]
  · intro J hj he
    exact make_chart (Equiv.refl _) hx hl hj he.le _ _ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  intro J hj he
  exact make_chart (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)) hx hv hj he.le _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)


end Koszul
namespace Koszul
open Finset MvPolynomial
variable {E A : Type*} [LinearOrder E] [CommRing A]
variable {B C' : E → A} {I : Finset E} {i : E}

noncomputable def box (B C' : E → A) (i : E) : Ideal A :=
  Ideal.span {B i} ⊔ Ideal.span {C' i}

omit [LinearOrder E] in
theorem box_left (B C' : E → A) (i : E) : B i ∈ box B C' i :=
  inL (Ideal.subset_span (Set.mem_singleton _))

omit [LinearOrder E] in
theorem box_right (B C' : E → A) (i : E) : C' i ∈ box B C' i :=
  inR (Ideal.subset_span (Set.mem_singleton _))

theorem box_prod (z : E → A) (hz : ∀ i ∈ I, z i ∈ box B C' i) :
    ∏ i ∈ I, z i ∈ layer B C' I (I.card+1) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa [factor] using factor_mem B C' (Subset.refl (∅ : Finset E)) (by simp : (∅ : Finset E).card < 1)
  | @insert i I hi ih =>
    have hh := ih (fun j hj => hz j (mem_insert_of_mem hj))
    obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp (hz i (mem_insert_self _ _))
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [prod_insert hi,← e,add_mul,card_insert_of_notMem hi,mul_comm (B i),mul_comm (C' i),
      mul_assoc,mul_assoc v]
    apply Submodule.add_mem
    · exact Ideal.mul_mem_left _ u (layer_mono _ _ _ (by omega) (layer_insert hi hh))
    exact Ideal.mul_mem_left _ v (layer_insert_other hi hh)

theorem layer_map (e : A →+* A) (hb : ∀ i, e (B i) ∈ box B C' i)
    (hc : ∀ i, e (C' i) ∈ box B C' i)
    {l : ℕ} {f : A} (hf : f ∈ layer B C' I l) : e f ∈ layer B C' I (I.card+1) := by
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J,hj,_,rfl⟩ := hz
    let z := fun i => if i ∈ J then e (C' i) else e (B i)
    have h := box_prod (B := B) (C' := C') (I := I) z (by
      intro i _
      unfold z
      split
      · exact hc i
      exact hb i)
    rw [← prod_sdiff hj] at h
    rw [factor,map_mul,map_prod,map_prod,mul_comm]
    have h1 : ∏ i ∈ I \ J, z i = ∏ i ∈ I \ J, e (B i) :=
      prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    have h2 : ∏ i ∈ J, z i = ∏ i ∈ J, e (C' i) :=
      prod_congr rfl fun i hi => if_pos hi
    rwa [h1,h2] at h
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c z _ hz => rw [smul_eq_mul,map_mul]; exact Ideal.mul_mem_left _ _ hz

variable {K σ : Type*} [Field K] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

theorem reweight {w : σ → M} {a : M} {p : MvPolynomial σ K}
    (hp : IsWeightedHomogeneous w p a) (φ : M →+ N) :
    IsWeightedHomogeneous (φ ∘ w) p (φ a) := by
  intro d hd
  rw [← hp hd,Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,map_sum]
  exact sum_congr rfl fun _ _ => (map_nsmul _ _ _).symm

theorem eval_gr {w : σ → M} {a : M} {p : MvPolynomial σ K}
    (hp : IsWeightedHomogeneous w p a) (z : σ → MvPolynomial σ K)
    (hz : ∀ i, IsWeightedHomogeneous w (z i) (w i)) :
    IsWeightedHomogeneous w (aeval z p) a := by
  classical
  rw [p.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [aeval_monomial,← C_eq_algebraMap,← hp (mem_support_iff.mp hd),Finsupp.weight_apply]
  have ht : ∀ I : Finset σ,
      IsWeightedHomogeneous w (∏ i ∈ I, z i ^ d i) (∑ i ∈ I, d i • w i) := by
    intro I
    induction I using Finset.induction_on with
    | empty => rw [prod_empty,sum_empty]; exact isWeightedHomogeneous_one _ _
    | @insert i I hi ih =>
      rw [prod_insert hi,sum_insert hi]
      exact ((hz i).pow _).mul ih
  have he := (isWeightedHomogeneous_C w (coeff d p)).mul (ht d.support)
  rw [zero_add] at he
  exact he

def totalYZ : Deg →+ (ℤ × ℤ) where
  toFun a := (a.1,a.2.1+a.2.2)
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; abel

def vwt : Deg →+ ℤ := (AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))

theorem weight_comp (w : σ → M) (φ : M →+ N) (d : σ →₀ ℕ) :
    Finsupp.weight (φ ∘ w) d = φ (Finsupp.weight w d) := by
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,map_sum]
  exact sum_congr rfl fun _ _ => (map_nsmul _ _ _).symm

theorem take_v {w : σ → Deg} {p : MvPolynomial σ K} (u : ℕ)
    {a : Deg} (hp : IsWeightedHomogeneous (totalYZ ∘ w) p (totalYZ a)) :
    IsWeightedHomogeneous w (weightedHomogeneousComponent (vwt ∘ w) (u:ℤ) p)
      (a.1,a.2.1+a.2.2-u,u) := by
  intro d hd
  rw [coeff_weightedHomogeneousComponent,weight_comp] at hd
  split at hd
  next h =>
    have he := hp hd
    rw [weight_comp] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change (Finsupp.weight w d).2.2 = (u:ℤ) at h
    change (Finsupp.weight w d).1 = a.1 at h1
    change (Finsupp.weight w d).2.1 + (Finsupp.weight w d).2.2 = a.2.1+a.2.2 at h2
    ext <;> simp [h,h1]; omega
  contradiction

variable {r s : ℕ} {T : Finset E}
abbrev Vars (r s : ℕ) := Fin r ⊕ Fin (s+1) ⊕ Fin (s+2)

noncomputable def shear (r : ℕ) (p : (Fin (s+2) → K) →ₗ[K] (Fin (s+1) → K)) :
    Vars r s → Tri K r s := Sum.elim (fun i => X (.inl i)) (Sum.elim
      (fun i => X (.inr (.inl i))) (fun i => X (.inr (.inr i)) +
        block K (fun j => Sum.inr (.inl j)) (p (Pi.basisFun K _ i))))

variable (p : (Fin (s+2) → K) →ₗ[K] (Fin (s+1) → K))

theorem shear_gr (r : ℕ) (i : Vars r s) :
    IsWeightedHomogeneous (totalYZ ∘ tri r s) (shear r p i) ((totalYZ ∘ tri r s) i) := by
  rcases i with j|j|j
  · exact isWeightedHomogeneous_X _ _ _
  · exact isWeightedHomogeneous_X _ _ _
  refine (isWeightedHomogeneous_X K _ _).add ?_
  exact block_gr (K := K) (w := totalYZ ∘ tri r s) (R := s+1) (ι := fun j => Sum.inr (.inl j))
    (fun _ => rfl) _

omit [LinearOrder E] in
theorem shear_x (x : E → Fin r → K) (i : E) :
    aeval (shear r p) (first x s i) = first x s i := by
  change aeval _ (block K Sum.inl (x i)) = _
  rw [block_apply]
  simp [shear,first,block_apply]

omit [LinearOrder E] in
theorem shear_y (r : ℕ) (l : E → Fin (s+1) → K) (i : E) :
    aeval (shear r p) (middle r l i) = middle r l i := by
  unfold middle
  simp [Function.comp_apply,block_apply,shear]

omit [LinearOrder E] in
theorem shear_v (r : ℕ) (v : E → Fin (s+2) → K) (i : E) :
    aeval (shear r p) (last r v i) = last r v i + middle r (p ∘ v) i := by
  let b : (Fin (s+2) → K) →ₗ[K] Tri K r s :=
    block K (fun j => Sum.inr (.inr j)) + (block K (fun j => Sum.inr (.inl j))).comp p
  change aeval (shear r p) (block K (fun j => Sum.inr (.inr j)) (v i)) = b (v i)
  rw [block_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr (v i),map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,aeval_C,aeval_X,map_smul,Pi.basisFun_repr,Algebra.smul_def]
  unfold b
  rw [LinearMap.add_apply,block_basis]
  rfl

noncomputable def transferMap (r u : ℕ) :
    Form E (Tri K r s) →+ Form E (Tri K r s) :=
  push ((weightedHomogeneousComponent (vwt ∘ tri r s) (u:ℤ)).toAddMonoidHom.comp
    ((aeval (shear r p) : Tri K r s →ₐ[K] Tri K r s).toRingHom.toAddMonoidHom))

omit [LinearOrder E] in
theorem transferMap_at (u : ℕ) (f : Form E (Tri K r s)) :
    transferMap p r u f = part (vwt ∘ tri r s) (u:ℤ)
      (push (aeval (shear r p) : Tri K r s →ₐ[K] Tri K r s).toRingHom.toAddMonoidHom f) := rfl

theorem transfer_structure (x : E → Fin r → K) (v : E → Fin (s+2) → K)
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0)
    (n u h : ℕ) : TransferData T (first x s) (middle r (p ∘ v)) (last r v) (tri r s) n u h
      (transferMap p r u) := by
  let e := (aeval (shear r p) : Tri K r s →ₐ[K] Tri K r s).toRingHom
  let L := middle r (p ∘ v)
  let V := last r v
  have el : ∀ i, e (L i) ∈ box L V i := by
    intro i
    rw [show e (L i) = L i from shear_y p _ _ _]
    exact box_left _ _ _
  have ev : ∀ i, e (V i) ∈ box L V i := by
    intro i
    rw [show e (V i) = V i + L i from shear_v p _ _ _]
    exact Submodule.add_mem _ (box_right _ _ _) (box_left _ _ _)
  refine ⟨first_gr x s,middle_gr _ _,last_gr _ _,hc,?_,?_,?_⟩
  · intro j _ _ f hf
    rw [transferMap_at]
    have ho := push_on e.toAddMonoidHom hf.1
    refine ⟨ho.part _ _,?_,?_⟩
    · intro I
      have h1 := take_v u (eval_gr (reweight (hf.2.1 I) totalYZ) _ (shear_gr p r))
      rw [show post n u j = ((pre n j).1,(pre n j).2.1+(pre n j).2.2-u,(u:ℤ)) by
        simp [post,pre]; omega]
      exact h1
    · have hm : Level L V (2*j+1) (push e.toAddMonoidHom f) := by
        intro I
        by_cases hz : f I = 0
        · simp [push_at,hz]
        have h' := layer_map e el ev (hf.2.2 I)
        rw [(hf.1 _ hz).2] at h'
        exact h'
      exact hm.part (fun i => reweight (middle_gr _ (p ∘ v) i) vwt)
        (fun i => reweight (last_gr _ v i) vwt) _
  · intro f
    apply push_D
    intro i _ z
    change weightedHomogeneousComponent _ _ (e (_ * _)) = _ *
      weightedHomogeneousComponent _ _ (e z)
    rw [map_mul,show e (first x s i) = _ from shear_x p x i]
    have he := weighted_mul (reweight (first_gr x s i) vwt) (e z) (u:ℤ)
    rw [show vwt dx = 0 by rfl,zero_add] at he
    exact he
  · intro f
    apply push_W
    intro i _ z
    change weightedHomogeneousComponent _ _ (e (_ * _)) = _ *
      weightedHomogeneousComponent _ _ (e z)
    rw [Pi.mul_apply,Pi.pow_apply,map_mul e,map_mul e,map_pow e,show e (first x s i) = _ from shear_x p x i,
      show e (middle r (p ∘ v) i) = _ from shear_y p r (p ∘ v) i]
    have he := weighted_mul (reweight (((first_gr x s i).pow 2).mul
      (middle_gr r (p ∘ v) i)) vwt) (e z) (u:ℤ)
    rw [show vwt (2 • dx + dy) = 0 by rfl,zero_add] at he
    exact he

/-- Lemma 4.8, instantiated in the three polynomial blocks. -/
theorem poly_transfer {x : E → Fin r → K} {v : E → Fin (s+2) → K}
    (hx : Arc x T) (hl : Arc (p ∘ v) T) (hv : Arc v T)
    (hn : T.card = r+s+1) (h2 : (2 : K) ≠ 0)
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0)
    {m u h : ℕ} (hw : Window r s m u h)
    {f : Form E (Tri K r s)}
    (hf : Slice (middle r (p ∘ v)) (last r v) T 2 (tri r s) (pre (m-1) 1) f)
    (hd : D (first x s) T (W (first x s ^ 2 * middle r (p ∘ v)) T f) = 0) :
    ∃ q, Slice (middle r (p ∘ v)) (last r v) T 3 (tri r s) (post (m-1) u 1-dx) q ∧
      D (first x s) T q = transferMap p r u f :=
  transfer (transfer_structure p x v hc _ _ _) hw (tri_residues hx hl hv hn h2 hc) hf hd

end Koszul
namespace Koszul
namespace Rec
open Polynomial
variable {A : Type*} [CommRing A]

theorem swap_coeff (p : A[X][X]) (u t : ℕ) :
    ((Bivariate.swap p).coeff t).coeff u = (p.coeff u).coeff t := by
  induction p using Polynomial.induction_on' with
  | add f g h k => simp [h,k]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,Bivariate.swap_Y,Bivariate.swap_C,
      ← map_pow,coeff_mul_C,coeff_map]
    simp [coeff_C_mul,coeff_X_pow]
    split <;> simp

theorem one_coeff (a b : A[X]) :
    (a*b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  rw [coeff_mul,show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(1,0),(0,1)} by decide]
  simp

def Jet (z w : A[X]) (f : A[X][X]) (p : A) (i n : ℕ) : Prop :=
  ∃ a b c : A, (i = 0 → a = p ∧ b = 0) ∧ (i = 1 → b = p) ∧
    f.coeff 0 = C a * z^n ∧
    z * f.coeff 1 = C b * z^(n+1) + C c * w * z^n

variable {z w : A[X]} {f g : A[X][X]} {p q : A} {i n j m : ℕ}

theorem Jet.mul (h : Jet z w f p i n) (k : Jet z w g q j m) :
    Jet z w (f*g) (p*q) (i+j) (n+m) := by
  obtain ⟨a,b,c,h0,h1,he,hf⟩ := h
  obtain ⟨d,e,l,k0,k1,ke,kg⟩ := k
  refine ⟨a*d,b*d+a*e,c*d+a*l,?_,?_,?_,?_⟩
  · intro h
    simp [(h0 (by omega)).1,(h0 (by omega)).2,(k0 (by omega)).1,(k0 (by omega)).2]
  · intro h
    rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨h,h'⟩|⟨h,h'⟩
    · simp [h1 h,(k0 h').1,(k0 h').2]
    simp [k1 h',(h0 h).1,(h0 h).2]
  · rw [show (f*g).coeff 0 = f.coeff 0 * g.coeff 0 by simp [coeff_zero_eq_eval_zero],
      he,ke,pow_add,map_mul]
    ring
  · rw [one_coeff,mul_add,← mul_assoc,hf,mul_left_comm z (f.coeff 0),kg,he,ke]
    simp only [map_add,map_mul,pow_add]
    ring

theorem Jet.const (z w : A[X]) (a : A) : Jet z w (C (C a)) a 0 0 :=
  ⟨a,0,0,by simp,by simp,by simp,by simp⟩

theorem Jet.y (z w : A[X]) (a b : A) :
    Jet z w (C (C a) + C (C b) * X) b 1 0 :=
  ⟨a,b,0,by simp,by simp,by simp,by simp; ring⟩

theorem Jet.v (z w : A[X]) (a b : A) :
    Jet z w (C (C a * z) + C (C b * w) * X) a 0 1 := by
  refine ⟨a,0,b,by simp,by simp,by simp,?_⟩
  simp
  ring

theorem Jet.pow (h : Jet z w f p i n) (k : ℕ) : Jet z w (f^k) (p^k) (k*i) (k*n) := by
  induction k with
  | zero => simpa using Jet.const z w 1
  | succ k ih => rw [pow_succ,pow_succ,Nat.succ_mul,Nat.succ_mul]; exact ih.mul h

variable {K : Type*} [Field K] [CharP K 3] [Algebra K A] [IsDomain A]

theorem Jet.extract (l u : ℕ) (hu : u < 3^l) (h0 : 0 < u) (hne : (u : K) ≠ 0)
    (h : Jet (1+X) (1+C (algebraMap K A (1+(u:K)⁻¹))*X) f p 1 (3^l-1)) :
    (f.coeff 1).coeff u = (-1)^u * p := by
  obtain ⟨a,b,c,_,hb,_,he⟩ := h
  rw [hb rfl] at he
  let z : A[X] := 1+X
  let w : A[X] := 1+C (algebraMap K A (1+(u:K)⁻¹))*X
  have hz : z ≠ 0 := by
    intro e
    have h := congrArg (fun q : A[X] => q.coeff 0) e
    simp [z] at h
  have e : f.coeff 1 = C p * z^(3^l-1) + C c * (w*z^(3^l-2)) := by
    apply mul_left_cancel₀ hz
    rw [he,pow_succ,show 3^l-1 = 3^l-2+1 by omega,pow_succ]
    unfold w z
    ring
  have h1 : (z^(3^l-1)).coeff u = (-1)^u := by
    have h := congrArg (algebraMap K A) (recovery_coeff (K := K) l u hu)
    rw [← coeff_map] at h
    simpa [z] using h
  have h2 : (w*z^(3^l-2)).coeff u = 0 := by
    cases u with
    | zero => omega
    | succ j =>
      have h := congrArg (algebraMap K A) (recovery_cancel (K := K) l j hu hne)
      rw [← coeff_map] at h
      simpa [z,w] using h
  rw [e,coeff_add,coeff_C_mul,coeff_C_mul,h1,h2,mul_zero,add_zero,mul_comm]

end Rec

namespace Rec
open Polynomial
variable {K A σ : Type*} [Field K] [CommRing A]
variable {z w : A[X]} {i j : σ → ℕ}

theorem jet_monomial
    (e : MvPolynomial σ K →+* A[X][X]) (b : MvPolynomial σ K →+* A)
    (hc : ∀ c, e (MvPolynomial.C c) = C (C (b (MvPolynomial.C c))))
    (hx : ∀ u, Jet z w (e (MvPolynomial.X u)) (b (MvPolynomial.X u)) (i u) (j u))
    (d : σ →₀ ℕ) (c : K) :
    Jet z w (e (MvPolynomial.monomial d c)) (b (MvPolynomial.monomial d c))
      (Finsupp.weight i d) (Finsupp.weight j d) := by
  classical
  have h : ∀ I : Finset σ,
      Jet z w (∏ u ∈ I, e (MvPolynomial.X u)^d u)
        (∏ u ∈ I, b (MvPolynomial.X u)^d u)
        (∑ u ∈ I,d u • i u) (∑ u ∈ I,d u • j u) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa using Jet.const z w (1 : A)
    | @insert u I hu ih =>
      rw [Finset.prod_insert hu,Finset.prod_insert hu,Finset.sum_insert hu,Finset.sum_insert hu]
      exact ((hx u).pow _).mul ih
  rw [MvPolynomial.monomial_eq,Finsupp.prod,map_mul,map_mul,map_prod,map_prod,hc]
  simp only [map_pow]
  have h' := (Jet.const z w (b (MvPolynomial.C c))).mul (h d.support)
  rw [zero_add,zero_add] at h'
  exact h'

theorem recover_all [IsDomain A] [Algebra K A] [CharP K 3]
    (l u : ℕ) (hu : u < 3^l) (h0 : 0 < u) (hne : (u:K) ≠ 0)
    (e : MvPolynomial σ K →+* A[X][X]) (b : MvPolynomial σ K →+* A)
    (hc : ∀ c, e (MvPolynomial.C c) = C (C (b (MvPolynomial.C c))))
    (hx : ∀ v, Jet (1+X) (1+C (algebraMap K A (1+(u:K)⁻¹))*X)
      (e (MvPolynomial.X v)) (b (MvPolynomial.X v)) (i v) (j v))
    {f : MvPolynomial σ K}
    (hi : MvPolynomial.IsWeightedHomogeneous i f 1)
    (hj : MvPolynomial.IsWeightedHomogeneous j f (3^l-1)) :
    ((e f).coeff 1).coeff u = (-1)^u * b f := by
  classical
  rw [f.as_sum,map_sum,map_sum,finsetSum_coeff,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := jet_monomial e b hc hx d (MvPolynomial.coeff d f)
  rw [hi (MvPolynomial.mem_support_iff.mp hd),hj (MvPolynomial.mem_support_iff.mp hd)] at h
  exact h.extract l u hu h0 hne

noncomputable def tag (K : Type*) [Field K] (j : σ → ℕ) :
    MvPolynomial σ K →+* (MvPolynomial σ K)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) * X^(j i))

theorem tag_monomial (j : σ → ℕ) (d : σ →₀ ℕ) (c : K) :
    tag K j (MvPolynomial.monomial d c) =
      C (MvPolynomial.monomial d c) * X^(Finsupp.weight j d) := by
  classical
  rw [tag,MvPolynomial.eval₂Hom_monomial,MvPolynomial.monomial_eq,Finsupp.prod,Finsupp.prod,
    Finsupp.weight_apply,Finsupp.sum,RingHom.comp_apply,map_mul,map_prod]
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,
    smul_eq_mul,← map_pow]
  simp only [mul_assoc,Nat.mul_comm]

theorem tag_coeff (j : σ → ℕ) (f : MvPolynomial σ K) (u : ℕ) :
    (tag K j f).coeff u = MvPolynomial.weightedHomogeneousComponent j u f := by
  classical
  rw [f.as_sum,map_sum,map_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  have h := MvPolynomial.isWeightedHomogeneous_monomial j d (MvPolynomial.coeff d f) rfl
  rw [tag_monomial,coeff_C_mul,coeff_X_pow,MvPolynomial.weightedHomogeneousComponent_of_mem h]
  split <;> simp_all

end Rec

namespace Rec
open Polynomial
variable {K A σ : Type*} [Field K] [CommRing A]

theorem cast_weight (j : σ → ℕ) (d : σ →₀ ℕ) :
    Finsupp.weight (fun i => (j i : ℤ)) d = (Finsupp.weight j d : ℤ) := by
  simp [Finsupp.weight_apply,Finsupp.sum]

theorem nat_degree {j : σ → ℕ} {n : ℕ} {f : MvPolynomial σ K}
    (h : MvPolynomial.IsWeightedHomogeneous (fun i => (j i : ℤ)) f (n:ℤ)) :
    MvPolynomial.IsWeightedHomogeneous j f n := by
  intro d hd
  exact Int.ofNat_injective ((cast_weight j d).symm.trans (h hd))

theorem tag_int (j : σ → ℕ) (f : MvPolynomial σ K) (u : ℕ) :
    (tag K j f).coeff u =
      MvPolynomial.weightedHomogeneousComponent (fun i => (j i : ℤ)) (u:ℤ) f := by
  rw [tag_coeff]
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent,cast_weight]
  simp

noncomputable def combined (j : σ → ℕ) (e : MvPolynomial σ K →+* A[X])
    (h : MvPolynomial σ K →+* MvPolynomial σ K) : MvPolynomial σ K →+* A[X][X] :=
  Bivariate.swap.toRingEquiv.toRingHom.comp ((mapRingHom e).comp ((tag K j).comp h))

theorem combined_coeff (j : σ → ℕ) (e : MvPolynomial σ K →+* A[X])
    (h : MvPolynomial σ K →+* MvPolynomial σ K) (f : MvPolynomial σ K) (u : ℕ) :
    ((combined j e h f).coeff 1).coeff u =
      (e (MvPolynomial.weightedHomogeneousComponent (fun i => (j i : ℤ)) (u:ℤ) (h f))).coeff 1 := by
  change ((Bivariate.swap ((tag K j (h f)).map e)).coeff 1).coeff u = _
  rw [swap_coeff,coeff_map,tag_int]

end Rec

namespace Rec
open Polynomial
variable {r s : ℕ} {K E : Type*} [Field K]
abbrev Restr (K : Type*) [Field K] (s : ℕ) :=
  (Fin (s+2) → K) →ₗ[K] (Fin (s+1) → K)
abbrev Sect (K : Type*) [Field K] (s : ℕ) :=
  (Fin (s+1) → K) →ₗ[K] (Fin (s+2) → K)

noncomputable abbrev yl (K : Type*) [Field K] (r s : ℕ) :
    (Fin (s+1) → K) →ₗ[K] Tri K r s :=
  block K (fun j => Sum.inr (.inl j))
noncomputable abbrev vl (K : Type*) [Field K] (r s : ℕ) :
    (Fin (s+2) → K) →ₗ[K] Tri K r s :=
  block K (fun j => Sum.inr (.inr j))

def vy (r s : ℕ) : Vars r s → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

def vv (r s : ℕ) : Vars r s → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

variable (p : Restr K s) (q : Sect K s) (r : ℕ)

noncomputable def bar : Tri K r s →ₐ[K] Tri K r s :=
  MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (.inl i))
    (Sum.elim (fun i => MvPolynomial.X (.inr (.inl i)))
      (fun i => vl K r s (q (p (Pi.basisFun K _ i))))))

noncomputable def back (κ : K) : Tri K r s →+* (Tri K r s)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (Sum.elim (fun i => C (MvPolynomial.X (.inl i))) (Sum.elim
      (fun i => C (vl K r s (q (Pi.basisFun K _ i))) + C (MvPolynomial.X (.inr (.inl i))) * X)
      (fun i => C (vl K r s (q (p (Pi.basisFun K _ i)))) +
        C (MvPolynomial.C κ * yl K r s (p (Pi.basisFun K _ i))) * X)))

theorem back_C (κ c : K) :
    back p q r κ (MvPolynomial.C c) = C (MvPolynomial.C c) := by
  rw [back,MvPolynomial.eval₂Hom_C]; rfl

theorem linear_back {n : ℕ} (κ : K) (ι : Fin n → Vars r s)
    (l h : (Fin n → K) →ₗ[K] Tri K r s)
    (he : ∀ i, back p q r κ (MvPolynomial.X (ι i)) =
      C (l (Pi.basisFun K _ i)) + C (h (Pi.basisFun K _ i)) * X)
    (v : Fin n → K) :
    back p q r κ (block K ι v) = C (l v) + C (h v) * X := by
  rw [block_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr v]
  simp only [map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,back_C,he,map_smul l,map_smul h,Pi.basisFun_repr,MvPolynomial.smul_eq_C_mul,
    MvPolynomial.smul_eq_C_mul,map_mul C,map_mul C]
  ring

theorem back_y (κ : K) (v : Fin (s+1) → K) :
    back p q r κ (yl K r s v) = C (vl K r s (q v)) + C (yl K r s v) * X := by
  apply linear_back p q r κ (fun i => Sum.inr (.inl i)) ((vl K r s).comp q) (yl K r s)
  intro i
  rw [back,eval_var,yl,block_basis]
  rfl

theorem back_v (κ : K) (v : Fin (s+2) → K) :
    back p q r κ (vl K r s v) =
      C (vl K r s (q (p v))) + C (MvPolynomial.C κ * yl K r s (p v)) * X := by
  have h := linear_back p q r κ (fun i => Sum.inr (.inr i))
    (((vl K r s).comp q).comp p) (κ • (yl K r s).comp p) (by
      intro i
      rw [back,eval_var,LinearMap.smul_apply,MvPolynomial.smul_eq_C_mul]
      rfl) v
  rw [LinearMap.smul_apply,MvPolynomial.smul_eq_C_mul] at h
  exact h

end Rec


namespace Rec
open Polynomial
variable {s : ℕ} {K : Type*} [Field K] (p : Restr K s) (q : Sect K s) (r : ℕ)

noncomputable abbrev shift : Tri K r s →+* Tri K r s :=
  (MvPolynomial.aeval (shear r p) : Tri K r s →ₐ[K] Tri K r s).toRingHom

theorem tag_X (j : Vars r s) : tag K (vv r s) (MvPolynomial.X j) =
    C (MvPolynomial.X j) * X^(vv r s j) := eval_var _ _ _

theorem tag_y (v : Fin (s+1) → K) :
    tag K (vv r s) (yl K r s v) = C (yl K r s v) := by
  unfold yl
  rw [block_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,tag_X,tag,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_mul C]
  simp [vv]

noncomputable abbrev both (κ : K) :=
  combined (vv r s) (back p q r κ) (shift p r)

theorem both_eq (κ : K) (f : Tri K r s) :
    both p q r κ f = Bivariate.swap ((tag K (vv r s) (shift p r f)).map (back p q r κ)) := rfl

theorem both_C (κ c : K) :
    both p q r κ (MvPolynomial.C c) = C (C (bar p q r (MvPolynomial.C c))) := by
  rw [both_eq]
  have h : shift p r (MvPolynomial.C c) = MvPolynomial.C c := by simp [shift]
  rw [h,tag,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_C,back_C,Bivariate.swap_C_C]
  simp [bar]

set_option maxHeartbeats 500000 in
theorem both_jet (κ : K) (i : Vars r s) :
    Jet (1+X) (1+C (MvPolynomial.C κ)*X) (both p q r κ (MvPolynomial.X i))
      (bar p q r (MvPolynomial.X i)) (vy r s i) (vv r s i) := by
  rw [both_eq,show shift p r (MvPolynomial.X i) = shear r p i from MvPolynomial.aeval_X _ _]
  rcases i with i|i|i
  · rw [show shear r p (.inl i) = MvPolynomial.X (.inl i) by rfl]
    rw [tag_X,show vv r s (.inl i) = 0 from rfl,pow_zero,mul_one,map_C,back,eval_var]
    simp only [Sum.elim_inl,Bivariate.swap_C_C,bar,MvPolynomial.aeval_X]
    exact Jet.const _ _ _
  · rw [show shear r p (.inr (.inl i)) = MvPolynomial.X (.inr (.inl i)) by rfl]
    rw [tag_X,show vv r s (.inr (.inl i)) = 0 from rfl,pow_zero,mul_one,map_C,back,eval_var]
    simp only [Sum.elim_inl,Sum.elim_inr,bar,MvPolynomial.aeval_X]
    simp only [map_add,map_mul,Bivariate.swap_X,Bivariate.swap_C_C]
    exact Jet.y _ _ _ _
  let d := p (Pi.basisFun K _ i)
  let a := vl K r s (q d)
  let b := yl K r s d
  rw [show shear r p (.inr (.inr i)) = MvPolynomial.X (.inr (.inr i)) + yl K r s d by rfl]
  have e : back p q r κ (MvPolynomial.X (.inr (.inr i))) = C a + C (MvPolynomial.C κ * b) * X := by
    rw [back,eval_var]
    rfl
  have hbar : bar p q r (MvPolynomial.X (.inr (.inr i))) = a := MvPolynomial.aeval_X _ _
  rw [map_add,tag_y,tag_X,show vv r s (.inr (.inr i)) = 1 from rfl,pow_one,Polynomial.map_add,
    Polynomial.map_mul,map_C,e,map_X,map_C,back_y,hbar]
  have eq : Bivariate.swap (C (C a + C (MvPolynomial.C κ * b) * X) * X +
      C (C a + C b * X)) = C (C a * (1+X)) + C (C b * (1+C (MvPolynomial.C κ)*X)) * X := by
    simp only [map_add,map_mul,map_one,Bivariate.swap_X,Bivariate.swap_Y,Bivariate.swap_C_C]
    ring
  rw [eq]
  exact Jet.v _ _ _ _
end Rec


namespace Rec
open Polynomial
variable {K : Type*} [Field K] [CharP K 3] {r s : ℕ} (p : Restr K s) (q : Sect K s)

theorem recover (l u : ℕ) (hu : u < 3^l) (h0 : 0 < u) (hne : (u:K) ≠ 0)
    {f : Tri K r s} {a : ℤ}
    (hf : MvPolynomial.IsWeightedHomogeneous (tri r s) f (a,1,((3^l-1:ℕ):ℤ))) :
    (back p q r (1+(u:K)⁻¹) (MvPolynomial.weightedHomogeneousComponent (vwt ∘ tri r s)
      (u:ℤ) (shift p r f))).coeff 1 = (-1)^u * bar p q r f := by
  let ywt : Deg →+ ℤ := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))
  have hy := reweight hf ywt
  have hv := reweight hf vwt
  have ey : ywt ∘ tri r s = fun i => (vy r s i : ℤ) := by
    funext i; rcases i with i|i|i <;> rfl
  have ev : vwt ∘ tri r s = fun i => (vv r s i : ℤ) := by
    funext i; rcases i with i|i|i <;> rfl
  rw [ey] at hy
  rw [ev] at hv ⊢
  rw [← combined_coeff]
  exact recover_all (K := K) l u hu h0 hne _ (bar p q r).toRingHom
    (both_C p q r _) (both_jet p q r _) (nat_degree (n := 1) hy) (nat_degree hv)
end Rec

end Koszul
namespace Koszul
open Finset
variable {A E : Type*} [CommRing A] [LinearOrder E]
variable {B C : E → A} {T I : Finset E} {i j : E} {R S l : ℕ} {z u f : A}

theorem layer_box (hi : i ∈ I) (hf : f ∈ layer B C I l) : f ∈ box B C i := by
  have h : layer B C I l ≤ box B C i := by
    apply Ideal.span_le.mpr
    rintro _ ⟨J,_,_,rfl⟩
    by_cases hj : i ∈ J
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_prod_of_mem C hj) (box_right B C i))
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (dvd_prod_of_mem B
      (mem_sdiff.mpr ⟨hi,hj⟩)) (box_left B C i))
  exact h hf

theorem box_mul_layer (hi : i ∉ I) (hz : z ∈ box B C i) (hu : u ∈ layer B C I l) :
    z * u ∈ layer B C (insert i I) (l+1) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [add_mul,mul_comm (B i),mul_comm (C i),mul_assoc,mul_assoc t]
  exact Submodule.add_mem _ (Ideal.mul_mem_left _ _
    (layer_mono _ _ _ (Nat.le_succ l) (layer_insert hi hu)))
    (Ideal.mul_mem_left _ _ (layer_insert_other hi hu))

theorem box_single (hz : z ∈ box B C i) : z ∈ layer B C {i} 2 := by
  have h : (1:A) ∈ layer B C ∅ 1 := by
    simpa using box_prod (I := ∅) (B := B) (C' := C) B (by simp)
  simpa using box_mul_layer (notMem_empty i) hz h

theorem pair_layer (p : Pair B C T ⊥ R S) (hr : 1 < R) (hs : 1 < S)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j)
    (hf : f ∈ box B C i) (hg : f ∈ box B C j) : f ∈ layer B C {i,j} 3 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have hx := p.1.1 {i,j} (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) {j} (by simp [hj])
    (by simpa using hr) i hi (by simpa using hne)
  have hy := p.2.1 {j} (by simp [hj]) {j} (by simp [hj])
    (by simpa using hs) i hi (by simpa using hne)
  have e : ∀ Z : E → A, gens Z {j} = Ideal.span {Z j} := by intro; simp [gens]
  rw [bot_sup_eq,gens_insert,e,e,sup_comm (Ideal.span {C i}),sup_right_comm,
    sup_comm (Ideal.span {C j})] at hx
  rw [bot_sup_eq,e,e] at hy
  have hcx : B i*x ∈ box B C j ⊔ Ideal.span {C i} := by
    exact (Submodule.add_mem_iff_left _ (inR (Ideal.mem_span_singleton.mpr
      (dvd_mul_right (C i) y)))).mp (inL hg)
  obtain ⟨c,hc,d,rfl⟩ := split_single (hx _ hcx)
  have eq : B i * (c+C i*d) + C i*y = B i*c + C i*(B i*d+y) := by ring
  rw [eq] at hg ⊢
  have hdy := hy _ ((Submodule.add_mem_iff_right _ (Ideal.mul_mem_left _ _ hc)).mp hg)
  have hn : i ∉ ({j} : Finset E) := by simpa using hne
  exact Submodule.add_mem _ (box_mul_layer hn (box_left _ _ _) (box_single hc))
    (box_mul_layer hn (box_right _ _ _) (box_single hdy))

variable {O : Ideal A}

theorem box_mul_mod (hi : i ∉ I) (hz : z ∈ box B C i ⊔ O)
    (hu : u ∈ layer B C I l ⊔ O) : z*u ∈ layer B C (insert i I) (l+1) ⊔ O := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hu
  rw [add_mul,mul_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ (inL (box_mul_layer hi ha hc))
    (inR (O.mul_mem_left _ hd))) (inR (O.mul_mem_right _ hb))

theorem poly_box_prod (v : E → Polynomial A)
    (hv : ∀ i ∈ I, ∀ n, (v i).coeff n ∈ box B C i ⊔ O) (n : ℕ) :
    (∏ i ∈ I, v i).coeff n ∈ layer B C I (I.card+1) ⊔ O := by
  induction I using Finset.induction_on generalizing n with
  | empty =>
    have h : (1:A) ∈ layer B C ∅ 1 := by
      simpa using box_prod (I := ∅) (B := B) (C' := C) B (by simp)
    rw [prod_empty,card_empty,Polynomial.coeff_one]
    split
    · exact inL h
    exact zero_mem _
  | @insert i I hi ih =>
    rw [prod_insert hi,Polynomial.coeff_mul,card_insert_of_notMem hi]
    exact Submodule.sum_mem _ fun a _ => box_mul_mod hi (hv i (mem_insert_self _ _) _)
      (ih (fun j hj => hv j (mem_insert_of_mem hj)) _)

theorem back_layer (e : A →+* Polynomial A)
    (hb : ∀ i n, (e (B i)).coeff n ∈ box B C i ⊔ O)
    (hc : ∀ i n, (e (C i)).coeff n ∈ box B C i ⊔ O)
    (hf : f ∈ layer B C I l) (n : ℕ) :
    (e f).coeff n ∈ layer B C I (I.card+1) ⊔ O := by
  induction hf using Submodule.span_induction generalizing n with
  | mem z hz =>
    obtain ⟨J,hj,_,rfl⟩ := hz
    let v := fun i => if i ∈ J then e (C i) else e (B i)
    have h := poly_box_prod (B := B) (C := C) (I := I) (O := O) v (by
      intro i _ k
      unfold v
      split
      · exact hc i k
      exact hb i k) n
    rw [← prod_sdiff hj] at h
    rw [factor,map_mul,map_prod,map_prod,mul_comm]
    have h1 : ∏ i ∈ I \ J, v i = ∏ i ∈ I \ J, e (B i) :=
      prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    have h2 : ∏ i ∈ J, v i = ∏ i ∈ J, e (C i) :=
      prod_congr rfl fun i hi => if_pos hi
    rwa [h1,h2] at h
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,Polynomial.coeff_add]
    exact Submodule.add_mem _ (ha n) (hb n)
  | smul c z _ hz =>
    rw [smul_eq_mul,map_mul,Polynomial.coeff_mul]
    exact Submodule.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (hz _)

end Koszul
namespace Koszul
open Finset MvPolynomial Rec
variable {K E : Type*} [Field K] [LinearOrder E] {r s : ℕ} {p : Restr K s} {q : Sect K s}
variable {τ : Fin (s+2) → K} {v : E → Fin (s+2) → K} {T : Finset E}

structure Cut (p : Restr K s) (q : Sect K s) (τ : Fin (s+2) → K) : Prop where
  nz : τ ≠ 0
  kill : p τ = 0
  sect : ∀ w, p (q w) = w
  rem : ∀ w, ∃ c : K, w - q (p w) = c • τ

theorem Cut.linear (h : Cut p q τ) (r : ℕ) (w : Fin (s+2) → K) :
    vl K r s w - vl K r s (q (p w)) ∈ Ideal.span {vl K r s τ} := by
  obtain ⟨c,hc⟩ := h.rem w
  rw [← map_sub,hc,map_smul,smul_eq_C_mul,Ideal.mem_span_singleton]
  exact dvd_mul_left _ _

theorem bar_v (p : Restr K s) (q : Sect K s) (r : ℕ) (w : Fin (s+2) → K) :
    bar p q r (vl K r s w) = vl K r s (q (p w)) := by
  apply block_subst _ (q.comp p) (bar p q r)
  intro i
  rw [bar,aeval_X]
  rfl

omit [LinearOrder E] in
theorem bar_x (p : Restr K s) (q : Sect K s) (x : E → Fin r → K) (i : E) :
    bar p q r (first x s i) = first x s i := by
  simp [first,block_apply,bar]

omit [LinearOrder E] in
theorem bar_y (p : Restr K s) (q : Sect K s) (l : E → Fin (s+1) → K) (i : E) :
    bar p q r (middle r l i) = middle r l i := by
  simp [middle,block_apply,bar]

theorem Cut.restrict (h : Cut p q τ) (f : Tri K r s) :
    f - bar p q r f ∈ Ideal.span {vl K r s τ} := by
  refine retract_vars (bar p q r).toRingHom _ (fun k => by simp [bar]) ?_ f
  rintro (i|i|i)
  · simp [bar]
  · simp [bar]
  have he := h.linear r (Pi.basisFun K _ i)
  unfold vl at he
  rw [block_basis] at he
  simp only [bar,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X,Sum.elim_inr]
  exact he

theorem Cut.cancel (h : Cut p q τ) (r : ℕ) (w : Fin (s+2) → K) (hw : p w ≠ 0)
    (f : Tri K r s) (hf : vl K r s τ * f ∈
      Ideal.span {yl K r s (p w)} ⊔ Ideal.span {vl K r s w}) :
    f ∈ Ideal.span {yl K r s (p w)} ⊔ Ideal.span {vl K r s w} := by
  have hli : LinearIndependent K ![w,τ] := by
    apply linearIndependent_fin2.mpr
    refine ⟨h.nz,?_⟩
    intro a he
    change a • τ = w at he
    apply hw
    rw [← he,map_smul,h.kill,smul_zero]
  have ha : Arc ![w,τ] (univ : Finset (Fin 2)) :=
    fun _ _ _ => hli.linearIndepOn _
  let e := ((Equiv.sumAssoc (Fin (s+2)) (Fin (s+1)) (Fin r)).symm.trans
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))).trans (Equiv.sumComm _ _)
  have hc := (extra_good e ha (fun _ => p w)).1 {0} (subset_univ _)
    {0} (subset_univ _) (by simp) 1 (mem_univ _) (by decide) f
  simp only [bot_sup_eq,gens,coe_singleton,Set.image_singleton] at hc
  exact hc hf


theorem Cut.cancel_pair (h : Cut p q τ) (r : ℕ) (hs0 : 0 < s)
    (hl : Arc (p ∘ v) T) (hv : Arc v T) {I : Finset E} (hs : I ⊆ T) (hc : I.card = 2)
    (f : Tri K r s) (hf : vl K r s τ * f ∈
      layer (middle r (p ∘ v)) (last r v) I 3) :
    f ∈ layer (middle r (p ∘ v)) (last r v) I 3 := by
  have hm : ∀ i ∈ I, f ∈ box (middle r (p ∘ v)) (last r v) i := by
    intro i hi
    have hne := (hl {i} (singleton_subset_iff.mpr (hs hi)) (by simp)).ne_zero
      (show i ∈ (↑({i} : Finset E) : Set E) by simp)
    have hb := layer_box (B := middle r (p ∘ v)) (C := last r v) hi hf
    exact h.cancel r (v i) hne f hb
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hc
  exact pair_layer (extra_pair hl hv r) (by omega) (by omega) (hs (by simp)) (hs (by simp))
    hne (hm i (by simp)) (hm j (by simp))

omit [LinearOrder E] in
theorem Cut.back_gen (h : Cut p q τ) (v : E → Fin (s+2) → K) (r : ℕ)
    (κ : K) (i : E) (n : ℕ) :
    (back p q r κ (middle r (p ∘ v) i)).coeff n ∈
      box (middle r (p ∘ v)) (last r v) i ⊔ Ideal.span {vl K r s τ} ∧
    (back p q r κ (last r v i)).coeff n ∈
      box (middle r (p ∘ v)) (last r v) i ⊔ Ideal.span {vl K r s τ} := by
  let O := box (middle r (p ∘ v)) (last r v) i ⊔ Ideal.span {vl K r s τ}
  have h1 : vl K r s (q (p (v i))) ∈ O := by
    have hm : vl K r s (v i) ∈ O := inL (box_right _ _ _)
    exact (Submodule.sub_mem_iff_right O hm).mp (inR (h.linear r _))
  have h2 : yl K r s (p (v i)) ∈ O := inL (box_left _ _ _)
  have aux : ∀ a ∈ O, ∀ b ∈ O, (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff n ∈ O := by
    intro a ha b hb
    rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    split_ifs <;> simp [ha,hb,O.add_mem ha hb]
  change (back p q r κ (yl K r s (p (v i)))).coeff n ∈ O ∧
    (back p q r κ (vl K r s (v i))).coeff n ∈ O
  rw [back_y,back_v]
  exact ⟨aux _ h1 _ h2,aux _ h1 _ (O.mul_mem_left _ h2)⟩

theorem Cut.back_mem (h : Cut p q τ) (v : E → Fin (s+2) → K)
    (κ : K) {I : Finset E} {f : Tri K r s} {l : ℕ}
    (hf : f ∈ layer (middle r (p ∘ v)) (last r v) I l) :
    (back p q r κ f).coeff 1 ∈ layer (middle r (p ∘ v)) (last r v) I (I.card+1) ⊔
      Ideal.span {vl K r s τ} :=
  back_layer _ (fun i n => (h.back_gen v r κ i n).1) (fun i n => (h.back_gen v r κ i n).2)
    hf _




end Koszul
namespace Koszul
open MvPolynomial Finset Rec
variable {A E : Type*} [CommRing A] [LinearOrder E] {T : Finset E} {t : ℕ}
variable {X B V : E → A} {f g : Form E A} {O : Ideal A}

omit [LinearOrder E] in
theorem On.scale (hf : On T t f) (a : A) : On T t (a • f) :=
  fun I hn => hf I (right_ne_zero_of_mul (show a * f I ≠ 0 from hn))

theorem ModZero.diff (hf : ModZero O f) (Z : E → A) (T : Finset E) :
    ModZero O (D Z T f) := by
  intro I
  rw [D_apply,Finset.sum_apply]
  exact Submodule.sum_mem _ fun i _ => O.mul_mem_left _ (hf.contract i I)

theorem lift_mod {a : A} (hf : On T t f)
    (hm : ∀ I, f I ∈ layer B V I (I.card+1) ⊔ Ideal.span {a}) :
    ∃ g, On T t g ∧ Level B V (t+1) g ∧ ModZero (Ideal.span {a}) (f-g) := by
  have aux : ∀ I, ∃ b ∈ layer B V I (t+1), (b ≠ 0 → I ⊆ T ∧ I.card = t) ∧
      f I - b ∈ Ideal.span {a} := by
    intro I
    by_cases he : f I = 0
    · exact ⟨0,zero_mem _,by simp,by simp [he]⟩
    have ht := hf I he
    obtain ⟨b,hb,c,hc⟩ := split_single (hm I)
    rw [ht.2] at hb
    exact ⟨b,hb,fun _ => ht,Ideal.mem_span_singleton.mpr ⟨c,by rw [← hc]; ring⟩⟩
  choose g hg ho he using aux
  exact ⟨g,ho,hg,he⟩

variable {K : Type*} [Field K] {r s : ℕ} {p : Restr K s} {q : Sect K s}
variable {τ : Fin (s+2) → K} {v : E → Fin (s+2) → K} {x : E → Fin r → K}

noncomputable def undo (p : Restr K s) (q : Sect K s) (r : ℕ) (κ : K) :
    Tri K r s →+ Tri K r s where
  toFun z := (back p q r κ z).coeff 1
  map_zero' := by simp
  map_add' a b := by simp

omit [LinearOrder E] in
theorem undo_mul (p : Restr K s) (q : Sect K s) (κ : K) (x : E → Fin r → K) (i : E)
    (z : Tri K r s) :
    undo p q r κ (first x s i * z) = first x s i * undo p q r κ z := by
  have h : back p q r κ (first x s i) = Polynomial.C (first x s i) := by
    simp only [first,Function.comp_apply,block_apply,map_sum,map_mul,back_C]
    apply sum_congr rfl
    intro j _
    rw [back,eval_var]; rfl
  change (back p q r κ _).coeff _ = _ * (back p q r κ z).coeff _
  rw [map_mul,h,Polynomial.coeff_C_mul]

omit [LinearOrder E] in
theorem vl_ne (r : ℕ) (ht : τ ≠ 0) : vl K r s τ ≠ 0 :=
  (map_ne_zero_iff (vl K r s) (block_inj _ (fun _ _ e => Sum.inr.inj (Sum.inr.inj e)))).mpr ht

variable {F Q : Form E (Tri K r s)}

theorem Cut.divide (h : Cut p q τ) (hs : 0 < s) (hl : Arc (p ∘ v) T) (hv : Arc v T)
    (ho : On T 2 F) (hf : Level (middle r (p ∘ v)) (last r v) 3 F)
    (hm : ModZero (Ideal.span {vl K r s τ}) F) :
    ∃ b, On T 2 b ∧ Level (middle r (p ∘ v)) (last r v) 3 b ∧ F = vl K r s τ • b := by
  choose b hb using fun I => Ideal.mem_span_singleton.mp (hm I)
  have hbo : On T 2 b := fun I hn => ho I (by rw [hb]; exact mul_ne_zero (vl_ne r h.nz) hn)
  refine ⟨b,hbo,?_,funext hb⟩
  intro I
  by_cases he : b I = 0
  · rw [he]; exact zero_mem _
  obtain ⟨hi,hc⟩ := hbo I he
  apply h.cancel_pair r hs hl hv hi hc
  rw [← hb]
  exact hf I

theorem Cut.untransfer [CharP K 3] (h : Cut p q τ) (hs : 0 < s)
    (hl : Arc (p ∘ v) T) (hv : Arc v T) {l u : ℕ}
    (hu : u < 3^l) (h0 : 0 < u) (hne : (u:K) ≠ 0)
    (hf : Slice (middle r (p ∘ v)) (last r v) T 2 (tri r s) (pre (3^l-1) 1) F)
    (hqo : On T 3 Q) (hql : Level (middle r (p ∘ v)) (last r v) 4 Q)
    (hd : D (first x s) T Q = transferMap p r u F) :
    ∃ b, On T 2 b ∧ Level (middle r (p ∘ v)) (last r v) 3 b ∧
      D (first x s) T F = vl K r s τ • D (first x s) T b := by
  let κ := 1+(u:K)⁻¹
  let c := (-1 : Tri K r s)^u
  let G := c • push (undo p q r κ) Q
  have hgo : On T 3 G := (push_on _ hqo).scale c
  have hgm : ∀ I, G I ∈ layer (middle r (p ∘ v)) (last r v) I (I.card+1) ⊔
      Ideal.span {vl K r s τ} := fun I => Ideal.mul_mem_left _ c (h.back_mem v κ (hql I))
  have he : D (first x s) T G = push (bar p q r).toRingHom.toAddMonoidHom F := by
    unfold G
    rw [map_smul,← push_D (undo p q r κ) (fun i _ => undo_mul p q κ x i),hd]
    funext I
    change c * (back p q r κ (weightedHomogeneousComponent (vwt ∘ tri r s) (u:ℤ)
      (shift p r (F I)))).coeff 1 = bar p q r (F I)
    have hh := recover p q l u hu h0 hne (a := 1) (hf.2.1 I)
    unfold κ c
    rw [hh,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  obtain ⟨a,hao,hal,ha⟩ := lift_mod hgo hgm
  have hm : ModZero (Ideal.span {vl K r s τ}) (F - D (first x s) T G) := by
    rw [he]
    exact fun I => h.restrict (F I)
  have hm' := hm.add (ha.diff (first x s) T)
  rw [map_sub,sub_add_sub_cancel] at hm'
  have hoa : On T 2 (D (first x s) T a) := hao.diff _
  obtain ⟨b,hbo,hbl,hb⟩ := h.divide hs hl hv (hf.1.sub hoa)
    (hf.2.2.sub ((hal.diff _ _).cap hoa)) hm'
  refine ⟨b,hbo,hbl,?_⟩
  have e := congrArg (D (first x s) T) hb
  rwa [map_sub,D_D,sub_zero,map_smul] at e

noncomputable def vac (E A : Type*) [CommRing A] [LinearOrder E] : Form E A :=
  fun I => if I = ∅ then 1 else 0

theorem vac_on (T : Finset E) : On T 0 (vac E A) := by
  intro I h
  by_cases he : I = ∅
  · simp [he]
  simp [vac,he] at h

theorem W_vac (Z : E → A) {i : E} (hi : i ∈ T) :
    W Z T (vac E A) {i} = Z i := by
  rw [W_apply,Finset.sum_apply,sum_eq_single_of_mem i hi]
  · simp [put_apply,sign,vac,Finset.filter_singleton]
  · intro j _ hj
    simp [put_apply,hj]

def Boundary (X B V : E → A) (T : Finset E) (P : A) : Prop :=
  ∃ f, On T 2 f ∧ Level B V 3 f ∧ D X T f = P • W (X^2 * B) T (vac E A)

theorem Boundary.scale {P : A} (h : Boundary X B V T P) (w : A) :
    Boundary X B V T (w * P) := by
  obtain ⟨f,ho,hl,hd⟩ := h
  exact ⟨w • f,ho.scale _,fun I => Ideal.mul_mem_left _ w (hl I),
    by rw [map_smul,hd,mul_smul]⟩

variable {P : Tri K r s} {n : ℕ}

theorem Boundary.project
    (h : Boundary (first x s) (middle r (p ∘ v)) (last r v) T P)
    (hg : IsWeightedHomogeneous (tri r s) P (0,0,(n:ℤ))) :
    ∃ f, Slice (middle r (p ∘ v)) (last r v) T 2 (tri r s) (pre n 1) f ∧
      D (first x s) T f =
        P • W (first x s ^ 2 * middle r (p ∘ v)) T (vac E (Tri K r s)) := by
  obtain ⟨f,ho,hl,hd⟩ := h
  refine ⟨part (tri r s) (pre n 1) f,⟨ho.part _ _,gr_part _ _ _,
    hl.part (middle_gr _ _) (last_gr _ _) _⟩,?_⟩
  rw [← part_D (fun i _ => first_gr x s i),hd]
  apply Gr.part_eq
  have h0 : Gr (tri r s) 0 (vac E (Tri K r s)) := by
    intro I
    unfold vac
    split
    · exact isWeightedHomogeneous_one _ _
    · exact isWeightedHomogeneous_zero _ _ _
  have hz : ∀ i ∈ T, IsWeightedHomogeneous (tri r s) ((first x s ^ 2 * middle r (p ∘ v)) i)
      da := fun i _ => ((first_gr x s i).pow 2).mul (middle_gr _ _ _)
  intro I
  have ha := hg.mul (h0.wmul hz I)
  rw [show (0,0,(n:ℤ)) + (da + 0) = dx + pre n 1 by
    simp [da,dx,pre,Prod.mk_add_mk]] at ha
  exact ha

omit [LinearOrder E] in
theorem Cut.dvd (h : Cut p q τ) (he : bar p q r P = 0) : vl K r s τ ∣ P := by
  have hm := h.restrict P
  rw [he,sub_zero] at hm
  exact Ideal.mem_span_singleton.mp hm

omit [LinearOrder E] in
theorem Cut.cancel_power (h : Cut p q τ) {w : Tri K r s} (hw : bar p q r w ≠ 0)
    (k : ℕ) (hd : vl K r s τ ^ k ∣ w * P) : vl K r s τ ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha⟩ := hd
    rw [pow_succ',mul_assoc] at ha
    have he := congrArg (bar p q r) ha
    rw [map_mul,map_mul,bar_v,h.kill,map_zero,map_zero,zero_mul] at he
    obtain ⟨b,rfl⟩ := h.dvd ((mul_eq_zero.mp he).resolve_left hw)
    rw [mul_left_comm] at ha
    have hb := ih (P := b) ⟨a,mul_left_cancel₀ (vl_ne r h.nz) ha⟩
    rw [pow_succ']
    exact mul_dvd_mul_left _ hb

omit [LinearOrder E] in
theorem vl_gr (r : ℕ) (τ : Fin (s+2) → K) :
    IsWeightedHomogeneous (tri r s) (vl K r s τ) dv :=
  last_gr r (fun _ : Unit => τ) ()

omit [LinearOrder E] in
theorem degree_div {σ : Type*} {w : σ → Deg} {a b : Deg}
    {f z : MvPolynomial σ K} (hf : IsWeightedHomogeneous w f a)
    (hz : IsWeightedHomogeneous w z b) (hd : z ∣ f) :
    ∃ g, IsWeightedHomogeneous w g (a - b) ∧ f = z * g := by
  obtain ⟨u,hu⟩ := hd
  refine ⟨_,weighted_component u w (a-b),?_⟩
  rw [← weighted_mul hz,add_sub_cancel,← hu,hf.weightedHomogeneousComponent_same]

omit [LinearOrder E] in
theorem too_divisible (hg : IsWeightedHomogeneous (tri r s) P (0,0,(n:ℤ)))
    (hd : vl K r s τ ^ (n+1) ∣ P) : P = 0 := by
  obtain ⟨a,ha,he⟩ := degree_div hg ((vl_gr r τ).pow _) hd
  have h0 : a = 0 := by
    by_contra hn
    have hi := weight_nonneg vwt (by rintro (i|i|i) <;> simp [vwt,tri,dx,dy,dv]) ha hn
    simp [vwt,dv] at hi
  rw [he,h0,mul_zero]

theorem Cut.peel (h : Cut p q τ) (hx : Arc x T) (hr : 0 < r) (hl : Arc (p ∘ v) T)
    {i : E} (hi : i ∈ T)
    (he : P • W (first x s ^ 2 * middle r (p ∘ v)) T (vac E (Tri K r s)) =
      vl K r s τ • F) : ∃ a, P = vl K r s τ * a ∧
      a • W (first x s ^ 2 * middle r (p ∘ v)) T (vac E (Tri K r s)) = F := by
  have hc := congrFun he {i}
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,W_vac _ hi,Pi.mul_apply,
    Pi.pow_apply] at hc
  have hb := congrArg (bar p q r) hc
  rw [map_mul,map_mul,map_pow,bar_x,bar_y,map_mul,bar_v,h.kill,map_zero,map_zero,zero_mul] at hb
  have hX : first x s i ≠ 0 :=
    (map_ne_zero_iff _ (block_inj Sum.inl Sum.inl_injective)).mpr (arc_nonzero hx hr hi)
  have hL : middle r (p ∘ v) i ≠ 0 := (map_ne_zero_iff (yl K r s)
    (block_inj _ (fun _ _ e => Sum.inl.inj (Sum.inr.inj e)))).mpr (arc_nonzero hl (by omega) hi)
  obtain ⟨a,ha⟩ := h.dvd ((mul_eq_zero.mp hb).resolve_right (mul_ne_zero (pow_ne_zero _ hX) hL))
  refine ⟨a,ha,?_⟩
  rw [ha,mul_smul] at he
  funext I
  exact mul_left_cancel₀ (vl_ne r h.nz) (congrFun he I)

theorem Cut.all_powers (h : Cut p q τ) (hx : Arc x T) (hr : 0 < r)
    (hl : Arc (p ∘ v) T) {i : E} (hi : i ∈ T)
    (step : ∀ z : Tri K r s, IsWeightedHomogeneous (tri r s) z (0,0,(n:ℤ)) →
      Boundary (first x s) (middle r (p ∘ v)) (last r v) T z →
      ∃ b, On T 2 b ∧ Level (middle r (p ∘ v)) (last r v) 3 b ∧
        z • W (first x s ^ 2 * middle r (p ∘ v)) T (vac E (Tri K r s)) =
          vl K r s τ • D (first x s) T b)
    (k : ℕ) (hg : IsWeightedHomogeneous (tri r s) P (0,0,(n:ℤ)))
    (hb : Boundary (first x s) (middle r (p ∘ v)) (last r v) T P) :
    vl K r s τ ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    obtain ⟨b,ho,hb',he⟩ := step P hg hb
    obtain ⟨a,ha,hbnd⟩ := h.peel hx hr hl hi he
    obtain ⟨a',ha',he'⟩ := degree_div hg (vl_gr r τ) ⟨a,ha⟩
    have heq := mul_left_cancel₀ (vl_ne r h.nz) (ha.symm.trans he')
    subst a'
    have hw : bar p q r (vl K r s (v i)) ≠ 0 := by
      rw [bar_v]
      apply vl_ne
      intro hz
      apply arc_nonzero hl (by omega) hi
      change p (v i) = 0
      rw [← h.sect (p (v i)),hz,map_zero]
    have ha0 : Boundary (first x s) (middle r (p ∘ v)) (last r v) T a :=
      ⟨b,ho,hb',hbnd.symm⟩
    have hga := (vl_gr r (v i)).mul ha'
    rw [add_sub_cancel] at hga
    rw [ha,pow_succ']
    exact mul_dvd_mul_left _ (h.cancel_power hw k (ih hga (ha0.scale _)))


/-- Lemma 4.7. Use induction on powers dividing P instead of choosing a
counterexample of least order along the hyperplane. -/
theorem faithful [CharP K 3] (h : Cut p q τ) (hx : Arc x T)
    (hl : Arc (p ∘ v) T) (hv : Arc v T) (hn : T.card = r+s+1)
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0)
    {l u j : ℕ} (hw : Window r s (3^l) u j) (hu : ¬ 3 ∣ u)
    (hg : IsWeightedHomogeneous (tri r s) P (0,0,((3^l-1:ℕ):ℤ)))
    (hb : Boundary (first x s) (middle r (p ∘ v)) (last r v) T P) : P = 0 := by
  have h2 : (2:K) ≠ 0 := by
    have hz : (↑(2:ℕ):K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 3 2).mp (by decide)
    simpa using hz
  have hne : (u:K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 3 u).mp hu
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,hr,hs,_,hu0,hu1,_⟩ := id hw
  refine too_divisible hg (h.all_powers hx (by omega) hl hi ?_ _ hg hb)
  intro z hz hbz
  obtain ⟨f,hf,hd⟩ := hbz.project hz
  have hc' : D (first x s) T (W (first x s ^ 2 * middle r (p ∘ v)) T f) = 0 := by
    rw [anticomm hc,hd,map_smul,W_W,smul_zero,neg_zero]
  obtain ⟨a,ha,he⟩ := poly_transfer p hx hl hv hn h2 hc hw hf hc'
  rw [← hd]
  exact h.untransfer (by omega) hl hv (by omega) hu0 hne hf ha.1 ha.2.2 he

end Koszul
namespace Koszul
open MvPolynomial Finset Rec
variable {K E σ : Type*} [Field K] [LinearOrder E] {r s d : ℕ}
variable {T : Finset E} {x : E → Fin r → K} {v : E → Fin (s+2) → K}
variable {p : Restr K s} {q : Sect K s} {τ : Fin (s+2) → K}

theorem cut_exists (ht : τ ≠ 0) : ∃ (p : Restr K s) (q : Sect K s), Cut p q τ := by
  let N := Submodule.span K ({τ} : Set (Fin (s+2) → K))
  have hf : Module.finrank K ((Fin (s+2) → K) ⧸ N) = Module.finrank K (Fin (s+1) → K) := by
    have h := N.finrank_quotient_add_finrank
    have hn : Module.finrank K N = 1 := finrank_span_singleton ht
    rw [hn] at h
    simp at h ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hf
  let p := e.toLinearMap.comp N.mkQ
  have ker : LinearMap.ker p = N := by
    unfold p
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
      Submodule.ker_mkQ]
  obtain ⟨q,hq⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp N.mkQ_surjective))
  refine ⟨p,q,ht,?_,fun w => DFunLike.congr_fun hq w,?_⟩
  · rw [← LinearMap.mem_ker,ker]
    exact Submodule.subset_span (Set.mem_singleton τ)
  intro w
  have hw : w - q (p w) ∈ N := by
    rw [← ker,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply,hq,LinearMap.id_apply,sub_self]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c,hc.symm⟩

omit [LinearOrder E] in
theorem Cut.arc (h : Cut p q τ)
    (hv : ∀ I : Finset E, I.card ≤ s+1 → ∀ (c : E → K) (a : K),
      ∑ i ∈ I, c i • v i = a • τ → ∀ i ∈ I, c i = 0) : Arc (p ∘ v) T := by
  intro I _ hi
  rw [linearIndepOn_iff']
  intro J c hj hz
  have hh : p (∑ i ∈ J, c i • v i) = 0 := by
    simpa only [map_sum,map_smul,Function.comp_apply] using hz
  obtain ⟨a,ha⟩ := h.rem (∑ i ∈ J, c i • v i)
  rw [hh,map_zero,sub_zero] at ha
  exact hv J ((card_le_card (by exact_mod_cast hj)).trans hi) c a ha

omit [LinearOrder E] in
theorem cubic_zero [CharP K 3] (f : Fin r → σ) (g : Fin d → σ)
    {y : E → Fin d → K} (hc : ∀ j, ∑ i ∈ T, (x i j)^3 • y i = 0) :
    ∑ i ∈ T, block K f (x i) ^ 3 * block K g (y i) = 0 := by
  simp only [block_apply f,sum_pow_char,Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := congrArg (block K g) (hc j)
  simp only [map_sum,map_smul,smul_eq_C_mul,map_zero] at h
  calc
    _ = X (f j)^3 * ∑ i ∈ T, C (x i j ^ 3) * block K g (y i) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_pow,mul_pow]
      ring
    _ = 0 := by rw [h,mul_zero]

omit [LinearOrder E] in
theorem Cut.cubic [CharP K 3] (h : Cut p q τ)
    (hc : ∀ j, ∃ a : K, ∑ i ∈ T, (x i j)^3 • v i = a • τ) :
    ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0 := by
  have hp : ∀ j, ∑ i ∈ T, (x i j)^3 • (p ∘ v) i = 0 := by
    intro j
    obtain ⟨a,ha⟩ := hc j
    have he := congrArg p ha
    simpa only [map_sum,map_smul,h.kill,smul_zero,Function.comp_apply] using he
  convert cubic_zero (σ := Fin r ⊕ Fin (s+1) ⊕ Fin (s+2)) Sum.inl (fun i => .inr (.inl i)) hp using 1
  apply sum_congr rfl
  intro i _
  simp only [Pi.mul_apply,Pi.pow_apply,first,middle,Function.comp_apply]
  ring

noncomputable def cubicG (x : E → Fin r → K) (v : E → Fin (s+2) → K) (T : Finset E) :
    Poly K r (s+2) :=
  ∑ i ∈ T, leftX x (s+2) i ^ 3 * rightY r v i

theorem arc_separator (hx : Arc x T) {I : Finset E} (hi : I ⊆ T) (hn : I.card < r)
    {c : E} (hc : c ∈ T \ I) :
    ∃ g : Module.Dual K (Fin r → K), g (x c) ≠ 0 ∧ ∀ i ∈ I, g (x i) = 0 := by
  obtain ⟨hct,hci⟩ := mem_sdiff.mp hc
  have hl := hx (insert c I) (insert_subset_iff.mpr ⟨hct,hi⟩)
    (by rw [card_insert_of_notMem hci]; omega)
  let ic : ↥((insert c I : Finset E) : Set E) := ⟨c, by simp⟩
  let N := Submodule.span K (x '' (I : Set E))
  have hnot : x c ∉ N := by
    refine fun hmem => hl.linearIndependent.notMem_span ic (Submodule.span_mono ?_ hmem)
    rintro _ ⟨i, hi', rfl⟩
    refine ⟨⟨i, mem_insert_of_mem hi'⟩, ?_, rfl⟩
    intro he
    exact hci (by rwa [← show i = c from congrArg Subtype.val he])
  obtain ⟨g,hgc,hg⟩ := Submodule.exists_le_ker_of_notMem hnot
  exact ⟨g,hgc,fun i hi' => hg (Submodule.subset_span ⟨i,hi',rfl⟩)⟩

omit [LinearOrder E] in
theorem cubicG_rel (h : cubicG x v T = 0) (g : Module.Dual K (Fin r → K)) :
    ∑ i ∈ T, (g (x i))^3 • v i = 0 := by
  let A := MvPolynomial (Fin (s+2)) K
  let L : (Fin r → K) →ₗ[K] A := (Algebra.linearMap K A).comp g
  let z : Fin r ⊕ Fin (s+2) → A := Sum.elim (fun i => L (Pi.basisFun K _ i)) X
  let e := eval₂Hom (algebraMap K A) z
  have hx : ∀ i, e (leftX x (s+2) i) = C (g (x i)) :=
    fun i => eval_block Sum.inl z L (fun _ => rfl) (x i)
  have hv : ∀ i, e (rightY r v i) = block K id (v i) :=
    fun i => eval_block Sum.inr z (block K id) (fun i => (block_basis id i).symm) (v i)
  have he := congrArg e h
  simp only [cubicG,map_sum,map_mul,map_pow,hx,hv,map_zero] at he
  apply block_inj id Function.injective_id
  simpa only [map_sum,map_smul,smul_eq_C_mul,map_pow,map_zero] using he

theorem cubicG_ne (hx : Arc x T) (hv : Arc v T) (hr : 0 < r) (hn : T.card = r+s+1) :
    cubicG x v T ≠ 0 := by
  intro h
  obtain ⟨I,hi,hc⟩ := exists_subset_card_eq (show r-1 ≤ T.card by omega)
  have hcard : (T \ I).card = s+2 := by rw [card_sdiff_of_subset hi]; omega
  obtain ⟨c,hm⟩ := card_pos.mp (show 0 < (T \ I).card by omega)
  obtain ⟨g,hg,hz⟩ := arc_separator hx hi (by omega) hm
  have he := cubicG_rel h g
  rw [← sum_sdiff hi,sum_eq_zero (s := I) (fun i hi' => by simp [hz i hi']),add_zero] at he
  have hl := hv (T \ I) sdiff_subset hcard.le
  rw [linearIndepOn_iff'] at hl
  exact pow_ne_zero 3 hg (hl _ (fun i => g (x i) ^ 3) (subset_refl _) he c hm)

omit [LinearOrder E] in
theorem tau_ne [CharP K 3] (h : cubicG x v T ≠ 0)
    (hc : ∀ j, ∃ a : K, ∑ i ∈ T, (x i j)^3 • v i = a • τ) : τ ≠ 0 := by
  intro ht
  apply h
  apply cubic_zero Sum.inl Sum.inr
  intro j
  obtain ⟨a,ha⟩ := hc j
  rw [ha,ht,smul_zero]

end Koszul
namespace Koszul
open MvPolynomial Finset Rec
variable {K E : Type*} [Field K] {r s : ℕ}
variable {T : Finset E} {v : E → Fin (s+2) → K}

def addY (r s : ℕ) : Fin r ⊕ Fin (s+2) → Fin r ⊕ Fin (s+1) ⊕ Fin (s+2) :=
  Sum.elim Sum.inl (fun j => Sum.inr (.inr j))

theorem addY_inj (r s : ℕ) : Function.Injective (addY r s) := by
  rintro (i|i) (j|j) h <;> simp_all [addY]

noncomputable abbrev extendY (K : Type*) [Field K] (r s : ℕ) :
    Poly K r (s+2) →ₐ[K] Tri K r s := rename (addY r s)

variable (p : Restr K s) (r : ℕ)

noncomputable def along : Poly K r (s+2) →+* Polynomial (Tri K r s) :=
  eval₂Hom (Polynomial.C.comp C) (Sum.elim (fun i => Polynomial.C (X (.inl i)))
    (fun j => Polynomial.C (X (.inr (.inr j))) +
      Polynomial.C (yl K r s (p (Pi.basisFun K _ j))) * Polynomial.X))

noncomputable def delta : Poly K r (s+2) →+ Tri K r s where
  toFun f := (along p r f).coeff 1
  map_zero' := by simp
  map_add' _ _ := by simp

theorem along_zero (f : Poly K r (s+2)) :
    (along p r f).coeff 0 = extendY K r s f := by
  have h : (Polynomial.evalRingHom (0 : Tri K r s)).comp (along p r) =
      (extendY K r s).toRingHom := by
    apply ringHom_ext
    · intro a
      simp [along,extendY]
    · rintro (i|i) <;> simp [along,extendY,addY]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun h f

theorem delta_mul (a b : Poly K r (s+2)) :
    delta p r (a*b) = delta p r a * extendY K r s b + extendY K r s a * delta p r b := by
  change (along p r (a*b)).coeff 1 = _
  rw [map_mul,one_coeff,along_zero,along_zero]
  rfl

theorem delta_C (a : K) : delta p r (C a) = 0 := by
  change (along p r (C a)).coeff 1 = _
  simp [along]

theorem delta_x (i : Fin r) : delta p r (X (.inl i)) = 0 := by
  change (along p r (X (.inl i))).coeff 1 = _
  simp [along]

theorem delta_v (i : Fin (s+2)) :
    delta p r (X (.inr i)) = yl K r s (p (Pi.basisFun K _ i)) := by
  change (along p r (X (.inr i))).coeff 1 = _
  simp [along]

theorem delta_left (f : MvPolynomial (Fin r) K) :
    delta p r (rename Sum.inl f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C,delta_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,rename_X,delta_mul,delta_x,ha,zero_mul,mul_zero,add_zero]

theorem delta_cube [CharP K 3] (f : Poly K r (s+2)) : delta p r (f^3) = 0 := by
  rw [pow_succ,pow_two,delta_mul,delta_mul,map_mul]
  linear_combination (delta p r f * extendY K r s f ^ 2) * (CharP.cast_eq_zero (Tri K r s) 3)

theorem delta_expand [CharP K 3] (f : MvPolynomial (Fin (s+2)) K) :
    delta p r (rename Sum.inr (expand 3 f)) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C,rename_C,delta_C]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha =>
    rw [map_mul,map_mul,expand_X,map_pow,delta_mul,delta_cube,ha,zero_mul,mul_zero,add_zero]

theorem delta_right (v : E → Fin (s+2) → K) (i : E) :
    delta p r (rightY r v i) = middle r (p ∘ v) i := by
  change delta p r (block K Sum.inr (v i)) = yl K r s (p (v i))
  rw [block_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K _).sum_repr (v i),map_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [delta_mul,delta_C,zero_mul,zero_add,delta_v,map_smul,map_smul,Pi.basisFun_repr,
    smul_eq_C_mul,extendY,rename_C]

variable {r} {x : E → Fin r → K}

theorem extend_left (x : E → Fin r → K) (s : ℕ) (i : E) :
    extendY K r s (leftX x (s+2) i) = first x s i := by
  simp [leftX,first,block_apply,extendY,addY]

theorem extend_right (r : ℕ) (v : E → Fin (s+2) → K) (i : E) :
    extendY K r s (rightY r v i) = last r v i := by
  simp [rightY,last,block_apply,extendY,addY]

theorem delta_first (x : E → Fin r → K) (i : E) :
    delta p r (leftX x (s+2) i) = 0 := delta_left p _ (lin K (x i))

theorem delta_xmul (x : E → Fin r → K) (i : E) (z : Poly K r (s+2)) :
    delta p r (leftX x (s+2) i * z) = first x s i * delta p r z := by
  rw [delta_mul,delta_first,extend_left,zero_mul,zero_add]

theorem delta_G [CharP K 3]
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0) :
    delta p r (cubicG x v T) = 0 := by
  rw [cubicG,map_sum,← hc]
  apply sum_congr rfl
  intro i _
  rw [delta_mul,delta_cube,map_pow,extend_left,delta_right,Pi.mul_apply,Pi.pow_apply]
  ring

theorem delta_GP [CharP K 3]
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0)
    (hne : cubicG x v T ≠ 0) {z : Poly K r (s+2)} (he : delta p r (cubicG x v T * z) = 0) :
    delta p r z = 0 := by
  rw [delta_mul,delta_G p hc,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left
    ((map_ne_zero_iff _ (rename_injective _ (addY_inj r s))).mpr hne)

theorem map_degree {σ ι M : Type*} [AddCommMonoid M] {w : ι → M} {d : M}
    (e : MvPolynomial σ K →+* MvPolynomial ι K) (he : ∀ a, e (C a) = C a)
    (hx : ∀ i, IsWeightedHomogeneous w (e (X i)) d)
    {n : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous n) :
    IsWeightedHomogeneous w (e f) (n • d) := by
  classical
  rw [f.as_sum,map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply,Finsupp.sum] using hf (mem_support_iff.mp hm)
  rw [monomial_eq,map_mul,he,Finsupp.prod,map_prod,← hdeg,← zero_add ((∑ i ∈ m.support, m i) • d)]
  apply (isWeightedHomogeneous_C w _).mul
  suffices ∀ I : Finset σ, IsWeightedHomogeneous w (∏ i ∈ I, e (X i ^ m i))
      ((∑ i ∈ I, m i) • d) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,zero_smul]; exact isWeightedHomogeneous_one _ _
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,add_smul,map_pow]
    exact ((hx i).pow _).mul ih


theorem degree_P {n : ℕ} {z : MvPolynomial (Fin (s+2)) K} (hz : z.IsHomogeneous n)
    (r : ℕ) : IsWeightedHomogeneous (bi r (s+2))
      (rename Sum.inr z : Poly K r (s+2)) (0,(n:ℤ)) := by
  have h := map_degree (w := bi r (s+2)) (d := (0,1))
    (rename Sum.inr : MvPolynomial (Fin (s+2)) K →ₐ[K] Poly K r (s+2)).toRingHom
    (rename_C _) (fun i => by
      change IsWeightedHomogeneous _ (rename Sum.inr (X i)) _
      rw [rename_X]
      exact isWeightedHomogeneous_X _ _ _) hz
  simpa using h

theorem degree_tri {n : ℕ} {z : MvPolynomial (Fin (s+2)) K} (hz : z.IsHomogeneous n)
    (r : ℕ) : IsWeightedHomogeneous (tri r s)
      (extendY K r s (rename Sum.inr z)) (0,0,(n:ℤ)) := by
  have h := map_degree (w := tri r s) (d := dv)
    ((extendY K r s).toRingHom.comp
      (rename Sum.inr : MvPolynomial (Fin (s+2)) K →ₐ[K] Poly K r (s+2)).toRingHom)
    (by intro a; simp [extendY]) (fun i => by
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,extendY,rename_X]
      exact isWeightedHomogeneous_X _ _ _) hz
  simpa [dv] using h

theorem degree_U {m : ℕ} (hm : 3 ≤ m) (hm3 : 3 ∣ m)
    {a : MvPolynomial (Fin r) K} (ha : a.IsHomogeneous 2)
    {c : MvPolynomial (Fin (s+2)) K} (hc : c.IsHomogeneous ((m-3)/3)) (i : E) :
    IsWeightedHomogeneous (bi r (s+2)) (rightY r v i ^ 2 * rename Sum.inl a *
      rename Sum.inr (expand 3 c)) (2,((m-1:ℕ):ℤ)) := by
  have hv := block_gr (K := K) (w := bi r (s+2)) (ι := Sum.inr)
      (a := (0,1)) (fun _ => rfl) (v i)
  have h1 := map_degree (w := bi r (s+2)) (d := (1,0))
    (rename Sum.inl : MvPolynomial (Fin r) K →ₐ[K] Poly K r (s+2)).toRingHom
    (rename_C _) (fun j => by
      change IsWeightedHomogeneous _ (rename Sum.inl (X j)) _
      rw [rename_X]
      exact isWeightedHomogeneous_X _ _ _) ha
  have h2 := map_degree (w := bi r (s+2)) (d := (0,3))
    ((rename Sum.inr : MvPolynomial (Fin (s+2)) K →ₐ[K] Poly K r (s+2)).toRingHom.comp
      (expand 3).toRingHom) (by intro k; simp) (fun j => by
        change IsWeightedHomogeneous _ (rename Sum.inr (expand 3 (X j))) _
        rw [expand_X,map_pow,rename_X]
        exact (isWeightedHomogeneous_X K (bi r (s+2)) (.inr j)).pow 3) hc
  have h := ((hv.pow 2).mul h1).mul h2
  have he : (2:ℕ) • ((0,1):ℤ × ℤ) + (2:ℕ) • ((1,0):ℤ × ℤ) +
      ((m-3)/3) • ((0,3):ℤ × ℤ) = (2,((m-1:ℕ):ℤ)) := by
    ext <;> simp; omega
  rw [he] at h
  exact h

def GoodRep (p : Restr K s) (x : E → Fin r → K) (v : E → Fin (s+2) → K)
    (T : Finset E) (n : ℕ) (f : Poly K r (s+2)) : Prop :=
  ∃ w : E → Poly K r (s+2),
    (∀ i ∈ T, IsWeightedHomogeneous (bi r (s+2)) (w i) (2,(n:ℤ))) ∧
    (∀ i ∈ T, delta p r (rightY r v i * w i) = 0) ∧
    ∑ i ∈ T, (leftX x (s+2) * rightY r v) i * w i = f

variable {p} {n : ℕ} {a b : Poly K r (s+2)}

theorem GoodRep.add (ha : GoodRep p x v T n a) (hb : GoodRep p x v T n b) :
    GoodRep p x v T n (a+b) := by
  obtain ⟨f,hf,hfd,rfl⟩ := ha
  obtain ⟨g,hg,hgd,rfl⟩ := hb
  refine ⟨fun i => f i + g i,fun i hi => (hf i hi).add (hg i hi),?_,?_⟩
  · intro i hi
    rw [mul_add,map_add,hfd _ hi,hgd _ hi,add_zero]
  · simp only [mul_add,sum_add_distrib]

theorem GoodRep.smul (ha : GoodRep p x v T n a) (k : K) :
    GoodRep p x v T n (k • a) := by
  obtain ⟨f,hf,hfd,rfl⟩ := ha
  refine ⟨fun i => C k * f i,?_,?_,?_⟩
  · intro i hi
    simpa using (isWeightedHomogeneous_C (bi r (s+2)) k).mul (hf i hi)
  · intro i hi
    rw [mul_left_comm,delta_mul,delta_C,hfd _ hi,zero_mul,mul_zero,add_zero]
  · rw [smul_eq_C_mul,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem GoodRep.zero (p : Restr K s) (x : E → Fin r → K) (v : E → Fin (s+2) → K)
    (T : Finset E) (n : ℕ) : GoodRep p x v T n 0 := by
  exact ⟨0,fun _ _ => isWeightedHomogeneous_zero _ _ _,by simp,by simp⟩

theorem GoodRep.delta_zero (ha : GoodRep p x v T n a) : delta p r a = 0 := by
  obtain ⟨f,_,hd,rfl⟩ := ha
  rw [map_sum]
  apply sum_eq_zero
  intro i hi
  rw [Pi.mul_apply,mul_assoc,delta_xmul,hd _ hi,mul_zero]

theorem of_U [CharP K 3] {m : ℕ} (hm : 3 ≤ m) (hm3 : 3 ∣ m)
    {x : Fin (r+s+1) → Fin r → K} {v : Fin (r+s+1) → Fin (s+2) → K}
    (p : Restr K s) (h : a ∈ Submodule.span K (UGen K r s m x v)) :
    GoodRep p x v univ (m-1) a := by
  induction h using Submodule.span_induction with
  | zero => exact GoodRep.zero _ _ _ _ _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul k _ _ ha => exact ha.smul k
  | mem f hf =>
    obtain ⟨i,g,c,hg,hc,rfl⟩ := hf
    let z := rightY r v i ^ 2 * rename Sum.inl g * rename Sum.inr (expand 3 c)
    refine ⟨fun j => if j = i then z else 0,?_,?_,?_⟩
    all_goals simp only
    · intro j _
      split
      · exact degree_U hm hm3 hg hc i
      · exact isWeightedHomogeneous_zero _ _ _
    · intro j _
      by_cases he : j = i
      · subst j
        rw [if_pos rfl,show rightY r v i * z =
          rightY r v i ^ 3 * rename Sum.inl g * rename Sum.inr (expand 3 c) by unfold z; ring,
          delta_mul,delta_mul,delta_cube,delta_left,delta_expand]
        ring
      simp [he]
    · rw [sum_eq_single i]
      · rw [if_pos rfl,Pi.mul_apply]
        change leftX x (s+2) i * rightY r v i * z =
          leftX x (s+2) i * rightY r v i ^ 3 * rename Sum.inl g * rename Sum.inr (expand 3 c)
        unfold z
        ring
      · intro j _ hj
        simp [hj]
      · simp


end Koszul
namespace Koszul
open MvPolynomial Finset Rec
variable {K A E : Type*} [Field K] [CommRing A] [LinearOrder E] {r s : ℕ}
variable {T : Finset E} {x : E → Fin r → K} {v : E → Fin (s+2) → K}
variable {p : Restr K s} {t : ℕ}

omit [LinearOrder E] in
theorem On.times {f : Form E A} (h : On T t f) (V : E → A) : On T t (Koszul.scale V f) :=
  fun I hi => h I (right_ne_zero_of_mul hi)

omit [LinearOrder E] in
theorem On.one_ext {a b : Form E A} (ha : On T 1 a) (hb : On T 1 b)
    (h : ∀ i ∈ T, a {i} = b {i}) : a = b := by
  apply sub_eq_zero.mp
  funext I
  by_contra he
  obtain ⟨hi,hc⟩ := ha.sub hb I he
  obtain ⟨i,rfl⟩ := card_eq_one.mp hc
  exact he (sub_eq_zero.mpr (h i (singleton_subset_iff.mp hi)))

theorem closed_vec (Z w : E → A) (hz : ∑ i ∈ T, Z i * w i = 0) :
    D Z T (W w T (vac E A)) = 0 := by
  have h : On T 0 (D Z T (W w T (vac E A))) := ((vac_on T).wmul w).diff Z
  have h0 : On T 0 (0 : Form E A) := by intro I he; exact (he rfl).elim
  apply h.zero_ext h0
  rw [D_apply,Finset.sum_apply,Pi.zero_apply,← hz]
  apply sum_congr rfl
  intro i hi
  simp [del_apply,sign,W_vac w hi]

theorem delta_layer (p : Restr K s) (v : E → Fin (s+2) → K)
    {f : Form E (Poly K r (s+2))} (hf : On T 2 f) :
    Level (middle r (p ∘ v)) (last r v) 3 (push (delta p r) (scale (rightY r v) f)) := by
  intro I
  by_cases hz : f I = 0
  · simp [push_at,scale,hz]
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (hf I hz).2
  have hij : i ∉ ({j} : Finset E) := by simp [hne]
  let B := middle r (p ∘ v)
  let V := last r v
  have hb : ∀ a, B a ∈ box B V a := fun _ => box_left _ _ _
  have hv : ∀ a, V a ∈ box B V a := fun _ => box_right _ _ _
  rw [push_at,scale,prod_insert hij,prod_singleton,delta_mul,delta_mul,map_mul,
    delta_right,delta_right,extend_right,extend_right]
  exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ (Submodule.add_mem _
    (box_mul_layer hij (hb i) (box_single (hv j)))
    (box_mul_layer hij (hv i) (box_single (hb j)))))
    (Ideal.mul_mem_right _ _ (box_mul_layer hij (hv i) (box_single (hv j))))

theorem delta_boundary (hx : Arc x T) (hv : Arc v T) (hn : T.card = r+s+1)
    {n : ℕ} (hn0 : 0 < n) {w : E → Poly K r (s+2)}
    (hw : ∀ i ∈ T, IsWeightedHomogeneous (bi r (s+2)) (w i) (2,(n:ℤ)))
    (hz : ∑ i ∈ T, (leftX x (s+2) * rightY r v) i * w i = 0)
    {P : Tri K r s}
    (he : ∀ i ∈ T, delta p r (rightY r v i * w i) =
      P * (first x s ^ 2 * middle r (p ∘ v)) i) :
    Boundary (first x s) (middle r (p ∘ v)) (last r v) T P := by
  let f := W w T (vac E (Poly K r (s+2)))
  have ho : On T 1 f := (vac_on T).wmul w
  have hg : Gr (bi r (s+2)) (2,(n:ℤ)) f := by
    intro I
    by_cases h : f I = 0
    · rw [h]; exact isWeightedHomogeneous_zero _ _ _
    obtain ⟨hi,hc⟩ := ho I h
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    have hit := singleton_subset_iff.mp hi
    rw [show f {i} = w i from W_vac w hit]
    exact hw _ hit
  obtain ⟨a,ha,_,hd⟩ := poly_positive hx hv (by omega) ho hg (by decide) (by omega)
    (closed_vec _ _ hz)
  refine ⟨_,push_on _ (ha.times _),delta_layer p v ha,?_⟩
  rw [← push_D (delta p r) (fun i _ => delta_xmul p x i),scale_D,mul_comm (rightY r v),hd]
  apply On.one_ext (push_on _ (ho.times _)) (((vac_on T).wmul _).scale _)
  intro i hi
  rw [push_at,scale,prod_singleton,show f {i} = w i from W_vac w hi,he _ hi,
    Pi.smul_apply,W_vac _ hi,smul_eq_mul]

theorem GP_boundary [CharP K 3] (hx : Arc x T) (hv : Arc v T) (hn : T.card = r+s+1)
    (hc : ∑ i ∈ T, first x s i * (first x s ^ 2 * middle r (p ∘ v)) i = 0)
    (hne : cubicG x v T ≠ 0) {n : ℕ} (hn0 : 0 < n)
    {z : MvPolynomial (Fin (s+2)) K} (hg : z.IsHomogeneous n)
    (ha : GoodRep p x v T n (cubicG x v T * rename Sum.inr z)) :
    Boundary (first x s) (middle r (p ∘ v)) (last r v) T (extendY K r s (rename Sum.inr z)) := by
  have hz := delta_GP p hc hne ha.delta_zero
  obtain ⟨w,hw,hwd,he⟩ := ha
  let X := leftX x (s+2)
  let V := rightY r v
  let b : Poly K r (s+2) := rename Sum.inr z
  let u := fun i => X i ^ 2 * b - w i
  refine delta_boundary hx hv hn hn0 (w := u) ?_ ?_ ?_
  · intro i hi
    have hgr : IsWeightedHomogeneous (bi r (s+2)) (X i ^ 2 * b) (2,(n:ℤ)) := by
      have h := (sq_gr x (s+2) i).mul (degree_P hg r)
      rw [show ((2,0) : ℤ × ℤ) + (0,(n:ℤ)) = (2,(n:ℤ)) by simp [Prod.mk_add_mk]] at h
      exact h
    exact hgr.sub (hw i hi)
  · simp only [u,mul_sub,sum_sub_distrib]
    rw [he,cubicG,Finset.sum_mul,sub_eq_zero]
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply]
    unfold X b
    ring
  · intro i hi
    have hX : delta p r (X i ^ 2) = 0 := by
      unfold X
      rw [pow_two,delta_mul,delta_first,mul_zero,zero_mul,add_zero]
    have hb : delta p r b = 0 := hz
    unfold u
    rw [mul_sub,map_sub,hwd _ hi,sub_zero,delta_mul,delta_right,delta_mul,hX,hb,
      zero_mul,mul_zero,add_zero,mul_zero,add_zero,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
    unfold X b
    rw [extend_left]
    ring

/-- Proposition 4.2 in the range required for the theorem. -/
theorem separate (K : Type*) [Field K] [CharP K 3] {l r s : ℕ} (hl : 1 ≤ l)
    (hrs : r+s = 3 * 3^l) (hr : 3^l+1 ≤ r) (hs : 3^l+1 ≤ s) :
    separateInjective K r s (3^l) := by
  intro x v τ hX hV hL hC z hz hU
  have hm : 3 ≤ 3^l := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hl
  have hm3 : 3 ∣ 3^l := dvd_pow_self _ (by omega)
  have ho : Odd (3^l) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  obtain ⟨u,j,hw,hu⟩ := window_exists hrs hr hs hm3 ho hm
  have hx : Arc x univ := fun I _ => hX I
  have hv : Arc v univ := fun I _ => hV I
  have hn : (univ : Finset (Fin (r+s+1))).card = r+s+1 := by simp
  have hne := cubicG_ne hx hv (by omega) hn
  obtain ⟨p,q,h⟩ := cut_exists (tau_ne hne hC)
  have hl' : Arc (p ∘ v) univ := h.arc hL
  have hc := h.cubic hC
  have ha : GoodRep p x v univ (3^l-1) (cubicG x v univ * rename Sum.inr z) :=
    of_U hm hm3 p hU
  have hb := GP_boundary hx hv hn hc hne (by omega) hz ha
  have he := faithful h hx hl' hv hn hc hw hu (degree_tri hz r) hb
  apply rename_injective (Sum.inr : Fin (s+2) → Fin r ⊕ Fin (s+2)) Sum.inr_injective
  apply rename_injective (addY r s) (addY_inj r s)
  rw [map_zero,map_zero]
  exact he

theorem separate_galois (h r s : ℕ) (hh : 3 ≤ h) (hrs : r + s = 3 ^ h)
    (hr : 3 ^ (h - 1) + 1 ≤ r) (hs : 3 ^ (h - 1) + 1 ≤ s) :
    separateInjective (GaloisField 3 h) r s (3 ^ (h - 1)) := by
  have he : 3 ^ h = 3 * 3 ^ (h-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ h)]
  exact separate _ (by omega) (hrs.trans he) hr hs
end Koszul
end MDSAudit

theorem OMA.solution : type_of% @OMA.S_linear_mds_length_conjecture.main :=
  MDSAudit.main_of_separate MDSAudit.Koszul.separate_galois
