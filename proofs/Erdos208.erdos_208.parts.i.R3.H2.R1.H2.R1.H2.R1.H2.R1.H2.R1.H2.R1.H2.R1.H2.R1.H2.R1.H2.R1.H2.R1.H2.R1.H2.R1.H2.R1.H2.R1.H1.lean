import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket
public def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊
public def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊
public def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
public abbrev Multi (r : ℕ) := Fin r →₀ ℕ
public structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u
theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
public def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)
@[simp] theorem wt_zero : J.wt 0 = 0 := rfl
@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]
theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s
theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega
include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto
theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]
public def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1
@[simp] theorem row_zero : J.row F 0 = F := rfl
@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]
public def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]
theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]
theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun j _ ↦ ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl
private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ t (j : Fin d),
      coeff (J.power j) (translate t P) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j ↦ ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeff_smul_apply, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl
private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ coeff u (translate v P) := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hv i) _
theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change coeff (J.power k) (translate t P) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [MvPolynomial.translate_translate, sub_add_cancel] at step
theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, Root.ext_iff, eq_comm (a := j.succ)]
    | succ i =>
      simp [Root.ext_iff, Ne.symm (Fin.succ_ne_zero i)]
theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section
section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section
variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]
public noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p
private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩
private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩
private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [if_neg hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))
end
section
variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]
theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]
end
section
variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h
end
section
open MvPolynomial
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h
end
section
open MvPolynomial
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]
variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]
private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩
end
end OAI.NumberTheory.Transcendence.Shared.LinearNormalization
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)
public def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto
public def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X
open OAI.NumberTheory.Transcendence.Shared.LinearNormalization in
private theorem degree_axis :
    (eval₂Hom (Int.castRingHom (Polynomial R)) (axis base i) F).natDegree ≤
      F.totalDegree := by
  let b := Function.update base i 0
  let v := fun k ↦ if k = i then (1 : ℤ) else 0
  have heq : axis base i = fun k ↦
      Polynomial.C (b k) + Polynomial.C (algebraMap ℤ R (v k)) * Polynomial.X := by
    ext1 k
    by_cases h : k = i <;> simp [axis, b, v, h]
  rw [heq]
  exact natDegree_line_le F b v
public def wire : G d (Polynomial R) :=
  J.motion F (axis base i)
theorem eval_wire (t : R) :
    Unitriangular.map (Polynomial.evalRingHom t) (J.wire F base i) =
      J.motion F (Function.update base i t) := by
  unfold wire
  rw [map_motion]
  congr 1
  funext k
  by_cases h : k = i <;> simp [axis, h]
theorem horizontal_wire [NeZero r] {D : ℕ} (hs : 0 < s) (hD : s ≤ D)
    (hF : F.totalDegree ≤ D) :
    Horizontal J.shape (J.wire F base i) D where
  pos := hs.trans_le hD
  deg := by
    rintro ⟨j, k, hjk⟩
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      simp only [entry, wire, motion_succ]
      exact (degree_axis ..).trans <| (totalDegree_hasse_le ..).trans <|
        (Nat.sub_le ..).trans <| J.degree_row F j hD hF
  dvd := by
    intro A _ f x z root
    rw [wire, map_motion, map_motion]
    refine J.dvd_motion F ?_ root.i root.j
    intro k
    by_cases h : k = i <;> simp [axis, h]
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Parameters
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real Filter AlgebraicTransport.Hermite
public def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)
public def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a
public def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))
theorem slack_pos (d : ℕ) (L : ℝ) : 0 < slack d L :=
  exp_pos _
public structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)
namespace Parameters
variable {r d : ℕ} {a L : ℝ}
theorem exists_parameters (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    Nonempty (Parameters r d a L) := by
  have hp := slack_pos d L
  let σ := min (slack d L * a / (r * (10 * (d : ℝ)^3))) (min (a / (2 * (d : ℝ)^3)) 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / slack d L)
  refine ⟨⟨σ, by unfold σ; positivity, min_le_of_right_le (min_le_left ..),
    min_le_of_right_le (min_le_right ..), ?_, M, ?_⟩⟩
  · rw [wireLeak, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc,
      ← le_div_iff₀' (by positivity)]
    exact min_le_left ..
  · rw [← div_le_iff₀' hp]
    exact hM.le.trans (le_add_of_nonneg_right zero_le_one)
variable (p : Parameters r d a L)
public def slope : ℝ := 2 / p.σ ^ 2 + 1
theorem slope_nonneg : 0 ≤ p.slope := by unfold slope; positivity
public def radius : ℝ := 1 + (r + 2) * p.slope + p.M
theorem nodes_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nodes p.σ D := by
  have := p.pos
  unfold nodes
  positivity
theorem nodes_le {D : ℕ} (hD : 1 ≤ D) :
    (nodes p.σ D : ℝ) ≤ p.slope * D := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [mul_comm 2, mul_div_assoc, slope, add_mul, one_mul, mul_comm (D : ℝ)]
  exact add_le_add_right (by exact_mod_cast hD) _
theorem copies_pos : ∀ᶠ q : ℕ in atTop, 0 < copies p.σ q := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop p.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with q hq
  exact Nat.floor_pos.mpr hq
theorem copies_le (q : ℕ) : copies p.σ q ≤ q := by
  have := p.pos
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) p.one)
private def factor : ℝ := 10 * p.slope * (p.slope + 2)
private theorem wire_bound {D : ℕ} (hD : 1 ≤ D) {H W : ℝ} (hH : 1 + D ≤ H)
    (budget : D * H ≤ W) (q : ℕ) :
    wireCost (nodes p.σ D) (copies p.σ q) H ≤ q * p.factor * W := by
  have hB := p.slope_nonneg
  have hf : 0 ≤ p.factor := by unfold factor; positivity
  have hH0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ 1 + D).trans hH
  have hl : Real.log (2 + nodes p.σ D) + H ≤ (p.slope + 2) * H := by
    have log := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (2 : ℝ) + nodes p.σ D)
    linear_combination log + p.nodes_le hD + (p.slope + 1) * hH + hB +
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  unfold wireCost
  calc
    _ ≤ 10 * (p.slope * D) * q * ((p.slope + 2) * H) :=
      mul_le_mul_of_nonneg_left hl (by positivity) |>.trans (by
        gcongr
        · exact p.nodes_le hD
        · exact p.copies_le q)
    _ = q * p.factor * (D * H) := by unfold factor; ring
    _ ≤ _ := by gcongr
private theorem grid {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)
theorem budgets (hd : (1 : ℝ) ≤ d) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℕ} {H W : ℝ},
      1 ≤ D → 1 + D ≤ H → D * H ≤ W → 1 ≤ W →
      ∃ T ≥ L, (∃ t : ℕ, T = (1 + 1 / (8 * (d : ℝ))) ^ t * L) ∧
        p.radius * W ≤ T / 2 ∧
        ∀ q : ℕ,
          2 * (q * T * exp L + r * wireCost (nodes p.σ D) (copies p.σ q) H) ≤
            q * C * W := by
  let b := max L (2 * p.radius)
  let c := 2 * (2 * b * exp L + r * p.factor)
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro D H W hD hH budget hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have lo : L ≤ b * W := (le_mul_of_one_le_right hL.le hW).trans (by gcongr; exact le_max_left ..)
  obtain ⟨T, heq, lower, upper⟩ := grid hd hL lo
  refine ⟨T, lo.trans lower, heq, ?_, fun q ↦ ?_⟩
  · rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hW0).trans lower
  · calc
      _ ≤ 2 * (q * (2 * (b * W)) * exp L + r * (q * p.factor * W)) := by
        gcongr
        exact p.wire_bound hD hH budget q
      _ = q * c * W := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
end Parameters
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open MvPolynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
variable {s r d m M : ℕ}
public abbrev Node (r m : ℕ) := Fin r → Fin m
public def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i ↦ (j i).val
public abbrev Color (r m M : ℕ) := Node r m → Fin (M+1)
public def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0
public def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (- point ℤ j) f
theorem degree_paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) :
    (paint f c).totalDegree ≤ f.totalDegree :=
  totalDegree_finsetSum_le fun _ _ ↦
    (totalDegree_smul_le ..).trans (totalDegree_translate_le ..)
private theorem exists_turn (f : MvPolynomial (Fin r) ℤ) (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (- point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k ↦ if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun c h ↦ ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [if_pos rfl, if_pos rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]
variable {f : MvPolynomial (Fin r) ℤ}
variable {R : Type} [CommRing R] {a : Fin r → R} {y : R}
theorem Jet.translate (jet : Jet s f a y) (j : Node r m) :
    Jet s (translate (- point ℤ j) f) (a + point R j) y := by
  intro u hu
  have eq : Int.castRingHom R ∘ (- point ℤ j) + (a + point R j) = a := by
    ext; simp [point]
  rw [hasse_translate, eval₂Hom_translate, eq, jet _ hu]
private theorem wraparound (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    (Nat.card {c : Color r m M // c j = Fin.last M} : ℝ) ≤
      δ * Fintype.card (Color r m M) := by
  have even : EvenFibers (fun c : Color r m M ↦ c j) :=
    EvenFibers.of_prod (Equiv.piSplitAt j _) fun _ ↦ rfl
  rw [← even.card_mul (Fin.last M), Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h
theorem JetIndex.motion_match [NeZero d] (J : JetIndex s r d) (jet : Jet s f a y)
    (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    Match (fun c : Color r m M ↦ J.motion (paint f c) (a + point R j))
      (fun c ↦ central d y * J.motion (paint f c) (a + point R j)) δ := by
  obtain ⟨e, he⟩ := exists_turn (M := M) f j
  refine Match.symm ⟨e, le_trans (Nat.cast_le.mpr ?_) (wraparound j h)⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro c hne
  by_contra hc
  dsimp only at hne
  rw [he c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
  exact hne rfl
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {K : Type} [Field K]
public structure Code (s r : ℕ) (y : 𝓞 K) (W : ℝ)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R] where
  D : ℕ
  s_le : s ≤ D
  H : ℝ
  D_le : 1 + D ≤ H
  budget : D * H ≤ W
  f : MvPolynomial (Fin r) ℤ
  deg : f.totalDegree ≤ D
  size : ‖f‖ ≤ Real.exp W
  t : Fin r → R
  shift (i) : ∃ b c : 𝓞 K, c ≠ 0 ∧
    algebraMap (𝓞 K) R c * t i = algebraMap (𝓞 K) R b ∧
    ∀ v : InfinitePlace K, v b ≤ Real.exp H ∧ v c ≤ Real.exp H
  jet : Jet s f t (algebraMap (𝓞 K) R y)
variable {s r : ℕ} {y : 𝓞 K}
namespace Code
variable {W : ℝ} {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable (C : Code s r y W R)
theorem positive [NeZero s] : 1 ≤ C.D :=
  (NeZero.one_le (n := s)).trans C.s_le
theorem nonneg : 0 ≤ C.H :=
  le_trans (by positivity) C.D_le
theorem square : (C.D : ℝ)^2 ≤ W := by
  rw [pow_two]
  apply le_trans _ C.budget
  gcongr
  exact (le_add_of_nonneg_left zero_le_one).trans C.D_le
end Code
variable [NumberField K]
open scoped nonZeroDivisors in
private theorem away (a : Fin r → K) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧
      IsLocalization.Away u R ∧ ∀ i, a i ∈ R := by
  obtain ⟨⟨u, hu⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ a
  refine ⟨u, Localization.subalgebra K _ (Submonoid.powers_le.mpr hu),
    nonZeroDivisors.ne_zero hu, inferInstance, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := h i
  refine ⟨b, u, Submonoid.mem_powers _, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
  rw [hb, Algebra.smul_def, mul_comm]
theorem exists_code {J cost : ℝ} (hJ : 0 ≤ J) (enc : Encoding.Encoded s r y J cost) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧ IsLocalization.Away u R ∧
      Nonempty (Code s r y (J + cost) R) := by
  obtain ⟨D, hs, H, hD, budget, f, deg, size, a, shift, jet⟩ := enc
  obtain ⟨u, R, hu, loc, mem⟩ := away a
  let t : Fin r → R := fun i ↦ ⟨a i, mem i⟩
  refine ⟨u, R, hu, loc, ⟨⟨D, hs, H, hD, budget.trans (le_add_of_nonneg_left hJ),
    f, deg, size, t, ?_, ?_⟩⟩⟩
  · intro i
    obtain ⟨b, c, hc, ha, bounds⟩ := shift i
    refine ⟨b, c, hc, ?_, bounds⟩
    rw [mul_comm]
    exact Subtype.ext ha
  · intro v hv
    let φ : R →+* K := R.val.toRingHom
    have inj : Function.Injective φ := Subtype.val_injective
    apply inj
    rw [← RingHom.comp_apply, comp_eval₂Hom,
      Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom K),
      apply_ite φ, map_zero]
    exact jet _ hv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real MvPolynomial OAI.NumberTheory.ABC.Decoder
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {s r d m M D : ℕ}
private theorem point_norm (j : Node r m) (i : Fin r) :
    ‖point ℤ j i‖ ≤ (m : ℝ) := by
  simp [point, (j i).isLt.le]
private theorem shifted {t : Fin r → ℤ}
    (ht : ∀ i, ‖t i‖ ≤ (m : ℝ)) {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b) :
    ‖translate t f‖ ≤ exp (b + D * m) := by
  have one : 1 ≤ exp (m : ℝ) := one_le_exp (by positivity)
  rw [exp_add, exp_nat_mul]
  refine (norm_bind₁_le_pow one ?_ f).trans ?_
  · intro i
    refine (norm_add_le ..).trans (le_trans ?_ (add_one_le_exp _))
    rw [norm_C, norm_X]
    gcongr
    exact ht i
  · exact mul_le_mul size (pow_le_pow_right₀ one deg) (by positivity) (by positivity)
private theorem paint_norm {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b)
    (c : Color r m M) :
    ‖paint f c‖ ≤ exp (r * m + (M + (b + D * m))) := by
  have card : (Fintype.card (Node r m) : ℝ) ≤ exp (r * (m : ℝ)) := by
    simp only [Node, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp (m : ℝ) |>.trans' (by linarith)) r
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold paint
  apply norm_sum_le_of_le
  intro j _
  rw [exp_add]
  refine (norm_nsmul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
  · refine le_trans ?_ (add_one_le_exp M)
    exact_mod_cast (c j).isLt.le
  · exact shifted (by simpa using point_norm j) deg size
private theorem motion_size (J : JetIndex s r d) {b : ℝ} (hb : 0 ≤ b)
    {f : MvPolynomial (Fin r) ℤ} (hD : s ≤ D) (deg : f.totalDegree ≤ D)
    (size : ‖f‖ ≤ exp b) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion f (point ℤ j)) root : ℝ)| ≤ exp (b + D * m) := by
  rw [← Int.norm_eq_abs]
  rcases root with ⟨i, k, lt⟩
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    have coef :
        (J.motion f (point ℤ j)) i k.succ =
          coeff (J.power k) (translate (point ℤ j) (J.row f i)) := by
      rw [J.motion_succ, Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ),
        coeff_translate]
      rfl
    change ‖(J.motion f (point ℤ j)) i k.succ‖ ≤ _
    rw [coef]
    refine (norm_coeff_le ..).trans <|
      shifted (point_norm _) (J.degree_row f _ hD deg) ?_
    cases i using Fin.cases with
    | zero => exact size
    | succ i => simpa using one_le_exp hb
theorem JetIndex.palette_bound (J : JetIndex s r d)
    {B W : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ B * D)
    (hW : 1 ≤ W) (hs : s ≤ D) (hd : 1 ≤ D) (hD : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion (paint f c) (point ℤ j)) root : ℝ)| ≤
      exp ((1 + (r + 2) * B + M) * W) := by
  have nW : 0 ≤ W := zero_le_one.trans hW
  refine (motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root).trans ?_
  rw [exp_le_exp]
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have v : (D : ℝ) * m ≤ B * W :=
    calc
      _ ≤ (D : ℝ) * (B * D) := by gcongr
      _ = B * D^2 := by ring
      _ ≤ _ := by gcongr
  have u : (m : ℝ) ≤ B * W := (le_mul_of_one_le_left (by positivity) hd').trans v
  linear_combination (r : ℝ) * u + 2 * v + (M : ℝ) * hW
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.GridEnvelope
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport BoxAux OAI.LinearAlgebra
variable {d : ℕ} {L T : ℝ}
private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T/2)) :
    Match (fun x : Box d T ↦ x.val) (fun x ↦ x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e ↦ (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg
open MvPolynomial AlgebraicTransport.Hermite
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x ↦ box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e ↦ (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.AxisTranslation
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {r m ν : ℕ} {h ℓ : ℝ}
theorem shift_grid (g : (Fin r → R) → G d R) (t : Fin r → R)
    (lines : ∀ i base, Ride K P
      (fun j : Fin m × Fin ν ↦ g (Function.update base i (j.1.val : R)))
      (fun j ↦ g (Function.update base i (t i + j.1.val))) h ℓ) :
    Ride K P (fun j : Node r m × Fin ν ↦ g (point R j.1))
      (fun j ↦ g (t + point R j.1)) (r * h) (r * ℓ) := by
  let offset (S : Finset (Fin r)) (k) := if k ∈ S then t k else 0
  let path S (j : Node r m × Fin ν) := g (offset S + point R j.1)
  suffices ∀ S, Ride K P (path ∅) (path S) (S.card * h) (S.card * ℓ) by
    have beg : offset ∅ = 0 := funext fun _ ↦ by simp [offset]
    have last : offset Finset.univ = t := funext fun _ ↦ by simp [offset]
    simpa [path, beg, last] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact Ride.refl _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul,
      one_mul, one_mul]
    refine ih.trans ?_
    let Rest := {k // k ≠ i} → Fin m
    let A := Rest × Fin m × Fin ν
    let base (f : Rest) (k) :=
      if hk : k ≠ i then offset S k + (f ⟨k, hk⟩).val else 0
    have block : Ride K P
        (fun a : A ↦ g (Function.update (base a.1) i (a.2.1.val : R)))
        (fun a ↦ g (Function.update (base a.1) i (t i + a.2.1.val))) h ℓ :=
      Ride.batch fun f ↦ lines i (base f)
    let split : Node r m ≃ Rest × Fin m :=
      (Equiv.piSplitAt i _).trans (Equiv.prodComm _ _)
    let e : Node r m × Fin ν ≃ A :=
      (Equiv.prodCongr split (.refl _)).trans (Equiv.prodAssoc _ _ _)
    have fst (j) : (e j).1 = (fun k ↦ j.1 k.val) := rfl
    have snd (j) : (e j).2.1 = j.1 i := rfl
    convert block.reindex e using 1 <;>
      funext j <;>
      simp only [path, Function.comp_apply, fst, snd] <;>
      congr 1 <;>
      funext k <;>
      by_cases hk : k = i <;>
      simp [base, offset, point, hk, hi]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Translation
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {ι C N : Type} [Fintype ι] [Fintype C] [Fintype N]
variable {h δ : ℝ}
private theorem columns {u v : C × N → G d R}
    (r : ∀ n, Ride K P (fun c ↦ u (c, n)) (fun c ↦ v (c, n)) h δ) :
    Ride K P u v h δ :=
  have swapped : Ride K P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := Ride.batch r
  swapped.reindex (.prodComm C N)
public theorem diagram [Nonempty ι] [Nonempty C] [Nonempty N]
    {x : ι → G d R} {z : G d R} (comm : ∀ g, z * g = g * z)
    (u v : C × N → G d R)
    (stable : ∀ a, Match x (fun i ↦ x i * u a) δ)
    (move : ∀ c, Ride K P (fun n ↦ u (c, n)) (fun n ↦ v (c, n)) h δ)
    (turn : ∀ n, Match (fun c ↦ v (c, n)) (fun c ↦ z * v (c, n)) δ) :
    Shuttle K P x (fun i ↦ z * x i) (2 * h) (5 * δ) (Fintype.card (ι × C × N)) := by
  let X (a : ι × C × N) := x a.1
  let U a := X a * u a.2
  let V a := X a * v a.2
  have insert : Ride K P X U 0 δ :=
    columns fun a ↦ Ride.of_match P (stable a)
  have along : Ride K P U V h δ :=
    Ride.batch fun i ↦ (Ride.batch move).leftTranslate (x i)
  have vertical : Ride K P V (fun a ↦ z * V a) 0 δ := by
    have r : Ride K P v (fun b ↦ z * v b) 0 δ :=
      columns fun n ↦ Ride.of_match P (turn n)
    refine Ride.batch fun i ↦ ?_
    simpa only [V, X, ← mul_assoc, comm] using r.leftTranslate (x i)
  have top := insert.trans along
  have bottom := top.symm.leftTranslate z
  exact Shuttle.of_ride EvenFibers.fst EvenFibers.fst
    (((top.trans vertical).trans bottom).mono (le_of_eq (by ring)) (le_of_eq (by ring)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField Filter HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open Hermite (nodes copies)
open OAI.NumberTheory.ABC.Transport (Box)
variable {s r d : ℕ} [NeZero s] [NeZero r] [NeZero d] {a L T W : ℝ}
variable {K : Type} [Field K] [NumberField K] {y : 𝓞 K}
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]
public theorem far (interpolate : Hermite.InterpolationBound) (J : JetIndex s r d)
    (p : Parameters r d a L) (C : Code s r y W R)
    (hd : 1000 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong J.shape a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle K P (box R d T)
          (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x)
          (2 * (r * wireCost (nodes p.σ C.D) (copies p.σ q) C.H)) (5 * slack d L) D := by
  let m := nodes p.σ C.D
  have mn : NeZero m := ⟨(p.nodes_pos C.positive).ne'⟩
  let A := Color r m p.M
  let B := Node r m
  filter_upwards [
      interpolate J.shape (by omega) ha ha' p.pos p.small, p.copies_pos,
      eventually_ge_atTop (Fintype.card (Box d T) * Fintype.card A * Fintype.card B)]
    with q interp νpos large
  intro P str
  let ν := copies p.σ q
  have νn : NeZero ν := ⟨νpos.ne'⟩
  refine ⟨Fintype.card (Box d T × A × B × Fin ν), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← mul_assoc, sq]
    exact Nat.mul_le_mul large (p.copies_le q)
  let u (k : A × B × Fin ν) := J.motion (paint C.f k.1) (point R k.2.1)
  let v (k : A × B × Fin ν) := J.motion (paint C.f k.1) (C.t + point R k.2.1)
  refine diagram (fun _ ↦ central_comm ..) u v ?_ ?_ ?_
  · intro k
    exact p.absorb J hd hL hT hW range C.s_le C.positive C.square C.deg C.size R k.1 k.2.1
  · intro c
    refine Ride.mono (shift_grid (J.motion (paint C.f c)) C.t ?_) le_rfl p.leak
    intro i base
    have hor := J.horizontal_wire (paint C.f c) base i (NeZero.pos s) C.s_le
      ((degree_paint ..).trans C.deg)
    have along := interp P str K hor (C.t i) C.H C.nonneg (C.shift i)
    simp only [J.eval_wire] at along
    exact along
  · intro j
    exact J.motion_match C.jet j.1 p.wrap
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open AlgebraicTransport HorizontalPacket NumberField Filter Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
private theorem descend {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {R : Type} [CommRing R] [Algebra (𝓞 K) R]
    (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {T h ℓ : ℝ} {D : ℕ}
    (ride : Shuttle K P (box R d T)
      (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x) h ℓ D) :
    Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) h ℓ D := by
  refine Shuttle.delocalize (R := R) u hu ?_
  have cast (x) : Unitriangular.map (algebraMap (𝓞 K) R) (box (𝓞 K) d T x) = box R d T x := by
    unfold box
    rw [← Unitriangular.map_comp, Subsingleton.elim ((algebraMap (𝓞 K) R).comp _) (Int.castRingHom R)]
  simpa only [Function.comp_def, map_mul, map_central, cast] using ride
private theorem combine {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {L T h k δ H : ℝ} {D E : ℕ}
    (expand : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T) h δ D)
    (center : Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) (2 * k) (5 * δ) E)
    (cost : 2 * (h + k) ≤ H) (pos : 0 < δ) :
    Shuttle K P (box (𝓞 K) d L)
      (fun x ↦ box (𝓞 K) d L x * central d y) H (8 * δ) (D * E * D) := by
  simp_rw [← central_comm]
  exact ((expand.trans center).trans (expand.symm.leftTranslate (central d y))).mono
    (by linarith only [cost]) (by linarith only [pos])
public theorem of_hermite (interpolate : Hermite.InterpolationBound) : ShiftBound := by
  intro s r _ hs hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨d, ⟨J⟩⟩ := jetIndex_exists s r
  refine ⟨d, J.le, J.shape, ?_⟩
  intro _ a B L ha ha' hdB haB hL
  have hd := hs.trans J.le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  have hL' : (d : ℝ)^4 ≤ L := calc
    _ ≤ (d : ℝ)^8 := by gcongr; norm_num
    _ ≤ B^8 := by gcongr
    _ ≤ _ := hL
  obtain ⟨p⟩ := Parameters.exists_parameters hr (NeZero.pos d) ha L
  obtain ⟨M, hM, budget⟩ := p.budgets one (lt_of_lt_of_le (by positivity) hL')
  refine ⟨M, hM, ?_⟩
  intro K _ _ y j cost hj hc enc
  have hW : 1 ≤ j + cost := hc.trans (le_add_of_nonneg_left hj)
  obtain ⟨u, R, hu, loc, ⟨C⟩⟩ := exists_code hj enc
  obtain ⟨T, hT, ⟨t, grid⟩, range, bound⟩ := budget C.positive C.D_le C.budget hW
  obtain ⟨e, path⟩ := OAI.NumberTheory.ABC.Transport.Expansion.proved hd ha ha' hdB haB hL t grid
  refine ⟨e + 2 + e, ?_⟩
  filter_upwards [path, far interpolate J p C (by omega) ha ha' hL' hT hW range]
    with q expand center
  intro P str
  obtain ⟨D, hD, step⟩ := expand P.onInt str.onInt
  obtain ⟨E, hE, middle⟩ := center P str
  refine ⟨D * E * D, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hE) hD
  · have first : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T)
        (q * T * exp L) (slack d L) D := Shuttle.of_int K _ step
    exact combine first (descend u hu middle) (bound q) (slack_pos ..)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]
public def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]
lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]
lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp
lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]
lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]
lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}
public def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i
lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]
lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]
lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]
lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
public def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]
lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]
lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]
lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]
end PairVanishes
end SplitDot
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual
variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]
private def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1
private lemma fundamental_eq (j : Slot m ν) :
    fundamental R j = ∏ k, baseFactor R j k := by
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  unfold fundamental
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · have h : Finset.univ.filter (· < j.2) = Finset.Iio j.2 := by ext; simp
    simp [baseFactor, ← Finset.prod_filter, h]
  · simp [baseFactor, (Finset.mem_erase.mp hk).1]
private def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y
private def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0
private lemma factor (i j k : Slot m ν) (y t : R) :
    C (intercept (y * t) y i j k) + X * C (slope y j k) =
      C y * taylorAlgHom (t + i.1.val) (baseFactor R j k) := by
  unfold intercept slope baseFactor
  split
  · rw [taylorAlgHom_apply, _root_.map_sub, taylor_X, taylor_C]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul]
    ring
  · simp
public def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm
public lemma map_cleared (f : R →+* T) (x y : R) :
    (cleared (m := m) (ν := ν) x y).map f = cleared (f x) (f y) := by
  ext i j
  have hl : f ∘ intercept x y i j = intercept (f x) (f y) i j := by
    funext k
    simp [intercept, apply_ite f]
  have hr : f ∘ slope y j = slope (f y) j := by
    funext k
    simp [slope, apply_ite f]
  rw [Matrix.map_apply, cleared, cleared, Matrix.of_apply, Matrix.of_apply, map_splitPower,
    hl, hr]
public lemma cleared_eq {x y t : R} (h : y * t = x) :
    cleared (m := m) (ν := ν) x y = (y ^ (m * ν)) • matrix t := by
  subst x
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, matrix, Matrix.of_apply, sample_apply, cleared,
    Matrix.of_apply, splitPower,
    Equiv.prod_comp _ (fun k => C (intercept (y * t) y i j k) + X * C (slope y j k))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← _root_.map_prod, ← fundamental_eq,
    taylorAlgHom_apply, ← _root_.map_pow, coeff_C_mul]
  simp [Slot]
open NumberField
variable {K : Type} [Field K]
public lemma det_cleared_ne [CharZero K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (cleared (m := m) (ν := ν) x y).det ≠ 0 := by
  let f := algebraMap (𝓞 K) K
  have hn : f y ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have h : f y * (f x / f y) = f x := mul_div_cancel₀ _ hn
  intro he
  have hz := congrArg f he
  rw [f.map_det, map_zero] at hz
  change ((cleared (m := m) (ν := ν) x y).map f).det = 0 at hz
  rw [map_cleared, cleared_eq h, Matrix.det_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (det_ne_zero (fun _ _ e => Fin.ext (Nat.cast_injective e)) _) hz
variable {H : ℝ}
private lemma node_bound (i j : Fin m) :
    ‖(i.val : ℂ) - j.val‖ ≤ (m : ℝ) := by
  have b (k : Fin m) : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  have n (k : Fin m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [n i, b j], by linarith only [n j, b i]⟩
private lemma entry_bound (x y : ℂ) (hx : ‖x‖ ≤ Real.exp H) (hy : ‖y‖ ≤ Real.exp H)
    (i j : Slot m ν) :
    ‖cleared x y i j‖ ≤ ((2 + m) * Real.exp H * 2) ^ (m * ν) := by
  let A := (2 + m) * Real.exp H
  have ha : 0 < A := by unfold A; positivity
  let B := Real.logb 2 A
  have e : (2 : ℝ)^B = A := Real.rpow_logb (by norm_num) (by norm_num) ha
  have by' : ‖y‖ ≤ A :=
    hy.trans (le_mul_of_one_le_left (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  refine (norm_splitPower_le_bits (a := intercept x y i j) (b := slope y j) (B := B)
    ?_ ?_ _ _).trans ?_
  · intro k
    rw [e, intercept]
    split
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add hx
        (mul_le_mul hy (node_bound ..) (norm_nonneg _) (by positivity))).trans ?_
      dsimp [A]
      linarith only [Real.exp_pos H]
    · exact by'
  · intro k
    rw [e, slope]
    split
    · exact by'
    · simpa using ha.le
  · rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, e]
public lemma row_cleared (x y : 𝓞 K) (hH : 0 ≤ H)
    (h : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    RowCost K (cleared (m := m) (ν := ν) x y) (10 * m * ν * (Real.log (2 + m) + H)) := by
  intro v i
  let A := (2 + m) * Real.exp H
  have ha : 2 ≤ A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hH))
  have unit (j : Slot m ν) : v (cleared x y i j : 𝓞 K) ≤ (A * 2) ^ (m * ν) := by
    let f := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖(cleared x y).map f i j‖ ≤ _
    rw [map_cleared]
    apply entry_bound
    · exact (v.norm_embedding_eq _).trans_le (h v).1
    · exact (v.norm_embedding_eq _).trans_le (h v).2
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) ha _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) ha
  calc
    _ ≤ A ^ (m * ν) * (A * A) ^ (m * ν) := by gcongr
    _ ≤ _ := by
      rw [mul_pow A A, ← pow_add, ← pow_add,
        show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans ha) (by omega)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy)
variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}
public structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)
private lemma parameters_fit (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (d : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ D : ℕ, Fits d a σ q D (nodes σ D) (copies σ q) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((d : ℝ)^3))] with q hq hq' D
  have hm : 2 * D / σ^2 ≤ nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ copies σ q := (Nat.div_two_lt_floor hq).le
  refine ⟨hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  calc
    _ = D * (2 * 2 * (d : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * d * (d : ℝ)^2 * q) := by gcongr
    _ = (2 * (d : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr
variable {p : ℕ} [Fact p.Prime] {S : Shape d s}
private lemma leaks_smul {ι V : Type} [Fintype ι] {P : Packet V p} {x y : ι → V}
    {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (h : Leaks P x y M ℓ) (c : ZMod p) :
    Leaks P x y (c • M) ℓ := by
  unfold Leaks
  have e : discrepancy (P.F ∘ x) (P.F ∘ y) (c • M) =
      c • discrepancy (P.F ∘ x) (P.F ∘ y) M :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [e]
  exact LowRank.smul h c
private lemma leakage (fit : Fits d a σ q D m ν)
    (P : Packet (Reduct d s p) p) (str : Supports S P a q) (large : m ≤ p)
    {g : G d (Polynomial (W p s (ZMod p)))} (curve : Horizontal S g D) (t : (W p s (ZMod p))) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : (W p s (ZMod p)))) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) (matrix (W.base t))
      (10 * (d : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.curve σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g D curve 0
  let evalAt (z : ℤ) := Unitriangular.map (evalRingHom (z : (W p s (ZMod p)))) g
  let L : Line (ZMod p) P.V P.B ν (D * (4 * d^2 * q)) (4 * (d : ℝ)^3 * σ / a) :=
    { F := P.F ∘ evalAt
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := B ∘ evalAt
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, evalAt, Int.cast_zero, map_zero] using we b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, evalAt, map_intCast] using ws b (z : (W p s (ZMod p))) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun j k e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (j.isLt.trans_le large) (k.isLt.trans_le large) e)
  obtain ⟨u, he⟩ := cast_surjective p s t
  change (u : (W p s (ZMod p))) = t at he
  subst t
  rw [map_intCast]
  suffices h : Leaks P (fun j : Slot m ν => evalAt j.1.val)
      (fun j => evalAt (u + j.1.val)) (matrix (u : ZMod p))
      (10 * (d : ℝ)^3 * σ / a) by
    simpa only [evalAt, Int.cast_natCast, Int.cast_add] using h
  refine (L.rank_bound m u hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) = m * ν by simp [OAI.NumberTheory.ABC.Transport.Hermite.Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}
private lemma trip (fit : Fits d a σ q D m ν)
    (P : Families d s) (str : P.Strong S a q)
    {g : G d (Polynomial R)} (curve : Horizontal S g D)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    Trip K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
      (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  refine ⟨cleared x y, Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (_root_.map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)
public theorem interpolationBound : InterpolationBound := by
  intro d s _ S a σ hd ha ha' hσ hσ'
  filter_upwards [parameters_fit hd ha ha' hσ hσ'] with q hq
  rintro P str K _ _ R _ _ D g curve t H hH ⟨x, y, hy, he, hxy⟩
  refine ⟨trip (hq D) P str curve t hH x y hy he hxy, ?_⟩
  have back := trip (hq D) P str (curve.translate t) (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by
      simpa [← v.norm_embedding_eq] using hxy v)
  simpa only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left] using back
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
public theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end


theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.shiftBound
