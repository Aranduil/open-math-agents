import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R4

-- Credit: @kent234535
/-!
Erdős Problem 977 (factorial variant, P(n! + 1) / n → ∞) via the abc conjecture.
Adapted under Apache License 2.0 from:
- OpenAI, openai/math (https://github.com/openai/math, commits 2c4c41bc and 25d68c07, Apache-2.0)
- @jsbls (`proofs/FermatCatalanConjecture.fermat_catalan.lean`, Apache-2.0)
- `reductions/ABC.abc.variants.lt_constant_mul.R3*.lean` (Apache-2.0)
See LICENSE for Apache License 2.0.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
 theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
public def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]
theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
public def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
public def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]
@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
public def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem MvPolynomial.translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem MvPolynomial.translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun d => coeff d p ∈ s) d h, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end


-- === MOD: OAI.LinearAlgebra.Determinant.Jacobi ===
section
namespace OAI.LinearAlgebra.Determinant
variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)
private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, if_pos rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, if_neg (by rintro rfl; contradiction)]
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all
end OAI.LinearAlgebra.Determinant
end


noncomputable section



namespace FermatCatalanBlocks
abbrev Monomials (σ:Type*) (n:ℕ) := {k:σ →₀ ℕ // k.degree ≤ n}
instance monomialsFintype (n:ℕ) [Finite σ] : Fintype (Monomials σ n) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).fintype
instance monomialsNonempty (n:ℕ) : Nonempty (Monomials σ n) := ⟨⟨0,by simp⟩⟩
end FermatCatalanBlocks




namespace OAI.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ:Type*}

lemma exists_slice (s:Finset σ) (f v:σ → ℝ) (hv : ∀ x ∈ s,0 ≤ v x)
    (hs:0 < ∑ x ∈ s,v x*f x) :
    ∃ a ∈ s,0 < ∑ x ∈ s with v a ≤ v x,f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b,hb,hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h:0 < ∑ x ∈ s,f x
  · exact ⟨b,hb,by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts:t ⊂ s :=
    ⟨filter_subset ..,fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos:0 < ∑ x ∈ t,(v x - v b)*f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul,sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb:v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx,hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a,ha,ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli:s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter,t]; grind
  exact ⟨a,hts.1 ha,by rwa [hsli]⟩

def mass (energy:σ → ℝ) (R:ℝ) (x:σ →₀ ℕ) := Real.exp (-(weight energy x/R))

def μ (R e:ℝ) := (Real.exp (e/R) - 1)⁻¹

def center (t:Finset σ) (energy w:σ → ℝ) (R:ℝ) :=
  ∑ i ∈ t,μ R (energy i)*w i

def varianceProxy (t:Finset σ) (energy w:σ → ℝ) (R:ℝ) :=
  ∑ i ∈ t,μ R (energy i)*(μ R (energy i)+1)*w i^2

variable {energy w:σ → ℝ} {R:ℝ}

lemma sublevel {box:Finset (σ →₀ ℕ)} {f:(σ →₀ ℕ) → ℝ} (hR:0 < R)
    (h:0 < ∑ x ∈ box,mass energy R x*f x) :
    ∃ L,0 < ∑ x ∈ box with weight energy x ≤ L,f x := by
  obtain ⟨a, -,ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a,by simpa only [mass,Real.exp_le_exp,neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩

lemma μ_pos {e:ℝ} (hR:0 < R) (he:0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR

lemma one_add {e:ℝ} (hR:0 < R) (he:0 < e) :
    μ R e+1 = μ R e*Real.exp (e/R) := by
  have h:0 < Real.exp (e/R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'

lemma μ_le {e:ℝ} (hR:0 < R) (he:0 < e) : μ R e ≤ R/e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))

lemma le_μ {e:ℝ} (hR:0 < R) (he:0 < e) : R/e ≤ μ R e+1 := by
  have hpos := μ_pos hR he
  rw [← inv_div,inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr:(μ R e+1)*Real.exp (-(e/R)) = μ R e := by
    rw [one_add hR he,mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  linear_combination (μ R e+1)*Real.add_one_le_exp (-(e/R))+hr

lemma μ_var_le {e:ℝ} (hR:0 < R) (he:0 < e) :
    μ R e*(μ R e+1) ≤ 3*(R/e)^2 := by
  have he' := div_pos he hR
  have h:μ R e ≤ ((e/R)^2/2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le+he'.le
  rw [inv_div,div_eq_mul_inv, ← inv_pow,inv_div] at h
  linear_combination h+pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2

lemma mass_step {i:σ} (x:σ →₀ ℕ) (hR:0 < R) (he:0 < energy i) :
    mass energy R (x+single i 1)*(μ R (energy i)+1)
      = mass energy R x*μ R (energy i) := by
  rw [one_add hR he,mul_left_comm,mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add,Finsupp.weight_single,add_div]
variable [DecidableEq σ] {N:σ →₀ ℕ}

lemma flux (i:σ) (g:(σ →₀ ℕ) → ℝ)
    (h0 : ∀ x,x i = 0 → g x = 0) (h1 : ∀ x,N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N,g x ≤ ∑ x ∈ Iic N,g (x+single i 1) := by
  calc ∑ x ∈ Iic N,g x
    _ = ∑ x ∈ Iic N with x i ≠ 0,g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx,h⟩))).symm
    _ = ∑ x ∈ Iic N with x+single i 1 ≤ N,g (x+single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x+single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx,hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2,by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx,fun j => ?_⟩
      by_cases h:i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j

lemma stein_at {i:σ} (hR:0 < R) (he:0 < energy i)
    (f:(σ →₀ ℕ) → ℝ) {d:ℝ} (hd:0 ≤ d)
    (hadd : ∀ x,f (x+single i 1) = f x+d)
    (htop : ∀ x:σ →₀ ℕ,N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N,mass energy R x *
      (((x i:ℝ) - μ R (energy i))*f x - d*μ R (energy i)*(μ R (energy i)+1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm:0 < m := μ_pos hR he
  let g (x:σ →₀ ℕ) := (mass energy R x*(m+1))*x i*(f x+d*m)
  have hg : ∑ x ∈ Iic N,(g x - g (x+single i 1)) ≤ 0 := by
    rw [sum_sub_distrib,sub_nonpos]
    refine flux i g (fun x hx => by simp [g,hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g,m]
  rw [hadd,mass_step x hR he,Finsupp.add_apply,Finsupp.single_eq_same,
    Nat.cast_add,Nat.cast_one]
  ring
variable {t:Finset σ}
variable (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i)
lemma stein (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) (f:(σ →₀ ℕ) → ℝ) {d:ℝ} (hd:0 ≤ d)
    (hadd : ∀ i x,f (x+single i 1) = f x+d*w i)
    (htop : ∀ i ∈ t,0 < w i → ∀ x:σ →₀ ℕ,N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N,mass energy R x *
      ((weight w x - center t energy w R)*f x - d*varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i:ℝ) - μ R (energy i))*f x - d*w i*μ R (energy i)*(μ R (energy i)+1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t,w i*I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw:weight w x = ∑ i ∈ t,(x i:ℝ)*w i := by
      simp [Finsupp.weight_apply,Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib,sum_mul,mul_sum, ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))

lemma mean (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) :
    ∑ x ∈ Iic N,mass energy R x*(weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)

lemma variance (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) (hbox : ∀ i ∈ t,0 < w i → center t energy w R ≤ N i*w i) :
    ∑ x ∈ Iic N,mass energy R x *
      ((weight w x - center t energy w R)^2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi:i ∈ t) (hw':0 < w i) (x:σ →₀ ℕ) (hx:N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply,sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j:ℝ)*w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul,pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop

end OAI.ABC.Count.Tilt


namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R:Type*} [CommSemiring R]

def OnSupp (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support,P m

def Deg (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f

def Low (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f

def High (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f

def Homog (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f

def coeffL (m:σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
def keep (P:(σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g:((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)

end OAI.ABC.Witt

namespace OAI.ABC.Rational
variable {R:Type*} [Ring R]

def fromDir:Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1,0; 0,1], !![0,1; 1,0], !![1, -1; 0,1]]

lemma fromDir_rightInverse (ℓ:Fin 3) : ∃ d,fromDir (R := R) ℓ*d = 1 := by
  refine ⟨![!![1,0; 0,1], !![0,1; 1,0], !![1,1; 0,1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir,Matrix.one_fin_two]

def complementCoord:Fin 3 → Fin 3 := ![1,0,1]

def discrepancy (a:Fin 3 → R) (ℓ:Fin 3) : R :=
  if ℓ = 2 then (a 0+a 1) - a 2 else 0
variable {S T:Type*} [Ring S] [Ring T]

lemma fromDir_corrected (ℓ:Fin 3) (f:R →+* T) (g:S →+* T) (a:Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ)+g (discrepancy a ℓ),g (a (complementCoord ℓ))] =
      ![g (a 0),g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fromDir,complementCoord,discrepancy]

end OAI.ABC.Rational

section
open MvPolynomial

namespace OAI.ABC.Split

lemma factor_base {σ τ R:Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P:ℕ} (hP:0 < P)
    (w e:σ × τ → ℝ)
    (hw : ∀ i,0 ≤ w i) (hbase : ∀ i,w (i,0) = 1)
    (he : ∀ i,e (i,0) = 0) (hed : ∀ i j,j ≠ 0 → w (i,j) ≤ e (i,j))
    (m:σ × τ →₀ ℕ) (a:R) :
    ∃ (d:σ →₀ ℕ) (r:σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m+Fintype.card σ*(P:ℝ) ∧
      (P:ℝ)*d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i,0)^P) (monomial d (1:R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i,0)/P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i:σ) (j:τ) (hj:j ∈ Finset.univ.erase 0) : r (i,j) = m (i,j) :=
    if_neg (Finset.mem_erase.mp hj).1
  refine ⟨d,r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0:τ)),he,smul_zero,add_zero,hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i,0)) hP).le
  · rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type,Finsupp.degree_eq_sum,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i,j)))
        (Finset.mem_univ 0))
    rw [hbase,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.mul_div_le (m (i,0)) P
  · rw [aeval_monomial,map_one,one_mul,monomial_eq,monomial_eq,mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type,Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:τ)),mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r,d,Nat.mod_add_div]

end OAI.ABC.Split
end

namespace OAI.ABC.Vanishing
open MvPolynomial

namespace Shear
variable {σ R:Type*} [CommSemiring R] (b:σ) (r:σ → ℕ)

def move (m:σ →₀ ℕ) : σ →₀ ℕ :=
  m+Finsupp.single b (Finsupp.weight r m)

lemma move_injective:Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h

def send:MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b^r i*X i

@[simp] lemma send_X (i:σ) : send b r (X i:MvPolynomial σ R) = X b^r i*X i :=
  aeval_X _ _

lemma send_monomial (m:σ →₀ ℕ) (x:R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send,aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul,mul_comm _ (m.prod (fun i k => X i^k)),
    ← mul_assoc,algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum,X_pow_eq_monomial,monomial_mul,mul_one]
  rfl

lemma coeff_move_send (f:MvPolynomial σ R) (m:σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial,coeff_monomial,(move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add,MvPolynomial.coeff_add,MvPolynomial.coeff_add,hp,hq]

end Shear

end OAI.ABC.Vanishing

namespace OAI.ABC.Witt

structure W (p s:ℕ) (R:Type*) where
  slot:Fin s → R

namespace W
variable {p s:ℕ} {R S:Type*}

lemma ext {x y:W p s R} (h : ∀ j,x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)

def mathEquiv:W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot,fun x => mk fun j => x.coeff j,fun _ => rfl,fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]

def setup : { _c:CommRing (W p s R) //
    letI := _c
    (∀ x y:W p s R,mathEquiv (x+y) = mathEquiv x+mathEquiv y) ∧
    ∀ x y:W p s R,mathEquiv (x*y) = mathEquiv x*mathEquiv y } :=
  Classical.choice ⟨⟨mathEquiv.commRing,fun _ _ => rfl,fun _ _ => rfl⟩⟩

instance:CommRing (W p s R) := setup.val

def mathRingEquiv:W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2

def ofFull:WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)

@[simp] lemma slot_ofFull (x:WittVector p R) (j:Fin s) :
    (ofFull x).slot j = x.coeff j := rfl

lemma ofFull_surjective:Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)

def ofDesc (f:W p s R → S) (g:WittVector p R →+* S)
    (h : ∀ x,f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull,h,map_one]
  map_zero' := by rw [← map_zero ofFull,h,map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add,h,map_add,h,h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul,h,map_mul,h,h]

def map {F:Type*} [FunLike F R S] [RingHomClass F R S] (f:F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f:R →+* S)))
    (by intro x; apply W.ext; intro j; simp)

def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)

def teich:R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }

def trunc {t:ℕ} (h:t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)

def Starts (n:ℕ) (x:W p s R) : Prop :=
  ∀ j:Fin s,j.val < n → x.slot j = 0

@[simp] lemma slot_zero (j:Fin s) : (0:W p s R).slot j = 0 := by
  rw [← map_zero ofFull,slot_ofFull,WittVector.zero_coeff]

@[simp] lemma slot_map {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (f:F) (x:W p s R) (j:Fin s) :
    (map f x).slot j = f (x.slot j) := rfl

lemma base_apply [NeZero s] (x:W p s R) : base x = x.slot 0 := rfl

@[simp] lemma slot_teich (r:R) (j:Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp

@[simp] lemma slot_trunc {t:ℕ} (h:t ≤ s) (x:W p s R) (j:Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl

end W

end OAI.ABC.Witt

namespace OAI.ABC.Zero
open Polynomial fwdDiff
variable {A M R:Type*} [AddCommMonoid M] [CommRing R]

lemma iterate_diff_p (p:ℕ) [Fact p.Prime] [CharP R p] (h:M)
    (f:M → R) (x:M) :
    (fwdDiff h)^[p] f x = f (x+p • h) - f x := by
  have hp:p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f,Finset.sum_range_succ,Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim

lemma iterate_diff_coeff (F:A → M → R[X]) (h:M) (D:ℕ → A → A)
    (step : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+h) - F f x = ∑ j ∈ S,X^j*F (D j f) x)
    (x:M) (n:ℕ) (f:A) (m:ℕ) (hm:m ≤ n) :
    ((fwdDiff h)^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have:m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S,h0,h1,hS⟩ := step f
    have e:Δ_[h] (F f) = ∑ j ∈ S,(X^j:R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply,e,fwdDiff_iter_finsetSum,Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul,coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega),if_pos (by omega),Function.iterate_succ_apply]
      · rw [ih _ _ (by omega),if_neg (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have:j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega),if_neg (by omega)]
      · rfl

lemma iterate_infinitesimal (p:ℕ) [Fact p.Prime] [CharP R p]
    (F:A → M → R[X]) (h:M) (D E:ℕ → A → A)
    (step : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+h) - F f x = ∑ j ∈ S,X^j*F (D j f) x)
    (step' : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+p • h) - F f x = ∑ j ∈ S,(X^p)^j*F (E j f) x)
    (x:M) (f:A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S,h0,h1,hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [if_pos rfl,iterate_diff_p,hS,finsetSum_coeff] at aux
  rw [← aux,Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
  · intro j hj jne
    have:j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have:p < p*j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul,coeff_X_pow_mul',if_neg this.not_ge]

end OAI.ABC.Zero

namespace OAI.ABC.Zero
open MvPolynomial
variable {σ K:Type*} [Fintype σ] [Field K]

lemma root_of_pderiv (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f:(MvPolynomial σ K)) (h : ∀ i:σ,pderiv i f = 0) :
    ∃ g:(MvPolynomial σ K),g^p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i:σ) : p ∣ m i := by
    by_cases rz:m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (MvPolynomial.coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val:(m - Finsupp.single i 1:σ →₀ ℕ) i+1 = m i := by
      rw [Finsupp.tsub_apply,Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he:p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c,hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c^p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c,by rw [frobenius_def,monomial_pow,he,hc]⟩

lemma root_of_frame [DecidableEq σ]
    (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D:σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j,constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f:(MvPolynomial σ K)) (h : ∀ i:σ,D i f = 0) :
    ∃ g:(MvPolynomial σ K),g^p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn:M.det ≠ 0 := by
    have e:constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero,RingHom.map_det,e,Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j,M.adjugate i j • D j
  have hap (g:(MvPolynomial σ K)) : L g = ∑ j,M.adjugate i j*D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs,Finset.sum_insert hjs,
        Derivation.add_apply,Derivation.smul_apply,ih,smul_eq_mul]
  have he:L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate*M) i j = _
    rw [M.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,Derivation.smul_apply,
      pderiv_X,Pi.single_apply]
    simp [eq_comm]
  have hz:L f = 0 := by simp [hap,h]
  rw [he,Derivation.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end OAI.ABC.Zero

namespace OAI.ABC.Zero
open Matrix
variable {R S:Type*} [CommRing R] [CommRing S] [Algebra R S]

lemma wronskian_kernel [IsDomain S] (D:Derivation R S S) {n:ℕ}
    (v:ℕ → Fin n → S) (hv : ∀ i j,D (v i j) = v (i+1) j)
    (hzero:(Matrix.of (fun i:Fin n => v i.val)).det = 0) :
    ∃ x:Fin n → S,x ≠ 0 ∧ ∀ i:ℕ,v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i:Fin n => v i.val)
  obtain ⟨y,hy,hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff,Finset.Nonempty] using hy)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk hmax
  let ann (x:Fin n → S) := ∀ i:ℕ,i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x:Fin n → S) (h : ∀ i:ℕ,i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t:y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec,hyM,zero_dotProduct]
    change ∑ i:Fin n,y i*(v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz:y i = 0
      · rw [hz,zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)),mul_zero]
    · simp
  have leib (i:ℕ) (x:Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x)+v (i+1) ⬝ᵥ x := by
    simp only [dotProduct,map_sum,D.leibniz,smul_eq_mul,hv,Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x:Fin n → S) (h:ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le,map_zero,h (i+1) hi,add_zero,eq_comm] at e
  have all (i:ℕ) (x:Fin n → S) (h:ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h,map_zero,ih _ (stable x h),zero_add,eq_comm] at e
  obtain ⟨x,hx,hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x,hx,fun i => all i x (fun j hj => congrFun hxM ⟨j,lt_of_le_of_lt hj k.isLt⟩)⟩

lemma killed_det {ι:Type*} [Fintype ι] [DecidableEq ι]
    (D:Derivation R S S) (M:Matrix ι ι S) (h : ∀ i j,D (M i j) = 0) :
    D M.det = 0 := by
  have:M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi,this,mul_zero,trace_zero]

lemma wronskian_kill [IsDomain S] (D Q:Derivation R S S) (p:ℕ)
    (hD:D^[p] = (Q:S → S)) (f:S) (d:ℕ)
    (hd:Q^[d] f ≠ 0) (hkill : ∀ j:ℕ,d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j:Fin (d+1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i:ℕ) (j:Fin (d+1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i:Fin (d+1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x,hx,hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p*(d - i.val))
      simp only [dotProduct,v,Function.iterate_mul,hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val+i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt,mul_zero]
        · rw [hkill _ (by omega),zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j,(M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val+1] f) := by
      rw [Function.iterate_succ_apply']
      have:Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec,cramer_apply]
    by_cases h:j.val < d
    · let k:Fin (d+1) := ⟨j.val+1,by omega⟩
      have ne:j ≠ k := by simp [k,Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self,step,updateCol_apply,if_neg ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self,step,hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _

end OAI.ABC.Zero

section
variable {σ:Type*}


namespace OAI.Transcendence.PolyAction

abbrev Mon := FermatCatalanBlocks.Monomials

lemma Mon.val_injective {σ:Type*} {d:ℕ} :
    Function.Injective (fun x:Mon σ d => x.val) := Subtype.val_injective

end OAI.Transcendence.PolyAction

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R:Type*} [CommSemiring R]

lemma Deg.divMonomial {w:σ → ℝ} {d:ℝ} {f:MvPolynomial σ R} (hf:Deg w d f)
    (m:σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial,Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le,add_comm, ← map_add]
  exact hf _ hn
variable {ι:Type*} [Fintype ι]

def divAxes (f:MvPolynomial σ R) (v:ι → σ) (b:ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i,Finsupp.single (v i) (b i))

lemma Deg.divAxes {w:σ → ℝ} {d:ℝ} {f:MvPolynomial σ R} (hf:Deg w d f)
    (v:ι → σ) (b:ι → ℕ) :
    Deg w (d - ∑ i,b i*w (v i)) (divAxes f v b) := by
  simpa only [Witt.divAxes,map_sum,Finsupp.weight_single,nsmul_eq_mul] using
    hf.divMonomial (∑ i,Finsupp.single (v i) (b i))

lemma prod_mul_divAxes {f:MvPolynomial σ R} {v:ι → σ} {b:ι → ℕ}
    (hv:Function.Injective v) (hb : ∀ m ∈ f.support, ∀ i,b i ≤ m (v i)) :
    (∏ i,X (v i)^b i)*divAxes f v b = f := by
  classical
  let e:σ →₀ ℕ := ∑ i,Finsupp.single (v i) (b i)
  have he (m:σ →₀ ℕ) (hm:m ∈ f.support) : e ≤ m := by
    intro j
    simp only [e,Finsupp.finsetSum_apply,Finsupp.single_apply]
    by_cases h : ∃ i,v i = j
    · obtain ⟨i,rfl⟩ := h
      simpa [hv.eq_iff] using hb _ hm i
    · simp [not_exists.mp h]
  have hz:modMonomial f e = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases h:e ≤ m
    · exact coeff_modMonomial_of_le f h
    · rw [coeff_modMonomial_of_not_le f h]
      exact not_not.mp (mt mem_support_iff.mpr (mt (he m) h))
  simpa only [hz,add_zero,e,monomial_sum_one,divAxes,X_pow_eq_monomial] using
    divMonomial_add_modMonomial f e

end OAI.ABC.Witt

namespace OAI.ABC.Witt

section
open Finsupp
variable {σ τ M:Type*}

section
variable [AddCommMonoid M]

lemma weight_mapDomain (v:τ → M) (φ:σ → τ) (m:σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply,sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]

lemma weight_zero (m:σ →₀ ℕ) : weight (0:σ → M) m = 0 := by
  simp [weight_apply]

lemma weight_add (w v:σ → M) (m:σ →₀ ℕ) :
    weight (w+v) m = weight w m+weight v m := by
  simp only [weight_apply,Pi.add_apply,smul_add,sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v:σ → M}

lemma weight_nonneg (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _

lemma weight_mono (h : ∀ i,w i ≤ v i) (m:σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _

lemma weight_monotone (hw : ∀ i,0 ≤ w i) :
    Monotone (fun m:σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k,rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)

lemma nsmul_le_weight (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) (i:σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)

end

lemma weight_neg [AddCommGroup M] (w:σ → M) (m:σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply,Pi.neg_apply,smul_neg,sum_neg]

lemma weight_sub [AddCommGroup M] (w v:σ → M) (m:σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg,weight_add,weight_neg,sub_eq_add_neg]

lemma weight_natCast [Semiring M] (w:σ → ℕ) (m:σ →₀ ℕ) :
    weight (fun i => (w i:M)) m = (weight w m:M) := by
  simp [weight_apply,sum,nsmul_eq_mul]

lemma weight_smul [Semiring M] (c:M) (w:σ → M) (m:σ →₀ ℕ) :
    weight (c • w) m = c*weight w m := by
  simp only [weight_apply,sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_smul_comm]

lemma weight_one [Semiring M] (m:σ →₀ ℕ) :
    weight (1:σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply,sum,degree_apply]

end
open MvPolynomial
variable {σ R S K ι:Type*}

lemma finite_weight_le [Finite σ] {w:σ → ℝ} (hw : ∀ i,0 < w i) (d:ℝ) :
    Finite {m:σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m:σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i:σ) : Fin (⌊d/w i⌋₊ + 1) :=
    ⟨m.val i,Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q:(σ →₀ ℕ) → Prop} {f g:MvPolynomial σ R}

lemma coeff_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) (m:σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  change Finsupp.filter P (AddMonoidAlgebra.coeff f) m = _
  by_cases hm:P m <;> simp [hm,MvPolynomial.coeff]

@[simp] lemma mem_support_keep {m:σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff,coeff_keep,and_comm]

lemma onSupp_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2

lemma onSupp_sub_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub,coeff_keep,if_pos hm,sub_self])

@[simp] lemma OnSupp.zero:OnSupp P (0:MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem

lemma OnSupp.add (hf:OnSupp P f) (hg:OnSupp P g) : OnSupp P (f+g) :=
  (restrictSupport R {m | P m}).add_mem hf hg

lemma OnSupp.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s,p i) :=
  (restrictSupport R {m | P m}).sum_mem h

lemma OnSupp.neg {f:MvPolynomial σ K} (hf:OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf

lemma OnSupp.sub {f g:MvPolynomial σ K} (hf:OnSupp P f) (hg:OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg

lemma OnSupp.smul {M:Type*} [SMulZeroClass M R] (hf:OnSupp P f) (r:M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)

lemma OnSupp.C_mul (hf:OnSupp P f) (r:R) : OnSupp P (C r*f) :=
  by rw [C_mul']; exact hf.smul r

lemma OnSupp.map (hf:OnSupp P f) (φ:R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)

lemma OnSupp.keep (hf:OnSupp P f) (Q:(σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1

lemma OnSupp.monomial {m:σ →₀ ℕ} {r:R} (h:P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h

lemma OnSupp.mul {U:(σ →₀ ℕ) → Prop} (hf:OnSupp P f) (hg:OnSupp Q g)
    (h : ∀ m n,P m → Q n → U (m+n)) :
    OnSupp U (f*g) := by
  classical
  intro i hi
  obtain ⟨m,hm,n,hn,rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)

lemma OnSupp.coeff_eq_zero {m:σ →₀ ℕ} (hf:OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))

end OAI.ABC.Witt

namespace OAI.ABC.Witt.W
variable {p s:ℕ} {R:Type*} [CommRing R]

def single (i:ℕ) (r:R) : W p s R :=
  mk fun j => if j.val = i then r else 0

@[simp] lemma slot_single (i:ℕ) (r:R) (j:Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
section
variable [Fact p.Prime]

section
open WittVector MvPolynomial

private lemma teich_pow_isPoly (k:ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp

private lemma frob_teich (r:R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply,ghostComponent_frobenius,ghostComponent_teichmuller,
      pow_one,pow_succ' p n,pow_mul]) R (teichmuller p r)
  simpa using this

private lemma iterate_frob_teich (r:R) (n:ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,frob_teich,pow_succ,pow_mul]

private lemma single_eq_full (i:ℕ) (r:R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single,slot_ofFull]
  generalize j.val = n
  by_cases h:n < i
  · rw [if_neg (ne_of_lt h),iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega),teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]

end

private lemma ofFull_full (x:W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro j; rw [slot_ofFull,TruncatedWittVector.coeff_out]; rfl

lemma slot_add_of_disjoint (x y:W p s R)
    (h : ∀ j,x.slot j = 0 ∨ y.slot j = 0) (i:Fin s) :
    (x+y).slot i = x.slot i+y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl

private lemma slot_sum_single (t:Finset (Fin s)) (f:Fin s → R) (i:Fin s) :
    (∑ j ∈ t,single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,slot_add_of_disjoint]
    · by_cases h:i = j
      · subst i; simp [ih,hj]
      · simp [ih,h,(mt Fin.ext h)]
    intro k
    rw [slot_single,ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl

lemma sum_single (x:W p s R) :
    (∑ j:Fin s,single j.val (x.slot j)) = x := by
  apply W.ext; intro j; simp [slot_sum_single]

lemma teich_mul_single (r:R) (i:ℕ) (t:R) :
    teich (p := p) (s := s) r*single i t = single i (r^(p^i)*t) := by
  change ofFull (WittVector.teichmuller p r)*_ = _
  rw [mul_comm,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left,iterate_frob_teich, ← map_mul,
    mul_comm t]

lemma slot_teich_mul (r:R) (x:W p s R) (j:Fin s) :
    (teich r*x).slot j = r^(p^j.val)*x.slot j := by
  conv_lhs => rw [← sum_single x,Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single,if_pos (Finset.mem_univ _)]

lemma single_mul_single [CharP R p] (i j:ℕ) (r t:R) :
    single (p := p) (s := s) i r*single j t =
      single (i+j) (r^(p^j)*t^(p^i)) := by
  rw [single_eq_full,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul,iterate_frob_teich,iterate_frob_teich, ← map_mul]
variable {m n:ℕ} {x y:W p s R}

def ideal (n:ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))

lemma mem_ideal:x ∈ ideal n ↔ Starts n x := by
  rw [ideal,RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val,lt_min hj j.isLt⟩) h
    rw [slot_trunc,slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc,slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))

lemma starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have:j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
end
section
variable {m n:ℕ} {x y:W p s R}
lemma starts_zero:Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)

end
section
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma mono (hx:Starts n x) (h:m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

end Starts
end
section
variable [Fact p.Prime]
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma eq_zero (hx:Starts n x) (h:s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)

lemma add (hx:Starts n x) (hy:Starts n y) : Starts n (x+y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

open WittVector in
private lemma iff_v:Starts n x ↔
    ∃ z,x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; rintro ⟨j,hj⟩
    rw [slot_ofFull]
    by_cases hj':j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk,iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull,iterate_verschiebung_coeff_eq_zero _ hi]

lemma mul [CharP R p] (hx:Starts m x) (hy:Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul,WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩

lemma pow [CharP R p] (hx:Starts m x) (k:ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hx
open WittVector in
private lemma slot_add (i:Fin s) (hx:Starts i.val x) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z:WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add,slot_ofFull,slot_ofFull,slot_ofFull,h,h,h,
    add_coeff_zero]

end Starts

lemma slot_add_of_starts (x:W p s R) (i:Fin s) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  let a:W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b:W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb:Starts i.val b := by intro j hj; simp [b,hj]
  have he {c:W p s R} (hc:Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h:j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx:a+b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h:j.val < i.val <;> simp [a,b,h]
  rw [← hx,add_assoc,he (hb.add hy),he hb,hb.slot_add i hy,add_assoc]

section
variable [CharP R p]

lemma pow_s_eq_zero [NeZero s] (h:base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

end
@[simp] lemma base_teich [NeZero s] (r:R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]

section
variable [CharP R p]
lemma isUnit_iff [NeZero s] (x:W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base,fun h => ?_⟩
  have ht:IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn:IsNilpotent (x - teich (base x)) :=
    ⟨s,pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)

lemma slot_p_mul (x:W p s R) (i:Fin s) :
    ((p:W p s R)*x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1,by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i

lemma p_dvd_iff [NeZero s] [PerfectRing R p] (x:W p s R) :
    (p:W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply,slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h:i.val+1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; rintro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]

end

end
end OAI.ABC.Witt.W

namespace OAI.ABC.Witt
open MvPolynomial

abbrev WP (σ:Type*) (s:ℕ) (R:Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s:ℕ} {σ τ R A:Type*} [CommRing R] [CommRing A]

def wt (p:ℕ) (i:σ × Fin s) : ℝ := (p:ℝ)^i.2.val

def scaledWt (p:ℕ) (v:σ → ℝ) (i:σ × Fin s) : ℝ :=
  v i.1*wt p i

def energy (p:ℕ) (i:σ × Fin s) : ℝ :=
  (i.2.val:ℝ)*wt p i

def waeval [Algebra R A] (x:σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2

def wx (i:σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i,j)

def WDeg (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Deg w (d*(p:ℝ)^j.val) (x.slot j)

def WLow (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Low w (d*(p:ℝ)^j.val) (x.slot j)

def WHomog (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Homog w (d*(p:ℝ)^j.val) (x.slot j)

def WEnergy (w:τ → ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Deg w (j.val*(p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]

def shift (z:σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i)+wx i

def Jet (z:σ → W p s R) (d:ℝ) (f g:WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
def coadd:WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i)+W.map (rename Sum.inl) (wx i)
variable (p) in
def invDeriv (m:σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

def expandW:MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx

end OAI.ABC.Witt

namespace OAI.ABC.Residual
open MvPolynomial
variable {R σ ι:Type*} [CommSemiring R]

lemma dvd_coeff_pow (g:MvPolynomial σ R) (b:ℕ) (k:σ →₀ ℕ) :
    constantCoeff g^(b - k.degree) ∣ (g^b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain rfl:i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i*AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj:j = 0
    · subst j
      rw [map_zero]
      change _ ∣ (g^b).coeff i*g.coeff 0
      rw [← MvPolynomial.constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj':j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)

lemma dvd_coeff_prod_pow_mul (s:Finset ι) (g:ι → MvPolynomial σ R)
    (b:ι → ℕ) (r:MvPolynomial σ R) (k:σ →₀ ℕ) {n:ℕ} (hk:k.degree ≤ n) :
    (∏ i ∈ s,constantCoeff (g i)^(b i - n)) ∣ ((∏ i ∈ s,g i^b i)*r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,mul_assoc,coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain rfl:i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))

lemma dvd_hasse_prod_pow_mul (s:Finset ι) (g:ι → MvPolynomial σ R)
    (b:ι → ℕ) (r:MvPolynomial σ R) (k:σ →₀ ℕ) {n:ℕ} (hk:k.degree ≤ n) :
    (∏ i ∈ s,g i^(b i - n)) ∣ hasse k ((∏ i ∈ s,g i^b i)*r) := by
  simp only [← coeff_hasseSeries,map_mul,map_prod,map_pow]
  simpa only [constantCoeff_eq,coeff_hasseSeries,hasse_zero,LinearMap.id_coe,id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk

end OAI.ABC.Residual

section
variable {σ τ:Type*}

end

namespace OAI.Transcendence.PolyAction
variable {σ:Type*} {d:ℕ}
variable {R S:Type*}
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]

def coeffVec (d:ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp
  map_smul' a p := by funext m; simp

lemma coeffVec_apply (m:Mon σ d) (p:MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q:MvPolynomial σ R} (hp:p.totalDegree ≤ d) (hq:q.totalDegree ≤ d)
    (h:coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm:m.degree ≤ d
  · exact congrFun h ⟨m,hm⟩
  · have H (r:MvPolynomial σ R) (hr:r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
variable [Finite σ]

def fromCoeffs:(Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m,monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

lemma fromCoeffs_apply (c:Mon σ d → R) :
    fromCoeffs c = ∑ m,monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c:Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.property

@[simp] lemma coeffVec_fromCoeffs (c:Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply,fromCoeffs_apply,coeff_sum_apply,Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
end OAI.Transcendence.PolyAction

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w v:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}

@[simp] lemma Deg.zero:Deg w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Deg.add (hf:Deg w d f) (hg:Deg w d g) : Deg w d (f+g) :=
  OnSupp.add hf hg

lemma Deg.neg {f:MvPolynomial σ K} (hf:Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf

lemma Deg.sub {f g:MvPolynomial σ K} (hf:Deg w d f) (hg:Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg

lemma Deg.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Deg w d (p i)) :
    Deg w d (∑ i ∈ s,p i) := OnSupp.sum h

lemma Deg.smul {M:Type*} [SMulZeroClass M R] (hf:Deg w d f) (c:M) :
    Deg w d (c • f) := OnSupp.smul hf c

lemma Deg.C_mul (hf:Deg w d f) (r:R) : Deg w d (C r*f) := OnSupp.C_mul hf r

lemma Deg.map (hf:Deg w d f) (φ:R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ

lemma Deg.keep (hf:Deg w d f) (P:(σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P

lemma Deg.monomial {r:R} (h:Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h

lemma Deg.C {r:R} (h:0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)

lemma Deg.one (h:0 ≤ d) : Deg w d (1:MvPolynomial σ R) := Deg.C h

lemma Deg.X {i:σ} (h:w i ≤ d) : Deg w d (X i:MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)

lemma Deg.coeff_eq_zero (hf:Deg w d f) (h:d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

lemma Deg.mul (hf:Deg w d f) (hg:Deg w e g) : Deg w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

lemma Deg.add_weight (hf:Deg w d f) (hg:Deg v e f) : Deg (w+v) (d+e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)

lemma Deg.scaled (hf:Deg w d f) {c:ℝ} (hc:0 ≤ c) :
    Deg (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

lemma Deg.pow (hf:Deg w d f) (n:ℕ) : Deg w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf

lemma Deg.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Deg w (d i) (p i)) : Deg w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Deg.mono (hf:Deg w d f) (h:d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h

lemma Deg.mono_weight (hf:Deg w d f) (h : ∀ i,v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)

@[simp] lemma Low.zero:Low w d (0:MvPolynomial σ R) := OnSupp.zero

lemma Low.sub {f g:MvPolynomial σ K} (hf:Low w d f) (hg:Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg

lemma Low.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Low w d (p i)) :
    Low w d (∑ i ∈ s,p i) := OnSupp.sum h

lemma Low.smul {M:Type*} [SMulZeroClass M R] (hf:Low w d f) (c:M) :
    Low w d (c • f) := OnSupp.smul hf c

lemma Low.monomial {r:R} (h:d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h

lemma Low.C {r:R} (h:d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)

lemma Low.one (h:d ≤ 0) : Low w d (1:MvPolynomial σ R) := Low.C h

lemma Low.X {i:σ} (h:d ≤ w i) : Low w d (X i:MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)

lemma Low.coeff_eq_zero (hf:Low w d f) (h:Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)

lemma Low.constantCoeff_eq_zero (hf:Low w d f) (h:0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

lemma Low.mul (hf:Low w d f) (hg:Low w e g) : Low w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn

lemma Low.scaled (hf:Low w d f) {c:ℝ} (hc:0 ≤ c) :
    Low (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm

lemma Low.pow (hf:Low w d f) (n:ℕ) : Low w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf

lemma Low.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Low w (d i) (p i)) : Low w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Low.mono (hf:Low w d f) (h:e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)

@[simp] lemma High.zero:High w d (0:MvPolynomial σ R) := OnSupp.zero
lemma High.add (hf:High w d f) (hg:High w d g) : High w d (f+g) :=
  OnSupp.add hf hg

lemma High.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,High w d (p i)) :
    High w d (∑ i ∈ s,p i) := OnSupp.sum h

lemma High.monomial {r:R} (h:d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h

lemma High.coeff_eq_zero (hf:High w d f) (h:Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)

@[simp] lemma Homog.zero:Homog w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Homog.add (hf:Homog w d f) (hg:Homog w d g) : Homog w d (f+g) :=
  OnSupp.add hf hg

lemma Homog.smul {M:Type*} [SMulZeroClass M R] (hf:Homog w d f) (c:M) :
    Homog w d (c • f) := OnSupp.smul hf c

lemma Homog.monomial {r:R} (h:Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h

lemma Homog.C {r:R} (h:0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)

lemma Homog.one (h:0 = d) : Homog w d (1:MvPolynomial σ R) := Homog.C h

lemma Homog.X {i:σ} (h:w i = d) : Homog w d (X i:MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)

lemma Homog.coeff_eq_zero (hf:Homog w d f) (h:Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h

lemma Homog.constantCoeff_eq_zero (hf:Homog w d f) (h:0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)

lemma Homog.mul (hf:Homog w d f) (hg:Homog w e g) : Homog w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn

lemma Homog.scaled (hf:Homog w d f) (c:ℝ) :
    Homog (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]

lemma Homog.pow (hf:Homog w d f) (n:ℕ) : Homog w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf

lemma Homog.deg (hf:Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le

lemma Homog.low (hf:Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge

lemma Homog.of (hg:Deg w d f) (hl:Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)

lemma Low.high (hf:Low w d f) (h:e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)

lemma High.eq_zero (hf:High w d f) (hd:Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)

lemma Low.any (hw : ∀ i,0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m

lemma High.mul_low (hf:High w d f) (hg:Low w e g) : High w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn

lemma High.mul_right (hf:High w d f) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)

lemma High.mul_left (hg:High w d g) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [mul_comm]
  exact hg.mul_right hw

lemma Low.mul_right (hf:Low w d f) (hw : ∀ i,0 ≤ w i) : Low w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)

lemma Deg.sub_weight (hf:Deg w d f) (hg:Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)

lemma deg_one_nat_iff (n:ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg,OnSupp,weight_one,Nat.cast_le,totalDegree,Finset.sup_le_iff]
  rfl

lemma Deg.total (f:MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl

end OAI.ABC.Witt

namespace OAI.ABC
open OAI.ABC.Witt MvPolynomial

def HasCert {σ I Alt Row Col K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z:I → σ → W p s K)
    (probe:I → Alt → Matrix Row Col K)
    (first:Alt) (target:I) (degree radius:ℝ) : Prop :=
  ∃ G:Matrix Col Row (WP σ s K),
    (∀ c r,Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c',Jet (z i) radius
      ((G*(probe i first).map (C (σ := σ × Fin s))) c c')
      ((G*(probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c',Jet (z target) radius
      ((G*(probe target first).map (C (σ := σ × Fin s))) c c')
      ((1:Matrix Col Col (WP σ s K)) c c'))

end OAI.ABC

namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {R:Type*} [CommRing R]

def xWt (p:ℕ) (i:Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0

def xBase [NeZero s] (i:Fin 2 × Fin s) : ℝ :=
  if i = (0,0) then 1 else 0
variable [Fact p.Prime]

def pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)

def powX (e:ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0^e,wx 1]

def Strong [NeZero s] (ε D:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D) f ∧ ∀ e:ℕ,0 < e →
    Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D) (powX p e f)

def AuxBound:Prop :=
  ∀ {p s T:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K] [CharP K p]
    {ι:Type} [Fintype ι] {ε D:ℝ},D = T*(p:ℝ)^(s-1) →
    12+8*(Fintype.card ι:ℝ) ≤ ε*Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c:ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f:WP (Fin 2) s K,f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i,Strong p ε D (pull (c i) f)

end OAI.ABC.Count

namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial
inductive Var (ι:Type*)
  | factor (i:ι)
  | inc
  | other
variable {s:ℕ} {ι R:Type*}

namespace Var

def assign (g:ι → R) (inc other:R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other

def base [NeZero s] (i:ι) : Var ι × Fin s := (.factor i,0)

end Var

def incWt (p:ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)
variable (p:ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]

def formal (e:ι → ℕ) (f:WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i,wx (.factor i)^e i)+wx .inc,wx .other] f

def kept (r:ℝ) (e:ι → ℕ) (f:WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)

def residual [NeZero s] (r:ℝ) (e b:ι → ℕ) (f:WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b

end OAI.ABC.Residual

namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial

abbrev Mixed (σ:Type*) (s:ℕ) (K:Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)
variable {p s:ℕ} {σ K:Type*} [CommRing K]

def ordinary:MvPolynomial σ K →+* Mixed σ s K := map C

def ordShift (x:σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  translate (C ∘ x)

def WittDeg (p:ℕ) (D:ℝ) (f:Mixed σ s K) : Prop :=
  ∀ m,Deg (wt p) D (f.coeff m)

def Rect [Fact p.Prime] (z:σ → W p s K) (d:ℝ) (J:ℕ)
    (f g:Mixed σ s K) : Prop :=
  ∀ m:σ →₀ ℕ,m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)

lemma coeff_ordinary (f:MvPolynomial σ K) (m:σ →₀ ℕ) :
    (ordinary f:Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..

lemma ordinary_monomial (m:σ →₀ ℕ) (a:K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..

lemma ordinary_translate (f:MvPolynomial σ K) (x:σ → K) :
    (ordinary (translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..

lemma totalDegree_ordinary (f:MvPolynomial σ K) :
    (ordinary f:Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

lemma ordShift_C (x:σ → K) (f:WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..

lemma ordShift_X (x:σ → K) (i:σ) :
    ordShift x (X i:Mixed σ s K) = C (C (x i))+X i :=
  translate_X ..

end OAI.ABC.Split

namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R A B:Type*}
variable [CommRing R] [CommRing A] [CommRing B]

@[simp] lemma slot_wx (i:σ) (j:Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i,j) := rfl

@[simp] lemma waeval_wx (f:WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f

section
variable [Algebra R A]

@[simp] lemma waeval_X (x:σ → W p s A) (i:σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..

@[simp] lemma waeval_C (x:σ → W p s A) (a:R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..

lemma waeval_monomial (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (a:R) :
    waeval x (monomial m a) =
      algebraMap R A a*m.prod fun i k => (x i.1).slot i.2^k :=
  aeval_monomial ..

lemma waeval_congr {x y:σ → W p s A} (h : ∀ i,x i = y i) (f:WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]

end
variable [Fact p.Prime]

@[simp] lemma waeval_zero [Algebra R A] (f:WP σ s R) :
    waeval (0:σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]

namespace W

@[simp] lemma base_map [NeZero s] {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:W p s R) :
    base (map f x) = f (base x) := rfl

@[simp] lemma map_teich {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map,slot_teich]; split
  · rfl
  · exact map_zero _

@[simp] lemma algHom_map_C [Algebra R A] (g:MvPolynomial τ R →ₐ[R] A)
    (x:W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _

end W

@[simp] lemma map_waeval_wx [Algebra R A] (x:σ → W p s A) (i:σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro j; simp

lemma algHom_waeval [Algebra R A] [Algebra R B] (g:A →ₐ[R] B)
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..

lemma ringHom_waeval [Algebra R A] {S:Type*} [CommRing S] [Algebra S B]
    (g:A →+* B) (g₀:R →+* S)
    (hg : ∀ r,g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval,aeval_eq_eval₂Hom,map_eval₂Hom,W.slot_map,eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]

lemma map_waeval (g:R →+* A) (x:σ → W p s (MvPolynomial τ R)) (f:WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
lemma algHom_eq_waeval [Algebra R A] (g:WP σ s R →ₐ[R] A) (f:WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval,waeval_wx]
@[simp] lemma shift_C (z:σ → W p s R) (a:R) :
    shift z (C a) = C a := waeval_C ..

lemma shift_X (z:σ → W p s R) (i:σ × Fin s) :
    shift z (X i) = (W.map C (z i.1)+wx i.1).slot i.2 := waeval_X ..

@[simp] lemma map_shift_wx (z:σ → W p s R) (i:σ) :
    W.map (shift z) (wx i) = W.map C (z i)+wx i := map_waeval_wx ..

@[simp] lemma shift_zero (f:WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]

lemma algHom_shift [Algebra R A] (g:WP σ s R →ₐ[R] A)
    (z:σ → W p s R) (f:WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+W.map g (wx i)) f := by
  simp [shift,algHom_waeval]

lemma waeval_shift [Algebra R A] (x:σ → W p s A)
    (z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+x i) f := by
  simp [algHom_shift]

lemma waeval_shift_self (x z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) = waeval (z+x) f :=
  waeval_shift x z f

lemma shift_shift (y z:σ → W p s R) (f:WP σ s R) :
    shift y (shift z f) = shift (z+y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx,Pi.add_apply,map_add,add_assoc,algebraMap_eq]

@[simp] lemma shift_neg_shift (z:σ → W p s R) (f:WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift,add_neg_cancel,shift_zero]

@[simp] lemma shift_shift_neg (z:σ → W p s R) (f:WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift,neg_add_cancel,shift_zero]

@[simp] lemma constantCoeff_shift (z:σ → W p s R) (f:WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f

@[simp] lemma expandW_C (a:W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..

@[simp] lemma expandW_X (i:σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..

lemma map_algHom_expandW [Algebra R A] (g:WP σ s R →ₐ[R] A)
    (f:MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW,map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]

lemma map_waeval_expandW [Algebra R A] (x:σ → W p s A)
    (f:MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]

lemma map_waeval_expandW_self (x:σ → W p s R) (f:MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl

@[simp] lemma base_wx [NeZero s] (i:σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i,0) := rfl

end OAI.ABC.Witt

namespace OAI.ABC.Zero
open OAI.ABC.Witt Filter

def jump (a:ℕ) := (a+1)*a

def rise (b a:ℕ) := 2*(b+1)*jump^[b] a

def Projection:Prop :=
  ∀ (s:ℕ) [NeZero s] (σ:Type) [Fintype σ] (A:ℕ),
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] {K:Type}
      [Field K] [CharP K p] [PerfectRing K p] (f:WP σ s K),
      f ≠ 0 → Deg (wt p) (A*(p:ℝ)^(s - 1)) f →
        ∃ g:MvPolynomial σ K,g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z:σ → W p s K,Low (wt p) ((p:ℝ)^(s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0

def BadBound:Prop :=
  ∀ (s:ℕ) [NeZero s] (A:ℕ),
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] {K:Type}
      [Field K] [CharP K p] [PerfectRing K p] (f:WP Unit s K),
      f ≠ 0 → Deg (wt p) (A*(p:ℝ)^(s - 1)) f →
        ∃ S:Finset K,S.card ≤ (8*A)^(2^s) ∧
          ∀ z:Unit → W p s K,Low (wt p) ((p:ℝ)^(s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S

end OAI.ABC.Zero

namespace OAI.ABC.Rational
open OAI.Transcendence.PolyAction MvPolynomial
variable {σ:Type} {E:ℕ}

def powIdx (x:Fin E) : ℕ := x.val+1

lemma powIdx_pos (x:Fin E) : 0 < powIdx x := Nat.succ_pos _

lemma powIdx_le (x:Fin E) : powIdx x ≤ E := x.isLt

structure Form (σ:Type) (E:ℕ) where
  g:Fin 3 → Fin E → MvPolynomial σ ℤ
  n:Fin 3 → Fin E → ℕ
  K:ℕ
  deg : ∀ ℓ x,(g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x,powIdx x*n ℓ x ≤ K

def quota (ε:ℝ) (T:ℕ) (x:Fin E) : ℕ :=
  ⌊T*(((powIdx x:ℝ) - 1)/2 - 2*ε*powIdx x)⌋₊

def quota' (ε:ℝ) (T J:ℕ) (x:Fin E) : ℕ :=
  quota ε T x - 2*J

namespace Form
variable (F:Form σ E) (ε:ℝ) (T J:ℕ)

def a (ℓ:Fin 3) : MvPolynomial σ ℤ :=
  ∏ x,F.g ℓ x^powIdx x

def k (ℓ:Fin 3) : ℕ :=
  ∑ x,powIdx x*F.n ℓ x

lemma k_le (ℓ:Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ

def mu (ε:ℝ) (ℓ:Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K:ℝ) - F.k 0)*(1/2 - ε)
  else F.K

def h (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : MvPolynomial σ ℤ :=
  ∏ x,F.g ℓ x^quota' ε T J x

def degH (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : ℕ :=
  ∑ x,quota' ε T J x*F.n ℓ x

def L (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : ℕ :=
  ⌈F.mu ε ℓ*T - F.degH ε T J ℓ⌉₊ + T

abbrev Row (ε:ℝ) (T J:ℕ) : Type := Σ ℓ:Fin 3,Mon σ (F.L ε T J ℓ)

def S (ε:ℝ) (T J:ℕ) (z:σ → ℤ) (ℓ:Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (MvPolynomial.translate z (F.h ε T J ℓ*monomial r.2.val 1)).coeff j.val
    else 0

lemma S_apply (z:σ → ℤ) (ℓ:Fin 3) (r:F.Row ε T J) (j:Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (MvPolynomial.translate z (F.h ε T J ℓ*monomial r.2.val 1)).coeff j.val
      else 0 := rfl

end Form

end OAI.ABC.Rational

section
variable {σ τ υ R S:Type*}

namespace OAI.ABC.Witt
open Finsupp in
lemma weight_sumElim {M:Type*} [AddCommMonoid M]
    (w:σ → M) (v:τ → M) (m:σ →₀ ℕ) (n:τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m+weight v n := by
  rw [weight_apply,sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m:σ →₀ ℕ) (n:τ →₀ ℕ) (f g:MvPolynomial (σ ⊕ τ) R)

lemma mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f

variable {m n f g}

lemma ext_coeffL (h : ∀ m,coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w:σ → ℝ} {v:τ → ℝ} {d:ℝ}

lemma Deg.coeffL (hf:Deg (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

lemma Low.coeffL (hf:Low (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

lemma Homog.coeffL (hf:Homog (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

lemma hom_coeffL_coeff {F G:Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ:F} {ψ:G}
    (hc : ∀ r,ψ (C r) = C (φ (C r)))
    (hl : ∀ i,ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i,ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ:MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this,coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | mul_X _ i ih =>
    rw [map_mul,map_mul,map_mul,ih]
    cases i with
    | inl => rw [hl,sumAlgEquiv_X_inl,map_X]
    | inr => rw [hr,sumAlgEquiv_X_inr,map_C]; rfl

lemma hom_coeffL {F G:Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ:F} {ψ:G}
    (hc : ∀ r,ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i,ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i,ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ:MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc,sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl,sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr,sumAlgEquiv_rename_inr]
variable [Algebra R S]

lemma algHom_coeffL (g:MvPolynomial τ R →ₐ[R] S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc:g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C,MvPolynomial.algebraMap_apply,hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl

lemma aeval_coeffL_coeff (x:τ → S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]

lemma aeval_coeffL (x:τ → MvPolynomial υ S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C,aeval_C,MvPolynomial.algebraMap_apply,MvPolynomial.algebraMap_apply,rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X,aeval_X]; rfl

end OAI.ABC.Witt
end

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}
variable {v:τ → ℝ}
variable {c:R →+* MvPolynomial τ S} {x:σ → MvPolynomial τ S} {j:σ → τ}

section
variable {F:Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ:F}

private lemma Deg.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Deg.prod fun i _ => (hx i).pow _

lemma Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support,Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)

lemma Deg.subst (hf:Deg w d f)
    (hc : ∀ r,Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))

private lemma Low.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Low.prod fun i _ => (hx i).pow _

lemma Low.subst_of_coeff
    (hc : ∀ m ∈ f.support,Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)

lemma Low.subst (hf:Low w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))

lemma High.subst_of_coeff
    (hc : ∀ m ∈ f.support,High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f,map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)

lemma High.subst (hf:High w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))

lemma Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support,Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))

lemma Homog.subst (hf:Homog w d f)
    (hc : ∀ r,Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm,sub_self]
  exact hc _

end

lemma Deg.aeval [Algebra R S] (hf:Deg w d f) (hx : ∀ i,Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]

lemma Deg.rename (hf:Deg w d f) (hj : ∀ i,v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)

lemma Low.aeval [Algebra R S] (hf:Low w d f) (hx : ∀ i,Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

lemma Low.rename (hf:Low w d f) (hj : ∀ i,w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)

lemma High.aeval [Algebra R S] (hf:High w d f) (hx : ∀ i,Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]

lemma Homog.aeval [Algebra R S] (hf:Homog w d f) (hx : ∀ i,Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]

end OAI.ABC.Witt

namespace OAI.ABC.Count
open OAI.ABC.Witt OAI.ABC.Count.Tilt Finset
open Finsupp (weight)

abbrev Slot (s:ℕ) := Fin 2 × Fin s

abbrev Exps (s:ℕ) := Slot s →₀ ℕ

def box (s D:ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s*D

def grid (p s D:ℕ) (L:ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L

lemma box_apply {s D:ℕ} (i:Slot s) :
    box s D i = if i.2.val = 0 then 0 else s*D := rfl

structure Budget (p s D:ℕ) (ε K L M:ℝ) : Prop where
  big:100 ≤ ε*D
  cutoff:L ≤ s*(D:ℝ)
  slack:(1/2 - ε/8)*D ≤ M
  half:M ≤ D/2
  gain:0 < ∑ x ∈ grid p s D L,
    (ε*D*(D - weight (wt p) x) - K*(16*(weight (xWt p) x - M)^2))

def slots (s:ℕ) := univ.filter fun i:Fin s => 0 < i.val

def both (s:ℕ) : Finset (Slot s) := univ ×ˢ slots s
variable {s p D:ℕ} {ε R K:ℝ}

lemma slot_pos {j:Fin s} (hj:j ∈ slots s) : 0 < (j.val:ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2

lemma mem_both {i:Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both,slots]

lemma support_box:(box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both,Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply,he])

lemma wt_one_le (hp:0 < p) (i:Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)

lemma wt_nonneg (i:Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity

lemma xWt_nonneg (i:Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl

lemma energy_pos (hp:0 < p) (i:Slot s) (hi:i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))

lemma weight_energy_le (x:Exps s) :
    weight (energy p) x ≤ s*weight (wt p) x := by
  simp only [Finsupp.weight_apply,Finsupp.sum,Finset.mul_sum,nsmul_eq_mul,energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)

def H (s:ℕ) := ∑ j ∈ slots s,(j.val:ℝ)⁻¹

lemma sum_slots (s:ℕ) (f:ℕ → ℝ) :
    ∑ j ∈ slots s,f j.val = ∑ j ∈ Ioo 0 s,f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j,(mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2,j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_Ioo.mp hj).1⟩
  all_goals intros; rfl

lemma log_le_H (hs:2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset:Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc,mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc,Nat.sub_add_cancel (by omega),hset] at h
  push_cast at h
  simpa only [H,sum_slots s (fun j => (j:ℝ)⁻¹)] using h

lemma squares_le (s:ℕ) : ∑ j ∈ slots s,((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)

lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s,μ R (j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val := by
  simp [center,both,sum_product,xWt,energy,wt]

lemma center_twice :
    center (both s) (energy p) (wt p) R = 2*center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center,both,sum_product,energy,wt,two_mul]

lemma center_upper (hp:0 < p) (hR:0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R*H s := by
  rw [center_X,H,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R/(j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div,div_mul_cancel₀ _ hw.ne',div_eq_mul_inv]

lemma center_lower (hp:0 < p) (hR:0 < R) :
    R*H s ≤ center (both s) (energy p) (xWt p) R+s*(p:ℝ)^(s-1) := by
  rw [center_X,H,mul_sum]
  have hcard:((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R/(j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val :=
      by rw [← div_div,div_mul_cancel₀ _ hw.ne',div_eq_mul_inv]
    _ ≤ (μ R (j.val*(p:ℝ)^j.val)+1)*(p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))

lemma variance_upper (hp:0 < p) (hR:0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6*R^2 := by
  rw [varianceProxy,both,sum_product,Fin.sum_univ_two]
  simp only [xWt,energy,wt,ite_true,Fin.isValue,one_ne_zero,ite_false,
    zero_pow (by decide:2 ≠ 0),mul_zero,sum_const_zero,add_zero]
  rw [show 6*R^2 = 3*R^2*2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3*(R/(j.val*(p:ℝ)^j.val))^2*((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div,div_mul_cancel₀ _ hw.ne']; ring

lemma of_temperature {M:ℝ} (hp:0 < p) (hs:2 ≤ s) (hR:0 < R) (_hε:0 < ε) (hK:0 ≤ K)
    (hbig:100 ≤ ε*D)
    (hM:M = center (both s) (energy p) (xWt p) R)
    (hlo:(1/2 - ε/8)*D ≤ M)
    (hhi:M ≤ D/2)
    (hmargin:K*(16*varianceProxy (both s) (energy p) (xWt p) R)
      < ε*D*(D - 2*M)) :
    ∃ L,Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K*(16*V) < _ at hmargin
  have hb (i:Slot s) (hi:i ∈ both s) (hp':0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i*xWt p i := by
    have hwi:1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM,box_apply,if_neg (mem_both.mp hi).ne',Nat.cast_mul]
    have hs':(1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _,_*(_ - V) ≤ _ at hv
  let g (x:Exps s) :=
    ε*D*(D - weight (wt p) x) - K*(16*(weight (xWt p) x - M)^2)
  have hg:0 < ∑ x ∈ Iic (box s D),mass (energy p) R x*g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0 ≤ ε*D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0 ≤ K*16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum,mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_,mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx:0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x*hmargin
  obtain ⟨L,hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s*(D:ℝ)),⟨hbig,min_le_right ..,hlo,hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L,g x ≤ ∑ x ∈ grid p s D _,g x
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    apply neg_nonneg.mpr
    have hdeg:D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1,le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    exact sub_nonpos.mpr <| le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
      (by positivity)

lemma exists_budget (hp:0 < p) (hs:2 ≤ s)
    (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K)
    (hscale:120*K ≤ (ε*Real.log s)^2)
    (hD:s^2*p^(s-1) ≤ D) :
    ∃ L M,Budget p s D ε K L M := by
  have hs':1 < (s:ℝ) := by exact_mod_cast hs
  have hp':1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have hK':0 < K := zero_lt_one.trans_le hK
  have hD':0 < (D:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround:1000*(s*(p:ℝ)^(s-1)) ≤ ε*D := by
    have hmin:1000 ≤ ε*s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2*h+ε^2*hl.le+sq_nonneg ε+hscale/2+60*hK+1000*hε'
    have hDr:(s:ℝ)^2*(p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s*(p:ℝ)^(s-1))*hmin+ε*hDr
  have hbig:100 ≤ ε*D :=
    (le_trans (by norm_num:(100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround
  have hH:0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10)*D/H s
  have hR:0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH:R*H s = (1/2 - ε/10)*D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu:M ≤ (1/2 - ε/10)*D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo:(1/2 - ε/8)*D ≤ M := by
    have hl:(1/2 - ε/10)*D ≤ M+s*(p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl+hround/1000+24*hεD.le/1000
  have hhi:M ≤ D/2 := by linear_combination hMu+hεD.le/10
  have hsmall:(ε*Real.log s)*R < ε*((D:ℝ)/2) := by
    calc
      _ ≤ ε*H s*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε*((1/2 - ε/10)*D) := by rw [mul_assoc,mul_comm _ R,hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD/10) hε
  have hmargin:K*(16*varianceProxy (both s) (energy p) (xWt p) R)
      < ε*D*(D - 2*M) := by
    calc
      _ ≤ K*(16*(6*R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide:2 ≠ 0)
        linear_combination
          4*R^2*hscale/5+4*hsquare/5+2*(ε*D)*hMu
  obtain ⟨L,h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L,M,h⟩

end OAI.ABC.Count

namespace OAI.ABC.Vanishing
open OAI.ABC.Witt OAI.ABC.Count MvPolynomial Filter

def StabilityLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {R σ:Type} [CommRing R] [CharP R p]
    {w:σ → ℝ},(∀ i,0 ≤ w i) →
    ∀ {e:ℕ},0 < e → e < p →
    ∀ {b:ℝ} {f:WP (Fin 2) s R},Low xBase b (powX p e f) →
    ∀ {G Z Δ Y:W p s (MvPolynomial σ R)},Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e*Z+Δ,Y] f)

section
variable {s:ℕ} [NeZero s] {R ι:Type*} [CommRing R]

def DirGood (p:ℕ) [Fact p.Prime] (ε D:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε)*D) f ∧ ∀ e:ℕ,0 < e → e < p →
    Low xBase ((((e:ℝ) - 1)/2 - (3/2)*ε*e)*D) (powX p e f)

def TargetGood {p:ℕ} [Fact p.Prime] (ε D:ℝ)
    (c:ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f:WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i,DirGood p ε D (pull (c i) f)

end

def zBad (s T₀:ℕ) : ℕ := (8*T₀)^(2^s)

def TargetLemma:Prop :=
  ∀ {s T₀:ℕ} [NeZero s] {ε:ℝ} {ι:Type} [Fintype ι],
    12+8*(Fintype.card ι:ℝ) ≤ ε*Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2*(s:ℝ) ≤ ε*T₀ →
    ∀ᶠ p:ℕ in atTop,
      ∀ [Fact p.Prime] {K:Type} [Field K] [CharP K p] [PerfectRing K p]
        (c:ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d:Matrix (Fin 2) (Fin 2) (W p s K),c i*d = 1) →
        ∃ S:Finset K,S.card ≤ zBad s T₀ ∧
          ∀ x y:W p s K,y.slot 0 ≠ 0 → x.slot 0/y.slot 0 ∉ S →
          ∀ T:ℕ,T₀ ∣ T →
            ∃ f,TargetGood ε (T*(p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.ABC.Vanishing

namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {ι R:Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]

lemma deg_residual {e:ι → ℕ} {f:WP (Fin 2) s R}
    {w:Var ι × Fin s → ℝ} {d:ℝ}
    (hf:Deg w d (formal p e f)) (r:ℝ) (b:ι → ℕ) :
    Deg w (d - ∑ i,b i*w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _

lemma deg_residual_scaled {e:ι → ℕ} {f:WP (Fin 2) s R}
    {g:ι → ℝ} {c c' y d:ℝ}
    (hf:Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc:c ≤ c') (r:ℝ) (b:ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d+(c' - c)*r - ∑ i,b i*g i)
      (residual p r e b f) := by
  have hd:Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h:Deg (scaledWt p (Var.assign g c' y)) (d+(c' - c)*r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y)+(c' - c) • incWt p by
        funext ⟨v,j⟩
        cases v <;> simp [incWt,scaledWt,Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual,scaledWt,Var.base,Var.assign,wt] using h.divAxes Var.base b

end OAI.ABC.Residual

namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K:Type*} {s:ℕ} [CommRing K]

def disp (U:σ → WP σ s K) (k:σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i)^n

lemma taylor (U:σ → WP σ s K) (Q:MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support,ordinary (hasse k Q)*disp U k := by
  let b:σ → Mixed σ s K := fun i => C (U i) - X i
  let f:K →+* Mixed σ s K := C.comp C
  have h:C.comp (aeval U).toRingHom = eval₂Hom f (X+b) := by
    ext:2 <;> simp [f,b]
  have h':eval₂Hom f X = ordinary := by
    ext:2 <;> simp [f,ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h,eval₂Hom_add_vars,h']
  rfl

lemma totalDegree_disp [Nontrivial K] (U:σ → WP σ s K) (k:σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h:totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)

lemma totalDegree_hasse_quot [IsDomain K]
    {h r q:MvPolynomial σ K} {k:σ →₀ ℕ}
    (hk:k ∈ (hasseSeries (h*r)).support)
    (hq:hasse k (h*r) = h*q) :
    q.totalDegree+k.degree ≤ r.totalDegree := by
  have hn:hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega

lemma disp_induction (U:σ → WP σ s K)
    (r:ℝ) (P:ℝ → Mixed σ s K → Prop)
    (one:P 0 1) (atom : ∀ i,P r (C (U i) - X i))
    (mul : ∀ {x y f g},P x f → P y g → P (x+y) (f*g))
    (k:σ →₀ ℕ) :
    P (r*k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add,Nat.cast_add,mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single,Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
      exact mul ih (atom i)

end OAI.ABC.Split

namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {R A:Type*} [CommRing R] [CommRing A]

lemma waeval_pull [Algebra R A] (x:Fin 2 → W p s A) (c:Matrix (Fin 2) (Fin 2) (W p s R))
    (f:WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull,algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
    W.algHom_map_C,map_waeval_wx]

lemma waeval_powX [Algebra R A] (x:Fin 2 → W p s A) (e:ℕ) (f:WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0^e,x 1] f := by
  rw [powX,algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp,by simp⟩

@[simp] lemma powX_one (f:WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX,pow_one]
  have hx (x:Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0,x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [hx,waeval_wx]

end OAI.ABC.Count

namespace OAI.ABC.Witt.Jet
open MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {σ R:Type*} [CommRing R]
variable {z:σ → W p s R} {d e:ℝ} {f g u v:WP σ s R}

lemma high (h:Jet z d f g) : High (wt p) d (shift z (f - g)) := h

@[simp] lemma refl (f:WP σ s R) : Jet z d f f := by
  simp [Jet]

lemma coeff (h:Jet z d f g) {m:σ × Fin s →₀ ℕ}
    (hm:Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub,coeff_sub,sub_eq_zero] using h.high.coeff_eq_zero hm

lemma iff_coeff :
    Jet z d f g ↔ ∀ m:σ × Fin s →₀ ℕ,Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff,fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub,coeff_sub,h m hw,sub_self])

lemma symm (h:Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm

lemma trans (h:Jet z d f g) (h':Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)

lemma of_eq (h:f = g) : Jet z d f g := h ▸ refl _

lemma add (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f+u) (g+v) := by
  rw [Jet,add_sub_add_comm,map_add]
  exact h.high.add h'.high

lemma neg (h:Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet,neg_sub_neg] using h.symm

lemma sub (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma mul_left (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (u*f) (u*g) := by
  rw [Jet, ← mul_sub,map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _

lemma mul_right (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (f*u) (g*u) := by
  rw [mul_comm f,mul_comm g]
  exact h.mul_left u

lemma mul (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f*u) (g*v) :=
  (h.mul_right u).trans (h'.mul_left g)

lemma sum {ι:Type*} {t:Finset ι} {a b:ι → WP σ s R}
    (h : ∀ i ∈ t,Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t,a i) (∑ i ∈ t,b i) := by
  rw [Jet, ← Finset.sum_sub_distrib,map_sum]
  exact High.sum fun i hi => (h i hi).high

end OAI.ABC.Witt.Jet

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R A:Type*} [CommRing R] [CommRing A]
variable {p s:ℕ} [Fact p.Prime]

section
variable (p)

def invSupport (f:WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] lemma mem_invSupport_iff {m:σ × Fin s →₀ ℕ} {f:WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff

lemma invDeriv_apply (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl

lemma invDeriv_mul [DecidableEq σ] (m:σ × Fin s →₀ ℕ) (f g:WP σ s R) :
    invDeriv p m (f*g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m,invDeriv p i.1 f*invDeriv p i.2 g := by
  rw [invDeriv_apply,map_mul,map_mul,coeff_mul_apply]; rfl

lemma coeff_invDeriv (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _

lemma swap_coadd (f:WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,add_comm]
  congr 1 <;> apply W.ext <;> intro j <;> simp

lemma coeff_invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply,invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv,swap_coadd]

lemma map_coadd (g:R →+* A) (f:WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd,coadd,map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> apply W.ext <;> intro j <;> simp

lemma map_invDeriv (g:R →+* A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  rw [coeff_map_apply,coeff_invDeriv,coeff_invDeriv, ← map_coadd,coeff_map_apply]

lemma invDeriv_C [DecidableEq σ] (m:σ × Fin s →₀ ℕ) (r:R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply,coadd,coeff_C]

end

section Evaluation
variable [Algebra R A]

lemma aeval_coadd (x y:σ → W p s A) (f:WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x+y) f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,Pi.add_apply]
  congr 1 <;> apply W.ext <;> intro j <;> simp

lemma waeval_add (x y:σ → W p s A) (f:WP σ s R) :
    waeval (x+y) f =
      ∑ m ∈ invSupport p f,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [← aeval_coadd,aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial,map_one,one_mul]
  exact eval₂_eq ..

lemma waeval_add_of_subset (x y:σ → W p s A) (f:WP σ s R)
    {t:Finset (σ × Fin s →₀ ℕ)} (h:invSupport p f ⊆ t) :
    waeval (x+y) f =
      ∑ m ∈ t,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff,not_not] at hm
  rw [hm,map_zero,zero_mul]

lemma waeval_invDeriv_self (x:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g:WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift,show (fun i => W.map C (x i)+wx i) = (fun i => W.map C (x i))+wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _),coeff_sum_apply]
  simp [h]

lemma waeval_invDeriv (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i)+wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv,waeval,aeval_map_algebraMap,shift,
    waeval,aeval_map_algebraMap] at h

lemma algHom_invDeriv (p:ℕ) [Fact p.Prime] (g:WP σ s R →ₐ[R] A)
    (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i))+wx i) f) := by
  rw [algHom_eq_waeval p,waeval_invDeriv]

end Evaluation
variable (p)

@[simp] lemma constantCoeff_invDeriv (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f

@[simp] lemma invDeriv_zero (f:WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
lemma shift_invDeriv (z:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)),waeval_invDeriv,waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx,map_add,add_assoc]
  rfl

lemma invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h:waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self,waeval_invDeriv_self,shift_invDeriv,shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv,waeval,aeval_map_algebraMap,slot_wx,Prod.mk.eta,
    aeval_X_left_apply] using h

end OAI.ABC.Witt

namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt

def evalU (p s:ℕ) [NeZero s] {σ:Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j,0)^(p^(s - 1))

def HasResidual (p s:ℕ) [Fact p.Prime] [NeZero s] {σ ι:Type} {E:ℕ}
    (F:Form σ E) (ε ρ:ℝ) (T:ℕ) (z:ι → σ → ℤ) (iStar:ι) : Prop :=
  let P := (p:ℝ)^(s - 1)
  let zw (i:ι) (j:σ) : W p s (ZMod p) := z i j
  ∃ Φ:WP σ s (ZMod p),waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ:Fin 3, ∃ R:WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ*T - ∑ e,(quota ε T e:ℝ)*F.n ℓ e)*P) R ∧
      Deg (energy p) (((s:ℝ) - 1)*(T*P)) R ∧
      ∀ i,Jet (zw i) (ρ*(T*P))
        Φ ((∏ e,evalU p s (F.g ℓ e)^quota ε T e)*R)

end OAI.ABC.Rational

namespace OAI.ABC.Residual
open MvPolynomial OAI.ABC.Witt
variable {p s:ℕ} {ι R:Type*} [CommRing R] [Fact p.Prime]

lemma high_formal_sub_kept [Fintype ι] (r:ℝ)
    (e:ι → ℕ) (f:WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

lemma waeval_formal [Fintype ι] {A:Type*} [CommRing A] [Algebra R A]
    (e:ι → ℕ) (f:WP (Fin 2) s R) (g:ι → W p s A) (Δ y:W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i,g i^e i)+Δ,y] f := by
  rw [formal,algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign],by simp [Var.assign]⟩
variable [Fintype ι] {σ:Type*}

lemma jet_substitute [NeZero s]
    {e b:ι → ℕ} {f:WP (Fin 2) s R} {r:ℝ}
    (hextract:(∏ i,X (Var.base i)^b i)*residual p r e b f = kept p r e f)
    {z:σ → W p s R}
    (g:ι → W p s (WP σ s R)) (Δ y:W p s (WP σ s R))
    (hΔ:WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i,g i^e i)+Δ,y] f)
      ((∏ i,W.base (g i)^b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq:(∏ i,W.base (g i)^b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract,Var.base,Var.assign,W.base_apply]
  rw [eq, ← waeval_formal,Jet, ← map_sub,algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i:σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v,j⟩
  cases v
  · simp [incWt,scaledWt,Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt,scaledWt,Var.assign]
    exact Low.any hw

end OAI.ABC.Residual

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ ι R:Type*} [CommRing R] {p s:ℕ}
variable {w:σ → ℝ} {f:MvPolynomial σ R} {d:ℝ}

section
variable [Fintype ι] [DecidableEq ι] {M:Matrix ι ι (MvPolynomial σ R)} {c:ι → ℝ}

lemma Deg.det (h : ∀ i j,Deg w (c j) (M i j)) : Deg w (∑ j,c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _

lemma Low.det (h : ∀ i j,Low w (c j) (M i j)) : Low w (∑ j,c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _

lemma Low.det_col (hw : ∀ i,0 ≤ w i) (j:ι) (h : ∀ i,Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k:ι,if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw

end

section
variable [Fact p.Prime] [CharP R p] [IsDomain R]

lemma smul_mem_support_frobenius {m:σ →₀ ℕ} :
    p • m ∈ (f^p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand,mem_support_iff,coeff_map,
    coeff_expand_smul _ hp,frobenius_def,pow_ne_zero_iff hp,mem_support_iff]

lemma Deg.of_frobenius (hf:Deg w (p*d) (f^p)) : Deg w d f := by
  intro m hm
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul,nsmul_eq_mul,mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

lemma Low.of_frobenius (hf:Low w (p*d) (f^p)) : Low w d f := by
  intro m hm
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul,nsmul_eq_mul,mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)

end

lemma Deg.le_of_mem_vars (hw : ∀ i,0 ≤ w i) (hf:Deg w d f)
    {i:σ} (hi:i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))

lemma Deg.exists_base [NeZero s] [Fact p.Prime] {f:WP σ s R}
    (hf:Deg (wt p) d f) (hd:d < p) :
    ∃ g:MvPolynomial σ R,MvPolynomial.rename (fun i => (i,0)) g = f ∧ Deg 1 d g := by
  have hp:1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i:σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g,rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i,0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i,k⟩ hik
      by_cases hk:k = 0
      · exact ⟨i,by rw [hk]⟩
      · have h:1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g,rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename,show Prod.fst ∘ (fun i => (i,(0:Fin s))) = id from rfl,rename_id] at h
  exact h

end OAI.ABC.Witt

namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R ι:Type*} [CommRing R]
variable {w:τ → ℝ} {d e:ℝ}
variable {x y:W p s (MvPolynomial τ R)}

section
open AddMonoidAlgebra

private lemma single_rees (f:MvPolynomial τ R) :
    (∀ a,Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero

private def rees (w:τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a,Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]

private lemma mem_witt_subring {A:Type*} [CommRing A] (S:Subring A) (z:W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j,z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j,h j⟩,rfl⟩

private lemma wdeg_iff_rees:WDeg w d x ↔
    W.teich (single d (1:MvPolynomial τ R))*W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul,single_pow,one_pow,W.slot_map]
  change _ ↔ single _ 1*single 0 _ ∈ _
  rw [single_mul_single,add_zero,one_mul,nsmul_eq_mul,Nat.cast_pow,mul_comm _ d]
  exact (single_rees _).symm

lemma WDeg.add (hx:WDeg w d x) (hy:WDeg w d y) :
    WDeg w d (x+y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add,mul_add]
  exact add_mem hx hy

lemma WDeg.neg (hx:WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg,mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx

lemma WDeg.mul (hx:WDeg w d x) (hy:WDeg w e y) :
    WDeg w (d+e) (x*y) := by
  simp only [wdeg_iff_rees] at *
  have h:single (d+e) (1:MvPolynomial τ R) = single d 1*single e 1 := by
    rw [single_mul_single,one_mul]
  rw [map_mul,h,map_mul,mul_mul_mul_comm]
  exact mul_mem hx hy

end

lemma wlow_iff_wdeg_neg:WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow,Low,WDeg,Deg,OnSupp,weight_neg,neg_mul,neg_le_neg_iff]

lemma WHomog.deg (hx:WHomog w d x) : WDeg w d x := fun j => (hx j).deg

lemma WHomog.low (hx:WHomog w d x) : WLow w d x := fun j => (hx j).low

lemma WHomog.of (hx:WDeg w d x) (hl:WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)

lemma WDeg.mono (hx:WDeg w d x) (h:d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))

lemma WLow.any (hw : ∀ i,0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
section
variable [Fact p.Prime]

lemma WLow.add (hx:WLow w d x) (hy:WLow w d y) : WLow w d (x+y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy

lemma WLow.mul (hx:WLow w d x) (hy:WLow w e y) : WLow w (d+e) (x*y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy

lemma WHomog.add (hx:WHomog w d x) (hy:WHomog w d y) : WHomog w d (x+y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)

lemma WHomog.mul (hx:WHomog w d x) (hy:WHomog w e y) : WHomog w (d+e) (x*y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}

private lemma prod_aux {M:Type*} [CommMonoid M] {f:ι → M} {c:ι → ℝ}
    {B:ℝ → M → Prop} (hmul : ∀ {x y d e},B d x → B e y → B (d+e) (x*y))
    (hone:B 0 1) (h : ∀ i ∈ t,B (c i) (f i)) :
    B (∑ i ∈ t,c i) (∏ i ∈ t,f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[simp] lemma WDeg.zero:WDeg w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero

lemma WDeg.sum (h : ∀ i ∈ t,WDeg w d (z i)) : WDeg w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h

lemma WDeg.map_C {x:W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Deg.C le_rfl

lemma WDeg.one:WDeg w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C

lemma WDeg.prod {c:ι → ℝ} (h : ∀ i ∈ t,WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WDeg.mul WDeg.one h

lemma WDeg.pow (hx:WDeg w d x) (n:ℕ) : WDeg w (n*d) (x^n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

@[simp] lemma WLow.zero:WLow w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero

lemma WLow.sum (h : ∀ i ∈ t,WLow w d (z i)) : WLow w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h

lemma WLow.map_C {x:W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Low.C le_rfl

lemma WLow.one:WLow w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C

lemma WLow.prod {c:ι → ℝ} (h : ∀ i ∈ t,WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WLow.mul WLow.one h

lemma WLow.pow (hx:WLow w d x) (n:ℕ) : WLow w (n*d) (x^n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

@[simp] lemma WHomog.zero:WHomog w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero

lemma WHomog.sum (h : ∀ i ∈ t,WHomog w d (z i)) : WHomog w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h

lemma WHomog.map_C {x:W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Homog.C rfl

lemma WHomog.one:WHomog w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C

lemma WHomog.prod {c:ι → ℝ} (h : ∀ i ∈ t,WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WHomog.mul WHomog.one h

lemma WHomog.pow (hx:WHomog w d x) (n:ℕ) : WHomog w (n*d) (x^n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

lemma WDeg.teich {f:MvPolynomial τ R} (hf:Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
end
section
variable [Fact p.Prime]
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma WLow.teich {f:MvPolynomial τ R} (hf:Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
end
section
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma WLow.scaled (hx:WLow w d x) {c:ℝ} (hc:0 ≤ c) :
    WLow (c • w) (c*d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc

end
end OAI.ABC.Witt

namespace OAI.ABC.Count
open OAI.ABC.Witt Finset
open Finsupp (weight single)
variable {s p:ℕ}

def powWt (p e:ℕ) (i:Slot s) : ℝ := if i.1 = 0 then wt p i else e*wt p i

def target (ε D:ℝ) := (1/2 - ε/4)*D

def charge (ε D:ℝ) (e:ℕ) := (((e:ℝ) - 1)/2 - ε*e)*D

def Input (p:ℕ) (D L:ℝ) (m:Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L

structure Violation [NeZero s] (p:ℕ) (ε D L:ℝ) (e:ℕ) (m:Exps s) : Prop where
  pos:0 < e
  exactWeight:weight (powWt p e) m = e*D
  energy_le:weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e*target ε D ≤ weight (xWt p) m ∧ (m (0,0) : ℝ) < charge ε D e

variable [NeZero s]

def tailPart (m:Exps s) := m.filter fun i => i.2 ≠ 0

def extendTerm (x:Exps s) (i j:ℕ) : Exps s :=
  x+single (0,0) i+single (1,0) j

lemma reconstruct (m:Exps s) : extendTerm (tailPart m) (m (0,0)) (m (1,0)) = m := by
  ext ⟨i,j⟩
  by_cases hj:j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm,tailPart]
  simp [extendTerm,tailPart,hj]

lemma extend_energy (x:Exps s) (i j:ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm,Finsupp.weight_single,energy]

lemma weight_x (m:Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m)+(m (0,0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm,Finsupp.weight_single,xWt,wt]

lemma weight_pow (m:Exps s) (e:ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m)+m (0,0)+(m (1,0):ℝ)*e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm,Finsupp.weight_single,powWt,wt]
variable {D:ℕ} {L ε M K:ℝ}

lemma no_base {x:Exps s} (hx:x ∈ grid p s D L) (i:Fin 2) : x (i,0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i,0)

lemma recover {x:Exps s} (hx:x ∈ grid p s D L) (i j:ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0,0) = i := by
  constructor
  · ext ⟨a,b⟩
    by_cases hb:b = 0
    · subst b; simp [tailPart,no_base hx]
    simp [tailPart,extendTerm,hb]
  · simp [extendTerm,no_base hx]

lemma tail_in_grid (hp:0 < p) (hb:Budget p s D ε K L M) {m:Exps s}
    (hm:weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he:weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0,0)) (m (1,0)),reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_),he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi':i.2 = 0 := by simpa using hi
    simp [tailPart,hi']
  · rename_i hi
    suffices ((tailPart m) i:ℝ) ≤ s*D by exact_mod_cast this
    have hlow:1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord:((tailPart m) i:ℝ)*energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))

lemma inputs (p s D:ℕ) [NeZero s] (L:ℝ) :
    ∃ U:Finset (Exps s),
      (∀ m ∈ U,Input p D L m) ∧
      (∑ x ∈ grid p s D L,((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x:Exps s) := weight (fun i:Slot s => p^i.2.val) x
  have hd (x) : (d x:ℝ) = weight (wt p) x := by
    simp [d,Finsupp.weight_apply,Finsupp.sum,wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q:(_:Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x,i⟩,hxi,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hi⟩ := mem_sigma.mp hxi
    have hi':i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk,extendTerm,map_add,Finsupp.weight_single]
      rw [← hd]
      simp only [wt,Fin.val_zero,pow_zero,nsmul_eq_mul,mul_one]
      exact_mod_cast (show d x+i+(D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq:q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0,0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj:Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1,heq,(decode q' hq').1]
      · rw [← (decode q hq).2,heq,(decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma,Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd,sub_le_iff_le_add]
    exact_mod_cast le_tsub_add

def deviation (p:ℕ) (M:ℝ) (x:Exps s) := |weight (xWt p) x - M|

def mark (ε:ℝ) (D e:ℕ) (m:Exps s) : ℕ :=
  (if e = 1 then m (0,0) else ⌊charge ε D e⌋₊ - m (0,0))+1
variable {e:ℕ} {m m':Exps s}

lemma mark_sub (h:Violation p ε D L e m) (he:e ≠ 1) :
    m (0,0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((if_neg he ▸ h.issue).2.le)

lemma mark_inj (h:Violation p ε D L e m) (h':Violation p ε D L e m')
    (ht:tailPart m = tailPart m') (heq:mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0:m (0,0) = m' (0,0) := by
    by_cases he:e = 1
    · simpa [mark,he] using heq
    · simp [mark,he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m,weight_pow m',ht,h0] at hw
  have h1:m (1,0) = m' (1,0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht,h0,h1]

lemma mark_bound (hb:Budget p s D ε K L M) (h:Violation p ε D L e m) :
    mark ε D e m+ε*D*e/16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark,ite_true,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le+hb.slack+hb.big/16
  · rename_i he
    have hbig:100 ≤ ε*D*e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark,if_neg he,Nat.cast_add,Nat.cast_one,Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf+hx+hb.half+11*hbig/16

def rectangle (ε:ℝ) (D:ℕ) (z:ℝ) :=
  (Ioc 0 ⌊16*z/(ε*D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)

lemma mark_mem (hb:Budget p s D ε K L M) (h:Violation p ε D L e m) :
    (e,mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _,Nat.le_floor ?_⟩⟩
  · linarith only [hm,Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm

lemma rectangle_card (hεD:0 < ε*D) {z:ℝ} (hz:0 ≤ z) :
    ε*D*(rectangle ε D z).card ≤ 16*z^2 := by
  rw [rectangle,card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity:0 ≤ 16*z/(ε*D)))
  rw [← mul_assoc,mul_comm (ε*D),pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)

lemma violations (hp:0 < p) (hb:Budget p s D ε K L M) :
    ∃ B:Finset (ℕ × Exps s),
      (∀ e m,Violation p ε D L e m ↔ (e,m) ∈ B) ∧
      ε*D*B.card ≤ ∑ x ∈ grid p s D L,(16*(deviation p M x)^2) := by
  let S := {q:ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q:ℕ × Exps s) : (_:Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2,q.1,mark ε D q.1 q.2⟩
  have henc:Set.MapsTo enc S codes := by
    rintro ⟨e,m⟩ (h:Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le,mark_mem hb h⟩
  have hinj:Set.InjOn enc S := by
    rintro ⟨e,m⟩ (h:Violation p ε D L e m) ⟨e',m'⟩ (h':Violation p ε D L e' m') heq
    simp only [enc,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at heq
    obtain ⟨ht,rfl,hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf:S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset,fun e m => by simp [S], ?_⟩
  have hc:hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)

lemma packing (hp:0 < p) (hs:2 ≤ s)
    (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K)
    (hscale:120*K ≤ (ε*Real.log s)^2)
    (hD:s^2*p^(s-1) ≤ D) :
    ∃ (L:ℝ) (U:Finset (Exps s)) (B:Finset (ℕ × Exps s)),
      K*B.card < U.card ∧
      (∀ m ∈ U,Input p D L m) ∧
      (∀ e m,Violation p ε D L e m ↔ (e,m) ∈ B) := by
  obtain ⟨L,M,h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U,hU,huc⟩ := inputs p s D L
  obtain ⟨B,hB,hbc⟩ := violations hp h
  refine ⟨L,U,B, ?_,hU,hB⟩
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) h.big
  have hk:0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation,sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K*hbc+(ε*D)*huc+hg

end OAI.ABC.Count

namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial OAI.ABC.Count Vanishing
variable {p s:ℕ} {R ι:Type} [CommRing R]
section
variable [NeZero s] [DecidableEq (Var ι)]

private def penalized (p:ℕ) (pen:ℝ) (i:ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1+pen • incWt p

private lemma penalized_nonneg (p:ℕ) (i:ι) {pen:ℝ} (hpen:0 ≤ pen)
    (j:Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _,_⟩ <;> simp [Var.assign]
    · unfold wt
      positivity
variable [Fact p.Prime] [Fintype ι] [CharP R p]

private lemma low_penalized (stability:StabilityLemma)
    (e:ι → ℕ) {f:WP (Fin 2) s R}
    (i:ι) (he:0 < e i) (hp:e i < p)
    {d:ℝ} (hf:Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i*s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized,Var.base,incWt,scaledWt,Var.assign])
  · intro j
    exact Low.X (by simp [penalized,Var.base,incWt,scaledWt,Var.assign,wt])
end
section
variable [NeZero s]
variable [Fact p.Prime] [Fintype ι] [CharP R p]
lemma extract (stability:StabilityLemma)
    {e:ι → ℕ} (he : ∀ i,0 < e i) (hp : ∀ i,e i < p)
    {f:WP (Fin 2) s R} {ord:ι → ℝ}
    (hf : ∀ i,Low xBase (ord i) (powX p (e i) f))
    {r:ℝ} {b:ι → ℕ}
    (hb : ∀ i,(b i:ℝ) ≤ max 0 (ord i - (e i*(s:ℝ))*r)) :
    (∏ i,X (Var.base i)^b i)*residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh,mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized,Witt.weight_add,Finsupp.weight_single_index,
    nsmul_eq_mul,mul_one,Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)

end
end OAI.ABC.Residual

namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count
variable {p s:ℕ} [Fact p.Prime] {σ ι τ R:Type*} [CommRing R]
variable (u:W p s (MvPolynomial σ R)) (δ:ι → W p s (MvPolynomial σ R))
variable (m:σ →₀ ℕ) (f:WP ι s R)

def extract:WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u*W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)

lemma waeval_extract (x:ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u*W.map C (x i)+δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i:ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract,waeval,aeval_coeffL_coeff,algHom_waeval]
  have h (y:W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map,aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add,map_mul,h,h,show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]; rfl]

lemma waeval_extract_poly (x:ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u*W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i:ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract,waeval,aeval_coeffL,algHom_waeval]
  have h (y:W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map,aeval_rename]
    conv_rhs => rw [W.slot_map,rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add,map_mul,h,h,show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]; rfl]

lemma pull_extract (c:Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η:Fin 2 → W p s (MvPolynomial σ R)}
    (h:(c.map (W.map C)).mulVec η = δ) (f:WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull,waeval_extract_poly]
  rw [extract,waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
    W.algHom_map_C,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable (p)

def affine:WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (),1]

def slice (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f

lemma pull_slice (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R)
    (c:Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f

private abbrev Split (s:ℕ) (R:Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R

lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f:WP (Fin 2) s R} (hf:f ≠ 0) :
    ∃ n,affine p (slice p n f) ≠ 0 := by
  let U:W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T:W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U*T,U] f
  have hP:P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj:Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy:IsUnit y := by
      rw [W.isUnit_iff,W.base_map,base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t,ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ:Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu:W.map φ U = y := W.ext fun j => by
      rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]
      rfl
    have ht':W.map φ T = t := W.ext fun j => by
      rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]
      rfl
    have he:φ P = g f := by
      unfold P
      rw [algHom_waeval,algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_,hu⟩) f
      rw [Matrix.cons_val_zero,map_mul,hu,ht',ht]
    intro h
    apply inj.ne hf
    rw [← he,h,map_zero,map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n,affine,slice,waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U,T]
  · simp [U]
variable {p}

def scaledDiff (v:W p s R) (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (),0] n f

lemma waeval_scaledDiff (v x y:W p s R) (hy:v*y = 1)
    (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) :
    waeval ![x,y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff,waeval_extract,affine,algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul,hy]

end OAI.ABC.Vanishing

namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count

namespace Stability
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]

section
variable [CharP R p]

lemma root (he : ¬ p ∣ e) (x:W p s R) (hx:W.base x = 1) :
    ∃ u,u^e = x := by
  let P := Polynomial.X^e - Polynomial.C x
  have hi:IsNilpotent (Polynomial.aeval (1:W p s R) P) :=
    ⟨s,W.pow_s_eq_zero (by simp [P,hx])⟩
  have hd:IsUnit (Polynomial.aeval (1:W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P,Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r,⟨_,hr⟩,_⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r,by simpa [P,sub_eq_zero] using hr⟩

lemma dvd_teich_power (G:W p s R) (hk:s+e ≤ k+1) :
    G^e ∣ W.teich (W.base G)^k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

end
variable {σ:Type*}

lemma low_of_shear {r:σ → ℕ} {w v:σ → ℝ} {b:σ} {P:MvPolynomial σ R} {d:ℝ}
    (hw : ∀ i,w i = v i+r i*v b) (h:Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove:Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff,Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move,map_add,Finsupp.weight_single,nsmul_eq_mul,
    show w = v+(v b) • fun i => (r i:ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add,Witt.weight_smul,Witt.weight_natCast,mul_comm]
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [CommRing R]
variable {σ:Type*}
lemma map_wx_same (b:σ × Fin s) {r:σ × Fin s → ℕ}
    (i:σ) (h : ∀ j,r (i,j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map,slot_wx,Shear.send_X,h,pow_zero,one_mul]
lemma algHom_binary {A B:Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g:A →ₐ[R] B) (x y:W p s A) (f:WP (Fin 2) s R) :
    g (waeval ![x,y] f) = waeval ![W.map g x,W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}

lemma on_power (hw : ∀ i,0 ≤ w i) (hf:Low xBase b (powX p e f))
    (G Y:W p s (MvPolynomial σ R)) (hG:Low w 1 (W.base G)) :
    Low w b (waeval ![G^e,Y] f) := by
  have h:Low w b (waeval ![G,Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h
inductive Var | g | z | δ | y
open Var

def cost (p k:ℕ) : Var × Fin s → ℝ
  | (g,j) => if j.val = 0 then 1 else 0
  | (δ,j) => k*(p:ℝ)^j.val
  | _ => 0
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}
open Var
lemma cost_nonneg (p k:ℕ) (i:Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity

end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}
open Var
def pack {A:Type*} (G Z Δ Y:A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y

lemma specialize (hw : ∀ i,0 ≤ w i)
    {P:WP Var s R} (hP:Low (cost p k) b P)
    (G Z Δ Y:W p s (MvPolynomial σ R))
    (hG:Low w 1 (W.base G)) (hΔ:WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i,j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw

lemma low_g:Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])

def rZ (p e:ℕ) : Var × Fin s → ℕ
  | (z,j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0
variable [CharP R p]

lemma z_root (he : ¬ p ∣ e) :
    ∃ v:W p s (WP Var s R),
      W.map (Shear.send (z,0) (rZ p e)) (wx z) = v^e := by
  let U:W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z,j)
  obtain ⟨u,hu⟩ := root he U (by simp [W.base_apply,U])
  refine ⟨W.teich (X (z,0))*u, ?_⟩
  rw [mul_pow, ← map_pow,hu]
  refine W.ext fun j => ?_
  rw [W.slot_map,slot_wx,Shear.send_X,W.slot_teich_mul, ← pow_mul]
  by_cases hj:j.val = 0
  · have he':0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ,U, ← pow_succ,Nat.sub_add_cancel he']
  · simp [rZ,U,hj]

lemma formal_factor (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g^e*wx z,wx y] f) := by
  apply low_of_shear (r := rZ p e) (b := (z,0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z,(0:Fin s)) = 0 from rfl,mul_zero,add_zero]
  obtain ⟨v,hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary,map_mul,map_pow,hv, ← mul_pow,map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)

lemma on_product (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f))
    (hw : ∀ i,0 ≤ w i) (G Z Y:W p s (MvPolynomial σ R)) (hG:Low w 1 (W.base G)) :
    Low w b (waeval ![G^e*Z,Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary,map_mul,map_pow,map_waeval_wx,map_waeval_wx,map_waeval_wx] at h

def rΔ (p k:ℕ) : Var × Fin s → ℕ
  | (δ,j) => k*p^j.val
  | _ => 0

lemma shear_dvd (hk:s+e ≤ k+1) :
    wx (p := p) (s := s) (R := R) g^e ∣
      W.map (Shear.send (g,0) (rΔ p k)) (wx δ) := by
  have h:W.map (Shear.send (g,0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g))^k*wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map,slot_wx,Shear.send_X,W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _

lemma formal_translation (hk:s+e ≤ k+1)
    (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g^e*wx z+wx δ,wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g,0)) (v := cost p 0)
  · rintro ⟨i,j⟩
    cases i <;> simp [cost,rΔ]
  obtain ⟨v,hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary,map_add,map_mul,map_pow,map_wx_same _ g (fun _ => rfl),hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g

lemma translation (hw : ∀ i,0 ≤ w i)
    (hk:s+e ≤ k+1) (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f))
    {G Z Δ Y:W p s (MvPolynomial σ R)} (hG:Low w 1 (W.base G)) (hΔ:WLow w k Δ) :
    Low w b (waeval ![G^e*Z+Δ,Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary,map_add,map_mul,map_pow,map_waeval_wx,map_waeval_wx,
    map_waeval_wx,map_waeval_wx] at h

end
end Stability

lemma stability:StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk:s+e ≤ e*s+1 := by
    obtain ⟨e',rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one,add_mul,mul_add,mul_one,one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])

end OAI.ABC.Vanishing

namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K ι:Type*} {p s:ℕ} [CommRing K]
variable {f g u v:Mixed σ s K} {d e:ℝ} {a b:WP σ s K}

lemma WittDeg.mono (hf:WittDeg p d f) (h:d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h

lemma WittDeg.zero:WittDeg p d (0:Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero

lemma WittDeg.add (hf:WittDeg p d f) (hg:WittDeg p d g) : WittDeg p d (f+g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)

lemma WittDeg.sub (hf:WittDeg p d f) (hg:WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)

lemma WittDeg.mul (hf:WittDeg p d f) (hg:WittDeg p e g) :
    WittDeg p (d+e) (f*g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)

lemma WittDeg.C (ha:Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero

lemma WittDeg.one:WittDeg p 0 (1:Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)

lemma WittDeg.X (i:σ) : WittDeg p 0 (X i:Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero

lemma WittDeg.ordinary (q:MvPolynomial σ K) :
    WittDeg p 0 (ordinary q:Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl
variable [Fact p.Prime] {z:σ → W p s K} {J:ℕ}

lemma Rect.refl (f:Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _

lemma Rect.symm (h:Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm

lemma Rect.trans (h:Rect z d J f g) (h':Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)

lemma Rect.C (h:Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply,coeff_C_apply]
  split
  · exact h
  · exact .refl _

lemma Rect.add (h:Rect z d J f g) (h':Rect z d J u v) :
    Rect z d J (f+u) (g+v) := by
  intro m hm
  rw [coeff_add_apply,coeff_add_apply]
  exact (h m hm).add (h' m hm)

lemma Rect.mul (h:Rect z d J f g) (h':Rect z d J u v) :
    Rect z d J (f*u) (g*v) := by
  classical
  intro m hm
  rw [coeff_mul_apply,coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k,l⟩ hkl
  obtain rfl:k+l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))

lemma Rect.mul_left (h:Rect z d J f g) (u:Mixed σ s K) :
    Rect z d J (u*f) (u*g) :=
  (Rect.refl u).mul h

lemma Rect.mul_right (h:Rect z d J f g) (u:Mixed σ s K) :
    Rect z d J (f*u) (g*u) :=
  h.mul (.refl u)

end OAI.ABC.Split

namespace OAI.ABC.Zero
open MvPolynomial OAI.ABC.Witt
variable {σ R A:Type*} [CommRing R] [CommRing A]
section
variable {p s:ℕ} [Fact p.Prime]
variable (p) in
def D (i:σ) (k:Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i,k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul,Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
    simp [mul_comm])
variable (p) in
lemma D_apply (i:σ) (k:Fin s) (f:WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i,k) 1) f := rfl
variable (p) in
lemma commute_D (i j:σ) (k l:Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f

section
variable [DecidableEq σ]

private def pulse (i:σ × Fin s) (a:A) (j:σ) : W p s A :=
  W.mk fun k => if (j,k) = i then a else 0
end
end
section
variable {p s:ℕ}
section
variable [DecidableEq σ]
private lemma slot_pulse (i j:σ × Fin s) (a:A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl

end
end
section
variable {p s:ℕ} [Fact p.Prime]
section
variable [DecidableEq σ]
private lemma pulse_p [CharP A p] (i:σ) (k l:Fin s) (hl:l.val = k.val+1) (a:A) :
    p • pulse (p := p) (i,k) a = pulse (i,l) (a^p) := by
  funext j; apply W.ext; intro m
  rw [Pi.smul_apply,nsmul_eq_mul,W.slot_p_mul]
  simp only [pulse,Prod.mk.injEq,ite_pow,zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e:j = i
  · subst j
    simp only [Fin.ext_iff,true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]

private lemma pulse_step [Algebra R A] (i:σ × Fin s) (a:A) (f:WP σ s R) :
    ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧ ∀ x:σ → W p s A,
      waeval (x+pulse i a) f - waeval x f =
        ∑ j ∈ S,a^j*waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0,by simp,by simp [u,t],fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u,t]),pow_zero,one_mul,
    Finsupp.single_zero,invDeriv_zero]
  have h:invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne:Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_,Finset.mem_preimage.mpr (by rwa [e]),e⟩
    simp only [Ne,Finsupp.ext_iff,not_forall] at ne
    obtain ⟨j,hj⟩ := ne
    have ji:j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial,map_one,one_mul,slot_pulse]
    rw [Finsupp.prod,Finset.prod_eq_zero (i := j),mul_zero]
    · simpa using Ne.symm hj
    · simp [ji,Ne.symm hj]
  · intro j _
    simp [waeval_monomial,slot_pulse,mul_comm]

end
variable (p) [CharP R p]

lemma iterate_D (i:σ) (k l:Fin s) (hl:l.val = k.val+1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let x (j:σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f:A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n:Fin s) (j:ℕ) : A → A := invDeriv p (Finsupp.single (i,n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g:A) (z:σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i,k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx,hx,Polynomial.coeff_C_zero,Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]

lemma iterate_D_base (i:σ) (k:Fin s) :
    (D (R := R) p i 0)^[p^k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ,Function.iterate_mul,ih]
    exact iterate_D _ _ _ _ rfl

lemma root_of_D [Fintype σ] {K:Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f:WP σ s K) (h : ∀ i,D p i 0 f = 0) :
    ∃ g:WP σ s K,g^p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply,coeff_X,eq_comm,Finsupp.single_eq_single_iff]
  · rintro ⟨i,k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn,Function.iterate_succ_apply,h]
    exact Function.iterate_fixed (map_zero _) _

end
end OAI.ABC.Zero

namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt Vanishing

def ResidualLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {ε ρ:ℝ},(s:ℝ)*ρ ≤ ε/2 →
    ∀ {σ ι:Type} {E T:ℕ} (F:Form σ E),E < p →
    ∀ {z:ι → σ → ℤ} {iStar:ι},
      (∀ i,eval (z i) (F.a 0)+eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f:WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T*(p:ℝ)^(s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0),eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.ABC.Rational

namespace OAI.ABC.Rational
open OAI.ABC.Witt

def SplitLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {σ ι:Type}
    [Fintype σ] [DecidableEq σ] {E:ℕ}
    {F:Form σ E} {ε ρ:ℝ} {T:ℕ} {z:ι → σ → ℤ} {iStar:ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ*T⌋₊
    let D := T*(p:ℝ)^(s - 1)
    HasCert
      (fun i j => (z i j:W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s:ℝ)^2*D) (ρ*D)

end OAI.ABC.Rational

namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R ι:Type*} [CommRing R]
variable {w:τ → ℝ} {d e:ℝ}
variable {x y:W p s (MvPolynomial τ R)}

namespace WEnergy
section
variable [Fact p.Prime]

lemma trunc (hx:WEnergy w x) (j:Fin s) :
    WDeg w j.val (W.trunc (t := j.val+1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)

lemma of_trunc (h : ∀ j:Fin s,WDeg w j.val (W.trunc (t := j.val+1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)

lemma add (hx:WEnergy w x) (hy:WEnergy w y) : WEnergy w (x+y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)

end
lemma of_deg_zero (h:WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j

section
variable [Fact p.Prime]
@[simp] lemma zero:WEnergy w (0:W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero

lemma map_C {x:W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C

lemma one:WEnergy w (1:W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}

lemma sum (h : ∀ i ∈ t,WEnergy w (z i)) : WEnergy w (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
end
section
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma single {i:ℕ} {f:MvPolynomial τ R} (hf:Deg w (i*(p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
end
section
variable [Fact p.Prime]
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
variable [CharP R p]

lemma mul (hx:WEnergy w x) (hy:WEnergy w y) : WEnergy w (x*y) := by
  rw [← W.sum_single x, ← W.sum_single y,Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add,pow_add,add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring

lemma prod (h : ∀ i ∈ t,WEnergy w (z i)) : WEnergy w (∏ i ∈ t,z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

lemma pow (hx:WEnergy w x) (n:ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

end
end WEnergy

end OAI.ABC.Witt

namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {K σ:Type*} [CommRing K]

def P (p s:ℕ) : ℝ := (p:ℝ)^(s-1)

lemma P_nonneg:0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _

lemma P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out:p.Prime).pos) _

def basePow (p s:ℕ) [NeZero s] (i:σ) : WP σ s K :=
  X (i,0)^(p^(s-1))

def displacement (p s:ℕ) [NeZero s] (k:σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k

lemma homog_basePow [NeZero s] (i:σ) :
    Homog (wt p) (P p s) (basePow p s i:WP σ s K) := by
  simpa only [Nat.cast_pow,mul_one,P,basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i,(0:Fin s))) (d := 1) (by simp [wt])).pow
      (p^(s-1))

lemma degree_displacement [NeZero s] (k:σ →₀ ℕ) :
    WittDeg p (P p s*k.degree) (displacement p s k:Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k
variable [Fact p.Prime]

def JointLow (z:σ → W p s K) (r:ℝ) (f:Mixed σ s K) : Prop :=
  ∀ m:σ →₀ ℕ,Low (wt p) (r - P p s*m.degree) (shift z (f.coeff m))
variable {z:σ → W p s K} {r r':ℝ} {f g:Mixed σ s K}

lemma JointLow.sub (hf:JointLow z r f) (hg:JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply,map_sub]; exact (hf m).sub (hg m)

lemma JointLow.mul (hf:JointLow z r f) (hg:JointLow z r' g) :
    JointLow z (r+r') (f*g) := by
  classical
  intro m
  rw [coeff_mul_apply,map_sum]
  apply Low.sum
  rintro ⟨k,l⟩ hkl
  obtain rfl:k+l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul,map_add,Nat.cast_add,mul_add,add_sub_add_comm]
  exact (hf k).mul (hg l)

lemma JointLow.C {a:WP σ s K} (ha:Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero

lemma JointLow.one:JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl

lemma JointLow.X (i:σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero

lemma JointLow.rect (hf:JointLow z r f) {d:ℝ} {J:ℕ}
    (h:d+P p s*J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply,Jet,sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)
variable [NeZero s]

def center (z:σ → W p s K) (i:σ) : K :=
  W.base (z i)^(p^(s-1))
variable [CharP K p]

lemma shift_basePow (z:σ → W p s K) (i:σ) :
    shift z (basePow p s i) = C (center z i)+basePow p s i := by
  unfold center basePow
  rw [map_pow,shift_X, ← W.base_apply,map_add,W.base_map,base_wx,
    add_pow_char_pow,map_pow]

lemma jointLow_atom (z:σ → W p s K) (i:σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub,ordShift_C,ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub,shift_basePow,shift_C,add_sub_cancel_left]
  exact (homog_basePow i).low

lemma jointLow_displacement (z:σ → W p s K) (k:σ →₀ ℕ) :
    JointLow z (P p s*k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg

lemma rect_displacement (z:σ → W p s K)
    {d:ℝ} {J:ℕ} (hd:d < P p s*(J+1))
    {k:σ →₀ ℕ} (hk:2*J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn:J+1+J ≤ k.degree := by omega
  calc
    _ < P p s*(J+1)+P p s*J := by gcongr
    _ ≤ P p s*k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg

end OAI.ABC.Split

namespace OAI.ABC.Split
open MvPolynomial OAI.ABC.Witt OAI.Transcendence.PolyAction

section
variable {σ τ A:Type*} [Finite σ] [Fintype τ] [CommSemiring A]

lemma pairing_coeff {L:τ → ℕ} (z:σ → A) (R B:τ → MvPolynomial σ A)
    (hB : ∀ t,(B t).totalDegree ≤ L t)
    (J:σ →₀ ℕ)
    (S:(Σ t,Mon σ (L t)) → A)
    (hS : ∀ t I,S ⟨t,I⟩ = (R t*MvPolynomial.translate z (monomial I.val 1)).coeff J) :
    ∑ r:Σ t,Mon σ (L t),(B r.1).coeff r.2.val*S r =
      (∑ t,R t*MvPolynomial.translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma,coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t),fromCoeffs_apply,map_sum,
    Finset.mul_sum,coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply,mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial,mul_one]
  rfl

end
variable {σ K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
variable {J:ℕ} {d:ℝ}

def Normalizes (z:σ → W p s K) (d:ℝ) (J:ℕ) (x:σ → K) (Ω:Mixed σ s K) : Prop :=
  ∀ m:Mon σ J, ∃ V:Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω*ordShift x V) (monomial m.val 1)

lemma normalizes_witt {z:σ → W p s K} {Φ A:WP σ s K}
    (hdeg:Deg (wt p) d A) (hinv:Jet z d (Φ*A) 1) (x:σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A*ordinary (MvPolynomial.translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.property))
  · rw [map_mul,ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      MvPolynomial.translate_translate,add_neg_cancel,MvPolynomial.translate_zero,AlgHom.id_apply,
      ordinary_monomial,map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one,one_mul]; exact Rect.refl _
variable {ι Alt τ:Type*} [Finite σ] [DecidableEq σ] [Fintype τ]

lemma hasCert_pairing
    {L:τ → ℕ} {z:ι → σ → W p s K} {D bound:ℝ}
    {probe:ι → Alt → Matrix (Σ t,Mon σ (L t)) (Mon σ J) K}
    {first:Alt} {target:ι}
    (x:ι → σ → K)
    (R:ι → Alt → τ → Mixed σ s K)
    (B:τ → Mixed σ s K)
    (Ω:ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m,C (probe i ℓ ⟨t,I⟩ m) =
      (R i ℓ t*ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t,WittDeg p D (B t))
    (hL : ∀ t,(B t).totalDegree+J ≤ L t)
    (hΩ : ∀ i ℓ,Rect (z i) d J (∑ t,R i ℓ t*ordShift (x i) (B t)) (Ω i))
    (hn:Normalizes (z target) d J (x target) (Ω target))
    (hbound:D+d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G:Matrix (Mon σ J) (Σ t,Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1*V m).coeff r.2.val
  have product (i:ι) (ℓ:Alt) (m k:Mon σ J) :
      Jet (z i) d
        ((G*(probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i*ordShift (x i) (V m)).coeff k.val) := by
    have hb (t:τ) : (B t*V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t*V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.property)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply,coeff_monomial_apply,Mon.val_injective.eq_iff]
      using hv m k.val k.property

end OAI.ABC.Split

namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt OAI.ABC.Count Residual MvPolynomial
variable {σ:Type} {E:ℕ}

def digitW (p s:ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))

def powers (p s:ℕ) (ε:ℝ) (T:ℕ) (i:Fin E) : ℕ :=
  p^(s - 1)*quota ε T i
variable (p s:ℕ) [Fact p.Prime]

def inputs (F:Form σ E) (ℓ:Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))
variable {p s}

def common (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0),digitW p s (F.a 1)] f

def rep [NeZero s] (F:Form σ E) (ε ρ:ℝ) (T:ℕ) (f:WP (Fin 2) s (ZMod p)) (ℓ:Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ*(T*(p:ℝ)^(s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))

end OAI.ABC.Rational.Representatives

namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R S:Type*} [CommRing R] [CommRing S]
variable {v:σ → ℝ} {w:τ → ℝ} {d:ℝ}

lemma wt_nonneg (p:ℕ) (i:σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _

lemma one_le_wt (p:ℕ) [Fact p.Prime] (i:σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)

section
variable [Algebra R S]
variable {i:σ} {f:WP σ s R} {v':σ × Fin s → ℝ}
variable {x:σ → W p s (MvPolynomial τ S)}

lemma WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

protected lemma WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl

protected lemma Deg.waeval (hf:Deg v' d f)
    (hx : ∀ i j,Deg w (v' (i,j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

lemma Deg.waeval_scaled (hf:Deg (scaledWt p v) d f)
    (hx : ∀ i,WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

lemma Deg.waeval_wt (hf:Deg (wt p) d f)
    (hx : ∀ i,WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j

protected lemma WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl

protected lemma Low.waeval (hf:Low v' d f)
    (hx : ∀ i j,Low w (v' (i,j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

lemma Low.waeval_scaled (hf:Low (scaledWt p v) d f)
    (hx : ∀ i,WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx

lemma WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl

protected lemma WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl

protected lemma Homog.waeval (hf:Homog v' d f)
    (hx : ∀ i j,Homog w (v' (i,j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

lemma Homog.waeval_scaled (hf:Homog (scaledWt p v) d f)
    (hx : ∀ i,WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx

lemma Homog.waeval_wt (hf:Homog (wt p) d f)
    (hx : ∀ i,WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j

protected lemma WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

lemma Deg.waeval_energy (hf:Deg (energy p) d f)
    (hx : ∀ i,WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

end
variable [Fact p.Prime] {f:WP σ s R}

protected lemma Deg.shift (hf:Deg (wt p) d f) (z:σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx

lemma Deg.shift_scaled (hf:Deg (scaledWt p v) d f)
    (hv : ∀ i,0 ≤ v i) (z:σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled

end OAI.ABC.Witt

namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K:Type*} [Field K] {s:ℕ} [NeZero s]

def Encoded (p:ℕ) [Fact p.Prime] (d:ℝ) (J:ℕ)
    (h:MvPolynomial σ K) (wd:ℝ) (td:ℕ) (Φ:Mixed σ s K) : Prop :=
  ∃ B:Mixed σ s K,WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z:σ → W p s K,Rect z d J
      (ordShift (center z) (ordinary h*B)) (ordShift (center z) Φ)
variable {p:ℕ} [Fact p.Prime] {h:MvPolynomial σ K} {d wd:ℝ} {J td:ℕ}
  {Φ Φ':Mixed σ s K}

lemma Encoded.of_rect_zero
    (hΦ : ∀ z:σ → W p s K,Rect z d J (ordShift (center z) Φ) 0) :
    Encoded p d J h wd td Φ :=
  ⟨0, .zero,by simp,fun z => by rw [mul_zero,map_zero]; exact (hΦ z).symm⟩

lemma Encoded.zero:Encoded p d J h wd td (0:Mixed σ s K) :=
  Encoded.of_rect_zero fun _ => by rw [map_zero]; exact Rect.refl _

lemma Encoded.add (hΦ:Encoded p d J h wd td Φ)
    (hΦ':Encoded p d J h wd td Φ') :
    Encoded p d J h wd td (Φ+Φ') := by
  obtain ⟨B,hw,ht,hz⟩ := hΦ
  obtain ⟨B',hw',ht',hz'⟩ := hΦ'
  refine ⟨B+B',hw.add hw',(totalDegree_add ..).trans (max_le ht ht'),fun z => ?_⟩
  rw [mul_add,map_add,map_add]
  exact (hz z).add (hz' z)

lemma Encoded.sum {ι:Type*} {t:Finset ι} {a:ι → Mixed σ s K}
    (ha : ∀ i ∈ t,Encoded p d J h wd td (a i)) :
    Encoded p d J h wd td (∑ i ∈ t,a i) :=
  Finset.sum_induction _ _ (fun _ _ => Encoded.add) Encoded.zero ha
variable [CharP K p]

lemma encoded_term {m:WP σ s K} {w:ℝ} {r:MvPolynomial σ K}
    (hd:d < P p s*(J+1))
    (hm:Deg (wt p) w m)
    (hw:w+P p s*(2*J) ≤ wd)
    (hr:r.totalDegree ≤ td)
    (hdiv : ∀ k:σ →₀ ℕ,k.degree ≤ 2*J → h ∣ hasse k (h*r)) :
    Encoded p d J h wd td (C (m*aeval (basePow p s) (h*r))) := by
  rw [map_mul,taylor,Finset.mul_sum]
  refine Encoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree (2*J) with hk' | hk'
  · obtain ⟨q,hq⟩ := hdiv k hk'
    rw [hq,map_mul,mul_left_comm,mul_assoc]
    refine ⟨_, ?_, ?_,fun _ => .refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine Encoded.of_rect_zero fun z => ?_
    rw [map_mul]
    refine ((rect_displacement z hd hk').mul_left _).trans ?_
    rw [mul_zero]; exact Rect.refl _

lemma encoded_residual [Fintype σ]
    {M E:ℝ} {a:MvPolynomial σ K} {R:WP σ s K}
    (hd:d < P p s*(J+1))
    (hM:Deg (wt p) (M*P p s) R)
    (hE:Deg (energy p) E R)
    (ht:a.totalDegree+M ≤ (td:ℝ))
    (hw:E+Fintype.card σ*P p s+P p s*(2*J) ≤ wd)
    (hdiv : ∀ (q:MvPolynomial σ K) (k:σ →₀ ℕ),k.degree ≤ 2*J →
      h ∣ hasse k (h*a*q)) :
    Encoded p d J h wd td (C (aeval (basePow p s) (h*a)*R)) := by
  rw [R.as_sum,Finset.mul_sum,map_sum]
  refine Encoded.sum fun m hm => ?_
  have wn (i:σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i:σ) (j:Fin s) (hj:j ≠ 0) :
      wt p (i,j) ≤ energy p (i,j) := by
    have hj':1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k,r,hr,hk,heq⟩ := factor_base (P := p^(s-1))
    (pow_pos (Fact.out:p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (R.coeff m)
  rw [heq]
  change Encoded _ _ _ _ _ _ (C (_*(_*aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul,mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine encoded_term hd (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk':(k.degree:ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht':(a.totalDegree:ℝ)+k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)

end OAI.ABC.Split

namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt OAI.ABC.Count Vanishing Residual MvPolynomial
variable {p s T:ℕ} {ε ρ:ℝ} {σ:Type} {E:ℕ}

private lemma powers_le (h:s*ρ ≤ ε/2) (i:Fin E) :
    let D := T*(p:ℝ)^(s - 1)
    (powers p s ε T i:ℝ) ≤
      max 0 ((((powIdx i:ℝ) - 1)/2 - (3/2)*ε*powIdx i)*D -
        (powIdx i*(s:ℝ))*(ρ*D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i:ℝ) - 1)/2 - 2*ε*powIdx i
  by_cases hrate:0 ≤ T*rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ (p:ℝ)^(s - 1)*(T*rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate*D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i*D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one),mul_zero,Nat.cast_zero]
    exact le_max_left _ _
variable [Fact p.Prime]

lemma common_eval (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) (z:σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0),eval z (F.a 1)] f := by
  have hd (g:MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW,RingHom.comp_apply,map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common,algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _,hd _⟩) _
section
variable [NeZero s]

private lemma base_digitW_pow (g:MvPolynomial σ ℤ) :
    W.base (digitW p s g)^(p^(s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h:q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q,iterateFrobenius_def,digitW,evalU]
  rw [← h]
  simp [q,iterateFrobenius_def]
end
private lemma adapted_eq (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) (ℓ:Fin 3) :
    waeval ![
        (∏ i,digitW p s (F.g ℓ i)^powIdx i)+digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he:(∏ i,digitW p s (F.g ℓ i)^powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull,he,fromDir_corrected]
  rfl

section
variable [NeZero s]
lemma jet_rep (stability:StabilityLemma)
    (F:Form σ E) (hp:E < p) (h:s*ρ ≤ ε/2)
    {f:WP (Fin 2) s (ZMod p)}
    (hf:TargetGood (p := p) ε (T*(p:ℝ)^(s - 1)) fromDir f)
    (ℓ:Fin 3) (z:σ → W p s (ZMod p))
    (hz:WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ*(T*(p:ℝ)^(s - 1)))
      (common F f)
      ((∏ i,evalU p s (F.g ℓ i)^quota ε T i)*rep F ε ρ T f ℓ) := by
  have eq (i:Fin E) :
      evalU p s (F.g ℓ i)^quota ε T i =
        (W.base (digitW p s (F.g ℓ i)))^powers p s ε T i := by
    rw [powers,pow_mul,base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ,rep,inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i:Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)

end
end OAI.ABC.Rational.Representatives

namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {R:Type*} [CommRing R]
  {f:WP (Fin 2) s R} {d:ℝ}

lemma slotwise_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (i:Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1:ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx

lemma deg_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (hf:Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg

lemma homog_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (hf:Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)

lemma energy_pull [CharP R p] (c:Matrix (Fin 2) (Fin 2) (W p s R))
    (hf:Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx

end OAI.ABC.Count

namespace OAI.ABC.Residual
open OAI.ABC.Witt OAI.ABC.Count
variable {p s:ℕ} {R ι:Type*} [CommRing R] [Fintype ι]
  {e:ι → ℕ} {f:WP (Fin 2) s R} {D:ℝ}

lemma deg_cheaper {x y d:ℝ}
    (hy:0 ≤ y) (hx:x ≤ y)
    (hf:Deg (wt p) D f) (hf':Low (xWt p) d f) :
    Deg (scaledWt p ![x,y]) (y*D - (y - x)*d) f := by
  rw [show scaledWt p (s := s) ![x,y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i,j⟩
      fin_cases i <;> simp [scaledWt,xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))
variable [Fact p.Prime]

lemma deg_formal {g:ι → ℝ} {x y:ℝ}
    (hf:Deg (scaledWt p ![x,y]) D f)
    (hg : ∑ i,e i*g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_,WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _

lemma deg_formal_energy [CharP R p]
    (hf:Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_,WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _
variable [NeZero s]

lemma deg_residual_cheaper {g:ι → ℝ} {x y d c:ℝ}
    (hy:0 ≤ y) (hx:x ≤ y) (hc:x ≤ c)
    (hf:Deg (wt p) D f) (hf':Low (xWt p) d f)
    (hg : ∑ i,e i*g i ≤ x) (r:ℝ) (b:ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y*D - (y - x)*d+(c - x)*r - ∑ i,b i*g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _

lemma deg_residual_energy [CharP R p]
    (hf:Deg (energy p) D f) (r:ℝ) (b:ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base,energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b

end OAI.ABC.Residual

namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count
section
variable {p s:ℕ} [Fact p.Prime] {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}

private lemma degree_left {τ:Type} (w:τ → ℝ) (x:W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul,W.slot_map]
  have h:Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl

lemma deg_extract {ι:Type} {f:WP ι s R} (hf:Deg (wt p) d f)
    (u:W p s (MvPolynomial σ R)) (δ:ι → W p s (MvPolynomial σ R)) (m:σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1:ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul,W.slot_map,slot_wx,rename_X]
  exact Deg.X le_rfl

lemma deg_affine (hf:Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx,WDeg.one.mono zero_le_one⟩)
variable {w:σ → ℝ}
end
section
variable {p s:ℕ} {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}
variable {w:σ → ℝ}
lemma low_waeval (hf:Low (xWt p) d f) (hw : ∀ i,0 ≤ w i)
    {x:Fin 2 → W p s (MvPolynomial σ R)} (hx:WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h:i = 0
  · subst i
    simpa [xWt,wt] using hx j
  · rw [xWt,if_neg h]
    exact Low.any hw

end
section
variable {p s:ℕ} [Fact p.Prime] {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}
variable {w:σ → ℝ}
private lemma low_left {τ:Type} {x:W p s (MvPolynomial σ R)}
    {v:τ → ℝ} (hx:WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl

section
variable {u:W p s (MvPolynomial σ R)} {δ:Fin 2 → W p s (MvPolynomial σ R)}
variable {m:σ →₀ ℕ}

lemma low_extract (hf:Low (xWt p) d f) (hw : ∀ i,0 ≤ w i)
    (hδ:WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i,0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1:ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul,W.slot_map,slot_wx,rename_X]
  exact Low.X (by simp [xWt,wt])
variable [NeZero s] [CharP R p]

private lemma low_product_waeval {e:ℕ} (he:0 < e) (hep:e < p)
    (hf:Low xBase d (powX p e f)) (hw : ∀ i,0 ≤ w i)
    {x:Fin 2 → W p s (MvPolynomial σ R)} {g z Δ:W p s (MvPolynomial σ R)}
    (hx:x 0 = g^e*z+Δ) (hg:Low w 1 (W.base g)) (hΔ:WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e*z+Δ,x 1] from funext (Fin.forall_fin_two.mpr ⟨hx,rfl⟩)]
  exact stability hw he hep hf hg hΔ

lemma low_powX_extract {e:ℕ} (he:0 < e) (hep:e < p)
    (hf:Low xBase d (powX p e f)) (hw : ∀ i,0 ≤ w i) (hδ:WLow w 1 (δ 0)) :
    Low xBase (d - e*s*Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes:0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i,0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX,waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero,map_pow,mul_comm]
  · rw [W.base_map,base_wx,rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)

end
variable [NeZero s] {ε D L:ℝ}
variable (p) in
def WithLoss (ε D L:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e:ℕ,0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)

lemma start_loss (hf:Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1,fun e he _ => by rw [mul_zero,sub_zero]; exact hf.2 e he⟩

lemma end_loss (hf:WithLoss p ε D L f)
    (hL:0 ≤ L) (h:2*(s:ℝ)*L ≤ ε*D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_,fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs:1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h,hL,mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]
variable [CharP R p]

lemma loss_extract (hf:WithLoss p ε D L f) (hw : ∀ i,0 ≤ w i)
    (u:W p s (MvPolynomial σ R)) {δ:Fin 2 → W p s (MvPolynomial σ R)}
    (hδ:WLow w 1 (δ 0)) (m:σ →₀ ℕ) :
    WithLoss p ε D (L+Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ

lemma loss_slice (hf:WithLoss p ε D L f) (n:Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n

lemma loss_pull_extract {c:Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d:Matrix (Fin 2) (Fin 2) (W p s R),c*d = 1)
    (hf:WithLoss p ε D L (pull c f)) (hw : ∀ i,0 ≤ w i)
    (u:W p s (MvPolynomial σ R)) {δ:Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i,WLow w 1 (δ i)) (m:σ →₀ ℕ) :
    WithLoss p ε D (L+Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d,hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη:(c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,hd,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i)*δ i)
  rw [← zero_add (1:ℝ)]
  exact WLow.map_C.mul (hδ i)

lemma loss_pull_scaledDiff {c:Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d:Matrix (Fin 2) (Fin 2) (W p s R),c*d = 1)
    (hf:WithLoss p ε D 0 (pull c f))
    (v:W p s R) (n:Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx,WLow.zero⟩

end
end OAI.ABC.Vanishing

namespace OAI.ABC.Witt
open MvPolynomial
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}

private lemma expandW_monomial_scaled
    (m:σ →₀ ℕ) (r:W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq,map_mul,expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod,map_prod,map_pow,expandW_X,
    Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _

section
variable {f:MvPolynomial σ (W p s R)}

lemma Deg.expandW_scaled (hf:Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f,map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)

end
end
section
variable {p s:ℕ} {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
private lemma scaledWt_one:scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]

end
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
section
variable {f:MvPolynomial σ (W p s R)}
protected lemma Deg.expandW (hf:Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled

end

protected lemma WEnergy.expandW [CharP R p] (f:MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul,expandW_X]; exact hf.mul WEnergy.wx
end
section
variable {p s:ℕ} {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
lemma Deg.to_energy [NeZero s] {f:WP σ s R} (hf:Deg (wt p) d f) :
    Deg (energy p) (((s:ℝ) - 1)*d) f := by
  have hs:0 ≤ (s:ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt

end
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
lemma WLow.expandW_shift_sub (f:MvPolynomial σ (W p s R))
    (z:σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C,W.algHom_map_C,algebraMap_eq,eval_C,sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,expandW_X,map_mul,map_shift_wx,map_mul,eval_X,map_mul,
      mul_add,add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1:ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1:ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx

lemma WLow.expandW_shift {f:MvPolynomial σ (W p s R)}
    {z:σ → W p s R} (h:eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z
variable {z:σ → W p s R} {F:τ → MvPolynomial σ (W p s R)}
  {f g:WP τ s R}

end
end OAI.ABC.Witt

namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R:Type*} [CommRing R] {p s:ℕ} [Fact p.Prime]

lemma exists_jet_rep (z:σ → W p s R) (d:ℝ) (f:WP σ s R) :
    ∃ g,Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m:σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)),Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg,coeff_keep,if_pos (show P m from hm)]
variable {z:σ → W p s R} {d:ℝ} {f:WP σ s R}

lemma jet_pow_zero (hf:waeval z f = 0) {n:ℕ} (hn:d < n) :
    Jet z d (f^n) 0 := by
  rw [Jet,sub_zero,map_pow]
  have hl:Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm':m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq,constantCoeff_shift,hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one,Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)

lemma exists_jet_inverse (hf:IsUnit (waeval z f)) (d:ℝ) :
    ∃ g,Deg (wt p) d g ∧ Jet z d (f*g) 1 := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n,hn⟩ := exists_nat_gt d
  let r := 1 - f*C a
  have hr:waeval z r = 0 := by simp [r,ha]
  obtain ⟨g,hdeg,hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n,r^i)
  refine ⟨g,hdeg,(hg.mul_left f).trans ?_⟩
  rw [← mul_assoc,show f*C a = 1 - r by rw [sub_sub_cancel],mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)

end OAI.ABC.Witt

namespace OAI.ABC.Witt
open MvPolynomial
section
variable {σ R:Type*} [CommRing R] {p s:ℕ}
variable {f g:WP σ s R} {d:ℝ}
private lemma scaledWt_one_translate:scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]

end
section
variable {σ R:Type*} [CommRing R] {p s:ℕ} [Fact p.Prime]
variable {f g:WP σ s R} {d:ℝ}
section
variable {v:σ → ℝ}

private lemma coadd_aux (i:σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map,slot_wx,rename_X] <;> exact Homog.X rfl

lemma Deg.coadd_scaled (hf:Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg

lemma Low.coadd_scaled (hf:Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low

lemma Homog.coadd_scaled (hf:Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i

lemma Deg.invDeriv_scaled (hf:Deg (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

lemma Low.invDeriv_scaled (hf:Low (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

lemma Homog.invDeriv_scaled (hf:Homog (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

end

protected lemma Deg.invDeriv (hf:Deg (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m

protected lemma Low.invDeriv (hf:Low (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m

end
end OAI.ABC.Witt

namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
section
variable {p s:ℕ} [Fact p.Prime]
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}

lemma homog_pow (hf:Homog (wt p) D f) (e:ℕ) :
    Homog (powWt p e) (e*D) (powX p e f) := by
  have h0:WHomog (powWt p e) 1
      (wx 0:W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul,slot_wx]
    exact Homog.X (by simp [powWt,wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_wx]
    exact Homog.X (by simp [powWt])

lemma low_pow (hf:Low (xWt p) D f) (e:ℕ) :
    Low (xWt p) (e*D) (powX p e f) := by
  have h0:WLow (xWt p) 1
      (wx 0:W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul,slot_wx]
    exact Low.X (by simp [xWt,wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt,wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_wx]
    exact Low.X (by simp [xWt])
variable [CharP R p]

lemma energy_pow (hf:Deg (energy p) D f) (e:ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e,WEnergy.wx⟩)
variable [NeZero s]
end
section
variable {p s:ℕ}
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}
variable [CharP R p]
variable [NeZero s]
lemma xBase_eq (m:Exps s) :
    Finsupp.weight xBase m = (m (0,0) : ℝ) := by
  have hw:(xBase:Slot s → ℝ) = Pi.single (0,0) 1 := by
    ext i; simp [xBase,Pi.single_apply]
  rw [hw,Finsupp.weight_single_index,nsmul_eq_mul,mul_one]

end
section
variable {p s:ℕ} [Fact p.Prime]
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}
variable [CharP R p]
variable [NeZero s]
lemma strong_of_vanish (hε:0 < ε) (hD:0 ≤ D)
    (hd:Homog (wt p) D f) (henergy:Deg (energy p) L f)
    (h : ∀ e m,Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he:0 < e) (m) (hm:m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e*target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0,0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he,homog_pow hd e m hm,energy_pow henergy e m hm,hbad⟩)
  have hx:Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx,fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he':e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [if_neg he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm,hbad⟩
universe u

lemma recipe {K:ℝ} {T:ℕ}
    (hD:D = T*(p:ℝ)^(s-1)) (hscale:120*K ≤ (ε*Real.log s)^2)
    (hs:2 ≤ s) (hT:s^6 ≤ T) (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K) :
    ∃ (U:Finset (Fin 2 × Fin s →₀ ℕ)) (B:Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K*B.card < U.card ∧
      (∀ m ∈ U,Finsupp.weight (wt p) m = D) ∧
      ∀ {R:Type u} [CommRing R] [CharP R p] (f:WP (Fin 2) s R),f.support ⊆ U →
        ∀ c:Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B,(powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T*p^(s-1)
  have hDd:D = (d:ℝ) := by simp [d,hD]
  rw [hDd]
  have hd:s^2*p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega:0 < s) (by decide:2 ≤ 6)).trans hT)
  obtain ⟨L,U,B,hcount,hU,hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U,B,hcount,fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e,m) ((hB e m).mp hbad)

end
end OAI.ABC.Count

namespace OAI.ABC.Vanishing
open OAI.ABC.Witt OAI.ABC.Count MvPolynomial

section Powers
variable {p s:ℕ} [Fact p.Prime] [NeZero s] {R ι:Type*} [CommRing R]
variable {ε D:ℝ} {f:WP (Fin 2) s R}

lemma DirGood.pow (hf:DirGood p ε D f) (n:ℕ) : DirGood p ε (n*D) (f^n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm,map_pow]
  exact (hf.2 e he hep).pow n

lemma TargetGood.pow {c:ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf:TargetGood ε D c f) (n:ℕ) :
    TargetGood ε (n*D) c (f^n) :=
  ⟨hf.1.pow n,fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩

end Powers

lemma target_of_aux_bad (aux:AuxBound) (bad:Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D:ℝ := T₀*P
  obtain ⟨f₀,hne,hd,hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c
  obtain ⟨n,hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd':Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i:WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S,hcard,hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S,hcard, ?_⟩
  intro x y hy hxy
  obtain ⟨v,hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z:Unit → W p s K := fun _ => v*x
  have hr:x.slot 0/y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm,hv,one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low,OnSupp,mem_support_iff,not_forall,not_le] at hnot
  obtain ⟨m,hm,hw⟩ := hnot
  let f₁ := scaledDiff v m f
  have htarget:waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood:TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _,fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)
  rintro T ⟨k,rfl⟩
  refine ⟨f₁^k, ?_, ?_⟩
  · rw [mul_comm T₀,Nat.cast_mul,mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget

end OAI.ABC.Vanishing

namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt Residual Vanishing OAI.ABC.Count MvPolynomial
variable {σ:Type} {E:ℕ}
variable (F:Form σ E)

private def rate (ℓ:Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

private lemma rate_le (ℓ:Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl

private lemma k_le_rate (ℓ:Fin 3) :
    ∑ i,powIdx i*(F.n ℓ i:ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ

private lemma deg_a (ℓ:Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _

private lemma deg_discrepancy (ℓ:Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate,if_neg (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero

private lemma mu_eq (ℓ:Fin 3) (ε:ℝ) :
    F.mu ε ℓ = F.K - ((F.K:ℝ) - rate F ℓ)*(1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring
variable {p s:ℕ} [Fact p.Prime]

private lemma deg_digitW {a:MvPolynomial σ ℤ} {d:ℝ} (ha:Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW

private lemma deg_inputs (ℓ:Fin 3) (i:Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j:ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)

private lemma energy_digitW (a:MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _

private lemma energy_inputs (ℓ:Fin 3) (i:Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _
variable [NeZero s] {f:WP (Fin 2) s (ZMod p)} {ε ρ:ℝ} {T:ℕ}

lemma deg_rep (ℓ:Fin 3)
    (hf:Deg (wt p) (T*(p:ℝ)^(s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf':Low (xWt p) ((1/2 - ε)*(T*(p:ℝ)^(s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ*T - ∑ i,(quota ε T i:ℝ)*F.n ℓ i) *
      (p:ℝ)^(s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq,sub_mul,Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers,Nat.cast_mul,Nat.cast_pow]
    ring

lemma energy_rep (ℓ:Fin 3)
    (hf:Deg (wt p) (T*(p:ℝ)^(s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s:ℝ) - 1)*(T*(p:ℝ)^(s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)

end OAI.ABC.Rational.Representatives

namespace OAI.ABC.Rational
open OAI.ABC.Witt MvPolynomial Split
variable {σ:Type} {p s:ℕ} [Fact p.Prime] [NeZero s]

private lemma encoded_prod [Fintype σ] {K τ:Type} [Field K] [CharP K p] [Fintype τ]
    {g:τ → MvPolynomial σ K} {b n:τ → ℕ} {R:WP σ s K}
    {J:ℕ} {d M E wd:ℝ}
    (hg : ∀ e,(g e).totalDegree ≤ n e)
    (hd:d < P p s*(J+1))
    (hM:Deg (wt p) ((M - ∑ e,(b e:ℝ)*n e)*P p s) R)
    (hE:Deg (energy p) E R)
    (hw:E+Fintype.card σ*P p s+P p s*(2*J) ≤ wd) :
    let b' (e:τ) := b e - 2*J
    let H:ℕ := ∑ e,b' e*n e
    Encoded p d J (∏ e,g e^b' e) wd ⌈M - H⌉₊
      (C ((∏ e,aeval (basePow p s) (g e)^b e)*R)) := by
  intro b' H
  let h := ∏ e,g e^b' e
  let a := ∏ e,g e^(b e - b' e)
  have hb (e:τ) : b' e ≤ b e := Nat.sub_le ..
  have ha:h*a = ∏ e,g e^b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add,Nat.add_sub_cancel' (hb _)]
  have ht:H+a.totalDegree ≤ ∑ e,b e*n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul,Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht':(H:ℝ)+a.totalDegree ≤ ∑ e,(b e:ℝ)*n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk

private lemma evalU_eq (q:MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl
variable {ι:Type} {E T:ℕ} {F:Form σ E} {ε ρ:ℝ}
  {z:ι → σ → ℤ} {iStar:ι}

private lemma factors [Fintype σ]
    (res:HasResidual p s F ε ρ T z iStar)
    (hρ:ρ ≤ 1) (hf:Fintype.card σ ≤ T) :
    let J := ⌊ρ*T⌋₊
    let D := T*P p s
    let zw (i:ι) (j:σ) : W p s (ZMod p) := z i j
    ∃ Φ:WP σ s (ZMod p),waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B:Mixed σ s (ZMod p),
        WittDeg p ((s+2)*D) B ∧
        B.totalDegree+J ≤ F.L ε T J ℓ ∧
        ∀ i,Rect (zw i) (ρ*D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))*B))
          (C Φ) := by
  intro J D zw
  have hp:0 < P p s := P_pos
  have hd:ρ*D < P p s*(J+1) := by
    unfold D
    rw [← mul_assoc,mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ:J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw:((s:ℝ) - 1)*D+Fintype.card σ*P p s+P p s*(2*J) ≤
      (s+2)*D := by
    calc
      _ ≤ ((s:ℝ) - 1)*D+T*P p s+P p s*(2*T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ,hΦ,hall⟩ := res
  refine ⟨Φ,hΦ,fun ℓ => ?_⟩
  obtain ⟨R,hM,hE,hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e:Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B,hW,ht,hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B,hW,Nat.add_le_add ht hJ,fun i => ?_⟩
  conv => enter [4,2,1,2]; simp only [Form.h,map_prod,map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm

private lemma pair_cast (u:σ → ℤ) (h:MvPolynomial σ ℤ)
    (I m:σ →₀ ℕ) :
    let zw (j:σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((MvPolynomial.translate u (h*monomial I 1)).coeff m)) =
      (ordShift x (ordinary h')*ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx:Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply,Int.coe_castRingHom,x,center,zw,map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary,map_translate,hx,ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))),map_monomial,map_one,
    map_mul ordinary,ordinary_monomial,map_one,map_mul]

private lemma degree_slack {n D ρ:ℝ} (hn:3 ≤ n) (hρ:ρ ≤ 1) (hD:0 ≤ D) :
    (n+2)*D+ρ*D ≤ n^2*D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD

lemma splitLemma:SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ,hΦ,hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A,ha,hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ*D)
  let x (i:ι) := center fun j => (z i j:W p s (ZMod p))
  let H (ℓ:Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply,Form.S_apply]
    by_cases h:t = ℓ
    · rw [if_pos h,if_pos h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [if_neg h,if_neg h,zero_mul,coeff_zero_apply,Int.cast_zero,map_zero]
  · intro i ℓ
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)

end OAI.ABC.Rational

namespace OAI.ABC.Zero
open OAI.ABC.Witt
variable {σ K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
variable {S:Set (σ → W p s K)} {f:WP σ s K} {d r:ℝ}

structure Good (S:Set (σ → W p s K)) (d r:ℝ) (f:WP σ s K) : Prop where
  ne:f ≠ 0
  deg:Deg (wt p) d f
  low : ∀ z ∈ S,Low (wt p) r (shift z f)

lemma Good.mono (hf:Good S d r f) {d' r':ℝ} (hd:d ≤ d') (hr:r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne,hf.deg.mono hd,fun z hz => (hf.low z hz).mono hr⟩

lemma Good.pow (hf:Good S d r f) (n:ℕ) : Good S (n*d) (n*r) (f^n) :=
  ⟨pow_ne_zero _ hf.ne,hf.deg.pow n,by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩

lemma Good.root [CharP K p] (hf:Good S (p*d) (p*r) (f^p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne,hf.deg.of_frobenius,fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius

section
variable (i:σ) (k:Fin s)

private lemma degD (hf:Deg (wt p) d f) (n:ℕ) :
    Deg (wt p) (d - n*((p:ℝ)^Fin.val (k:Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single,wt] using ih.invDeriv (Finsupp.single (i,k) 1)

private lemma degD' (hf:Deg (wt p) d f) (n:ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))

private lemma lowD {z:σ → W p s K} (hf:Low (wt p) r (shift z f)) (n:ℕ) :
    Low (wt p) (r - n*((p:ℝ)^Fin.val (k:Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul, ← sub_sub,
      D_apply,shift_invDeriv]
    simpa [Finsupp.weight_single,wt] using ih.invDeriv (Finsupp.single (i,k) 1)

private lemma preserve {j:σ} {l:Fin s} (hf:D p j l f = 0) (n:ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f,hf]
  exact Function.iterate_fixed (map_zero _) _

private lemma lastD (hf:f ≠ 0) {a:ℕ} (ha:(D p i k)^[a] f = 0) :
    ∃ n < a,(D p i k)^[n] f ≠ 0 ∧ ∀ m > n,(D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz:(D p i k)^[a] f = 0
    · obtain ⟨n,hn,h⟩ := ih hz
      exact ⟨n,by omega,h⟩
    refine ⟨a,by omega,hz, ?_⟩
    intro m hm
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply,ha]
    exact Function.iterate_fixed (map_zero _) _

private lemma vanishD {a:ℕ} (hf:Deg (wt p) (a*((p:ℝ)^Fin.val (k:Fin s))) f) :
    (D p i k)^[a+1] f = 0 := by
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a+1))
  rw [sub_neg]
  gcongr
  simp

end
variable [CharP K p] {k l:Fin s} {a:ℕ}

lemma eliminate (hkl:k.val = l.val+1) (i:σ)
    (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) r f) :
    ∃ g,Good S (jump a*((p:ℝ)^Fin.val (k:Fin s))) (r - a*((p:ℝ)^Fin.val (l:Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j,D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n,hn,hne,hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y:Fin (n+1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne',hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det,⟨hne', ?_, ?_⟩,hz, ?_⟩
  · have hM (x y:Fin (n+1)) : Deg (wt p) (a*((p:ℝ)^Fin.val (k:Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      jump,Nat.cast_mul,mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

lemma double_le_jump (a:ℕ) : a+a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma eliminate_set (hkl:k.val = l.val+1)
    (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) r f) (t:Finset σ) :
    ∃ g,Good S (jump^[t.card] a*((p:ℝ)^Fin.val (k:Fin s))) (r - jump^[t.card] a*((p:ℝ)^Fin.val (l:Fin s))) g ∧
      ∀ i ∈ t,D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f,hf.mono le_rfl (sub_le_self _ (by positivity)),by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g,hg,hkill⟩ := ih
    obtain ⟨q,hq,hqi,hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit,Function.iterate_succ_apply']
    refine ⟨q,hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

lemma double_iterate_le_rise (n a:ℕ) : 2*jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)

lemma eliminate_all [Fintype σ] (hkl:k.val = l.val+1)
    (ha:rise (Fintype.card σ) a ≤ p) (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) ((p:ℝ)^Fin.val (k:Fin s)) f) :
    ∃ g,Good S (rise (Fintype.card σ) a*((p:ℝ)^Fin.val (k:Fin s))) (((Fintype.card σ)+1:ℝ)*((p:ℝ)^Fin.val (k:Fin s))) g ∧
      ∀ i,D p i k g = 0 := by
  obtain ⟨q,hq,hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_,(hq.pow (2*((Fintype.card σ)+1))).mono ?_ ?_, ?_⟩
  · simp [rise,mul_assoc]
  · rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add_one,mul_comm 2,mul_assoc]
    gcongr
    rw [mul_sub,two_mul (((p:ℝ)^Fin.val (k:Fin s))),le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc,hkl,pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow,hkill i (Finset.mem_univ i),smul_zero,smul_zero]
variable [NeZero s]

lemma kill_base (hf:Good S d r f) (h : ∀ i,D p i k f = 0) (t:Finset σ) :
    ∃ g,Good S d (r - t.card*((p:ℝ)^Fin.val (k:Fin s))) g ∧
      (∀ i,D p i k g = 0) ∧ ∀ i ∈ t,D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f,by simpa,h,by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g,hg,htop,hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n,hn,hne,hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_,⟨hne,degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero,pow_zero,mul_one,Nat.cast_add_one,
        add_mul,one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n+1) (by omega)
      · exact preserve i 0 (hbase j h) n

lemma descend [PerfectRing K p] [Fintype σ] (hkl:k.val = l.val+1)
    (ha:rise (Fintype.card σ) a ≤ p) (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) ((p:ℝ)^Fin.val (k:Fin s)) f) :
    ∃ g,Good S (rise (Fintype.card σ) a*((p:ℝ)^Fin.val (l:Fin s))) ((p:ℝ)^Fin.val (l:Fin s)) g := by
  obtain ⟨q,hq,hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u,hu,_,hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g,rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ,add_mul,add_sub_cancel_left,one_mul,hkl,
    pow_succ',mul_left_comm] at hu
  exact ⟨g,hu.root⟩

end OAI.ABC.Zero

namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial

lemma solve {σ ι K:Type*} [Field K] [Fintype ι] {U:Finset (σ →₀ ℕ)}
    (h:Fintype.card ι < U.card) (ℓ:ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f,f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i,ℓ i f = 0 := by
  let b:Module.Basis U K _ := basisRestrictSupport K (U:Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U:Set (σ →₀ ℕ)))
  have hker:T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card,Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f,fun he => hne (Subtype.ext he),f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩

lemma auxBound:AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq:120*(1+(Fintype.card ι:ℝ)) ≤ (ε*Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U,B,hcard,hU,hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h:Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod,Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ:ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i,q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := solve h ℓ
  exact ⟨f,hf,fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i,⟨q,hq⟩)⟩

end OAI.ABC.Count

namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count Vanishing Representatives

private lemma low_inc {p s:ℕ} [Fact p.Prime]
    {σ:Type} {E:ℕ} (F:Form σ E) (ℓ:Fin 3)
    (z:σ → ℤ) (h:eval z (F.a 0)+eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd:eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW,RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd,Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm

lemma residual_of_stability (stability:StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_,fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩

end OAI.ABC.Rational

namespace OAI.ABC.Zero
open OAI.ABC.Witt Filter MvPolynomial
section
variable {σ K:Type*} [Fintype σ] [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]

private lemma le_jump_iter (n a:ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))

lemma le_rise_iter (b n a:ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega

lemma project {S:Set (σ → W p s K)} {f:WP σ s K}
    (k a:ℕ) (hk:k < s) (ha:(rise (Fintype.card σ))^[k] a < p)
    (hf:Good S (a*(p:ℝ)^k) ((p:ℝ)^k) f) :
    ∃ g:MvPolynomial σ K,g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S,eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero,mul_one] at hf
    obtain ⟨g,rfl,hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g,fun h => hf.ne (by rw [h,map_zero]),(deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift,waeval,aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q,hq⟩ := descend (k := ⟨_,hk⟩) (l := ⟨k,by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq

lemma projection:Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn,hd,fun _ h => h⟩

private lemma rise_one (a:ℕ) : 8*rise 1 a ≤ (8*a)^2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise,Function.iterate_one,jump]
    calc 8*(2*(1+1)*(((n+1)+1)*(n+1)))
      _ ≤ 8*(2*(1+1)*(((n+1)+(n+1))*(n+1))) := by
        gcongr
        omega
      _ = _ := by ring

private lemma rise_iter_one (a k:ℕ) :
    8*(rise 1)^[k] a ≤ (8*a)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ 2,pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
end
section
variable {σ K:Type*} [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private lemma root_bound [Unique σ] (f:MvPolynomial σ K) (hn:f ≠ 0) :
    ∃ T:Finset K,T.card ≤ f.totalDegree ∧
      ∀ x:σ → K,eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h:g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx

end
section
variable {σ K:Type*} [Fintype σ] [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
lemma badBound:BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g,hg,dg,hz⟩ := hp f hn hd
  obtain ⟨T,hT,hroot⟩ := root_bound g hg
  refine ⟨T,hT.trans (dg.trans ?_),fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0:ℕ) rfl)
  rw [Function.iterate_succ_apply',Nat.add_sub_cancel]
  have h : ∀ a,a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)

end
end OAI.ABC.Zero



namespace OAI.ABC

structure Seed (σ:Scale) where
  s:ℕ
  s_lo:10^6 ≤ s
  s_hi:s ≤ σ.S
  Axis:Type
  [axisFin:Fintype Axis]
  [axisDec:DecidableEq Axis]
  [axisNe:Nonempty Axis]
  Q:ℕ
  two_le_Q:2 ≤ Q
  power_two : ∃ l:ℕ,Q = 2^l
  card_le_Q:Fintype.card Axis ≤ Q
  n_mult:Q^2 ∣ σ.n
  k:ℝ
  k_lo:Real.exp (σ.S^225) ≤ k
  z:Fin σ.N → Axis → ℤ
  H:Fin σ.N → ℝ
  H_ge_sq : ∀ i,k^2 ≤ H i
  H_ge_log : ∀ i,k*Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j,i < j → σ.separation*H i ≤ H j
  small : ∀ i x, |(z i x:ℝ)| ≤ Real.exp (2*H i/k)

end OAI.ABC


namespace FermatCatalanBlocks.Focus.Frame

open Real
variable {X Y I:Type} {ν p:ℕ} [Fact p.Prime] [Fintype X]

def across (A:I → Matrix Y X (ZMod p)) : Matrix (I × Y) X (ZMod p) :=
  Matrix.of fun z => A z.1 z.2

def Split (a b:ℝ) (D:I → Fin ν → Matrix Y X (ZMod p)) : Prop :=
  ∀ j, ∃ C T:I → Matrix Y X (ZMod p),
    (∀ i,D i j = C i+T i) ∧ ((across C).rank:ℝ) ≤ exp a*Fintype.card X ∧
      ∀ i,((T i).rank:ℝ) ≤ exp b*Fintype.card X

end FermatCatalanBlocks.Focus.Frame

/- Polynomial paths for a single Witt column. Adapted from OpenAI's ABC/Decoder/OrbitProof, PacketOption and Parameter, revision 2c4c41bc (Apache 2.0). -/

namespace FermatCatalanBlocks.Column

open MvPolynomial OAI.ABC OAI.ABC.Witt

section
variable {p s:ℕ} [Fact p.Prime] {ι:Type}

abbrev Vec (p s:ℕ) (ι:Type) := W p s (MvPolynomial ι (ZMod p))

def Small (w:ι → ℝ) (n:ℕ) (x:Vec p s ι) :=
  ∀ j:Fin s,j.val < n → Low w ((p:ℝ)^j.val) (x.slot j)
section
variable {σ R:Type*} [CommSemiring R]

/-
The proof of `optionEquivRight_monomial` adapts `optionEquivLeft_monomial`
from Mathlib.Algebra.MvPolynomial.Equiv to the right-hand equivalence.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl,Johan Commelin,Mario Carneiro,Elias Judin
-/
lemma optionEquivRight_monomial (m:Option σ →₀ ℕ) (a:R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none,Option.elim_some,MvPolynomial.algebraMap_apply,Polynomial.algebraMap_eq,
      map_mul,map_pow,mul_assoc]
  · simp
  · intros; rw [pow_add]

lemma optionEquivRight_coeff_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (n:ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial,optionEquivLeft_monomial]
    by_cases h:j.some = m <;> by_cases h':j none = n <;>
      simp [coeff_monomial,Polynomial.coeff_monomial,h,h']
  | add f g hf hg =>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hf,hg]

lemma optionEquivRight_eval_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (x:R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e:(mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e,AlgHom.comp_apply,mapAlgHom_apply,coeff_map]
  simp

lemma optionEquivRight_taylor_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (x:R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x+X none) (fun j => X (some j))) f)).coeff m := by
  have e:(mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x+X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply,add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply,mapAlgHom_apply,coeff_map] at e
  exact e

lemma weight_option (w:σ → ℝ) (m:σ →₀ ℕ) (n:ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n+Finsupp.weight w m := by
  rw [Finsupp.weight_apply,Finsupp.sum_option_index,Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _

variable {w:σ → ℝ} {f:MvPolynomial (Option σ) R}

lemma option_degree_le {d:ℝ} (hf:Deg (fun i => Option.elim i 1 w) d f)
    {m:σ →₀ ℕ} {k:ℕ} (h:d ≤ k+Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr

lemma option_degree_coarse {d:ℕ} (hw : ∀ i,0 ≤ w i)
    (hf:Deg (fun i => Option.elim i 1 w) (d:ℝ) f) (m:σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))

lemma option_leading {d:ℝ} (hf:Deg (fun i => Option.elim i 1 w) d f)
    {m:σ →₀ ℕ} (hm:d ≤ Finsupp.weight w m) (x y:R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C,Polynomial.eval_C]

lemma option_tri [DecidableEq σ]
    {y:σ → MvPolynomial σ R} (z:σ → MvPolynomial (Option σ) R)
    (hz : ∀ i,Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i,aeval (fun j => Option.elim j (0:MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i,aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m:σ →₀ ℕ) (h:Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1:R))).coeff m = if n = m then 1 else 0 := by
  have hf:Deg w (Finsupp.weight w n) (monomial n (1:R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one,map_zero, ← AlgHom.comp_apply,comp_aeval,h1,h0,
    aeval_X_left_apply,coeff_monomial] using he

end

variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}

lemma Small.split (h:Small w n x) :
    ∃ u v,x = u+v ∧ WLow w 1 u ∧ W.Starts n v := by
  let u:Vec p s ι := ⟨fun j => if j.val < n then x.slot j else 0⟩
  let v:Vec p s ι := ⟨fun j => if j.val < n then 0 else x.slot j⟩
  refine ⟨u,v,?_,?_,fun j hj => by simp [v,hj]⟩
  · apply W.ext
    intro j
    have dis (i) : u.slot i = 0 ∨ v.slot i = 0 := by
      by_cases hi:i.val < n <;> simp [u,v,hi]
    rw [W.slot_add_of_disjoint u v dis]
    by_cases hj:j.val < n <;> simp [u,v,hj]
  · intro j
    rw [one_mul]
    by_cases hj:j.val < n
    · simpa [u,hj] using h j hj
    · simp [u,hj]

lemma low_plus (hx:WLow w 1 x) (hy:W.Starts n y) : Small w n (x+y) := by
  intro j hj
  rw [W.slot_add_of_starts x j (hy.mono hj.le),hy j hj,add_zero]
  simpa only [one_mul] using hx j

lemma Small.add (hx:Small w n x) (hy:Small w n y) : Small w n (x+y) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := hx.split
  obtain ⟨c,d,rfl,hc,hd⟩ := hy.split
  rw [add_add_add_comm]
  exact low_plus (ha.add hc) (hb.add hd)

lemma Small.step [NeZero s] (hy:Small w n y) (hw : ∀ i,0 ≤ w i)
    (hx:Low w 1 (W.base x)) : Small w (n+1) (x*y) := by
  let t:Vec p s ι := W.teich (W.base x)
  have h:W.Starts 1 (x-t) := W.starts_one_iff.mpr (by simp [t,W.base_teich])
  have ht:WLow w 1 (t*y) := by
    simpa only [add_zero] using (WLow.teich hx).mul (WLow.any (x := y) hw)
  obtain ⟨a,b,e,ha,hb⟩ := hy.split
  have hu:WLow w 1 ((x-t)*a) := by
    simpa only [zero_add] using (WLow.any (x := x-t) hw).mul ha
  have eq:x*y = t*y+(x-t)*a+(x-t)*b := by
    rw [add_assoc,← mul_add,← e,← add_mul,add_sub_cancel]
  rw [eq]
  apply low_plus (ht.add hu)
  rw [add_comm n]
  exact h.mul hb

abbrev Word (s:ℕ) := List (Fin s × ℤ)
abbrev Coord (s:ℕ) := Fin s × Fin s

variable {R S:Type} [CommRing R] [CommRing S]

def prior (i:Fin s) (u:Fin s → R) :=
  if h:i.val = 0 then 1 else u ⟨i.val-1,by omega⟩

def move (i:Fin s) (a:R) (u:Fin s → R) : Fin s → R :=
  fun j => if i = j then u j+a*prior i u else u j

@[simp] lemma prior_move (i:Fin s) (a:R) (u:Fin s → R) :
    prior i (move i a u) = prior i u := by
  unfold prior
  split
  · rfl
  · simp [move,Fin.ext_iff,show i.val ≠ i.val - 1 by omega]

lemma twice (i:Fin s) (a b:R) (u:Fin s → R) :
    move i a (move i b u) = move i (a+b) u := by
  funext j
  by_cases h:i = j
  · subst j
    change (if i = i then move i b u i+a*prior i (move i b u) else _) = _
    rw [prior_move]
    simp [move,add_mul,add_comm,add_left_comm]
  · simp [move,h]

@[simp] lemma move_zero (i:Fin s) (u:Fin s → R) : move i 0 u = u := by
  funext j
  simp [move]

def act (g:Word s) (a:R) (u:Fin s → R) :=
  g.foldr (fun t v => move t.1 (a*t.2) v) u

@[simp] lemma act_zero (g:Word s) (u:Fin s → R) : act g 0 u = u := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change move t.1 (0*(t.2:R)) (act g 0 u) = u
    rw [zero_mul,move_zero,ih]

def undo (g:Word s) (u:Fin s → R) :=
  g.foldl (fun v t => move t.1 (-t.2:R) v) u

lemma undo_act (g:Word s) (u:Fin s → R) : undo g (act g 1 u) = u := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change undo g (move t.1 (-t.2:R) (move t.1 (1*(t.2:R)) (act g 1 u))) = _
    rw [twice,one_mul,neg_add_cancel,move_zero,ih]

lemma map_move (f:R →+* S) (i:Fin s) (a:R) (u:Fin s → R) :
    f ∘ move i a u = move i (f a) (f ∘ u) := by
  have hp:f (prior i u) = prior i (f ∘ u) := by
    unfold prior
    split <;> simp
  funext j
  simp [move,apply_ite f,hp]

lemma map_act (f:R →+* S) (g:Word s) (a:R) (u:Fin s → R) :
    f ∘ act g a u = act g (f a) (f ∘ u) := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change f ∘ move t.1 (a*t.2) (act g a u) = move t.1 (f a*t.2) (act g (f a) (f ∘ u))
    rw [map_move,map_mul,map_intCast,ih]

lemma map_undo (f:R →+* S) (g:Word s) (u:Fin s → R) :
    f ∘ undo g u = undo g (f ∘ u) := by
  induction g generalizing u with
  | nil => rfl
  | cons t g ih =>
    change f ∘ undo g (move t.1 (-t.2:R) u) = undo g (move t.1 (-t.2:S) (f ∘ u))
    rw [ih,map_move,map_neg,map_intCast]

def Height (w:ι → ℝ) (u:Fin s → Vec p s ι) :=
  ∀ i,WDeg w (i.val+1) (u i)

def Order (w:ι → ℝ) (u:Fin s → Vec p s ι) :=
  ∀ i,Small w (i.val+1) (u i)

variable {u:Fin s → Vec p s ι}

lemma Height.move (hu:Height w u) (i:Fin s) (h:WDeg w 1 x) :
    Height w (Column.move i x u) := by
  have prev:WDeg w i.val (prior i u) := by
    unfold prior
    split
    · exact WDeg.one.mono (by positivity)
    · have co:((i.val-1:ℕ):ℝ)+1 = i.val := by exact_mod_cast Nat.sub_add_cancel (by omega:1 ≤ i.val)
      simpa only [co] using hu ⟨i.val-1,by omega⟩
  intro j
  unfold Column.move
  split
  next e =>
    subst j
    exact (hu i).add ((h.mul prev).mono (by linarith))
  · exact hu j

lemma Order.move [NeZero s] (hu:Order w u) (i:Fin s) (hw : ∀ j,0 ≤ w j)
    (h:Low w 1 (W.base x)) : Order w (Column.move i x u) := by
  have prev:Small w i.val (prior i u) := by
    unfold prior
    split
    · intro j hj; omega
    · simpa only [Nat.sub_add_cancel (by omega:1 ≤ i.val)] using hu ⟨i.val-1,by omega⟩
  intro j
  unfold Column.move
  split
  next e => subst j; exact (hu i).add (prev.step hw h)
  · exact hu j

lemma int_deg (t:ℤ) : WDeg w 0 (t:Vec p s ι) := by
  rw [← map_intCast (W.map (p := p) (s := s) (C (σ := ι) (R := ZMod p)))]
  exact WDeg.map_C

lemma Height.act (hu:Height w u) (g:Word s) (h:WDeg w 1 x) :
    Height w (Column.act g x u) := by
  induction g with
  | nil => exact hu
  | cons t g ih =>
    exact ih.move t.1 ((h.mul (int_deg t.2)).mono (by norm_num))

lemma Height.undo (hu:Height w u) (g:Word s) : Height w (Column.undo g u) := by
  induction g generalizing u with
  | nil => exact hu
  | cons t g ih =>
    exact ih (hu.move t.1 ((int_deg t.2).neg.mono zero_le_one))

def degree (p:ℕ) (a:Coord s) : ℝ := (a.1.val+1)*(p:ℝ)^a.2.val
def weight (p:ℕ) (a:Coord s) : ℝ := if a.2.val ≤ a.1.val then (p:ℝ)^a.2.val else 0

def vector (f:Coord s → MvPolynomial ι (ZMod p)) (i:Fin s) : Vec p s ι :=
  ⟨fun j => f (i,j)⟩

def entries (u:Fin s → Vec p s ι) (a:Coord s) := (u a.1).slot a.2

lemma height_vector {f:Coord s → MvPolynomial ι (ZMod p)}
    (h : ∀ j,Deg w (degree p j) (f j)) : Height w (vector f) :=
  fun i j => h (i,j)

lemma order_vector {f:Coord s → MvPolynomial ι (ZMod p)}
    (h : ∀ j,Low w (weight p j) (f j)) : Order w (vector f) := by
  intro i j hj
  have e := h (i,j)
  simp only [weight,if_pos (Nat.le_of_lt_succ hj)] at e
  exact e

end
section
variable {p s:ℕ} {ι:Type}
variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}
variable {R S:Type} [CommRing R] [CommRing S]
variable {u:Fin s → Vec p s ι}
lemma Order.entries (h:Order w u) (hw : ∀ j,0 ≤ w j) (a:Coord s) :
    Low w (weight p a) (Column.entries u a) := by
  unfold weight
  split
  next le => exact h a.1 a.2 (Nat.lt_succ_of_le le)
  · exact Low.any hw

end
section
variable {p s:ℕ} [Fact p.Prime] {ι:Type}
variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}
variable {R S:Type} [CommRing R] [CommRing S]
variable {u:Fin s → Vec p s ι}
variable (p)

def point (g:Word s) : Coord s → MvPolynomial (Coord s) (ZMod p) :=
  entries (act g 1 (vector X))

abbrev Extended (s:ℕ) := Option (Coord s)

def extra (w:Coord s → ℝ) (a:Extended s) := a.elim 1 w

def path (g:Word s) (i:Fin s) : Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (act g 1 (move i (W.teich (X none)) (vector (fun a => X (some a)))))

def changeAt (i:Fin s) (x:ℤ) : Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (move i (W.teich (C (x:ZMod p)+X none) - (x:Vec p s (Extended s)))
    (vector (fun a => X (some a))))

def atNode (s:ℕ) (x:ℤ) : Extended s → MvPolynomial (Extended s) (ZMod p) :=
  fun j => j.elim (C (x:ZMod p)+X none) (fun a => X (some a))

lemma point_deg (g:Word s) (a:Coord s) :
    Deg (degree p) (degree p a) (point p g a) :=
  ((height_vector (w := degree p) (f := X) (fun _ => Deg.X le_rfl)).act g
    (WDeg.one.mono zero_le_one)) a.1 a.2

lemma path_deg (g:Word s) (i:Fin s) (a:Coord s) :
    Deg (extra (degree p)) (degree p a) (path p g i a) :=
  (((height_vector (w := extra (degree p)) (f := fun a => X (some a))
      (fun _ => Deg.X le_rfl)).move i (WDeg.teich (Deg.X le_rfl))).act g
      (WDeg.one.mono zero_le_one)) a.1 a.2

lemma change_low [NeZero s] (i:Fin s) (x:ℤ) (a:Coord s) :
    Low (extra (weight p)) (weight p a) (changeAt p i x a) := by
  have hw : ∀ j:Extended s,0 ≤ extra (weight p) j := by
    rintro (_|j)
    · exact zero_le_one
    · change 0 ≤ weight p j
      unfold weight
      split <;> positivity
  unfold changeAt
  refine Order.entries (Order.move ?_ i hw ?_) hw a
  rotate_left
  · rw [map_sub,W.base_teich,map_intCast,add_comm]
    rw [map_intCast,add_sub_cancel_right]
    exact Low.X le_rfl
  · exact order_vector (fun _ => Low.X le_rfl)

variable {p} {κ:Type}

lemma at_entries (f:ι → MvPolynomial κ (ZMod p)) (u:Fin s → Vec p s ι)
    (a:Coord s) : aeval f (entries u a) = entries (W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ u) a := rfl

lemma at_vector (f:ι → MvPolynomial κ (ZMod p)) (v:Coord s → ι) :
    W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ vector (fun a => X (v a)) = vector (fun a => f (v a)) := by
  funext i
  apply W.ext
  intro j
  simp [vector]

lemma at_generic (f:Coord s → MvPolynomial κ (ZMod p)) :
    W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ vector X = vector f :=
  at_vector f id

lemma unroll (g:Word s) (i:Fin s) (x:ℤ) (u:Fin s → R) :
    act (g ++ [(i,x)]) 1 u = act g 1 (move i (x:R) u) := by
  simp [act]

lemma line (g:Word s) (i:Fin s) (x:ℤ) (a:Coord s) :
    aeval (atNode p s x) (path p g i a) =
      aeval (changeAt p i x) (point p (g ++ [(i,x)]) a) := by
  have drop:W.map (p := p) (s := s) (aeval (R := ZMod p) (atNode p s x)) ∘ vector (fun a:Coord s => X (some a)) =
      vector (fun a => X (some a)) := at_vector _ some
  rw [path,point,unroll,at_entries,at_entries,map_act,map_one,map_move,drop,
    map_act,map_one,map_move,at_generic,W.map_teich,aeval_X,map_intCast]
  change entries (act g 1 (move i (W.teich (C (x:ZMod p)+X none)) (vector (fun j => X (some j))))) a =
    entries (act g 1 (move i (x:Vec p s (Extended s))
      (move i (W.teich (C (x:ZMod p)+X none) - (x:Vec p s (Extended s))) (vector (fun j => X (some j)))))) a
  rw [twice,add_sub_cancel]

lemma anchor (g:Word s) (i:Fin s) (a:Coord s) :
    aeval (fun j => Option.elim j (0:MvPolynomial (Coord s) (ZMod p)) X)
      (path p g i a) = point p g a := by
  rw [path,at_entries,map_act,map_one,map_move,W.map_teich,aeval_X,
    Option.elim_none,map_zero,move_zero,at_vector]
  rfl

def deformation (p:ℕ) [Fact p.Prime] (g:Word s) :
    Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (act g (W.teich (X none)) (vector (fun i => X (some i))))

lemma tri (g:Word s) (n m:Coord s →₀ ℕ) (h:Finsupp.weight (degree p) n ≤
    Finsupp.weight (degree p) m) :
    (aeval (point p g) (monomial n (1:ZMod p))).coeff m = if n=m then 1 else 0 := by
  refine option_tri (deformation p g) ?_ ?_ ?_ n m h
  · intro a
    exact ((height_vector (w := extra (degree p)) (f := fun j => X (some j))
      (fun _ => Deg.X le_rfl)).act g (WDeg.teich (Deg.X le_rfl))) a.1 a.2
  · intro a
    rw [deformation,at_entries,map_act,W.map_teich,aeval_X,Option.elim_none,
      map_zero,act_zero,at_vector]
    rfl
  · intro a
    rw [deformation,at_entries,map_act,W.map_teich,aeval_X,Option.elim_none,
      map_one,at_vector]
    rfl

section

open Matrix
section
variable {V B C:Type} [Fintype V] [Fintype B] [Fintype C] [DecidableEq V]
  [DecidableEq B] [DecidableEq C]

def select (e:B ↪ V) : Matrix B V (ZMod p) := (1:Matrix V V _).submatrix e id

def normalize (M:Matrix V V (ZMod p)) (e:C ↪ V) :=
  M.submatrix id e*(M.submatrix e e)⁻¹

end
section
variable {V B C:Type} [Fintype B] [Fintype C] [DecidableEq V]
 [DecidableEq B] [DecidableEq C]
lemma det_one (M:Matrix V V (ZMod p)) (e:C ↪ V) (w:V → ℝ)
    (h : ∀ i j,w i ≤ w j → M i j = if i = j then 1 else 0) :
    (M.submatrix e e).det = 1 := by
  let b (i:C) := -w (e i)
  have tr:(M.submatrix e e).BlockTriangular b := by
    intro i j hij
    have lt:w (e i) < w (e j) := neg_lt_neg_iff.mp hij
    exact (h _ _ lt.le).trans (if_neg (ne_of_apply_ne w lt.ne))
  rw [tr.det]
  apply Finset.prod_eq_one
  intro a _
  have hb:(M.submatrix e e).toSquareBlock b a = 1 := by
    ext i j
    have eq:w (e i.val) = w (e j.val) := neg_injective (i.property.trans j.property.symm)
    change M (e i.val) (e j.val) = _
    simp only [h _ _ eq.le,Matrix.one_apply,e.injective.eq_iff,Subtype.val_inj]
  rw [hb,Matrix.det_one]

end
section
variable {V B C:Type} [Fintype V] [Fintype C] [DecidableEq V]
 [DecidableEq B] [DecidableEq C]
lemma project (M:Matrix V V (ZMod p)) (e:C ↪ V) (k:B ↪ C)
    (unit:(M.submatrix e e).det = 1) :
    select (p := p) (k.trans e)*(normalize M e).submatrix id k = 1 := by
  have he:select (p := p) e*M.submatrix id e = M.submatrix e e := by
    ext i j
    simp [select,Matrix.mul_apply,Matrix.one_apply,ite_mul]
  have h:select (p := p) e*normalize M e = 1 := by
    rw [normalize,← Matrix.mul_assoc,he,Matrix.mul_nonsing_inv _ (by rw [unit]; exact isUnit_one)]
  have sub:select (p := p) (k.trans e) = (select (p := p) e).submatrix k (id:V → V) := rfl
  rw [sub,← Matrix.submatrix_mul _ _ k id k Function.bijective_id,h,Matrix.submatrix_one_embedding]

end
end

section

open Polynomial
variable {V:Type} {e h:ℕ}

def shrink (p e:ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) →ₗ[ZMod p] Polynomial (ZMod p) where
  toFun := Polynomial.contract (p^e)
  map_add' := contract_add (pow_ne_zero e (Fact.out:p.Prime).ne_zero)
  map_smul' c f := by
    ext n
    simp only [RingHom.id_apply,Polynomial.coeff_smul,coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero)]

lemma shrink_deg {f:Polynomial (ZMod p)} {d:ℕ} (h:f.natDegree ≤ d*p^e) :
    (shrink p e f).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero) f i).trans
    (Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt (Nat.mul_lt_mul_of_pos_right hi (pow_pos (Fact.out:p.Prime).pos e))))

lemma shrink_zero (f:Polynomial (ZMod p)) : (shrink p e f).eval 0 = f.eval 0 := by
  rw [← taylor_coeff_zero,← taylor_coeff_zero,taylor_zero,taylor_zero]
  simpa only [Nat.zero_mul] using! coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero) f 0

lemma shrink_order (x:ZMod p) (f:Polynomial (ZMod p))
    (hf : ∀ i < (h+1)*p^e,(taylor x f).coeff i = 0) :
    (taylor x (shrink p e f)).coeff h = 0 := by
  obtain ⟨g,hg⟩ := Polynomial.X_pow_dvd_iff.mpr hf
  have pow:(Polynomial.X - Polynomial.C x)^(p^e) =
      expand (ZMod p) (p^e) (Polynomial.X - Polynomial.C x) := by
    rw [sub_pow_char_pow,← map_pow,map_sub,Polynomial.expand_X,Polynomial.expand_C]
    have:x^(p^e) = x := by
      clear hf hg
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    rw [this]
  have eq := congrArg (taylor (-x)) hg
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,← sub_eq_add_neg,Nat.mul_comm,pow_mul,pow,← map_pow,mul_comm] at eq
  apply Polynomial.X_pow_dvd_iff.mp _ h (Nat.lt_succ_self _)
  rw [eq]
  change _ ∣ taylor x (Polynomial.contract (p^e) _)
  rw [contract_mul_expand (pow_ne_zero e (Fact.out:p.Prime).ne_zero),taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,
    add_sub_cancel_right]
  exact dvd_mul_left _ _

lemma shrink_mem (x:ZMod p) (f:V → Polynomial (ZMod p)) (B:Submodule (ZMod p) (V → ZMod p))
    (hf : ∀ i < (h+1)*p^e,(fun v => (taylor x (f v)).coeff i) ∈ B) :
    (fun v => (taylor x (shrink p e (f v))).coeff h) ∈ B := by
  let L (i:Fin ((h+1)*p^e)) := (Polynomial.lcoeff (ZMod p) i).comp (taylor x)
  let K := (Polynomial.lcoeff (ZMod p) h).comp ((taylor x).comp (shrink p e))
  have hk:K ∈ Submodule.span (ZMod p) (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro g hg
    exact shrink_order x g (fun i hi => (Submodule.mem_iInf _).mp hg ⟨i,hi⟩)
  refine Submodule.span_induction (p := fun u _ => (fun v => u (f v)) ∈ B) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨i,rfl⟩
    exact hf i i.isLt
  · exact B.zero_mem
  · exact fun _ _ _ _ hu hv => B.add_mem hu hv
  · exact fun c _ _ hu => B.smul_mem c hu

end

abbrev Room (p s d:ℕ) :=
  {m:Coord s →₀ ℕ // Finsupp.weight (degree p) m ≤ (d:ℝ)}

lemma positive (a:Coord s) : 0 < degree p a :=
  mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (Fact.out:p.Prime).pos) _)

instance {d:ℕ} : Fintype (Room p s d) :=
  let := finite_weight_le (positive (p := p) (s := s)) (d:ℝ)
  Fintype.ofFinite _

variable {d:ℕ} {a:ℝ}

abbrev Window (p s d:ℕ) (a:ℝ) :=
  {m:Room p s d // Finsupp.weight (weight p) m.val ≤ a}

def extract (v:Room p s d) := monomial v.val (1:ZMod p)

def cell (g:Word s) (v:Room p s d) := aeval (point p g) (extract v)

def table (p d:ℕ) [Fact p.Prime] (g:Word s) : Matrix (Room p s d) (Room p s d) (ZMod p) :=
  Matrix.of fun i j => (cell g i).coeff j.val

def inc (p s d:ℕ) (a:ℝ) : Window p s d a ↪ Room p s d :=
  ⟨Subtype.val,Subtype.val_injective⟩

open scoped Classical

def frame (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :=
  normalize (table p d g) (inc p s d a)

def space (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :=
  Submodule.span (ZMod p) (Set.range fun m:Window p s d a =>
    fun v:Room p s d => (cell g v).coeff m.val.val)

lemma project_frame {B:Type} [DecidableEq B] (g:Word s)
    (k:B ↪ Window p s d a) :
    select (p := p) (k.trans (inc p s d a))*(frame p d a g).submatrix id k = 1 := by
  apply project
  apply det_one _ _ (fun v => Finsupp.weight (degree p) v.val)
  intro i j hi
  simpa only [table,Matrix.of_apply,cell,extract,Subtype.val_inj] using tri g i.val j.val hi

lemma dim (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :
    Module.finrank (ZMod p) (space p d a g) ≤ Fintype.card (Window p s d a) :=
  finrank_range_le_card _

lemma cell_deg (g:Word s) (v:Room p s d) :
    Deg (degree p) d (cell g v) :=
  (Deg.monomial v.property).aeval (point_deg p g)

lemma coeff_mem (g:Word s) (m:Coord s →₀ ℕ) (h:Finsupp.weight (weight p) m ≤ a) :
    (fun v:Room p s d => (cell g v).coeff m) ∈ space p d a g := by
  by_cases hm:Finsupp.weight (degree p) m ≤ (d:ℝ)
  · exact Submodule.subset_span ⟨⟨⟨m,hm⟩,h⟩,rfl⟩
  · have hz:(fun v:Room p s d => (cell g v).coeff m) = 0 := by
      funext v
      exact (cell_deg g v).coeff_eq_zero (lt_of_not_ge hm)
    rw [hz]
    exact Submodule.zero_mem _

lemma on_change [NeZero s] (g:Word s) (i:Fin s) (x:ℤ)
    (m:Extended s →₀ ℕ) (h:Finsupp.weight (extra (weight p)) m ≤ a) :
    (fun v:Room p s d => (aeval (changeAt p i x) (cell g v)).coeff m) ∈ space p d a g := by
  let ψ := (lcoeff (ZMod p) m).comp (aeval (R := ZMod p) (changeAt p i x)).toLinearMap
  let S := Finset.univ.biUnion fun v:Room p s d => (cell g v).support
  have split (v:Room p s d) :
      cell g v = ∑ n ∈ S,(cell g v).coeff n • monomial n (1:ZMod p) := by
    simp only [← map_smul,smul_eq_mul,mul_one]
    refine (as_sum _).trans (Finset.sum_subset ?_ ?_)
    · exact fun _ h' => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,h'⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn,map_zero]
  have e:(fun v:Room p s d => ψ (cell g v)) =
      ∑ n ∈ S,ψ (monomial n 1) • (fun v => (cell g v).coeff n) := by
    funext v
    exact (congrArg ψ (split v)).trans (by simp [Finset.sum_apply,mul_comm])
  change (fun v:Room p s d => ψ (cell g v)) ∈ _
  rw [e]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hz:ψ (monomial n 1) = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hl:Low (weight p) (Finsupp.weight (weight p) n) (monomial n (1:ZMod p)) :=
    Low.monomial le_rfl
  exact Submodule.smul_mem _ _ (coeff_mem g n (((hl.aeval (change_low p i x)) m
      (mem_support_iff.mpr hz)).trans h))

variable {k e:ℕ}

def Fits (p d k:ℕ) [Fact p.Prime] (b:ℝ) (g:Word s) (i:Fin s) (n:ℕ)
    (z:Room p s d → ZMod p) : Prop :=
  ∃ f:Room p s d → Polynomial (ZMod p),(∀ v,(f v).natDegree ≤ k) ∧
    (∀ v,(f v).eval 0 = z v) ∧
    ∀ (x:ℤ) (h:ℕ),h < n → (fun v => (Polynomial.taylor (x:ZMod p) (f v)).coeff h)
      ∈ space p d b (g ++ [(i,x)])

lemma generator [NeZero s] (g:Word s) (i:Fin s) (m:Window p s (k*p^e) a)
    (n:ℕ) :
    Fits p (k*p^e) k (a+n*(p:ℝ)^e) g i n (fun v => (cell g v).coeff m.val.val) := by
  let f (v:Room p s (k*p^e)) := (optionEquivRight _ _
    (aeval (path p g i) (extract v))).coeff m.val.val
  refine ⟨fun v => shrink p e (f v),?_,?_,?_⟩
  · intro v
    apply shrink_deg
    have h:Deg (degree p) (↑(k*p^e:ℕ)) (extract v) := Deg.monomial v.property
    exact option_degree_coarse (fun j => (positive _).le) (h.aeval (path_deg p g i)) _
  · intro v
    rw [shrink_zero]
    unfold f
    rw [optionEquivRight_eval_coeff,map_zero,← AlgHom.comp_apply,comp_aeval]
    simp only [anchor,cell]
  · intro x h hh
    apply shrink_mem (f := f)
    intro j hj
    have eq (u:WP (Fin s) s (ZMod p)) :
        aeval (atNode p s x) (aeval (path p g i) u) =
        aeval (changeAt p i x) (aeval (point p (g ++ [(i,x)])) u) := by
      simp only [← AlgHom.comp_apply,comp_aeval,line]
    simp only [f,optionEquivRight_taylor_coeff,optionEquivRight_coeff_coeff]
    change (fun v => (aeval (atNode p s x) (aeval (path p g i) (extract v))).coeff _) ∈ _
    simp_rw [eq]
    apply on_change
    unfold extra
    rw [weight_option,add_comm a]
    refine add_le_add ?_ m.property
    exact_mod_cast hj.le.trans (Nat.mul_le_mul_right _ hh)

lemma normalized [NeZero s] (g:Word s) (i:Fin s) (t:Window p s (k*p^e) a) (n:ℕ) :
    Fits p (k*p^e) k (a+n*(p:ℝ)^e) g i n (fun v => frame p (k*p^e) a g v t) := by
  let E := inc p s (k*p^e) a
  let A := ((table p (k*p^e) g).submatrix E E)⁻¹
  choose f deg anchor nodes using fun m:Window p s (k*p^e) a => generator g i m n
  refine ⟨fun v => ∑ m,A m t • f m v,fun v => ?_,fun v => ?_,fun x h hh => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (Polynomial.natDegree_smul_le _ _).trans (deg m v)
  · simp only [Polynomial.eval_finsetSum,Polynomial.eval_smul,anchor,smul_eq_mul]
    change _ = ∑ m,table p (k*p^e) g v (E m)*A m t
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · have mem := (space p (k*p^e) (a+n*(p:ℝ)^e) (g ++ [(i,x)])).sum_mem
      (t := Finset.univ) (fun m _ => Submodule.smul_mem _ (A m t) (nodes m x h hh))
    convert mem using 1
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul]

lemma included (g:Word s) (m:Window p s d a) {b:ℝ} (le:a ≤ b) :
    (fun v => frame p d a g v m) ∈ space p d b g := by
  let E := inc p s d a
  let A := ((table p d g).submatrix E E)⁻¹
  have mem := (space p d b g).sum_mem (t := Finset.univ) (fun j:Window p s d a =>
    fun _ => Submodule.smul_mem _ (A j m) (coeff_mem g _ (j.property.trans le)))
  convert mem using 1
  funext v
  change (∑ j,table p d g v (E j)*A j m) = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def highRow (s:ℕ) [NeZero s] : Fin s := ⟨s-1,by have := NeZero.ne s; omega⟩

section
variable [NeZero s]

def central (x:ℤ) (u:Fin s → R) : Fin s → R :=
  fun j => if j = highRow s then (x:R)+u j else u j

def read (p:ℕ) [Fact p.Prime] (s:ℕ) [NeZero s] (g:Word s) : Vec p s (Coord s) :=
  undo g (vector X) (highRow s)

lemma center (g:Word s) (x:ℤ) :
    let u := vector (p := p) (fun i:Coord s => X i)
    let f := entries (act g 1 (central x u))
    W.map (aeval (R := ZMod p) f) (read p s g) = (x:Vec p s (Coord s))+u (highRow s) := by
  intro u f
  rw [read,← Function.comp_apply (f := W.map _),map_undo,at_generic]
  change undo g (act g 1 (central x u)) (highRow s) = _
  rw [undo_act]
  simp [central]

lemma read_deg (g:Word s) : WDeg (degree p) s (read p s g) := by
  have e:(↑(highRow s).val:ℝ)+1 = s := by
    exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne s))
  exact ((height_vector (p := p) (s := s) (f := X) (fun _ => Deg.X le_rfl)).undo g
    (highRow s)).mono e.le

end
lemma append (g h:Word s) (u:Fin s → R) :
    act (g ++ h) 1 u = act g 1 (act h 1 u) := by
  simp only [act,List.foldr_append]

section
variable [NeZero s]
def addRow (i:Fin s) (x:ℤ) (u:Fin s → R) : Fin s → R :=
  fun j => if j = i then (x:R)+u j else u j

end
lemma translation (i:Fin s) (x:ℤ) :
    ∃ g:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),act g 1 u = addRow i x u := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
   induction i using Fin.induction generalizing x with
   | zero =>
    refine ⟨[(0,x)],?_⟩
    intro K inst u
    funext j
    by_cases h:j = 0 <;> simp [act,move,prior,addRow,h,eq_comm,add_comm]
   | succ i ih =>
    obtain ⟨a,ha⟩ := ih x
    obtain ⟨b,hb⟩ := ih (-x)
    refine ⟨[(i.succ,1)] ++ (a ++ ([(i.succ,-1)] ++ b)),?_⟩
    intro K inst u
    rw [append,append,append,hb,ha]
    have prev (v:Fin _ → K) : prior i.succ v = v i.castSucc := by
      simp [prior]
      rfl
    funext j
    have ne:i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    by_cases h:j = i.succ
    · subst j
      simp only [act,List.foldr_cons,List.foldr_nil,move,if_true,prev,addRow,
        if_neg ne,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul]
      ring
    · by_cases e:j = i.castSucc <;> simp [act,move,addRow,h,Ne.symm h,e,ne,ne.symm]

section
variable [NeZero s]
lemma center_word (x:ℤ) :
    ∃ g:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),act g 1 u = central x u :=
  translation (highRow s) x

end
end

end FermatCatalanBlocks.Column

/- Size and degree bounds for the sets of monomials used in transport and reading. -/

namespace FermatCatalanBlocks.Column

open Finset Real OAI.ABC.Witt
open scoped Classical

section

variable {p s d:ℕ} [Fact p.Prime]

abbrev Core (p s d:ℕ) (r:ℝ) :=
  {x:Room p s d // Finsupp.weight (degree p) x.val ≤ r}

def coreRadius (s d:ℕ) : ℝ := d/(8*(s:ℝ)^9)
lemma weight_le (a:Coord s) : weight p a ≤ degree p a := by
  have h := (positive (p := p) a).le
  unfold weight
  split
  · exact le_mul_of_one_le_left (by positivity) (by simp)
  · exact h

def embed {a r:ℝ} (h:r ≤ a) : Core p s d r ↪ Window p s d a :=
  ⟨fun x => ⟨x.val,((weight_mono weight_le x.val.val).trans x.property).trans h⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun y:Window p s d a => y.val) eq)⟩

lemma volume (p s d:ℕ) [Fact p.Prime] (k:ℕ) (hk:0 < k) {r:ℝ}
    (hr:(d:ℝ) ≤ k*r) :
    Fintype.card (Room p s d) ≤ k^(s*s)*Fintype.card (Core p s d r) := by
  let q (v:Room p s d) := Finsupp.equivFunOnFinite.symm (fun a => v.val a/k)
  have low (v) : Finsupp.weight (degree p) (q v) ≤ r := by
    have e:k • q v ≤ v.val := by
      intro a
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact Nat.mul_div_le _ _
    have le := ((weight_monotone (fun a => (positive (p := p) a).le) e).trans v.property).trans hr
    change Finsupp.weight (degree p) (k • q v) ≤ (k:ℝ)*r at le
    rw [map_nsmul,nsmul_eq_mul] at le
    exact le_of_mul_le_mul_left le (by positivity:(0:ℝ) < k)
  have small (v) : Finsupp.weight (degree p) (q v) ≤ d := by
    refine le_trans (weight_monotone (fun a => (positive (p := p) a).le) ?_) v.property
    exact fun a => Nat.div_le_self (v.val a) k
  let code (v:Room p s d) : (Coord s → Fin k) × Core p s d r :=
    (fun a => ⟨v.val a % k,Nat.mod_lt _ hk⟩,⟨⟨q v,small v⟩,low v⟩)
  have inj:Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    ext a
    have r1:x.val a % k = y.val a % k := congrArg (fun v => (v.1 a).val) eq
    have r2:x.val a/k = y.val a/k := congrArg (fun v => v.2.val.val a) eq
    simpa only [Nat.mod_add_div] using congrArg₂ (· + ·) r1 (congrArg (k * ·) r2)
  simpa [Coord,Fintype.card_prod] using Fintype.card_le_of_injective code inj

lemma small_ratio (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) :
    (Fintype.card (Room p s d) : ℝ) ≤
      exp ((s:ℝ)^3)*Fintype.card (Core p s d (coreRadius s d)) := by
  have sp:(0:ℝ) < s := by linarith
  have hn:0 < s := by exact_mod_cast sp
  have bd := volume p s d (8*s^9) (by positivity) (r := coreRadius s d)
    (by unfold coreRadius; push_cast; rw [mul_div_cancel₀ _ (by positivity)])
  refine (Nat.cast_le.mpr bd).trans ?_
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.le_exp_of_log_le
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  have hlog := Real.log_le_self (show 0 ≤ (s:ℝ)/100 by positivity)
  rw [log_div sp.ne' (by norm_num)] at hlog
  have le:log 8+9*log s ≤ (s:ℝ) := by
    linarith only [hs,hlog,log_le_self (show (0:ℝ) ≤ 8 by norm_num),
      log_le_self (show (0:ℝ) ≤ 100 by norm_num)]
  exact (mul_le_mul_of_nonneg_left le (by positivity:0 ≤ (s:ℝ)*s)).trans_eq (by ring)

variable {Y:Type} [Fintype Y]

def mass (f:Y → ℝ) (r:ℝ) : ℝ :=
  ((univ.filter (fun i => f i ≤ r)).card:ℝ)

lemma pick (f:Y → ℝ) {a c:ℝ} (hl:0 < c)
    (size:(Fintype.card Y:ℝ) ≤ exp (c*a)*mass f a) (hm:0 < mass f a) :
    ∃ t:ℝ,a ≤ t ∧ t ≤ 2*a ∧
      ∀ h:ℝ,0 ≤ h → mass f (t+h) ≤ exp (c*h)*mass f t := by
  let A := insert a ((univ.image f).filter (a ≤ ·))
  let value (x:ℝ) := mass f x*exp (-c*x)
  have mem:a ∈ A := mem_insert_self ..
  obtain ⟨t,ht,best⟩ := exists_max_image A value ⟨a,mem⟩
  have lo:a ≤ t := by
    rcases mem_insert.mp ht with rfl|h
    · exact le_rfl
    · exact (mem_filter.mp h).2
  have price (x:ℝ) (h:a ≤ x) : mass f x ≤ exp (c*(x-t))*mass f t := by
    let S := A.filter (· ≤ x)
    obtain ⟨r,hr,top⟩ := exists_max_image S id ⟨a,mem_filter.mpr ⟨mem,h⟩⟩
    obtain ⟨ra,rx⟩ := mem_filter.mp hr
    have le:mass f x ≤ mass f r := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      have ix := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases le_total (f i) a with hi|hi
      · exact hi.trans (top a (mem_filter.mpr ⟨mem,h⟩))
      · exact top (f i) (mem_filter.mpr ⟨mem_insert_of_mem
          (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hi⟩),ix⟩)
    have aux:mass f r ≤ exp (c*(r-t))*mass f t := by
      apply le_of_mul_le_mul_right _ (exp_pos (-c*r))
      rw [mul_right_comm,← exp_add,show c*(r-t) + -c*r = -c*t by ring,mul_comm (exp (-c*t))]
      exact best r ra
    exact le.trans (aux.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by gcongr)) (Nat.cast_nonneg _)))
  refine ⟨t,lo,?_,?_⟩
  have ht':mass f t ≤ Fintype.card Y := Nat.cast_le.mpr (card_le_univ _)
  have z := (price a le_rfl).trans (mul_le_mul_of_nonneg_left (ht'.trans size) (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at z
  have key:1 ≤ exp (c*(a-t)+c*a) := le_of_mul_le_mul_right (by rwa [one_mul]) hm
  rw [one_le_exp_iff] at key
  · nlinarith
  · intro h hh
    simpa only [add_sub_cancel_left] using price (t+h) (lo.trans (le_add_of_nonneg_right hh))

lemma grow (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) (hd:0 < d) :
    let r := coreRadius s d
    ∃ a:ℝ,r ≤ a ∧ a ≤ 2*r ∧ ∀ h:ℝ,0 ≤ h → (s:ℝ)^3/r*h ≤ 1 →
      (Fintype.card (Window p s d (a+h)) : ℝ) ≤
        (1+2*((s:ℝ)^3/r*h))*Fintype.card (Window p s d a) := by
  intro r
  have sp:(0:ℝ) < s := by linarith
  have rp:0 < r := by unfold r coreRadius; positivity
  let f := fun x:Room p s d => Finsupp.weight (weight p) x.val
  have eq (x) : mass f x = (Fintype.card (Window p s d x) : ℝ) := by
    unfold Window
    rw [Fintype.card_subtype]
    rfl
  have hm:0 < mass f r := by
    rw [eq]
    have:Nonempty (Window p s d r) := ⟨⟨⟨0,by simp⟩,by simpa using rp.le⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have size:(Fintype.card (Room p s d) : ℝ) ≤ exp (((s:ℝ)^3/r)*r)*mass f r := by
    rw [div_mul_cancel₀ _ rp.ne',eq]
    refine (small_ratio p s d hs).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    exact Nat.cast_le.mpr (Fintype.card_le_of_embedding (embed le_rfl))
  obtain ⟨a,lo,hi,bound⟩ := pick f (by positivity:0 < (s:ℝ)^3/r) size hm
  refine ⟨a,lo,hi,fun h hh he => ?_⟩
  rw [← eq,← eq]
  apply (bound h hh).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have pos:0 ≤ (s:ℝ)^3/r*h := by positivity
  apply (exp_le_two_add_div_two_sub pos (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma room_for_product (hs:1 ≤ (s:ℝ)) (b:Core p s d (coreRadius s d))
    {f:MvPolynomial (Coord s) (ZMod p)} (h:Deg (degree p) (d/2) f) :
    Deg (degree p) d (extract b.val*f) := by
  have hb:Deg (degree p) (coreRadius s d) (extract b.val) := Deg.monomial b.property
  apply (hb.mul h).mono
  have le:coreRadius s d ≤ d/2 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
    linarith only [one_le_pow₀ hs (n := 9)]
  linarith

lemma restrict_rank {X J:Type} [Fintype X] {a loss:ℝ}
    (hs:10^10 ≤ (s:ℝ)) (ha:coreRadius s d ≤ a)
    (A:Matrix J (X × Window p s d a) (ZMod p))
    (h:(A.rank:ℝ) ≤ exp loss*Fintype.card (X × Window p s d a)) :
    ((A.submatrix id (Prod.map id (embed (p := p) (s := s) (d := d) ha))).rank:ℝ) ≤
      exp (loss+(s:ℝ)^3)*Fintype.card (X × Core p s d (coreRadius s d)) := by
  refine (Nat.cast_le.mpr (A.rank_submatrix_le ..)).trans (h.trans ?_)
  have le := (Nat.cast_le.mpr (Fintype.card_le_of_embedding (inc p s d a))).trans
    (small_ratio p s d hs)
  simp only [Fintype.card_prod,Nat.cast_mul,exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
    (exp_pos _).le).trans_eq (by ring)

end

end FermatCatalanBlocks.Column

/- The input for Hermite interpolation. Adapted from OpenAI's ABC/Transport/HermiteLeakage and Assembly/Estimates. -/

namespace FermatCatalanBlocks.Column

open Real Matrix
open scoped Classical

lemma allowance {x:ℝ} (hx:10^10 ≤ x) :
    -100*x^196/(64*x)+x^3 ≤ -x^195 ∧ 2-x^214/(64*x)+x^3 ≤ -x^211 := by
  have hp:1 ≤ x := by linarith
  have pos:0 < x := by linarith
  have a:x^3 ≤ x^194 := pow_le_pow_right₀ hp (by decide)
  have b:x^3 ≤ x^211 := pow_le_pow_right₀ hp (by decide)
  have c:1 ≤ x^211 := one_le_pow₀ hp
  have u : -100*x^196/(64*x) = -100/64*x^195 := by field_simp
  have v:x^214/(64*x) = x^213/64 := by field_simp
  rw [u,v]
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right hx (pow_nonneg pos.le 194),pow_nonneg pos.le 194]
  · have hx2:256 ≤ x^2 := by nlinarith
    linarith only [b,c,mul_le_mul_of_nonneg_right hx2 (pow_nonneg pos.le 211)]

end FermatCatalanBlocks.Column

/- Integral Hermite transport. Adapted from OpenAI, openai/math 2c4c41bc, ABC/Transport, Apache 2.0. -/

namespace FermatCatalanBlocks.Column

namespace Hermite

open Polynomial
section

variable {R:Type*} [CommRing R] {m ν:ℕ}
def discrepancy {ι V B:Type} (x y:ι → Matrix V B R) (A:Matrix ι ι R) :
    Matrix (ι × V) (ι × B) R :=
  .of fun (i,v) (j,b) => A i j*(x j v b - y i v b)

end
end Hermite

end FermatCatalanBlocks.Column

/- Rank after composition. Adapted from OpenAI, openai/math 2c4c41bc, ABC/Transport/Matrix, Apache 2.0. -/

namespace FermatCatalanBlocks.Column.Hermite

open Matrix Focus.Frame
open scoped Kronecker Classical

variable {p s d ν:ℕ} [Fact p.Prime] {I X V B:Type}
  [Fintype X] [Fintype V] [Fintype B]

lemma compose [DecidableEq V] [DecidableEq B] (x y z:X → Matrix V B (ZMod p)) (R S:Matrix X X (ZMod p)) :
    discrepancy x z (S*R) =
      (S ⊗ₖ (1:Matrix V V (ZMod p)))*discrepancy x y R +
      discrepancy y z S*(R ⊗ₖ (1:Matrix B B (ZMod p))) := by
  ext ⟨i,v⟩ ⟨j,b⟩
  simp only [discrepancy,of_apply,mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
    Finset.sum_mul,kroneckerMap_apply,one_apply,mul_ite,ite_mul,zero_mul,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma split_core [Fintype I] {a b c:ℝ} (hs:10^10 ≤ (s:ℝ)) (hc:coreRadius s d ≤ c)
    (x y:Fin ν → X → Matrix V (Window p s d c) (ZMod p))
    (z:I → Fin ν → X → Matrix V (Window p s d c) (ZMod p))
    (R:Fin ν → Matrix X X ℤ) (S:I → Fin ν → Matrix X X ℤ)
    (u : ∀ j,((discrepancy (x j) (y j) ((R j).map (Int.castRingHom (ZMod p)))).rank:ℝ) ≤
      Real.exp a*Fintype.card (X × Window p s d c))
    (v : ∀ i j,((discrepancy (y j) (z i j) ((S i j).map (Int.castRingHom (ZMod p)))).rank:ℝ) ≤
      Real.exp b*Fintype.card (X × Window p s d c)) :
    Split (a+(s:ℝ)^3) (b+(s:ℝ)^3) (fun i j =>
      (discrepancy (x j) (z i j) ((S i j*R j).map (Int.castRingHom (ZMod p)))).submatrix id
        (Prod.map id (embed (p := p) (s := s) (d := d) hc))) := by
  intro j
  let C (i:I) := (S i j).map (Int.castRingHom (ZMod p)) ⊗ₖ (1:Matrix V V (ZMod p))
  let A := discrepancy (x j) (y j) ((R j).map (Int.castRingHom (ZMod p)))
  let T (i:I) := discrepancy (y j) (z i j) ((S i j).map (Int.castRingHom (ZMod p))) *
    ((R j).map (Int.castRingHom (ZMod p)) ⊗ₖ (1:Matrix (Window p s d c) (Window p s d c) (ZMod p)))
  let f := Prod.map (id:X → X) (embed (p := p) (s := s) (d := d) hc)
  refine ⟨fun i => (C i*A).submatrix id f,fun i => (T i).submatrix id f,?_,?_,?_⟩
  · intro i
    dsimp only
    rw [Matrix.map_mul,compose _ (y j)]
    rfl
  · exact restrict_rank hs hc (across C*A)
      ((Nat.cast_le.mpr (rank_mul_le_right ..)).trans (u j))
  · exact fun i => restrict_rank hs hc (T i)
      ((Nat.cast_le.mpr (rank_mul_le_left ..)).trans (v i j))

end FermatCatalanBlocks.Column.Hermite

/- Scalar reading on a Witt column. Based on OpenAI, openai/math 2c4c41bc, ABC/Decoder, Apache 2.0. -/

namespace FermatCatalanBlocks.Column

open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical
section
variable {p s d:ℕ} [Fact p.Prime] {a:ℝ}

lemma annihilate (g:Word s) (f:MvPolynomial (Coord s) (ZMod p))
    (hd:Deg (degree p) d f) (hi:High (weight p) a (aeval (point p g) f))
    (v:Room p s d → ZMod p) (hv:v ∈ space p d a g) :
    (fun m => f.coeff m.val) ⬝ᵥ v = 0 := by
  have eq:f = ∑ i:Room p s d,f.coeff i.val • extract i := by
    ext m
    by_cases h:Finsupp.weight (degree p) m ≤ (d:ℝ)
    · rw [coeff_sum,Finset.sum_eq_single_of_mem (⟨m,h⟩ : Room p s d) (Finset.mem_univ _)]
      · simp [extract]
      · intro j _ hne
        have h':j.val ≠ m := fun e => hne (Subtype.ext e)
        simp [extract,coeff_monomial,h']
    · have hz:f.coeff m = 0 := hd.coeff_eq_zero (lt_of_not_ge h)
      rw [hz,coeff_sum]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have h':j.val ≠ m := fun e => h (e ▸ j.property)
      simp [extract,coeff_monomial,h']
  refine Submodule.span_induction (p := fun v _ =>
    (fun m:Room p s d => f.coeff m.val) ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j,rfl⟩
    have z := hi.coeff_eq_zero j.property
    rw [eq] at z
    simpa only [map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul,dotProduct,cell] using z
  · exact dotProduct_zero _
  · intro x y _ _ hx hy
    rw [dotProduct_add,hx,hy,add_zero]
  · intro c x _ hx
    rw [dotProduct_smul,hx,smul_zero]

variable [NeZero s]

def scalar (g:Word s) (b:Core p s d (coreRadius s d)) (v:Room p s d) :
    WP Unit s (ZMod p) →ₗ[ZMod p] ZMod p :=
  (lcoeff (ZMod p) v.val).comp ((LinearMap.mulLeft (ZMod p) (extract b.val)).comp
    (waeval (R := ZMod p) (fun _:Unit => read p s g)).toLinearMap)

def IsCentral (x:ℤ) (h:Word s) : Prop :=
  ∀ {K:Type} [CommRing K] (u:Fin s → K),act h 1 u = central x u

lemma scalar_jet (x:ℤ) (h:Word s) (centrality:IsCentral x h) :
    ∀ {p d:ℕ} [Fact p.Prime] {a D r:ℝ},a ≤ r → (s:ℝ)*D ≤ d/2 →
      ∀ (g:Word s) (b:Core p s d (coreRadius s d)) (v:Room p s d → ZMod p),
      v ∈ space p d a (g ++ h) → ∀ f l:WP Unit s (ZMod p),
      Deg (wt p) D f → Deg (wt p) D l → Jet (fun _ => (x:W p s (ZMod p))) r f l →
      (fun i => scalar g b i f) ⬝ᵥ v = (fun i => scalar g b i l) ⬝ᵥ v := by
  intro p d _ a D r hr hd g b v hv f l hf hl jet
  have hh:W.map (aeval (R := ZMod p) (point p (g ++ h))) (read p s g) =
      (x:Vec p s (Coord s))+vector X (highRow s) := by
    rw [point,append,centrality]
    exact center g x
  let u := fun _:Unit => read p s g
  let y := fun _:Unit => (vector (p := p) X (highRow s))
  let z := fun _:Unit => (x:W p s (ZMod p))
  have eq:aeval (point p (g ++ h)) (waeval u (f-l)) = waeval y (Witt.shift z (f-l)) := by
    rw [algHom_waeval,waeval_shift]
    simp only [z,u,hh,map_intCast,y]
  have hi:High (weight p) r (waeval y (Witt.shift z (f-l))) := by
    unfold Jet at jet
    apply jet.aeval
    rintro ⟨i,j⟩
    apply Low.X
    have hj:j.val ≤ (highRow s).val := by unfold highRow; simp; omega
    simp [wt,weight,hj]
  have deg:Deg (degree p) (d/2) (waeval u (f-l)) := by
    apply Deg.mono _ hd
    apply ((hf.sub hl).scaled (Nat.cast_nonneg (α := ℝ) s)).aeval
    exact fun i => read_deg g i.2
  rw [← sub_eq_zero,← sub_dotProduct]
  have sub:(fun i => scalar g b i f) - (fun i => scalar g b i l) =
      fun i => (extract b.val*waeval u (f-l)).coeff i.val := by
    funext i
    rw [Pi.sub_apply,← map_sub]
    rfl
  rw [sub]
  refine annihilate _ _ (room_for_product (by exact_mod_cast NeZero.pos s) b deg) ?_ _ hv
  rw [map_mul,eq]
  apply High.mul_left _ (fun i => by unfold weight; split <;> positivity)
  exact fun i h => hr.trans_lt (hi i h)

end

end FermatCatalanBlocks.Column

/- Products of scalar functionals. Based on OpenAI, openai/math 2c4c41bc, ABC/Decoder/Block and JetDecode, Apache 2.0. -/

namespace FermatCatalanBlocks.Column.Joint

open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical

section

variable {ι:Type} [Fintype ι] {K:Type} [CommRing K] {s:ℕ}

section
open Finsupp

variable {ι σ M N:Type*}

section
variable [Finite ι] [AddCommMonoid M]

def joinAddEquiv:(ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm

@[simp] lemma curry_joinAddEquiv (f:ι → σ →₀ M) (i:ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl

@[simp] lemma joinAddEquiv_curry (f:(ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end

variable [Fintype ι]

lemma sum_mapDomain_mk [AddCommMonoid M] (f:ι → σ →₀ M) :
    ∑ i,mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i,j⟩
  rw [finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_,he⟩
    exact h (congrArg Prod.fst he)

lemma weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w:ι × σ → N) (f:(ι × σ) →₀ M) :
    Finsupp.weight w f = ∑ i,Finsupp.weight (fun x => w (i,x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i,x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta,weight_apply] using h.symm

end

section
open MvPolynomial

variable {ι σ R:Type*} [CommSemiring R]

variable [Fintype ι]

lemma prod_rename_monomial (d:ι → σ →₀ ℕ) (a:ι → R) :
    ∏ i,rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i,a i) := by
  simp only [rename_monomial, ← monomial_sum_prod,sum_mapDomain_mk]

end

def gather (L:ι → WP Unit s K →ₗ[K] K) : WP ι s K →ₗ[K] K :=
  (basisMonomials _ K).constr K fun m =>
    ∏ i,L i (rename (Prod.mk ()) (monomial (m.curry i) 1))

lemma gather_monomial (L:ι → WP Unit s K →ₗ[K] K) (m:ι × Fin s →₀ ℕ) (c:K) :
    gather L (monomial m c) =
      c * ∏ i,L i (rename (Prod.mk ()) (monomial (m.curry i) 1)) := by
  have h:monomial m c = c • basisMonomials _ K m := by
    rw [coe_basisMonomials,← map_smul,smul_eq_mul,mul_one]
  rw [h,map_smul,gather,Module.Basis.constr_basis,smul_eq_mul]

lemma gather_prod (L:ι → WP Unit s K →ₗ[K] K) (f:ι → MvPolynomial (Fin s) K) :
    gather L (∏ i,rename (Prod.mk i) (f i)) =
      ∏ i,L i (rename (Prod.mk ()) (f i)) := by
  have e (i) : f i = ∑ m ∈ (f i).support,(f i).coeff m • monomial m (1:K) := by
    simp only [← map_smul,smul_eq_mul,mul_one]
    exact (f i).as_sum
  conv_rhs =>
    arg 2; ext i; rw [e i]
  have h (i:ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support,rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum,map_sum]
  simp only [h,map_sum,map_smul,smul_eq_mul,Finset.prod_univ_sum,prod_rename_monomial,
    gather_monomial,curry_joinAddEquiv,Finset.prod_mul_distrib]

lemma gather_columns (L:ι → WP Unit s K →ₗ[K] K) (f:ι → WP Unit s K) :
    gather L (∏ i,rename (fun a:Unit × Fin s => (i,a.2)) (f i)) =
      ∏ i,L i (f i) := by
  have h := gather_prod L (fun i => rename Prod.snd (f i))
  have e:(Prod.mk () ∘ (Prod.snd:Unit × Fin s → Fin s)) = id := by ext x; rfl
  simpa only [rename_rename,e,rename_id,AlgHom.id_apply,Function.comp_def] using h

section
variable {p:ℕ} [Fact p.Prime]

def single (m:Fin s →₀ ℕ) : WP Unit s K :=
  rename (Prod.mk ()) (monomial m 1)

lemma undo_factor (L:ι → WP Unit s K →ₗ[K] K) (z:ι → W p s K)
    (m:ι × Fin s →₀ ℕ) :
    gather L (Witt.shift (-z) (monomial m 1)) =
      ∏ i,L i (Witt.shift (fun _:Unit => -z i) (single (m.curry i))) := by
  have hw (i:ι) : W.map (rename (fun a:Unit × Fin s => (i,a.2)))
      (wx (p:=p) (R:=K) ()) = wx i :=
    W.ext fun k => by simp only [W.slot_map,slot_wx,rename_X]
  rw [← gather_columns]
  congr 1
  have e := prod_rename_monomial m.curry (fun _ => (1:K))
  rw [joinAddEquiv_curry,Finset.prod_const_one] at e
  conv_lhs => rw [← e,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [single,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_mul,map_one,map_prod,map_pow,rename_X,algHom_shift,waeval_X,hw,MvPolynomial.algebraMap_eq]
  simp only [shift_X,Pi.neg_apply]

variable {n:ℕ}

def partWeight (p:ℕ) (i:Fin n) : Fin n × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)

def mass (p:ℕ) (m:Fin s →₀ ℕ) := Finsupp.weight (fun j => (p:ℝ)^j.val) m

end
section
variable {p:ℕ}
variable {n:ℕ}
lemma part_mass (m:Fin n × Fin s →₀ ℕ) (i:Fin n) :
    Finsupp.weight (partWeight p i) m = mass p (m.curry i) := by
  rw [weight_eq_sum_curry,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [partWeight,scaledWt,wt,mass]
  · intro j _ h
    simp [partWeight,scaledWt,h,Finsupp.weight_apply]

lemma over_budget {a D r:ℝ} (ha:0 ≤ a) (S:Finset (Fin n))
    (budget:n*a+S.card*D ≤ r) (m:Fin n × Fin s →₀ ℕ)
    (big:r < Finsupp.weight (wt p) m) (each : ∀ i,mass p (m.curry i) ≤ D) :
    ∃ i ∉ S,a < mass p (m.curry i) := by
  by_contra! small
  apply big.not_ge
  rw [weight_eq_sum_curry]
  refine le_trans ?_ budget
  calc
    ∑ i,mass p (m.curry i) ≤ ∑ i,(a+if i ∈ S then D else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (each i).trans (le_add_of_nonneg_left ha)
      · rw [add_zero]; exact small i ‹_›
    _ = _ := by simp [Finset.sum_add_distrib]

end
section
variable {p:ℕ} [Fact p.Prime]
variable {n:ℕ}
lemma gather_zero (z:Fin n → W p s K) (L:Fin n → WP Unit s K →ₗ[K] K)
    {a D r:ℝ} (ha:0 ≤ a) (S:Finset (Fin n)) (budget:n*a+S.card*D ≤ r)
    (kill : ∀ i ∉ S, ∀ u:WP Unit s K,Deg (wt p) D u →
      Jet (fun _ => z i) a u 0 → L i u = 0)
    (f:WP (Fin n) s K) (deg : ∀ i,Deg (partWeight p i) D f)
    (jet:Jet z r f 0) : gather L f = 0 := by
  let g := Witt.shift z f
  have he:f = ∑ m ∈ g.support,g.coeff m • Witt.shift (-z) (monomial m 1) := by
    have h:g = ∑ m ∈ g.support,g.coeff m • monomial m (1:K) := by
      simp only [← map_smul,smul_eq_mul,mul_one]
      exact g.as_sum
    calc
      f = Witt.shift (-z) g := (shift_neg_shift z f).symm
      _ = _ := by conv_lhs => rw [h,map_sum]; simp only [map_smul]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have each (i) : mass p (m.curry i) ≤ D := by
    rw [← part_mass]
    exact ((deg i).shift_scaled (fun j => by by_cases h:j = i <;> simp [h]) z) m hm
  rw [Jet,sub_zero] at jet
  obtain ⟨i,hi,large⟩ := over_budget ha S budget m (jet m hm) each
  rw [map_smul,undo_factor]
  suffices L i (Witt.shift (fun _:Unit => -z i) (single (m.curry i))) = 0 by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this,smul_zero]
  apply kill i hi
  · apply Deg.shift
    rw [single,rename_monomial]
    apply Deg.monomial
    rw [weight_mapDomain]
    exact each i
  · rw [Jet,sub_zero]
    change High _ _ (Witt.shift (fun _:Unit => z i)
      (Witt.shift (-(fun _:Unit => z i)) _))
    rw [shift_shift_neg,single,rename_monomial]
    apply High.monomial
    rw [weight_mapDomain]
    exact large

lemma gather_sum {V:Type} [Fintype V] (P:ι → V → K)
    (L:ι → V → WP Unit s K →ₗ[K] K) :
    ∑ v:ι → V,(∏ i,P i (v i)) • gather (fun i => L i (v i)) =
      gather (fun i => ∑ v,P i v • L i v) := by
  apply (basisMonomials _ K).ext
  intro m
  simp only [coe_basisMonomials,LinearMap.sum_apply,LinearMap.smul_apply,
    gather_monomial,one_mul,smul_eq_mul,Fintype.prod_sum,Finset.prod_mul_distrib]

lemma gather_one (L:ι → WP Unit s K →ₗ[K] K) :
    gather L 1 = ∏ i,L i 1 := by
  simpa using gather_columns L (fun _ => 1)

variable [NeZero s] {d:ℕ}

abbrev SmallCore (p s d:ℕ) := Core p s d (coreRadius s d)

def packet (g:Fin n → Word s) (b:Fin n → SmallCore p s d)
    (P:Fin n → Room p s d → ZMod p) :=
  gather fun i => ∑ v,P i v • scalar (g i) (b i) v

lemma packet_zero (x:Fin n → ℤ) (h:Fin n → Word s)
    (centrality : ∀ i,IsCentral (x i) (h i)) :
    ∀ {p d:ℕ} [Fact p.Prime] {a D r:ℝ},0 ≤ a → (s:ℝ)*D ≤ d/2 →
      ∀ (g:Fin n → Word s) (b:Fin n → SmallCore p s d)
        (P:Fin n → Room p s d → ZMod p) (S:Finset (Fin n)),
      n*a+S.card*D ≤ r →
      (∀ i ∉ S,P i ∈ space p d a (g i ++ h i)) →
      ∀ f:WP (Fin n) s (ZMod p),(∀ i,Deg (partWeight p i) D f) →
      Jet (fun i => (x i:W p s (ZMod p))) r f 0 → packet g b P f = 0 := by
  intro p d _ a D r ha hd g b P S budget good f deg jet
  refine gather_zero _ _ ha S budget ?_ f deg jet
  intro i hi u hu hj
  have z := scalar_jet (x i) (h i) (centrality i) le_rfl hd (g i) (b i)
    (P i) (good i hi) u 0 hu Deg.zero hj
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,dotProduct,map_zero,
    mul_zero,Finset.sum_const_zero,mul_comm] using z

end
end

end FermatCatalanBlocks.Column.Joint

/- A common decoder on the original channels. Based on OpenAI, openai/math 2c4c41bc, ABC/Decoder and Cost, Apache 2.0. -/

namespace FermatCatalanBlocks.Column.Joint

open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical

lemma scale_bounds {s n q t e p m:ℕ} (hs:10^10 ≤ (s:ℝ))
    (lo:1/(s:ℝ)^3*n*q ≤ (t:ℝ)) (hi:(t:ℝ) ≤ 2*(1/(s:ℝ)^3)*n*q)
    (lim:(m:ℝ) ≤ 1/(s:ℝ)^10*n) {a:ℝ}
    (ha:a ≤ 2*coreRadius s (4*s^2*q*p^e)) :
    (s:ℝ)^2*(t*(p:ℝ)^e) ≤ (n:ℝ)*q*(p:ℝ)^e/10000 ∧
    (s:ℝ)*(2*s*q*(p:ℝ)^e) ≤ ((4*s^2*q*p^e:ℕ):ℝ)/2 ∧
    n*a+m*(2*s*q*(p:ℝ)^e) ≤ 1/(s:ℝ)^3*(t*(p:ℝ)^e) := by
  have sp:0 < (s:ℝ) := by linarith
  have u:(s:ℝ)^2*(2*(1/(s:ℝ)^3)) ≤ 1/10000 := by field_simp; linarith
  have v:1/(s:ℝ)^7+1/(s:ℝ)^10*(2*s) ≤ 1/(s:ℝ)^3*(1/(s:ℝ)^3) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (s:ℝ)^2 by positivity) (show 0 ≤ (s:ℝ)-3 by linarith)]
  have A:a ≤ 1/(s:ℝ)^7*q*(p:ℝ)^e := by
    refine ha.trans_eq ?_
    unfold coreRadius
    push_cast
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (s:ℝ)^2*((2*(1/(s:ℝ)^3)*n*q)*(p:ℝ)^e) := by gcongr
      _ = (s:ℝ)^2*(2*(1/(s:ℝ)^3))*(n*q*(p:ℝ)^e) := by ring
      _ ≤ 1/10000*(n*q*(p:ℝ)^e) := by gcongr
      _ = _ := by ring
  · push_cast
    exact le_of_eq (by ring)
  · calc
      _ ≤ n*(1/(s:ℝ)^7*q*(p:ℝ)^e)+1/(s:ℝ)^10*n*(2*s*q*(p:ℝ)^e) := by gcongr
      _ = (1/(s:ℝ)^7+1/(s:ℝ)^10*(2*s))*(n*q*(p:ℝ)^e) := by ring
      _ ≤ (1/(s:ℝ)^3*(1/(s:ℝ)^3))*(n*q*(p:ℝ)^e) := by gcongr
      _ = 1/(s:ℝ)^3*((1/(s:ℝ)^3*n*q)*(p:ℝ)^e) := by ring
      _ ≤ _ := by gcongr

end FermatCatalanBlocks.Column.Joint

/- Equivariant polarization. Adapted from OpenAI, openai/math 2c4c41bc, ABC/Polar, ABC/Homogeneous and RingTheory/AdditivePolynomial, Apache 2.0. -/

namespace OAI.ABC.Polar
open Fintype

structure Moments {I J:Type*} [Fintype I] [Fintype J] (A:I → J → ℤ) : Prop where
  second (v:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)^2 = card I * ∑ j,v j^2
  fourth (v:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)^4 ≤ 3*(card I:ℝ)*(∑ j,v j^2)^2

def SignsStatement:Prop :=
  ∀ Q:ℕ,2 ≤ Q → (∃ b:ℕ,Q = 2^b) → ∀ (J:Type) [Fintype J] (n:ℕ),
    card J ≤ Q → Q^2 ∣ n →
    ∃ A:Fin n → J → ℤ,(∀ i j, |A i j| = 1) ∧ Moments A

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open OAI.ABC.Witt Filter

structure Polarization {I J:Type} [Fintype J] [DecidableEq I]
    (A:I → J → ℤ) (p s:ℕ) [Fact p.Prime] (D d:ℝ) where
  T:WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one:T 1 = 1
  deg (f) (i:I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j,(A i j:W p s (ZMod p))*z j) r (T f) (T g)

def PolarStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A:I → J → ℤ} {s q:ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I:ℝ)*q*(p:ℝ)^(s - 1)/10000)
        ((s:ℝ)*q*(p:ℝ)^(s - 1)))

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open Fintype
variable {I J T:Type*} [Fintype I] [Fintype J] [Fintype T] {A:I → J → ℤ}

lemma Moments.reindex (h:Moments A) (e:T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j,(A i j:ℝ)*v j)^2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j,(A i j:ℝ)*v j)^4)).le.trans (h.fourth v)

lemma Moments.replicate (h:Moments A) : Moments (fun i:T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second,Finset.sum_const,Finset.card_univ,card_prod,nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,card_prod,nsmul_eq_mul,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring

end OAI.ABC.Polar

namespace OAI.ABC.Polar

namespace Signs
open Fintype

section Criterion
variable {I J:Type*} [Fintype I]

lemma criterion (a:I → J → ℝ) (ha : ∀ i j,a i j^2 = 1)
    (hz : ∀ r j k l,r ≠ j → r ≠ k → r ≠ l →
      ∑ i,a i r*a i j*a i k*a i l = 0)
    (v:J → ℝ) (s:Finset J) :
    ∑ i,(∑ j ∈ s,a i j*v j)^2 = card I * ∑ j ∈ s,v j^2 ∧
    ∑ i,(∑ j ∈ s,a i j*v j)^4 ≤ 3*(card I:ℝ)*(∑ j ∈ s,v j^2)^2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s,a i j*v j
    have nr {j} (hj:j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b:I → ℝ) (hb : ∀ j ∈ s, ∑ i,b i*a i j = 0) :
        ∑ i,b i*x i = 0 := by
      simp only [x,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul,hb j hj,zero_mul]
    have sum_zero : ∑ i,a i r*x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r*_), ← pow_two,ha,mul_one]
    have cube_zero : ∑ i,a i r*x i^3 = 0 := by
      simp only [pow_succ,pow_zero,one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2,h4⟩ := ih
    change (∑ i,x i^2) = _ at h2
    change (∑ i,x i^4) ≤ _ at h4
    change (∑ i,(a i r*v r+x i)^2) = _ ∧
      (∑ i,(a i r*v r+x i)^4) ≤ _
    constructor
    · have id (i:I) : (a i r*v r+x i)^2 =
          v r^2+2*v r*(a i r*x i)+x i^2 := by
        linear_combination (v r^2)*ha i r
      simp only [id,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,sum_zero,h2]
      ring
    · have id (i:I) : (a i r*v r+x i)^4 =
          v r^4 +
          4*v r^3*(a i r*x i) +
          6*v r^2*x i^2 +
          4*v r*(a i r*x i^3) +
          x i^4 := by
        linear_combination ((a i r^2+1)*v r^4+4*a i r*v r^3*x i +
          6*v r^2*x i^2)*ha i r
      simp only [id,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,sum_zero,cube_zero,h2]
      have hp:0 ≤ 2*(card I:ℝ)*v r^4 := by positivity
      linear_combination h4+hp

end Criterion

section BCH
variable {F:Type*} [Field F] [CharP F 2]

lemma sidon (a b c d:F) (hb:a ≠ b) (hc:a ≠ c) (hd:a ≠ d)
    (hs:a+b+c+d = 0) :
    a^3+b^3+c^3+d^3 ≠ 0 := by
  have h:a^3+b^3+c^3+d^3 = (a+b)*(a+c)*(a+d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)

lemma exists_char [Finite F] : ∃ χ:AddChar F ℤ,χ.IsPrimitive := by
  let:Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1:ℤ)^2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x,hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide

lemma bch [Fintype F] {J:Type*} [Fintype J] (x:J ↪ F) :
    ∃ A:F × F → J → ℤ,(∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ,hχ⟩ := exists_char (F := F)
  let A (i:F × F) (j:J) := χ (i.1*x j+i.2*x j^3)
  have hsq (i:F × F) (j:J) : A i j^2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one]
  refine ⟨A,fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j:ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l,r ≠ j → r ≠ k → r ≠ l →
      ∑ i,(A i r:ℝ)*A i j*A i k*A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1,fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r+x j+x k+x l
  let b := x r^3+x j^3+x k^3+x l^3
  have hprod (i:F × F) : A i r*A i j*A i k*A i l = χ (i.1*a)*χ (i.2*b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a,b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ,AddChar.sum_mulShift b hχ]
  by_cases ha:a = 0
  · have hb:b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]

end BCH

end Signs
open Fintype

lemma signs:SignsStatement := by
  rintro Q hQ ⟨b,rfl⟩ J _ n hJ ⟨t,ht⟩
  let F := GaloisField 2 b
  let:Fintype F := Fintype.ofFinite _
  have hF:card F = 2^b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A,ha,hm⟩ := Signs.bch x
  let e:Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod,Fintype.card_fin,ht,hF]
    ring)
  exact ⟨fun i ↦ A (e i).2,fun _ _ ↦ ha _ _,hm.replicate.reindex e⟩

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {I J:Type*} [Fintype J] {K:Type*} [CommRing K] {p s:ℕ} [Fact p.Prime]

def encode (A:I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j,(A i j:K)*x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add,Finset.sum_add_distrib]
variable (A:I → J → ℤ)

lemma encode_apply (x:J → K) (i:I) : encode A x i = ∑ j,(A i j:K)*x j := rfl

lemma map_encode {L:Type*} [CommRing L] (g:K →+* L) (x:J → K) (i:I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]
variable (p) in
def pull:WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))

lemma waeval_pull {L:Type*} [CommRing L] [Algebra K L]
    (x:J → W p s L) (f:WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull,algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f
variable (p)

lemma constantCoeff_pull (f:WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0:J → W p s K) f

lemma invDeriv_pull (m:J × Fin s →₀ ℕ) (f:WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f,monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x:J → W p s (WP J s (WP J s K)) := wx
  let y:J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g:WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g:WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0:invDeriv p m (pull p A f) = (waeval (y+x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _),waeval_invDeriv]
    rfl
  rw [e0,add_comm y x,waeval_pull,map_add,waeval_add,coeff_sum_apply,map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull,ex,ey,mul_comm,coeff_C_mul_apply,coeff_map_apply]
  rw [mul_comm,C_mul', ← map_smul,smul_monomial,smul_eq_mul,mul_one]

lemma homog_encode (i:I) :
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j:W p s K))) (WHomog.wx (i := j))
variable {p}

lemma pull_homog {d:ℝ} {f:WP I s K}
    (hf:Homog (wt p) d f) : Homog (wt p) d (pull p A f) :=
  hf.waeval_wt (homog_encode p A)

lemma pull_deg {d:ℝ} {f:WP I s K}
    (hf:Deg (wt p) d f) : Deg (wt p) d (pull p A f) :=
  hf.waeval_wt (fun i => (homog_encode p A i).deg)

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open MvPolynomial
variable {K V σ:Type*} [Field K] [AddCommGroup V] [Module K V]

def PerfectOn (b:V →ₗ[K] V →ₗ[K] K) (S:Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair

namespace PerfectOn
variable {b:V →ₗ[K] V →ₗ[K] K} {S:Submodule K V}

lemma flip (h:PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h

lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S,(∀ y ∈ S,b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi:Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y,hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩

lemma ext_right (h:PerfectOn b S) {x x':V} (hx:x ∈ S) (hx':x' ∈ S)
    (e : ∀ y ∈ S,b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let:f.IsPerfPair := h
  have he:(⟨x,hx⟩ : S) = ⟨x',hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he

def response (h:PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI:f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)

lemma mem_response (h:PerfectOn b S) (l:Module.Dual K V) :
    h.response l ∈ S := (show ∀ x:S,(x:V) ∈ S from Subtype.property) _

lemma apply_response (h:PerfectOn b S) (l:Module.Dual K V) {y:V} (hy:y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI:f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y,hy⟩

end PerfectOn

lemma detect_monomial (f:MvPolynomial σ K →ₗ[K] V) {x:MvPolynomial σ K} (h:f x ≠ 0) :
    ∃ m ∈ x.support,f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum,map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul,smul_zero,smul_monomial,smul_eq_mul,mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)
variable {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M:Type*} [AddCommMonoid M]

def GradedPair (b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w:σ → M) : Prop :=
  ∀ ⦃m n:σ →₀ ℕ⦄,b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n

namespace GradedPair
variable {w:σ → M}

lemma flip (h:GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm

lemma detect_overlap (h:GradedPair b w) {x y:MvPolynomial σ K} (hxy:b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support,Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m,hm,h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n,hn,h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m,hm,n,hn,h h''⟩

lemma detect_support (h:GradedPair b w) {S:Set (σ →₀ ℕ)}
    (hp:PerfectOn b (restrictSupport K S))
    {x:MvPolynomial σ K} (hx:x ∈ restrictSupport K S) {m:σ →₀ ℕ}
    (hm:m ∈ x.support) :
    ∃ n ∈ S,Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx':x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff,support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S,b y x' ≠ 0 := by
    by_contra! hc
    have e:x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      simpa [x',coeff_weightedHomogeneousComponent] using
        congrArg (MvPolynomial.coeff m) e)
  obtain ⟨y,hy,h'⟩ := hex
  obtain ⟨n,hn,hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a,ha,hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n,hy hn,e,fun hc => ?_⟩
  obtain ⟨a',ha',hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub,hc,sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x',coeff_weightedHomogeneousComponent, ← h hna',e])

end GradedPair

end OAI.ABC.Polar

namespace OAI.ABC.Homogeneous
open MvPolynomial
variable {R S M σ τ:Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w:σ → M} {v:τ → M} {m:M} {f:MvPolynomial σ R}

lemma induction_on_C_add_X
    {motive:(m:M) → (p:MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf:IsWeightedHomogeneous w f m)
    (zero : ∀ n,motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a:R,motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq,motive n p hp → motive n q hq → motive n (p+q) (hp.add hq))
    (mul_X : ∀ n p i hp,motive n p hp →
      motive (n+w i) (p*X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n,hn,ih⟩ : ∃ n hn,motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn,motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_,_,C a⟩
      · rintro p i ⟨n,hp,H⟩
        exact ⟨_,_,mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp:p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih

lemma smul (hf:IsWeightedHomogeneous w f m) (r:R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf

lemma aeval [Algebra R S] (hf:IsWeightedHomogeneous w f m)
    {g:σ → MvPolynomial τ S}
    (hg : ∀ i,IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C,MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul,aeval_X]; exact hp.mul (hg i)

lemma rename (hf:IsWeightedHomogeneous w f m) {g:σ → τ}
    (hg : ∀ i,v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))

lemma reweight {N:Type*} [AddCommMonoid N] (hf:IsWeightedHomogeneous w f m)
    (φ:M →+ N) {w':σ → N} (hw : ∀ i,w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)

lemma sub {T:Type*} [CommRing T] {p q:MvPolynomial σ T}
    (hp:IsWeightedHomogeneous w p m) (hq:IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq

end OAI.ABC.Homogeneous

namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial

abbrev Action (σ K:Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)

namespace Action
variable {σ K:Type*} [Field K]
open scoped IsMulCommutative in
lemma exists_of_commute (op:σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j,Commute (op i) (op j)) : ∃ a:Action σ K, ∀ i,a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have:IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact h i j)
  let f:σ → S := fun i => ⟨op i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (aeval f),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl
variable (a:Action σ K)

lemma C_apply (r:K) (x:MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq,a.commutes]; rfl

def pair:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)

lemma pair_apply (u x:MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl

lemma pair_mul (u v x:MvPolynomial σ K) : a.pair (u*v) x = a.pair u (a v x) := by
  rw [pair_apply,map_mul]; rfl

lemma pair_one (x:MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply,map_one]; rfl

def Lowers (w:σ → ℝ) : Prop :=
  ∀ (i:σ) {g:MvPolynomial σ K} {d:ℝ},Homog w d g → Homog w (d - w i) (a (X i) g)

namespace Lowers
variable {a} {w:σ → ℝ}

lemma homog (ha:a.Lowers w) {u g:MvPolynomial σ K} {e d:ℝ}
    (hu:Homog w e u) (hg:Homog w d g) : Homog w (d - e) (a u g) := by
  have hu':IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply,sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add,LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm,map_mul, ← sub_sub]
    exact ha i (ih hg)

lemma graded (ha:a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))

lemma deg (ha:a.Lowers w) {u g:MvPolynomial σ K} {e d:ℝ}
    (hu:Low w e u) (hg:Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum,map_sum,LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum,map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))

end Lowers

end Action

lemma weight_induction {P:ℝ → Prop} (d:ℝ)
    (neg : ∀ e,e < 0 → P e)
    (step : ∀ e,0 ≤ e → (∀ t,t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)
variable {σ K:Type*} [Field K]

abbrev through (K:Type*) [Field K] (w:σ → ℝ) (d:ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}

lemma Action.Lowers.perfect [Finite σ] {a:Action σ K} {w:σ → ℝ}
    (ha:a.Lowers w) (hw : ∀ i,1 ≤ w i) {d:ℝ}
    (kernel : ∀ g,Deg w d g → constantCoeff g = 0 → (∀ i,a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i:σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have:Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have:FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g,Deg w e g → (∀ u,Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))

lemma intertwine {V W:Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a:MvPolynomial σ K →ₐ[K] Module.End K V) (b:MvPolynomial σ K →ₐ[K] Module.End K W)
    (f:V →ₗ[K] W) (hf : ∀ i v,f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq,a.commutes,b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | mul_X _ i ih =>
    rw [map_mul,map_mul,Module.End.mul_apply,ih,hf]
    rfl

lemma Action.commutes_with (a:Action σ K) (f:Module.End K (MvPolynomial σ K))
    (h : ∀ i x,f (a (X i) x) = a (X i) (f x)) (u x:MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x

lemma GradedPair.apply_response_all {w:σ → ℝ} {d:ℝ}
    {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h:GradedPair b w)
    (hp:PerfectOn b (through K w d)) (l:Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m,d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y:MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m,_,hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm':b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n,hn,h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)

lemma PerfectOn.ext_monomial {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w:σ → ℝ} {d:ℝ} (hp:PerfectOn b (through K w d))
    {g f:MvPolynomial σ K} (hg:Deg w d g) (hf:Deg w d f)
    (h : ∀ m,Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m,hm,e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))

lemma GradedPair.zero_of_deg_lt {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w:σ → ℝ} {d e:ℝ} (hb:GradedPair b w)
    {u f:MvPolynomial σ K} (hu:Homog w e u) (hf:Deg w d f) (h:d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m,hm,n,hn,e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))

lemma Action.Lowers.deg' {a:Action σ K} {w:σ → ℝ} (ha:a.Lowers w) (hw : ∀ i,0 ≤ w i)
    (u) {d:ℝ} {g} (hg:Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg

end OAI.ABC.Polar

namespace OAI.RingTheory
open Polynomial
variable {p:ℕ} {R S:Type*} [CommRing R] [CommRing S] {f g:R[X]} {h:S[X]}

def IsAdditivePolynomial (p:ℕ) (f:R[X]) : Prop :=
  ∀ i,f.coeff i ≠ 0 → ∃ n:ℕ,i = p^n

section
variable [Fact p.Prime]

variable [CharP R p] [IsDomain R] [Infinite R]

lemma IsAdditivePolynomial.of_eval_add
    (h : ∀ x y:R,f.eval (x+y) = f.eval x+f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x:R) : taylor x f = f+C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply,eval_comp,Polynomial.eval_add,eval_X,eval_C,
      Polynomial.eval_add,eval_C,h]
  have hd (i:ℕ) (hi:i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff,ht,eval_C,coeff_add,coeff_C,if_neg hi,add_zero]
  intro n hn
  have hpos:n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega),coeff_C,if_neg (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))

end
end OAI.RingTheory

namespace OAI.ABC.Polar
open MvPolynomial OAI.RingTheory
variable {K σ:Type*} [Field K] [Infinite K] [Finite σ]

lemma single_of_eval_add (p:ℕ) [Fact p.Prime] [CharP K p]
    {base:Set σ} {f:MvPolynomial σ K}
    (h : ∀ x y z:σ → K,(∀ i ∈ base,z i = x i+y i) → eval z f = eval x f+eval y f)
    {m:σ →₀ ℕ} (hm:m ∈ f.support) :
    ∃ i ∈ base, ∃ e:ℕ,m = Finsupp.single i (p^e) := by
  classical
  let := Fintype.ofFinite σ
  let F:(σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i:σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t:Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj:j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x+y) (g i) = Polynomial.aeval x (g i)+Polynomial.aeval y (g i)
    rw [axis,axis,axis,Pi.single_add,map_add]
  have repr:f = ∑ i ∈ base.toFinset,Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply,aeval_X,axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply,hi]
  rw [repr,mem_support_iff,coeff_sum] at hm
  obtain ⟨i,hi,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range,coeff_sum] at hm
  obtain ⟨n,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul,smul_eq_mul,coeff_X_pow] at hm
  obtain ⟨e,rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i,Set.mem_toFinset.mp hi,e,by symm; simpa using right_ne_zero_of_mul hm⟩

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p) in
def tests (i:I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1,0) (p^i.2.val)

lemma tests_ne_zero (i:I × Fin s) : tests p i ≠ 0 := by
  simp [tests,(Fact.out (p := p.Prime)).ne_zero]

private lemma additive_monomials [Finite I] [CharP K p] (f:WP I s K)
    (h : ∀ x y:I → W p s (AlgebraicClosure K),
      waeval (x+y) f = waeval x f+waeval y f)
    {m:I × Fin s →₀ ℕ} (hm:m ∈ f.support) :
    ∃ i:I, ∃ e:ℕ,m = Finsupp.single (i,0) (p^e) := by
  let L := AlgebraicClosure K
  let F:(I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y:I → W p s L) (hx : ∀ i,W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p:W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have:x - y = p • z := funext fun i => by rw [hz,Pi.smul_apply,nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub,this,map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  let g := map (algebraMap K L) f
  let pack (x:I × Fin s → L) (i:I) : W p s L := W.mk fun j => x (i,j)
  have he x:eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z:I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0},z i = x i+y i) :
      eval z g = eval x g+eval y g := by
    rw [he,he,he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply,map_add]; exact hz (i,0) rfl
  have hm':m ∈ g.support := by
    rw [mem_support_iff,coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i,j⟩,hj,e,he⟩ := single_of_eval_add p h' hm'
  exact ⟨i,e,(show j = 0 from hj) ▸ he⟩
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] {K:Type} [Field K]
private lemma additive_of_invDeriv_constant (f:WP I s K)
    (h : ∀ m ≠ 0,invDeriv p m f = C (f.coeff m))
    {L:Type} [Field L] [Algebra K L] (x y:I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x+y) g = waeval x g+waeval y g := by
  suffices waeval (x+y) f - waeval (x+0) f =
      waeval (0+y) f - waeval (0+0:I → W p s L) f by
    rw [add_zero,zero_add,zero_add,waeval_zero] at this
    simp only [map_sub,waeval_C]
    rw [sub_eq_iff_eq_add.mp this,add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm:m = 0
  · subst m
    simp
  · rw [h m hm,waeval_C,waeval_C]

end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
private lemma exists_wlower :
    ∃ a:Action (I × Fin s) K, ∀ i,a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,invDeriv_comm]
variable (p) in
def wlower:Action (I × Fin s) K := (exists_wlower (p := p)).choose
variable (p) in
lemma wlower_X (i:I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i

lemma shift_wlower (z:I → W p s K) (u f:WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..
variable (p) in
lemma invDeriv_wlower (m:I × Fin s →₀ ℕ) (u f:WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..
variable (p) in
lemma coeff_wlower (m:I × Fin s →₀ ℕ) (u f:WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p,invDeriv_wlower,Action.pair_apply]
variable (p)
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] {K:Type} [Field K]
variable (p)
lemma slot_weight_ge_one {m:I × Fin s →₀ ℕ} (hm:m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1:I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have:1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this
end
section
variable {I:Type} {p s:ℕ} [NeZero s] {K:Type} [Field K]
variable (p)
lemma wt_tests (i:I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests,wt,Finsupp.weight_single]

end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p)
lemma wlower_scaled (v:I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests,Finsupp.weight_single,scaledWt,wt,mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)

lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e:scaledWt p (1:I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1
variable [CharP K p]

lemma wlower_kernel [Finite I] {d:ℝ} (hd:d < (p:ℝ)^s)
    (g:WP I s K) (hg:Deg (wt p) d g)
    (h : ∀ i,wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m:I × Fin s →₀ ℕ) (hm:m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower,h i,map_zero]
    ext m
    by_cases hm:m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C,if_neg (Ne.symm hm)]
    by_contra h0
    have hm':m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff,coeff_C,Ne.symm hm] using h0
    obtain ⟨i,n,rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn:n < s := (pow_lt_pow_iff_right₀ (show 1 < (p:ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt,Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i,⟨n,hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X,h,map_zero]

lemma wlower_perfect [Finite I] {d:ℝ} (hd:d < (p:ℝ)^s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h,h0,map_zero]

end
end OAI.ABC.Polar

namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {I J:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p)

def additive (i:I × Fin s) : WP I s K :=
  X (i.1,0)^(p^i.2.val)

lemma tests_injective:Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw:wt p i = wt p j := by rw [← wt_tests, ← wt_tests,h]
  have e:i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p:ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1,0)
  simp [tests,ne_comm.mp he,(Fact.out (p := p.Prime)).ne_zero] at this

lemma coeff_tests_additive (i j:I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive,coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_unit (u:WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply,Action.C_apply, ← C_mul',mul_one]
  | add _ _ h₁ h₂ => simp only [map_add,LinearMap.add_apply,h₁,h₂]
  | mul_X u i _ =>
    have:wlower p (X i) (1:WP I s K) = 0 := by
      rw [wlower_X, ← C_1,invDeriv_C,if_neg (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul,this]
    simp
variable [CharP K p]

lemma wlower_X_additive (i j:I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _),waeval_invDeriv,additive]
  rw [map_pow,waeval_X, ← W.base_apply,map_add,W.base_map,base_wx,base_wx,
      add_pow_char_pow, ← C_pow,coeff_add_apply,coeff_C_apply,
      if_neg (Ne.symm (tests_ne_zero j)),zero_add,
      coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl

lemma pair_additive (u:WP I s K) (i:I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply,Action.C_apply, ← C_mul']
    simp [additive,(Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add,LinearMap.add_apply,coeff_add_apply,h₁,h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul,wlower_X_additive,coeff_mul_X']
    by_cases h:i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h,Ne.symm h]
section
variable [Fintype J]
lemma pull_additive (A:I → J → ℤ) (i:I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j,C (A i.1 j:K)*additive p (j,i.2) := by
  rw [additive,pull,map_pow,waeval_X, ← W.base_apply,map_encode,encode_apply,sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow,base_wx,map_intCast, ← iterateFrobenius_def,map_intCast]
  rfl
end
section
variable [Fintype I] [Fintype J]
variable (A:I → J → ℤ)

def image (j:J × Fin s) : WP I s K :=
  have h:wt p j < (p:ℝ)^s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)

lemma pair_image (j:J × Fin s) (f:WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)

lemma image_homog (j:J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h:wt p j < (p:ℝ)^s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -,e,hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm

lemma image_coeff (i:I) (j:J) (h:Fin s) :
    (image p A (j,h)).coeff (Finsupp.single (i,h) 1) = (A i j:K) := by
  classical
  rw [← pair_additive p,pair_image,pull_additive,coeff_sum_apply]
  simp only [coeff_C_mul_apply,coeff_tests_additive]
  simp

lemma chain_image (j:J × Fin s) (f:WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X,invDeriv_pull]
  apply congrArg
  ext m
  rw [coeff_wlower,pair_image,coeff_sum_apply]
  simp only [coeff_monomial_apply,Finset.sum_ite_eq',mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]

lemma chain_poly (u:WP J s K) (f:WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply,aeval_X]
  exact chain_image ..

lemma pair_pull (u:WP J s K) (f:WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly,constantCoeff_pull,Action.pair_apply]

end
end OAI.ABC.Polar

section
open MvPolynomial

namespace OAI.ABC.Polar

structure Retraction {I J K:Type*} [CommSemiring K]
    (wI:I → ℕ) (wJ:J → ℕ) (E:J → MvPolynomial I K) (D:ℕ) (cap:I → ℕ) where
  L:MvPolynomial I K →ₗ[K] MvPolynomial J K
  one:L 1 = 1
  homog {g:MvPolynomial I K} {d:ℕ} (hg:IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j:J) {g:MvPolynomial I K} {d:ℕ} (hg:IsWeightedHomogeneous wI g d)
      (hD:wJ j+d ≤ D) :
    L (E j*g) = X j*L g
  kill (i:I) (g:MvPolynomial I K) : L (X i^cap i*g) = 0

def linForm {I J K:Type*} [Fintype I] [CommSemiring K]
    (A:I → J → K) (j:J) : MvPolynomial I K :=
  ∑ i,A i j • X i

abbrev LineRetraction {I J K:Type*} [Fintype I] [CommSemiring K]
    (A:I → J → K) (d q:ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)

def genWeight {I:Type*} {s:ℕ} (p:ℕ) (x:I × Fin s) : ℕ := p^x.2.val

def genCap {I:Type*} {s:ℕ} (p q:ℕ) (x:I × Fin s) : ℕ :=
  q*p^(s - 1 - x.2.val)

abbrev TriRetraction {I J:Type*} {p s:ℕ}
    (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q:ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)

def TriRetractionStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D:ℕ} [Fact p.Prime]
    {A:I → J → ZMod p} {b:J → I → ZMod p}
    {E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i,b j i*A i l = if j = l then 1 else 0) →
  (∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h,(E (j,h)).coeff (Finsupp.single (i,h) 1) = A i j) →
  LineRetraction A d q →
  D/(p^(s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)

end OAI.ABC.Polar
end

section
open MvPolynomial

namespace OAI.ABC.Polar
variable {I J:Type*}

namespace Retraction
variable {K:Type*} [CommSemiring K]
  {wI:I → ℕ} {wJ:J → ℕ} {E:J → MvPolynomial I K}
  {D:ℕ} {cap:I → ℕ} (r:Retraction wI wJ E D cap)

lemma aeval_mul (hE : ∀ j,IsWeightedHomogeneous wI (E j) (wJ j))
    {f:MvPolynomial J K} {g:MvPolynomial I K} {m n:ℕ}
    (hf:IsWeightedHomogeneous wJ f m) (hg:IsWeightedHomogeneous wI g n)
    (hD:m+n ≤ D) :
    r.L (aeval E f*g) = f*r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C,algebraMap_eq,C_mul',C_mul',map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add,add_mul,add_mul,map_add,hp hD,hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i),map_mul (aeval E),aeval_X,mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega),ih (by omega),mul_assoc]

lemma kill_support {g:MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i,cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i,hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi),monomial_add_single,
    mul_comm,r.kill]

end Retraction

lemma TriRetraction.kill_channel {p s D q:ℕ}
    {E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r:TriRetraction E D q) (i:I)
    {g:MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support,s*q*p^(s - 1) < ∑ h:Fin s,d (i,h)*p^h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _:Fin s,q*p^(s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i,a)*p^a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q*p^(s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q*p^k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]

end OAI.ABC.Polar
end

namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {I J:Type}

lemma weight_wt (m:I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m:ℝ) := by
  have:wt (σ := I) (s := s) p = fun i => (genWeight p i:ℝ) := by
    ext; simp [wt,genWeight]
  rw [this,Witt.weight_natCast]

lemma homog_wt_iff {K:Type*} [Field K] {g:WP I s K} {n:ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog,OnSupp,weight_wt,mem_support_iff,IsWeightedHomogeneous]
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

lemma image_isWeightedHomogeneous (A:I → J → ℤ) (j:J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight,wt] using image_homog p A j
variable {A:I → J → ℤ} {D q:ℕ}
    (r:TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD:(D:ℝ) < (p:ℝ)^s)

def transfer:WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)

lemma transfer_deg (g:WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _

lemma pair_transfer (g:WP J s (ZMod p)) {u:WP I s (ZMod p)} (hu:Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu

lemma ret_monomial_homog (m:I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt,homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)

lemma support_transfer (g:WP J s (ZMod p)) {m}
    (hm:m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support,Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m',hm',e,hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k,hk,n,hn',e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n,hn',by rw [← e',ret_monomial_homog r m' _ hk,e]⟩

lemma transfer_one:transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm:m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)),r.one,Action.pair_one]
    simp
  rw [coeff_one,if_neg (Ne.symm hm)]
  by_contra h
  obtain ⟨n,hn,e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one,Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e,hn,map_zero]; exact zero_lt_one)

lemma transfer_axis [DecidableEq I] (g:WP J s (ZMod p)) (i:I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s:ℝ)*q*(p:ℝ)^(s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j:I) : ℝ := if j = i then 1 else 0
  obtain ⟨m',hm',e,hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec:Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h:Fin s,m' (i,h)*p^h.val) : ℝ) := by
    rw [Finsupp.weight_apply,Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt,v,wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x:I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt,v], ← e,ec]
  suffices (∑ h:Fin s,m' (i,h)*p^h.val) ≤ s*q*p^(s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)

lemma pull_wlower_transfer {g:WP J s (ZMod p)} (hg:Deg (wt p) D g)
    {m:ℕ} {u:WP I s (ZMod p)} (hu:IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv:IsWeightedHomogeneous (genWeight p) (monomial d (1:ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n+m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]

lemma shift_transfer {g:WP J s (ZMod p)} (hg:Deg (wt p) D g)
    (z:J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm),Action.pair_apply,Action.pair_apply,
    ← shift_wlower, ← shift_wlower,constantCoeff_shift,constantCoeff_shift,
    ← waeval_pull,pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]

lemma jet_transfer {f g:WP J s (ZMod p)} (hf:Deg (wt p) D f) (hg:Deg (wt p) D g)
    {z:J → W p s (ZMod p)} {b:ℝ}
    (h:Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub,shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n,hn,e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e

end OAI.ABC.Polar

section
open MvPolynomial

namespace OAI.ABC.Polar.OpExtension
variable {I Ω K:Type*} [CommSemiring K]
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι:I → Ω) (L:MvPolynomial I K →ₗ[K] MvPolynomial Ω K)

private def separate:(MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => includeLeft («S» := K) (X i)) (fun j => includeRight (X j)))

private lemma separate_rename (hι:Function.Injective ι) (g:(MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1:(MvPolynomial Ω K)) := by
  have:(separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i:1
    rw [AlgHom.comp_apply,rename_X,separate,aeval_X,hι.extend_apply]
  exact DFunLike.congr_fun this g

private lemma separate_outside {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1:(MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename («R» := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have:(separate ι).comp e = includeRight.comp e := by
    ext j:1
    dsimp [e]
    rw [rename_X,separate,aeval_X,Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g,rfl⟩ := hh
  exact DFunLike.congr_fun this g

def extend (ι:I → Ω) (L:(MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap

lemma extend_rename_mul (hι:Function.Injective ι) (g:(MvPolynomial I K))
    {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g*h) = L g*h := by
  rw [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_rename ι hι,separate_outside ι hh,
    tmul_mul_tmul,mul_one,one_mul,TensorProduct.lift.tmul]
  rfl

lemma extend_one (hι:Function.Injective ι) (hL:L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one,hL,mul_one] using extend_rename_mul ι L hι 1 (one_mem _)

lemma extend_mul_outside {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) (f:(MvPolynomial Ω K)) :
    extend ι L (h*f) = h*extend ι L f := by
  simp only [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul,one_mul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q

lemma extend_kill (hι:Function.Injective ι) {x:(MvPolynomial I K)}
    (hL : ∀ g,L (x*g) = 0) (f:(MvPolynomial Ω K)) :
    extend ι L (rename ι x*f) = 0 := by
  simp only [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul,TensorProduct.lift.tmul]
    change L (x*g)*_ = _
    rw [hL,zero_mul]
variable {w:Ω → ℕ} {wi:I → ℕ} {s:ℕ}

private lemma separate_induction (hscale : ∀ i,w (ι i) = s*wi i)
    (P:(MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n,P 0 n)
    (add : ∀ f g n,P f n → P g n → P (f+g) n)
    (mul : ∀ (g:(MvPolynomial I K)) a (h:(MvPolynomial Ω K)) b,IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g*h) (s*a+b))
    {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g:(MvPolynomial I K)) a (h:(MvPolynomial Ω K)) b,IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f*(rename ι g*h)) (n+(s*a+b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul,rename_C,mul_assoc,zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc,add_assoc]
    by_cases hx:x ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := hx
      rw [hscale, ← add_assoc (s*_), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm:X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_,hx,rfl⟩
      rw [mul_left_comm (X x),add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)

lemma extend_homog (hι:Function.Injective ι)
    (hscale : ∀ i,w (ι i) = s*wi i)
    (hL : ∀ {g a},IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s*a))
    {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh

lemma extend_intertwines (hι:Function.Injective ι)
    (hscale : ∀ i,w (ι i) = s*wi i)
    {x:(MvPolynomial I K)} {y:(MvPolynomial Ω K)} {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n)
    (hL : ∀ {g a},IsWeightedHomogeneous wi g a → s*a ≤ n → L (x*g) = y*L g) :
    extend ι L (rename ι x*f) = y*extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x*f) = y*extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add,map_add,hp hm,hq hm,map_add,mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul,extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs,hL hg (by omega),mul_assoc]

end OAI.ABC.Polar.OpExtension
end

section
open MvPolynomial

namespace OAI.ABC.Polar.Digit
variable {I J K:Type*} [CommSemiring K]

private def lo (t:ℕ) (d:I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)

private def hi (t:ℕ) (d:I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)

private lemma split {t:ℕ} (ht:0 < t) (d:I →₀ ℕ) :
    ∃ l h,(∀ i,l i < t) ∧ d = l+t • h :=
  ⟨lo t d,hi t d,fun _ => Nat.mod_lt _ ht,by
    ext i; simp [lo,hi,Nat.mod_add_div]⟩
variable (t:ℕ) (u:I → MvPolynomial J K)
  (L:MvPolynomial I K →ₗ[K] MvPolynomial J K)

def splice:MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1:K))*expand t (L (monomial (hi t d) 1))
variable {t}

private lemma splice_monomial_one (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t) (h:I →₀ ℕ) :
    splice t u L (monomial (l+t • h) 1) =
      aeval u (monomial l (1:K))*expand t (L (monomial h 1)) := by
  have hlo:lo t (l+t • h) = l := by
    ext; simp [lo,Nat.mod_eq_of_lt (hl _)]
  have hhi:hi t (l+t • h) = h := by
    ext; simp [hi,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l+t • h) (1:K) = basisMonomials I K (l+t • h)
    by rw [coe_basisMonomials]]
  rw [splice,Module.Basis.constr_basis,hlo,hhi]

private lemma splice_monomial (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t)
    (h:I →₀ ℕ) (c:K) :
    splice t u L (monomial (l+t • h) c) =
      aeval u (monomial l (1:K))*expand t (L (monomial h c)) := by
  have hscale (d:I →₀ ℕ) : monomial d c = c • monomial d (1:K) := by
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [hscale,map_smul,splice_monomial_one u L ht hl,
    hscale h,map_smul,map_smul,mul_smul_comm]

lemma splice_mul_expand (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t)
    (g:MvPolynomial I K) :
    splice t u L (monomial l 1*expand t g) =
      aeval u (monomial l (1:K))*expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial,monomial_mul,one_mul,splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add,mul_add,ha,hb]

lemma splice_one (ht:0 < t) (hL:L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0:monomial (0:I →₀ ℕ) (1:K) = 1 := rfl
  simpa only [h0,hL,map_one,one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1

private lemma monomial_split (l h:I →₀ ℕ) (c:K) :
    monomial (l+t • h) c = monomial l 1*expand t (monomial h c) := by
  rw [expand_monomial,monomial_mul,one_mul]

lemma splice_kill (ht:0 < t) {f:MvPolynomial I K}
    (hL : ∀ g,L (f*g) = 0) (g:MvPolynomial I K) :
    splice t u L (expand t f*g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | monomial d c =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    rw [monomial_split,mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl,hL,map_zero,mul_zero]
variable {wI:I → ℕ} {wJ:J → ℕ}

private lemma expand_homog {g:MvPolynomial I K} {a:ℕ}
    (hg:IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t*a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul,hd,smul_eq_mul])

lemma splice_homog (ht:0 < t) (hu : ∀ i,IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a},IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g:MvPolynomial I K} {b:ℕ} (hg:IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd,map_add,map_nsmul,smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))

private lemma low_carry {l:I →₀ ℕ} (hl : ∀ i,l i < t) (i:I) :
    (∀ k,(l+Finsupp.single i 1:I →₀ ℕ) k < t) ∨
      ∃ l':I →₀ ℕ,(∀ k,l' k < t) ∧
        l+Finsupp.single i 1 = l'+Finsupp.single i t := by
  classical
  by_cases h:l i+1 < t
  · left
    intro k
    by_cases hk:k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h':l i+1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk:k = i
      · simp [hk,h']
      · simp [Finsupp.single_eq_of_ne hk,hk]

lemma splice_X_mul (ht:0 < t) {i:I} {j:J} (hu:u i = X j) {D:ℕ}
    (hL : ∀ {f a},IsWeightedHomogeneous wI f a → wI i+a ≤ D →
      L (X i*f) = X j*L f)
    {g:MvPolynomial I K} {b:ℕ} (hg:IsWeightedHomogeneous wI g b)
    (hb:(wI i+b)/t ≤ D) :
    splice t u L (X i*g) = X j*splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial d r hd =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    have hX:X i*monomial l (1:K) = monomial (l+Finsupp.single i 1) 1 := by
      rw [monomial_add_single,pow_one,mul_comm]
    rw [monomial_split,splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u),hX]
    rcases low_carry hl i with hlow | ⟨l',hl',he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw:wI i+Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht,mul_comm,mul_add, ← hd,map_add,map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add,Finsupp.weight_single,smul_eq_mul] at hw
        omega
      rw [he,monomial_add_single, ← expand_X,mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t),expand_X,expand_X,
        map_mul (aeval u),map_pow,aeval_X,hu,mul_assoc]

end OAI.ABC.Polar.Digit
end

section
open MvPolynomial

namespace OAI.ABC.Polar
variable {I J K:Type*} [Fintype I] [CommRing K]

lemma linForm_homog (A:I → J → K) (j:J) (w:ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)

namespace Split
open Sum
variable (A:I → J → K)

def π:MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))

lemma π_inr (j:J) : π A (X (inr j)) = linForm A j := by simp [π]

lemma π_inl (g:MvPolynomial I K) : π A (rename inl g) = g := by
  have:(π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g

lemma π_homog {w n:ℕ} {g:MvPolynomial (I ⊕ J) K}
    (hg:IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..

def error (j:J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)

lemma π_error (j:J) : π A (error A j) = 0 := by rw [error,map_sub,π_inr,π_inl,sub_self]
variable [Fintype J] (b:J → I → K)

def ψ:MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j,b j i • error A j)

lemma ψ_homog {w n:ℕ} {g:MvPolynomial I K}
    (hg:IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _

lemma ψ_X (i:I) : ψ A b (X i) = X (inl i) + ∑ j,b j i • error A j :=
  aeval_X _ _

lemma π_ψ (g:MvPolynomial I K) : π A (ψ A b g) = g := by
  have:(π A).comp (ψ A b) = .id _ _ := by
    ext i:1
    rw [AlgHom.comp_apply,ψ_X,map_add,map_sum]
    simp only [map_smul,π_error,smul_zero,Finset.sum_const_zero,add_zero]
    simp [π]
  exact DFunLike.congr_fun this g

lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i,b j i*A i k = if j = k then 1 else 0) (j:J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k:J) : ∑ i,A i j*b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm,map_sum]
  simp only [map_smul,ψ_X,smul_add,Finset.smul_sum,smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,hb',ite_smul,error,linForm]

end Split
open _root_.OAI.ABC.Polar.Split Sum
variable {p:ℕ} [Fact p.Prime]

private lemma expand_eq (k:ℕ) (f:MvPolynomial J (ZMod p)) :
    f^(p^k) = expand (p^k) f := by
  have h:iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand,h,map_id]

lemma LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A:I → J → ZMod p} {d q:ℕ} (r:LineRetraction A d q)
    {b:J → I → ZMod p}
    (hb : ∀ j l, ∑ i,b j i*A i l = if j = l then 1 else 0)
    (k:ℕ) {D:ℕ} (hD:D/(p^k) ≤ d) :
    Nonempty (LineRetraction A D (q*p^k)) := by
  have ht:0 < p^k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u:I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p^k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one,r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j*g)) = _
    rw [map_mul (ψ A b),ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j)*f)) = _
    rw [map_mul (π A),π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i^(q*p^k)*g)) = 0
    rw [map_mul (ψ A b),pow_mul,map_pow (ψ A b),expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i^q)*h)) = 0
    rw [map_mul (π A),π_ψ]
    exact r.kill i _

end OAI.ABC.Polar
end

section
open MvPolynomial

namespace OAI.ABC.Polar
variable {I J Ω K:Type*} [CommRing K]

lemma supported_of_high_vars {w:Ω → ℕ} (hw : ∀ x,0 < w x) {v:Set Ω}
    {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v,n ≤ w x)
    (hc : ∀ x ∈ v,n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d,hd,hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a,rfl⟩ : ∃ a,d = Finsupp.single x 1+a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add,Finsupp.weight_single,one_smul] at h
  have h0:Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha:a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha,add_zero] at hd
  exact hd (hc x hxv (by omega))
variable [Fintype I]

private lemma coeff_insert {ι:I → Ω} (hι:Function.Injective ι)
    (A:I → J → K) (i:I) (j:J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm,coeff_sum,coeff_smul,coeff_X,Finsupp.single_left_inj,hι.eq_iff]

structure SlotOp (ι:I → Ω) (w:Ω → ℕ) (s:ℕ)
    (A:I → J → K) (E:J → MvPolynomial Ω K) (D c:ℕ) where
  F:MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one:F 1 = 1
  homog {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j:J) {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n)
      (hD:s+n ≤ D) :
    F (E j*g) = rename ι (linForm A j)*F g
  kill (i:I) (g:MvPolynomial Ω K) : F (X (ι i)^c*g) = 0
  outside {h:MvPolynomial Ω K} (hh:h ∈ supported K (Set.range ι)ᶜ)
      (g:MvPolynomial Ω K) :
    F (h*g) = h*F g
open OpExtension

lemma slotOp_nonempty {ι:I → Ω} (hι:Function.Injective ι)
    {w:Ω → ℕ} (hw : ∀ x,0 < w x) {s:ℕ} (hs:0 < s)
    (hwι : ∀ i,w (ι i) = s)
    {A:I → J → K} {E:J → MvPolynomial Ω K}
    (hE : ∀ j,IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j,(E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c:ℕ} (r:LineRetraction A (D/s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i,rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i,rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s*(fun _:I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_,fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one,map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre:IsWeightedHomogeneous (fun _ => s) (r.L f) (s*a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin:extend ι L (M j*g) = y j*extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd:1+a ≤ D/s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm,mul_add,mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd,map_mul,aeval_X]
      rfl
    have heq:E j = M j+e j := (add_sub_cancel ..).symm
    have hye:y j+e j = M j := sub_add_cancel ..
    rw [heq,add_mul,map_add,hlin,extend_mul_outside ι L (hout j),
      ← add_mul,hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill,map_zero]

end OAI.ABC.Polar
end

section
open MvPolynomial

namespace OAI.ABC.Polar

namespace Triangular
section
variable {I J:Type} [Fintype I] {p s:ℕ}

def slot (h:Fin s) (i:I) : I × Fin s := (i,h)
variable (A:I → J → ZMod p)

def linear (x:J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  rename (slot x.2) (linForm A x.1)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))

def system (m:ℕ) (x:J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  if x.2.val < m then E x else linear A x

structure PartialRetraction (D q m:ℕ) where
  L:(MvPolynomial (I × Fin s) (ZMod p)) →ₗ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p))
  one:L 1 = 1
  homog {g:(MvPolynomial (I × Fin s) (ZMod p))} {n:ℕ} (hg:IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x:J × Fin s) {g:(MvPolynomial (I × Fin s) (ZMod p))} {n:ℕ}
      (hg:IsWeightedHomogeneous (genWeight p) g n)
      (hD:genWeight p x+n ≤ D) :
    L (system A E m x*g) = X x*L g
  kill (x:I × Fin s) (hx:x.2.val < m) (g:(MvPolynomial (I × Fin s) (ZMod p))) :
    L (X x^genCap p q x*g) = 0

lemma start [Fintype J] [DecidableEq J]
    {b:J → I → ZMod p}
    (hb : ∀ j k, ∑ i,b j i*A i k = if j = k then 1 else 0)
    (D q:ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x:I × Fin s) : (MvPolynomial (J × Fin s) (ZMod p)) := ∑ j,b j x.1 • X (j,x.2)
  let φ:(MvPolynomial (I × Fin s) (ZMod p)) →ₐ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p)) := aeval y
  have hφ (x:J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k,h⟩
    have hb' (j:J) : ∑ i,A i k*b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear,linForm,φ,map_sum,map_smul,rename_X,aeval_X,y,slot,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul,hb',ite_smul]
  refine ⟨⟨φ.toLinearMap,φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_*g) = X x*φ g
    rw [system,if_neg (Nat.not_lt_zero _),map_mul,hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)
end
section
variable {I J:Type} {p s:ℕ}
variable (A:I → J → ZMod p)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
section
variable [Fact p.Prime]
lemma outside_X (h:Fin s) (x:I × Fin s) (hx:x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i,rfl⟩
  exact hx rfl

end
end
section
variable {I J:Type} [Fintype I] {p s:ℕ}
variable (A:I → J → ZMod p)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
section
variable [Fact p.Prime]
lemma outside_system
    (hE : ∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h:Fin s) (x:J × Fin s) (hx:x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i:I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i,rfl⟩; exact (hw i).le
    · rintro _ ⟨i,rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear,linForm,map_sum,map_smul,rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _

lemma step {D q:ℕ}
    (hE : ∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h:Fin s) (r:PartialRetraction A E D q h.val)
    (op:SlotOp (slot h) (genWeight p) (p^h.val)
      A (fun j => E (j,h)) D (q*p^(s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val+1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply,op.one,r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val+1) x*g) = system A E h.val x*op.F g from by
      rw [LinearMap.comp_apply,LinearMap.comp_apply,this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx:x.2 = h
    · rcases x with ⟨j,h'⟩
      change h' = h at hx
      subst h'
      rw [system,if_pos (Nat.lt_succ_self _),system,if_neg (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff:x.2.val < h.val+1 ↔ x.2.val < h.val := by omega
      have heq:system A E (h.val+1) x = system A E h.val x := by
        simp only [system,hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe:x.2 = h
    · rcases x with ⟨i,h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i)^(q*_)*g)) = 0
      rw [op.kill i g,map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _
end
lemma finish {D q:ℕ} (r:PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L,r.one,r.homog, ?_,fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system,if_pos x.2.isLt] using r.intertwines x hg hD

end
end Triangular

lemma triRetraction_theorem:TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m:ℕ) (hm:m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h:Fin s := ⟨m,hm⟩
      have hd:D/p^h.val/p^(s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add,Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι:Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x:I × Fin s,0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j,h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'

end OAI.ABC.Polar
end

namespace OAI.ABC.Polar
open Fintype Filter

def LineRetractionStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A:I → J → ℤ},Moments A →
    ∀ {q:ℕ},2 ≤ q →
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b:J → I → ZMod p, ∀ j l,
        ∑ i,b j i*(A i l:ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j:ZMod p)) (card I*q/10000) q)

end OAI.ABC.Polar

namespace OAI.ABC.Polar.Cube
variable {I J M:Type*}

def Pure [Zero M] (d:ℕ) (v:Finset I → M) : Prop :=
  ∀ s,s.card ≠ d → v s = 0
variable [DecidableEq I] [AddCommGroup M]

def lower (i:I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

def raise (i:I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

lemma lower_apply (i:I) (v:Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl

lemma raise_apply (i:I) (v:Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl

lemma lower_comm (i k:I) (v:Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he:i = k
  · subst k; rfl
  ext s
  by_cases hi:i ∈ s <;> by_cases hk:k ∈ s <;>
    simp [lower_apply,hi,hk,he,Ne.symm he,Finset.insert_comm]

lemma lower_raise_comm {i k:I} (h:i ≠ k) (v:Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi:i ∈ s <;> by_cases hk:k ∈ s <;>
    simp [lower_apply,raise_apply,hi,hk,h,h.symm,Finset.mem_erase,
      Finset.erase_insert_of_ne h]

lemma commutator (i:I) (v:Finset I → M) (s:Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1:ℤ) else 1) • v s := by
  by_cases hi:i ∈ s
  · simp [lower_apply,raise_apply,hi,Finset.insert_erase hi]
  · simp [lower_apply,raise_apply,hi,Finset.erase_insert hi]
variable [Fintype I]

def down (A:I → J → ℤ) (j:J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i,A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]

def up (A:I → J → ℤ) (j:J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i,A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]
variable (A:I → J → ℤ)

lemma down_apply (j:J) (v:Finset I → M) :
    down A j v = ∑ i,A i j • lower i v := rfl

lemma up_apply (j:J) (v:Finset I → M) :
    up A j v = ∑ i,A i j • raise i v := rfl

lemma down_apply_apply (j:J) (v:Finset I → M) (s:Finset I) :
    down A j v s = ∑ i,A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply,Finset.sum_apply,lower_apply]

lemma up_apply_apply (j:J) (v:Finset I → M) (s:Finset I) :
    up A j v s = ∑ i,A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply,Finset.sum_apply,raise_apply]

lemma map_down {N H:Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f:H) (j:J) (v:Finset I → M) (s:Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply,apply_ite f]

lemma map_up {N H:Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f:H) (j:J) (v:Finset I → M) (s:Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]

lemma down_congr (j:J) (s:Finset I) {v w:Finset I → M}
    (h : ∀ t,t.card = s.card+1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply,down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]

lemma down_zero (j:J) (s:Finset I) {v:Finset I → M}
    (h : ∀ t,t.card = s.card+1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h,map_zero,Pi.zero_apply]

lemma pure_down {d:ℕ} (j:J) {v:Finset I → M} (h:Pure (d+1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)

lemma pure_up {d:ℕ} (j:J) {v:Finset I → M} (h:Pure d v) :
    Pure (d+1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega),smul_zero]
  · exact smul_zero _

lemma down_comm (j l:J) (v:Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply,map_sum,map_zsmul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm,smul_comm]

lemma down_raise (j:J) (i:I) (v:Finset I → M) (s:Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1:ℤ) else 1) • v s := by
  simp only [down_apply,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub,commutator]
  · intro k _ hk
    rw [lower_raise_comm hk,sub_self]

lemma down_up (j l:J) (v:Finset I → M) (s:Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i,A i l • A i j • (if i ∈ s then (-1:ℤ) else 1) • v s := by
  simp only [up_apply,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub,down_raise]

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar.Cube
open Fintype
variable {I J:Type*} [Fintype I] [DecidableEq I]

private lemma raise_adjoint (i:I) (v w:Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct,raise_apply,lower_apply,ite_mul,mul_ite,mul_zero,zero_mul]
  rw [Finset.sum_ite,Finset.sum_ite,Finset.sum_const_zero,Finset.sum_const_zero,
    add_zero,zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
variable (A:I → J → ℤ)

private lemma up_adjoint (j:J) (v w:Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply,down_apply,dotProduct_sum,sum_dotProduct,dotProduct_smul,
    smul_dotProduct,raise_adjoint]
variable [Fintype J]

private noncomputable def Q (s:Finset I) (v:J → ℝ) : ℝ :=
  ∑ i,(if i ∈ s then (-1:ℤ) else 1) • (∑ j,(A i j:ℝ)*v j)^2

private lemma Q_zero (s:Finset I) : Q A s 0 = 0 := by simp [Q]

private lemma sum_Q (y:J → Finset I → ℝ) :
    ∑ s,Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l,y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply,down_up]
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two,Finset.sum_mul_sum,Finset.smul_sum,zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

private lemma laplacian (y:J → Finset I → ℝ)
    (hc : ∀ j l,down A j (y l) = down A l (y j)) :
    ∑ j,y j ⬝ᵥ down A j (∑ l,up A l (y l)) =
      (∑ s,Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l,down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum,dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub,up_adjoint,hc j l,sub_add_cancel]

private lemma Q_pos [Nonempty I] (h:Moments A) (s:Finset I)
    (hs:100*s.card ≤ card I) (v:J → ℝ) (hv:v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j,v j^2
  let x i := ∑ j,(A i j:ℝ)*v j
  have hb:0 < b := by
    obtain ⟨j,hj⟩ : ∃ j,v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j,Finset.mem_univ j,sq_pos_of_ne_zero hj⟩
  have hsum :
      (10*b * ∑ i,x i^2) - (∑ i,x i^4) -
        (∑ i,if i ∈ s then 100*b^2 else (0:ℝ)) ≤
      10*b*Q A s v := by
    change _ ≤ 10*b * ∑ i,(if i ∈ s then (-1:ℤ) else 1) • x i^2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul,one_smul]
      linear_combination sq_nonneg (10*b - x i^2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i^2)
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,show (∑ i,x i^2) = card I*b from h.second v] at hsum
  have hcard:100*(s.card:ℝ) ≤ card I := by exact_mod_cast hs
  have h4:(∑ i,x i^4) ≤ 3*(card I:ℝ)*b^2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10*b by positivity)
  have hp:0 < 6*(card I:ℝ)*b^2 := by positivity
  linear_combination hsum+h4+b^2*hcard+hp

lemma harmonic [Nonempty I] (h:Moments A) {d:ℕ} (hd:100*d ≤ card I)
    (y:J → Finset I → ℝ) (hy : ∀ j,Pure d (y j))
    (hc : ∀ j l,down A j (y l) = down A l (y j))
    (hz : ∀ j,down A j (∑ l,up A l (y l)) = 0) : y = 0 := by
  let z (s:Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs:z s ≠ 0) : 0 < Q A s (z s) := by
    have hs':s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs:z s = 0
    · rw [hs,Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos:0 < ∑ t,Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s,Finset.mem_univ s,pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j,y j ⬝ᵥ down A j (∑ l,up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar.Cube
variable {I J M:Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A:I → J → ℤ)

private def closed [Module ℚ M] (d:ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j,Pure d (y j)) ∧ (∀ j l,down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs,hy j s hs]
    · intro j l
      simp [hx' j l,hy' j l]
  smul_mem' := by
    rintro q y ⟨hy,hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul,hy' j l]
variable [Fintype J]

private def divergence:(J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l,up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

private lemma pure_divergence {d:ℕ} {y:J → Finset I → M} (hy : ∀ j,Pure d (y j)) :
    Pure (d+1) (divergence A y) := by
  intro s hs
  change (∑ l,up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs

private lemma map_divergence {N:Type*} [AddCommGroup N] (f:M →+ N)
    (y:J → Finset I → M) (s:Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence,Finset.sum_apply,map_up]

private def lap:(J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp
variable [Module ℚ M]

private lemma closed_lap {d:ℕ} (y:J → Finset I → M) (hy:y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1),fun j l ↦ down_comm A j l _⟩
variable [Nonempty I]

private lemma injective_lap (h:Moments A) {d:ℕ} (hd:100*d ≤ Fintype.card I)
    (y:J → Finset I → M) (hy:y ∈ closed A d) (hz:lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let f:M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx:x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down,hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv:divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)

lemma potential [FiniteDimensional ℚ M] (h:Moments A)
    {d:ℕ} (hd:100*d ≤ Fintype.card I)
    (y:J → Finset I → M) (hp : ∀ j,Pure d (y j))
    (hc : ∀ j l,down A j (y l) = down A l (y j)) :
    ∃ v,Pure (d+1) v ∧ ∀ j,down A j v = y j := by
  let S := closed (M := M) A d
  let T:S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj:Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hinj ⟨y,hp,hc⟩
  exact ⟨divergence A x.val,pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar.Cube
open MvPolynomial
variable {I J:Type*} [Fintype I] [DecidableEq I]

structure Solves {K:Type*} [CommRing K] (A:I → J → ℤ) (D:ℕ)
    (w:Finset I → MvPolynomial J K) : Prop where
  homog (s:Finset I) : (w s).IsHomogeneous s.card
  equation (j:J) (s:Finset I) (hs:s.card < D) : down A j w s = X j*w s
variable [Nonempty I] [Fintype J] {A:I → J → ℤ}

private lemma nextLayer (h:Moments A) {d:ℕ} (hd:100*d ≤ Fintype.card I)
    {w:Finset I → MvPolynomial J ℚ} (hw:Solves A d w) :
    ∃ v:Finset I → MvPolynomial J ℚ,
      (∀ s,(v s).IsHomogeneous (d+1)) ∧
      (∀ j s,s.card = d → down A j v s = X j*w s) := by
  let H := homogeneousSubmodule J ℚ (d+1)
  have:FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s:Finset I) := if s.card = d then X j*w s else 0
  have hu j s:(u j s).IsHomogeneous (d+1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j:J) (s:Finset I) : H := ⟨u j s,hu j s⟩
  have hyp (j:J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (if_neg hs)
  have hy (j l:J) (s:Finset I) (hs:s.card+1 = d) :
      H.subtype (down A j (y l) s) = X l*(X j*w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ if_pos (ht.trans hs)
  have hyc (j l:J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs:s.card+1 = d
    · apply H.subtype_injective
      rw [hy j l s hs,hy l j s hs,mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v,_,hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s),fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down,hv]
  exact if_pos hs

lemma recurrence_rat (h:Moments A) (D:ℕ) (hD:100*D ≤ Fintype.card I) :
    ∃ w:Finset I → MvPolynomial J ℚ,Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0,⟨?_,by simp⟩,if_pos rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd:100*d ≤ Fintype.card I := by omega
    obtain ⟨w,hw,hw0⟩ := ih hd
    obtain ⟨v,hvh,hv⟩ := nextLayer h hd hw
    let r (s:Finset I) := if s.card = d+1 then v s else w s
    refine ⟨r,⟨?_, ?_⟩,by simp [r,hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ if_neg (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ if_pos (by omega)

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar.Cube
open MvPolynomial
variable {I J:Type*} [Fintype I] [DecidableEq I] {A:I → J → ℤ} {D:ℕ}

section
variable {K L:Type*} [CommRing K] [CommRing L] {w:Finset I → MvPolynomial J K}

private lemma Solves.scale (hw:Solves A D w) (a:K) :
    Solves A D (fun s ↦ C a*w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)

private lemma Solves.reduce (hw:Solves A D w) (f:K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down,hw.equation j s hs,_root_.map_mul,map_X]

private lemma Solves.reflect {f:K →+* L} (hf:Function.Injective f)
    (hw:Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down,hw.equation j s hs,_root_.map_mul,map_X]

end
private lemma clear {T:Type*} [Finite T] (w:T → MvPolynomial J ℚ) :
    ∃ d:ℤ,d ≠ 0 ∧ ∃ v:T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d:ℚ)*w s) := by
  let := MvPolynomial.algebraMvPolynomial (σ := J) (R := ℤ) (S := ℚ)
  obtain ⟨⟨_,d,hd,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d,nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b,map (algebraMap ℤ ℚ) b = C (d:ℚ)*w s := by
    obtain ⟨b,hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def,MvPolynomial.algebraMap_def,map_C] at hb
    exact ⟨b,hb⟩
  choose v hv using hh
  exact ⟨v,funext hv⟩
open Filter

lemma recurrence_mod [Nonempty I] [Fintype J] (h:Moments A)
    (D:ℕ) (hD:100*D ≤ Fintype.card I) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w:Finset I → MvPolynomial J (ZMod p),Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w,hw,hw0⟩ := recurrence_rat h D hD
  obtain ⟨d,hd,v,heq⟩ := clear w
  have hinj:Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv:Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0:v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0,mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp:(d:ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_,(hv.reduce (algebraMap ℤ (ZMod p))).scale (d:ZMod p)⁻¹, ?_⟩
  rw [hv0,map_C, ← _root_.map_mul]
  change C ((d:ZMod p)⁻¹*(d:ZMod p)) = _
  simp [hdp]

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar.Cube
open MvPolynomial

section
variable {I J K:Type*} [Fintype I] [CommRing K]

private def val (w:Finset I → MvPolynomial J K) (m:I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i,m i ≤ 1 then w m.support else 0

private def extend (w:Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)

section Basis
variable (w:Finset I → MvPolynomial J K)

private lemma extend_monomial (m:I →₀ ℕ) (a:K) :
    extend w (monomial m a) = a • val w m := by
  have he:monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials,smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,extend,Module.Basis.constr_basis]

private lemma extend_one:extend w 1 = w ∅ := by
  rw [show (1:MvPolynomial I K) = monomial 0 1 from rfl,extend_monomial]
  simp [val]

private lemma extend_kill (i:I) (g:MvPolynomial I K) :
    extend w (X i^2*g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
  | monomial m a =>
    have h : ¬ ∀ j,(m+Finsupp.single i 2:I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single,extend_monomial,val,if_neg h,smul_zero]
variable [DecidableEq I]

private lemma val_succ (i:I) (m:I →₀ ℕ) :
    val w (m+Finsupp.single i 1) = if ∀ k,m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h:(∀ k,(m+Finsupp.single i 1:I →₀ ℕ) k ≤ 1) ↔ (∀ k,m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply,Finsupp.mem_support_iff,not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h,hi⟩ k
      by_cases hik:i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply,hik] using h k
  simp only [val,h,ite_and]
  rw [Finsupp.support_add_eq_union,Finsupp.support_single _ one_ne_zero]
  simp

end Basis
end
section
variable {I J K:Type*} [CommRing K]
private lemma card_eq {m:I →₀ ℕ} (hm : ∀ i,m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1:ℕ)) m := by
  rw [Finsupp.weight_apply,Finsupp.sum,Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h:m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h,one_smul]
end
section
variable {I J K:Type*} [Fintype I] [CommRing K]
variable [DecidableEq I] {A:I → J → ℤ} {D:ℕ} {w:Finset I → MvPolynomial J K}

private lemma extend_homog (hw:Solves A D w) {g:MvPolynomial I K} {d:ℕ}
    (hg:IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..

private lemma val_equation (hw:Solves A D w) (j:J) (m:I →₀ ℕ)
    (hm:Finsupp.weight (fun _ ↦ (1:ℕ)) m < D) :
    ∑ i,A i j • val w (m+Finsupp.single i 1) = X j*val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i,m i ≤ 1
  · simp only [if_pos hs]
    rw [← down_apply_apply,hw.equation j _ (by rwa [card_eq hs])]
  · simp only [if_neg hs,smul_zero,mul_zero,Finset.sum_const_zero]

private lemma extend_intertwines (hw:Solves A D w)
    (j:J) {g:MvPolynomial I K} {d:ℕ}
    (hg:IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd:1+d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j:K)) j*g) = X j*extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial m a hm =>
    rw [linForm,Finset.sum_mul,map_sum]
    rw [extend_monomial,mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc,map_smul,Int.cast_smul_eq_zsmul,smul_comm a,
      mul_comm, ← pow_one (X i:MvPolynomial I K), ← monomial_add_single,
      extend_monomial]

lemma square (hw:Solves A D w) (hw0:w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j:K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩

end

end OAI.ABC.Polar.Cube

namespace OAI.ABC.Polar

private lemma sum_pow_mem {T R:Type*} [CommSemiring R] (I:Ideal R)
    (x:T → R) (hx : ∀ t,x t^2 ∈ I) (s:Finset T) :
    (∑ t ∈ s,x t)^(s.card+1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht,Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)

private def annihilator {R S:Type*} [CommSemiring R] [AddCommMonoid S]
    (L:R →+ S) : Ideal R where
  carrier := {x | ∀ y,L (x*y) = 0}
  zero_mem' y := by rw [zero_mul,map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul,map_add,hx,hx',add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul,mul_comm r,mul_assoc,hx]
open MvPolynomial
variable {T I J K:Type*} [Fintype T] [Fintype I] [CommSemiring K]

lemma foldRetraction (A:I → J → K) {D q:ℕ}
    (r:LineRetraction (fun i:T × I ↦ A i.2) D 2)
    (hq:q = Fintype.card T+1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i:I) : MvPolynomial (T × I) K := ∑ t,X (t,i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1:ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t,i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one,r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he:aeval Y (linForm A j) = linForm (fun i:T × I ↦ A i.2) j := by
      simp only [linForm,map_sum,map_smul,aeval_X,Y,Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j*g)) = _
    rw [map_mul (aeval Y),he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i^q*g)) = 0
    rw [map_mul (aeval Y),map_pow,aeval_X,hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t,i)) (fun t ↦ r.kill (t,i)) Finset.univ
    exact hmem _

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open Fintype Filter

section Inverse
variable {I J:Type*} [Fintype I] [Fintype J] {A:I → J → ℤ}

private lemma polar_aux {f:I → ℝ} {g:I → ℝ} {v w:J → ℝ} {c:ℝ}
    (hfg : ∑ i,(f i+g i)^2 = c * ∑ j,(v j+w j)^2)
    (hf : ∑ i,f i^2 = c * ∑ j,v j^2)
    (hg : ∑ i,g i^2 = c * ∑ j,w j^2) :
    ∑ i,f i*g i = c * ∑ j,v j*w j := by
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg/2 - hf/2 - hg/2

private lemma mixed (h:Moments A) (v w:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)*(∑ j,(A i j:ℝ)*w j) =
    (card I:ℝ) * ∑ j,v j*w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add,Finset.sum_add_distrib] using h.second (fun j ↦ v j+w j)
variable [DecidableEq J]

private lemma orthogonal (h:Moments A) (j l:J) :
    ∑ i,A i j*A i l = (card I:ℤ)*if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)

private lemma inverse [Nonempty I] (h:Moments A) (p:ℕ) [Fact p.Prime] (hp:card I < p) :
    ∃ b:J → I → ZMod p, ∀ j l,
      ∑ i,b j i*(A i l:ZMod p) = if j = l then 1 else 0 := by
  have hi:(card I:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I:ZMod p)⁻¹*A i j,fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n:ℤ ↦ (n:ZMod p)) (orthogonal h j l)

end Inverse

lemma lineRetraction:LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I*q/10000
  let T := Fin (q - 1)
  have:Nonempty T := ⟨⟨0,by omega⟩⟩
  have ht:q = card T+1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD:100*D ≤ card (T × I) := by
    rw [card_prod]
    have hq':q ≤ card T*2 := by omega
    have hb:card I*q ≤ card T*card I*2 :=
      calc
        _ ≤ card I*(card T*2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w,hw,hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht

end OAI.ABC.Polar

namespace OAI.ABC.Polar
open OAI.ABC.Witt Filter Fintype

lemma polar:PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq,eventually_gt_atTop (card I*q)] with p hp hb
  intro hp'
  let:NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b,hb'⟩,⟨r⟩⟩ := hp
  let D := card I*q*p^(s - 1)/10000
  have hpow:0 < p^(s - 1) := pow_pos hp'.out.pos _
  have hdiv:D/p^(s - 1) ≤ card I*q/10000 := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD:(D:ℝ) < (p:ℝ)^s := by
    have h:D < p^s :=
      calc D ≤ card I*q*p^(s - 1) := Nat.div_le_self _ _
           _ < p*p^(s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p^s := by rw [← pow_succ',Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f:WP J s (ZMod p))
      (h:Deg (wt p) ((card I:ℝ)*q*(p:ℝ)^(s - 1)/10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num:(0:ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le,Nat.le_div_iff_mul_le (by decide:0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩

end OAI.ABC.Polar

/- Application of OpenAI's polarization argument to the digit axes of powered triples. -/

namespace FermatCatalanBlocks.Column.Joint

open OAI.ABC OAI.ABC.Witt OAI.ABC.Polar Filter
open scoped Classical
section

variable {p s d n L M Q B q t:ℕ} [Fact p.Prime] [NeZero s]
  {α δ H I σ:Type} [Fintype σ]

abbrev MapAt (A:Fin n → σ → ℤ) (p s q:ℕ) [Fact p.Prime] :=
  Polarization A p s ((n:ℝ)*q*(p:ℝ)^(s-1)/10000) ((s:ℝ)*q*(p:ℝ)^(s-1))

def mixAxes (A:Fin n → σ → ℤ) (z:I → σ → ℤ) (i:I) (j:Fin n) :=
  ∑ x,A j x*z i x

end

end FermatCatalanBlocks.Column.Joint

/- Adapted from OpenAI, openai/math 2c4c41bc, the price argument for ABC, Apache 2.0. -/

namespace OAI.LinearAlgebra

structure Unitriangular (n:ℕ) (R:Type*) [CommRing R] where
  toMatrix:Matrix (Fin n) (Fin n) R
  diag_one : ∀ i,toMatrix i i = 1
  below_diag_zero : ∀ {i j},j < i → toMatrix i j = 0

namespace Unitriangular
variable {R S T:Type*} [CommRing R] [CommRing S] [CommRing T] {m n k:ℕ}

instance:CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩
@[simp] lemma diag_eq (A:Unitriangular n R) (i) : A i i = 1 := A.diag_one i

lemma toMatrix_injective:Function.Injective (toMatrix:Unitriangular n R → _) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
  rfl

lemma ext {x y:Unitriangular n R} (h : ∀ i j,x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)

lemma ext_lt {x y:Unitriangular n R} (h : ∀ i j,i < j → x i j = y i j) : x = y := by
  refine Unitriangular.ext fun i j => ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h',diag_one,diag_one]
  · rw [x.below_diag_zero h',y.below_diag_zero h']

abbrev UpperIndex (n:ℕ) := {ij:Fin n × Fin n // ij.1 < ij.2}

def ofUpper (f:UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h:i < j then f ⟨(i,j),h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt,h.ne']

lemma ofUpper_apply (f:UpperIndex n → R) {i j} (h:i < j) : ofUpper f i j = f ⟨(i,j),h⟩ :=
  dif_pos h

instance:One (Unitriangular n R) where
  one := ⟨1,fun _ => Matrix.one_apply_eq _,fun h => Matrix.one_apply_ne h.ne'⟩

lemma one_apply_ne {i j} (h:i ≠ j) : (1:Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h

lemma toMatrix_one:(1:Unitriangular n R).toMatrix = 1 := rfl

instance:Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix*y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one,diag_one,one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h,zero_mul]
        · rw [y.below_diag_zero h,mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h',zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'),mul_zero] }

lemma toMatrix_mul (x y:Unitriangular n R) : (x*y).toMatrix = x.toMatrix*y.toMatrix := rfl

lemma mul_apply (x y:Unitriangular n R) (i j) :
    (x*y) i j = ∑ k,x i k*y k j := rfl

instance:Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)

instance:Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩

instance:Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩

def actVec (x:Unitriangular n R) := x.toMatrix.mulVecLin

@[simp] lemma actVec_one (v) : (1:Unitriangular n R).actVec v = v := by
  simp [actVec,toMatrix_one]

@[simp] lemma actVec_mul (x y:Unitriangular n R) (v) :
    (x*y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec,toMatrix_mul,Matrix.mulVecLin_mul,LinearMap.comp_apply]

def leadingBlock (h:m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1:Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne,one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x*y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have:j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this,mul_zero]

section Column

def lastCol (x:Unitriangular (n+1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)

lemma lastCol_apply (x:Unitriangular (n+1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl

@[simp] lemma lastCol_one:(1:Unitriangular (n+1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne

lemma lastCol_mul (x y:Unitriangular (n+1) R) :
    (x*y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol+x.lastCol := by
  funext i
  rw [lastCol_apply,mul_apply,Fin.sum_univ_castSucc,diag_one,mul_one]
  rfl

lemma ext_lastCol {x y:Unitriangular (n+1) R}
    (h:leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc:x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z:Unitriangular n R => z i j) h

def snoc (x:Unitriangular n R) (v:Fin n → R) : Unitriangular (n+1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]

@[simp] lemma snoc_cast (x:Unitriangular n R) (v) (i j:Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]

@[simp] lemma snoc_last (x:Unitriangular n R) (v) (i:Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]

@[simp] lemma leadingBlock_snoc (x:Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..

@[simp] lemma lastCol_snoc (x:Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..

end Column

lemma exists_inv (x:Unitriangular n R) : ∃ y,y*x = 1 := by
  induction n with
  | zero => exact ⟨1,Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol),by apply ext_lastCol <;> simp [lastCol_mul,hy]⟩

instance:Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec

section Map

def map (f:R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply,diag_one,map_one]
    below_diag_zero h := by rw [Matrix.map_apply,x.below_diag_zero h,map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply,one_apply_ne hij.ne,one_apply_ne hij.ne,map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply,mul_apply,map_sum,map_mul]

variable {σ:Type*} [SetLike σ R] [SubringClass σ R]

end Map

section Scale

def scale (a:R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a^(j.val - i.val)*x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply,x.below_diag_zero h,mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _*(1:Unitriangular n R) i j = _
    rw [one_apply_ne h.ne,mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply,mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h,zero_mul,mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h',mul_zero]
    rw [show j.val - i.val = (k.val - i.val)+(j.val - k.val) by omega,pow_add,
      mul_mul_mul_comm]

end Scale

end Unitriangular

end OAI.LinearAlgebra

namespace OAI.ABC.Decoder
open OAI.LinearAlgebra
variable {s:ℕ} {R:Type*} [CommRing R]

abbrev G (s:ℕ) (R:Type*) [CommRing R] := Unitriangular (s+1) R

structure Root (s:ℕ) where
  i:Fin (s+1)
  j:Fin (s+1)
  lt:i < j
  deriving DecidableEq
lemma Root.ext {x₁ x₂:Root s} (h0:x₁.i = x₂.i) (h1:x₁.j = x₂.j) : x₁ = x₂ := by
  cases x₁; cases x₂; cases h0; cases h1; rfl
lemma Root.ext_iff {x y:Root s} : x = y ↔ x.i = y.i ∧ x.j = y.j :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => Root.ext h.1 h.2⟩

instance:Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i,r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

def Root.simple (i:Fin s) : Root s :=
  ⟨i.castSucc,i.succ,Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩

def Root.top (s:ℕ) [NeZero s] : Root s :=
  ⟨0,Fin.last _,Fin.mk_lt_mk.mpr (NeZero.pos _)⟩

def Root.step (r:Root s) : ℕ := r.j.val - r.i.val

def entry (g:G s R) (r:Root s) : R :=
  g r.i r.j

def G.ofEntry (f:Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1,ij.val.2,ij.property⟩

def Root.elem (r:Root s) (x:R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_eq,
      Matrix.single_apply,if_neg h,add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl,rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_ne l.ne',
      Matrix.single_apply,if_neg h,add_zero]

def simple (i:Fin s) (x:R) : G s R := (Root.simple i).elem x

def central (s:ℕ) [NeZero s] (x:R) : G s R := (Root.top s).elem x

end OAI.ABC.Decoder

namespace OAI.ABC.Transport
open Decoder Real

def boxWidth (L:ℝ) {s:ℕ} (r:Root s) : ℕ :=
  ⌈exp (r.step*L)⌉₊

structure Box (s:ℕ) (L:ℝ) where
  coord:(r:Root s) → Fin (boxWidth L r)

namespace Box
variable {s:ℕ} {L:ℝ}

def equivCoord:Box s L ≃ ((r:Root s) → Fin (boxWidth L r)) :=
  ⟨coord,Box.mk,fun _ => rfl,fun _ => rfl⟩

instance:Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm

instance:Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0,Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩

def val (g:Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val

end Box

def wordLength (s:ℕ) : ℕ := (s+1)^2*8^s

structure BoxTheorems:Prop where
  wordLength_le {s:ℕ} (hs:1000 ≤ s) :
    (wordLength s:ℝ) ≤ exp ((s:ℝ)^2)
  log_card {s:ℕ} {L:ℝ} (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4*(s:ℝ)^3*L
  match_central {s:ℕ} [NeZero s] {L:ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) (y:ℤ) (hy : |(y:ℝ)| ≤ exp (L/2)) :
    Match (fun g:Box s L => g.val) (fun g => central s y*g.val)
      (exp (-L/(16*s)))
  match_mul {s:ℕ} {L L':ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L)
      (hL':L' = (1+1/(8*(s:ℝ)))*L) (g:Box s L) :
    Match (fun u:Box s L' => g.val*u.val) (fun u => u.val)
      (exp (-L/(16*s)))
  exists_word {s:ℕ} {L L':ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L)
      (hL':L' = (1+1/(8*(s:ℝ)))*L) (u:Box s L') :
    ∃ F:ℕ → G s ℤ,F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i:Fin s) (t:ℤ), |(t:ℝ)| ≤ exp (2*L) ∧
        F (k+1) = F k*simple i t) ∧
      ∀ k (i:Fin s) (j:ℤ), |(j:ℝ)| ≤ exp (L/4) →
        Match (fun g:Box s L => g.val*F k)
          (fun g => g.val*F k*simple i j)
          (exp (-L/(16*s)))

end OAI.ABC.Transport

namespace OAI.ABC.Transport
variable {ι α β:Type} [Fintype ι]

namespace Match
open Function
variable {x y:ι → α} {a:ℝ}

lemma symm (h:Match x y a) : Match y x a := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he

lemma map (h:Match x y a) (f:α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective

lemma of_partial (hx:Injective x) (bad:ι → Prop)
    (hbad:(Nat.card {i // bad i} : ℝ) ≤ a*Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j,y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj:Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j,he]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e,le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i,hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he,hf]

end Match

end OAI.ABC.Transport

namespace OAI.ABC.Transport.BoxAux
open Real

lemma one_plus_exp_le {x:ℝ} (hx:0 ≤ x) : 1+exp x ≤ exp (1+x) :=
  calc
    _ ≤ (1+1)*exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1

lemma ceil_exp_le {x:ℝ} (hx:0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1+x) :=
  calc
    _ ≤ 1+exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx

lemma budget_length {s:ℕ} (hs:(1000:ℝ) ≤ s) :
    ((s:ℝ)+1)^2*8^s ≤ exp ((s:ℝ)^2) := by
  calc
    _ ≤ (exp s)^2*(exp 7)^s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7:ℝ)+1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith

lemma budget_card {s L:ℝ} (hs:1000 ≤ s) (hL:1 ≤ L) :
    (s+1)^2*(1+s*L) ≤ 4*s^3*L := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity

structure Scales (s:ℕ) (L d:ℝ) : Prop where
  s_ge:(1000:ℝ) ≤ s
  L_eq:L = 8*s*d
  d_ge:100*(s:ℝ)^2 ≤ d

namespace Scales
variable {s:ℕ} {L d:ℝ}

lemma of_ge (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) :
    Scales s L (L/(8*s)) := by
  have h:(1000:ℝ) ≤ s := by exact_mod_cast hs
  have hs':(0:ℝ) < s := by linarith only [h]
  refine ⟨h,by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800*(s:ℝ)^3 := by ring
    _ ≤ s*(s:ℝ)^3 := by gcongr; linarith only [h]
    _ = (s:ℝ)^4 := by ring
    _ ≤ L := hL
variable (h:Scales s L d)
lemma d_ge' (h:Scales s L d) : 100*(s:ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge

lemma d_nonneg (h:Scales s L d) : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'

lemma large_gap (h:Scales s L d) : 8000*d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg

lemma L_one (h:Scales s L d) : 1 ≤ L := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]

lemma L_nonneg (h:Scales s L d) : 0 ≤ L := zero_le_one.trans h.L_one

lemma gap_size (h:Scales s L d) : 1+(L+d) ≤ 2*L := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]

lemma conj_budget (h:Scales s L d) :
    (s:ℝ)+((s:ℝ)+L/4+(-L+L/4))+L/4 ≤ -d := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]

lemma boundary_budget (h:Scales s L d) (w:ℝ) :
    (⌈exp (d/2)⌉₊ : ℝ)*((s:ℝ)+1)^2*2 *
      exp ((s:ℝ) - d+w) ≤ exp w := by
  calc
    _ ≤ exp (1+d/2)*exp s^2*exp 1*exp ((s:ℝ) - d+w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge',h.s_ge]

lemma prefix_budget (h:Scales s L d) {n:ℕ} (hn:(n:ℝ) ≤ exp ((s:ℝ)^2)) :
    (1+n*(((s:ℝ)+1)*exp (1+d)))^(s+1) ≤ exp (L/4) := by
  calc
    _ ≤ (1+exp ((s:ℝ)^2)*(exp s*exp (1+d)))^(s+1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1+((s:ℝ)^2+((s:ℝ)+(1+d))))^(s+1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity

end Scales

end OAI.ABC.Transport.BoxAux

namespace Matrix
variable {m n α β R S:Type*}

def BlockStrictTriangular [Zero R] [Preorder α] (M:Matrix m m R) (b:m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0

def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M:Matrix m m R) (b:m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1:Matrix m m R) i j

section Depth
variable [Preorder α]
open scoped Classical in
def blockDepth [Fintype m] (b:m → α) (i:m) : ℕ :=
  Finset.card {j | b j < b i}

lemma blockDepth_lt_card [Fintype m] (b:m → α) (i:m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _,fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2

lemma blockDepth_lt [Fintype m] {b:m → α} {i j:m} (h:b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_,fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2

end Depth

section Strict
variable {b:m → α} {M N:Matrix m m R} {i j:m}

namespace BlockStrictTriangular

section
variable [Preorder α] [Zero R]

lemma lt (h:M.BlockStrictTriangular b) (hij:M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
end
end BlockStrictTriangular

end Strict

section Unit
variable [DecidableEq m] [Preorder α] {b:m → α} {M N:Matrix m m R} {i j:m}

lemma blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular,BlockStrictTriangular,sub_apply,sub_eq_zero]

namespace BlockUnitriangular

lemma sub_one [AddGroup R] [One R] (h:M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
end BlockUnitriangular

end Unit

end Matrix

namespace Matrix
variable {R α ι:Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

lemma entry_norm_prod_le (l:List (Matrix ι ι R)) {B:ℝ} (hB:0 ≤ B)
    {grade:ι → α} (ht : ∀ A ∈ l,BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j:ι) :
    ‖l.prod i j‖ ≤ (1+l.length*(Fintype.card ι*B))^Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι*B
  have hC:0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1+l.length*C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil,one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1+l.length*C
    have hx:1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons,show A*l.prod = l.prod+(A - 1)*l.prod by
      rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel],
      Matrix.add_apply,List.length_cons,Nat.cast_succ,add_mul,one_mul, ← add_assoc]
    have hh : ‖((A - 1)*l.prod) i j‖ ≤ C*x^(D i) := by
      have hw (k:ι) : ‖(A - 1) i k*l.prod k j‖ ≤ B*x^(D i) := by
        by_cases he:(A - 1) i k = 0
        · rw [he,zero_mul,norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd:D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply,one_apply_ne (ne_of_apply_ne _ hlt.ne),sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C,mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ',pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix

namespace OAI.ABC.Transport.BoxAux
open Matrix (BlockUnitriangular entry_norm_prod_le)
open Decoder OAI.LinearAlgebra Real

abbrev RM (s:ℕ) := Matrix (Fin (s+1)) (Fin (s+1)) ℝ
variable {s:ℕ}

def dilUT (L:ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))

def dil (L:ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one,Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul,Unitriangular.toMatrix_mul]

lemma dil_root (g:G s ℤ) (r:Root s) (L:ℝ) :
    dil L g r.i r.j = exp (-(r.step*L))*((Decoder.entry g r:ℤ) : ℝ) := by
  rw [← mul_neg,exp_nat_mul]
  rfl

private lemma dil_tri (g:G s ℤ) (L:ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h':j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt

def Bound (A:RM s) (E:ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E
variable {A B:RM s} {E F:ℝ}

lemma Bound.mono (h:Bound A E) (hef:E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)

lemma Bound.mul (h:Bound A E) (h':Bound B F) :
    Bound (A*B) (s+E+F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k*B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k:Fin (s+1),exp E*exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
        Nat.cast_add,Nat.cast_one,add_assoc,exp_add,exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
variable {g:G s ℤ} {L:ℝ}

lemma bound_dil_sub
    (h : ∀ r:Root s, |((Decoder.entry g r:ℤ) : ℝ)| ≤ exp (E+r.step*L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij:i < j
  · rw [Matrix.one_apply_ne hij.ne,sub_zero]
    let r:Root s := ⟨i,j,hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add,neg_add_eq_sub,add_sub_cancel_right]
  · rw [dil_tri g L hij,sub_self,abs_zero]
    exact (exp_pos _).le

lemma Bound.of_sub (h:Bound (dil L g - 1) E) (hE:0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd:dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd,abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero] using h i j

lemma Bound.root_sub {g':G s ℤ}
    (h:Bound (dil L g - dil L g') E) (r:Root s) :
    |((Decoder.entry g r - Decoder.entry g' r:ℤ) : ℝ)| ≤ exp (E+r.step*L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step*L)))
  rw [← exp_add,neg_add_eq_sub,add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply,dil_root,dil_root, ← mul_sub,abs_mul,abs_of_pos (exp_pos _)] at h

lemma bound_conj {d:ℝ} (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil L z - 1) (-L+L/4))
    (hg:Bound (dil L g) (L/4)) (hi:Bound (dil L g⁻¹) (L/4)) :
    Bound (dil L (g*z*g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub,mul_one,sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel,map_one] at h

lemma bound_prod {d:ℝ} (sc:Scales s L d)
    (l:List (G s ℤ))
    (hlen:(l.length:ℝ) ≤ exp ((s:ℝ)^2))
    (hh : ∀ x ∈ l,Bound (dil L x) (1+d)) :
    Bound (dil L l.prod) (L/4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l',BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1+d) := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l',List.length_map] using hlen
open scoped Pointwise

lemma bound_pow {d:ℝ} (sc:Scales s L d)
    {S:Set (G s ℤ)} (hh : ∀ x ∈ S,Bound (dil L x) (1+d))
    {n:ℕ} (hn:(n:ℝ) ≤ exp ((s:ℝ)^2))
    (hg:g ∈ S^n) : Bound (dil L g) (L/4) := by
  obtain ⟨f,rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property

end OAI.ABC.Transport.BoxAux

namespace OAI.ABC.Decoder

namespace Root
variable {s:ℕ}

@[simp] lemma simple_i (i:Fin s) : (simple i).i = i.castSucc := rfl
@[simp] lemma simple_j (i:Fin s) : (simple i).j = i.succ := rfl
@[simp] lemma step_simple (i:Fin s) : (simple i).step = 1 := by
  simp [step]

@[simp] lemma top_i [NeZero s] : (top s).i = 0 := rfl
@[simp] lemma top_j [NeZero s] : (top s).j = Fin.last s := rfl
@[simp] lemma step_top [NeZero s] : (top s).step = s := by
  simp [step]

lemma step_pos (r:Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt

lemma step_le (r:Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)

lemma card_le (s:ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r:Root s) : Fin s × Fin s :=
    (⟨r.i,by have := r.lt; omega⟩,⟨r.j.val - 1,by have := r.lt; omega⟩)
  have hf:Function.Injective f := by
    intro r t h
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf

abbrev Mid (r:Root s) := {k // r.i < k ∧ k < r.j}

def left (r:Root s) (k:r.Mid) : Root s := ⟨r.i,k,k.property.1⟩

def right (r:Root s) (k:r.Mid) : Root s := ⟨k,r.j,k.property.2⟩

@[simp] lemma left_i (r:Root s) (k:r.Mid) : (r.left k).i = r.i := rfl
@[simp] lemma left_j (r:Root s) (k:r.Mid) : (r.left k).j = k.val := rfl
@[simp] lemma right_i (r:Root s) (k:r.Mid) : (r.right k).i = k.val := rfl
@[simp] lemma right_j (r:Root s) (k:r.Mid) : (r.right k).j = r.j := rfl
lemma step_add (r:Root s) (k:r.Mid) :
    (r.left k).step+(r.right k).step = r.step := by
  simp only [step,left_i,left_j,right_i,right_j]
  have := k.property
  omega

lemma step_left_lt (r:Root s) (k:r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega

lemma step_right_lt (r:Root s) (k:r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega

end Root

end OAI.ABC.Decoder

namespace OAI.ABC.Decoder
open OAI.LinearAlgebra
variable {s:ℕ} {R S:Type*} [CommRing R] [CommRing S]

lemma entry_ext {g h:G s R} (hgh : ∀ r,entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩

@[simp] lemma entry_ofEntry (f:Root s → R) (r:Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt

@[simp] lemma ofEntry_entry (g:G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..

@[simp] lemma entry_map (f:R →+* S) (g:G s R) (r:Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl

@[simp] lemma entry_one (r:Root s) : entry (1:G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne

lemma entry_mul (g h:G s R) (r:Root s) :
    entry (g*h) r = entry g r+entry h r +
      ∑ k,entry g (r.left k)*entry h (r.right k) := by
  let f (k:Fin (s+1)) := g r.i k*h k r.j
  change ∑ k,f k = g r.i r.j+h r.i r.j + ∑ k:r.Mid,f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0)+(if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj:r.j = k
    · subst k
      simp [f,r.lt.ne]
    by_cases hik:r.i = k
    · subst k
      simp [f,r.lt.ne']
    rw [if_neg hkj,if_neg hik,add_zero,zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj:r.j < k := by omega
        simp only [f,h.below_diag_zero hj,mul_zero]
      · simp only [f,g.below_diag_zero hi,zero_mul]
  rw [Fintype.sum_congr _ _ heq,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

namespace Root

lemma mat_elem (r:Root s) (x:R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl

lemma entry_elem (r:Root s) (x:R) (t:Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry,mat_elem,Matrix.transvection,Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne,zero_add,Matrix.single_apply]
  simp only [Root.ext_iff]

@[simp] lemma elem_zero (r:Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem,Unitriangular.toMatrix_one,Matrix.transvection_zero]

lemma elem_add (r:Root s) (x y:R) : r.elem (x+y) = r.elem x*r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm

@[simp] lemma elem_neg (r:Root s) (x:R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add,neg_add_cancel,elem_zero]

@[simp] lemma map_elem (f:R →+* S) (r:Root s) (x:R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem,apply_ite f]

end Root

@[simp] lemma simple_zero (i:Fin s) : simple i (0:R) = 1 := Root.elem_zero ..
lemma simple_add (i:Fin s) (x y:R) :
    simple i (x+y) = simple i x*simple i y :=
  Root.elem_add ..

@[simp] lemma simple_neg (i:Fin s) (x:R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..

variable (s) [NeZero s]

lemma entry_central (x:R) (r:Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..

lemma entry_central_mul (x:R) (g:G s R) (r:Root s) :
    entry (central s x*g) r = (if Root.top s = r then x else 0)+entry g r := by
  rw [entry_mul,entry_central,add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h:Root.top s ≠ r.left k := by
    have hlt:(r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central,if_neg h,zero_mul]

lemma entry_mul_central (g:G s R) (x:R) (r:Root s) :
    entry (g*central s x) r = entry g r+if Root.top s = r then x else 0 := by
  rw [entry_mul,entry_central,add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h:Root.top s ≠ r.right k := by
    have hlt:(r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central,if_neg h,mul_zero]

lemma central_comm (x:R) (g:G s R) :
    central s x*g = g*central s x :=
  entry_ext fun r => by rw [entry_central_mul,entry_mul_central,add_comm]

end OAI.ABC.Decoder

namespace OAI.Transcendence
open Function
def Rare {X:Type*} (A:ℕ) (p:X → Prop) : Prop :=
  A*Nat.card (Subtype p) ≤ Nat.card X

namespace Rare
variable {X Y:Type*} {A B:ℕ} {p q:X → Prop}

lemma mono [Finite X] (h:Rare A p) (hq : ∀ x,q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h

protected lemma equiv (h:Rare A p) (e:Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e',Nat.card_congr e]
  exact h

lemma fst (h:Rare A p) (Y:Type*) : Rare A (fun z:X × Y => p z.1) := by
  let e : {z:X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1,z.2⟩,z.1.2),fun z => ⟨(z.1.1,z.2),z.1.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Rare,Nat.card_congr e,Nat.card_prod,Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma eval {Z:Y → Type*} {y:Y} {r:Z y → Prop} (h:Rare A r) :
    Rare A (fun f:(y':Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)

protected lemma «exists» [Finite X] [Fintype Y] {r:Y → X → Prop}
    (h : ∀ y,Rare (A*Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y,r y x) := by
  let f:(Σ y,Subtype (r y)) → {x // ∃ y,r y x} := fun z => ⟨z.2.1,z.1,z.2.2⟩
  have hf:Surjective f := by rintro ⟨x,y,hy⟩; exact ⟨⟨y,x,hy⟩,rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc,mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)

protected lemma or [Finite X] (hp:Rare (A*2) p) (hq:Rare (A*2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b:Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)

lemma fin_lt {n t:ℕ} (h:A*t ≤ n) : Rare A (fun x:Fin n => x.val < t) := by
  let f : {x:Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1,x.2⟩
  have hf:Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa

lemma fin_boundary {n t:ℕ} (h:A*2*t ≤ n) :
    Rare A (fun x:Fin n => x.val < t ∨ n ≤ x.val+t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val+t at hx
    change n - (x.val+1) < t
    omega)

end Rare

end OAI.Transcendence

namespace OAI.ABC.Transport.Box
open Real Decoder BoxAux
variable {s:ℕ} {L d B:ℝ}

lemma root_card_aux (s:ℕ) :
    Fintype.card (Root s) ≤ (s+1)^2 :=
  (Root.card_le s).trans (by gcongr; omega)

private lemma width_le (hB:0 ≤ B) (r:Root s) :
    (boxWidth B r:ℝ) ≤ exp (1+s*B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)

lemma card_bound (sc:Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4*(s:ℝ)^3*L := by
  have hc:0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord,Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r:Root s,exp (1+s*L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ, ← exp_nat_mul,exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)

lemma entry_val (g:Box s B) (r:Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val,entry_ofEntry]

private lemma val_injective:Function.Injective (val:Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g:G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he

lemma coord_lt (g:Box s B) (r:Root s) :
    ((g.coord r).val:ℝ) < exp (r.step*B) :=
  Nat.lt_ceil.mp (g.coord r).isLt

private lemma val_exists (g:G s ℤ)
    (h : ∀ r,0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x:Box s B,x.val = g := by
  let x:Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat,by have := h r; omega⟩⟩
  refine ⟨x,entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1

lemma bound_box_sub (x:Box s L) (h:L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr:(1:ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr,h]

private lemma bound_box (x:Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl

private def margin (B d:ℝ) (r:Root s) : ℕ :=
  ⌊exp (s - d+r.step*B)⌋₊

private def boundary (d:ℝ) (x:Box s B) : Prop :=
  ∃ r,(x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val+margin B d r
open OAI.Transcendence in
private lemma rare_boundary (sc:Scales s L d) :
    Rare ⌈exp (d/2)⌉₊ (fun x:Box s B => boundary d x) := by
  let A := ⌈exp (d/2)⌉₊
  have h (r:Root s) :
      A*Fintype.card (Root s)*2*margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ A*((s:ℝ)+1)^2*2*exp (s - d+r.step*B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall:Rare A (fun f:(r:Root s) → Fin (boxWidth B r) =>
      ∃ r,(f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val+margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord

private lemma boundary_card (sc:Scales s L d) :
    (Nat.card {x:Box s B // boundary d x} : ℝ) ≤
      exp (-(d/2))*Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d/2))
  rw [← mul_assoc, ← exp_add,add_neg_cancel,exp_zero,one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul,Nat.cast_le]; exact rare_boundary sc)

private lemma match_of_displacement (sc:Scales s L d)
    {f:Box s B → G s ℤ}
    (hi:Function.Injective f)
    (hf : ∀ x,Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d/2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near:(Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega

lemma match_left (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil B z - 1) (-d)) :
    Match (fun x:Box s B => z*x.val) val (exp (-(d/2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul,sub_eq_add_neg (s:ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)

lemma match_right (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil B z - 1) (-d)) :
    Match (fun x:Box s B => x.val*z) val (exp (-(d/2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one,sub_eq_add_neg (s:ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz

end OAI.ABC.Transport.Box

namespace OAI.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s:ℕ}

section
variable {R:Type*} [CommRing R]

lemma elem_commutator (r:Root s) (k:r.Mid) (x y:R) :
    (r.left k).elem x*(r.right k).elem y *
      ((r.left k).elem x)⁻¹*((r.right k).elem y)⁻¹ =
    r.elem (x*y) := by
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul,Root.mat_elem,Matrix.transvection,
    Root.left_i,Root.left_j,
    Root.right_i,Root.right_j,mul_add,mul_one,add_mul,one_mul,
    Matrix.single_mul_single_same,ne_eq,k.property.2.ne',not_false_eq_true,
    Matrix.single_mul_single_of_ne,add_zero,r.lt.ne']
  ac_rfl

lemma mem_pow_card_root (S:Set (G s R)) (g:G s R)
    (h : ∀ r:Root s,r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S^Fintype.card (Root s) := by
  let part (t:Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t,part t ∈ S^t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty,pow_zero,Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr,pow_succ']
    refine ⟨_,h r,_,ih,entry_ext ?_⟩
    intro q
    rw [entry_mul,Finset.sum_eq_zero,add_zero]
    · by_cases he:r = q
      · subst q; simp [part,Root.entry_elem,hr]
      · simp [part,Root.entry_elem,he,Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn:q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part,hn]
      · exact zero_mul _

end

private lemma simple_of_step_one (r:Root s) (h:r.step = 1) :
    ∃ i,r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val,by omega⟩,Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val+1
  omega

private lemma split_right (r:Root s) (h:1 < r.step) :
    ∃ k:r.Mid,(r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1,by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega

def letters (s M:ℕ) : Set (G s ℤ) :=
  {z | ∃ (i:Fin s) (t:ℤ),t.natAbs ≤ M ∧ z = simple i t}

lemma one_letters (s M:ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0,0,Nat.zero_le _,(simple_zero _).symm⟩

lemma inv_letters_pow {M n:ℕ} {z:G s ℤ} (h:z ∈ letters s M^n) :
    z⁻¹ ∈ letters s M^n := by
  have hs:(letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i,t,ht,hz⟩
    exact ⟨i, -t,by simpa using ht,by rw [simple_neg, ← hz,inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow,Set.inv_mem_inv] using h

private lemma comm_cost (r:Root s) (k:r.Mid) {M m:ℕ} {x y:ℤ}
    (hx:(r.left k).elem x ∈ letters s M^m)
    (hy:(r.right k).elem y ∈ letters s M^m) :
    r.elem (x*y) ∈ letters s M^(4*m) := by
  rw [← elem_commutator r k,show 4*m = m+m+m+m by omega,
    pow_add,pow_add,pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)

lemma elem_cost [NeZero s] {M:ℕ} (hM:0 < M)
    (w:ℕ) (r:Root s) (hw:r.step ≤ w) (n:ℕ) (hn:n ≤ M^r.step) :
    r.elem (n:ℤ) ∈ letters s M^(8^w:ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i,rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i,n,by simpa using hn,rfl⟩
    obtain ⟨k,hright⟩ := split_right r he
    have hpair (x y:ℕ) (hx:x ≤ M^(r.left k).step) (hy:y ≤ M) :
        r.elem ((x*y:ℕ) : ℤ) ∈ letters s M^(4*8^w:ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright,pow_one] using hy))
    have hq:n/M ≤ M^(r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright,r.step_add]
      exact hn)
    rw [show n = n/M*M+1*(n % M) by rw [one_mul,Nat.div_add_mod'],
      Nat.cast_add,Root.elem_add,
      show (8:ℕ)^(w+1) = 4*8^w+4*8^w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)

lemma prefixes {α:Type*} [Monoid α] (S:Set α) (hone:1 ∈ S)
    {x:α} {n:ℕ} (h:x ∈ S^n) :
    ∃ F:ℕ → α,F 0 = 1 ∧ F n = x ∧
      (∀ k,F k ∈ S^n) ∧ ∀ k, ∃ z ∈ S,F (k+1) = F k*z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h
    refine ⟨fun _ => 1,rfl,h.symm,fun _ => Set.one_mem_pow hone,fun _ => ?_⟩
    exact ⟨1,hone,(one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨F,h0,hn,he,hs⟩ := ih hb
    let F':ℕ → α
      | 0 => 1
      | k+1 => a*F k
    refine ⟨F',rfl,congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a,ha,by simp [F',h0]⟩
      obtain ⟨z,hz,hF⟩ := hs k
      exact ⟨z,hz,by simp [F',hF,mul_assoc]⟩

end OAI.ABC.Transport.BoxAux

namespace OAI.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s:ℕ} {L d:ℝ}

private lemma length_bound (hs:(1000:ℝ) ≤ s) :
    (wordLength s:ℝ) ≤ exp ((s:ℝ)^2) := by
  simpa [wordLength] using budget_length hs

private lemma mask_cost [NeZero s] (u:Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm:0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm,pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _

private lemma bound_elem (hL:0 ≤ L) {t:ℤ} {E:ℝ}
    (h : |(t:ℝ)| ≤ exp (E+L)) (r:Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have:(1:ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero,abs_zero]
    positivity

private lemma size_letter (sc:Scales s L d) {t:ℤ}
    (h:t.natAbs ≤ ⌈exp (L+d)⌉₊) :
    |(t:ℝ)| ≤ exp (1+(L+d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))

private lemma bound_prefix (sc:Scales s L d) {g:G s ℤ}
    (h:g ∈ letters s ⌈exp (L+d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L/4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i,t,ht,rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc,add_comm d]
  exact size_letter sc ht

private lemma node_match (sc:Scales s L d) {g:G s ℤ}
    (h:g ∈ letters s ⌈exp (L+d)⌉₊ ^ wordLength s)
    (i:Fin s) (j:ℤ) (hj : |(j:ℝ)| ≤ exp (L/4)) :
    Match (fun x:Box s L => x.val*g) (fun x => x.val*g*simple i j)
      (exp (-(d/2))) := by
  have hb:Bound (dil L (g*simple i j*g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L+L/4+L = L/4 by ring]
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))

private lemma leak_eq : -L/(16*s) = -(L/(8*s)/2) := by
  ring

private lemma step_eq :
    (1+1/(8*(s:ℝ)))*L = L+L/(8*s) := by ring

lemma boxTheorems:BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap,sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL',step_eq]
    simpa only [sub_add_eq_sub_sub,sub_self,zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have:NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F,h0,hend,hmem,hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F,h0,hend, ?_, ?_⟩
    · intro k
      obtain ⟨_,⟨i,t,ht,rfl⟩,he⟩ := hstep k
      exact ⟨i,t,(size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size),he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj

end OAI.ABC.Transport

namespace OAI.ABC.Decoder

structure Packet (G:Type) (p:ℕ) [Fact p.Prime] where
  V:Type
  B:Type
  [finV:Fintype V]
  [finB:Fintype B]
  [inhV:Nonempty V]
  [inhB:Nonempty B]
  [decV:DecidableEq V]
  [decB:DecidableEq B]
  π:Matrix B V (ZMod p)
  F:G → Matrix V B (ZMod p)
  left_inv (g:G) : π*F g = 1
instance inst_Packet_finV:type_of% @Packet.finV := @Packet.finV
instance inst_Packet_finB:type_of% @Packet.finB := @Packet.finB
instance inst_Packet_inhV:type_of% @Packet.inhV := @Packet.inhV
instance inst_Packet_inhB:type_of% @Packet.inhB := @Packet.inhB
instance inst_Packet_decV:type_of% @Packet.decV := @Packet.decV
instance inst_Packet_decB:type_of% @Packet.decB := @Packet.decB

abbrev PacketSys (G:Type) := ∀ (p:ℕ) [Fact p.Prime],Packet G p

end OAI.ABC.Decoder

namespace OAI.ABC.Decoder
open Polynomial

structure Packet.Strong {s p:ℕ} [Fact p.Prime] (P:Packet (G s ℤ) p)
    (a:ℝ) (q:ℕ) : Prop where
  dim:(Fintype.card P.V:ℝ) ≤ (8*(s:ℝ)^2/a)^(s^3:ℕ)*Fintype.card P.B
  pop:Fintype.card P.V ≤ (4*s^2*q*p^s+1)^(s^3)
  line : ∀ (σ:ℝ),0 < σ → σ ≤ a/(2*(s:ℝ)^3) → (s:ℝ)^3 ≤ σ*q →
    ∃ B:G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g,LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g,(Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1+4*(s:ℝ)^3*σ/a)*Fintype.card P.B) ∧
      ∀ (g:G s ℤ) (i:Fin s) (t:ℤ) (b:P.B),
        ∃ w:P.V → Polynomial (ZMod p),
          (∀ v,(w v).natDegree ≤ 4*s^2*q) ∧
          (∀ v,(w v).eval (t:ZMod p) = P.F (g*simple i t) v b) ∧
          ∀ (x:ℤ) (h:ℕ),(h:ℝ)+1 ≤ σ*q →
            (fun v => (taylor (x:ZMod p) (w v)).coeff h) ∈ B (g*simple i x)

def PacketSys.Strong {s:ℕ} (P:PacketSys (G s ℤ))
    (a:ℝ) (q:ℕ) : Prop :=
  ∀ (p:ℕ) [Fact p.Prime],(P p).Strong a q

end OAI.ABC.Decoder

/- Adapted from OpenAI, openai/math 2c4c41bc, the price argument for ABC, Apache 2.0. -/

namespace OAI.ABC.Transport
open Decoder OAI.Transcendence.MatrixApprox Filter
variable {G ι κ:Type} [Mul G] [Fintype ι] [Fintype κ]

def Leaks {p:ℕ} [Fact p.Prime] (P:Packet G p) (x y:ι → G)
    (R:Matrix ι ι ℤ) (ℓ:ℝ) : Prop :=
  LowRank (ℓ*Fintype.card ι*Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))

structure Good (P:PacketSys G) (x y:ι → G)
    (R:Matrix ι ι ℤ) (h ℓ:ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row:RowCost R h
  leaks : ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (g:G),Leaks (P p) (g*x ·) (g*y ·) R ℓ

def Trip (P:PacketSys G) (x y:ι → G) (h ℓ:ℝ) : Prop :=
  ∃ R,Good P x y R h ℓ

structure Ride (P:PacketSys G) (x y:ι → G) (h ℓ:ℝ) : Prop where
  forward:Trip P x y h ℓ
  backward:Trip P y x h ℓ

structure Shuttle (P:PacketSys G) (x:ι → G) (y:κ → G) (h ℓ:ℝ) (D:ℕ) : Prop where
  pos:0 < D
  left:Fintype.card ι ∣ D
  right:Fintype.card κ ∣ D
  ride {τ:Type} [Fintype τ] {f:τ → ι} {g:τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ

end OAI.ABC.Transport

namespace OAI.ABC.Transport.Expansion
open Decoder Filter

def Spec:Prop :=
  ∀ {s:ℕ} {a R L:ℝ},10^6 ≤ s → 0 < a → a ≤ 1/4 →
    (s:ℝ) ≤ R → 1/a ≤ R → R^8 ≤ L →
    ∀ (j:ℕ) {L':ℝ},L' = (1+1/(8*(s:ℝ)))^j*L →
      ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
        ∃ D:ℕ,D ≤ q^e ∧
          Shuttle P (fun g:Box s L => g.val) (fun g:Box s L' => g.val)
            ((q:ℝ)*L'*Real.exp L) (Real.exp (-L/(64*(s:ℝ)))) D

end OAI.ABC.Transport.Expansion

namespace OAI.ABC.Transport.Hermite
open Decoder Filter

def Spec:Prop :=
  ∀ {s:ℕ} {a σ:ℝ},2 ≤ s → 0 < a → a ≤ 1/4 →
    0 < σ → σ ≤ a/(2*(s:ℝ)^3) →
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ m ν:ℕ,0 < m ∧ 0 < ν ∧
        (m:ℝ) ≤ 12*(s:ℝ)^2/σ^2 ∧ (ν:ℝ) ≤ σ*q ∧
        ∀ (i:Fin s) (g:G s ℤ) (t:ℤ),
          Ride P (fun j:Fin m × Fin ν => g*simple i (j.1.val:ℤ))
            (fun j => g*simple i (t+j.1.val))
            (10*m*ν*Real.log (2+m + |(t:ℝ)|))
            (10*(s:ℝ)^3*σ/a)

end OAI.ABC.Transport.Hermite

namespace OAI.ABC.Transport.Expansion
open Real (exp log)

def level (s L:ℝ) (i:ℕ) : ℝ := (1+1/(8*s))^i*L

def strip (s X:ℝ) : ℝ := exp (-X/(16*s))

def fee (s a X σ:ℝ) : ℝ :=
  strip s X+10*s^3*σ/a+strip s X

def charge (X m ν:ℝ) : ℝ :=
  10*m*ν*log (2+m+exp (2*X))

structure Funded (s a X σ h ℓ:ℝ) : Prop where
  scale:s^4 ≤ X
  pos:0 < σ
  small:σ ≤ a/(2*s^3)
  tiny:σ ≤ 1
  offsets:12*s^2/σ^2 ≤ exp (X/4)
  height {N q m ν:ℝ} (hN:0 ≤ N) (hcap:N ≤ exp (s^2)) (hq:0 ≤ q)
      (hm:0 ≤ m) (hν:0 ≤ ν) (hnodes:m ≤ 12*s^2/σ^2)
      (hsamples:ν ≤ σ*q) : N*charge X m ν ≤ q*h
  leakage {N:ℝ} (hN:0 ≤ N) (hcap:N ≤ exp (s^2)) :
    N*fee s a X σ+strip s X ≤ ℓ

def PathBudgets (s a L:ℝ) (j:ℕ) (σ h ℓ:ℕ → ℝ) : Prop :=
  (∀ i < j,Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j,h i) ≤ level s L j*exp L ∧
  (∑ i ∈ Finset.range j,ℓ i) ≤ exp (-L/(64*s))

def Scheduled (s a L:ℝ) (j:ℕ) : Prop :=
  ∃ σ h ℓ:ℕ → ℝ,PathBudgets s a L j σ h ℓ

def ScheduledWithLowerBound (s a L:ℝ) (j:ℕ) : Prop :=
  ∃ σ h ℓ:ℕ → ℝ,
    (∀ i < j,strip s L*Real.sqrt (level s L i/level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ

end OAI.ABC.Transport.Expansion

namespace OAI.ABC.Transport
open Matrix
open scoped Kronecker
variable {ι κ τ V B K:Type}

section Discrepancy
variable [CommRing K]

lemma discrepancy_apply (x y:ι → Matrix V B K) (R:Matrix ι ι K)
    (i:ι × V) (j:ι × B) :
    discrepancy x y R i j =
      R i.1 j.1*(x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl

lemma discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z:ι → Matrix V B K) (R S:Matrix ι ι K) :
    discrepancy x z (S*R) =
      (S ⊗ₖ (1:Matrix V V K))*discrepancy x y R +
      discrepancy y z S*(R ⊗ₖ (1:Matrix B B K)) := by
  ext ⟨i,v⟩ ⟨j,b⟩
  simp only [discrepancy_apply,mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
    Finset.sum_mul,kroneckerMap_apply,one_apply,mul_ite,ite_mul,zero_mul,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma discrepancy_blockDiagonal [DecidableEq κ]
    (x y:ι × κ → Matrix V B K) (R:κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i,k)) (fun i => y (i,k)) (R k)).submatrix
          (fun u => ((u.1.1,u.2),u.1.2)) (fun u => ((u.1.1,u.2),u.1.2)) := by
  ext ⟨⟨i,k⟩,v⟩ ⟨⟨j,l⟩,b⟩
  simp only [submatrix_apply,blockDiagonal_apply,discrepancy_apply]
  by_cases h:k = l
  · subst l
    simp only [ite_true]
  · rw [if_neg h,if_neg h,zero_mul]

end Discrepancy

section Reduction
variable (p:ℕ)

lemma red_one [DecidableEq ι] : red p (1:Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

lemma red_mul [Fintype κ] (R:Matrix ι κ ℤ) (S:Matrix κ τ ℤ) :
    red p (R*S) = red p R*red p S :=
  Matrix.map_mul

lemma red_blockDiagonal [DecidableEq κ] (R:κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)

end Reduction

namespace RowCost
variable [Fintype κ] {R:Matrix ι κ ℤ} {h k:ℝ}

lemma mono (hR:RowCost R h) (hh:h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)

lemma entry_le (hR:RowCost R h) (i:ι) (j:κ) :
    |(R i j:ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x:ℝ)) (Finset.mem_univ j)).trans (hR i)

lemma one [DecidableEq κ] : RowCost (1:Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply,apply_ite]

lemma submatrix {σ:Type} [Fintype σ] (hR:RowCost R h)
    (f:τ → ι) (g:σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j:ℝ)|)).le (hR (f t))

lemma blockDiagonal [Fintype τ] [DecidableEq τ] {Q:τ → Matrix ι κ ℤ}
    (hQ : ∀ t,RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i,t⟩
  simpa [Fintype.sum_prod_type,blockDiagonal_apply,apply_ite] using hQ t i

lemma mul [Fintype τ] {S:Matrix κ τ ℤ}
    (hR:RowCost R h) (hS:RowCost S k) : RowCost (R*S) (h+k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j:ℝ)| * |(S j t:ℝ)| := by
      simp only [mul_apply,Int.cast_sum,Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j:ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le

end RowCost

end OAI.ABC.Transport


namespace OAI.ABC.Transport
open Decoder Matrix OAI.Transcendence.MatrixApprox Filter
variable {G ι κ:Type} [Fintype ι] [Fintype κ]

namespace Good

section
variable [Mul G] {P:PacketSys G} {x y z:ι → G}
  {R S:Matrix ι ι ℤ} {h h' ℓ ℓ':ℝ}

lemma mk' [i:DecidableEq ι]
    (hd:R.det ≠ 0) (hr:RowCost R h)
    (hl : ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (g:G),
      Leaks (P p) (g*x ·) (g*y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_,hr,hl⟩
  intro i'
  obtain rfl:i' = i := Subsingleton.elim _ _
  exact hd

lemma mono (t:Good P x y R h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne,t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma trans (t:Good P x y R h ℓ) (u:Good P y z S h' ℓ') :
    Good P x z (S*R) (h+h') (ℓ+ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks,u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul,discrepancy_mul _ ((P p).F ∘ (g*y ·)),add_mul,add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)

lemma reindex (t:Good P x y R h ℓ) (e f:κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero,abs_det_submatrix_equiv_equiv,abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g*(x ∘ e) ·)) ((P p).F ∘ (g*(y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g*x ·)) ((P p).F ∘ (g*y ·)) (red p R)).submatrix
          (fun i => (f i.1,i.2)) (fun j => (e j.1,j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _

lemma blockDiagonal [DecidableEq κ] {A:κ → Matrix ι ι ℤ}
    {x y:ι × κ → G}
    (t : ∀ k,Good P (fun i => x (i,k)) (fun i => y (i,k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal,discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma one [DecidableEq ι] (P:PacketSys G)
    (hxy:(Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ*Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,b⟩ h
    have hj:x j = y j := not_not.mp h
    by_cases hij:i = j
    · subst j
      simp only [discrepancy_apply,Function.comp_apply,hj,sub_self,mul_zero]
    · simp only [discrepancy_apply,one_apply_ne hij,zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)),Fintype.card_prod,Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)

end

lemma leftTranslate [Semigroup G] {P:PacketSys G} {x y:ι → G}
    {R:Matrix ι ι ℤ} {h ℓ:ℝ} (t:Good P x y R h ℓ) (g:G) :
    Good P (g*x ·) (g*y ·) R h ℓ := by
  refine ⟨t.det_ne,t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a*g)

lemma eventually_leaks [Monoid G] {P:PacketSys G} {x y:ι → G}
    {R:Matrix ι ι ℤ} {h ℓ:ℝ} (t:Good P x y R h ℓ) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1

end Good

end OAI.ABC.Transport

namespace OAI.ABC.Transport
open Decoder
variable {G ι κ:Type} [Fintype ι] [Fintype κ] {x y z:ι → G} {h h' ℓ ℓ':ℝ}

section
variable [Mul G] {P:PacketSys G}

namespace Trip

lemma mono (t:Trip P x y h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.mono hh hl⟩

lemma trans (t:Trip P x y h ℓ) (u:Trip P y z h' ℓ') :
    Trip P x z (h+h') (ℓ+ℓ') := by
  obtain ⟨_,t⟩ := t
  obtain ⟨_,u⟩ := u
  exact ⟨_,t.trans u⟩

lemma reindex (t:Trip P x y h ℓ) (e f:κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.reindex e f⟩

lemma of_match (P:PacketSys G) (hm:Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e,he⟩ := hm
  have t:Trip P x (y ∘ e) 0 ℓ := ⟨_,Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

lemma batch {x y:ι × κ → G}
    (t : ∀ i,Trip P (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u:Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_,Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

end Trip

namespace Ride

lemma mono (t:Ride P x y h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl,t.backward.mono hh hl⟩

lemma symm (t:Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward,t.forward⟩

lemma trans (t:Ride P x y h ℓ) (u:Ride P y z h' ℓ') :
    Ride P x z (h+h') (ℓ+ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h,add_comm ℓ]
  exact u.backward.trans t.backward

lemma reindex₂ (t:Ride P x y h ℓ) (e f:κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f,t.backward.reindex f e⟩

lemma of_match (P:PacketSys G) (hm:Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm,Trip.of_match P hm.symm⟩

lemma refl (P:PacketSys G) (x:ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _,by simp⟩

lemma batch {x y:ι × κ → G}
    (t : ∀ i,Ride P (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward,Trip.batch fun i => (t i).backward⟩

end Ride

end

section Translation
variable [Semigroup G] {P:PacketSys G}

lemma Trip.leftTranslate (t:Trip P x y h ℓ) (g:G) :
    Trip P (g*x ·) (g*y ·) h ℓ := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.leftTranslate g⟩

lemma Ride.leftTranslate (t:Ride P x y h ℓ) (g:G) :
    Ride P (g*x ·) (g*y ·) h ℓ :=
  ⟨t.forward.leftTranslate g,t.backward.leftTranslate g⟩

end Translation

end OAI.ABC.Transport


namespace OAI.ABC.Transport
open Decoder

structure Routing (G H:Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι:Type} [Fintype ι] (x y:ι → G) (h:H) (ℓ:ℝ) : Prop
  mono {ι:Type} [Fintype ι] {x y:ι → G} {h h':H} {ℓ ℓ':ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι:Type} [Fintype ι] {x y:ι → G} {h:H} {ℓ:ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι:Type} [Fintype ι] {x y z:ι → G} {h h':H} {ℓ ℓ':ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h+h') (ℓ+ℓ')
  reindex {ι κ:Type} [Fintype ι] [Fintype κ] {x y:ι → G} {h:H} {ℓ:ℝ} :
    ride x y h ℓ → ∀ e f:κ ≃ ι,ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι:Type} [Fintype ι] {x y:ι → G} {ℓ:ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ:Type} [Fintype ι] [Fintype κ] {x y:ι × κ → G} {h:H} {ℓ:ℝ} :
    (∀ i,ride (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι:Type} [Fintype ι] {x y:ι → G} {h:H} {ℓ:ℝ} :
    (∀ a b c:G,a*b*c = a*(b*c)) → ride x y h ℓ →
      ∀ g:G,ride (g*x ·) (g*y ·) h ℓ

def Routing.plain {G:Type} [Mul G] (P:PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let:Semigroup G := { mul := (· * ·),mul_assoc := assoc }
    exact Ride.leftTranslate

section General
variable {G H ι κ τ:Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h':H} {ℓ ℓ':ℝ} {D E:ℕ}

structure Routing.Shuttle (R:Routing G H) (x:ι → G) (y:κ → G) (h:H) (ℓ:ℝ) (D:ℕ) :
    Prop where
  pos:0 < D
  left:Fintype.card ι ∣ D
  right:Fintype.card κ ∣ D
  ride {τ:Type} [Fintype τ] {f:τ → ι} {g:τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R:Routing G H}

lemma Routing.refl (R:Routing G H) (x:ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _,by simp⟩

lemma Routing.pullback (R:Routing G H) {x y:ι → G} (t:R.ride x y h ℓ)
    {f:κ → ι} (hf:EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e,he⟩ := hf.exists_prod
  let d := Fintype.card κ/Fintype.card ι
  have u:R.ride (fun i:Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have:f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))

namespace Routing.Shuttle
variable {x:ι → G} {y:κ → G}

lemma of_ride [Nonempty τ] {f:τ → ι} {g:τ → κ}
    (hf:EvenFibers f) (hg:EvenFibers g) (t:R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos,hf.dvd,hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a,ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e,he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d,hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he,funext hd]
  exact R.reindex (R.pullback t ha) e d

lemma symm (t:Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos,t.right,t.left,fun hd hf hg => R.symm (t.ride hd hg hf)⟩

lemma mono (t:Routing.Shuttle R x y h ℓ D) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos,t.left,t.right,fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩

lemma enlarge (t:Routing.Shuttle R x y h ℓ D) (hE:0 < E) (hd:D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE,t.left.trans hd,t.right.trans hd,fun he => t.ride (hd.trans he)⟩

lemma trans_same {z:τ → G} (t:Routing.Shuttle R x y h ℓ D)
    (u:Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h+h') (ℓ+ℓ') D := by
  refine ⟨t.pos,t.left,u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a,ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)

lemma trans {z:τ → G} (t:Routing.Shuttle R x y h ℓ D)
    (u:Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h+h') (ℓ+ℓ') (D*E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))

end Routing.Shuttle

end General

lemma Routing.Shuttle.leftTranslate {G H ι κ:Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R:Routing G H} {x:ι → G} {y:κ → G} {h:H} {ℓ:ℝ} {D:ℕ}
    (t:Routing.Shuttle R x y h ℓ D) (a:G) :
    Routing.Shuttle R (a*x ·) (a*y ·) h ℓ D :=
  ⟨t.pos,t.left,t.right,fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ:Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ':ℝ} {D E:ℕ}

section
variable [Mul G] {P:PacketSys G}

lemma Shuttle.toRouting {x:ι → G} {y:κ → G} (t:Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos,t.left,t.right,t.ride⟩

lemma Routing.Shuttle.toShuttle {x:ι → G} {y:κ → G}
    (t:Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos,t.left,t.right,t.ride⟩

namespace Shuttle
variable {x:ι → G} {y:κ → G}

lemma of_ride [Nonempty τ] {f:τ → ι} {g:τ → κ}
    (hf:EvenFibers f) (hg:EvenFibers g) (t:Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle

lemma of_ride_self [Nonempty ι] {w:ι → G} (t:Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t

lemma of_match [Nonempty ι] (P:PacketSys G) {w:ι → G}
    (hm:Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)

lemma refl [Nonempty ι] (P:PacketSys G) (x:ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)

lemma symm (t:Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle

lemma mono (t:Shuttle P x y h ℓ D) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle

lemma enlarge (t:Shuttle P x y h ℓ D) (hE:0 < E) (hd:D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle

lemma trans_same {z:τ → G} (t:Shuttle P x y h ℓ D)
    (u:Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h+h') (ℓ+ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle

lemma trans {z:τ → G} (t:Shuttle P x y h ℓ D)
    (u:Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h+h') (ℓ+ℓ') (D*E) :=
  (t.toRouting.trans u.toRouting).toShuttle

end Shuttle

end

lemma Shuttle.leftTranslate [Semigroup G] {P:PacketSys G} {x:ι → G} {y:κ → G}
    (t:Shuttle P x y h ℓ D) (a:G) :
    Shuttle P (a*x ·) (a*y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle

end OAI.ABC.Transport

namespace OAI.ABC.Transport.Expansion
open Real (exp log sqrt)

lemma level_succ (s L:ℝ) (i:ℕ) :
    level s L (i+1) = (1+1/(8*s))*level s L i := by
  unfold level
  rw [pow_succ',mul_assoc]

private def overhead (s L:ℝ) : ℝ := exp (L/(128*s))

private structure Large (s R L:ℝ) : Prop where
  s_min:10^6 ≤ s
  bound:s ≤ R
  initial:R^8 ≤ L

namespace Large
variable {s R L:ℝ} (H:Large s R L)
private lemma s_one (H:Large s R L) : 1 ≤ s := (by norm_num:(1:ℝ) ≤ 10^6).trans H.s_min

private lemma s_pos (H:Large s R L) : 0 < s := zero_lt_one.trans_le H.s_one

private lemma R_one (H:Large s R L) : 1 ≤ R := H.s_one.trans H.bound

private lemma R_pos (H:Large s R L) : 0 < R := H.s_pos.trans_le H.bound

private lemma log_overhead_large (H:Large s R L) :
    1000*R^4 ≤ L/(128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h:128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000*R^4*(128*s) = 128000*R^4*s := by ring
    _ ≤ R^3*R^4*R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial

private lemma base_bound (H:Large s R L) {k:ℕ} (hk:k ≤ 4) :
    1000*s^k ≤ L/(128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)

private lemma overhead_large (H:Large s R L) :
    1000*R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_bound (H:Large s R L) {k:ℕ} (hk:k ≤ 4) :
    1000*s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma overhead_one (H:Large s R L) : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num:(1:ℝ) ≤ 1000).trans this

private lemma word_bound (H:Large s R L) : exp (s^2) ≤ overhead s L := by
  rw [overhead,Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num:(1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))

private lemma L_min (H:Large s R L) : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num:(2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial

private lemma L_pos (H:Large s R L) : 0 < L := zero_lt_two.trans_le H.L_min

private lemma strip_suppresses (H:Large s R L) :
    strip s L*overhead s L ≤ 1 := by
  rw [strip,overhead, ← Real.exp_add,Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]

private lemma leak_budget (H:Large s R L) :
    overhead s L^3*strip s L ≤ exp (-L/(64*s)) := by
  rw [strip,overhead, ← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]

private lemma charge_budget (H:Large s R L) :
    overhead s L^3/strip s L ≤ exp L := by
  rw [strip,overhead, ← Real.exp_nat_mul, ← Real.exp_sub,Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos,H.s_one]

private lemma sigma_small (H:Large s R L) {a σ:ℝ} (apos:0 < a) (ha:1/a ≤ R)
    (hσ:σ ≤ 2*strip s L) : σ ≤ a/(2*s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd:0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ*(2*s^3)/a = σ*(2*s^3)*(1/a) := by ring
    _ ≤ 2*strip s L*(2*s^3)*(1/a) := by gcongr
    _ ≤ 2*strip s L*(2*R^3)*R := by gcongr
    _ = strip s L*(4*R^4) := by ring
    _ ≤ strip s L*(1000*R^4) := by gcongr; norm_num
    _ ≤ strip s L*overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses

private lemma offsets (H:Large s R L) {X σ:ℝ} (hX:L ≤ X) (hσ:strip s X ≤ σ) :
    12*s^2/σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd:0 < strip s X := Real.exp_pos _
  calc
    12*s^2/σ^2 ≤ 1000*s^2/strip s X^2 := by gcongr; norm_num
    _ ≤ overhead s L/strip s X^2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead,strip, ← Real.exp_nat_mul, ← Real.exp_sub,Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one,H.L_pos.trans_le hX]

private lemma leakage (H:Large s R L) {a X σ N:ℝ} (apos:0 < a) (ha:1/a ≤ R)
    (hσ:strip s X ≤ σ) (hcap:N ≤ exp (s^2)) :
    N*fee s a X σ+strip s X ≤ overhead s L^2*σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos:0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos:0 < fee s a X σ := by unfold fee; positivity
  have opos:0 < overhead s L := Real.exp_pos _
  have he:3+10*R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L*fee s a X σ+overhead s L*strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L*(3*strip s X+10*s^3*σ*(1/a)) := by
        unfold fee
        ring
    _ ≤ overhead s L*(3*σ+10*R^3*σ*R) := by gcongr
    _ = overhead s L*(3+10*R^4)*σ := by ring
    _ ≤ overhead s L*overhead s L*σ := by gcongr
    _ = overhead s L^2*σ := by rw [sq]

private lemma charge_le (H:Large s R L) {X σ q m ν:ℝ}
    (hX:L ≤ X) (hσ:strip s X ≤ σ) (hq:0 ≤ q) (hm:0 ≤ m) (hν:0 ≤ ν)
    (hnodes:m ≤ 12*s^2/σ^2) (hsamples:ν ≤ σ*q) :
    charge X m ν ≤ overhead s L*q*(X/σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm':m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog:log (2+m+exp (2*X)) ≤ 3*X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3*exp (2*X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X*exp (2*X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3*X) := by rw [← Real.exp_add]; ring_nf
  have spos:0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound:360*s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num:(360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10*m*ν*(3*X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10*(12*s^2/σ^2)*(σ*q)*(3*X) := by gcongr
    _ = 360*s^2*q*(X/σ) := by field_simp; ring
    _ ≤ overhead s L*q*(X/σ) := by gcongr

private lemma funded (H:Large s R L) {a X Y w:ℝ}
    (apos:0 < a) (ha:1/a ≤ R)
    (hX:L ≤ X) (hY:X ≤ Y) (hw:w = sqrt (X/Y)) :
    Funded s a X (strip s X+strip s L*w)
      (overhead s L^2*(Y/strip s L)*w)
      (overhead s L^2*(strip s X+strip s L*w)) := by
  let σ := strip s X+strip s L*w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds:0 < strip s L := Real.exp_pos _
  have dx:0 < strip s X := Real.exp_pos _
  have wp:0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu:w ≤ 1 := by rw [hw,Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ:strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu:σ ≤ 2*strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_,sp,H.sigma_small apos ha σu, ?_,H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov:2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat:X/σ ≤ Y/strip s L*w := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ sp ds]
      have ws:w^2 = X/Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq:Y*w^2 = X := by rw [ws]; field_simp
      calc
        X*strip s L = Y*w*(strip s L*w) := by linear_combination -strip s L*eq
        _ ≤ Y*w*σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op:0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N*(overhead s L*q*(X/σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L*(overhead s L*q*(Y/strip s L*w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap

private lemma level_mono (H:Large s R L) : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij

private lemma le_level (H:Large s R L) (i:ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level,pow_zero,one_mul] using this

private lemma strip_step (H:Large s R L) (i:ℕ) :
    2*strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h:128*s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1*strip s ((1+1/(8*s))*level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip,strip, ← Real.exp_add,Real.exp_le_exp]
      field_simp
      linarith

private lemma sum_strip (H:Large s R L) (j:ℕ) :
    (∑ i ∈ Finset.range j,strip s (level s L i)) ≤ 2*strip s L := by
  let f (i:ℕ) := 2*strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j,(f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma sqrt_step (H:Large s R L) (Y:ℝ) (i:ℕ) :
    sqrt (level s L i/Y) ≤
      32*s*sqrt (level s L (i+1)/Y) - 32*s*sqrt (level s L i/Y) := by
  have hs := H.s_pos
  have a:1+1/(32*s) ≤ sqrt (1+1/(8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b:1 ≤ 32*s*sqrt (1+1/(8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ,mul_div_assoc,Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b

private lemma sum_sqrt (H:Large s R L) (j:ℕ) :
    (∑ i ∈ Finset.range j,sqrt (level s L i/level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i:ℕ) := 32*s*sqrt (level s L i/level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j,(f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne',Real.sqrt_one,mul_one]
      exact sub_le_self _ (by positivity)

private lemma schedule (H:Large s R L) {a:ℝ} (apos:0 < a) (ha:1/a ≤ R) (j:ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i:ℕ) := sqrt (level s L i/Y)
  let σ (i:ℕ) := strip s (level s L i)+strip s L*w i
  have yp:0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp:0 < strip s L := Real.exp_pos _
  have wo:(∑ i ∈ Finset.range j,w i)+2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw:(∑ i ∈ Finset.range j,w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ,fun i => overhead s L^2*(Y/strip s L)*w i,
    fun i => overhead s L^2*σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L^2*(Y/strip s L)*overhead s L := by
        gcongr; linarith
      _ = Y*(overhead s L^3/strip s L) := by ring
      _ ≤ Y*exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ:(∑ i ∈ Finset.range j,σ i) ≤ overhead s L*strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2*strip s L+strip s L * ∑ i ∈ Finset.range j,w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j,w i)+2)*strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

end Large

lemma scheduled_with_lower_bound {s a R L:ℝ} (hs:10^6 ≤ s) (apos:0 < a)
    (hsR:s ≤ R) (ha:1/a ≤ R) (hL:R^8 ≤ L) (j:ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs,hsR,hL⟩ apos ha j

lemma scheduled {s a R L:ℝ} (hs:10^6 ≤ s) (apos:0 < a)
    (hsR:s ≤ R) (ha:1/a ≤ R) (hL:R^8 ≤ L) (j:ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ,h,ℓ,_,budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ,h,ℓ,budgets⟩

end OAI.ABC.Transport.Expansion

namespace OAI.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)

section Word
variable {C:Type} [AddCommMonoid C] [Preorder C]

private lemma batch_right {H:Type} [Group H] {R:Routing H C}
    {A B:Type} [Fintype A] [Fintype B]
    {x y:A × B → H} {h:C} {ℓ:ℝ}
    (hb : ∀ b,R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r:R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes:BoxTheorems)
variable {s:ℕ} {R:Routing (G s ℤ) C}
variable {J:Type} [Fintype J]

structure Lines (R:Routing (G s ℤ) C) (node:J → ℤ) (X:ℝ)
    (h:C) (ℓ:ℝ) : Prop where
  small (j:J) : |(node j:ℝ)| ≤ exp (X/4)
  ride (i:Fin s) (x:G s ℤ) (t:ℤ) (ht : |(t:ℝ)| ≤ exp (2*X)) :
    R.ride (fun j => x*simple i (node j))
      (fun j => x*simple i t*simple i (node j)) h ℓ
variable {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ}

private lemma letter
    (lines:Lines R node X h ℓ)
    (i:Fin s) (t:ℤ) (ht : |(t:ℝ)| ≤ exp (2*X))
    (x y:Box s X → G s ℤ)
    (hxy : ∀ g,y g = x g*simple i t)
    (hx : ∀ j,Match x (fun g => x g*simple i (node j)) (strip s X))
    (hy : ∀ j,Match y (fun g => y g*simple i (node j)) (strip s X)) :
    R.ride (fun gj:Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X+ℓ+strip s X) := by
  let withOffset (z:Box s X → G s ℤ) (gj:Box s X × J) :=
    z gj.1*simple i (node gj.2)
  have into:R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along:R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g*simple i (node j)) (fun j => y g*simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out:R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add,add_zero] using R.trans (R.trans into along) out
variable {Y:ℝ}

private lemma word (boxes:BoxTheorems) {s:ℕ} {R:Routing (G s ℤ) C} {J:Type} [Fintype J] {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ} {Y:ℝ} (hs:1000 ≤ s) (hX:(s:ℝ)^4 ≤ X)
    (hY:Y = (1+1/(8*(s:ℝ)))*X) (lines:Lines R node X h ℓ)
    (u:Box s Y) :
    R.ride (fun gj:Box s X × J => gj.1.val)
      (fun gj => gj.1.val*u.val)
      (wordLength s • h)
      (wordLength s*(strip s X+ℓ+strip s X)) := by
  obtain ⟨F,h0,hend,steps,stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0,mul_one,Nat.cast_zero,zero_mul,zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i,t,ht,step⟩ := steps k
    simp only [Nat.cast_succ,add_mul,one_mul,succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val*F k) (fun g => g.val*F (k+1))
      (fun g => by rw [step,mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))

lemma word_shuttle (boxes:BoxTheorems) {s:ℕ} {R:Routing (G s ℤ) C} {J:Type} [Fintype J] {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ} {Y:ℝ} [Nonempty J] (hs:1000 ≤ s) (hX:(s:ℝ)^4 ≤ X)
    (hY:Y = (1+1/(8*(s:ℝ)))*X) (lines:Lines R node X h ℓ) :
    Routing.Shuttle R (fun g:Box s X => g.val) (fun u:Box s Y => u.val)
      (wordLength s • h)
      (wordLength s*(strip s X+ℓ+strip s X)+strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj:Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj:Box s Y × Box s X × J) := ugj.2.1.val*ugj.1.val
  let stop (ugj:Box s Y × Box s X × J) := ugj.1.val
  have follow:R.ride start mid
      (wordLength s • h) (wordLength s*(strip s X+ℓ+strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd:R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd

end Word

section Path
variable (boxes:BoxTheorems) (lines:Hermite.Spec)
variable {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4)
private lemma step (boxes:BoxTheorems) (lines:Hermite.Spec) {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4) {X Y σ h ℓ:ℝ}
    (hY:Y = (1+1/(8*(s:ℝ)))*X)
    (budget:Funded s a X σ h ℓ) :
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ D:ℕ,D ≤ q^2 ∧
        Shuttle P (fun g:Box s X => g.val) (fun u:Box s Y => u.val)
          (q*h) ℓ D := by
  have room : ∀ᶠ q:ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ)*(Fintype.card (Box s X)*exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega:2 ≤ s) apos amax budget.pos budget.small,room]
    with q hermite hq
  intro P hP
  obtain ⟨m,ν,mp,νp,nodes,samples,moves⟩ := hermite P hP
  have:Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
  have:Nonempty (Fin ν) := ⟨⟨0,νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines:Lines (Routing.plain P) (fun j:Fin m × Fin ν => (j.1.val:ℤ))
      X (charge X m ν) (10*(s:ℝ)^3*σ/a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_,Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    have νb:(ν:ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y)*(Fintype.card (Box s X)*(exp (X/4)*q)) := by
        gcongr
      _ ≤ (q:ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc,sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)

private lemma path (boxes:BoxTheorems) (lines:Hermite.Spec) {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4) {L:ℝ} {σ h ℓ:ℕ → ℝ} (j:ℕ)
    (budget : ∀ i < j,Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ D:ℕ,D ≤ q^(1+2*j) ∧
        Shuttle P (fun g:Box s L => g.val) (fun u:Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j,h i) (∑ i ∈ Finset.range j,ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s:ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero,pow_one,Finset.range_zero,Finset.sum_empty,mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_,hq,Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s:ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)),last] with q pre post
    intro P hP
    obtain ⟨_,size₁,ride₁⟩ := pre P hP
    obtain ⟨_,size₂,ride₂⟩ := post P hP
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add (q:ℝ)]
    refine ⟨_, ?_,Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc,pow_add]
    exact Nat.mul_le_mul size₁ size₂

end Path

lemma of_geometry_hermite (boxes:BoxTheorems) (lines:Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs':(10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ,h,ℓ,pointwise,height,leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1+2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_,size,ride⟩ := path_q P hP
  refine ⟨_,size,Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)

end OAI.ABC.Transport.Expansion

namespace OAI.Transcendence.Hermite
open Polynomial
variable {K ι:Type*} [Field K] [Fintype ι]

lemma sum_multiplicity_le (p:K[X]) {x:ι → K} (hx:Function.Injective x) :
    ∑ i,p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset,p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x:ι → K} {m:ι → ℕ}

variable (x m) (N:ℕ)

variable {x m N} [CharZero K]

end OAI.Transcendence.Hermite

namespace OAI.ABC.Transport.Hermite
open Polynomial

abbrev Slot (m ν:ℕ) := Fin m × Fin ν
variable {R:Type*} [CommRing R] {m ν:ℕ}

def sample (x:R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x+j.1.val))

def fundamental (R:Type*) [CommRing R] (j:Slot m ν) : R[X] :=
  (X - C (j.1.val:R))^j.2.val *
    ∏ k ∈ Finset.univ.erase j.1,(X - C (k.val:R))^ν

def matrix (x:R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i

lemma sample_apply (x:R) (f:R[X]) (j:Slot m ν) :
    sample x f j = (taylor (x+j.1.val) f).coeff j.2.val := rfl
variable {K:Type*} [Field K]

lemma zero_of_sample_zero
    (hinj:Function.Injective (fun j:Fin m => (j.val:K)))
    (x:K) (f:K[X]) (hd:f.degree < (↑(m*ν) : WithBot ℕ))
    (hf:sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn,Nat.cast_lt] at hd
  have hinj':Function.Injective (fun j:Fin m => x+(j.val:K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m*ν = ∑ _j:Fin m,ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j,⟨_,hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))

lemma matrix_map {S:Type*} [CommRing S] (x:R) (φ:R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix,Matrix.map_apply,Matrix.of_apply,sample_apply, ← coeff_map,
    map_taylor,fundamental,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_prod,map_X,_root_.map_add,map_natCast φ,map_C]

lemma slot_bound (j:Slot m ν) : j.2.val+(m - 1)*ν < m*ν := by
  have hm:0 < m := j.1.pos
  calc
    _ < ν+(m - 1)*ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul,show 1+(m - 1) = m by omega]

lemma fundamental_degree (j:Slot m ν) :
    (fundamental R j).degree < ↑(m*ν) := by
  have hx (i h:ℕ) : ((X - C (i:R))^h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i:R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))

lemma fundamental_off (i j:Slot m ν) (h:i.1 ≠ j.1) :
    sample (0:R) (fundamental R j) i = 0 := by
  have hi:i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g,hg⟩ : (X - C (i.1.val:R))^ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply,zero_add,hg,taylor_mul,taylor_pow,map_sub,taylor_X,
    taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_neg i.2.isLt.not_ge]

lemma independent_triangle {ι M:Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v:ι → M} (w:ι → ℕ) (d:ι → M →ₗ[K] K)
    (diag : ∀ i,d i (v i) ≠ 0) (off : ∀ i j,i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj',zero_mul]
      · rw [off i j (Ne.symm hj) hj',mul_zero]

def sampleLT (x:R) : degreeLT R (m*ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m*ν)).subtype

lemma ker_sampleLT (hinj:Function.Injective (fun j:Fin m => (j.val:K))) (x:K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)

lemma det_ne_zero (hinj:Function.Injective (fun j:Fin m => (j.val:K))) (x:K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v:Slot m ν → degreeLT K (m*ν) :=
    fun j => ⟨fundamental K j,mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0:K) (fundamental K j) j ≠ 0
    rw [sample_apply,zero_add,fundamental,taylor_mul,taylor_pow,map_sub,taylor_X,
      taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      taylor_coeff_zero,eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0:K) (fundamental K j) i = 0
    by_cases hi:i.1 = j.1
    · rw [sample_apply,zero_add,hi,fundamental,taylor_mul,taylor_pow,map_sub,
        taylor_X,taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_neg]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi

lemma det_ne_zero_int (t:ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ:ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det,h,map_zero]

end OAI.ABC.Transport.Hermite

namespace OAI.ABC.Transport.Hermite
open Polynomial
variable {m ν:ℕ}

private def Bound (x:ℝ) (p:ℝ[X]) (B:ℝ) : Prop :=
  ∀ k:ℕ, |(taylor x p).coeff k| ≤ B

private lemma factor {x A B k:ℝ} {p:ℝ[X]} (hp:Bound x p B)
    (h:1 + |x - k| ≤ A) :
    Bound x ((X - C k)*p) (A*B) := by
  have hB:0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc, ← map_sub,
    add_mul,coeff_add,coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul,one_mul,abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d

private lemma factor_pow {x A k:ℝ} {p:ℝ[X]} {b:ℕ} (hp:Bound x p (A^b))
    (h:1 + |x - k| ≤ A) (r:ℕ) :
    Bound x ((X - C k)^r*p) (A^(r+b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,pow_succ']
    exact factor ih h

private lemma fundamental_bound {x A:ℝ} (h : ∀ i:Fin m,1 + |x - i.val| ≤ A)
    (j:Slot m ν) :
    Bound x (fundamental ℝ j) (A^(m*ν)) := by
  have prod (s:Finset (Fin m)) :
      Bound x (∏ i ∈ s,(X - C (i.val:ℝ))^ν) (A^(s.card*ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul,pow_zero]
      intro d
      rw [taylor_one,coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le

lemma matrix_height (t:ℤ) (i:Slot m ν) :
    ∑ j:Slot m ν, |((matrix t i j:ℤ) : ℝ)| ≤
      Real.exp (10*m*ν*Real.log (2+m + |(t:ℝ)|)) := by
  let A := 2+(m:ℝ) + |(t:ℝ)|
  have hA:2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k:Fin m) : 1 + |(t:ℝ)+i.1.val - k.val| ≤ A := by
    have bd (j:Fin m) : (j.val:ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le',abs_le]
    constructor
    · linarith only [bd k,Nat.cast_nonneg (α := ℝ) i.1.val,neg_le_abs (t:ℝ)]
    · linarith only [bd i.1,Nat.cast_nonneg (α := ℝ) k.val,le_abs_self (t:ℝ)]
  have unit (j:Slot m ν) : |((matrix t i j:ℤ) : ℝ)| ≤ A^(m*ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m*ν) ≤ A^(m*ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m*ν)).le
  simp only [Finset.sum_const,Finset.card_univ,Slot,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul]
  have hpos:0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add,show (10:ℝ)*m*ν = ↑(10*(m*ν)) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num:(1:ℝ) ≤ 2).trans hA) (by omega)

end OAI.ABC.Transport.Hermite

namespace OAI.ABC.Transport.Hermite
open Polynomial
open Module (finrank)

structure Line (K V B:Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D:ℕ) (η:ℝ) where
  F:ℤ → Matrix V B K
  π:Matrix B V K
  left_inv (z) : π*F z = 1
  plus:ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1+η)*Fintype.card B
  w:B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z:ℤ) (h:ℕ) : h < ν →
    (fun v => (taylor (z:K) (w b v)).coeff h) ∈ plus z

namespace Line
section
variable {K V B:Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D:ℕ} {η:ℝ} (L:Line K V B ν D η)

private lemma col_mem (z:ℤ) (b:B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_,(L.F z).mulVec_single_one b⟩

private lemma project_col (z:ℤ) (b:B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,L.left_inv,
    Matrix.one_mulVec]
variable (m:ℕ)

private def stack (t:ℤ) :
    (V → degreeLT K (m*ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t:K)).comp (LinearMap.proj v))
end
section
variable {K V B:Type} [Field K] [Fintype B] [DecidableEq B]
 {ν D:ℕ} {η:ℝ}
variable (m:ℕ)
private lemma stack_apply (t:ℤ) (f:V → degreeLT K (m*ν)) (i:Slot m ν) (v:V) :
    stack m t f i v = sample (t:K) (f v) i := rfl
private lemma stack_ker (t:ℤ) (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t:K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)

end
section
variable {K V B:Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
 {ν D:ℕ} {η:ℝ} (L:Line K V B ν D η)
variable (m:ℕ)
private def plusSpace (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t+i.1.val)

private def transported (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)

private lemma plusSpace_size (t:ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m*ν)*((1+η)*Fintype.card B) := by
  let f:(L.plusSpace m t) →ₗ[K] ((i:Slot m ν) → L.plus (t+i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi:Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype,Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [Slot]

private lemma transported_size (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m*ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))

private def family (j:Fin (m*ν - D) × B) (v:V) : degreeLT K (m*ν) :=
  ⟨X^j.1.val*L.w j.2 v,mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩

private lemma family_mem (t:ℤ) (j:Fin (m*ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z:ℤ := t+i.1.val
  have eq:stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val,(taylor (z:K) (X^j.1.val)).coeff d.1 •
        (fun v => (taylor (z:K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply,sample_apply,family,taylor_mul,coeff_mul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,z,Int.cast_add,Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt

private lemma family_independent:LinearIndependent K (L.family m) := by
  let c (h:ℕ) : (V → degreeLT K (m*ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j:Fin (m*ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X^_*L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead,L.project_col,Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h,lead,L.project_col,Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz:c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (if_neg h.not_ge)
      rw [hz,map_zero,Pi.zero_apply]

private lemma intersection_lower (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    (m*ν - D)*Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod,Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨_,L.family_mem m 0 j,rfl⟩,L.family_mem m t j⟩

private def joint (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t

private def project:(Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _

private lemma project_joint (t:ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t+i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_,rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec,L.left_inv,Matrix.one_mulVec]

private lemma in_transported (t:ℤ) (j:Slot m ν) (b:B) :
    (fun i => matrix (t:K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f:V → degreeLT K (m*ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u:ℤ) (i:Slot m ν) :
      stack m u f i = matrix (u:K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f,Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_),funext (entry t)⟩
  intro i _
  rw [entry,Int.cast_zero,zero_add]
  by_cases hi:i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz:matrix (0:K) i j = 0 := fundamental_off i j hi
    rw [hz,zero_smul]
    exact Submodule.zero_mem _

private def delta (t:ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t+i.1.val)) (matrix (t:K))

private lemma col_delta (t:ℤ) (j:Slot m ν) (b:B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j,b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq:LinearEquiv.curry K K _ _ ((L.delta m t).col (j,b)) =
      (fun i => matrix (t:K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t:K) i j • (L.F (t+i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub,map_smul,map_smul,L.project_col,L.project_col,sub_self]

private lemma rank_joint (t:ℤ) :
    (m*ν)*Fintype.card B+(L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h:(L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j,b⟩,rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,L.project_joint,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    finrank_top,Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,Slot,
    Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _

private lemma rank_count (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    m*ν*Fintype.card B+(L.delta m t).rank+m*ν*Fintype.card B ≤
      finrank K (L.plusSpace m 0)+finrank K (L.plusSpace m t)+D*Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega

private lemma rank_estimate (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    ((L.delta m t).rank:ℝ) ≤ (2*η*(m*ν)+D)*Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h,h₁,h₂]

lemma rank_bound (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    ((discrepancy (fun j:Slot m ν => L.F j.1.val) (fun i => L.F (t+i.1.val))
      (matrix (t:K))).rank:ℝ) ≤ (2*η*(m*ν)+D)*Fintype.card B :=
  L.rank_estimate m t hinj

end
end Line

end OAI.ABC.Transport.Hermite

namespace OAI.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q:ℕ} {a σ:ℝ}

structure Fits (s:ℕ) (a σ:ℝ) (q m ν:ℕ) : Prop where
  σpos:0 < σ
  small:σ ≤ a/(2*(s:ℝ)^3)
  large:(s:ℝ)^3 ≤ σ*q
  many:(ν:ℝ) ≤ σ*q
  loss:4*(s:ℝ)^2*q ≤ (2*(s:ℝ)^3*σ/a)*(m*ν)

lemma choose_parameters (hs:2 ≤ s) (ha:0 < a) (ha':a ≤ 1/4)
    (hσ:0 < σ) (hσ':σ ≤ a/(2*(s:ℝ)^3)) (hq':(s:ℝ)^3 ≤ σ*q) :
    ∃ m ν:ℕ,0 < m ∧ 0 < ν ∧
      (m:ℝ) ≤ 12*(s:ℝ)^2/σ^2 ∧ Fits s a σ q m ν := by
  have hs2:(2:ℝ) ≤ s := by exact_mod_cast hs
  have hs1:(1:ℝ) ≤ s := (by norm_num:(1:ℝ) ≤ 2).trans hs2
  have ha1:a ≤ 1 := ha'.trans (by norm_num)
  have hσ1:σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2/σ^2⌉₊
  let ν := ⌊σ*q⌋₊
  have hm:2/σ^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hν:σ*q/2 ≤ (ν:ℝ) := by
    have hl:σ*q < (ν:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hq,hl]
  refine ⟨m,ν,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_,hσ,hσ',hq',Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity:σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2),one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4*(s:ℝ)^2*q = 2*2*(s:ℝ)^2*q := by norm_num
      _ ≤ 2*s*(s:ℝ)^2*q := by gcongr
      _ = (2*(s:ℝ)^3*σ/1)*(2/σ^2*(σ*q/2)) := by
        field_simp
      _ ≤ (2*(s:ℝ)^3*σ/a)*(m*ν) := by gcongr

private lemma leakage {p:ℕ} [Fact p.Prime] (fit:Fits s a σ q m ν)
    (P:Packet (G s ℤ) p) (str:P.Strong a q) (large:m ≤ p)
    (i:Fin s) (g:G s ℤ) (t:ℤ) :
    Leaks P (fun j:Slot m ν => g*simple i (j.1.val:ℤ))
      (fun j => g*simple i (t+j.1.val)) (matrix t)
      (10*(s:ℝ)^3*σ/a) := by
  obtain ⟨B,hsub,hsize,hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L:Line (ZMod p) P.V P.B ν (4*s^2*q) (4*(s:ℝ)^3*σ/a) :=
    { F := fun z => P.F (g*simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g*simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h:ℝ)+1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj:Function.Injective (fun j:Fin m => (j.val:ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m*ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))

lemma Fits.good (fit:Fits s a σ q m ν) (P:PacketSys (G s ℤ))
    (str:P.Strong a q) (i:Fin s) (g:G s ℤ) (t:ℤ) :
    Good P (fun j:Slot m ν => g*simple i (j.1.val:ℤ))
      (fun j => g*simple i (t+j.1.val)) (matrix t)
      (10*m*ν*Real.log (2+m + |(t:ℝ)|)) (10*(s:ℝ)^3*σ/a) := by
  refine ⟨?_,matrix_height t, ?_⟩
  · let d₀:DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd:d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k*g) t

lemma established:Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s:ℝ)^3))] with q hq
  intro P str
  obtain ⟨m,ν,hm,hν,hcard,fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m,ν,hm,hν,hcard,fit.many,fun i g t => ⟨⟨_,fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add,add_neg_cancel_left,Int.cast_neg,abs_neg]
    using fit.good P str i (g*simple i t) (-t)

end OAI.ABC.Transport.Hermite

namespace OAI.ABC.Transport.Expansion

lemma proved:Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end OAI.ABC.Transport.Expansion

/- Wide column packets for the transport theorem. Based on OpenAI's ABC/Decoder and Transport. -/

namespace FermatCatalanBlocks.Column

open OAI.ABC.Decoder Polynomial
open scoped Classical
section

variable {s p q d:ℕ} [Fact p.Prime] [NeZero s]

def wide (p d:ℕ) [Fact p.Prime] (w:G s ℤ → Word s) (a:ℝ) (ha:0 ≤ a) :
    Packet (G s ℤ) p where
  V := Room p s d
  B := Window p s d a
  inhV := ⟨⟨0,by simp⟩⟩
  inhB := ⟨⟨⟨0,by simp⟩,by simpa using ha⟩⟩
  π := select (p := p) (inc p s d a)
  F g := frame p d a (w g)
  left_inv g := project_frame (w g) (Function.Embedding.refl _)

def Grows (p s d:ℕ) [Fact p.Prime] (a:ℝ) : Prop :=
  let r := coreRadius s d
  ∀ h:ℝ,0 ≤ h → (s:ℝ)^3/r*h ≤ 1 →
    (Fintype.card (Window p s d (a+h)) : ℝ) ≤
      (1+2*((s:ℝ)^3/r*h))*Fintype.card (Window p s d a)

lemma wide_strong (w:G s ℤ → Word s)
    (step : ∀ (g:G s ℤ) (i:Fin s) (x:ℤ),
      point p (w (g*simple i x)) = point p (w g ++ [(i.rev,x)]))
    (hq:0 < q) (dimEq:d = 4*s^2*q*p^(s-1)) (a:ℝ) (ha:0 ≤ a)
    (growth:Grows p s d a)
    (size:(Fintype.card (Room p s d) : ℝ) ≤
      (8*(s:ℝ)^2/(1/(s:ℝ)^7))^(s^3:ℕ)*Fintype.card (Window p s d a))
    (pop:Fintype.card (Room p s d) ≤ (4*s^2*q*p^s+1)^(s^3)) :
    (wide p d w a ha).Strong (1/(s:ℝ)^7) q := by
  subst d
  let k := 4*s^2*q
  let e := s-1
  let d := k*p^e
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).pos
  have hs:0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  refine ⟨size,pop,?_⟩
  intro σ pos sm _
  let n := ⌊σ*q⌋₊
  let t := (n:ℝ)*(p:ℝ)^e
  have hn:(n:ℝ) ≤ σ*q := Nat.floor_le (by positivity)
  have scale:(s:ℝ)^3/coreRadius s d*t ≤ 2*(s:ℝ)^10*σ := by
    calc
      _ = 2*(s:ℝ)^10*((n:ℝ)/q) := by
        unfold coreRadius d k t
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hn) (by positivity)
  have small:2*(s:ℝ)^10*σ ≤ 1 := by
    field_simp at sm
    linarith only [sm]
  have vol := growth t (by unfold t; positivity) (scale.trans small)
  refine ⟨fun g => space p d (a+t) (w g),?_,?_,?_⟩
  · intro g
    change LinearMap.range (frame p d a (w g)).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact included (w g) m (le_add_of_nonneg_right (by unfold t; positivity))
  · intro g
    refine (Nat.cast_le.mpr (dim p d (a+t) (w g))).trans (vol.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left scale (by norm_num:(0:ℝ) ≤ 2)).trans_eq ?_
    field_simp
    ring
  · intro g i z b
    obtain ⟨f,deg,anchor,nodes⟩ := normalized (p := p) (k := k) (e := e)
      (a := a) (w (g*simple i z)) i.rev b n
    refine ⟨fun v => taylor (-(z:ZMod p)) (f v),?_,?_,?_⟩
    · intro v
      rw [natDegree_taylor]
      exact deg v
    · intro v
      rw [taylor_eval,add_neg_cancel]
      exact anchor v
    · intro x h lt
      have hl:h < n := Nat.le_floor (by simpa using lt)
      have e1:point p (w (g*simple i z) ++ [(i.rev,x-z)]) = point p (w (g*simple i x)) := by
        rw [← step,mul_assoc, ← simple_add,add_sub_cancel]
      have e2:space p d (a+t) (w (g*simple i z) ++ [(i.rev,x-z)]) =
          space p d (a+t) (w (g*simple i x)) := by simp only [space,cell,e1]
      change (fun v:Room p s d => (taylor (x:ZMod p) (taylor (-(z:ZMod p)) (f v))).coeff h) ∈ space p d (a+t) (w (g*simple i x))
      rw [← e2]
      simpa only [taylor_taylor,Int.cast_add,Int.cast_neg,sub_eq_add_neg] using nodes (x-z) h hl

end

end FermatCatalanBlocks.Column

/- Uses the unitriangular group and box words of OpenAI, openai/math 2c4c41bc, Apache 2.0. -/

namespace FermatCatalanBlocks.Column

open OAI.LinearAlgebra OAI.ABC
open OAI.ABC.Decoder hiding central
open OAI.ABC.Transport.BoxAux
open scoped Pointwise

section

variable {s:ℕ} {R:Type} [CommRing R]

def index (i:Fin s) := i.rev

private def augment (u:Fin s → R) (j:Fin (s+1)) :=
  Fin.cons (α := fun _ => R) 1 u j.rev

private lemma augment_cast (u:Fin s → R) (i:Fin s) :
    augment u i.castSucc = u (index i) := by
  rw [augment,Fin.rev_castSucc,Fin.cons_succ,index]

private lemma augment_last (u:Fin s → R) : augment u (Fin.last s) = 1 := by
  rw [augment,Fin.rev_last,Fin.cons_zero]

private lemma augment_succ (u:Fin s → R) (i:Fin s) :
    augment u i.succ = prior (index i) u := by
  rw [augment,Fin.rev_succ,prior]
  unfold index
  split
  next h => rw [show i.rev.castSucc = 0 from Fin.ext h,Fin.cons_zero]
  next h =>
    let j:Fin s := ⟨i.rev.val - 1,by omega⟩
    have he:i.rev.castSucc = j.succ := by
      apply Fin.ext
      change i.rev.val = i.rev.val - 1+1
      omega
    rw [he,Fin.cons_succ]

private lemma augment_injective:Function.Injective (augment (s := s) (R := R)) := by
  intro u v h
  funext i
  simpa only [augment_cast,index,Fin.rev_rev] using congrFun h i.rev.castSucc

private lemma root_act (r:Root s) (x:ℤ) (v:Fin (s+1) → R) (j:Fin (s+1)) :
    (Unitriangular.map (Int.castRingHom R) (r.elem x)).actVec v j =
      v j+if j = r.i then (x:R)*v r.j else 0 := by
  rw [Root.map_elem,Unitriangular.actVec,Matrix.mulVecLin_apply,Root.mat_elem,
    Matrix.transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec]
  simp [Function.update_apply]

private lemma simple_act (i:Fin s) (x:ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) (simple i x)).actVec (augment u) =
      augment (act [(index i,x)] 1 u) := by
  funext j
  rw [simple,root_act,Root.simple_i,Root.simple_j,augment_succ]
  induction j using Fin.lastCases with
  | last => simp [augment_last,(Fin.castSucc_lt_last i).ne']
  | cast j =>
    rw [augment_cast,augment_cast]
    by_cases h:j = i
    · subst j
      simp [act,move]
    · have hn:index i ≠ index j := Fin.rev_injective.ne (Ne.symm h)
      simp [act,move,Fin.castSucc_inj,h,hn]

private lemma central_act [NeZero s] (x:ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) (Decoder.central s x)).actVec (augment u) =
      augment (central x u) := by
  funext j
  rw [Decoder.central,root_act,Root.top_i,Root.top_j,augment_last,mul_one]
  induction j using Fin.lastCases with
  | last =>
    have h:Fin.last s ≠ 0 := (Root.top s).lt.ne'
    simp [augment_last,h]
  | cast j =>
    have h:index j = highRow s ↔ j.castSucc = 0 := by
      change j.rev = (0:Fin s).rev ↔ _
      rw [Fin.rev_inj,Fin.castSucc_eq_zero_iff]
    simp only [augment_cast,central,h]
    split <;> simp [add_comm]

private def Represented (g:G s ℤ) : Prop :=
  ∃ w:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),
    (Unitriangular.map (Int.castRingHom K) g).actVec (augment u) = augment (act w 1 u)

private lemma represented_pow {T:Set (G s ℤ)} (hT : ∀ a ∈ T,Represented a)
    {n:ℕ} {g:G s ℤ} (h:g ∈ T^n) : Represented g := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    subst g
    refine ⟨[], ?_⟩
    intro K _ u
    rw [map_one,Unitriangular.actVec_one,act,List.foldr_nil]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨v,hv⟩ := ih ha
    obtain ⟨w,hw⟩ := hT b hb
    refine ⟨v ++ w, ?_⟩
    intro K _ u
    rw [map_mul,Unitriangular.actVec_mul,hw,hv,append]

private lemma represented (g:G s ℤ) : Represented g := by
  refine represented_pow (T := {a | Represented a}) (fun _ h => h) (mem_pow_card_root _ g ?_)
  intro r
  let x := Decoder.entry g r
  have:NeZero s := ⟨(r.step_pos.trans_le r.step_le).ne'⟩
  have h := elem_cost (Nat.succ_pos x.natAbs) s r r.step_le x.natAbs
    ((Nat.le_succ _).trans (Nat.le_self_pow r.step_pos.ne' _))
  have hx:r.elem x ∈ letters s (x.natAbs+1)^(8^s:ℕ) := by
    rw [Int.natCast_natAbs] at h
    rcases le_total 0 x with h0 | h0
    · simpa only [abs_of_nonneg h0] using h
    · simpa only [abs_of_nonpos h0,Root.elem_neg,inv_inv] using inv_letters_pow h
  refine represented_pow ?_ hx
  rintro _ ⟨i,t,_,rfl⟩
  exact ⟨[(index i,t)],fun u => simple_act i t u⟩

def word (g:G s ℤ) : Word s := Classical.choose (represented g)

private lemma word_spec (g:G s ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) g).actVec (augment u) =
      augment (act (word g) 1 u) :=
  Classical.choose_spec (represented g) u

lemma act_word_simple (g:G s ℤ) (i:Fin s) (x:ℤ) (u:Fin s → R) :
    act (word (g*simple i x)) 1 u = act (word g ++ [(index i,x)]) 1 u := by
  apply augment_injective
  rw [← word_spec,map_mul,Unitriangular.actVec_mul,simple_act,word_spec,append]

lemma act_word_central [NeZero s] (g:G s ℤ) (x:ℤ) (u:Fin s → R) :
    act (word (g*Decoder.central s x)) 1 u = act (word g) 1 (central x u) := by
  apply augment_injective
  rw [← word_spec,map_mul,Unitriangular.actVec_mul,central_act,word_spec]

end

end FermatCatalanBlocks.Column

/- Packet decoding adapted from OpenAI, openai/math 2c4c41bc, ABC/Decoder, Apache 2.0. -/

namespace FermatCatalanBlocks.Column.Joint

open MvPolynomial OAI.ABC OAI.ABC.Witt
open OAI.Transcendence.MatrixApprox
open scoped Kronecker Classical
section

variable {p s d n q t:ℕ} [Fact p.Prime] [NeZero s]
  {σ I Alt Row Col Mask:Type}

def packetMatrix (g:Fin n → Word s)
    (T:WP σ s (ZMod p) →ₗ[ZMod p] WP (Fin n) s (ZMod p))
    (G:Matrix Col Row (WP σ s (ZMod p))) :
    Matrix ((Fin n → SmallCore p s d) × Col) ((Fin n → Room p s d) × Row) (ZMod p) :=
  .of fun b v => gather (fun j => scalar (g j) (b.1 j) (v.1 j)) (T (G b.2 v.2))

lemma packetMatrix_mul [Fintype Row] (g:Fin n → Word s)
    (T:WP σ s (ZMod p) →ₗ[ZMod p] WP (Fin n) s (ZMod p))
    (G:Matrix Col Row (WP σ s (ZMod p)))
    (P:Fin n → Matrix (Room p s d) (SmallCore p s d) (ZMod p))
    (S:Matrix Row Col (ZMod p)) (b b':Fin n → SmallCore p s d) (c c':Col) :
    (packetMatrix (d := d) g T G*(piKronecker P ⊗ₖ S)) (b,c) (b',c') =
      packet g b (fun j => (P j).col (b' j))
        (T ((G*S.map (C (σ := σ × Fin s))) c c')) := by
  rw [packet,← gather_sum,Matrix.mul_apply,Fintype.sum_prod_type,LinearMap.sum_apply]
  refine Finset.sum_congr (by ext; simp) fun v _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,Matrix.mul_apply,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.map_apply,mul_comm (G c r),← MvPolynomial.smul_eq_C_mul,map_smul,map_smul,smul_eq_mul]
  simp only [packetMatrix,Matrix.of_apply,Matrix.kronecker_apply,piKronecker_apply,Matrix.col,Matrix.transpose_apply]
  ring

lemma packet_projection (π:Matrix (SmallCore p s d) (Room p s d) (ZMod p))
    (proj : ∀ b v,π b v = if b.val = v then 1 else 0)
    (g:Fin n → Word s) (b b':Fin n → SmallCore p s d)
    (P:Fin n → Matrix (Room p s d) (SmallCore p s d) (ZMod p)) :
    packet g b (fun j => (P j).col (b' j)) 1 =
      ∏ j,(π*P j) (b j) (b' j) := by
  rw [packet,gather_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [LinearMap.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [LinearMap.smul_apply,smul_eq_mul,mul_comm,proj]
  change (extract (b i).val *
    waeval (R := ZMod p) (fun _:Unit => read p s (g i)) 1).coeff v.val*_ = _
  rw [map_one,mul_one]
  simp [extract,coeff_monomial,Subtype.val_inj,Matrix.col]

lemma axis_decode [Fintype σ] [Fintype Row] [DecidableEq Col]
    (A:Fin n → σ → ℤ) (z:I → σ → ℤ) (T:MapAt A p s q)
    (S:I → Alt → Matrix Row Col (ZMod p)) (first:Alt)
    (cert : ∀ target,HasCert (fun i x => (z i x:W p s (ZMod p))) S first target
      ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) (1/(s:ℝ)^3*(t*(p:ℝ)^(s-1))))
    (hs:10^10 ≤ (s:ℝ)) (lo:1/(s:ℝ)^3*n*q ≤ (t:ℝ))
    (hi:(t:ℝ) ≤ 2*(1/(s:ℝ)^3)*n*q) (dim:d = 4*s^2*q*p^(s-1))
    {a:ℝ} (ha:0 ≤ a) (width:a ≤ 2*coreRadius s d)
    (π:Matrix (SmallCore p s d) (Room p s d) (ZMod p))
    (proj : ∀ b v,π b v = if b.val = v then 1 else 0)
    (F:I → Fin n → Mask → Matrix (Room p s d) (SmallCore p s d) (ZMod p))
    (g:Mask → Word s) (h:I → Fin n → Word s)
    (centered : ∀ i j,IsCentral (mixAxes A z i j) (h i j))
    (good : ∀ i j e b,(F i j e).col b ∈ space p d a (g e ++ h i j)) :
    Decoder.HasDecode (1/(s:ℝ)^10) S first π F := by
  subst d
  intro target mask
  obtain ⟨G,dg,old,hit⟩ := cert target
  refine ⟨packetMatrix (g ∘ mask) T.T G,?_⟩
  intro i P J hJ hP
  obtain ⟨hd,room,budget⟩ := scale_bounds hs lo hi hJ width
  have deg (ℓ:Alt) (c c':Col) :
      Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1)))
        ((G*(S i ℓ).map (C (σ := σ × Fin s))) c c') := by
    rw [Matrix.mul_apply]
    apply Deg.sum
    intro r _
    rw [mul_comm (G c r)]
    exact (dg c r).C_mul _
  have compare (b b':Fin n → SmallCore p s (4*s^2*q*p^(s-1)))
      (f u:WP σ s (ZMod p))
      (hf:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) f)
      (hu:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) u)
      (jet:Jet (fun x => (z i x:W p s (ZMod p))) (1/(s:ℝ)^3*(t*(p:ℝ)^(s-1))) f u) :
      packet (g ∘ mask) b (fun j => (P j).col (b' j)) (T.T f) =
      packet (g ∘ mask) b (fun j => (P j).col (b' j)) (T.T u) := by
    rw [← sub_eq_zero,← map_sub,← map_sub]
    refine packet_zero _ _ (centered i) ha room _ _ _ J budget ?_ _ ?_ ?_
    · intro j hj
      rw [hP j hj]
      exact good i j (mask j) (b' j)
    · intro j
      have eq:(partWeight p j:Fin n × Fin s → ℝ) =
          fun x => if x.1 = j then wt p x else 0 := by
        funext x
        simp [partWeight,scaledWt,ite_mul]
      rw [eq]
      refine (T.deg _ j).mono ?_
      have:(s:ℝ) ≤ 2*s := by linarith
      gcongr
    · have he := T.jet (hf.mono hd) (hu.mono hd) jet
      simpa only [mixAxes,Int.cast_sum,Int.cast_mul,Jet,sub_zero,map_sub] using he
  constructor
  · intro ℓ
    have eq:piKronecker P ⊗ₖ (S i first - S i ℓ) =
        (piKronecker P ⊗ₖ S i first) - (piKronecker P ⊗ₖ S i ℓ) := by
      ext ⟨v,r⟩ ⟨b,c⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
    rw [eq,Matrix.mul_sub,sub_eq_zero]
    ext ⟨b,c⟩ ⟨b',c'⟩
    rw [packetMatrix_mul (g ∘ mask) T.T G P (S i first) b b' c c',
      packetMatrix_mul (g ∘ mask) T.T G P (S i ℓ) b b' c c']
    exact compare b b' _ _ (deg first c c') (deg ℓ c c') (old i ℓ c c')
  · intro eq
    subst i
    ext ⟨b,c⟩ ⟨b',c'⟩
    have one:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1)))
        ((1:Matrix Col Col (WP σ s (ZMod p))) c c') := by
      rw [Matrix.one_apply]
      split
      · exact Deg.one (by positivity)
      · exact Deg.zero
    rw [packetMatrix_mul (g ∘ mask) T.T G P (S target first) b b' c c',
      compare b b' _ _ (deg first c c') one (hit c c')]
    by_cases he:c = c' <;>
      simp [he,piKronecker_apply,Matrix.one_apply,T.one,packet_projection π proj]

end

end FermatCatalanBlocks.Column.Joint

/- Dimension and growth bounds for the single column construction. -/

namespace FermatCatalanBlocks.Column

open Filter Real OAI.ABC.Witt
open scoped Classical

private lemma coord_count (s:ℕ) : s*s ≤ s^3 := by
  cases s with
  | zero => simp
  | succ s =>
    rw [← sq]
    exact Nat.pow_le_pow_right (Nat.succ_pos s) (by decide)

lemma room_pop (p s q:ℕ) [Fact p.Prime] :
    Fintype.card (Room p s (4*s^2*q*p^(s-1))) ≤ (4*s^2*q*p^s+1)^(s^3) := by
  let d := 4*s^2*q*p^(s-1)
  have hp:1 ≤ p := (Fact.out:p.Prime).pos
  have hw (i:Coord s) : 1 ≤ degree p i := by
    unfold degree
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by exact_mod_cast hp))
  have bound (v:Room p s d) (i:Coord s) : v.val i ≤ d := by
    refine (Finsupp.le_degree i v.val).trans ?_
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← weight_one]
    exact (weight_mono (w := 1) hw v.val).trans v.property
  let code (v:Room p s d) (i:Coord s) : Fin (d+1) :=
    ⟨v.val i,Nat.lt_succ_of_le (bound v i)⟩
  have inj:Function.Injective code := by
    intro u v h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  have card:Fintype.card (Room p s d) ≤ (d+1)^(s*s) := by
    simpa only [Coord,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective code inj
  have hd:d ≤ 4*s^2*q*p^s :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.sub_le _ _))
  exact card.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (coord_count s)))

lemma room_size (s q:ℕ) :
    ∃ e:ℕ, ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Fintype.card (Room p s (4*s^2*q*p^(s-1))) ≤ p^e := by
  refine ⟨(s+1)*s^3, ?_⟩
  filter_upwards [eventually_ge_atTop (4*s^2*q+1)] with p hp
  intro inst
  refine (room_pop p s q).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p s]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left (one_le_pow₀ inst.out.pos) _

lemma window_dim (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ))
    {a:ℝ} (ha:coreRadius s d ≤ a) :
    (Fintype.card (Room p s d) : ℝ) ≤
      (8*(s:ℝ)^2/(1/(s:ℝ)^7))^(s^3)*Fintype.card (Window p s d a) := by
  have sp:0 < (s:ℝ) := by linarith
  have sn:0 < s := by exact_mod_cast sp
  have v := volume p s d (8*s^9) (by positivity) (r := coreRadius s d)
    (by unfold coreRadius; push_cast; rw [mul_div_cancel₀ _ (by positivity)])
  have bound:Fintype.card (Room p s d) ≤
      (8*s^9)^(s^3)*Fintype.card (Window p s d a) :=
    v.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (coord_count s))
      (Fintype.card_le_of_embedding (embed ha)))
  rw [show 8*(s:ℝ)^2/(1/(s:ℝ)^7) = 8*(s:ℝ)^9 by rw [one_div,div_inv_eq_mul]; ring]
  exact_mod_cast bound

lemma core_aspect (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) :
    log (Fintype.card (Room p s d)) ≤
      (s:ℝ)^5+log (Fintype.card (Core p s d (coreRadius s d))) := by
  have hr:0 ≤ coreRadius s d := by unfold coreRadius; positivity
  have room:0 < (Fintype.card (Room p s d) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0,by simp⟩⟩)
  have core:0 < (Fintype.card (Core p s d (coreRadius s d)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨⟨0,by simp⟩,by simpa using hr⟩⟩)
  have bound := log_le_log room (small_ratio p s d hs)
  rw [log_mul (exp_pos _).ne' core.ne',log_exp] at bound
  exact bound.trans (add_le_add (pow_le_pow_right₀ (by linarith) (by decide)) le_rfl)

end FermatCatalanBlocks.Column

/- Adapted from OpenAI, openai/math 2c4c41bc, the price argument for ABC, Apache 2.0. -/

instance inst_OAI_NumberTheory_ABC_Seed_axisFin:type_of% @OAI.ABC.Seed.axisFin := @OAI.ABC.Seed.axisFin
instance inst_OAI_NumberTheory_ABC_Seed_axisDec:type_of% @OAI.ABC.Seed.axisDec := @OAI.ABC.Seed.axisDec
instance inst_OAI_NumberTheory_ABC_Seed_axisNe:type_of% @OAI.ABC.Seed.axisNe := @OAI.ABC.Seed.axisNe

namespace OAI.ABC.Assembly
variable {σ:Scale}

structure Plan (seed:Seed σ) where
  A:Fin σ.n → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments:Polar.Moments A
  start:ℝ
  hub:ℝ
  far:Fin σ.N → ℝ
  start_eq:start = 100*σ.S^196
  hub_grid : ∃ t:ℕ,hub = (1+1/(8*(seed.s:ℝ)))^t*start
  hub_lo:σ.S^214 ≤ hub
  hub_hi:hub ≤ 2*σ.S^214
  far_grid (i) : ∃ t:ℕ,far i = (1+1/(8*(seed.s:ℝ)))^t*hub
  far_lo (i) : 10*(seed.H i/seed.k) ≤ far i
  far_hi (i) : far i ≤ 20*(seed.H i/seed.k)

def Plan.y {seed:Seed σ} (r:Plan seed) (i:Fin σ.N) (j:Fin σ.n) : ℤ :=
  ∑ x,r.A j x*seed.z i x

structure Fits (σ:Scale) (T q:ℕ) : Prop where
  two_le_q:2 ≤ q
  q_le:q ≤ T^2
  lo:σ.gamma*σ.n*q ≤ T
  hi:(T:ℝ) ≤ 2*σ.gamma*σ.n*q

end OAI.ABC.Assembly

namespace OAI.ABC
open Real Filter
variable {σ:Scale}

namespace Seed
variable (seed:Seed σ)

lemma two_le_s:2 ≤ seed.s := le_trans (by norm_num) seed.s_lo

lemma s_pos:0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s

instance:NeZero seed.s := ⟨seed.s_pos.ne'⟩

lemma pow_le_k:σ.S^225 ≤ seed.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans seed.k_lo)

lemma one_le_k:1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k

lemma k_pos:0 < seed.k := zero_lt_one.trans_le seed.one_le_k

lemma k_le_div (i) : seed.k ≤ seed.H i/seed.k := by
  rw [le_div_iff₀ seed.k_pos, ← pow_two]
  exact seed.H_ge_sq i

lemma one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)

lemma H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)

end Seed

namespace Assembly

lemma exists_grid_scale {u x s:ℝ} (hs:1 ≤ s) (hu:0 < u) (hx:u ≤ x) :
    ∃ v,(∃ t:ℕ,v = (1+1/(8*s))^t*u) ∧ x ≤ v ∧ v ≤ 2*x := by
  let r := 1+1/(8*s)
  have hs':0 < 8*s := by positivity
  have hr:1 < r := lt_add_of_pos_right _ (by positivity)
  have hr':r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t,h,h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_,⟨t+1,rfl⟩,((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r^_*_ ≤ _
  rw [pow_succ',mul_assoc]
  have hr0:0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

lemma plan_exists (signs:Polar.SignsStatement) (seed:Seed σ) : Nonempty (Plan seed) := by
  obtain ⟨A,hs,hm⟩ :=
    signs seed.Q seed.two_le_Q seed.power_two seed.Axis σ.n seed.card_le_Q seed.n_mult
  have hs':(1:ℝ) ≤ seed.s := by exact_mod_cast seed.s_pos
  have S := σ.S_pos
  obtain ⟨hub,grid_hub,lo,hi⟩ := exists_grid_scale (u := 100*σ.S^196) (x := σ.S^214)
    hs' (by positivity) (σ.mul_power_le (by norm_num) (by decide))
  have lower (i) : hub ≤ 10*(seed.H i/seed.k) := by
    calc
      _ ≤ 2*σ.S^214 := hi
      _ ≤ 10*(seed.H i/seed.k) := by
        gcongr
        · norm_num
        · exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide:214 ≤ 225)).trans
            (seed.pow_le_k.trans (seed.k_le_div i))
  choose far grid_far lo' hi' using
    fun i => exists_grid_scale hs' (lt_of_lt_of_le (by positivity) lo) (lower i)
  refine ⟨⟨A,hs,hm,_,hub,far,rfl,grid_hub,lo,hi,grid_far,lo',fun i => ?_⟩⟩
  calc
    _ ≤ _ := hi' i
    _ = _ := by ring

private lemma rounded (c:ℝ) (hc:0 < c) (L:ℕ) :
    ∀ᶠ T:ℕ in atTop,
      ∃ q:ℕ,L ≤ q ∧ q ≤ T^2 ∧ c*q ≤ T ∧ (T:ℝ) ≤ 2*c*q := by
  have hu:Tendsto (fun T:ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv:Tendsto (fun T:ℕ => (T:ℝ)/(2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L:ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1/c))] with T hL h1 hc'
  set x := (T:ℝ)/(2*c)
  have h:(⌈x⌉₊ : ℝ) ≤ (T:ℝ)/c := by
    calc
      _ ≤ x+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x+x := by gcongr
      _ = _ := by dsimp [x]; field_simp; ring
  refine ⟨⌈x⌉₊, ?_, ?_,by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh:(T:ℝ)/c ≤ T^2 := by
      rw [div_eq_mul_one_div,pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)

lemma eventually_fit (σ:Scale) {p:ℕ → Prop} (h : ∀ᶠ q in atTop,p q) :
    ∀ᶠ T in atTop, ∃ q,Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma*σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q,⟨(hL q hq).1,hle,hlo,hhi⟩,(hL q hq).2⟩

end Assembly

end OAI.ABC

namespace OAI.ABC
open Real
variable {σ:Scale}

namespace Scale

lemma a_le (σ:Scale) : σ.a ≤ 1/4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

lemma inv_a (σ:Scale) : 1/σ.a = σ.S^7 := by
  simp [a]

end Scale

namespace Assembly.Plan
variable {seed:Seed σ} (r:Plan seed)

lemma start_le_hub:r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo

lemma start_pos:0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)

lemma hub_pos:0 < r.hub := r.start_pos.trans_le r.start_le_hub

lemma hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t,h⟩ := r.far_grid i
  rw [h]
  apply le_mul_of_one_le_left r.hub_pos.le
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)

lemma threshold:(σ.S^7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide:7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))

lemma threshold':(seed.s:ℝ)^4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))

lemma budget_start:4*(seed.s:ℝ)^3*r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4*σ.S^3*(100*σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400*σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)

lemma budget_hub:4*(seed.s:ℝ)^3*r.hub ≤ σ.cmask*σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4*σ.S^3*(2*σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8*σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20*σ.S^200 := by ring

lemma y_small (i j) : |(r.y i j:ℝ)| ≤ exp (r.far i/2) := by
  have cardinal:(Fintype.card seed.Axis:ℝ) ≤ exp (seed.H i/seed.k) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos),le_div_iff₀ seed.k_pos,mul_comm]
    exact seed.H_ge_log i
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(r.A j x:ℝ)*seed.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x:seed.Axis,exp (2*seed.H i/seed.k) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs,r.signs,Int.cast_one,one_mul]
      exact seed.small i x
    _ = (Fintype.card seed.Axis:ℝ)*exp (2*seed.H i/seed.k) := by simp
    _ ≤ exp (seed.H i/seed.k)*exp (2*seed.H i/seed.k) :=
      mul_le_mul_of_nonneg_right cardinal (exp_pos _).le
    _ ≤ exp (r.far i/2) := by
      rw [← exp_add,exp_le_exp,mul_div_assoc]
      linarith [r.far_lo i,r.far_pos i]

lemma leak_start :
    exp (-r.start/(64*seed.s)) ≤ exp (-σ.lam*σ.B - (seed.s:ℝ)^3) := by
  have hs:0 < (seed.s:ℝ) := Nat.cast_pos.mpr seed.s_pos
  rw [exp_le_exp,le_sub_iff_add_le,r.start_eq,neg_div,neg_mul]
  have hS := σ.S_pos
  have h:σ.lam*σ.B = σ.S^195 := by unfold Scale.lam Scale.B; field_simp
  rw [h]
  refine le_trans ?_ (FermatCatalanBlocks.Column.allowance σ.hS).1
  rw [neg_mul,neg_div]
  gcongr <;> exact seed.s_hi

lemma leak_after (i) :
    exp (-r.hub/(64*seed.s))+exp (-r.far i/(16*seed.s)) +
      exp (-r.hub/(64*seed.s)) ≤ exp (-σ.kappa*σ.B - (seed.s:ℝ)^3) := by
  have hs:0 < (seed.s:ℝ) := Nat.cast_pos.mpr seed.s_pos
  have hhub := r.hub_pos
  have hfar := r.far_pos i
  calc
    _ ≤ 3*exp (-r.hub/(64*seed.s)) := by
      have h:exp (-r.far i/(16*seed.s)) ≤ exp (-r.hub/(64*seed.s)) := by
        rw [neg_div,neg_div,exp_le_exp,neg_le_neg_iff]
        gcongr
        · exact r.hub_le_far i
        · norm_num
      linarith
    _ ≤ exp 2*exp (-r.hub/(64*seed.s)) := by
      gcongr
      exact le_trans (by norm_num) (add_one_le_exp 2)
    _ ≤ exp (-σ.kappa*σ.B - (seed.s:ℝ)^3) := by
      rw [← exp_add,exp_le_exp,le_sub_iff_add_le,neg_div,neg_mul,← sub_eq_add_neg]
      have h:σ.kappa*σ.B = σ.S^211 := by unfold Scale.kappa Scale.B; rw [← pow_add]
      rw [h]
      refine le_trans ?_ (FermatCatalanBlocks.Column.allowance σ.hS).2
      gcongr <;> first | exact seed.s_hi | exact r.hub_lo

private lemma travel_price :
    60*exp r.hub/seed.k ≤ σ.zeta*σ.gamma/4 := by
  have hS := σ.S_pos
  have h:(240*σ.S^4)*exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S^214)*exp (2*σ.S^214) := by
        gcongr
        · calc
            _ ≤ σ.S^214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3*σ.S^214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S^225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta*σ.gamma/4*((240*σ.S^4)*exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp; ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr

lemma height {T q:ℕ} (f:Fits σ T q) (i) :
    let a := (q:ℝ)*r.hub*exp r.start
    let b := (q:ℝ)*r.far i*exp r.hub
    (b+0+b)+a ≤ σ.zeta*(T*seed.H i)/(4*σ.n) := by
  intro a b
  have hq:0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn:0 < (σ.n:ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3*b := by
      have h:a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3*(q*(20*(seed.H i/seed.k))*exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60*exp r.hub/seed.k*(q*seed.H i) := by ring
    _ ≤ σ.zeta*σ.gamma/4*(q*seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta*((σ.gamma*σ.n*q)*seed.H i)/(4*σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo

end Assembly.Plan

end OAI.ABC

namespace OAI.ABC.Assembly
open Decoder Transport Real
variable {σ:Scale} {seed:Seed σ}

structure Network (r:Plan seed) (q:ℕ) (P:PacketSys (G seed.s ℤ)) where
  D:Type
  [fin:Fintype D]
  [dec:DecidableEq D]
  [nonempty:Nonempty D]
  minus:D → Box seed.s r.start
  plus:D → Box seed.s r.hub
  minus_even:EvenFibers minus
  plus_even:EvenFibers plus
  via:Matrix D D ℤ
  leg:Fin σ.N → Fin σ.n → Matrix D D ℤ
  via_good:Good P (fun x => (minus x).val) (fun x => (plus x).val) via
    (q*r.hub*exp r.start) (exp (-σ.lam*σ.B - (seed.s:ℝ)^3))
  leg_good : ∀ i j,
    let c := q*r.far i*exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val*central seed.s (r.y i j))
      (leg i j) (c+0+c) (exp (-σ.kappa*σ.B - (seed.s:ℝ)^3))
instance inst_Network_fin:type_of% @Network.fin := @Network.fin
instance inst_Network_dec:type_of% @Network.dec := @Network.dec
instance inst_Network_nonempty:type_of% @Network.nonempty := @Network.nonempty
open Filter

def NetworksExist:Prop :=
  ∀ {σ:Scale} {seed:Seed σ} (r:Plan seed),
    ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n:Network r q P,Fintype.card n.D ≤ q^e

end OAI.ABC.Assembly

namespace OAI.ABC.Assembly
open Decoder Transport Real Filter
variable {σ:Scale} {seed:Seed σ}

private abbrev Between (P:PacketSys (G seed.s ℤ)) (q:ℕ) (L L':ℝ) (D:ℕ) : Prop :=
  Shuttle P (fun g:Box seed.s L => g.val) (fun g:Box seed.s L' => g.val)
    (q*L'*exp L) (exp (-L/(64*seed.s))) D

private lemma simultaneous (expansion:Expansion.Spec)
    {ι:Type} [Fintype ι] (L L':ι → ℝ) (lo : ∀ i,(σ.S^7)^8 ≤ L i)
    (grid : ∀ i, ∃ t:ℕ,L' i = (1+1/(8*seed.s))^t*L i) :
    ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ D ≤ q^e, ∀ i,Between P q (L i) (L' i) D := by
  have hs:(seed.s:ℝ) ≤ σ.S^7 :=
    seed.s_hi.trans (le_self_pow₀ σ.S_gt_one.le (by decide))
  choose t ht using grid
  choose e he using fun i => expansion seed.s_lo σ.a_pos σ.a_le
    hs σ.inv_a.le (lo i) (t i) (ht i)
  refine ⟨∑ i,e i, ?_⟩
  filter_upwards [eventually_all.mpr he] with q hq P hp
  choose d le sh using fun i => hq i P hp
  refine ⟨∏ i,d i, ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => le i
  · intro i
    exact (sh i).enlarge (Finset.prod_pos fun j _ => (sh j).pos)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

section
variable (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ}
private lemma legShuttle (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ} (i:Fin σ.N) (j:Fin σ.n)
    (outward:Between P q r.hub (r.far i) D) :
    let c := q*r.far i*exp r.hub
    Shuttle P (fun g:Box seed.s r.hub => g.val)
      (fun g:Box seed.s r.hub => g.val*central seed.s (r.y i j))
      (c+0+c) (exp (-σ.kappa*σ.B - (seed.s:ℝ)^3)) D := by
  have hs:1000 ≤ seed.s := le_trans (by decide) seed.s_lo
  have hf := (r.threshold'.trans r.start_le_hub).trans (r.hub_le_far i)
  have hm := box.match_central hs hf (r.y i j) (r.y_small i j)
  have there := (Shuttle.of_match P hm).enlarge outward.pos outward.right
  have back := outward.symm.leftTranslate (central seed.s (r.y i j))
  intro c
  simp_rw [← central_comm]
  exact ((outward.trans_same there).trans_same back).mono le_rfl (r.leak_after i)

private lemma realize (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ} (first:Between P q r.start r.hub D)
    (far : ∀ i,Between P q r.hub (r.far i) D) :
    ∃ n:Network r q P,Fintype.card n.D = D := by
  have:NeZero D := ⟨first.pos.ne'⟩
  have hd:D ∣ Fintype.card (Fin D) := by simp
  obtain ⟨minus,hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd)
  obtain ⟨plus,hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd)
  obtain ⟨via,hv⟩ := ((first.mono le_rfl r.leak_start).ride hd hm hp).forward
  choose leg hl using fun i j =>
    ((legShuttle box r i j (far i)).ride hd hp hp).forward
  exact ⟨{
      D := Fin D
      minus := minus
      plus := plus
      minus_even := hm
      plus_even := hp
      via := via
      leg := leg
      via_good := hv
      leg_good := hl },Fintype.card_fin D⟩

end

lemma networksExist (box:BoxTheorems) (expansion:Expansion.Spec) :
    NetworksExist := by
  intro σ seed r
  let L (i:Option (Fin σ.N)) := i.elim r.start fun _ => r.hub
  let L' (i:Option (Fin σ.N)) := i.elim r.hub r.far
  obtain ⟨e,he⟩ := simultaneous (seed := seed) expansion L L'
    (by
      rintro (_ | i)
      · exact r.threshold
      · exact r.threshold.trans r.start_le_hub)
    (by
      rintro (_ | i)
      · exact r.hub_grid
      · exact r.far_grid i)
  refine ⟨e, ?_⟩
  filter_upwards [he] with q hq P hp
  obtain ⟨D,le,sh⟩ := hq P hp
  obtain ⟨n,hn⟩ := realize box r (sh none) (fun i => sh (some i))
  exact ⟨n,hn.le.trans le⟩

end OAI.ABC.Assembly

/- Specialization to equal scales and powered probes. Adapted from OpenAI, openai/math 2c4c41bc, ABC/Rational/Transfer and ABC/Assembly, Apache 2.0. -/

namespace OAI.ABC
open NumberField Filter

def Seed.Certified {σ:Scale} (seed:Seed σ) {K:Type} [Field K] [NumberField K]
    (T:ℕ) (d:ProbeData K σ) {p:ℕ} [Fact p.Prime]
    (red:𝓞 K →+* ZMod p) : Prop :=
  ∀ target:Fin σ.N,
    HasCert
      (fun i x => (seed.z i x:Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar*T*(p:ℝ)^(seed.s - 1))
      (σ.rho*T*(p:ℝ)^(seed.s - 1))

def Seed.GivesProbes {σ:Scale} (seed:Seed σ) (K:Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth:ℕ, ∃ᶠ T:ℕ in atTop,
    ∃ d:ProbeData K σ,
      (∀ i,d.h i = T*seed.H i) ∧
      Fintype.card d.Row ≤ T^growth ∧
      Fintype.card d.Col ≤ T^growth ∧
      ∃ᶠ p:ℕ in atTop,
        ∃ (_:Fact p.Prime) (red:𝓞 K →+* ZMod p),
          seed.Certified T d red

def EqualFinite:Prop :=
  ∀ (σ:Scale) (seed:Seed σ),(seed.s:ℝ) = σ.S → ¬ seed.GivesProbes ℚ

end OAI.ABC

namespace OAI.ABC.Rational
variable {Row Col:Type*}

def Saving (s:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i:ℝ)) - s))

def GoodProbe (saving height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0)

end OAI.ABC.Rational

namespace OAI.ABC.Rational
open Filter OAI.ABC.Witt

def EqualInteger:Prop :=
  ∀ (σ:Scale) (seed:Seed σ),(seed.s:ℝ) = σ.S → ¬ ∃ growth:ℕ,
    ∃ᶠ T:ℕ in atTop,
      ∃ (Row Col:Type) (_:Fintype Row) (_:Fintype Col)
        (_:DecidableEq Col) (_:Nonempty Row) (_:Nonempty Col)
        (M:Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T^growth ∧
        Fintype.card Col ≤ T^growth ∧
        Real.log (Fintype.card Row) ≤ σ.n+Real.log (Fintype.card Col) ∧
        (∀ i,GoodProbe (σ.zeta*(T*seed.H i)) (T*seed.H i) (M i)) ∧
        ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x:W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar*(T*(p:ℝ)^(seed.s - 1)))
            (σ.rho*(T*(p:ℝ)^(seed.s - 1)))

end OAI.ABC.Rational

namespace OAI.ABC.Rational
open Real NumberField OAI.Transcendence.Arith
open OAI.Transcendence.Arith.Gauge
variable {K:Type} [Field K] [NumberField K]

private lemma choose_divisor {d:Fin 3 → ℕ}
    (hc:Pairwise fun i j => (d i).Coprime (d j)) (v:FinPlace K) :
    ∃ i, ∀ j ≠ i,v.abv (d j) = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i,v.resPrime.val ∣ d i
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩
  refine ⟨i,fun j hji => ?_⟩
  have hn:(d j:𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn

private lemma inf_abv_int (v:InfinitePlace K) (n:ℤ) :
    (Place.inf v).abv n = |(n:ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)

private lemma fin_abv_le_one (v:FinPlace K) (n:ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n:𝓞 K)

section
variable {Row Col:Type} {M:Fin 3 → Matrix Row Col ℤ} {s h:ℝ}

lemma Saving.place (hs:Saving s M) :
    ∃ f:Place K → ℝ,HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c,v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -,hc,hdiv,hbound⟩ := hs
  have hm:HasMean (fun v:Place K => ∑ i,log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v:Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i,log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0,fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he,arch_eq (v := Place.inf w) rfl,inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i,hi⟩ := choose_divisor hc w
    refine ⟨i,fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin,arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w),sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k,hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk,Int.cast_mul,Int.cast_natCast,map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji,log_one]

lemma place_upper {b:ℝ} {n:ℤ} (h : |(n:ℝ)| ≤ exp b) (v:Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int,arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w),exp_zero]
    exact fin_abv_le_one w _

private lemma GoodProbe.upper (hs:GoodProbe s h M) (v:Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3*h)) :=
  place_upper (hs.1 i r c) v

end

private noncomputable def mkData (K:Type) [Field K] [NumberField K]
    {σ:Scale} (seed:Seed σ) {T:ℕ} (hT:0 < T)
    {Row Col:Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M:Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect:log (Fintype.card Row) ≤ σ.n+log (Fintype.card Col))
    (hM : ∀ i,GoodProbe (σ.zeta*(T*seed.H i)) (T*seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1,by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T*seed.H i
  h_pos i :=
    have hk:0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply,map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f,hf,h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f,hf.light, ?_, ?_⟩
    · rw [hf.eq,neg_mul]
    · simpa only [Matrix.map_apply,map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply,Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c',Int.cast_zero]
  aspect := aspect
open Filter

lemma integer_of_equal_scale :
    EqualFinite → EqualInteger := by
  rintro h σ seed eq ⟨growth,hT⟩
  apply h σ seed eq
  refine ⟨growth,(hT.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro T ⟨⟨Row,Col,_,_,_,_,_,M,hr,hc,ha,hM,hp⟩,hTpos⟩
  let d := mkData ℚ seed hTpos M ha hM
  refine ⟨d,fun _ => rfl,hr,hc,hp.mono ?_⟩
  rintro p ⟨hp,hcert⟩
  let red:𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp,red,fun target => ?_⟩
  have hprobe:(fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [hprobe,mul_assoc,mul_assoc]
  exact hcert target

end OAI.ABC.Rational


namespace OAI.ABC.Assembly
open Decoder Transport Cost Filter Real
open OAI.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

namespace Network
variable {σ:Scale} {seed:Seed σ} {r:Plan seed} {q:ℕ}
    {P:PacketSys (G seed.s ℤ)} (net:Network r q P)

def R (i:Fin σ.N) (j:Fin σ.n) : Matrix net.D net.D ℤ :=
  net.leg i j*net.via

lemma det_ne (i j) : (net.R i j).det ≠ 0 := by
  rw [R,Matrix.det_mul]
  exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne

lemma small {T:ℕ} (f:Fits σ T q) (i j y x) :
    |(net.R i j y x:ℝ)| ≤ exp (σ.zeta*(T*seed.H i)/(4*σ.n)) :=
  (((net.leg_good i j).row.mul net.via_good.row).mono (r.height f i)).entry_le y x

end Network

end OAI.ABC.Assembly

namespace OAI.ABC.Assembly
open Filter Real NumberField Decoder Transport
variable {σ:Scale} {K:Type} [Field K] [NumberField K]

section Height
open Asymptotics

private lemma eventual_bound (h₀:ℝ) (u v:ℕ) :
    ∀ᶠ T:ℕ in atTop,
      |h₀| * (1+u*log T+u*log T+v*log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u:ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v:ℝ)
  have c := isLittleO_const_id_atTop (1:ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)

private lemma log_bound {m T e:ℕ} (hm:0 < m) (h:m ≤ T^e) :
    log m ≤ e*log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

lemma tall (h₀:ℝ) (u v:ℕ) :
    ∀ᶠ T:ℕ in atTop, ∀ d:Cost.Data K σ,
      Fintype.card d.Row ≤ T^u → Fintype.card d.Col ≤ T^u →
      Fintype.card d.D ≤ T^v → (∀ i,T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀:0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀:0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀:0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD

end Height
variable {seed:Seed σ} {r:Plan seed} {T q:ℕ} {P:PacketSys (G seed.s ℤ)}

section
open Classical in
def data (box:BoxTheorems) (net:Network r q P)
    (f:Fits σ T q) (d:ProbeData K σ) (hd : ∀ i,d.h i = T*seed.H i) :
    Cost.Data K σ where
  toLooseProbeData := d.toLooseProbeData
  D := net.D
  Minus := Box seed.s r.start
  Plus := Box seed.s r.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := (box.log_card (by have := seed.s_lo; omega) r.threshold').trans r.budget_start
  size_plus := (box.log_card (by have := seed.s_lo; omega)
    (r.threshold'.trans r.start_le_hub)).trans r.budget_hub
  R := net.R
  det_ne := net.det_ne
  small i j y x := by
    rw [hd]
    exact net.small f i j y x

end
end OAI.ABC.Assembly

/- Transport with a wide window and a fixed core. Adapted from OpenAI's ABC/Assembly, Apache 2.0. -/

namespace FermatCatalanBlocks.Column

open OAI.ABC OAI.ABC.Decoder OAI.ABC.Assembly
open Filter Real Joint
open scoped Classical
section

variable {s p q:ℕ} [Fact p.Prime]

abbrev ambient (p s q:ℕ) := 4*s^2*q*p^(s-1)

structure Cut (p s q:ℕ) [Fact p.Prime] where
  a:ℝ
  lo:coreRadius s (ambient p s q) ≤ a
  hi:a ≤ 2*coreRadius s (ambient p s q)
  growth:Grows p s (ambient p s q) a

lemma Cut.pos (c:Cut p s q) : 0 ≤ c.a :=
  le_trans (by unfold coreRadius; positivity) c.lo

def cuts (s q:ℕ) (hs:10^10 ≤ (s:ℝ)) (hq:0 < q)
    (p:ℕ) [hp:Fact p.Prime] : Cut p s q := by
  have pos:0 < s := by exact_mod_cast (show 0 < (s:ℝ) by linarith)
  have pp := hp.out.pos
  exact Classical.choice (show Nonempty (Cut p s q) from by
    obtain ⟨a,lo,hi,h⟩ := grow p s (ambient p s q) hs (by unfold ambient; positivity)
    exact ⟨⟨a,lo,hi,h⟩⟩)

section
variable [NeZero s]

def packets (c : ∀ (p:ℕ) [Fact p.Prime],Cut p s q) : PacketSys (G s ℤ) :=
  fun p _ => wide p (ambient p s q) word (c p).a (c p).pos

lemma packets_strong (c : ∀ (p:ℕ) [Fact p.Prime],Cut p s q)
    (hs:10^10 ≤ (s:ℝ)) (hq:0 < q) :
    (packets c).Strong (1/(s:ℝ)^7) q := by
  intro p hp
  apply wide_strong word _ hq rfl _ _ (c p).growth (window_dim p s _ hs (c p).lo) (room_pop p s q)
  intro g i x
  unfold point
  rw [act_word_simple,index]

abbrev Narrow (p s q:ℕ) := SmallCore p s (ambient p s q)

def narrow (c:Cut p s q) (g:G s ℤ) :
    Matrix (Room p s (ambient p s q)) (Narrow p s q) (ZMod p) :=
  (frame p (ambient p s q) c.a (word g)).submatrix id (embed c.lo)

def projection (p s q:ℕ) [Fact p.Prime] :
    Matrix (Narrow p s q) (Room p s (ambient p s q)) (ZMod p) :=
  Matrix.of fun b v => if b.val = v then 1 else 0

end
lemma narrow_left (c:Cut p s q) (g:G s ℤ) :
    projection p s q*narrow c g = 1 := by
  have hp:projection p s q = select (p := p) ((embed (p := p) c.lo).trans (inc p s _ c.a)) := by
    ext b v
    simp [projection,select,inc,embed,Matrix.one_apply]
    rfl
  rw [hp]
  exact project_frame _ _

section
variable [NeZero s]
lemma narrow_mem (c:Cut p s q) (g:G s ℤ) (x:ℤ)
    (h:Word s) (hc:IsCentral x h) (b:Narrow p s q) :
    (narrow c (g*Decoder.central s x)).col b ∈
      space p (ambient p s q) c.a (word g ++ h) := by
  have same:point p (word g ++ h) = point p (word (g*Decoder.central s x)) := by
    rw [point,point,append,hc,act_word_central]
  have eq:space p (ambient p s q) c.a (word g ++ h) =
      space p (ambient p s q) c.a (word (g*Decoder.central s x)) := by
    simp only [space,cell,same]
  rw [eq]
  exact included _ (embed c.lo b) le_rfl

open OAI.ABC.Transport

variable {σ:Scale} {seed:Seed σ} {r:Plan seed}
  {c : ∀ (p:ℕ) [Fact p.Prime],Cut p seed.s q}
  (net:Network r q (packets c))

lemma narrow_split (hs:10^10 ≤ (seed.s:ℝ)) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Cost.HasSplit σ.lam σ.kappa σ.B (fun i j => discrepancy
        (fun x => narrow (c p) (net.minus x).val)
        (fun x => narrow (c p) ((net.plus x).val*Decoder.central seed.s (r.y i j)))
        (red p (net.R i j))) := by
  filter_upwards [net.via_good.eventually_leaks,eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro hp
  let u := -σ.lam*σ.B - (seed.s:ℝ)^3
  let v := -σ.kappa*σ.B - (seed.s:ℝ)^3
  let f := frame (s := seed.s) p (ambient p seed.s q) (c p).a
  let A (t:net.D) := f (word (net.minus t).val)
  let B (t:net.D) := f (word (net.plus t).val)
  let C (i:Fin σ.N) (j:Fin σ.n) (t:net.D) :=
    f (word ((net.plus t).val*Decoder.central seed.s (r.y i j)))
  have split := Hermite.split_core (a := u) (b := v) hs (c p).lo
    (fun _:Fin σ.n => A) (fun _ => B) C (fun _ => net.via) net.leg
    (fun _ => by rw [Fintype.card_prod,Nat.cast_mul (Fintype.card net.D),← mul_assoc]; exact @hv hp)
    (fun i j => by rw [Fintype.card_prod,Nat.cast_mul (Fintype.card net.D),← mul_assoc]; exact @hl i j hp)
  unfold u v at split
  rw [sub_add_cancel,sub_add_cancel] at split
  exact split

open NumberField

lemma decode_wide {T:ℕ} (eq:(seed.s:ℝ) = σ.S) (fits:Assembly.Fits σ T q)
    (d:ProbeData ℚ σ) (hd : ∀ i,d.h i = T*seed.H i)
    (certs : ∃ᶠ p:ℕ in atTop, ∃ (_:Fact p.Prime) (red:𝓞 ℚ →+* ZMod p),
      seed.Certified T d red) :
    (Assembly.data boxTheorems net fits d hd).Decodable := by
  have hs:10^10 ≤ (seed.s:ℝ) := eq.symm ▸ σ.hS
  obtain ⟨e,sz⟩ := room_size seed.s q
  have pol := Polar.polar r.moments seed.s_pos fits.two_le_q
  refine ⟨e,(certs.and_eventually (sz.and (pol.and (narrow_split net hs)))).mono ?_⟩
  rintro p ⟨⟨inst,red,cert⟩,size,polar,split⟩
  have pm:Nonempty (MapAt r.A p seed.s q) := by
    simpa only [MapAt,Fintype.card_fin] using! @polar inst
  obtain ⟨P⟩ := pm
  let l := ambient p seed.s q
  have ne:Nonempty (Room p seed.s l) := ⟨⟨0,by simp⟩⟩
  have nr:0 ≤ coreRadius seed.s l := by unfold coreRadius; positivity
  have me:Nonempty (Narrow p seed.s q) := ⟨⟨⟨0,by simp; positivity⟩,by simpa using nr⟩⟩
  let plus := fun i j (m:Box seed.s r.hub) =>
    narrow (c p) (m.val*Decoder.central seed.s (r.y i j))
  have lo:1/(seed.s:ℝ)^3*σ.n*q ≤ (T:ℝ) := by rw [eq]; exact fits.lo
  have hi:(T:ℝ) ≤ 2*(1/(seed.s:ℝ)^3)*σ.n*q := by rw [eq]; exact fits.hi
  choose h hc using fun i j => center_word (s := seed.s) (r.y i j)
  have dec:Decoder.HasDecode σ.beta (fun i u => (d.probe i u).map red) d.first
      (projection p seed.s q) plus := by
    rw [Scale.beta,← eq]
    refine axis_decode r.A seed.z P _ _ ?_ hs lo hi rfl (c p).pos (c p).hi _
      (fun _ _ => rfl) plus (fun m => word m.val) h hc ?_
    · intro target
      simpa only [Scale.Cstar,Scale.rho,← eq,mul_assoc] using cert target
    · intro i j e b
      exact narrow_mem (c p) e.val (r.y i j) (h i j) (hc i j) b
  let witness:(Assembly.data boxTheorems net fits d hd).Residue p := {
    red := red
    V := Room p seed.s l
    B := Narrow p seed.s q
    inhV := ne
    inhB := me
    aspect := by rw [← eq]; exact core_aspect p seed.s l hs
    «π» := projection p seed.s q
    Fminus := fun m => narrow (c p) m.val
    Fplus := plus
    proj_minus := fun _ => narrow_left _ _
    proj_plus := fun _ _ _ => narrow_left _ _
    split := @split inst
    decode := dec }
  exact ⟨inst,witness,@size inst⟩

end
end

end FermatCatalanBlocks.Column

/- The exact Fermat-Catalan target from a rational price estimate, following OpenAI's ABC/Cost/FinalAssembly. -/

namespace FermatCatalanBlocks.Column

open OAI.ABC OAI.ABC.Assembly OAI.ABC.Transport
open OAI.ERH Filter NumberField

def pricesFor {σ:Scale} (d:Cost.Data ℚ σ) : Prop :=
  ∃ H:ColdPrice ℚ,
    let F:ℕ → ℝ := fun j => H.real d.layout (algebraMap (𝓞 ℚ) ℚ ∘ d.U j)
    (F σ.N - F 1 ≤ 3*σ.n*σ.S^120) ∧
    ∀ i:Fin σ.N,1 ≤ i.val → F i.val+1/σ.mstar < F (i.val+1)

def PriceEstimate:Prop :=
  ∀ {σ:Scale} {seed:Seed σ},(seed.s:ℝ) = σ.S →
  ∀ {r:Plan seed} {T q:ℕ} {c : ∀ (p:ℕ) [Fact p.Prime],Cut p seed.s q}
    (net:Network r q (packets c)) (f:Assembly.Fits σ T q)
    (d:ProbeData ℚ σ) (hd : ∀ i,d.h i = T*seed.H i),
    let z := Assembly.data boxTheorems net f d hd
    z.Tall (Cost.threshold σ) → z.Decodable → pricesFor z

lemma contradiction (price:PriceEstimate) : EqualFinite := by
  intro σ seed eq probes
  obtain ⟨r⟩ := plan_exists Polar.signs seed
  obtain ⟨v,nets⟩ := networksExist boxTheorems Expansion.proved r
  obtain ⟨u,probes⟩ := probes
  have high := Assembly.tall (K := ℚ) (σ := σ) (Cost.threshold σ) u (2*v)
  obtain ⟨T,⟨d,hd,hr,hc,cert⟩,⟨q,f,make⟩,large⟩ :=
    (probes.and_eventually ((eventually_fit σ nets).and high)).exists
  have hs:10^10 ≤ (seed.s:ℝ) := eq.symm ▸ σ.hS
  have hq:0 < q := lt_of_lt_of_le (by decide) f.two_le_q
  let c := cuts seed.s q hs hq
  have strong:(packets c).Strong σ.a q := by
    rw [Scale.a,← eq]
    exact packets_strong c hs hq
  obtain ⟨net,size⟩ := make (packets c) strong
  let z := Assembly.data boxTheorems net f d hd
  have dec:z.Decodable := decode_wide net eq f d hd cert
  have tall:z.Tall (Cost.threshold σ) := by
    refine large z hr hc ?_ ?_
    · rw [pow_mul]
      exact size.trans (Nat.pow_le_pow_left f.q_le v)
    · intro i
      change (T:ℝ) ≤ d.h i
      rw [hd]
      exact le_mul_of_one_le_right (by positivity) (seed.one_le_H i)
  obtain ⟨H,bound,jump⟩ := price eq net f d hd tall dec
  obtain ⟨i,hi,step⟩ := Cost.small_step (σ := σ)
    (fun j => H.real z.layout (algebraMap (𝓞 ℚ) ℚ ∘ z.U j)) bound
  refine (jump i hi).not_ge (step.trans ?_)
  have hm:(0:ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

end FermatCatalanBlocks.Column



end

-- === MOD: OAI.NumberTheory.ABC.Basic ===
section
section
namespace OAI.NumberTheory.ABC
public def radical (n : ℕ) : ℕ := n.primeFactors.prod id
public def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)
end OAI.NumberTheory.ABC
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
public structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
variable {σ τ : Type*} {d : ℕ}
namespace Mon
public instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
public def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
public instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
public def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
public def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end


-- === MOD: OAI.NumberTheory.Transcendence.PolyAction.Defs ===
section

end


-- === MOD: OAI.NumberTheory.ABC.Rational.Form ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial
variable {σ : Type} {E : ℕ}
public def powIdx (x : Fin E) : ℕ := x.val + 1
lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt
public structure Form (σ : Type) (E : ℕ) where
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  n : Fin 3 → Fin E → ℕ
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K
public def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊
public def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J
namespace Form
variable (F : Form σ E) (ε : ℝ) (T J : ℕ)
public def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x
public def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x
lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ
public def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K
public def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x
public def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x
public def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T
lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _
public abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)
public def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0
lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl
end Form
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesGrouping ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open Finset
variable {E : ℕ}
private lemma split_mult (hE : 0 < E) (k : ℕ) :
    ∃ m : Fin E → ℕ, ∑ x, m x * powIdx x = k ∧
      (∑ x, m x) * E ≤ E + k := by
  cases k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>
    let q := k / E
    let L : Fin E := ⟨E - 1, Nat.sub_lt hE Nat.one_pos⟩
    let r : Fin E := ⟨k % E, k.mod_lt hE⟩
    have hL : powIdx L = E := Nat.sub_add_cancel hE
    refine ⟨fun x => (if x = L then q else 0) + (if x = r then 1 else 0), ?_, ?_⟩
    · simp [add_mul, ite_mul, sum_add_distrib, hL]
      change q * E + (k % E + 1) = k + 1
      rw [mul_comm q, ← add_assoc, Nat.div_add_mod]
    · simp [sum_add_distrib, add_mul]
      have : q * E ≤ k := k.div_mul_le_self E
      omega
lemma group_powers {M ι : Type*} [CommMonoid M]
    (hE : 0 < E) (s : Finset ι) (p : ι → M) (k : ι → ℕ) :
    ∃ g : Fin E → M,
      ∏ x, g x ^ powIdx x = ∏ i ∈ s, p i ^ k i ∧
      (∏ x, g x) ^ E ∣ (∏ i ∈ s, p i) ^ E * ∏ i ∈ s, p i ^ k i := by
  choose m hm bm using fun i => split_mult hE (k i)
  refine ⟨fun x => ∏ i ∈ s, p i ^ m i x, ?_, ?_⟩
  · simp_rw [← prod_pow, ← pow_mul]
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, hm]
  · rw [prod_comm, ← prod_pow s, ← prod_pow s, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (bm i)
open Real (log)
lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
lemma log_radical_mul {m n : ℕ} (h : m.Coprime n) :
    log (radical (m * n)) = log (radical m) + log (radical n) := by
  unfold radical
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (radical_pos m).ne')
    (Nat.cast_ne_zero.mpr (radical_pos n).ne')
public structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E
lemma exists_factors (hE : 0 < E) {n : ℕ} (hn : 0 < n) :
    Nonempty (Factors E n) := by
  obtain ⟨g, hg, hd⟩ := group_powers hE n.primeFactors id n.factorization
  dsimp only [id_eq] at hg hd
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hg hd
  have hp (x) : 0 < g x := by
    have h := prod_ne_zero_iff.mp (hg.symm ▸ hn.ne' :
      ∏ x, g x ^ powIdx x ≠ 0) x (mem_univ x)
    exact Nat.pos_of_ne_zero ((pow_ne_zero_iff (powIdx_pos x).ne').mp h)
  refine ⟨⟨g, hp, hg, ?_⟩⟩
  have hrad := radical_pos n
  have hd' := Nat.le_of_dvd (by positivity : 0 < radical n ^ E * n) hd
  have hp' : 0 < (∏ x, g x) ^ E := pow_pos (prod_pos (fun x _ => hp x)) _
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp') (Nat.cast_le.mpr hd')
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (hp x).ne')] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀' (Nat.cast_pos.mpr hE), mul_sub]
  exact sub_le_iff_le_add'.mpr hl
namespace Factors
variable {n : ℕ} (G : Factors E n)
lemma log_nonneg (x : Fin E) : 0 ≤ log (G.g x) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (G.pos x))
lemma log_prod (v : Fin E → ℕ) :
    log ((∏ x, G.g x ^ v x : ℕ) : ℝ) = ∑ x, v x * log (G.g x) := by
  push_cast
  have h x : (G.g x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos x).ne'
  rw [Real.log_prod (fun x _ => pow_ne_zero _ (h x))]
  simp_rw [Real.log_pow]
lemma sum_log : ∑ x, powIdx x * log (G.g x) = log n := by
  rw [← log_prod, G.prod_pow]
lemma log_le (x : Fin E) : log (G.g x) ≤ log n := by
  rw [← G.sum_log]
  exact (le_mul_of_one_le_left (G.log_nonneg x)
      (Nat.one_le_cast.mpr (powIdx_pos x))).trans
    (single_le_sum (f := fun y => powIdx y * log (G.g y))
      (fun y _ => mul_nonneg (by positivity) (G.log_nonneg y)) (mem_univ x))
end Factors
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Base ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
public structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b
namespace Triple
variable (t : Triple)
public def val : Fin 3 → ℕ := ![t.a, t.b, t.c]
public def H : ℝ := Real.log t.c
public def R : ℝ := Real.log (radical (t.a * t.b * t.c))
theorem bpos : 0 < t.b := t.apos.trans_le t.ab
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
theorem cpos : 0 < t.c := t.bpos.trans t.bc
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple
public structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k
namespace Param
variable (P : Param)
public def rho : ℝ := 1 / (P.s : ℝ) ^ 3
public def E : ℕ := ⌈3 / P.eps⌉₊
public def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H
end Param
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.BaseBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
variable (P : Param)
theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le
private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]
theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large
theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))
theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower
theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))
theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower
theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)
theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring
theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small
end Param
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Scale ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Scale where
  S : ℝ
  hS : 10 ^ 10 ≤ S
  n : ℕ
  hn : 1 ≤ n
namespace Scale
variable (σ : Scale)
public def Cstar : ℝ := σ.S ^ 2
public def rho : ℝ := 1 / σ.S ^ 3
public def zeta : ℝ := 1 / σ.S
public def B : ℝ := σ.S ^ 200
public def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊
public def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta
public def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊
public def gamma : ℝ := 1 / σ.S ^ 3
public def a : ℝ := 1 / σ.S ^ 7
public def beta : ℝ := 1 / σ.S ^ 10
public def lam : ℝ := 1 / σ.S ^ 5
public def kappa : ℝ := σ.S ^ 11
public def cmask : ℝ := σ.S ^ 20
end Scale
end OAI.NumberTheory.ABC
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ListBound ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
variable (P : Param)
public def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l
public def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)
public def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)
public def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)
public def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H
end Param
public def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Seed ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Seed (σ : Scale) where
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  z : Fin σ.N → Axis → ℤ
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)
public instance inst_OAI_NumberTheory_ABC_Seed_axisFin_0 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → Fintype self.Axis := @OAI.NumberTheory.ABC.Seed.axisFin
public instance inst_OAI_NumberTheory_ABC_Seed_axisDec_1 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → DecidableEq self.Axis := @OAI.NumberTheory.ABC.Seed.axisDec
public instance inst_OAI_NumberTheory_ABC_Seed_axisNe_2 : ∀ {σ : OAI.NumberTheory.ABC.Scale} (self : OAI.NumberTheory.ABC.Seed σ), Nonempty self.Axis := @OAI.NumberTheory.ABC.Seed.axisNe
end OAI.NumberTheory.ABC
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Vec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
public structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R
namespace W
variable {p s : ℕ} {R S : Type*}
 theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
public def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩
public def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
public noncomputable def setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  Classical.choose (show ∃ _ : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y }, True from ⟨⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩)
public instance : CommRing (W p s R) := setup.val
public def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
public def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
public def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]
public def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
public def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
public def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
public def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
public def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0
@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]
@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Weight ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]
public def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m
public def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
public def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
public def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
public def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
public def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
public def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
public abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]
public def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val
public def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i
public def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i
public def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2
public def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)
public def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)
public def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)
public def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)
public def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]
public def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i
public def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
public def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)
variable (p) in
public def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap
public def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Certificate ===
section
section
namespace OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Witt MvPolynomial
public def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))
end OAI.NumberTheory.ABC
end


-- === MOD: OAI.NumberTheory.ABC.ScaleBounds ===
section
section
namespace OAI.NumberTheory.ABC.Scale
variable (σ : Scale)
theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn
theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le
theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
public instance : NeZero σ.n := ⟨σ.n_pos.ne'⟩
public instance : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
public instance : NeZero σ.N := ⟨σ.N_pos.ne'⟩
theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)
theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one
theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _
theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
end OAI.NumberTheory.ABC.Scale
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ListAux ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one
theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs
  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs
  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)
end Param
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Count.Statement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {R : Type*} [CommRing R]
public def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0
public def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0
variable [Fact p.Prime]
public def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)
public def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]
public def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)
public def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Statement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
public def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)
section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]
public def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)
public def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end
public def zBad (s T₀ : ℕ) : ℕ := (8*T₀)^(2^s)
public def TargetLemma : Prop :=
  ∀ {s T₀ : ℕ} [NeZero s] {ε : ℝ} {ι : Type} [Fintype ι],
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2 * (s : ℝ) ≤ ε * T₀ →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∃ S : Finset K, S.card ≤ zBad s T₀ ∧
          ∀ x y : W p s K, y.slot 0 ≠ 0 → x.slot 0 / y.slot 0 ∉ S →
          ∀ T : ℕ, T₀ ∣ T →
            ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Selection ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt Vanishing
theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩
private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩
private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]
private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij
namespace Param
variable (P : Param) [NeZero P.s]
public def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0
theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i
end Param
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Saving ===
section
section
namespace OAI.NumberTheory.ABC.Rational
variable {Row Col : Type*}
public def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))
public def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Probe ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
namespace Param
variable (P : Param)
public abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)
public abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))
public def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊
public structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))
public structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)
end Param
public def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.IntegerObstruction ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt
public def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), (seed.s : ℝ) = σ.S → ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualCondition ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt
public def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))
public def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Directions ===
section
section
namespace OAI.NumberTheory.ABC.Rational
variable {R : Type*} [Ring R]
public def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]
theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]
public def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]
public def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0
variable {S T : Type*} [Ring S] [Ring T]
theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualLemma ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing
public def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Splitting ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Witt
public def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Assembly ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction
namespace Param
variable {P : Param}
private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]
private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small
private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩
  apply ho P.scale (asSeed hP ha hb hspace he) rfl
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩
end Param
theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩
  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)
  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)
  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Deduction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩
private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)
theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Shear ===
section
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial
noncomputable section
namespace Shear
variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)
public def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)
lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h
public def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i
@[simp] lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _
lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul, mul_one]
  rfl
lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Eval ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]
@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl
@[simp] theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
@[simp] theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
@[simp] theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..
theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
@[simp] theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]
@[simp] theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  waeval_zero f
namespace W
@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl
theorem map_map {F G : Type*} [FunLike F R A] [RingHomClass F R A]
    [FunLike G A B] [RingHomClass G A B] (g : G) (f : F) (x : W p s R) :
    map g (map f x) = map ((g : A →+* B).comp (f : R →+* A)) x := rfl
theorem map_injective {F : Type*} [FunLike F R A] [RingHomClass F R A] {f : F}
    (h : Function.Injective f) :
    Function.Injective (map (p := p) (s := s) f) := by
  intro _ _ he
  apply ext
  intro j
  apply h
  rw [← slot_map, ← slot_map, he]
@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl
@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _
@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _
end W
@[simp] theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro _; simp
@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by apply W.ext; intro _; simp
@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by apply W.ext; intro _; simp
theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
theorem ringHom_waeval_self (g : R →+* A) (x : σ → W p s R) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g f) :=
  ringHom_waeval g g (fun _ => rfl) x f
theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]
variable (p) in
theorem algHom_ext_wx [Algebra R A] {g h : WP σ s R →ₐ[R] A}
    (he : ∀ i, W.map g (wx (p := p) i) = W.map h (wx i)) :
    g = h :=
  AlgHom.ext fun f => by rw [algHom_eq_waeval p g, algHom_eq_waeval p h, waeval_congr he]
@[simp] theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := waeval_C ..
theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := waeval_X ..
@[simp] theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    W.map (shift z) (wx i) = W.map C (z i) + wx i := map_waeval_wx ..
@[simp] theorem shift_zero (f : WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]
theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  simp [shift, algHom_waeval]
theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  simp [algHom_shift]
theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f
theorem shift_shift (y z : σ → W p s R) (f : WP σ s R) :
    shift y (shift z f) = shift (z + y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx, Pi.add_apply, map_add, add_assoc, algebraMap_eq]
@[simp] theorem shift_neg_shift (z : σ → W p s R) (f : WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift, add_neg_cancel, shift_zero]
@[simp] theorem shift_shift_neg (z : σ → W p s R) (f : WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift, neg_add_cancel, shift_zero]
theorem shift_injective (z : σ → W p s R) : Function.Injective (shift z) :=
  Function.LeftInverse.injective (shift_neg_shift z)
@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f
theorem map_shift (g : R →+* A) (z : σ → W p s R) (f : WP σ s R) :
    map g (shift z f) = shift (fun i => W.map g (z i)) (map g f) := by
  simp [shift, map_waeval]
@[simp] theorem expandW_C (a : W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..
@[simp] theorem expandW_X (i : σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..
theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]
theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]
theorem map_waeval_expandW_self (x : σ → W p s R) (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl
theorem map_map_expandW (g : R →+* A) (f : MvPolynomial σ (W p s R)) :
    W.map (map g) (expandW f) = expandW (map (W.map g) f) := by
  rw [expandW, expandW, map_eval₂Hom, eval₂Hom_map_hom]
  rw [show (W.map (map g)).comp (W.map C) = (W.map C).comp (W.map g)
        from RingHom.ext (map_map_map_C (σ := σ × Fin s) g)]
  simp only [map_map_wx]
@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl
theorem base_expandW [NeZero s] (f : MvPolynomial σ (W p s R)) :
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Count.Pull ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]
theorem waeval_pull_self (x : Fin 2 → W p s R) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval (c.mulVec x) f :=
  waeval_pull ..
theorem pull_pull (c c' : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    pull c (pull c' f) = pull (c' * c) f := by
  rw [pull, waeval_pull, Matrix.mulVec_mulVec, pull, Matrix.map_mul]
  rfl
@[simp] theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _
theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
@[simp] theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]
theorem map_pull (g : R →+* A) (c : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    map g (pull c f) = pull (c.map (W.map g)) (map g f) := by
  rw [pull, map_waeval, pull]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    map_map_map_C, map_map_wx]
theorem map_powX (g : R →+* A) (e : ℕ) (f : WP (Fin 2) s R) :
    map g (powX p e f) = powX p e (map g f) := by
  rw [powX, map_waeval, powX]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt.W
variable {p s : ℕ} {R : Type*} [CommRing R]
public def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]
private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [if_neg (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro _; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl
theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl
theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  apply W.ext; intro _; simp [slot_sum_single]
@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by apply W.ext; intro _; simp
theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, if_pos (Finset.mem_univ _)]
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]
variable {m n : ℕ} {x y : W p s R}
public def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
namespace Starts
theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)
omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))
theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))
theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))
open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; intro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]
theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx
open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]
end Starts
theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]
section
variable [CharP R p]
theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl
omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; intro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]
end
end OAI.NumberTheory.ABC.Witt.W
end


-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSupport ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
section
open Finsupp
variable {σ τ M : Type*}
section
variable [AddCommMonoid M]
theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]
theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]
theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]
theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]
theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]
end
open MvPolynomial
variable {σ R S K ι : Type*}
theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}
theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  have hfl := Finsupp.filter_apply P (AddMonoidAlgebra.coeffLinearEquiv R f) m
  change (Finsupp.filter P (AddMonoidAlgebra.coeffLinearEquiv R f)) m = _
  rw [hfl]
  by_cases h : P m <;> simp only [h, if_true, if_false]; rfl
@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]
theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2
theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, if_pos hm, sub_self])
theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl
@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h
theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)
theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r
theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)
theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1
theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
@[simp] theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg
theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c
theorem Deg.C_mul (hf : Deg w d f) (r : R) : Deg w d (C r * f) := OnSupp.C_mul hf r
theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ
theorem Deg.keep (hf : Deg w d f) (P : (σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P
theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h
theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Deg.constantCoeff_eq_zero (hf : Deg w d f) (h : d < 0) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)
@[simp] theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg
theorem Low.neg {f : MvPolynomial σ K} (hf : Low w d f) : Low w d (-f) :=
  OnSupp.neg hf
theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg
theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c
theorem Low.C_mul (hf : Low w d f) (r : R) : Low w d (C r * f) := OnSupp.C_mul hf r
theorem Low.map (hf : Low w d f) (φ : R →+* S) : Low w d (map φ f) := OnSupp.map hf φ
theorem Low.keep (hf : Low w d f) (P : (σ →₀ ℕ) → Prop) : Low w d (keep P f) :=
  OnSupp.keep hf P
theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h
theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Low.add_weight (hf : Low w d f) (hg : Low v e f) : Low (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
theorem Low.mono_weight (hf : Low w d f) (h : ∀ i, w i ≤ v i) : Low v d f :=
  fun m hm => (hf m hm).trans (weight_mono h m)
@[simp] theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg
theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf
theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg
theorem High.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, High w d (p i)) :
    High w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem High.smul {M : Type*} [SMulZeroClass M R] (hf : High w d f) (c : M) :
    High w d (c • f) := OnSupp.smul hf c
theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r
theorem High.map (hf : High w d f) (φ : R →+* S) : High w d (map φ f) := OnSupp.map hf φ
theorem High.keep (hf : High w d f) (P : (σ →₀ ℕ) → Prop) : High w d (keep P f) :=
  OnSupp.keep hf P
theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
theorem High.C {r : R} (h : d < 0) : High w d (C r) :=
  High.monomial (by rw [map_zero]; exact h)
theorem High.one (h : d < 0) : High w d (1 : MvPolynomial σ R) := High.C h
theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem High.coeff_eq_zero (hf : High w d f) (h : Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
theorem High.constantCoeff_eq_zero (hf : High w d f) (h : 0 ≤ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem High.mul (hf : High w d f) (hg : High w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add hm hn
theorem High.add_weight (hf : High w d f) (hg : High v e f) : High (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_lt_add (hf m hm) (hg m hm)
theorem High.scaled (hf : High w d f) {c : ℝ} (hc : 0 < c) :
    High (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)
theorem High.mono_weight (hf : High w d f) (h : ∀ i, w i ≤ v i) : High v d f :=
  fun m hm => (hf m hm).trans_le (weight_mono h m)
@[simp] theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg
theorem Homog.neg {f : MvPolynomial σ K} (hf : Homog w d f) : Homog w d (-f) :=
  OnSupp.neg hf
theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg
theorem Homog.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Homog w d (p i)) :
    Homog w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c
theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (C r * f) := OnSupp.C_mul hf r
theorem Homog.map (hf : Homog w d f) (φ : R →+* S) : Homog w d (map φ f) := OnSupp.map hf φ
theorem Homog.keep (hf : Homog w d f) (P : (σ →₀ ℕ) → Prop) : Homog w d (keep P f) :=
  OnSupp.keep hf P
theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h
theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn
theorem Homog.add_weight (hf : Homog w d f) (hg : Homog v e f) : Homog (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact congrArg₂ (· + ·) (hf m hm) (hg m hm)
theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]
theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Homog.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Homog w (d i) (p i)) : Homog w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Homog.one rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le
theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf
theorem High.mul_right (hf : High w d f) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
theorem High.mul_left (hg : High w d g) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Deg.sub_weight (hf : Deg w d f) (hg : Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem Low.sub_weight (hf : Low w d f) (hg : Deg v e f) : Low (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf
theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl
theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl
theorem deg_one_iff (hd : 0 ≤ d) : Deg 1 d f ↔ (f.totalDegree : ℝ) ≤ d := by
  refine ⟨fun h => ?_, fun h => (Deg.total f).mono h⟩
  rw [← Nat.le_floor_iff hd, ← deg_one_nat_iff]
  intro m hm
  have hm' := h m hm
  rwa [weight_one, Nat.cast_le, Nat.le_floor_iff hd, ← weight_one]
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSubst ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}
section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}
private theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
private theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _
theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
theorem High.subst_of_coeff
    (hc : ∀ m ∈ f.support, High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f, map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
theorem High.subst (hf : High w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _
end
theorem Deg.eval₂Hom (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (c r)) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)
theorem Low.eval₂Hom (hf : Low w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem High.eval₂Hom (hf : High w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem High.aeval [Algebra R S] (hf : High w d f) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem Homog.eval₂Hom (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (c r)) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]
theorem Homog.rename (hf : Homog w d f) (hj : ∀ i, v (j i) = w i) :
    Homog v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Homog.C rfl
  · intro i; rw [rename_X]; exact Homog.X (hj i)
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Stability ===
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
noncomputable section
namespace Stability
variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]
section
variable [CharP R p]
lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩
lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)
end
variable {σ : Type*}
lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff, Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]
omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]
omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f
variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}
lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h
public inductive Var | g | z | δ | y
open Var
public def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0
omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity
public def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y
lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw
lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])
public def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0
variable [CharP R p]
lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]
lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by
  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)
lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h
public def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0
lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _
lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g
theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h
end Stability
theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])
end
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Statement ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter
public def jump (a : ℕ) := (a + 1) * a
public def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a
public def Projection : Prop :=
  ∀ (s : ℕ) [NeZero s] (σ : Type) [Fintype σ] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP σ s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ g : MvPolynomial σ K, g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z : σ → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0
public def BadBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ (8 * A) ^ (2 ^ s) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsCoeffL ===
section
section
noncomputable section
variable {σ τ υ R S : Type*}
namespace OAI.NumberTheory.ABC.Witt
open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)
theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl
theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]
@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f
theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]
@[simp] theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]
theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map]
theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C]
  simp only [@eq_comm _ 0 m]
theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul]
  rfl
theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _
variable {m n f g}
theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n
theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n
theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n
theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl
theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]
variable [Algebra R S]
theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, MvPolynomial.algebraMap_apply, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Extract ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)
public def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)
lemma waeval_extract (x : ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u * W.map C (x i) + δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i : ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL_coeff, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable (p)
public def affine : WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (), 1]
public def slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f
lemma pull_slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R)
    (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f
private abbrev Split (s : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R
lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f : WP (Fin 2) s R} (hf : f ≠ 0) :
    ∃ n, affine p (slice p n f) ≠ 0 := by
  let U : W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T : W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U * T, U] f
  have hP : P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj : Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy : IsUnit y := by
      rw [W.isUnit_iff, W.base_map, base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t, ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ : Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu : W.map φ U = y := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have ht' : W.map φ T = t := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have he : φ P = g f := by
      unfold P
      rw [algHom_waeval, algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_, hu⟩) f
      rw [Matrix.cons_val_zero, map_mul, hu, ht', ht]
    intro h
    apply inj.ne hf
    rw [← he, h, map_zero, map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n, affine, slice, waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U, T]
  · simp [U]
variable {p}
public def scaledDiff (v : W p s R) (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (), 0] n f
lemma waeval_scaledDiff (v x y : W p s R) (hy : v * y = 1)
    (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    waeval ![x, y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff, waeval_extract, affine, algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul, hy]
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Ops ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
private theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
private def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a, Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]
private theorem mem_witt_subring {A : Type*} [CommRing A] (S : Subring A) (z : W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩
private theorem wdeg_iff_rees : WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm
theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    WDeg w d (x + y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy
theorem WDeg.neg (hx : WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg, mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    WDeg w (d+e) (x * y) := by
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
end
theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]
theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg
theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low
theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.mono (hx : WLow w d x) (h : e ≤ d) : WLow w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
variable [Fact p.Prime]
theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x + y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
theorem WLow.neg (hx : WLow w d x) : WLow w d (-x) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.neg
theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) : WLow w (d+e) (x * y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x + y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)
theorem WHomog.neg (hx : WHomog w d x) : WHomog w d (-x) :=
  .of hx.deg.neg hx.low.neg
theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
@[simp] theorem WDeg.zero : WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero
theorem WDeg.sub (hx : WDeg w d x) (hy : WDeg w d y) : WDeg w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WDeg.sum (h : ∀ i ∈ t, WDeg w d (z i)) : WDeg w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h
theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl
theorem WDeg.one : WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
theorem WDeg.prod {c : ι → ℝ} (h : ∀ i ∈ t, WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WDeg.mul WDeg.one h
theorem WDeg.pow (hx : WDeg w d x) (n : ℕ) : WDeg w (n * d) (x ^ n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WLow.zero : WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero
theorem WLow.sub (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) : WLow w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h
theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl
theorem WLow.one : WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C
theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WLow.mul WLow.one h
theorem WLow.pow (hx : WLow w d x) (n : ℕ) : WLow w (n * d) (x ^ n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WHomog.zero : WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero
theorem WHomog.sub (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl
theorem WHomog.one : WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C
theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WHomog.mul WHomog.one h
theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) : WHomog w (n * d) (x ^ n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
theorem WDeg.teich {f : MvPolynomial τ R} (hf : Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
omit [Fact p.Prime] in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WDeg.add_weight {w' : τ → ℝ} (hx : WDeg w d x) (hx' : WDeg w' e x) :
    WDeg (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WLow.teich {f : MvPolynomial τ R} (hf : Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
omit [Fact p.Prime] in
theorem WLow.slot_zero [NeZero s] (hx : WLow w d x) :
    Low w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WLow.add_weight {w' : τ → ℝ} (hx : WLow w d x) (hx' : WLow w' e x) :
    WLow (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WHomog.teich {f : MvPolynomial τ R} (hf : Homog w d f) :
    WHomog w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Homog.zero
omit [Fact p.Prime] in
theorem WHomog.slot_zero [NeZero s] (hx : WHomog w d x) :
    Homog w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WHomog.add_weight {w' : τ → ℝ} (hx : WHomog w d x) (hx' : WHomog w' e x) :
    WHomog (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WHomog.scaled (hx : WHomog w d x) (c : ℝ) :
    WHomog (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled c
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Energy ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
namespace WEnergy
variable [Fact p.Prime]
theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)
theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)
theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)
theorem neg (hx : WEnergy w x) : WEnergy w (-x) := by
  refine of_trunc fun j => ?_
  rw [map_neg]; exact (hx.trunc j).neg
theorem sub (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j
@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero
theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C
theorem one : WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
variable [CharP R p]
theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring
theorem prod (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∏ i ∈ t, z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h
theorem pow (hx : WEnergy w x) (n : ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx
end WEnergy
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}
theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)
theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)
section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}
theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WLow.wx_scaled :
    WLow (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Low.X le_rfl
protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl
protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx
theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
end
variable [Fact p.Prime] {f : WP σ s R}
protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
theorem Deg.shift_scaled (hf : Deg (scaledWt p v) d f)
    (hv : ∀ i, 0 ≤ v i) (z : σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
theorem Deg.shift_energy (hf : Deg (energy p) d f) (z : σ → W p s R) :
    Deg (energy p) d (Witt.shift z f) :=
  hf.waeval_energy fun _ => WEnergy.map_C.add WEnergy.wx
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}
private lemma degree_left {τ : Type} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl
lemma deg_extract {ι : Type} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl
lemma deg_affine (hf : Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx, WDeg.one.mono zero_le_one⟩)
variable {w : σ → ℝ}
omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, if_neg h]
    exact Low.any hw
private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl
section
variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}
lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])
variable [NeZero s] [CharP R p]
private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ
lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)
end
variable [NeZero s] {ε D L : ℝ}
variable (p) in
public def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)
lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩
lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]
variable [CharP R p]
lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ
lemma loss_slice (hf : WithLoss p ε D L f) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n
lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)
lemma loss_pull_scaledDiff {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D 0 (pull c f))
    (v : W p s R) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx, WLow.zero⟩
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Vanishing.Target ===
section
section
namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
section Powers
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R ι : Type*} [CommRing R]
variable {ε D : ℝ} {f : WP (Fin 2) s R}
lemma DirGood.pow (hf : DirGood p ε D f) (n : ℕ) : DirGood p ε (n*D) (f ^ n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm, map_pow]
  exact (hf.2 e he hep).pow n
lemma TargetGood.pow {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf : TargetGood ε D c f) (n : ℕ) :
    TargetGood ε (n*D) c (f ^ n) :=
  ⟨hf.1.pow n, fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩
end Powers
theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D : ℝ := T₀ * P
  obtain ⟨f₀, hne, hd, hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c
  obtain ⟨n, hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd' : Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i : WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S, hcard, hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S, hcard, ?_⟩
  intro x y hy hxy
  obtain ⟨v, hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z : Unit → W p s K := fun _ => v*x
  have hr : x.slot 0 / y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm, hv, one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low, OnSupp, mem_support_iff, not_forall, not_le] at hnot
  obtain ⟨m, hm, hw⟩ := hnot
  let f₁ := scaledDiff v m f
  have htarget : waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood : TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _, fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)
  rintro T ⟨k, rfl⟩
  refine ⟨f₁ ^ k, ?_, ?_⟩
  · rw [mul_comm T₀, Nat.cast_mul, mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget
end OAI.NumberTheory.ABC.Vanishing
end


-- === MOD: OAI.NumberTheory.ABC.Count.Tilt ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}
lemma exists_slice (s : Finset σ) (f v : σ → ℝ) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hs : 0 < ∑ x ∈ s, v x * f x) :
    ∃ a ∈ s, 0 < ∑ x ∈ s with v a ≤ v x, f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b, hb, hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h : 0 < ∑ x ∈ s, f x
  · exact ⟨b, hb, by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts : t ⊂ s :=
    ⟨filter_subset .., fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos : 0 < ∑ x ∈ t, (v x - v b) * f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul, sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb : v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx, hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a, ha, ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli : s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter, t]; grind
  exact ⟨a, hts.1 ha, by rwa [hsli]⟩
section
public def mass (energy : σ → ℝ) (R : ℝ) (x : σ →₀ ℕ) := Real.exp (-(weight energy x / R))
public def μ (R e : ℝ) := (Real.exp (e / R) - 1)⁻¹
public def center (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * w i
public def varianceProxy (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * (μ R (energy i) + 1) * w i ^ 2
end
variable {energy w : σ → ℝ} {R : ℝ}
theorem sublevel {box : Finset (σ →₀ ℕ)} {f : (σ →₀ ℕ) → ℝ} (hR : 0 < R)
    (h : 0 < ∑ x ∈ box, mass energy R x * f x) :
    ∃ L, 0 < ∑ x ∈ box with weight energy x ≤ L, f x := by
  obtain ⟨a, -, ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a, by simpa only [mass, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩
lemma μ_pos {e : ℝ} (hR : 0 < R) (he : 0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR
lemma one_add {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e + 1 = μ R e * Real.exp (e / R) := by
  have h : 0 < Real.exp (e / R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'
lemma μ_le {e : ℝ} (hR : 0 < R) (he : 0 < e) : μ R e ≤ R / e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
lemma le_μ {e : ℝ} (hR : 0 < R) (he : 0 < e) : R / e ≤ μ R e + 1 := by
  have hpos := μ_pos hR he
  rw [← inv_div, inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr : (μ R e + 1) * Real.exp (-(e / R)) = μ R e := by
    rw [one_add hR he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (μ R e + 1) * Real.add_one_le_exp (-(e / R)) + hr
lemma μ_var_le {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e * (μ R e + 1) ≤ 3 * (R / e) ^ 2 := by
  have he' := div_pos he hR
  have h : μ R e ≤ ((e / R) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le + he'.le
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div] at h
  linear_combination h + pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2
lemma mass_step {i : σ} (x : σ →₀ ℕ) (hR : 0 < R) (he : 0 < energy i) :
    mass energy R (x + single i 1) * (μ R (energy i) + 1)
      = mass energy R x * μ R (energy i) := by
  rw [one_add hR he, mul_left_comm, mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add, Finsupp.weight_single, add_div]
variable [DecidableEq σ] {N : σ →₀ ℕ}
lemma flux (i : σ) (g : (σ →₀ ℕ) → ℝ)
    (h0 : ∀ x, x i = 0 → g x = 0) (h1 : ∀ x, N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N, g x ≤ ∑ x ∈ Iic N, g (x + single i 1) := by
  calc ∑ x ∈ Iic N, g x
    _ = ∑ x ∈ Iic N with x i ≠ 0, g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).symm
    _ = ∑ x ∈ Iic N with x + single i 1 ≤ N, g (x + single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x + single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx, fun j => ?_⟩
      by_cases h : i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j
lemma stein_at {i : σ} (hR : 0 < R) (he : 0 < energy i)
    (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ x, f (x + single i 1) = f x + d)
    (htop : ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * μ R (energy i) * (μ R (energy i) + 1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm : 0 < m := μ_pos hR he
  let g (x : σ →₀ ℕ) := (mass energy R x * (m + 1)) * x i * (f x + d * m)
  have hg : ∑ x ∈ Iic N, (g x - g (x + single i 1)) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    refine flux i g (fun x hx => by simp [g, hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g, m]
  rw [hadd, mass_step x hR he, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  ring
variable {t : Finset σ}
variable (hN : N.support ⊆ t) (hR : 0 < R) (he : ∀ i ∈ t, 0 < energy i) (hw : ∀ i, 0 ≤ w i)
include hN hR he hw
lemma stein (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ i x, f (x + single i 1) = f x + d * w i)
    (htop : ∀ i ∈ t, 0 < w i → ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) * f x - d * varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * w i * μ R (energy i) * (μ R (energy i) + 1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t, w i * I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw : weight w x = ∑ i ∈ t, (x i : ℝ) * w i := by
      simp [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))
theorem mean :
    ∑ x ∈ Iic N, mass energy R x * (weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)
theorem variance (hbox : ∀ i ∈ t, 0 < w i → center t energy w R ≤ N i * w i) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) ^ 2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi : i ∈ t) (hw' : 0 < w i) (x : σ →₀ ℕ) (hx : N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply, sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j : ℝ) * w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul, pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop
end OAI.NumberTheory.ABC.Count.Tilt
end


-- === MOD: OAI.NumberTheory.ABC.Count.Concentration ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)
section
public abbrev Slot (s : ℕ) := Fin 2 × Fin s
public abbrev Exps (s : ℕ) := Slot s →₀ ℕ
public def box (s D : ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s * D
public def grid (p s D : ℕ) (L : ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L
lemma box_apply {s D : ℕ} (i : Slot s) :
    box s D i = if i.2.val = 0 then 0 else s * D := rfl
public structure Budget (p s D : ℕ) (ε K L M : ℝ) : Prop where
  big : 100 ≤ ε * D
  cutoff : L ≤ s * (D:ℝ)
  slack : (1/2 - ε/8) * D ≤ M
  half : M ≤ D / 2
  gain : 0 < ∑ x ∈ grid p s D L,
    (ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2))
end
public def slots (s : ℕ) := univ.filter fun i : Fin s => 0 < i.val
public def both (s : ℕ) : Finset (Slot s) := univ ×ˢ slots s
variable {s p D : ℕ} {ε R K : ℝ}
lemma slot_pos {j : Fin s} (hj : j ∈ slots s) : 0 < (j.val : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2
lemma mem_both {i : Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both, slots]
lemma support_box : (box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both, Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply, he])
lemma wt_one_le (hp : 0 < p) (i : Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)
lemma wt_nonneg (i : Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity
lemma xWt_nonneg (i : Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl
lemma energy_pos (hp : 0 < p) (i : Slot s) (hi : i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))
lemma weight_energy_le (x : Exps s) :
    weight (energy p) x ≤ s * weight (wt p) x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)
public def H (s : ℕ) := ∑ j ∈ slots s, (j.val : ℝ)⁻¹
lemma sum_slots (s : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ slots s, f j.val = ∑ j ∈ Ioo 0 s, f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, (mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hj).1⟩
  all_goals intros; rfl
lemma log_le_H (hs : 2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset : Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc, mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), hset] at h
  push_cast at h
  simpa only [H, sum_slots s (fun j => (j:ℝ)⁻¹)] using h
lemma squares_le (s : ℕ) : ∑ j ∈ slots s, ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)
lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s, μ R (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val := by
  simp [center, both, sum_product, xWt, energy, wt]
lemma center_twice :
    center (both s) (energy p) (wt p) R = 2 * center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center, both, sum_product, energy, wt, two_mul]
lemma center_upper (hp : 0 < p) (hR : 0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R * H s := by
  rw [center_X, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
lemma center_lower (hp : 0 < p) (hR : 0 < R) :
    R * H s ≤ center (both s) (energy p) (xWt p) R + s * (p:ℝ)^(s-1) := by
  rw [center_X, H, mul_sum]
  have hcard : ((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
    _ ≤ (μ R (j.val * (p:ℝ)^j.val) + 1) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))
lemma variance_upper (hp : 0 < p) (hR : 0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6 * R^2 := by
  rw [varianceProxy, both, sum_product, Fin.sum_univ_two]
  simp only [xWt, energy, wt, ite_true, Fin.isValue, one_ne_zero, ite_false,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
  rw [show 6 * R^2 = 3 * R^2 * 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3 * (R / (j.val * (p:ℝ)^j.val))^2 * ((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hw.ne']; ring
lemma of_temperature {M : ℝ} (hp : 0 < p) (hs : 2 ≤ s) (hR : 0 < R) (_hε : 0 < ε) (hK : 0 ≤ K)
    (hbig : 100 ≤ ε * D)
    (hM : M = center (both s) (energy p) (xWt p) R)
    (hlo : (1/2 - ε/8) * D ≤ M)
    (hhi : M ≤ D / 2)
    (hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2*M)) :
    ∃ L, Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K * (16 * V) < _ at hmargin
  have hb (i : Slot s) (hi : i ∈ both s) (hp' : 0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i * xWt p i := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM, box_apply, if_neg (mem_both.mp hi).ne', Nat.cast_mul]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _, _ * (_ - V) ≤ _ at hv
  let g (x : Exps s) :=
    ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε * D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ K * 16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x * hmargin
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s * (D:ℝ)), ⟨hbig, min_le_right .., hlo, hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
  have hsub : grid p s D (min L (s * (D : ℝ))) ⊆ grid p s D L := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  rw [← Finset.sum_sdiff hsub]
  have hnp : ∑ x ∈ grid p s D L \ grid p s D (min L (s * (D : ℝ))), g x ≤ 0 :=
    Finset.sum_nonpos fun x hx => by
      have ⟨hxt, hnot⟩ := Finset.mem_sdiff.mp hx
      have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hxt).1, le_min (mem_filter.mp hxt).2 ((weight_energy_le x).trans
          (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
      exact sub_nonpos.mpr <| le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
        (by positivity)
  linarith
theorem exists_budget (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, Budget p s D ε K L M := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 1000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hmin : 1000 ≤ ε * s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2 * h + ε^2 * hl.le + sq_nonneg ε + hscale / 2 + 60 * hK + 1000 * hε'
    have hDr : (s:ℝ)^2 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s * (p:ℝ)^(s-1)) * hmin + ε * hDr
  have hbig : 100 ≤ ε * D :=
    (le_trans (by norm_num : (100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround
  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - ε/10) * D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu : M ≤ (1/2 - ε/10) * D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo : (1/2 - ε/8) * D ≤ M := by
    have hl : (1/2 - ε/10) * D ≤ M + s * (p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl + hround / 1000 + 24 * hεD.le / 1000
  have hhi : M ≤ D / 2 := by linear_combination hMu + hεD.le / 10
  have hsmall : (ε * Real.log s) * R < ε * ((D : ℝ) / 2) := by
    calc
      _ ≤ ε * H s * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε * ((1/2 - ε/10) * D) := by rw [mul_assoc, mul_comm _ R, hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD / 10) hε
  have hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2 * M) := by
    calc
      _ ≤ K * (16 * (6 * R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
        linear_combination
          4 * R^2 * hscale / 5 + 4 * hsquare / 5 + 2 * (ε * D) * hMu
  obtain ⟨L, h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L, M, h⟩
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Count.Encoding ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)
variable {s p : ℕ}
section
public def powWt (p e : ℕ) (i : Slot s) : ℝ := if i.1 = 0 then wt p i else e * wt p i
public def target (ε D : ℝ) := (1/2 - ε/4) * D
public def charge (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - ε * e) * D
public def Input (p : ℕ) (D L : ℝ) (m : Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L
public structure Violation [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e * target ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < charge ε D e
end
variable [NeZero s]
public def tailPart (m : Exps s) := m.filter fun i => i.2 ≠ 0
public def extendTerm (x : Exps s) (i j : ℕ) : Exps s :=
  x + single (0, 0) i + single (1, 0) j
lemma reconstruct (m : Exps s) : extendTerm (tailPart m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm, tailPart]
  simp [extendTerm, tailPart, hj]
lemma extend_energy (x : Exps s) (i j : ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm, Finsupp.weight_single, energy]
lemma weight_x (m : Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m) + (m (0, 0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, xWt, wt]
lemma weight_pow (m : Exps s) (e : ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m) + m (0, 0) + (m (1, 0):ℝ) * e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, powWt, wt]
variable {D : ℕ} {L ε M K : ℝ}
lemma no_base {x : Exps s} (hx : x ∈ grid p s D L) (i : Fin 2) : x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)
lemma recover {x : Exps s} (hx : x ∈ grid p s D L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart, no_base hx]
    simp [tailPart, extendTerm, hb]
  · simp [extendTerm, no_base hx]
lemma tail_in_grid (hp : 0 < p) (hb : Budget p s D ε K L M) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))
lemma inputs (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, ((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
public def deviation (p : ℕ) (M : ℝ) (x : Exps s) := |weight (xWt p) x - M|
public def mark (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0, 0) else ⌊charge ε D e⌋₊ - m (0, 0)) + 1
variable {e : ℕ} {m m' : Exps s}
lemma mark_sub (h : Violation p ε D L e m) (he : e ≠ 1) :
    m (0, 0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((if_neg he ▸ h.issue).2.le)
lemma mark_inj (h : Violation p ε D L e m) (h' : Violation p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [mark, he] using heq
    · simp [mark, he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, h0] at hw
  have h1 : m (1, 0) = m' (1, 0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]
lemma mark_bound (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    mark ε D e m + ε * D * e / 16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark, ite_true, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le + hb.slack + hb.big / 16
  · rename_i he
    have hbig : 100 ≤ ε * D * e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark, if_neg he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf + hx + hb.half + 11 * hbig / 16
public def rectangle (ε : ℝ) (D : ℕ) (z : ℝ) :=
  (Ioc 0 ⌊16 * z / (ε * D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)
lemma mark_mem (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    (e, mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos, Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.le_floor ?_⟩⟩
  · linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm
lemma rectangle_card (hεD : 0 < ε * D) {z : ℝ} (hz : 0 ≤ z) :
    ε * D * (rectangle ε D z).card ≤ 16 * z^2 := by
  rw [rectangle, card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity : 0 ≤ 16 * z / (ε * D)))
  rw [← mul_assoc, mul_comm (ε * D), pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)
lemma violations (hp : 0 < p) (hb : Budget p s D ε K L M) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) ∧
      ε * D * B.card ≤ ∑ x ∈ grid p s D L, (16 * (deviation p M x)^2) := by
  let S := {q : ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2, q.1, mark ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S codes := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, mark_mem hb h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m) ⟨e', m'⟩ (h' : Violation p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf : S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)
theorem packing (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      K * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) := by
  obtain ⟨L, M, h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U, hU, huc⟩ := inputs p s D L
  obtain ⟨B, hB, hbc⟩ := violations hp h
  refine ⟨L, U, B, ?_, hU, hB⟩
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) h.big
  have hk : 0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation, sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K * hbc + (ε * D) * huc + hg
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Count.PullBounds ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {f : WP (Fin 2) s R} {d : ℝ}
lemma slotwise_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (i : Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1 : ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx
lemma deg_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg
lemma homog_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)
lemma energy_pull [CharP R p] (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (hf : Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Count.Recipe ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}
lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])
lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])
variable [CharP R p]
lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)
variable [NeZero s]
omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [if_neg he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩
universe u
theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Count.Main ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩
theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩
end OAI.NumberTheory.ABC.Count
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Translate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
section
variable (p)
public def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl
theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> exact W.ext fun _ => by simp
theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]
theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> exact W.ext fun _ => by simp
theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]
theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]
end
section Evaluation
variable [Algebra R A]
theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> exact W.ext fun _ => by simp
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..
theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]
theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h
theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]
end Evaluation
variable (p)
@[simp] theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp] theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Root ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, D i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : (MvPolynomial σ K)) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Difference ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff
variable {A M R : Type*} [AddCommMonoid M] [CommRing R]
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (Δ_[h])^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((Δ_[h])^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), if_pos (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · rfl
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [if_pos rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', if_neg this.not_ge]
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Tangent ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
variable (p) in
public def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])
variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl
variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f
section
variable [DecidableEq σ]
private def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0
omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl
private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  funext j; apply W.ext; intro m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]
end
variable (p) [CharP R p]
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]
theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Witt.TranslateBounds ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}
omit [Fact p.Prime] in
private theorem scaledWt_one_tb : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
section
variable {v : σ → ℝ}
private theorem coadd_aux (i : σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl
theorem Deg.coadd_scaled (hf : Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
theorem Low.coadd_scaled (hf : Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem High.coadd_scaled (hf : High (scaledWt p v) d f) :
    High (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem Homog.coadd_scaled (hf : Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
theorem Deg.invDeriv_scaled (hf : Deg (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Low.invDeriv_scaled (hf : Low (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem High.invDeriv_scaled (hf : High (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    High (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Homog.invDeriv_scaled (hf : Homog (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Determinant ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}
section
variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ R)} {c : ι → ℝ}
theorem Deg.det (h : ∀ i j, Deg w (c j) (M i j)) : Deg w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _
theorem Low.det (h : ∀ i j, Low w (c j) (M i j)) : Low w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _
theorem Low.det_col (hw : ∀ i, 0 ≤ w i) (j : ι) (h : ∀ i, Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k : ι, if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw
end
section
variable [Fact p.Prime] [CharP R p] [IsDomain R]
theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]
theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
end
theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Wronskian ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, if_neg ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Eliminate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}
public structure Good (S : Set (σ → W p s K)) (d r : ℝ) (f : WP σ s K) : Prop where
  ne : f ≠ 0
  deg : Deg (wt p) d f
  low : ∀ z ∈ S, Low (wt p) r (shift z f)
theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩
theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩
theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius
section
variable (i : σ) (k : Fin s)
private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))
private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * ((p : ℝ) ^ Fin.val (k : Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _
private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _
private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp
end
variable [CharP K p] {k l : Fin s} {a : ℕ}
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) :
    ∃ g, Good S (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)
theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)
theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val (k : Fin s))), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]
variable [NeZero s]
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (l : Fin s))) ((p : ℝ) ^ Fin.val (l : Fin s)) g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Zero.Main ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩
private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring
private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
omit [Fintype σ] in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)
end OAI.NumberTheory.ABC.Zero
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDigits ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
namespace Digits
open MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ : Type*} {n : ℕ}
public def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val
lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt
lemma norm_le (b : σ) (d : Fin n → σ) :
    ‖poly b d‖ ≤ n := by
  refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
  intro j _
  exact (norm_mul_le ..).trans (by
    rw [norm_X, one_mul]
    exact (norm_pow_le ..).trans (by simp))
public def base (h : ℝ) : ℕ := ⌈exp h⌉₊
lemma base_le (h : ℝ) : (base h : ℝ) ≤ exp h + 1 :=
  (Nat.ceil_lt_add_one (exp_pos h).le).le
lemma write (b : σ) (d : Fin n → σ) {h : ℝ} {m : ℕ}
    (hm : m < exp (n * h)) :
    ∃ c : Fin n → Fin (base h), ∀ z : σ → ℤ,
      z b = base h → (∀ j, z (d j) = (c j).val) → eval z (poly b d) = m := by
  have hm' : m < base h ^ n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hm.trans_le ?_
    rw [exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos h).le (Nat.le_ceil _) _
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨m, hm'⟩ : Fin (base h ^ n))
  have hc' := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at hc'
  refine ⟨c, fun z hb hd => ?_⟩
  simp only [poly, map_sum, map_mul, map_pow, eval_X, hb, hd]
  exact_mod_cast hc'
end Digits
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesCodes ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
variable (P : Param)
lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k
lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)
lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim
lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P
lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)
lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h
lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)
lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]
lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le
lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num
variable {P} (c : P.Code)
public def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1
lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt
public def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)
public def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma norm_g (ℓ) (x) :
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩
lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesRecord ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial Real
variable (P : Param) (t : Triple)
lemma E_pos : 0 < P.E :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) P.epos)
lemma entry_pos (ℓ) : 0 < t.val ℓ := by
  fin_cases ℓ
  · exact t.apos
  · exact t.bpos
  · exact t.cpos
lemma entry_le (ℓ) : log (t.val ℓ) ≤ t.H := by
  apply log_le_log (Nat.cast_pos.mpr (entry_pos t ℓ)) (Nat.cast_le.mpr _)
  fin_cases ℓ
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl
public def step : ℝ := t.H / P.k
lemma step_pos : 0 < step P t := div_pos t.H_pos (k_pos P)
lemma k_step : P.k * step P t = t.H := mul_div_cancel₀ _ (k_pos P).ne'
public structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t
private lemma choose_count {g : ℕ} (gp : 0 < g) (gle : log g ≤ t.H) :
    ∃ i : Fin (P.k + 1),
      (↑(i.val + 1) : ℝ) * step P t ≤ log g + step P t ∧
      g < exp ((↑(i.val + 1) : ℝ) * step P t) := by
  have hs := step_pos P t
  have hlog : 0 ≤ log g := log_nonneg (Nat.one_le_cast.mpr gp)
  let q := log g / step P t
  have hq : q ≤ P.k := (div_le_iff₀ hs).mpr ((k_step P t).symm ▸ gle)
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hlog hs.le))) le_rfl
  · rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q
lemma exists_record : Nonempty (Record P t) := by
  let G (ℓ) := Classical.choice (exists_factors (E_pos P) (entry_pos t ℓ))
  choose c low high using fun ℓ x =>
    choose_count P t ((G ℓ).pos x) (((G ℓ).log_le x).trans (entry_le t ℓ))
  change P.Code at c
  choose d hd using fun ℓ x => Digits.write none (coord c ℓ x) (high ℓ x)
  let b := Digits.base (step P t)
  let z : P.Axis → ℤ
    | none => b
    | some (ℓ, x, j) =>
      if h : j.val < len c ℓ x then (d ℓ x ⟨j.val, h⟩).val else 0
  refine ⟨⟨c, z, G, ?_, ?_, low⟩⟩
  · intro ℓ x
    apply hd ℓ x z rfl
    intro j
    simp [coord, z]
  · rintro (_ | ⟨ℓ, x, j⟩)
    · simpa [z, b] using Digits.base_le (step P t)
    · dsimp [z]
      split
      next h =>
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (d ℓ x ⟨j.val, h⟩).isLt.le).trans (Digits.base_le _)
      next =>
        simp only [Int.cast_zero, abs_zero]
        positivity
lemma step_big (bad : P.Bad t) : P.k ≤ step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ (3 : ℕ))).trans bad.1
lemma eps_step (bad : P.Bad t) : 100 ≤ P.eps * step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_big P t bad) P.epos.le)
lemma step_le : step P t ≤ t.H := by
  conv_rhs => rw [← k_step P t]
  exact le_mul_of_one_le_left (step_pos P t).le P.one_le_k
namespace Record
variable {P t} (r : Record P t)
lemma small (bad : P.Bad t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans (step_big P t bad)
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]
lemma eval_entry (ℓ) : eval r.z ((digitForm r.c).a ℓ) = t.val ℓ := by
  conv_rhs => rw [← (r.factor ℓ).prod_pow]
  simp only [Form.a, map_prod, map_pow, r.eval_g, Nat.cast_prod, Nat.cast_pow]
end Record
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {E : ℕ} {ε : ℝ} {T J : ℕ}
lemma quota'_le (hε : 0 ≤ ε) (x : Fin E) :
    quota' ε T J x ≤ powIdx x * T := by
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul, mul_comm _ (T : ℝ)]
  gcongr
  have : 0 ≤ 2 * ε * powIdx x := by positivity
  linarith
variable {σ : Type} (F : Form σ E)
lemma k_le_mu (hε : 0 ≤ ε) (ℓ) : F.k ℓ ≤ F.mu ε ℓ := by
  have hk : (F.k ℓ : ℝ) ≤ F.K := Nat.cast_le.mpr (F.k_le ℓ)
  unfold Form.mu
  split
  · subst ℓ
    have := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 / 2 + ε by positivity)
    linarith
  · exact hk
lemma mu_le (hε : ε ≤ 1 / 2) (ℓ) : F.mu ε ℓ ≤ F.K := by
  unfold Form.mu
  split
  · exact sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.k_le 0))) (sub_nonneg.mpr hε))
  · rfl
lemma budget (hε : 0 ≤ ε) (hT : 0 < T) (ℓ) :
    (F.degH ε T J ℓ : ℝ) + F.L ε T J ℓ ≤
      (F.mu ε ℓ + 2) * T := by
  have hd : F.degH ε T J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota'_le hε x)
  have hd' : (F.degH ε T J ℓ : ℝ) ≤ F.mu ε ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F hε _) (by positivity)
  unfold Form.L
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]
lemma degree_h (ℓ) :
    (F.h ε T J ℓ).totalDegree ≤ F.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (F.deg ℓ x)))
lemma norm_h (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) :
    ‖F.h ε T J ℓ‖ ≤ exp (F.degH ε T J ℓ) := by
  unfold Form.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod (by intros; positivity) ?_)
  intro x _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) _)
private lemma norm_translate {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    ‖MvPolynomial.translate z P‖ ≤ exp ((w + 3) * d) := by
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr
lemma abs_S_le (hε : 0 ≤ ε) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(F.S ε T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu ε ℓ + 2)) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, Form.S_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := budget (J := J) F hε hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesArch ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
namespace Record
open Real
variable {P : Param} {t : Triple} (r : Record P t)
private lemma cost_entry (ℓ) :
    ((digitForm r.c).k ℓ : ℝ) * step P t ≤ log (t.val ℓ) + P.eps * t.H := by
  calc
    _ ≤ ∑ x, powIdx x * (log ((r.factor ℓ).g x) + step P t) := by
      rw [Form.k, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.cost ℓ x) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, (r.factor ℓ).sum_log, ← Finset.sum_mul]
      conv_rhs => rw [← k_step P t, ← mul_assoc]
      have hs : (∑ x : Fin P.E, (powIdx x : ℝ)) ≤ (P.s : ℝ) ^ 2 := by
        exact_mod_cast sum_powIdx P
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))).trans (headroom P))
        (step_pos P t).le)
private lemma cost_global :
    ((digitForm r.c).K : ℝ) * step P t ≤ t.H + P.eps * t.H := by
  obtain ⟨ℓ, he⟩ := K_eq r.c
  rw [he]
  exact (r.cost_entry ℓ).trans (add_le_add (entry_le t ℓ) le_rfl)
private lemma cost_all (ℓ) :
    (digitForm r.c).mu P.eps ℓ * step P t ≤ t.H + P.eps * t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ (eps_le_half P) ℓ) (step_pos P t).le).trans r.cost_global
private lemma cost_first :
    (digitForm r.c).mu P.eps 0 * step P t ≤
      (t.H + log t.a) / 2 + 2 * P.eps * t.H := by
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp := P.epos
  have hp' : 0 ≤ 1 / 2 - P.eps := sub_nonneg.mpr (eps_le_half P)
  rw [Form.mu, if_pos rfl]
  linear_combination
    (1 / 2 + P.eps) * r.cost_global + (1 / 2 - P.eps) * ha +
    P.eps * Real.log_nonneg (Nat.one_le_cast.mpr t.apos)
private lemma pay_errors (bad : P.Bad t) (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu P.eps ℓ + 2) ≤
      (digitForm r.c).mu P.eps ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 2 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu P.eps ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) hp.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 2 * r.cost_all ℓ +
      (digitForm r.c).mu P.eps ℓ / 2 * ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃
lemma arch_all (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((digitForm r.c).S P.eps T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ + 4 * t.H * eps_le_half P
lemma arch_first (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (i j) :
    |((digitForm r.c).S P.eps T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + 5 * P.eps * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first
end Record
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Residual.HassePower ===
section
section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial
variable {R σ ι : Type*} [CommSemiring R]
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero]
      have h0 : AddMonoidAlgebra.coeff g 0 = constantCoeff g := rfl
      rw [h0]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDivisor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial Real
variable {E : ℕ}
public def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J
variable {ε : ℝ} {T J : ℕ}
lemma remain_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) :
    T * (((1 / 2) - 3 * ε) * powIdx x - (1 / 2)) ≤ remain ε T J x := by
  have hu : (quota ε T x : ℝ) ≤ (remain ε T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota ε T x ≤ remain ε T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + ε * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le
namespace Factors
variable {n : ℕ} (G : Factors E n)
public def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x
lemma divisor_pos : 0 < G.divisor ε T J :=
  Finset.prod_pos (fun x _ => pow_pos (G.pos x) _)
lemma divisor_dvd_pow (hε : 0 ≤ ε) :
    G.divisor ε T J ∣ n ^ T := by
  conv_rhs => rw [← G.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (quota'_le hε x))
lemma divisor_dvd_probe {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor ε T J : ℤ) ∣ F.S ε T J z ℓ r c := by
  rw [Form.S_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)
lemma log_divisor_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ 2 * ε) :
    T * ((log n - log (radical n)) / 2 - 4 * ε * log n)
      ≤ log (G.divisor ε T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (2 * ε) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - 3 * ε) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - 3 * ε) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (G.log_nonneg x))
end Factors
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
variable {σ : Type*} {d : ℕ}
private lemma degree_opt (m : Option σ →₀ ℕ) : m.degree = m none + m.some.degree :=
  m.sum_option_index (fun _ x => x) (by intros; rfl) (by intros; rfl)
public def Mon.homogEquiv : Mon σ d ≃ {m : Option σ →₀ ℕ // m.degree = d} where
  toFun m := ⟨m.val.optionElim (d - m.val.degree), by
    rw [degree_opt, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
      Nat.sub_add_cancel m.le]⟩
  invFun m := ⟨m.val.some, by
    exact le_trans (Nat.le_add_left _ (m.val none))
      ((degree_opt m.val).symm.trans m.property).le⟩
  left_inv m := Mon.ext (Finsupp.some_optionElim _ _)
  right_inv m := Subtype.ext <| by
    change m.val.some.optionElim (d - m.val.some.degree) = m.val
    rw [show d - m.val.some.degree = m.val none by
          have := (degree_opt m.val).symm.trans m.property
          omega, Finsupp.optionElim_some]
@[simp] lemma Mon.homogEquiv_apply (m : Mon σ d) :
    (Mon.homogEquiv m).val = m.val.optionElim (d - m.val.degree) :=
  rfl
theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]
variable {R S : Type*}
section
variable [CommMonoid R] [CommMonoid S]
lemma map_evalVec {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (f : F) (x : σ → R) (m : Mon σ d) :
    f (evalVec d x m) = evalVec d (fun i => f (x i)) m := by
  simp only [evalVec, map_finsuppProd, map_pow]
lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
@[simp] lemma evalVec_apply_zero (x : σ → R) : evalVec d x 0 = 1 := by
  simp [evalVec]
lemma evalVec_smul (a : R) (x : σ → R) (m : Mon σ d) :
    evalVec d (a • x) m = a ^ m.val.degree * evalVec d x m := by
  simp only [evalVec, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
             Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
end
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
public def coeffVec (d : ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp [coeff_add_apply]
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
lemma coeffVec_map (f : R →+* S) (p : MvPolynomial σ R) :
    coeffVec d (map f p) = fun m => f (coeffVec d p m) := by
  funext m
  exact coeff_map_apply f p m.val
variable [Finite σ]
public def fromCoeffs : (Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m, monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le
@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
lemma map_fromCoeffs (f : R →+* S) (c : Mon σ d → R) :
    map f (fromCoeffs c) = fromCoeffs (fun m => f (c m)) := by
  simp only [fromCoeffs_apply, map_sum, map_monomial]
lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]
lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c
lemma aeval_fromCoeffs [Algebra R S] (x : σ → S) (c : Mon σ d → R) :
    aeval x (fromCoeffs c) = (fun m => algebraMap R S (c m)) ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (algebraMap R S) x c
lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]
lemma map_coeffVec_dotProduct (f : R →+* S) (x : σ → S)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    (fun m => f (coeffVec d p m)) ⬝ᵥ evalVec d x = eval₂Hom f x p := by
  rw [← eval₂Hom_fromCoeffs, fromCoeffs_coeffVec hp]
end OAI.NumberTheory.Transcendence.PolyAction
end


-- === MOD: OAI.NumberTheory.Transcendence.PolyAction.Coords ===
section

end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDimensions ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)
private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _
variable (P : Param)
private lemma J_lo (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))
private lemma J_hi (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]
private lemma k_bound : 10 ≤ P.k := by exact_mod_cast ten_le_k P
private lemma axis_margin : 1 + 3 * card P.Axis + 2 * card P.Axis ≤ P.k ^ 3 := by
  rw [pow_succ]
  have := k_bound P
  have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [sq, axis_le P, Nat.mul_le_mul_left (P.k ^ 2) (k_bound P)]
variable {P} (c : P.Code) {T : ℕ}
private lemma L_hi (hT : P.k ^ 2 ≤ T) (ℓ) :
    (digitForm c).L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (digitForm c) P.epos.le (T_pos P hT) ℓ
  calc
    _ ≤ ((digitForm c).mu P.eps ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast K_rough c)
private lemma ratio (hT : P.k ^ 2 ≤ T) :
    card ((digitForm c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis (P.J T)) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo P T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega
open Real
lemma fits (hT : P.k ^ 2 ≤ T) : P.Fits (digitForm c) T := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis (P.J T)) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi P T]
  have rat := ratio c hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))
end OAI.NumberTheory.ABC.Rational.Probes
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesMain ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Real Probes
variable (t : Triple)
private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim
private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl
variable {t} {P : Param}
private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))
private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)
variable (r : Record P t) {T : ℕ}
private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ
lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  ·
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  ·
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [if_neg (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Witt.AxisPowers ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem Deg.divMonomial {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (m : σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial, Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le, add_comm, ← map_add]
  exact hf _ hn
variable {ι : Type*} [Fintype ι]
public def divAxes (f : MvPolynomial σ R) (v : ι → σ) (b : ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i, Finsupp.single (v i) (b i))
theorem Deg.divAxes {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (v : ι → σ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (v i)) (divAxes f v b) := by
  simpa only [Witt.divAxes, map_sum, Finsupp.weight_single, nsmul_eq_mul] using
    hf.divMonomial (∑ i, Finsupp.single (v i) (b i))
theorem prod_mul_divAxes {f : MvPolynomial σ R} {v : ι → σ} {b : ι → ℕ}
    (hv : Function.Injective v) (hb : ∀ m ∈ f.support, ∀ i, b i ≤ m (v i)) :
    (∏ i, X (v i) ^ b i) * divAxes f v b = f := by
  classical
  let e : σ →₀ ℕ := ∑ i, Finsupp.single (v i) (b i)
  have he (m : σ →₀ ℕ) (hm : m ∈ f.support) : e ≤ m := by
    intro j
    simp only [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, v i = j
    · obtain ⟨i, rfl⟩ := h
      simpa [hv.eq_iff] using hb _ hm i
    · simp [not_exists.mp h]
  have hz : modMonomial f e = 0 := by
    ext m
    rw [coeff_zero]
    by_cases h : e ≤ m
    · exact coeff_modMonomial_of_le f h
    · rw [coeff_modMonomial_of_not_le f h]
      exact not_not.mp (mt mem_support_iff.mpr (mt (he m) h))
  simpa only [hz, add_zero, e, monomial_sum_one, divAxes, X_pow_eq_monomial] using
    divMonomial_add_modMonomial f e
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Residual.Formal ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial
public inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other
variable {s : ℕ} {ι R : Type*}
namespace Var
public def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other
public def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)
end Var
public def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)
variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]
public def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f
public def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)
public def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Representatives ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial
variable {σ : Type} {E : ℕ}
public def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))
public def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i
variable (p s : ℕ) [Fact p.Prime]
public def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))
variable {p s}
public def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f
public def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))
end OAI.NumberTheory.ABC.Rational.Representatives
end


-- === MOD: OAI.NumberTheory.ABC.Residual.Extract ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing
variable {p s : ℕ} {R ι : Type} [CommRing R]
variable [NeZero s] [DecidableEq (Var ι)]
private def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p
private theorem penalized_nonneg (p : ℕ) (i : ι) {pen : ℝ} (hpen : 0 ≤ pen)
    (j : Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _, _⟩ <;> simp [Var.assign]
    · unfold wt
      positivity
variable [Fact p.Prime] [Fintype ι] [CharP R p]
private theorem low_penalized (stability : StabilityLemma)
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i * s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign])
  · intro j
    exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign, wt])
omit [DecidableEq (Var ι)] in
theorem extract (stability : StabilityLemma)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i - (e i * (s : ℝ)) * r)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized, Witt.weight_add, Finsupp.weight_single_index,
    nsmul_eq_mul, mul_one, Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Residual.Substitute ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]
theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)
theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩
variable [Fintype ι] {σ : Type*}
theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Agreement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial
variable {p s T : ℕ} {ε ρ : ℝ} {σ : Type} {E : ℕ}
private theorem powers_le (h : s * ρ ≤ ε / 2) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s - 1)
    (powers p s ε T i : ℝ) ≤
      max 0 ((((powIdx i : ℝ) - 1)/2 - (3/2) * ε * powIdx i) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * ε * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (p : ℝ) ^ (s - 1) * (T * rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate * D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i * D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _
variable [Fact p.Prime]
theorem common_eval (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (z : σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0), eval z (F.a 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _
variable [NeZero s]
private theorem base_digitW_pow (g : MvPolynomial σ ℤ) :
    W.base (digitW p s g) ^ (p ^ (s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h : q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q, iterateFrobenius_def, digitW, evalU]
  rw [← h]
  simp [q, iterateFrobenius_def]
omit [NeZero s] in
private theorem adapted_eq (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) + digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull, he, fromDir_corrected]
  rfl
theorem jet_rep (stability : StabilityLemma)
    (F : Form σ E) (hp : E < p) (h : s * ρ ≤ ε / 2)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota ε T i) * rep F ε ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota ε T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s ε T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)
end OAI.NumberTheory.ABC.Rational.Representatives
end


-- === MOD: OAI.NumberTheory.ABC.Residual.CutCost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]
theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _
theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Residual.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]
  {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}
theorem deg_cheaper {x y d : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f) :
    Deg (scaledWt p ![x, y]) (y * D - (y - x) * d) f := by
  rw [show scaledWt p (s := s) ![x, y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i, j⟩
      fin_cases i <;> simp [scaledWt, xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))
variable [Fact p.Prime]
theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x, y]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _
theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _
variable [NeZero s]
theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : x ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y * D - (y - x) * d + (c - x) * r - ∑ i, b i * g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _
theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base, energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b
end OAI.NumberTheory.ABC.Residual
end


-- === MOD: OAI.NumberTheory.ABC.Witt.Expand ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}
private theorem expandW_monomial_scaled
    (m : σ →₀ ℕ) (r : W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq, map_mul, expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod, map_prod, map_pow, expandW_X,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _
section
variable {f : MvPolynomial σ (W p s R)}
theorem Deg.expandW_scaled (hf : Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)
theorem Low.expandW_scaled (hf : Low w d f) :
    WLow (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WLow.sum fun m hm => (expandW_monomial_scaled m _).low.mono (hf _ hm)
theorem Homog.expandW_scaled (hf : Homog w d f) :
    WHomog (scaledWt p w) d (expandW f) :=
  WHomog.of hf.deg.expandW_scaled hf.low.expandW_scaled
omit [Fact p.Prime] in
private theorem scaledWt_one : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]
protected theorem Deg.expandW (hf : Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
protected theorem Low.expandW (hf : Low 1 d f) :
    WLow (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
protected theorem Homog.expandW (hf : Homog 1 d f) :
    WHomog (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
end
protected theorem WEnergy.expandW [CharP R p] (f : MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx
omit [Fact p.Prime] in
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt
theorem WLow.expandW_shift_sub (f : MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx
theorem WLow.expandW_shift {f : MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z
variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}
theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  simp [waeval_shift, algHom_waeval]
theorem Low.waeval_expandW
    (h : Low (wt p) d (shift (fun i => eval z (F i)) f)) :
    Low (wt p) d (shift z (waeval (fun i => Witt.expandW (F i)) f)) := by
  rw [shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
protected theorem Jet.expandW
    (h : Jet (fun i => eval z (F i)) d f g) :
    Jet z d (waeval (fun i => expandW (F i)) f)
      (waeval (fun i => expandW (F i)) g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial
variable {σ : Type} {E : ℕ}
variable (F : Form σ E)
private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K
private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl
private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ
private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _
private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, if_neg (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero
private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring
variable {p s : ℕ} [Fact p.Prime]
private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW
private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)
private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _
private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _
variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}
theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring
theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)
end OAI.NumberTheory.ABC.Rational.Representatives
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Residual ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Representatives
private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm
theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩
end OAI.NumberTheory.ABC.Rational
end


-- === MOD: OAI.NumberTheory.ABC.Split.Core ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
public abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)
variable {p s : ℕ} {σ K : Type*} [CommRing K]
public def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C
public def ordShift (x : σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  MvPolynomial.translate (C ∘ x)
public def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)
public def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)
theorem coeff_ordinary (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (ordinary f : Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..
theorem ordinary_monomial (m : σ →₀ ℕ) (a : K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..
theorem ordinary_translate (f : MvPolynomial σ K) (x : σ → K) :
    (ordinary (MvPolynomial.translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..
theorem totalDegree_ordinary (f : MvPolynomial σ K) :
    (ordinary f : Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)
theorem ordShift_C (x : σ → K) (f : WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..
theorem ordShift_X (x : σ → K) (i : σ) :
    ordShift x (X i : Mixed σ s K) = C (C (x i)) + X i :=
  translate_X ..
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Witt.JetBasic ===
section
section
namespace OAI.NumberTheory.ABC.Witt.Jet
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}
theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h
theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he
@[simp] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]
theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm
theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub, coeff_sub, h m hw, sub_self])
theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)
 theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm
theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)
theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _
theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high
theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm
theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]
theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _
theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u
theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)
theorem smul (h : Jet z d f g) (r : R) :
    Jet z d (r • f) (r • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact h.mul_left _
theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h
theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high
theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul
theorem map (h : Jet z d f g) {S : Type*} [CommRing S] (φ : R →+* S) :
    Jet (fun i => W.map φ (z i)) d (map φ f) (map φ g) := by
  rw [Jet, ← map_sub, ← map_shift]
  exact h.high.map φ
end OAI.NumberTheory.ABC.Witt.Jet
end


-- === MOD: OAI.NumberTheory.ABC.Split.Rect ===
section
section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}
theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h
theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero
theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)
theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)
theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)
theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero
theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)
theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero
theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl
variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}
 theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _
 theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm
theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)
theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply, coeff_C_apply]
  split
  · exact h
  · exact .refl _
theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [coeff_add_apply, coeff_add_apply]
  exact (h m hm).add (h' m hm)
theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))
theorem Rect.mul_left (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (u * f) (u * g) :=
  (Rect.refl u).mul h
theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Split.Taylor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} {s : ℕ} [CommRing K]
public def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n
theorem taylor (U : σ → WP σ s K) (Q : MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support, ordinary (hasse k Q) * disp U k := by
  let b : σ → Mixed σ s K := fun i => C (U i) - X i
  let f : K →+* Mixed σ s K := C.comp C
  have h : C.comp (aeval U).toRingHom = eval₂Hom f (X + b) := by
    ext : 2 <;> simp [f, b]
  have h' : eval₂Hom f X = ordinary := by
    ext : 2 <;> simp [f, ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h, eval₂Hom_add_vars, h']
  rfl
theorem totalDegree_disp [Nontrivial K] (U : σ → WP σ s K) (k : σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)
theorem totalDegree_hasse_quot [IsDomain K]
    {h r q : MvPolynomial σ K} {k : σ →₀ ℕ}
    (hk : k ∈ (hasseSeries (h*r)).support)
    (hq : hasse k (h*r) = h*q) :
    q.totalDegree + k.degree ≤ r.totalDegree := by
  have hn : hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega
theorem disp_induction (U : σ → WP σ s K)
    (r : ℝ) (P : ℝ → Mixed σ s K → Prop)
    (one : P 0 1) (atom : ∀ i, P r (C (U i) - X i))
    (mul : ∀ {x y f g}, P x f → P y g → P (x + y) (f * g))
    (k : σ →₀ ℕ) :
    P (r * k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add, Nat.cast_add, mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single, Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact mul ih (atom i)
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Split.Displacement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {K σ : Type*} [CommRing K]
public def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)
theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _
theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
public def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))
public def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k
theorem homog_basePow [NeZero s] (i : σ) :
    Homog (wt p) (P p s) (basePow p s i : WP σ s K) := by
  simpa only [Nat.cast_pow, mul_one, P, basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i, (0 : Fin s))) (d := 1) (by simp [wt])).pow
      (p ^ (s-1))
theorem degree_displacement [NeZero s] (k : σ →₀ ℕ) :
    WittDeg p (P p s * k.degree) (displacement p s k : Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k
variable [Fact p.Prime]
public def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))
variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}
theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)
theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)
theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero
theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl
theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero
theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)
variable [NeZero s]
public def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))
variable [CharP K p]
theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx,
    add_pow_char_pow, map_pow]
theorem jointLow_atom (z : σ → W p s K) (i : σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub, ordShift_C, ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub, shift_basePow, shift_C, add_sub_cancel_left]
  exact (homog_basePow i).low
theorem jointLow_displacement (z : σ → W p s K) (k : σ →₀ ℕ) :
    JointLow z (P p s * k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg
theorem rect_displacement (z : σ → W p s K)
    {d : ℝ} {J : ℕ} (hd : d < P p s * (J + 1))
    {k : σ →₀ ℕ} (hk : 2 * J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn : J + 1 + J ≤ k.degree := by omega
  calc
    _ < P p s * (J + 1) + P p s * J := by gcongr
    _ ≤ P p s * k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Split.Factor ===
section
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Split
theorem factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    if_neg (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i, j)))
        (Finset.mem_univ 0))
    rw [hbase, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Split.Encode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]
public def Encoded (p : ℕ) [Fact p.Prime] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)
variable {p : ℕ} [Fact p.Prime] {h : MvPolynomial σ K} {d wd : ℝ} {J td : ℕ}
  {Φ Φ' : Mixed σ s K}
theorem Encoded.of_rect_zero
    (hΦ : ∀ z : σ → W p s K, Rect z d J (ordShift (center z) Φ) 0) :
    Encoded p d J h wd td Φ :=
  ⟨0, .zero, by simp, fun z => by rw [mul_zero, map_zero]; exact (hΦ z).symm⟩
theorem Encoded.zero : Encoded p d J h wd td (0 : Mixed σ s K) :=
  Encoded.of_rect_zero fun _ => by rw [map_zero]; exact Rect.refl (p := p) _
theorem Encoded.add (hΦ : Encoded p d J h wd td Φ)
    (hΦ' : Encoded p d J h wd td Φ') :
    Encoded p d J h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun z => ?_⟩
  rw [mul_add, map_add, map_add]
  exact (hz z).add (hz' z)
theorem Encoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, Encoded p d J h wd td (a i)) :
    Encoded p d J h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => Encoded.add) Encoded.zero ha
variable [CharP K p]
theorem encoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hd : d < P p s * (J + 1))
    (hm : Deg (wt p) w m)
    (hw : w + P p s * (2 * J) ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ 2 * J → h ∣ hasse k (h * r)) :
    Encoded p d J h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine Encoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree (2 * J) with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun _ => .refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine Encoded.of_rect_zero fun z => ?_
    rw [map_mul]
    exact ((rect_displacement z hd hk').mul_left _).trans (by rw [mul_zero]; exact Rect.refl (p := p) _)
theorem encoded_residual [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ 2 * J →
      h ∣ hasse k (h * a * q)) :
    Encoded p d J h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine Encoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i,j) ≤ energy p (i,j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (R.coeff m)
  rw [heq]
  change Encoded _ _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine encoded_term hd (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Split.Pairing ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
section
variable {σ τ A : Type*} [Finite σ] [Fintype τ] [CommSemiring A]
theorem pairing_coeff {L : τ → ℕ} (z : σ → A) (R B : τ → MvPolynomial σ A)
    (hB : ∀ t, (B t).totalDegree ≤ L t)
    (J : σ →₀ ℕ)
    (S : (Σ t, Mon σ (L t)) → A)
    (hS : ∀ t I, S ⟨t, I⟩ = (R t * translate z (monomial I.val 1)).coeff J) :
    ∑ r : Σ t, Mon σ (L t), (B r.1).coeff r.2.val * S r =
      (∑ t, R t * translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t), fromCoeffs_apply, map_sum,
    Finset.mul_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply, mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial, mul_one]
  rfl
end
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}
public def Normalizes (z : σ → W p s K) (d : ℝ) (J : ℕ) (x : σ → K) (Ω : Mixed σ s K) : Prop :=
  ∀ m : Mon σ J, ∃ V : Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω * ordShift x V) (monomial m.val 1)
theorem normalizes_witt {z : σ → W p s K} {Φ A : WP σ s K}
    (hdeg : Deg (wt p) d A) (hinv : Jet z d (Φ * A) 1) (x : σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A * ordinary (translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  · rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      MvPolynomial.translate_translate, add_neg_cancel, MvPolynomial.translate_zero, AlgHom.id_apply,
      ordinary_monomial, map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one, one_mul]
    exact Rect.refl (p := p) _
variable {ι Alt τ : Type*} [Finite σ] [DecidableEq σ] [Fintype τ]
theorem hasCert_pairing
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    (Ω : ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      (R i ℓ t * ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (Ω i))
    (hn : Normalizes (z target) d J (x target) (Ω target))
    (hbound : D + d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1 * V m).coeff r.2.val
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i * ordShift (x i) (V m)).coeff k.val) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply, coeff_monomial_apply, Mon.val_injective.eq_iff]
      using hv m k.val k.le
end OAI.NumberTheory.ABC.Split
end


-- === MOD: OAI.NumberTheory.ABC.Witt.JetInverse ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
theorem exists_jet_rep (z : σ → W p s R) (d : ℝ) (f : WP σ s R) :
    ∃ g, Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m : σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)), Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg, coeff_keep, if_pos (show P m from hm)]
variable {z : σ → W p s R} {d : ℝ} {f : WP σ s R}
theorem jet_pow_zero (hf : waeval z f = 0) {n : ℕ} (hn : d < n) :
    Jet z d (f ^ n) 0 := by
  rw [Jet, sub_zero, map_pow]
  have hl : Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm' : m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq, constantCoeff_shift, hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one, Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)
theorem exists_jet_inverse (hf : IsUnit (waeval z f)) (d : ℝ) :
    ∃ g, Deg (wt p) d g ∧ Jet z d (f * g) 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n, hn⟩ := exists_nat_gt d
  let r := 1 - f * C a
  have hr : waeval z r = 0 := by simp [r, ha]
  obtain ⟨g, hdeg, hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n, r ^ i)
  refine ⟨g, hdeg, (hg.mul_left f).trans ?_⟩
  rw [← mul_assoc, show f * C a = 1 - r by rw [sub_sub_cancel], mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)
end OAI.NumberTheory.ABC.Witt
end


-- === MOD: OAI.NumberTheory.ABC.Rational.Split ===
section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Witt MvPolynomial Split
variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]
private theorem encoded_prod [Fintype σ] {K τ : Type} [Field K] [CharP K p] [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {J : ℕ} {d M E wd : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    let b' (e : τ) := b e - 2 * J
    let H : ℕ := ∑ e, b' e * n e
    Encoded p d J (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
private theorem evalU_eq (q : MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl
variable {ι : Type} {E T : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}
private theorem factors [Fintype σ]
    (res : HasResidual p s F ε ρ T z iStar)
    (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε T J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJ, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm
private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((MvPolynomial.translate u (h * monomial I 1)).coeff m)) =
      (ordShift x (ordinary h') * ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]
private theorem degree_slack {n D ρ : ℝ} (hn : 3 ≤ n) (hρ : ρ ≤ 1) (hD : 0 ≤ D) :
    (n + 2) * D + ρ * D ≤ n^2 * D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD
theorem splitLemma : SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [if_pos h, if_pos h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [if_neg h, if_neg h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)
end OAI.NumberTheory.ABC.Rational
end



namespace Erdos977ABCBridge

open Filter OAI.ABC OAI.ABC.Assembly OAI.ABC.Cost NumberField

private def rational_estimate_of_H1
    (h1 : OMA.R_Erdos977_erdos_977_variants_factorial_R4.H1) :
    FermatCatalanBlocks.Column.PriceEstimate := by
  rcases h1 with ⟨hprices, hboundSpec, hprice_jump⟩
  intro σ seed _ r T q c net f d hd z tall dec
  obtain ⟨H, menu, recover⟩ := hprices
  obtain ⟨hu, _⟩ := hboundSpec z H dec
  refine ⟨H, ?_, ?_⟩
  · change H.real z.layout (algebraMap (𝓞 ℚ) ℚ ∘ z.U σ.N) -
      H.real z.layout (algebraMap (𝓞 ℚ) ℚ ∘ z.U 1) ≤ _
    linear_combination (hu _ σ.N_pos).upper + (hu 1 zero_lt_one).lower
  · exact fun i hi => hprice_jump z H menu recover i hi (d.wins i) tall dec

private def wEquiv {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] :
    OAI.NumberTheory.ABC.Witt.W p s R ≃+* OAI.ABC.Witt.W p s R :=
  OAI.NumberTheory.ABC.Witt.W.mathRingEquiv.trans OAI.ABC.Witt.W.mathRingEquiv.symm

private lemma wEquiv_slot {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x : OAI.NumberTheory.ABC.Witt.W p s R) (j : Fin s) :
    (wEquiv x).slot j = x.slot j := rfl

private lemma wEquiv_wx {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (i : σ) :
    wEquiv (OAI.NumberTheory.ABC.Witt.wx (p := p) (s := s) (R := R) i) =
      OAI.ABC.Witt.wx (p := p) (s := s) (R := R) i :=
  OAI.ABC.Witt.W.ext fun _ => rfl

private lemma wEquiv_map_C {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
    (x : OAI.NumberTheory.ABC.Witt.W p s R) :
    wEquiv (OAI.NumberTheory.ABC.Witt.W.map (MvPolynomial.C (σ := σ × Fin s)) x) =
      OAI.ABC.Witt.W.map (MvPolynomial.C (σ := σ × Fin s)) (wEquiv x) :=
  OAI.ABC.Witt.W.ext fun _ => rfl

private lemma shift_eq {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
    (z : σ → OAI.NumberTheory.ABC.Witt.W p s R) :
    OAI.ABC.Witt.shift (fun i => wEquiv (z i)) = OAI.NumberTheory.ABC.Witt.shift z := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i, j⟩
  simp only [OAI.ABC.Witt.shift, OAI.ABC.Witt.waeval,
    OAI.NumberTheory.ABC.Witt.shift, OAI.NumberTheory.ABC.Witt.waeval, MvPolynomial.aeval_X]
  rw [← wEquiv_map_C, ← wEquiv_wx, ← map_add wEquiv, wEquiv_slot]

private lemma hasCert_transfer {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → ℤ)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) :
    OAI.NumberTheory.ABC.HasCert
      (fun i x => (z i x : OAI.NumberTheory.ABC.Witt.W p s K))
      probe first target degree radius →
    OAI.ABC.HasCert
      (fun i x => (z i x : OAI.ABC.Witt.W p s K))
      probe first target degree radius := by
  rintro ⟨G, hdeg, h1, h2⟩
  refine ⟨G, hdeg, ?_, ?_⟩
  · intro i ℓ c c'
    have hEq : (fun x => (z i x : OAI.ABC.Witt.W p s K)) =
        (fun x => wEquiv (z i x : OAI.NumberTheory.ABC.Witt.W p s K)) := by
      funext x; exact (map_intCast wEquiv (z i x)).symm
    change OAI.ABC.Witt.High (OAI.ABC.Witt.wt p) radius (OAI.ABC.Witt.shift _ _)
    dsimp only
    rw [hEq, shift_eq]
    exact h1 i ℓ c c'
  · intro c c'
    have hEq : (fun x => (z target x : OAI.ABC.Witt.W p s K)) =
        (fun x => wEquiv (z target x : OAI.NumberTheory.ABC.Witt.W p s K)) := by
      funext x; exact (map_intCast wEquiv (z target x)).symm
    change OAI.ABC.Witt.High (OAI.ABC.Witt.wt p) radius (OAI.ABC.Witt.shift _ _)
    dsimp only
    rw [hEq, shift_eq]
    exact h2 c c'

private lemma equalInteger_transfer (hFC : OAI.ABC.Rational.EqualInteger) :
    OAI.NumberTheory.ABC.Rational.IntegerObstruction := by
  intro σ seed heq ⟨growth, hT⟩
  let σ' : OAI.ABC.Scale := ⟨σ.S, σ.hS, σ.n, σ.hn⟩
  let seed' : OAI.ABC.Seed σ' :=
    ⟨seed.s, seed.s_lo, seed.s_hi, seed.Axis, seed.Q, seed.two_le_Q, seed.power_two,
     seed.card_le_Q, seed.n_mult, seed.k, seed.k_lo, seed.z, seed.H, seed.H_ge_sq,
     seed.H_ge_log, seed.H_sep, seed.small⟩
  apply hFC σ' seed' heq
  refine ⟨growth, hT.mono ?_⟩
  rintro T ⟨Row, Col, hRow, hCol, hDec, hNeR, hNeC, M, hr, hc, hasp, hgood, hp⟩
  refine ⟨Row, Col, hRow, hCol, hDec, hNeR, hNeC, M, hr, hc, hasp, hgood, hp.mono ?_⟩
  rintro p ⟨hpp, hcert⟩
  exact ⟨hpp, fun target => hasCert_transfer seed.z (fun i ℓ => (M i ℓ).map Int.cast)
    0 target _ _ (hcert target)⟩

private theorem abc_conjecture_of_H1
    (h1 : OMA.R_Erdos977_erdos_977_variants_factorial_R4.H1) :
    OAI.NumberTheory.ABC.Conjecture := by
  have hEQ : OAI.ABC.Rational.EqualInteger :=
    OAI.ABC.Rational.integer_of_equal_scale
      (FermatCatalanBlocks.Column.contradiction (rational_estimate_of_H1 h1))
  have hIO : OAI.NumberTheory.ABC.Rational.IntegerObstruction :=
    equalInteger_transfer hEQ
  have hForb : OAI.NumberTheory.ABC.Rational.Forbidden :=
    OAI.NumberTheory.ABC.Rational.assemble hIO
      (OAI.NumberTheory.ABC.Vanishing.target_of_aux_bad
        OAI.NumberTheory.ABC.Count.auxBound
        OAI.NumberTheory.ABC.Zero.badBound)
      OAI.NumberTheory.ABC.Rational.probeLemma
      (OAI.NumberTheory.ABC.Rational.residual_of_stability
        OAI.NumberTheory.ABC.Vanishing.stability)
      OAI.NumberTheory.ABC.Rational.splitLemma
  exact OAI.NumberTheory.ABC.Rational.of_forbidden hForb

end Erdos977ABCBridge

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_factorial_R4.H2 := by
  intro h1
  obtain ⟨K, hK, hbound⟩ := Erdos977ABCBridge.abc_conjecture_of_H1 h1 (1 / 2 : ℝ) (by norm_num)
  refine ⟨K, hK, fun a b c ha hb hc hab hcop => ?_⟩
  have h := hbound a b c ha hb hc hab hcop
  have h32 : (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 := by norm_num
  rw [h32] at h
  exact h
